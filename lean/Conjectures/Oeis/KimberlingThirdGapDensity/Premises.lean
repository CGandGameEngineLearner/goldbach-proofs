import Mathlib
import Conjectures.Oeis.KimberlingThirdGapDensity.Sequence
import Conjectures.Oeis.KimberlingThirdGapDensity.Resolution

namespace Kimberling
namespace Patterns
open Deduced

/-- Coordinate labels represent affine functions on the integer parameter n. -/
abbrev Spot := ℕ × ℕ

def coord (n : ℕ) (s : Spot) := s.1*n+s.2
def scale (s : Spot) (d r : ℕ) : Spot := (d*s.1,d*s.2+r)

theorem scaled (s : Spot) (d r n : ℕ) :
    coord n (scale s d r) = d * coord n s + r := by
  simp only [coord,scale]
  ring

def val (b c : ℕ → ℕ) (n : ℕ) (pts : ℕ → Spot) (i : ℕ) : Prop :=
  InSeq (if i % 2 = 0 then b else c) (coord n (pts (i/2)))

def always : Clause := ⟨1,1⟩

theorem holds_always {v : ℕ → Prop} : always.Holds v := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

/-- Mislabelled inputs can only yield a tautology. -/
def sign (pts : ℕ → Spot) (x : ℕ) (s : Spot) (red yes : Bool) : Clause :=
  if pts x == s then Clause.single (2*x+red.toNat) yes else always

theorem sign_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {x : ℕ} {s : Spot}
    {red yes : Bool}
    (h : if yes then InSeq (if red then c else b) (coord n s)
      else ¬ InSeq (if red then c else b) (coord n s)) :
    (sign pts x s red yes).Holds (val b c n pts) := by
  unfold sign
  split
  · rename_i he
    rw [beq_iff_eq] at he
    rw [Clause.holds_single,val]
    have hp : (2*x+red.toNat)/2 = x := by cases red <;> simp; omega
    rw [hp,he]
    cases red <;> simpa [Nat.add_mod,Nat.mul_mod] using h
  · exact holds_always

structure Gate where
  here : ℕ
  double : ℕ
  third : ℕ
  z : ℕ
  k : ℕ
  w : ℕ
  e : ℕ
  m : ℕ

def Gate.emit (g : Gate) (pts : ℕ → Spot) (s : Signal) (t : Bool) : Clause :=
  let p := pts g.here
  match s with
  | .b i => sign pts (g.here+i) (scale p 1 i) false t
  | .c i => sign pts (g.here+i) (scale p 1 i) true t
  | .db i => sign pts (g.double+i) (scale p 2 i) false t
  | .dc i => sign pts (g.double+i) (scale p 2 i) true t
  | .child => sign pts g.third (scale p 3 g.w) true t

theorem Gate.emit_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {g : Gate} {s : Signal}
    {t : Bool} (h : if t then Patterns.read b c (coord n (pts g.here)) g.w s
                 else ¬ Patterns.read b c (coord n (pts g.here)) g.w s) :
    (g.emit pts s t).Holds (val b c n pts) := by
  cases s <;> unfold Gate.emit <;> apply sign_sound <;>
    simpa only [Patterns.read,scaled,one_mul,Bool.false_eq_true,ite_false,ite_true] using h

def Gate.sum (g : Gate) (pts : ℕ → Spot) : Row → Clause
  | [] => ⟨0,0⟩
  | (s,t)::l => (g.emit pts s t).union (g.sum pts l)

theorem Gate.sum_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {g : Gate}
    {r : Row} (h : Fits (Patterns.read b c (coord n (pts g.here)) g.w) r) :
    (g.sum pts r).Holds (val b c n pts) := by
  induction r with
  | nil => exact (nil h).elim
  | cons l r ih =>
    rcases l with ⟨s,t⟩
    rw [sum,Clause.holds_union]
    exact (cons.mp h).imp Gate.emit_sound ih

end Patterns
end Kimberling

namespace Kimberling
namespace Patterns
open Deduced

/-- The certificate only needs a finite family of increasing affine
functions. The family is fixed independently of the sequences. -/
def usable (p : Spot) : Prop := 1 ≤ p.1 ∧ 4 ≤ p.2

instance decUsable (p : Spot) : Decidable (usable p) := by unfold usable; infer_instance

def Prereq (pts : ℕ → Spot) (n : ℕ) (c : ℕ → ℕ) :=
  ∀ i < 4096, usable (pts i) → Clear c (coord n (pts i))

def Gate.out (g : Gate) (pts : ℕ → Spot) : Clause :=
  if g.here < 4096 ∧ usable (pts g.here) ∧ legal g.z g.k g.w g.e g.m then
    g.sum pts (pattern g.z g.k g.w g.e g.m)
  else always

theorem founded {a b c : ℕ → ℕ} (S : Triple a b c) {n : ℕ} {pts : ℕ → Spot}
    (h : Prereq pts n c) (gates : ℕ → Gate) :
    Valid (val b c n pts) (fun j => (gates j).out pts) := by
  intro j
  dsimp only [Gate.out]
  split
  · rename_i he
    exact Gate.sum_sound (S.shape (h _ he.1 he.2.1) _ _ _ _ _ he.2.2)
  exact holds_always

end Patterns
end Kimberling

/-! Compact natural data. Each instruction holds two unsigned 16-bit
register addresses. The tables below have no correctness assumptions.
The gap proof uses only the soundness of the interpreted rules and cuts. -/

namespace Deduced

def field (a shift mask : ℕ) : ℕ := (a >>> shift) &&& mask

def page (data : ℕ → ℕ) (bits i : ℕ) : ℕ :=
  field (data (i >>> 7)) ((i &&& 127)*bits) ((1 <<< bits)-1)

/-- Consecutive 14-bit signed variable numbers. -/
def sparse : ℕ → ℕ → Clause
  | 0, _ => ⟨0,0⟩
  | k+1, a => (Clause.single (field a 1 8191) (a &&& 1 == 1)).union (sparse k (a >>> 14))

def ledger (headers body : ℕ → ℕ) (i : ℕ) : Clause :=
  let h := page headers 24 i
  let n := h &&& 255
  let v := body (i >>> 5)
  sparse n (field v ((h >>> 8)*14) ((1 <<< (14*n))-1))

end Deduced

namespace Kimberling
namespace Patterns

open Deduced

def location (areas : ℕ → ℕ) (i : ℕ) : Spot :=
  let x := page areas 64 i
  (x >>> 32, x &&& 4294967295)

def rule (cards : ℕ → ℕ) (i : ℕ) : Gate :=
  let x := page cards 52 i
  ⟨field x 0 4095,field x 12 4095,field x 24 4095,field x 36 31,
   field x 41 3,field x 43 7,field x 46 1,field x 47 7⟩

end Patterns
end Kimberling

namespace Kimberling
open Finset Patterns

/-- If finitely many strictly increasing affine maps send each input
to a marked sequence value under at least one of the maps, the marked
indices have positive lower density. -/
theorem affine_count {I : Type*} [Fintype I] [Nonempty I] (F : I → Spot)
    (hF : ∀ t, 1 ≤ (F t).1) (c : ℕ → ℕ) (hc : ∀ i, i < c i)
    (p : ℕ → Prop) [DecidablePred p]
    (hit : ∀ x, ∃ t i, c i = coord x (F t) ∧ p i) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n, n ≤ ((range (K*n)).filter p).card := by
  classical
  choose t i hi hp using hit
  let L := ∑ t, ((F t).1 + (F t).2)
  let M := Fintype.card I
  have hM : 0 < M := Fintype.card_pos
  refine ⟨L*M+1,by omega,?_⟩
  intro n
  let hits := (range ((L*M+1)*n)).filter p
  have himage : Set.MapsTo (fun x => (t x,i x)) (range (M*n) : Finset ℕ)
      (univ ×ˢ hits : Finset (I × ℕ)) := by
    intro x hx
    have hx' : x < M*n := mem_range.mp hx
    have hs : (F (t x)).1 + (F (t x)).2 ≤ L :=
      single_le_sum (f:=fun u => (F u).1+(F u).2)
        (fun _ _ => Nat.zero_le _) (mem_univ (t x))
    have hb : i x < (L*M+1)*n := by
      calc
        i x < c (i x) := hc _
        _ = (F (t x)).1*x+(F (t x)).2 := hi x
        _ ≤ ((F (t x)).1+(F (t x)).2)*(M*n) := by
          rw [add_mul]
          exact add_le_add (Nat.mul_le_mul_left _ hx'.le)
            (Nat.le_mul_of_pos_right _ (by omega))
        _ ≤ L*(M*n) := Nat.mul_le_mul_right _ hs
        _ ≤ (L*M+1)*n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr hb,hp x⟩⟩
  have hinj : Function.Injective (fun x => (t x,i x)) := by
    intro x y h
    obtain ⟨ht,hj⟩ := Prod.mk.inj h
    have he := hi x
    rw [ht,hj,hi,coord,coord] at he
    exact Nat.eq_of_mul_eq_mul_left (hF _) (Nat.add_right_cancel he.symm)
  have hh := card_le_card_of_injOn _ himage hinj.injOn
  rw [card_range, card_product, card_univ] at hh
  exact Nat.le_of_mul_le_mul_left hh hM

namespace Triple

variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem cindex (i : ℕ) : i < c i := by
  have := S.bmin i
  rw [S.total]
  omega

theorem consecutive {t : ℕ} (ht : Close c t) :
    ∃ i, c i = t ∧ c (i+1) = c i+2 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ht
  have hij : i < j := S.riseC.lt_iff_lt.mp (by omega)
  have hl : c (i+1) ≤ c j := S.riseC.monotone hij
  have hr : c i + 2 ≤ c (i+1) := S.cgap (by omega)
  exact ⟨i,hi,by omega⟩

end Triple

end Kimberling
