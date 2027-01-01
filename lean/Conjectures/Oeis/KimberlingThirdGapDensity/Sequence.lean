import Mathlib

/-! Clark Kimberling's system of three complementary sequences, OEIS
A299634, A299635 and A299636. The initial index is zero throughout. -/

namespace Kimberling

def Used (a b c : ℕ → ℕ) (n x : ℕ) :=
  ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i

structure Triple (a b c : ℕ → ℕ) : Prop where
  ha : a 0 = 1
  hb : b 0 = 2
  hc : c 0 = 3
  first (n : ℕ) : IsLeast {k | 2*b n ≤ k ∧ ¬ Used a b c n k} (a (n+1))
  second (n : ℕ) :
    IsLeast {k | 1 ≤ k ∧ ¬ Used a b c n k ∧ k ≠ a (n+1)} (b (n+1))
  third (n : ℕ) : c (n+1) = a (n+1) + b (n+1)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem full (n x : ℕ) (hx : 0 < x) (h : x ≤ b n) : Used a b c n x := by
  cases n with
  | zero =>
    rw [S.hb] at h
    exact ⟨0,le_rfl,by rw [S.ha,S.hb]; omega⟩
  | succ n =>
    by_cases hn : Used a b c n x
    · obtain ⟨i,hi,r⟩ := hn
      exact ⟨i,by omega,r⟩
    refine ⟨n+1,le_rfl,?_⟩
    by_cases he : x = a (n+1)
    · exact Or.inl he
    exact Or.inr (Or.inl (le_antisymm h ((S.second n).2 ⟨hx,hn,he⟩)))

theorem riseB : StrictMono b := by
  refine strictMono_nat_of_lt_succ fun n => lt_of_not_ge fun h => ?_
  exact (S.second n).1.2.1 (S.full n _ (S.second n).1.1 h)

theorem bmin (n : ℕ) : 2 + n ≤ b n := by
  induction n with
  | zero => simp [S.hb]
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (S.riseB n.lt_succ_self))

theorem riseA : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hp : 2*b n ≤ a (n+1) ∧ ¬Used a b c n (a (n+1)) := (S.first n).1
  cases n with
  | zero => have := S.bmin 0; rw [S.ha]; have := hp.1; omega
  | succ n =>
    have hu : ¬ Used a b c n (a (n+1+1)) := by
      rintro ⟨i,hi,h⟩
      exact hp.2 ⟨i,by omega,h⟩
    have hw := (S.first n).2 ⟨le_trans (Nat.mul_le_mul_left 2 (S.riseB n.lt_succ_self).le) hp.1, hu⟩
    rcases hw.eq_or_lt with e|e
    · exact (hp.2 ⟨n+1,le_rfl,Or.inl e.symm⟩).elim
    · exact e

theorem total (n : ℕ) : c n = a n + b n := by
  cases n with
  | zero => rw [S.ha,S.hb,S.hc]
  | succ n => exact S.third n

theorem cgap {i j : ℕ} (h : i < j) : c i + 2 ≤ c j := by
  rw [S.total,S.total]
  have := S.riseA h
  have := S.riseB h
  omega

theorem riseC : StrictMono c := fun _ _ h =>
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (S.cgap h)

theorem ap (i : ℕ) : 0 < a i := lt_of_lt_of_le (by rw [S.ha]; decide) (S.riseA.monotone (Nat.zero_le i))

theorem ab : ∀ i j, a i ≠ b j := by
  intro i j he
  rcases lt_or_ge j i with h|h
  · cases i with
    | zero => omega
    | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inl he)⟩
  · cases j with
    | zero => have : i = 0 := by omega
              rw [this,S.ha,S.hb] at he; omega
    | succ k =>
      rcases h.eq_or_lt with rfl|hi
      · exact (S.second k).1.2.2 he.symm
      · exact (S.second k).1.2.1 ⟨i,by omega,Or.inl he.symm⟩

theorem ac : ∀ i j, a i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseA.monotone h
    have := S.bmin j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inr he)⟩

theorem bc : ∀ i j, b i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseB.monotone h
    have := S.ap j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.second k).1.2.1 ⟨j,by omega,Or.inr (Or.inr he)⟩

/-- At most one obstruction at and just after twice the previous mex. -/
theorem under (n : ℕ) : a n < 2*b n ∧ a (n+1) ≤ 2*b n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have low : a n < 2*b n := by
      cases n with
      | zero => rw [S.ha,S.hb]; omega
      | succ i =>
        have := (ih i i.lt_succ_self).2
        have hh : b i < b (i+1) := S.riseB i.lt_succ_self
        change a (i+1) < 2 * b (i+1)
        omega
    refine ⟨low, ?_⟩
    by_contra! h
    have forced (x : ℕ) (hl : 2*b n ≤ x) (hu : x ≤ 2*b n + 1) :
        ∃ i, x = c i := by
      have hx : Used a b c n x := by
        by_contra hh
        have := (S.first n).2 ⟨hl,hh⟩
        omega
      obtain ⟨i,hi,r⟩ := hx
      have := S.riseA.monotone hi
      have := S.riseB.monotone hi
      have := S.bmin n
      exact ⟨i, by omega⟩
    obtain ⟨i,hi⟩ := forced _ le_rfl (by omega)
    obtain ⟨j,hj⟩ := forced _ (by omega) le_rfl
    rcases lt_or_ge i j with e|e
    · have := S.cgap e; omega
    · have := S.riseC.monotone e; omega

theorem delay (n : ℕ) (h : 2*b n < a (n+1)) : Used a b c n (2*b n) := by
  by_contra hn
  exact h.not_ge ((S.first n).2 ⟨le_rfl,hn⟩)

theorem below (n : ℕ) : c n < 3*b n := by
  rw [S.total]
  have := (S.under n).1
  omega

theorem above (n : ℕ) : 3*b n < c (n+1) := by
  rw [S.total]
  have h₁ : 2*b n ≤ a (n+1) := (S.first n).1.1
  have h₂ : b n < b (n+1) := S.riseB n.lt_succ_self
  omega

end Triple
end Kimberling

/-! Local incidence rules for the three complementary sequences. -/

namespace Kimberling

def InSeq (s : ℕ → ℕ) (t : ℕ) : Prop := ∃ i, s i = t

def Close (c : ℕ → ℕ) (t : ℕ) := InSeq c t ∧ InSeq c (t+2)

/-- Locations at which we use the absence of a two-step pair. -/
structure Clear (c : ℕ → ℕ) (u : ℕ) : Prop where
  large : 4 ≤ u
  near (x : ℕ) : u ≤ x+1 → x ≤ u+6 → ¬ Close c x
  twice : ¬ Close c (2*u)
  thrice : ¬ Close c (3*u+2)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem no_bc (t : ℕ) (h : InSeq b t) : ¬ InSeq c t := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  exact S.bc _ _ (hi.trans hj.symm)

theorem apart {x y : ℕ} (hx : InSeq c x) (hy : InSeq c y) (h : x < y) : x + 2 ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact S.cgap (S.riseC.lt_iff_lt.mp h)

theorem missed (x : ℕ) (hx : 2 ≤ x) (h : ¬ InSeq b x) (g : ¬ InSeq c x) :
    ∃ i, a (i+1) = x := by
  obtain ⟨i,_,hi⟩ := S.full x x (by omega) (by have := S.bmin x; omega)
  rcases hi with he|he|he
  · cases i with
    | zero => rw [S.ha] at he; omega
    | succ k => exact ⟨k,he.symm⟩
  · exact (h ⟨_,he.symm⟩).elim
  · exact (g ⟨_,he.symm⟩).elim

theorem skip (i : ℕ) : InSeq c (2*b i) ↔ a (i+1) = 2*b i + 1 := by
  have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
  have h₂ := (S.under i).2
  constructor
  · rintro ⟨j,hj⟩
    have := S.ac (i+1) j
    omega
  · intro ha
    obtain ⟨j,hj,e⟩ := S.delay i (by omega)
    have := S.riseA.monotone hj
    have := S.riseB.monotone hj
    have := (S.under i).1
    have := S.bmin i
    exact ⟨j,by omega⟩

theorem even_b (x : ℕ) (hx : 1 ≤ x) :
    InSeq b (2*x) ↔ ¬ InSeq b x ∧ ¬ InSeq c (2*x) := by
  constructor
  · intro h
    have hc := S.no_bc _ h
    refine ⟨?_,hc⟩
    obtain ⟨j,hj⟩ := h
    rintro ⟨i,hi⟩
    have he := (S.skip i).not.mp (by rwa [hi])
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    have := S.ab (i+1) j
    omega
  · rintro ⟨h,g⟩
    by_contra hh
    obtain ⟨i,hi⟩ := S.missed _ (by omega) hh g
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    exact h ⟨i,by omega⟩

theorem odd_b (x : ℕ) (hx : 1 ≤ x) :
    InSeq b (2*x+1) ↔ ¬ InSeq c (2*x+1) ∧ ¬(InSeq b x ∧ InSeq c (2*x)) := by
  constructor
  · intro h
    refine ⟨S.no_bc _ h, ?_⟩
    obtain ⟨j,hj⟩ := h
    rintro ⟨⟨i,hi⟩,hc⟩
    have he := (S.skip i).mp (by rwa [hi])
    exact S.ab (i+1) j (by omega)
  · rintro ⟨g,h⟩
    by_contra hh
    obtain ⟨i,hi⟩ := S.missed _ (by omega) hh g
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    have he : b i = x := by omega
    refine h ⟨⟨i,he⟩,?_⟩
    rw [← he,S.skip]
    omega

theorem six {u z : ℕ} (hu : Clear c u) (hz : u ≤ z) (hz' : z ≤ u+1) :
    ∃ m < 6, InSeq b (z+m) := by
  by_contra! bad
  have odd (i : ℕ) (hl : z ≤ 2*i+1) (hr : 2*i+1 < z+6) :
      ∃ w, 2*i ≤ w ∧ w ≤ 2*i+1 ∧ InSeq c w := by
    have hh := bad (2*i+1-z) (by omega)
    rw [Nat.add_sub_of_le hl, S.odd_b i (by have := hu.large; omega)] at hh
    by_cases hc : InSeq c (2*i+1)
    · exact ⟨_,by omega,le_rfl,hc⟩
    exact ⟨2*i,le_rfl,by omega,by tauto⟩
  obtain ⟨p,hp,hp',pc⟩ := odd (z/2) (by omega) (by omega)
  obtain ⟨q,hq,hq',qc⟩ := odd (z/2+1) (by omega) (by omega)
  obtain ⟨r,hr,hr',rc⟩ := odd (z/2+2) (by omega) (by omega)
  have hpq := S.apart pc qc (by omega)
  have hqr := S.apart qc rc (by omega)
  have hn : p+2 ≠ q := fun h => hu.near p (by omega) (by omega) ⟨pc,h.symm ▸ qc⟩
  have hm : q+2 ≠ r := fun h => hu.near q (by omega) (by omega) ⟨qc,h.symm ▸ rc⟩
  omega

end Triple
end Kimberling

namespace Kimberling
namespace Triple

variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem follows {i u : ℕ} (h : b i = u) (j : ℕ) (hj : 0 < j) (h' : InSeq b (u+j)) :
    b (i+1) ≤ u+j := by
  obtain ⟨k,hk⟩ := h'
  have he : i < k := S.riseB.lt_iff_lt.mp (by omega)
  exact (S.riseB.monotone he).trans hk.le

theorem gap {i u : ℕ} (h : b i = u) (hu : Clear c u) :
    ∃ d, 1 ≤ d ∧ d ≤ 6 ∧ b (i+1) = u+d ∧
      ∀ m, 1 ≤ m → m < d → ¬ InSeq b (u+m) := by
  obtain ⟨m,hm,hb⟩ := S.six hu (Nat.le_succ u) le_rfl
  have hl : b i < b (i+1) := S.riseB i.lt_succ_self
  have hr := S.follows h (1+m) (by omega) (by rwa [← Nat.add_assoc])
  refine ⟨b (i+1)-u,by omega,by omega,by omega,?_⟩
  intro t ht ht' hw
  have := S.follows h t ht hw
  omega

theorem place {i u d e : ℕ} (hu : b i = u) (hd : b (i+1) = u+d)
    (he : e ≤ 1) (hf : InSeq c (2*u) ↔ e = 1) :
    c (i+1) = 3*u+d+e := by
  rw [S.total]
  have hs := S.skip i
  rw [hu,hf] at hs
  have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
  have h₂ := (S.under i).2
  omega

theorem unique {i u d e w : ℕ} (hu : b i = u) (hd : b (i+1) = u+d)
    (he : e ≤ 1) (hf : InSeq c (2*u) ↔ e = 1)
    (lo : 0 < w) (hi : w ≤ 3*d) :
    InSeq c (3*u+w) ↔ d+e = w := by
  have hs := S.place hu hd he hf
  constructor
  · rintro ⟨j,hj⟩
    have hl : i < j := S.riseC.lt_iff_lt.mp (by have := S.below i; omega)
    have hr : j < i+1+1 := S.riseC.lt_iff_lt.mp (by have := S.above (i+1); omega)
    rw [show j = i+1 by omega] at hj
    omega
  · intro h
    exact ⟨i+1,by omega⟩

/-- The occurrence at 3u+w must have a predecessor in the short interval.
A predecessor below u would leave six consecutive places without a b. -/
theorem parent {u w k : ℕ} (hu : Clear c u) (h₁ : 5 ≤ w)
    (h₂ : w ≤ 3*k+3) (hc : InSeq c (3*u+w)) : ∃ t ≤ k, InSeq b (u+t) := by
  obtain ⟨i,hi⟩ := hc
  cases i with
  | zero => rw [S.hc] at hi; omega
  | succ i =>
    have hl := S.above i
    have hx : u ≤ b i := by
      by_contra! hh
      rw [S.total] at hi
      have hb := (S.under i).2
      obtain ⟨m,hm,j,hj⟩ := S.six hu le_rfl (by omega)
      have hij : i < j := S.riseB.lt_iff_lt.mp (by omega)
      have : b (i+1) ≤ b j := S.riseB.monotone hij
      omega
    exact ⟨b i-u,by omega,i,by omega⟩

theorem short_run {u : ℕ} (hu : Clear c u) (h : InSeq b u)
    (h₁ : InSeq b (u+1)) (h₂ : InSeq b (u+2)) : ¬ InSeq c (2*u) := by
  intro hc
  obtain ⟨i,hi⟩ := h
  have he : b (i+1) = u+1 := by
    have := S.follows hi _ (by decide : 0 < 1) h₁
    have : b i < b (i+1) := S.riseB i.lt_succ_self
    omega
  have he' : b (i+1+1) = u+1+1 := by
    have := S.follows he _ (by decide : 0 < 1) h₂
    have : b (i+1) < b (i+1+1) := S.riseB (i+1).lt_succ_self
    omega
  have hd : ¬ InSeq c (2*(u+1)) := fun h' => hu.twice ⟨hc,by rwa [Nat.mul_add] at h'⟩
  have hn := S.place (e:=1) hi he le_rfl (by simp [hc])
  have hm := S.place (e:=0) he he' (by decide) (by simp [hd])
  exact hu.thrice ⟨⟨i+1,by omega⟩,⟨i+1+1,by omega⟩⟩

end Triple
end Kimberling

/-! A small language for local clauses. The origin is u, and w is the
offset of the inspected c value from 3u. -/

namespace Kimberling
namespace Patterns

inductive Signal
  | b (j : ℕ)
  | c (j : ℕ)
  | db (j : ℕ)
  | dc (j : ℕ)
  | child

abbrev Row := List (Signal × Bool)
open Signal

def read (p q : ℕ → ℕ) (u w : ℕ) : Signal → Prop
  | .b i => InSeq p (u+i)
  | .c i => InSeq q (u+i)
  | .db i => InSeq p (2*u+i)
  | .dc i => InSeq q (2*u+i)
  | .child => InSeq q (3*u+w)

def Fits (f : Signal → Prop) (s : Row) :=
  ∃ l ∈ s, if l.2 then f l.1 else ¬ f l.1

theorem cons {f : Signal → Prop} {l : Signal} {p : Bool} {s : Row} :
    Fits f ((l,p)::s) ↔ (if p then f l else ¬ f l) ∨ Fits f s := by
  simp [Fits, or_and_right, exists_or]

theorem nil {f : Signal → Prop} : ¬Fits f [] := by simp [Fits]

def interval (a t : ℕ) : Row := (List.range' a t).map (fun i => (.b i,true))

theorem fits_interval (f : Signal → Prop) (a t : ℕ) :
    Fits f (interval a t) ↔ ∃ i, a ≤ i ∧ i < a+t ∧ f (.b i) := by
  simp [Fits, interval, List.mem_range']
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨a+m,by omega,by omega,h⟩
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i-a,by omega,by rwa [Nat.add_sub_of_le hi]⟩

def localRow (z : ℕ) : Row :=
  match z with
  | 0 => [(.b 0,false),(.c 0,false)]
  | 1 => interval 0 6
  | 2 => [(.c 0,false),(.c 1,false)]
  | 3 => [(.c 0,false),(.c 2,false)]
  | 4 => [(.db 0,false),(.b 0,false)]
  | 5 => [(.b 0,true),(.dc 0,true),(.db 0,true)]
  | 6 => [(.db 1,false),(.b 0,false),(.dc 0,false)]
  | 7 => [(.db 1,true),(.dc 1,true),(.b 0,true)]
  | 8 => [(.db 1,true),(.dc 1,true),(.dc 0,true)]
  | _ => [(.b 0,false),(.b 1,false),(.b 2,false),(.dc 0,false)]

/-- The c term is generated by the last b at or before u+k, which
in these clauses is u. The sign at the double fixes the delay bit. -/
def orderRow (z k w e m : ℕ) : Row :=
  let d := w-e
  (.b 0,false) :: (.dc 0, decide (e=0)) ::
  match z with
  | 14 => (.child,false) :: interval 1 k
  | 15 => (.child,false) :: (.b d,true) :: interval 1 k
  | 16 => (.child,false) :: (.b m,false) :: interval 1 k
  | _ => (.child,true) :: (.b d,false) :: interval 1 (d-1)

def pattern (z k w e m : ℕ) : Row :=
  if z ≤ 9 then localRow z
  else if z = 13 then (.child,false) :: interval 0 (k+1)
  else orderRow z k w e m

def legal (z k w e m : ℕ) : Prop :=
  if z ≤ 9 then True
  else if z = 13 then 5 ≤ w ∧ w ≤ 3*k+3
  else 3*k < w ∧ w ≤ 3*k+3 ∧ e ≤ 1 ∧
    ((z = 14 ∧ (w-e = 0 ∨ 6 < w-e)) ∨ z = 15 ∨
     (z = 16 ∧ 1 ≤ m ∧ m < w-e) ∨ (z = 17 ∧ 1 ≤ w-e))

instance decLegal (z k w e m : ℕ) : Decidable (legal z k w e m) := by
  unfold legal
  split
  · infer_instance
  split <;> infer_instance

end Patterns
end Kimberling

namespace Kimberling
namespace Triple

open Patterns

variable {a b c : ℕ → ℕ} (S : Triple a b c) {u : ℕ}
include S

theorem shape_short (hu : Clear c u) (z w : ℕ) (hz : z ≤ 9) :
    Fits (Patterns.read b c u w) (localRow z) := by
  have h := hu.large
  have he := S.even_b u (by omega)
  have ho := S.odd_b u (by omega)
  interval_cases z <;>
    simp only [localRow,cons,nil,fits_interval,Patterns.read,Bool.false_eq_true,
      ite_false,ite_true,or_false,Nat.add_zero,Nat.zero_add]
  · exact or_iff_not_imp_left.mpr (fun t => S.no_bc _ (not_not.mp t))
  · obtain ⟨m,hm,hb⟩ := S.six hu le_rfl (by omega)
    exact ⟨m,Nat.zero_le _,hm,hb⟩
  · by_contra! hh
    have := S.apart hh.1 hh.2 (by omega)
    omega
  · by_contra! hh
    exact hu.near u (by omega) (by omega) hh
  · tauto
  · tauto
  · tauto
  · tauto
  · tauto
  · by_contra! hh
    exact S.short_run hu hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem shape_order (hu : Clear c u) (z k w e m : ℕ) (h₁ : 3*k < w)
    (h₂ : w ≤ 3*k+3) (he : e ≤ 1)
    (hz : (z = 14 ∧ (w-e = 0 ∨ 6 < w-e)) ∨ z = 15 ∨
      (z = 16 ∧ 1 ≤ m ∧ m < w-e) ∨ (z = 17 ∧ 1 ≤ w-e)) :
    Fits (Patterns.read b c u w) (orderRow z k w e m) := by
  simp only [orderRow,cons,Patterns.read,Nat.add_zero,decide_eq_true_eq,Bool.false_eq_true,ite_false]
  by_cases hb : InSeq b u
  · right
    by_cases hf : InSeq c (2*u) ↔ e = 1
    · right
      obtain ⟨i,hi⟩ := hb
      obtain ⟨d,hd,hd',hn,first⟩ := S.gap hi hu
      have hw : k < d → (InSeq c (3*u+w) ↔ d+e=w) :=
        fun h => S.unique hi hn he hf (by omega) (by omega)
      have hy : ¬(∃ i, 1 ≤ i ∧ i < 1+k ∧ InSeq b (u+i)) → k < d := by
        intro h
        by_contra! h'
        exact h ⟨d,hd,by omega,i+1,hn⟩
      rcases hz with ⟨rfl,h⟩|rfl|⟨rfl,h,h'⟩|⟨rfl,h⟩
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false]
        by_contra hh
        have h₃ := not_or.mp hh
        have := (hw (hy h₃.2)).mp (not_not.mp h₃.1)
        omega
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false,ite_true]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have := (hw (hy hg)).mp (not_not.mp hc)
        exact hno ⟨i+1,by omega⟩
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have := (hw (hy hg)).mp (not_not.mp hc)
        exact first m h (by omega) (not_not.mp hno)
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false,ite_true]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have hh' := S.follows hi _ h (not_not.mp hno)
        have hh'' : w-e ≤ d := by
          by_contra! hl
          exact hg ⟨d,hd,by omega,i+1,hn⟩
        exact hc ((hw (by omega)).mpr (by omega))
    · left
      by_cases h : InSeq c (2*u) <;> split <;> first | assumption | exfalso; apply hf; simp [h]; omega
  exact Or.inl hb

theorem shape (hu : Clear c u) (z k w e m : ℕ) (h : legal z k w e m) :
    Fits (Patterns.read b c u w) (pattern z k w e m) := by
  unfold pattern
  unfold legal at h
  split
  · exact S.shape_short hu z w (by assumption)
  · rename_i hz
    rw [ite_eq_right hz] at h
    split
    · rename_i hz'
      rw [ite_eq_left hz'] at h
      simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false,Nat.zero_add]
      apply or_iff_not_imp_left.mpr
      intro hc
      obtain ⟨t,ht,ht'⟩ := S.parent hu h.1 h.2 (not_not.mp hc)
      exact ⟨t,Nat.zero_le _,by omega,ht'⟩
    · rename_i hz'
      rw [ite_eq_right hz'] at h
      exact S.shape_order hu z k w e m h.1 h.2.1 h.2.2.1 h.2.2.2

end Triple
end Kimberling
