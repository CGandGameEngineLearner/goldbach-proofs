import Mathlib
import Conjectures.Oeis.A085044.Reduction

/- SPDX-License-Identifier: Apache-2.0 -/

/- Layout -/

namespace Winter
open Finset Concrete FiveBox Simultaneous
abbrev Layer := Fin 5
def left (d : Bool) : Layer := if d then 1 else 3
def right (d : Bool) : Layer := if d then 2 else 4
def height (r : ℕ) (i : Layer) : ℕ := ![r,r-1,r+1,0,2*r] i
def dig (g : Word) (i : Layer) : Digit :=
  ![g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2] i
def node (g : Word) (i : Layer) : Node :=
  (i, ![g.2,(g.1,g.2.2),(g.1,g.2.1,g.2.2.2),
    (g.1,g.2.1,g.2.2.1,g.2.2.2.2),(g.1,g.2.1,g.2.2.1,g.2.2.2.1)] i)
abbrev Family := Layer → Digit → ℕ
def delta (W : Family) (g : Word) : ℕ := ∑ i : Layer, W i (dig g i)
def offset (r : ℕ) (W : Family) (g : Word) (j : Layer) : ℤ :=
  ∑ i : Layer, ((height r j:ℤ) - height r i) * (W i (dig g i):ℤ)
def raw (r : ℕ) (W : Family) (P O : ℕ) (g : Word) (j : Layer) : ℤ :=
  (O:ℤ) + (height r j:ℤ) * P + offset r W g j
def Exact (p e x : ℕ) : Prop := p^e ∣ x ∧ ¬p^(e+1) ∣ x

def qb (g : Word) (b : Blocks) (d : Bool) : ℕ :=
  if b.1 then
    (if d then FiveLayers.b2 else FiveLayers.b1)
      (row (dig g 3 b) (dig g 4 b) (dig g 1 b) (dig g 2 b))
  else (if d then FiveLayers.b1 else FiveLayers.b2)
      (row (dig g 1 b) (dig g 2 b) (dig g 3 b) (dig g 4 b))
def gap (g : Word) (d : Bool) := ∑ b : Blocks, FiveLayers.weight (qb g b d)

def fac (i : Layer) (e : ℕ) : ℕ := if i = 0 then 2*e+1 else e+1
def bank (i : Layer) : ℕ := if i = 0 then 3*11*29*31 else (2*5*7*17)^3
def ratio (i : Layer) (e : ℕ) : ℚ := (fac i e:ℚ) / fac i (1+e)

end Winter

/- Lattice -/

namespace Winter
open Finset Concrete FiveBox Simultaneous

theorem newPrimes (ι : Type) [Fintype ι] (N : ℕ) :
    ∃ f : ι → ℕ, Function.Injective f ∧ (∀ i, Nat.Prime (f i)) ∧ ∀ i, N < f i := by
  let e := Fintype.equivFin ι
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i => Nat.nth Nat.Prime (N+1+(e i).val),?_,fun _ => Nat.prime_nth_prime _,?_⟩
  · intro i j h
    exact e.injective (Fin.ext (Nat.add_left_cancel (mono.injective h)))
  · intro i
    exact lt_of_lt_of_le (by omega : N < N+1+(e i).val) (mono.id_le _)

theorem prescribed {ι : Type} [Fintype ι] (p : ι → ℕ)
    (inj : Function.Injective p) (pr : ∀ i, Nat.Prime (p i))
    (a m : ι → ℕ) :
    ∃ T : ℕ, ∀ i, T ≡ a i [MOD (p i)^(m i)] := by
  obtain ⟨t,h⟩ := Nat.chineseRemainderOfFinset a (fun i => (p i)^(m i)) univ
    (fun i _ => pow_ne_zero _ (pr i).ne_zero)
    (fun i _ j _ ne => Nat.coprime_pow_primes _ _ (pr i) (pr j) (mt (@inj i j) ne))
  exact ⟨t,fun i => h i (mem_univ i)⟩

theorem level_cap {r : ℕ} (hr : 3 < r) (i : Layer) : height r i ≤ 2*r := by
  fin_cases i <;> simp [height] <;> omega

theorem level_inj {r : ℕ} (hr : 3 < r) : Function.Injective (height r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [height] <;> omega

theorem dig_inj (g h : Word) (e : ∀ i, dig g i = dig h i) : g = h :=
  Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (Prod.ext (e 3) (e 4))))

theorem face (g h : Word) (j : Layer) :
    node g j = node h j ↔ ∀ i : Layer, i ≠ j → dig g i = dig h i := by
  have all : ∀ (f : Layer → Prop), (∀ i, f i) ↔ f 0 ∧ f 1 ∧ f 2 ∧ f 3 ∧ f 4 := by
    intro f
    constructor
    · exact fun t => ⟨t 0,t 1,t 2,t 3,t 4⟩
    · intro t i
      fin_cases i
      exact t.1
      exact t.2.1
      exact t.2.2.1
      exact t.2.2.2.1
      exact t.2.2.2.2
  rw [all]
  rcases g with ⟨u,a,b,c,d⟩
  rcases h with ⟨w,e,f,i,k⟩
  fin_cases j <;> simp [node,dig,Layer]

def fill (v : Node) : Word :=
  let a := v.2.1
  let b := v.2.2.1
  let c := v.2.2.2.1
  let d := v.2.2.2.2
  let z : Digit := fun _ => false
  ![(z,a,b,c,d),(a,z,b,c,d),(a,b,z,c,d),(a,b,c,z,d),(a,b,c,d,z)] v.1

theorem back (v : Node) : node (fill v) v.1 = v := by
  rcases v with ⟨j,a,b,c,d⟩
  fin_cases j <;> rfl

theorem offset_eq (r : ℕ) (W : Family) (g h : Word) (j : Layer)
    (e : node g j = node h j) : offset r W g j = offset r W h j := by
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i = j
  · rw [he,sub_self,zero_mul,zero_mul]
  · rw [(face _ _ _).mp e i he]

theorem height0 (r : ℕ) : height r 0 = r := rfl
theorem heightL (r : ℕ) (hr : 3 < r) (d : Bool) :
    height r (left d) + (if d then 1 else r) = r := by
  cases d <;> simp [height,left]
  omega
theorem heightR (r : ℕ) (d : Bool) :
    height r (right d) = r + (if d then 1 else r) := by
  cases d <;> simp [height,right]
  omega

end Winter

/- Frame -/

namespace Winter
open Finset Concrete FiveBox Simultaneous

theorem gap_term (g : Word) (d : Bool) (b : Blocks) :
    localW (if d then firstWeight else otherWeight) (if d then otherWeight else firstWeight)
      b (g.2.1 b) (g.2.2.1 b) (g.2.2.2.1 b) (g.2.2.2.2 b) = FiveLayers.weight (qb g b d) := by
  unfold localW qb
  cases d <;> cases h : b.1 <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem gap_eq (z : Word → Count) (g : Word) (d : Bool) :
    (words z).gap g d = gap g d := by
  have e := sum_congr (rfl : (univ : Finset Blocks) = univ) (fun b _ => gap_term g d b)
  cases d <;> exact e

theorem center_eq (z : Word → Count) (g : Word) :
    (words z).mid g = node g 0 := rfl
theorem left_eq (z : Word → Count) (g : Word) (d : Bool) :
    (words z).left g d = node g (left d) := by cases d <;> rfl
theorem right_eq (z : Word → Count) (g : Word) (d : Bool) :
    (words z).right g d = node g (right d) := by cases d <;> rfl

def step (r : ℕ) (d : Bool) : ℕ := if d then 1 else r
def rowExtra (j : Layer) : ℕ := if j = 0 ∨ j = 3 ∨ j = 4 then 1 else 0
def rCut (d : Bool) : ℕ := if d then 0 else 1

structure Frame (n : ℕ) where
  r : ℕ
  rp : r.Prime
  hr : 3 < r
  q : Blocks → ℕ
  iq : Function.Injective q
  pq : ∀ b, (q b).Prime
  lq : ∀ b, 2*r < q b
  B : Finset ℕ
  pr : ∀ p ∈ B, Nat.Prime p
  inc : n.primeFactors ⊆ B
  two : 2 ∈ B
  noR : r ∉ B
  noQ : ∀ b, q b ∉ B
  away : ∀ p : ℕ, p.Prime → p ∉ B → p ≠ r → (∀ b, p ≠ q b) → Fintype.card Node < p
  u : Blocks → Word → ℕ
  bit : Blocks → Word → Layer → ℕ
  zero : ∀ b g, bit b g 0 = 0
  bits : ∀ b g d, (bit b g (left d)+1)*(bit b g (right d)+1) = qb g b d
  D : Word → ℕ
  pos : ∀ g, 0 < D g
  z : Word → Count
  R : Word → Finset ℕ
  rprime : ∀ g, ∀ p ∈ R g, Nat.Prime p
  rbig : ∀ g, ∀ p ∈ R g, 2*r+1 < p
  sep : ∀ g, ∀ p ∈ R g, p ∉ B ∧ p ≠ r ∧ (∀ b, p ≠ q b)
  alone : ∀ g h, g ≠ h → Disjoint (R g) (R h)
  size : ∀ g, (R g).card = 113072 + cnt (z g)
  decomp : ∀ g, D g = (∏ b : Blocks, (q b)^(u b g)) * ∏ p ∈ R g, p
  shift : Node → ℕ
  inj : Function.Injective shift
  line : ∀ g i, (shift (node g i) : ℤ) = (shift (node g 0) : ℤ) +
    ((height r i : ℤ) - r) * (D g : ℤ)
  localB : ∀ p ∈ B, ∃ a, ∀ v : Node,
    Exact p (if v.1 = 0 then n.factorization p + 1 else 0) (a+shift v)
  localR : ∃ a, ∀ v : Node, Exact r (rowExtra v.1) (a+shift v)
  localQ : ∀ b, ∀ g i, Exact (q b) (u b g+bit b g i) (shift (node g i))
  isolated : ∀ g, ∀ p ∈ R g, ∀ v : Node, v ≠ node g v.1 →
    ¬ shift v ≡ shift (node g v.1) [MOD p]

end Winter

/- Indexed -/

namespace Winter
open Finset Concrete FiveBox Simultaneous
def part {n : ℕ} (F : Frame n) (p : ℕ) (j : Layer) (e c : ℕ) : ℕ :=
  if p ∈ F.B ∧ j = 0 then 3 else fac j (e-c)
def amount {n : ℕ} (F : Frame n) {I : Type} [Fintype I] (p : I → ℕ)
    (E : I → Node → ℕ) (C : I → Word → Bool → ℕ) (g : Word) (d : Bool) (i : Layer) : ℕ :=
  ∏ t : I, part F (p t) i (E t (node g i)) (C t g d)
end Winter

/- Funding -/

namespace Winter
open Finset Concrete FiveBox Simultaneous FiveBridge

variable {n : ℕ}
def pool (F : Frame n) : Finset ℕ := univ.biUnion F.R

def debit (F : Frame n) (p : ℕ) (g : Word) : ℕ := if p ∈ F.R g then 1 else 0

def funded (F : Frame n) (E : ℕ → Node → ℕ) (f : Node → ℕ) (g : Word) (i : Layer) :=
  (∏ p ∈ pool F, fac i (E p (node g i) - debit F p g)) * fac i (f (node g i))

structure Budget (F : Frame n) (H x y : ℕ) (label : Word → Triplet) where
  E : ℕ → Node → ℕ
  f : Node → ℕ
  high : ∀ p ∈ pool F, ∃ a : ℕ, ∀ v, Exact p (E p v) (a+F.shift v)
  fits : ∀ g, ∀ p ∈ F.R g, ∀ i, 1 ≤ E p (node g i)
  cen : ∀ g d, (3^F.B.card * 3^(eps d) * funded F E f g 0) * 3^(12336+cnt (F.z g)) =
      (u0 F.B.card H 113072 12336 * x) * 3^(eps d+2*(label g).1.val)
  ends : ∀ g d, (funded F E f g (left d) * funded F E f g (right d) *
      (∏ b : Blocks, qb g b d)) * 2^(12336+2*cnt (F.z g)) =
      w0 H 113072 12336 512 * y * 2^(gap g d + 2*atEnd (label g) d)

end Winter

/- BitValBase -/

namespace Winter.BitVal
open Finset Concrete FiveBox

/-- If just one summand has the smallest relevant exponent, its
    coefficient determines the valuation of the whole sum. -/
theorem one_term {q e a : ℕ} (hq : 0 < q) (he : e < 16)
    (W F : Layer → ℕ) (c : Layer → ℤ) (A : ℤ)
    (hw : ∀ i, W i ≡ q^(F i) [MOD q^16])
    (ha : (a : ℤ) = A + ∑ i : Layer, c i * (W i : ℤ))
    (hA : (q : ℤ)^16 ∣ A)
    (k : Layer) (hk : F k = e) (unit : ¬(q:ℤ) ∣ c k)
    (other : ∀ i, i ≠ k → c i = 0 ∨ e < F i) : Exact q e a := by
  have approx (i : Layer) : (q:ℤ)^(e+1) ∣ (W i : ℤ) - (q:ℤ)^(F i) := by
    have d := Nat.modEq_iff_dvd.mp (hw i).symm
    push_cast at d
    exact dvd_trans (pow_dvd_pow (q:ℤ) he) d
  have rem : (q:ℤ)^(e+1) ∣ ∑ i ∈ univ.erase k, c i * (W i : ℤ) := by
    apply dvd_sum
    intro i hi
    rcases other i (mem_erase.mp hi).1 with eq | lt
    · rw [eq,zero_mul]
      exact dvd_zero _
    · have d := dvd_add (approx i) (pow_dvd_pow (q:ℤ) lt)
      rw [sub_add_cancel] at d
      exact dvd_mul_of_dvd_right d _
  have rest : (q:ℤ)^(e+1) ∣ (a:ℤ) - c k*(q:ℤ)^e := by
    have b := approx k
    rw [hk] at b
    have t := dvd_add (dvd_add (dvd_trans (pow_dvd_pow (q:ℤ) he) hA) rem)
      (dvd_mul_of_dvd_right b (c k))
    rw [ha, ← sum_erase_add _ _ (mem_univ k)]
    convert t using 1
    ring
  have lo : (q:ℤ)^e ∣ (a:ℤ) := by
    have d := (pow_dvd_pow (q:ℤ) (Nat.le_succ e)).trans rest
    exact (dvd_sub_left (dvd_mul_left _ _)).mp d
  refine ⟨by exact_mod_cast lo,?_⟩
  intro hi
  have t : (q:ℤ)^(e+1) ∣ (a:ℤ) := by exact_mod_cast hi
  have b : (q:ℤ)^(e+1) ∣ c k*(q:ℤ)^e := (dvd_sub_right t).mp rest
  rw [pow_succ',mul_dvd_mul_iff_right (by positivity : (q:ℤ)^e ≠ 0)] at b
  exact unit b

theorem height_unit {r q : ℕ} (hr : 3 < r) (big : 2*r < q)
    (j i : Layer) (ne : i ≠ j) : ¬(q:ℤ) ∣ (height r j:ℤ) - height r i := by
  have small (l : Layer) : height r l ≤ 2*r := by
    fin_cases l <;> simp [height] <;> omega
  have diff : height r j ≠ height r i := by
    fin_cases i <;> fin_cases j <;> simp [height] at ne ⊢ <;> omega
  intro dv
  have hj := small j
  have hi := small i
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)
  omega

end Winter.BitVal

/- HighValBase -/

namespace Winter.HighVal
open Finset Concrete FiveBox

theorem split {n : ℕ} (F : Frame n) (g : Word) (p : ℕ) (hp : p ∈ F.R g) :
    ∃ d : ℕ, F.D g = p*d ∧ ¬p ∣ d := by
  let A := ∏ b : Blocks, (F.q b)^(F.u b g)
  let B := ∏ l ∈ (F.R g).erase p, l
  have pr := F.rprime g p hp
  have a : ¬p ∣ A := by
    intro dv
    obtain ⟨b,_,db⟩ := (pr.prime.dvd_finsetProd_iff (fun b => (F.q b)^(F.u b g))).mp dv
    exact (F.sep g p hp).2.2 b ((Nat.dvd_prime (F.pq b)).mp (pr.dvd_of_dvd_pow db) |>.resolve_left pr.ne_one)
  have b : ¬p ∣ B := by
    intro dv
    obtain ⟨l,hl,dl⟩ := (pr.prime.dvd_finsetProd_iff (fun l => l)).mp dv
    obtain ⟨ne,mem⟩ := mem_erase.mp hl
    exact ne.symm (((Nat.dvd_prime (F.rprime g l mem)).mp dl).resolve_left pr.ne_one)
  refine ⟨A*B,?_,fun dv => (pr.dvd_mul.mp dv).elim a b⟩
  rw [F.decomp, ← mul_prod_erase _ _ hp]
  unfold A B
  ring

theorem leading {p D a : ℕ} (hp : p.Prime)
    (hd : ∃ d : ℕ, D = p*d ∧ ¬p ∣ d)
    (c : ℤ) (hc : ¬(p:ℤ) ∣ c)
    (h : (p:ℤ)^2 ∣ (a:ℤ) - c*D) : Exact p 1 a := by
  obtain ⟨d,eq,nd⟩ := hd
  rw [eq,Nat.cast_mul,mul_left_comm c,sq] at h
  have lo : (p:ℤ) ∣ a :=
    (dvd_sub_left (dvd_mul_right _ _)).mp (dvd_trans (dvd_mul_right _ _) h)
  have hi : ¬(p:ℤ)*(p:ℤ) ∣ (a:ℤ) := by
    intro top
    have dv := (dvd_sub_right top).mp h
    have ppos : (0:ℤ) < p := by exact_mod_cast hp.pos
    rw [mul_dvd_mul_iff_left ppos.ne'] at dv
    have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    exact nd (by exact_mod_cast (pr.dvd_or_dvd dv).resolve_left hc)
  simp only [Exact,pow_one,show 1 + 1 = 2 from rfl,sq]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem force {p : ℕ} (hp : p.Prime) (e b : ℕ) :
    ∃ a : ℕ, Exact p e (a+b) := by
  have pos : 1 ≤ p^(e+1) := one_le_pow₀ hp.one_le
  have le : b ≤ p^(e+1)*b := le_mul_of_one_le_left (Nat.zero_le b) pos
  refine ⟨p^e + (p^(e+1)*b - b),?_⟩
  rw [add_assoc,Nat.sub_add_cancel le]
  have hit := dvd_mul_right (p^(e+1)) b
  refine ⟨dvd_add dvd_rfl (dvd_trans (pow_dvd_pow p (Nat.le_succ _)) hit),?_⟩
  intro top
  have d := (Nat.dvd_add_left hit).mp top
  exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self e)))
    (Nat.le_of_dvd (pow_pos hp.pos _) d)

theorem away {p a b c : ℕ} (pa : p ∣ a+b) (ne : ¬ c ≡ b [MOD p]) :
    Exact p 0 (a+c) := by
  simp only [Exact,pow_zero,one_dvd,zero_add,pow_one,true_and]
  intro pc
  exact ne (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
    ((Nat.modEq_zero_iff_dvd.mpr pc).trans (Nat.modEq_zero_iff_dvd.mpr pa).symm))

end Winter.HighVal

/- HighValues -/

namespace Winter
open Finset Concrete FiveBox Simultaneous

namespace HighVal

theorem profiles {n : ℕ} (F : Frame n) (g : Word) (p : ℕ) (hp : p ∈ F.R g)
    (t : Layer → ℕ) (single : ∀ i j, i ≠ j → t i = 0 ∨ t j = 0) :
    ∃ a : ℕ, ∀ i, Exact p (1+t i) (a+F.shift (node g i)) := by
  have pr := F.rprime g p hp
  have big := F.rbig g p hp
  have hr := F.hr
  have hd := HighVal.split F g p hp
  by_cases all : ∀ i, t i = 0
  · let b := F.shift (node g 0)
    let a := (F.r+1)*F.D g + (p^2*b-b)
    have le : b ≤ p^2*b := le_mul_of_one_le_left (Nat.zero_le b) (one_le_pow₀ pr.one_le)
    have eq : a+F.shift (node g 0) = (F.r+1)*F.D g + p^2*F.shift (node g 0) := by
      unfold a
      rw [add_assoc,Nat.sub_add_cancel le]
    have eqZ := congrArg (fun u : ℕ => (u:ℤ)) eq
    push_cast at eqZ
    refine ⟨a,fun i => ?_⟩
    rw [all i,add_zero]
    have short : height F.r i ≤ 2*F.r := by
      fin_cases i <;> simp [height] <;> omega
    have unit : ¬p ∣ height F.r i + 1 := fun h => by
      have := Nat.le_of_dvd (Nat.succ_pos _) h
      omega
    apply leading pr hd ((height F.r i:ℤ)+1) (by exact_mod_cast unit)
    refine ⟨(F.shift (node g 0):ℤ),?_⟩
    rw [Nat.cast_add]
    linear_combination eqZ + F.line g i
  push Not at all
  obtain ⟨k,nz⟩ := all
  obtain ⟨a,h⟩ := force pr (1+t k) (F.shift (node g k))
  refine ⟨a,fun i => ?_⟩
  by_cases ik : i = k
  · subst i
    exact h
  rw [(single k i (Ne.symm ik)).resolve_left nz,add_zero]
  apply leading pr hd ((height F.r i:ℤ) - height F.r k)
    (BitVal.height_unit F.hr (by omega) i k (Ne.symm ik))
  have h2 := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ 1+t k)) h.1
  have eq : ((a+F.shift (node g i):ℕ):ℤ) -
      ((height F.r i:ℤ) - height F.r k)*F.D g = ((a+F.shift (node g k):ℕ):ℤ) := by
    rw [Nat.cast_add,Nat.cast_add]
    linear_combination F.line g i - F.line g k
  rw [eq]
  exact_mod_cast h2

end HighVal

theorem high_profile {n : ℕ} (F : Frame n) (g : Word) (p : ℕ) (hp : p ∈ F.R g)
    (t : Layer → ℕ) (single : ∀ i j, i ≠ j → t i = 0 ∨ t j = 0)
    (divs : ∀ i, fac i (1+t i) ∣ bank i) :
    ∃ (E : Node → ℕ) (a : ℕ), (∀ v, Exact p (E v) (a+F.shift v)) ∧
      (∀ i, E (node g i) = 1+t i) ∧
      ∀ v, fac v.1 (E v) ∣ bank v.1 := by
  classical
  obtain ⟨a,h⟩ := HighVal.profiles F g p hp t single
  let E := fun v : Node => if v = node g v.1 then 1+t v.1 else 0
  refine ⟨E,a,?_,?_,?_⟩
  · intro v
    unfold E
    split
    next hv =>
      have hv' := h v.1
      rw [← hv] at hv'
      exact hv'
    next hv =>
      have pd := dvd_trans (dvd_pow_self p (by omega : 1+t v.1 ≠ 0)) (h v.1).1
      exact HighVal.away pd (F.isolated g p hp v hv)
  · intro i
    exact ite_eq_left (show node g i = node g (node g i).1 from rfl)
  · intro v
    unfold E
    split
    · exact divs v.1
    · have f : fac v.1 0 = 1 := by unfold fac; split <;> rfl
      rw [f]
      exact one_dvd _

theorem fresh_profile (S : Node → ℕ) (hi : Function.Injective S) (v : Node)
    (p : ℕ) (pr : p.Prime) (big : ∀ u, S u+1 < p) (e : ℕ) :
    ∃ a : ℕ, ∀ u, Exact p (if u = v then e else 0) (a+S u) := by
  by_cases zero : e = 0
  · subst e
    refine ⟨1,fun u => ?_⟩
    simp only [ite_self,Exact,pow_zero,one_dvd,zero_add,pow_one,true_and]
    intro d
    have le := Nat.le_of_dvd (by omega : 0 < 1 + S u) d
    have lt := big u
    omega
  obtain ⟨a,h⟩ := HighVal.force pr e (S v)
  refine ⟨a,fun u => ?_⟩
  by_cases uv : u = v
  · subst u
    rw [ite_eq_left rfl]
    exact h
  rw [ite_eq_right uv]
  refine HighVal.away (dvd_trans (dvd_pow_self p zero) h.1) ?_
  intro eq
  have lu := big u
  have lv := big v
  have same : S u % p = S v % p := eq
  rw [Nat.mod_eq_of_lt (by omega : S u < p),Nat.mod_eq_of_lt (by omega : S v < p)] at same
  exact uv (hi same)

end Winter
