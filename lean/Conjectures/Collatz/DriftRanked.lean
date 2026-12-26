import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Conjectures.Collatz.PeakLog
import Conjectures.Collatz.PeakHarmonic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Order.Interval.Finset.Fin


-- Orbit definitions from the verified Goldbach Proofs module
-- Conjectures.Collatz.RidgeMoment, adapted to keep rational directions.
namespace Ranked26
open Finset
private def T0 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X0 : ℕ → ℕ → ℕ := fun t x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T0 y) t

private def O0 : ℕ → ℕ → Finset ℕ := fun t x =>
  (Finset.range t).filter (fun i => X0 i x % 2 = 1)

private def W0 : ℕ → ℕ → ℕ := fun t x => (O0 t x).card

private def C0 : ℕ → ℕ → Prop := fun x A =>
  0 < x ∧ 0 < A ∧ X0 A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X0 j x ≠ x

private noncomputable def a0 : ℝ := Real.log 3 / Real.log 2

private noncomputable def D0 : ℕ → ℕ → ℝ := fun A x =>
  (A : ℝ) - a0 * (W0 A x : ℝ)

private def Btm0 : ℕ → ℕ → Prop := fun x A =>
  C0 x A ∧ ∀ i < A, x ≤ X0 i x

private def Cy0 : ℕ × ℕ → Prop := fun z => Btm0 z.1 z.2

private def K0 : ℕ × ℕ → ℕ := fun z => W0 z.2 z.1

private noncomputable def d0 : ℕ × ℕ → ℝ := fun z => D0 z.2 z.1

private def g0 : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K0 z)


def den (z : ℕ × ℕ) := K0 z / g0 z
def num (z : ℕ × ℕ) := z.2 / g0 z
def dir (z : ℕ × ℕ) := (num z, den z)
noncomputable def err (b : ℕ × ℕ) : ℝ := (b.1:ℝ) - a0 * b.2
noncomputable def piece (z : ℕ × ℕ) : ℝ :=
  (z.1 : ℝ) ^ (1 / 20 : ℝ) * (g0 z : ℝ) * (d0 z / (g0 z : ℝ)) ^ (1 / 20 : ℝ)
noncomputable def Wt (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : ℝ :=
  ∑ z ∈ S.filter (fun z => dir z = b), piece z

end Ranked26

-- Periodic-point estimates adapted from the verified Goldbach Proofs sources
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/PeakPoints.lean
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/RidgeMoment.lean
-- We only need the dyadic estimate and disjointness of periodic points.
namespace Ranked26

open Finset

namespace Itinerary

/-- A length-n residue word in an affine process with unit slopes
determines the initial state modulo the nth power of the base.
The transition rules may change with time. -/
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x % d) * U i x + b i (U i x % d))
    {n x y : ℕ} (word : ∀ i < n, U i x % d = U i y % d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)

def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)

theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

end Itinerary

open Real

/-- Bernoulli generating function bound for any injective binary encoding. -/
private lemma binaryMoment {s : Finset ℕ} (t : ℕ) (f : ℕ → Finset ℕ)
    (inside : ∀ x ∈ s, f x ⊆ range t) (inj : Set.InjOn f s)
    (b : ℝ) (hb : 0 ≤ b) : (∑ x ∈ s, b^(f x).card) ≤ (1+b)^t := by
  calc
    _ = ∑ v ∈ s.image f, b^v.card :=
      (sum_image (f := fun v => b^v.card) inj).symm
    _ ≤ ∑ v ∈ (range t).powerset, b^v.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hb _)
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (inside x hx)
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => b) (range t)).symm

private lemma radicalRate :
    1 < (1 + √3) / √2 ∧ ((1 + √3) / √2)^20 < (2:ℝ)^19 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : √3 ≤ 17321 / 10000 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),a]
    norm_num
  constructor
  · rw [one_lt_div (by positivity)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sqrt_nonneg 3])
  · have e : ((1+√3)/√2)^2 = 2+√3 := by
      rw [div_pow,b]
      nlinarith
    rw [show 20 = 2*10 from rfl, pow_mul, e]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add_right hc 2) 10)
    norm_num

private lemma comparePowers (t w : ℕ) (h : 2^t < 4 * 3^w) : (√2)^t ≤ 2 * (√3)^w := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
    pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num
  exact_mod_cast h.le

private lemma tailBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t)) := by
  intro T U O W
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
    have a := mem_Icc.mp (mem_filter.mp hx).1
    have b := mem_Icc.mp (mem_filter.mp hy).1
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment := binaryMoment t (O t) (fun _ _ => filter_subset _ _) inj (√3) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change S.card * (√2)^t ≤ _
  calc
    _ = ∑ _x ∈ S, (√2)^t := by simp
    _ ≤ ∑ x ∈ S, 2 * (√3)^(O t x).card :=
      sum_le_sum fun x hx => comparePowers _ _ (mem_filter.mp hx).2
    _ = 2 * ∑ x ∈ S, (√3)^(O t x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (by norm_num) moment (by positivity) (by positivity)

open Finset

/-- Two-sided growth with rounded odd steps.  The correction in the
upper estimate is at most half the multiplicative growth minus one half. -/
private lemma trajectoryBounds (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T (U j x))
    (n x : ℕ) :
    let k := ((range n).filter fun i => U i x % 2 = 1).card
    3^k * x ≤ 2^n * U n x ∧ 2^n * (2*U n x + 1) ≤ 3^k * (2*x + 2^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (range n).filter fun i => U i x % 2 = 1
    let m := 3^s.card
    have hm : 1 ≤ m := by unfold m; exact Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^n) hm
    have a : m*x ≤ 2^n*U n x := ih.1
    have b : 2^n*(2*U n x+1) ≤ m*(2*x+2^n) := ih.2
    have mem : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : U n x % 2 = 1
    · have e : 2 * T (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]

private theorem localPeakBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧ ∀ t : ℕ, ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ per x) → (s.card : ℝ) ≤ c * r ^ t)) := by
  intro T U per
  obtain ⟨r, hr, rate, tail⟩ := tailBound
  let c := 4*r/(r-1)
  have rp : 0 < r := by linarith
  have cp : 0 < c := div_pos (by positivity) (by linarith)
  have eq : c*(r-1) = 4*r := div_mul_cancel₀ _ (by linarith)
  have it (k x) : U k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change T (U k x) = _
      rw [ih, Function.iterate_succ_apply']
  have perm (k) : Set.BijOn (U k) {x | per x} {x | per x} := by
    have e : {x | per x} = Function.periodicPts T := by
      ext x
      simp only [Set.mem_ofPred_eq,per,it,Function.mem_periodicPts,Function.IsPeriodicPt,
        Function.IsFixedPt]
    rw [e,show U k = T^[k] from funext (it k)]
    exact (Function.bijOn_periodicPts T).iterate k
  have pos (k x) (hp : 0 < x) : 0 < U k x := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      change 0 < (if U k x % 2 = 0 then U k x / 2 else (3*U k x + 1)/2)
      split <;> omega
  refine ⟨r,c,hr,rate,cp,?_⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have one : s.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have a := hs x hx
      have b := hs y hy
      simp only [pow_zero] at a b
      omega
    rw [pow_zero,mul_one]
    apply le_trans (b := (1:ℝ)) (by exact_mod_cast one)
    exact (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  | succ n ih =>
    intro s hs
    let t := n+1
    let W x := ((range t).filter fun i => U i x % 2 = 1).card
    let bad x := 2^t < 4*3^(W x)
    let good := s.filter fun x => ¬ bad x
    have a : ((s.filter bad).card : ℝ) ≤ 4*r^t := by
      apply le_trans _ (tail t)
      norm_cast
      apply card_le_card
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs x h).1,(hs x h).2.1⟩,hb⟩
    have b : (good.card : ℝ) ≤ c*r^n := by
      have hp : (good : Set ℕ) ⊆ {x | per x} := fun x h => (hs x (mem_filter.mp h).1).2.2
      rw [← card_image_iff.mpr ((perm t).injOn.mono hp)]
      apply ih
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx',lo⟩ := mem_filter.mp hx
      obtain ⟨p,u,q⟩ := hs x hx'
      refine ⟨pos t x p,?_,(perm t).mapsTo q⟩
      have tr : 2^t*(2*U t x+1) ≤ 3^(W x)*(2*x+2^t) :=
        (trajectoryBounds T U (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t x).2
      have ub : 4 * 3^(W x) ≤ 2^t := Nat.le_of_not_gt lo
      have e : 2^t*(2*U t x+1) ≤ 2^t*2^t := calc
        _ ≤ _ := tr
        _ ≤ 3^(W x)*(4*2^t) := Nat.mul_le_mul_left _ (by change x ≤ 2^t at u; omega)
        _ = 4*3^(W x)*2^t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ub
      have v := Nat.le_of_mul_le_mul_left e (by positivity)
      rw [show 2^t = 2^n * 2 from pow_succ 2 n] at v
      omega
    rw [← card_filter_add_card_filter_not (s := s) bad, Nat.cast_add]
    apply le_trans (add_le_add a b)
    unfold t
    rw [pow_succ]
    nlinarith only [congrArg (· * r^n) eq]

private lemma T0_pos {y : ℕ} (hy : 0 < y) : 0 < T0 y := by
  unfold T0
  split_ifs with h
  · have h2 : 2 ≤ y := by omega
    exact Nat.div_pos (by omega) (by norm_num)
  · have h4 : 4 ≤ 3 * y + 1 := by omega
    exact Nat.div_pos (by omega) (by norm_num)

private lemma X0_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < X0 t x := by
  induction t with
  | zero => simpa [X0] using hx
  | succ t ih =>
    change 0 < T0 (X0 t x)
    exact T0_pos ih

private lemma X0_zero (x : ℕ) : X0 0 x = x := rfl

private lemma X0_succ (t x : ℕ) : X0 (t + 1) x = T0 (X0 t x) := rfl

private lemma X0_add (m n x : ℕ) : X0 (m + n) x = X0 n (X0 m x) := by
  induction n with
  | zero => simp [X0]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, X0_succ, ih]
    change T0 (X0 n (X0 m x)) = X0 (n + 1) (X0 m x)
    rw [X0_succ]

private lemma X0_mul_period {x A : ℕ} (h : X0 A x = x) (q : ℕ) :
    X0 (q * A) x = x := by
  induction q with
  | zero => simp [X0]
  | succ q ih =>
    have hq : (q + 1) * A = q * A + A := by ring
    rw [hq, X0_add, ih, h]

private lemma X0_shift {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 (n + A) x = X0 n x := by
  induction n with
  | zero => simpa [X0] using h
  | succ n ih =>
    have hn : n + 1 + A = (n + A) + 1 := by omega
    rw [hn, X0_succ, ih, ← X0_succ]

private lemma X0_mod_period {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 n x = X0 (n % A) x := by
  have hmain : ∀ q r : ℕ, X0 (q * A + r) x = X0 r x := by
    intro q r
    induction q with
    | zero => simp [X0]
    | succ q ih =>
      have hq : (q + 1) * A + r = (q * A + r) + A := by ring
      rw [hq, X0_shift h, ih]
  have hcomm : n / A * A + n % A = n := by
    have := Nat.div_add_mod n A
    have hc : n / A * A = A * (n / A) := by ring
    omega
  calc X0 n x = X0 (n / A * A + n % A) x := by rw [hcomm]
    _ = X0 (n % A) x := hmain (n / A) (n % A)

private lemma btm_ge {x A : ℕ} (h : Btm0 x A) (n : ℕ) : x ≤ X0 n x := by
  rw [X0_mod_period h.1.2.2.1 n]
  by_cases hn : n % A = 0
  · rw [hn]
    simp [X0]
  · exact h.2 (n % A) (Nat.mod_lt n h.1.2.1)

private lemma cycle_state_inj {x A : ℕ} (h : Btm0 x A) :
    Set.InjOn (fun i => X0 i x) (↑(Finset.range A) : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  change X0 i x = X0 j x at heq
  have hmin := h.1.2.2.2
  have hret := h.1.2.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : X0 (i + (A - j)) x = x := by
      have h1 : X0 (i + (A - j)) x = X0 (A - j) (X0 i x) := X0_add i (A - j) x
      have h2 : X0 (j + (A - j)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hj), hret]
      rw [h1, heq, ← X0_add]
      exact h2
    exact hmin (i + (A - j)) (by omega) (by omega) he
  · have he : X0 (j + (A - i)) x = x := by
      have h1 : X0 (j + (A - i)) x = X0 (A - i) (X0 j x) := X0_add j (A - i) x
      have h2 : X0 (i + (A - i)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hi), hret]
      rw [h1, ← heq, ← X0_add]
      exact h2
    exact hmin (j + (A - i)) (by omega) (by omega) he

private lemma period_unique {x A A' : ℕ} (h : C0 x A) (h' : C0 x A') : A = A' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h'.2.2.2 A h.2.1 hlt h.2.2.1
  · exact h.2.2.2 A' h'.2.1 hgt h'.2.2.1

private lemma cycle_min_eq {x A x' A' : ℕ} (h : Btm0 x A) (h' : Btm0 x' A')
    {i j : ℕ} (hi : i < A) (hj : j < A') (heq : X0 i x = X0 j x') : x = x' := by
  have e1 : x' = X0 (i + (A' - j)) x := by
    have h'1 : X0 (A' - j) (X0 j x') = x' := by
      rw [← X0_add j (A' - j), Nat.add_sub_of_le (le_of_lt hj), h'.1.2.2.1]
    calc x' = X0 (A' - j) (X0 j x') := h'1.symm
      _ = X0 (A' - j) (X0 i x) := by rw [← heq]
      _ = X0 (i + (A' - j)) x := (X0_add i (A' - j) x).symm
  have e2 : x = X0 (j + (A - i)) x' := by
    have h1 : X0 (A - i) (X0 i x) = x := by
      rw [← X0_add i (A - i), Nat.add_sub_of_le (le_of_lt hi), h.1.2.2.1]
    calc x = X0 (A - i) (X0 i x) := h1.symm
      _ = X0 (A - i) (X0 j x') := by rw [heq]
      _ = X0 (j + (A - i)) x' := (X0_add j (A - i) x').symm
  have hle1 : x ≤ x' := by rw [e1]; exact btm_ge h (i + (A' - j))
  have hle2 : x' ≤ x := by rw [e2]; exact btm_ge h' (j + (A - i))
  omega

private lemma cycle_D_pos {x A : ℕ} (hC : C0 x A) : 0 < D0 A x := by
  have hx1 : 1 ≤ x := hC.1
  have hA : 0 < A := hC.2.1
  have hXA : X0 A x = x := hC.2.2.1
  have hph := Conjectures.Collatz.PeakHarmonic
  dsimp only at hph
  have h := hph x A hx1 hA hXA
  exact h.1

private lemma cycle_log (x A : ℕ) (hC : C0 x A) :
    D0 A x * Real.log 2 = ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := by
  have hx : 1 ≤ x := hC.1
  have hret : X0 A x = x := hC.2.2.1
  have hpl := Conjectures.Collatz.PeakLog
  dsimp only at hpl
  have h0 := hpl x A hx
  have h : Real.log (X0 A x : ℝ) - Real.log (x : ℝ) + D0 A x * Real.log 2 =
      ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := h0
  rw [hret] at h
  have hzero : Real.log (x : ℝ) - Real.log (x : ℝ) = 0 := by ring
  rw [hzero, zero_add] at h
  exact h


private lemma geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ t ∈ Finset.range L, q ^ t ≤ 1 / (1 - q) := by
  have h1 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t = 1 - q ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h2 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t ≤ 1 := by
    rw [h1]
    have : 0 ≤ q ^ L := pow_nonneg hq0 L
    linarith
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  linarith [mul_comm (1 - q) (∑ t ∈ Finset.range L, q ^ t)]

private lemma sum_rpow_le_of_periodic :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Finset ℕ,
      (∀ y ∈ Y, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y) →
      ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ C := by
  have hpp := localPeakBound
  dsimp only at hpp
  obtain ⟨r, c, hr1, hr20, hcpos, hcount⟩ := hpp
  have hcount' : ∀ t : ℕ, ∀ s : Finset ℕ,
      (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ ∃ k : ℕ, 0 < k ∧ X0 k x = x) →
      (s.card : ℝ) ≤ c * r ^ t := by
    intro t s hs
    apply hcount t s
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    exact ⟨h1, h2, h3⟩
  have hrpos : 0 < r := by linarith
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (19/20 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let q : ℝ := r * (2 : ℝ) ^ (-(19/20 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have h2pow : ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 = (2 : ℝ) ^ 19 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (19/20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq1 : q < 1 := by
    have hpow : r ^ 20 < ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 := by
      rw [h2pow]
      exact hr20
    have hrlt : r < (2 : ℝ) ^ (19/20 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 20 h2p.le hpow
    have hqeq : q = r / (2 : ℝ) ^ (19/20 : ℝ) := by
      dsimp [q]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [hqeq, div_lt_one h2p]
    exact hrlt
  have hCpos : 0 < c * r / (1 - q) := by positivity
  refine ⟨c * r / (1 - q), hCpos, ?_⟩
  intro Y hY
  let B := Y.sup id
  let L := Nat.log2 B + 1
  let sh : ℕ → Finset ℕ := fun t => Y.filter (fun y => 2 ^ t ≤ y ∧ y < 2 ^ (t + 1))
  have hBL : B < 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
    rw [← Nat.log2_eq_log_two] at h
    simpa [L] using h
  have hYeq : Y = (Finset.range L).biUnion sh := by
    apply Finset.Subset.antisymm
    · intro y hy
      have hyB : y ≤ B := Finset.le_sup (f := id) hy
      have hypos : 0 < y := (hY y hy).1
      have hyL : y < 2 ^ L := lt_of_le_of_lt hyB hBL
      have hlow : 2 ^ (Nat.log2 y) ≤ y := Nat.log2_self_le (by omega)
      have hhigh : y < 2 ^ ((Nat.log2 y) + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
        rwa [← Nat.log2_eq_log_two] at h
      have hltL : Nat.log2 y < L := by
        by_contra hge
        have hge' : L ≤ Nat.log2 y := by omega
        have h2 := (Nat.le_log2 (n := y) (k := L) (by omega)).mp hge'
        omega
      exact Finset.mem_biUnion.mpr ⟨Nat.log2 y, Finset.mem_range.mpr hltL,
        Finset.mem_filter.mpr ⟨hy, hlow, hhigh⟩⟩
    · intro y hy
      obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hyt).1
  have hdisj : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint sh := by
    intro t ht s hs hne
    show Disjoint (sh t) (sh s)
    rw [Finset.disjoint_left]
    intro y hyt hys
    simp only [Finset.mem_coe, Finset.mem_range] at ht hs
    simp only [sh, Finset.mem_filter] at hyt hys
    rcases lt_or_gt_of_ne hne with hts | hst
    · have h1 : 2 ^ (t + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_eq : ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) =
      ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := by
    conv_lhs => rw [hYeq]
    exact Finset.sum_biUnion hdisj
  have hconv : ∀ t : ℕ, ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
    intro t
    have h1 : ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = (2 : ℝ) ^ ((t : ℝ) * (-(19/20 : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num)]
    have h2 : ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t = (2 : ℝ) ^ ((-(19/20 : ℝ)) * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(19/20 : ℝ))) t, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    congr 1
    ring
  have hshell : ∀ t ∈ Finset.range L,
      ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ c * r * q ^ t := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    have hcard : ((sh t).card : ℝ) ≤ c * r ^ (t + 1) := by
      apply hcount' (t + 1) (sh t)
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      obtain ⟨hy1, hper⟩ := hY y hyY
      refine ⟨by omega, ?_, hper⟩
      have : y < 2 ^ (t + 1) := (Finset.mem_filter.mp hy).2.2
      omega
    have hterm : ∀ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      intro y hy
      have h2t : (2 : ℝ) ^ t ≤ (y : ℝ) := by
        have h : 2 ^ t ≤ y := (Finset.mem_filter.mp hy).2.1
        exact_mod_cast h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hle : (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos h2t (by norm_num)
      rwa [hconv t] at hle
    have hsum_term : ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤
        ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      have := Finset.sum_le_sum (fun y hy => hterm y hy)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hmono : c * r ^ (t + 1) ≤ c * r ^ (t + 1) := le_refl _
    calc ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ))
        ≤ ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := hsum_term
      _ ≤ (c * r ^ (t + 1)) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = c * r * q ^ t := by
          dsimp [q]
          rw [pow_succ, mul_pow]
          ring
  calc ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ))
      = ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := hsum_eq
    _ ≤ ∑ t ∈ Finset.range L, c * r * q ^ t := Finset.sum_le_sum hshell
    _ = c * r * ∑ t ∈ Finset.range L, q ^ t := by rw [Finset.mul_sum]
    _ ≤ c * r * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left (geom_range_le hq0 hq1 L) (by positivity)
    _ = c * r / (1 - q) := by ring


theorem periodicWeight :
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
      ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, (X0 i z.1:ℝ) ^ (-(19/20):ℝ) ≤ V := by
  obtain ⟨Cm, hCmpos, hCm⟩ := sum_rpow_le_of_periodic
  refine ⟨Cm, hCmpos, ?_⟩
  intro S hS
  have hdouble : ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) ≤ Cm := by
    let I : Finset ((z : ℕ × ℕ) × ℕ) := S.sigma (fun z => O0 z.2 z.1)
    let phi : ((z : ℕ × ℕ) × ℕ) → ℕ := fun x => X0 x.2 x.1.1
    let psi : ℕ → ℝ := fun y => (y : ℝ) ^ (-(19/20 : ℝ))
    have hsum1 : ∑ x ∈ I, psi (phi x) =
        ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
      have := Finset.sum_sigma S (fun z : ℕ × ℕ => O0 z.2 z.1) (fun x => psi (phi x))
      simpa [I, psi, phi] using this
    have hinj : Set.InjOn phi ↑I := by
      intro x hx y hy heq
      obtain ⟨z, i⟩ := x
      obtain ⟨z', j⟩ := y
      simp only [Finset.mem_coe, I, Finset.mem_sigma] at hx hy
      obtain ⟨hzS, hiO⟩ := hx
      obtain ⟨hz'S, hjO⟩ := hy
      have hi : i < z.2 := Finset.mem_range.mp (Finset.mem_filter.mp hiO).1
      have hj : j < z'.2 := Finset.mem_range.mp (Finset.mem_filter.mp hjO).1
      have hBz : Btm0 z.1 z.2 := hS z hzS
      have hBz' : Btm0 z'.1 z'.2 := hS z' hz'S
      have heq' : X0 i z.1 = X0 j z'.1 := heq
      have hxeq : z.1 = z'.1 := cycle_min_eq hBz hBz' hi hj heq'
      have hAeq : z.2 = z'.2 := by
        rw [← hxeq] at hBz'
        exact period_unique hBz.1 hBz'.1
      have hzz : z = z' := by
        cases z; cases z'; simp_all
      subst hzz
      have hij : i = j := by
        apply cycle_state_inj hBz
        · simp [hi]
        · simp [hj]
        · exact heq'
      subst hij
      rfl
    have hYper : ∀ y ∈ I.image phi, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y := by
      intro y hy
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, i⟩ := x
      simp only [I, Finset.mem_sigma] at hxI
      obtain ⟨hzS, hiO⟩ := hxI
      have hBz : Btm0 z.1 z.2 := hS z hzS
      obtain ⟨hzCo, hminz⟩ := hBz
      have hx0 : 0 < z.1 := hzCo.1
      have hA0 : 0 < z.2 := hzCo.2.1
      have hret0 : X0 z.2 z.1 = z.1 := hzCo.2.2.1
      refine ⟨X0_pos hx0 i, ⟨z.2, hA0, ?_⟩⟩
      change X0 z.2 (X0 i z.1) = X0 i z.1
      have h1 : X0 z.2 (X0 i z.1) = X0 (i + z.2) z.1 := (X0_add i z.2 z.1).symm
      have h2 : X0 (i + z.2) z.1 = X0 (z.2 + i) z.1 := by rw [Nat.add_comm]
      have h3 : X0 (z.2 + i) z.1 = X0 i (X0 z.2 z.1) := X0_add z.2 i z.1
      rw [h1, h2, h3, hret0]
    calc ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)
        = ∑ x ∈ I, psi (phi x) := hsum1.symm
      _ = ∑ y ∈ I.image phi, psi y := (Finset.sum_image hinj).symm
      _ ≤ Cm := hCm (I.image phi) hYper
  exact hdouble

end Ranked26

namespace Ranked26
open Finset

private theorem firstPos (b : ℕ × ℕ) (h : 0 < err b) : 0 < b.1 := by
  have ha : 0 ≤ a0 := div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  have h' := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) b.2)
  have e : (0 : ℝ) < b.1 := by unfold err at h; linarith only [h,h']
  exact_mod_cast e

private theorem same {b c : ℕ × ℕ} (hb : b.1.Coprime b.2) (hc : c.1.Coprime c.2)
    (hp : 0 < err b) (_hq : 0 < err c)
    (e : b.1 * c.2 = c.1 * b.2) : b = c := by
  have h1 : b.1 ∣ c.1 := hb.dvd_of_dvd_mul_right (e ▸ dvd_mul_right b.1 c.2)
  have h2 : c.1 ∣ b.1 := hc.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right c.1 b.2)
  have he := Nat.dvd_antisymm h1 h2
  rw [← he] at e
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (firstPos b hp) e.symm)

theorem pack {R : ℕ} (hR : 0 < R) (S : Finset (ℕ × ℕ)) (t : ℝ) (ht : 0 < t)
    (h : ∀ b ∈ S, b.1.Coprime b.2 ∧ b.2 ≤ R ∧ 0 < err b ∧ err b ≤ t) :
    (S.card:ℝ) ≤ 1 + 4*(R:ℝ)*t := by
  let L := 4*(R:ℝ)*t
  let d := fun b : ℕ × ℕ => (R:ℝ)*err b + t * b.2
  let f := fun b => L * ((R:ℝ)*err b) / d b
  have bound {b} (hb : b ∈ S) : 0 < d b ∧ d b ≤ 2*(R:ℝ)*t := by
    obtain ⟨_,h₁,h₂,h₃⟩ := h b hb
    have h₀ : (b.2:ℝ) ≤ R := by exact_mod_cast h₁
    unfold d
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left h₀ ht.le]⟩
  have hf {b} (hb : b ∈ S) : 0 ≤ f b ∧ f b ≤ L := by
    have e := (bound hb).1
    have he := (h b hb).2.2.1
    have hl : 0 < L := by unfold L; positivity
    unfold f
    refine ⟨by positivity, (div_le_iff₀ e).mpr (mul_le_mul_of_nonneg_left ?_ hl.le)⟩
    exact le_add_of_nonneg_right (by positivity)
  have shift {b c} (hb : b ∈ S) (hc : c ∈ S) (e : b.1 * c.2 < c.1 * b.2) :
      ⌊f b⌋₊ < ⌊f c⌋₊ := by
    have e' : (b.1:ℝ)*c.2 + 1 ≤ (c.1:ℝ)*b.2 := by exact_mod_cast e
    have det : 1 ≤ err c * b.2 - err b * c.2 := by unfold err; linarith only [e']
    have bd := mul_le_mul (bound hb).2 (bound hc).2 (bound hc).1.le (by positivity)
    have step : 1 ≤ f c - f b := by
      rw [show f c - f b =
        L * (R:ℝ)*t*(err c * b.2 - err b * c.2) / (d b * d c) by
          unfold f
          rw [div_sub_div _ _ (bound hc).1.ne' (bound hb).1.ne']
          unfold d
          ring]
      apply (le_div_iff₀ (mul_pos (bound hb).1 (bound hc).1)).mpr
      rw [one_mul]
      calc
        _ ≤ _ := bd
        _ = L * (R:ℝ)*t * 1 := by unfold L; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left det (by unfold L; positivity)
    by_contra! contra
    have hcast : (⌊f c⌋₊:ℝ) ≤ ⌊f b⌋₊ := by exact_mod_cast contra
    linarith only [step,Nat.floor_le (hf hb).1,Nat.lt_floor_add_one (f c),hcast]
  have inj : Set.InjOn (fun b => ⌊f b⌋₊) S := by
    intro b hb c hc e
    rcases lt_trichotomy (b.1*c.2) (c.1*b.2) with lt|eq|gt
    · exact False.elim ((shift hb hc lt).ne e)
    · exact same (h _ hb).1 (h _ hc).1 (h _ hb).2.2.1 (h _ hc).2.2.1 eq
    · exact False.elim ((shift hc hb gt).ne e.symm)
  have card : S.card ≤ ⌊L⌋₊ + 1 := by
    rw [← card_image_of_injOn inj, ← card_range (⌊L⌋₊+1)]
    apply card_le_card
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf hb).2))
  change (S.card : ℝ) ≤ 1 + L
  have hc : (S.card:ℝ) ≤ (⌊L⌋₊:ℝ)+1 := by exact_mod_cast card
  linarith only [hc,Nat.floor_le (by unfold L; positivity : 0 ≤ L)]

end Ranked26


namespace Ranked26
open Finset

theorem ranked {R n : ℕ} (hR : 0 < R) (f : ℕ → ℕ × ℕ) (wt : (ℕ × ℕ) → ℝ)
    (h : ∀ i < n, (f i).1.Coprime (f i).2 ∧ (f i).2 ≤ R ∧ 0 < err (f i) ∧ 0 ≤ wt (f i))
    (hs : ∀ i < n, ∀ j < n, i < j → (f i ≠ f j ∧ wt (f j) ≤ wt (f i))) :
    (∑ i ∈ Finset.range n, (i:ℝ)^(19/20:ℝ)*wt (f i)) ≤
      (4*(R:ℝ))^(19/20:ℝ) * ∑ i ∈ Finset.range n, (err (f i))^(19/20:ℝ)*wt (f i) := by
  let b : Fin n → ℕ × ℕ := fun i => f i.val
  have inj : Function.Injective b := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact ((hs _ i.isLt _ j.isLt hij).1 he).elim
    · exact Fin.ext hij
    · exact ((hs _ j.isLt _ i.isLt hij).1 he.symm).elim
  let e : Fin n → ℝ := fun i => err (b i)
  let v : Fin n → ℝ := fun i => wt (b i)
  have he (i : Fin n) : 0 < e i := (h _ i.isLt).2.2.1
  have hv : Antitone v := by
    intro i j hij
    rcases hij.eq_or_lt with h'|h'
    · rw [h']
    · exact (hs _ i.isLt _ j.isLt h').2
  let σ := Tuple.sort e
  have mono : Monotone (e ∘ σ) := Tuple.monotone_sort e
  have bound (i : Fin n) : (i.val:ℝ) ≤ 4*(R:ℝ)*e (σ i) := by
    have hset := pack hR ((Iic i).image (b ∘ σ)) (e (σ i)) (he _) (by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have hj' := h _ (σ j).isLt
      exact ⟨hj'.1,hj'.2.1,hj'.2.2.1,mono (mem_Iic.mp hj)⟩)
    rw [card_image_of_injective _ (inj.comp σ.injective), Fin.card_Iic] at hset
    push_cast at hset
    linarith only [hset]
  let p : ℝ := 19/20
  have hp : 0 ≤ p := by norm_num [p]
  let g : Fin n → ℝ := fun i => (e (σ i))^p
  have hg : Monotone g := fun i j hij =>
    Real.rpow_le_rpow (he _).le (mono hij) hp
  have hr : (∑ i, g i * v i) ≤ ∑ i, (e i)^p * v i := by
    have hh := (hg.antivary hv).sum_mul_le_sum_comp_perm_mul (σ := σ.symm)
    simpa only [g, Equiv.apply_symm_apply] using hh
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ (4*(R:ℝ))^p))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hw := Real.rpow_le_rpow (Nat.cast_nonneg i.val) (bound i) hp
  rw [Real.mul_rpow (by positivity) (he _).le] at hw
  change (i.val:ℝ)^p*v i ≤ (4*(R:ℝ))^p*(g i*v i)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (h _ i.isLt).2.2.2

end Ranked26

namespace Ranked26
open Finset

private theorem directionData {z : ℕ × ℕ} (hz : Cy0 z) (hp : 0 < d0 z) :
    (dir z).1.Coprime (dir z).2 ∧ 0 < err (dir z) ∧
    (g0 z : ℝ) * err (dir z) = d0 z ∧ d0 z / (g0 z : ℝ) = err (dir z) := by
  have hg : 0 < g0 z := Nat.gcd_pos_of_pos_left _ hz.1.2.1
  have gp : (0 : ℝ) < g0 z := Nat.cast_pos.mpr hg
  have hn : (g0 z : ℝ) * (num z : ℝ) = z.2 := by
    exact_mod_cast (show g0 z * num z = z.2 from Nat.mul_div_cancel'
      (Nat.gcd_dvd_left z.2 (K0 z)))
  have hd : (g0 z : ℝ) * (den z : ℝ) = K0 z := by
    exact_mod_cast (show g0 z * den z = K0 z from Nat.mul_div_cancel'
      (Nat.gcd_dvd_right z.2 (K0 z)))
  have e : (g0 z : ℝ) * err (dir z) = d0 z := by
    change (g0 z : ℝ) * ((num z : ℝ) - a0 * den z) = (z.2 : ℝ) - a0 * K0 z
    rw [mul_sub, hn, mul_left_comm (g0 z : ℝ) a0, hd]
  have q : d0 z / (g0 z : ℝ) = err (dir z) := by
    rw [div_eq_iff gp.ne', mul_comm]
    exact e.symm
  exact ⟨Nat.coprime_div_gcd_div_gcd hg, q ▸ div_pos hp gp, e, q⟩

theorem dirs {S : Finset (ℕ × ℕ)} {R : ℕ} (hs : ∀ z ∈ S, Cy0 z ∧ den z ≤ R)
    (hp : ∀ z ∈ S, 0 < d0 z) :
    (∀ b ∈ S.image dir, b.1.Coprime b.2 ∧ b.2 ≤ R ∧ 0 < err b ∧ 0 ≤ Wt S b) ∧
    (∑ b ∈ S.image dir, (err b)^(19/20:ℝ) * Wt S b) =
      ∑ z ∈ S, (z.1:ℝ)^(1/20:ℝ) * d0 z := by
  have data (z : ℕ × ℕ) (hz : z ∈ S) := directionData (hs z hz).1 (hp z hz)
  constructor
  · intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨cop,pos,_,_⟩ := data z hz
    refine ⟨cop,(hs z hz).2,pos,sum_nonneg ?_⟩
    intro w hw
    obtain ⟨_,pw,_,qw⟩ := data w (mem_filter.mp hw).1
    rw [piece,qw]
    positivity
  · have hm : ∀ z ∈ S, dir z ∈ S.image dir := fun z hz => mem_image_of_mem dir hz
    rw [← sum_fiberwise_of_maps_to (g := dir) hm]
    refine sum_congr rfl fun b _ => ?_
    rw [Wt, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨_,pos,prod,q⟩ := data z h
    rw [← e, piece, q]
    calc
      _ = (z.1:ℝ)^(1/20:ℝ) * ((g0 z : ℝ) *
          ((err (dir z))^(19/20:ℝ) * (err (dir z))^(1/20:ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add pos, show (19/20:ℝ) + 1/20 = 1 by norm_num,
          Real.rpow_one, prod]

end Ranked26


namespace Ranked26
open Finset

theorem weighted :
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
      ∑ z ∈ S, (z.1:ℝ)^(1/20:ℝ) * d0 z ≤ V := by
  obtain ⟨C,hC,h⟩ := periodicWeight
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C/Real.log 2, by positivity, fun S hs => (le_div_iff₀ logp).mpr ?_⟩
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (h S hs)
  intro z hz
  have hcy : Btm0 z.1 z.2 := hs z hz
  rw [mul_assoc,d0,cycle_log _ _ hcy.1, mul_sum]
  refine sum_le_sum fun i hi => ?_
  let x : ℝ := X0 i z.1
  have h0 : 0 < x := by unfold x; exact_mod_cast (X0_pos hcy.1.1 i)
  have hx : (z.1:ℝ) ≤ x := by
    unfold x
    exact_mod_cast hcy.2 i (mem_range.mp (mem_filter.mp hi).1)
  have ha : Real.log (1+1/(3*x)) ≤ 1/x := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le h0 (by linarith only [h0])
  have hnn : 0 ≤ Real.log (1+1/(3*x)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ x^(1/20:ℝ)*(1/x) := mul_le_mul (Real.rpow_le_rpow (by positivity) hx (by norm_num))
      ha hnn (by positivity)
    _ = x^(-(19/20):ℝ) := by
      rw [one_div x, ← Real.rpow_neg_one x, ← Real.rpow_add h0]
      norm_num

end Ranked26
open Ranked26 Finset
theorem Conjectures.Collatz.DriftRanked : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let den : ℕ × ℕ → ℕ := fun z => K z / g z; let num : ℕ × ℕ → ℕ := fun z => z.2 / g z; let dir : ℕ × ℕ → ℕ × ℕ := fun z => (num z, den z); let Wt : Finset (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun S b => ∑ z ∈ S.filter (fun z => dir z = b), (z.1 : ℝ) ^ (1 / 20 : ℝ) * (g z : ℝ) * (d z / (g z : ℝ)) ^ (1 / 20 : ℝ); ∃ V : ℝ, 0 < V ∧ ∀ R n : ℕ, 0 < R → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z ∧ den z ≤ R) → ∀ f : ℕ → ℕ × ℕ, (∀ i < n, f i ∈ S.image dir) → (∀ i < n, ∀ j < n, i < j → (f i ≠ f j ∧ Wt S (f j) ≤ Wt S (f i))) → (∑ i ∈ Finset.range n, (i : ℝ) ^ (19 / 20 : ℝ) * Wt S (f i)) ≤ V * (R : ℝ) ^ (19 / 20 : ℝ))) := by
  classical
  dsimp only
  obtain ⟨C,hC,h⟩ := weighted
  refine ⟨(4:ℝ)^(19/20:ℝ) * C,by positivity,?_⟩
  intro R n hR S hs f hf hsort
  change ∀ z ∈ S, Cy0 z ∧ den z ≤ R at hs
  change ∀ i < n, f i ∈ S.image dir at hf
  change ∀ i < n, ∀ j < n, i < j → (f i ≠ f j ∧ Wt S (f j) ≤ Wt S (f i)) at hsort
  obtain ⟨hd,hg⟩ := dirs hs (fun z hz => cycle_D_pos (hs z hz).1.1)
  have inj : Set.InjOn f (range n) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim ((hsort i (mem_range.mp hi) j (mem_range.mp hj) hij).1 e)
    · exact hij
    · exact False.elim ((hsort j (mem_range.mp hj) i (mem_range.mp hi) hij).1 e.symm)
  have sub : (range n).image f ⊆ S.image dir := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact hf i (mem_range.mp hi)
  have bnd : (∑ i ∈ range n, (err (f i))^(19/20:ℝ)*Wt S (f i)) ≤ C := by
    have hm : (∑ b ∈ (range n).image f, (err b)^(19/20:ℝ)*Wt S b) ≤
        (∑ b ∈ S.image dir, (err b)^(19/20:ℝ)*Wt S b) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro b hb _
      obtain ⟨_,_,hp,hn⟩ := hd b hb
      positivity
    rw [sum_image inj, hg] at hm
    exact hm.trans (h S fun z hz => (hs z hz).1)
  refine (ranked hR f (Wt S) (fun i hi => hd _ (hf i hi)) hsort).trans ?_
  refine (mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ (4*(R:ℝ))^(19/20:ℝ))).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg R)]
  exact le_of_eq (mul_right_comm _ _ _)
