import Mathlib

/-!
Coefficient bounds for integral polynomials (for Lemma lift25).

`Bnd D A p` : `p` has degree at most `D` and all coefficients of absolute value at most `A`.
Main result `dvd_of_eval_dvd` : for a fixed monic `H` and a fixed degree bound `D`,
there is a constant `c` such that `H(t) | R(t)` at one integer `t >= c (A + 1)` forces `H | R`
for every `R` of degree at most `D` with coefficients bounded by `A`.
-/

namespace SurfaceCore

open Polynomial Finset

/-- Degree at most `D`, coefficients bounded by `A` in absolute value. -/
def Bnd (D : ℕ) (A : ℤ) (p : Polynomial ℤ) : Prop :=
  p.natDegree ≤ D ∧ ∀ s, |p.coeff s| ≤ A

theorem Bnd.nonneg {D : ℕ} {A : ℤ} {p : Polynomial ℤ} (h : Bnd D A p) : 0 ≤ A :=
  (abs_nonneg _).trans (h.2 0)

theorem Bnd.mono {D D' : ℕ} {A A' : ℤ} {p : Polynomial ℤ} (h : Bnd D A p) (hD : D ≤ D')
    (hA : A ≤ A') : Bnd D' A' p :=
  ⟨h.1.trans hD, fun s => (h.2 s).trans hA⟩

theorem bnd_zero (D : ℕ) {A : ℤ} (hA : 0 ≤ A) : Bnd D A 0 :=
  ⟨by simp, fun s => by simpa using hA⟩

theorem Bnd.add {D : ℕ} {A B : ℤ} {p q : Polynomial ℤ} (hp : Bnd D A p) (hq : Bnd D B q) :
    Bnd D (A + B) (p + q) :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), fun s => by
    rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (hp.2 s) (hq.2 s))⟩

theorem Bnd.neg {D : ℕ} {A : ℤ} {p : Polynomial ℤ} (hp : Bnd D A p) : Bnd D A (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun s => by rw [coeff_neg, abs_neg]; exact hp.2 s⟩

theorem Bnd.sub {D : ℕ} {A B : ℤ} {p q : Polynomial ℤ} (hp : Bnd D A p) (hq : Bnd D B q) :
    Bnd D (A + B) (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem Bnd.C_mul {D : ℕ} {A : ℤ} {p : Polynomial ℤ} (c : ℤ) (hp : Bnd D A p) :
    Bnd D (|c| * A) (C c * p) :=
  ⟨(natDegree_C_mul_le _ _).trans hp.1, fun s => by
    rw [coeff_C_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hp.2 s) (abs_nonneg c)⟩

theorem Bnd.mul {D₁ D₂ : ℕ} {A B : ℤ} {p q : Polynomial ℤ} (hp : Bnd D₁ A p) (hq : Bnd D₂ B q) :
    Bnd (D₁ + D₂) (((D₁ + D₂ + 1 : ℕ) : ℤ) * (A * B)) (p * q) := by
  have hA := hp.nonneg
  have hB := hq.nonneg
  have hdeg : (p * q).natDegree ≤ D₁ + D₂ :=
    (natDegree_mul_le).trans (Nat.add_le_add hp.1 hq.1)
  refine ⟨hdeg, fun s => ?_⟩
  by_cases hs : s ≤ D₁ + D₂
  · rw [coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x ∈ antidiagonal s, |p.coeff x.1 * q.coeff x.2| ≤ A * B := by
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) hA
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA hB)
    exact_mod_cast Nat.succ_le_succ hs
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), abs_zero]
    positivity

theorem bnd_sum {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (A : ι → ℤ)
    (h : ∀ i ∈ s, Bnd D (A i) (f i)) : Bnd D (∑ i ∈ s, A i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bnd_zero D (le_refl (0 : ℤ))
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem exists_bnd (p : Polynomial ℤ) : ∃ A, Bnd p.natDegree A p := by
  refine ⟨∑ i ∈ range (p.natDegree + 1), |p.coeff i|, le_rfl, fun s => ?_⟩
  by_cases hs : s ≤ p.natDegree
  · exact single_le_sum (f := fun i => |p.coeff i|) (fun i _ => abs_nonneg _)
      (mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact sum_nonneg (fun i _ => abs_nonneg _)

/-- A common bound for the first `n` members of a family. -/
theorem exists_bnd_range (f : ℕ → Polynomial ℤ) (n : ℕ) :
    ∃ D A, ∀ i < n, Bnd D A (f i) := by
  induction n with
  | zero => exact ⟨0, 0, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨D, A, h⟩ := ih
    obtain ⟨A', h'⟩ := exists_bnd (f n)
    have hA' := h'.nonneg
    have hA : 0 ≤ max A 0 := le_max_right _ _
    refine ⟨max D (f n).natDegree, max A 0 + A', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact (h i hi).mono (le_max_left _ _) (by linarith [le_max_left A 0])
    · subst hi
      exact h'.mono (le_max_right _ _) (by linarith)

/-- A common bound for a family over a finite type. -/
theorem exists_bnd_fintype {ι : Type*} [Fintype ι] (f : ι → Polynomial ℤ) :
    ∃ D A, ∀ i, Bnd D A (f i) := by
  classical
  choose A hA using fun i => exists_bnd (f i)
  refine ⟨∑ i, (f i).natDegree, ∑ i, A i, fun i => (hA i).mono ?_ ?_⟩
  · exact single_le_sum (f := fun i => (f i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · exact single_le_sum (f := A) (fun j _ => (hA j).nonneg) (mem_univ i)

/-- Absolute value of a weighted power sum. -/
theorem abs_sum_pow_le (c : ℕ → ℤ) (A : ℤ) (hc : ∀ i, |c i| ≤ A) (t : ℤ) (ht : 0 ≤ t)
    (d : ℕ) : |∑ i ∈ range d, c i * t ^ i| ≤ A * ∑ i ∈ range d, t ^ i := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht i)]
  exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg ht i)

theorem geom_le (A t : ℤ) (hA : A ≤ t - 1) (d : ℕ) (ht : 0 ≤ t) :
    A * ∑ i ∈ range d, t ^ i ≤ t ^ d - 1 := by
  have hs : 0 ≤ ∑ i ∈ range d, t ^ i := sum_nonneg (fun i _ => pow_nonneg ht i)
  have hg := geom_sum_mul t d
  calc A * ∑ i ∈ range d, t ^ i ≤ (t - 1) * ∑ i ∈ range d, t ^ i :=
        mul_le_mul_of_nonneg_right hA hs
    _ = t ^ d - 1 := by rw [mul_comm]; exact hg

/-- The integer root bound and the size comparison with a monic divisor. -/
theorem eq_zero_of_eval_dvd {H R : Polynomial ℤ} (hH : H.Monic) (hR : R.natDegree < H.natDegree)
    {A B : ℤ} (hA : ∀ s, |R.coeff s| ≤ A) (hB : ∀ s, |H.coeff s| ≤ B) (t : ℤ)
    (ht : A + B + 1 ≤ t) (hdvd : H.eval t ∣ R.eval t) : R = 0 := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have ht0 : 0 ≤ t := by linarith
  set d := H.natDegree
  -- value of `R`
  have hRt : |R.eval t| ≤ A * ∑ i ∈ range d, t ^ i := by
    rw [eval_eq_sum_range' hR]
    exact abs_sum_pow_le _ A hA t ht0 d
  -- value of `H`
  have hHt : H.eval t = t ^ d + ∑ i ∈ range d, H.coeff i * t ^ i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_self d), sum_range_succ, hH.coeff_natDegree]
    rw [one_mul, add_comm]
  have hL : |∑ i ∈ range d, H.coeff i * t ^ i| ≤ B * ∑ i ∈ range d, t ^ i :=
    abs_sum_pow_le _ B hB t ht0 d
  have hgeom := geom_le (A + B) t (by linarith) d ht0
  have hlt : |R.eval t| < H.eval t := by
    rw [hHt]
    have := neg_abs_le (∑ i ∈ range d, H.coeff i * t ^ i)
    nlinarith
  have hR0 : R.eval t = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  by_contra hne
  set e := R.natDegree
  have hlc : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hlc1 : 1 ≤ |R.leadingCoeff| := Int.one_le_abs hlc
  have hRe : R.eval t = R.leadingCoeff * t ^ e + ∑ i ∈ range e, R.coeff i * t ^ i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_self e), sum_range_succ, add_comm]
    rfl
  have hS : |∑ i ∈ range e, R.coeff i * t ^ i| ≤ A * ∑ i ∈ range e, t ^ i :=
    abs_sum_pow_le _ A hA t ht0 e
  have hg2 := geom_le A t (by linarith) e ht0
  have hte : 0 ≤ t ^ e := pow_nonneg ht0 e
  have h1 : |R.leadingCoeff * t ^ e| = |R.leadingCoeff| * t ^ e := by
    rw [abs_mul, abs_of_nonneg hte]
  have h2 : R.leadingCoeff * t ^ e = -∑ i ∈ range e, R.coeff i * t ^ i := by
    rw [hRe] at hR0; linarith
  rw [h2, abs_neg] at h1
  nlinarith

/-- Main estimate: one large integer specialization detects divisibility by a monic `H`. -/
theorem dvd_of_eval_dvd {H : Polynomial ℤ} (hH : H.Monic) (D : ℕ) :
    ∃ c : ℕ, ∀ (A : ℤ) (R : Polynomial ℤ), Bnd D A R → ∀ t : ℤ, (c : ℤ) * (A + 1) ≤ t →
      H.eval t ∣ R.eval t → H ∣ R := by
  by_cases h1 : H = 1
  · exact ⟨0, fun A R _ t _ _ => by rw [h1]; exact one_dvd R⟩
  obtain ⟨B, hB⟩ := exists_bnd H
  obtain ⟨Dr, Ar, hr⟩ := exists_bnd_range (fun i => ((X : Polynomial ℤ) ^ i).modByMonic H) (D + 1)
  have hB0 := hB.nonneg
  have hAr0 : 0 ≤ Ar := (hr 0 (by omega)).nonneg
  refine ⟨((D + 1) * Ar + B + 1).toNat, fun A R hR t ht hdvd => ?_⟩
  have hA0 := hR.nonneg
  rw [Int.toNat_of_nonneg (by positivity)] at ht
  -- the remainder as a combination of the remainders of powers
  have hsum : R.modByMonic H = ∑ i ∈ range (D + 1), R.coeff i • (((X : Polynomial ℤ) ^ i).modByMonic H) := by
    conv_lhs => rw [as_sum_range' R (D + 1) (Nat.lt_succ_of_le hR.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← smul_X_eq_monomial, map_smul, modByMonicHom_apply]
  have hcoef : ∀ s, |(R.modByMonic H).coeff s| ≤ (D + 1) * Ar * A := by
    intro s
    rw [hsum, finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range (D + 1), |(R.coeff i • (((X : Polynomial ℤ) ^ i).modByMonic H)).coeff s| ≤ Ar * A := by
      intro i hi
      rw [smul_eq_C_mul, coeff_C_mul, abs_mul, mul_comm]
      exact mul_le_mul ((hr i (mem_range.mp hi)).2 s) (hR.2 i) (abs_nonneg _) hAr0
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring_nf; rfl
  have hdeg : (R.modByMonic H).natDegree < H.natDegree := natDegree_modByMonic_lt R hH h1
  have hdvd' : H.eval t ∣ (R.modByMonic H).eval t := by
    have e := modByMonic_add_div R H
    have e2 : R.eval t = (R.modByMonic H).eval t + H.eval t * (R.divByMonic H).eval t := by
      rw [← eval_mul, ← eval_add, e]
    have : (R.modByMonic H).eval t = R.eval t - H.eval t * (R.divByMonic H).eval t := by
      rw [e2]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have ht' : (D + 1) * Ar * A + B + 1 ≤ t := by
    have : ((D : ℤ) + 1) * Ar * A + B + 1 ≤ (((D : ℤ) + 1) * Ar + B + 1) * (A + 1) := by
      nlinarith
    linarith
  have h0 := eq_zero_of_eval_dvd hH hdeg hcoef hB.2 t ht' hdvd'
  exact (modByMonic_eq_zero_iff_dvd hH).mp h0

end SurfaceCore
