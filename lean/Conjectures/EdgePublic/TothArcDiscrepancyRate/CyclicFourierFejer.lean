import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer

open scoped BigOperators Matrix
open Finset intervalIntegral
open Real (pi cos sin sqrt)
open MeasureTheory (volume)
open Complex (ofReal_re ofReal_im ofReal_mul mul_re mul_im norm_real normSq_eq_norm_sq mul_conj)
open Nat (mod_lt mod_mod mod_eq_of_lt)

/-! ## Helper: Complex Exponential `e2pi`, Finite Sum Integrals, Matrix Telescoping -/

noncomputable def e2pi (x : ℝ) : ℂ :=
  Complex.exp (((2 * pi * x : ℝ) : ℂ) * Complex.I)

theorem e2pi_zero : e2pi 0 = 1 := by simp [e2pi]

theorem e2pi_add (x y : ℝ) : e2pi (x + y) = e2pi x * e2pi y := by
  unfold e2pi; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e2pi_neg (x : ℝ) : e2pi (-x) = (e2pi x)⁻¹ := by
  unfold e2pi; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem conj_e2pi (x : ℝ) : starRingEnd ℂ (e2pi x) = e2pi (-x) := by
  unfold e2pi; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem norm_e2pi (x : ℝ) : ‖e2pi x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem re_e2pi (x : ℝ) : (e2pi x).re = cos (2 * pi * x) :=
  Complex.exp_ofReal_mul_I_re _

theorem im_e2pi (x : ℝ) : (e2pi x).im = sin (2 * pi * x) :=
  Complex.exp_ofReal_mul_I_im _

theorem e2pi_int (k : ℤ) : e2pi (k : ℝ) = 1 := by
  unfold e2pi
  rw [show (((2 * pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem e2pi_add_int (x : ℝ) (k : ℤ) : e2pi (x + (k : ℝ)) = e2pi x := by
  rw [e2pi_add, e2pi_int, mul_one]

theorem e2pi_pow_nat (x : ℝ) (k : ℕ) : (e2pi x) ^ k = e2pi ((k : ℝ) * x) := by
  induction k with
  | zero => simp [e2pi_zero]
  | succ n ih => rw [pow_succ, ih, ← e2pi_add]; congr 1; push_cast; ring

theorem e2pi_eq_one_iff (x : ℝ) : e2pi x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h; unfold e2pi at h; rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hpi : (2 * pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (x : ℂ) * ((2 * pi : ℂ) * Complex.I) =
        (k : ℂ) * ((2 * pi : ℂ) * Complex.I) := by push_cast at hk ⊢; linear_combination hk
    exact_mod_cast mul_right_cancel₀ hpi h1
  · rintro ⟨k, rfl⟩; exact e2pi_int k

theorem norm_e2pi_sub_one (x : ℝ) : ‖e2pi x - 1‖ = 2 * |sin (pi * x)| := by
  have hsq : ‖e2pi x - 1‖ ^ 2 = (2 * |sin (pi * x)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, re_e2pi, im_e2pi,
      sub_zero]
    have h2 : 2 * pi * x = 2 * (pi * x) := by ring
    have hsc := Real.sin_sq_add_cos_sq (pi * x)
    have hcos : cos (2 * pi * x) = 1 - 2 * sin (pi * x) ^ 2 := by
      rw [h2, Real.cos_two_mul']; linarith
    have hsin : sin (2 * pi * x) = 2 * sin (pi * x) * cos (pi * x) := by
      rw [h2, Real.sin_two_mul]
    rw [hcos, hsin, mul_pow, sq_abs]; nlinarith
  nlinarith [norm_nonneg (e2pi x - 1), show 0 ≤ 2 * |sin (pi * x)| by positivity]

theorem continuous_e2pi_mul (c : ℝ) : Continuous (fun t : ℝ => e2pi (c * t)) := by
  unfold e2pi; fun_prop

theorem hasDerivAt_e2pi_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => e2pi (c * t))
      ((((2 * pi * c : ℝ) : ℂ) * Complex.I) * e2pi (c * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (((2 * pi * c : ℝ) : ℂ) * Complex.I) * (t : ℂ))
      ((((2 * pi * c : ℝ) : ℂ) * Complex.I) * 1) x :=
    Complex.ofRealCLM.hasDerivAt.const_mul _
  have h2 := (Complex.hasDerivAt_exp _).comp x h1
  have hfun : (fun t : ℝ => e2pi (c * t)) =
      (Complex.exp ∘ fun t : ℝ => (((2 * pi * c : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    ext t; unfold e2pi; simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hval : (((2 * pi * c : ℝ) : ℂ) * Complex.I) * e2pi (c * x) =
      Complex.exp ((((2 * pi * c : ℝ) : ℂ) * Complex.I) * (x : ℂ)) *
        ((((2 * pi * c : ℝ) : ℂ) * Complex.I) * 1) := by
    unfold e2pi; rw [mul_one, mul_comm]; congr 2; push_cast; ring
  rw [hfun, hval]; exact h2

theorem integral_e2pi_int_mul (m : ℤ) (a : ℝ) :
    ∫ x in a..(a + 1), e2pi ((m : ℝ) * x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [e2pi_zero]
  · simp only [hm, ite_false]
    have hcoeff : (((2 * pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)))
        Complex.I_ne_zero
    let F : ℝ → ℂ := fun x =>
      ((((2 * pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)⁻¹) * e2pi ((m : ℝ) * x)
    have hderiv : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt F (e2pi ((m : ℝ) * x)) x := fun x _ => by
      have hd := (hasDerivAt_e2pi_mul (m : ℝ) x).const_mul
        ((((2 * pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)⁻¹)
      convert hd using 1; rw [← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
    rw [integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_e2pi_mul (m : ℝ)).intervalIntegrable _ _)]
    have hper : e2pi ((m : ℝ) * (a + 1)) = e2pi ((m : ℝ) * a) := by
      rw [mul_add, mul_one, e2pi_add_int]
    simp [F, hper]

private theorem intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    rw [integral_add (hf i (mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

private theorem continuous_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem mat_geom_right_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {m : ℕ} (hm : 0 < m) (hpow : A ^ m = 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a • A) * ((1 - a ^ m)⁻¹ • ∑ k ∈ range m, a ^ k • A ^ k) = 1 := by
  have h1m : 1 - a ^ m ≠ 0 := by linarith [pow_lt_one₀ (le_of_lt ha0) ha1 (ne_of_gt hm)]
  rw [Matrix.mul_smul, sub_mul, one_mul, Matrix.smul_mul, mul_sum, Finset.smul_sum]
  have hshift : ∑ k ∈ range m, a • (A * (a ^ k • A ^ k)) =
      ∑ k ∈ range m, a ^ (k + 1) • A ^ (k + 1) :=
    sum_congr rfl fun k _ => by rw [Matrix.mul_smul, smul_smul, ← pow_succ', ← pow_succ']
  rw [hshift, ← sum_sub_distrib, sum_range_sub' (fun k => a ^ k • A ^ k) m,
    pow_zero, pow_zero, one_smul, hpow,
    show (1 : Matrix n n ℝ) - a ^ m • 1 = (1 - a ^ m) • 1 by rw [sub_smul, one_smul],
    smul_smul, inv_mul_cancel₀ h1m, one_smul]

private theorem mat_geom_left_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {m : ℕ} (hm : 0 < m) (hpow : A ^ m = 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((1 - a ^ m)⁻¹ • ∑ k ∈ range m, a ^ k • A ^ k) * (1 - a • A) = 1 := by
  have h1m : 1 - a ^ m ≠ 0 := by linarith [pow_lt_one₀ (le_of_lt ha0) ha1 (ne_of_gt hm)]
  rw [Matrix.smul_mul, mul_sub, mul_one, Matrix.mul_smul, sum_mul, Finset.smul_sum]
  have hshift : ∑ k ∈ range m, a • ((a ^ k • A ^ k) * A) =
      ∑ k ∈ range m, a ^ (k + 1) • A ^ (k + 1) :=
    sum_congr rfl fun k _ => by rw [Matrix.smul_mul, smul_smul, ← pow_succ', ← pow_succ]
  rw [hshift, ← sum_sub_distrib, sum_range_sub' (fun k => a ^ k • A ^ k) m,
    pow_zero, pow_zero, one_smul, hpow,
    show (1 : Matrix n n ℝ) - a ^ m • 1 = (1 - a ^ m) • 1 by rw [sub_smul, one_smul],
    smul_smul, inv_mul_cancel₀ h1m, one_smul]

private def finShift (l : ℕ) [NeZero l] (h₀ : Fin l) : Fin l ≃ Fin l where
  toFun k := ⟨(h₀.val + k.val) % l, mod_lt _ (NeZero.pos l)⟩
  invFun h := ⟨(l - h₀.val + h.val) % l, mod_lt _ (NeZero.pos l)⟩
  left_inv k := by
    ext; dsimp only; rw [Nat.add_mod, mod_mod, ← Nat.add_mod]
    rw [show l - h₀.val + (h₀.val + k.val) = l + k.val by omega, Nat.add_mod_left,
      mod_eq_of_lt k.isLt]
  right_inv h := by
    ext; dsimp only; rw [Nat.add_mod, mod_mod, ← Nat.add_mod]
    rw [show h₀.val + (l - h₀.val + h.val) = l + h.val by omega, Nat.add_mod_left,
      mod_eq_of_lt h.isLt]

/-! ## Part 1: Cyclic Shift Resolvent Fourier Diagonalization (eq (36)) -/

def cycShift (l : ℕ) [NeZero l] : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j => if j.val = (i.val + 1) % l then 1 else 0

noncomputable def cycResolvent (l : ℕ) [NeZero l] (a : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  (1 - a ^ l)⁻¹ • ∑ k ∈ range l, a ^ k • (cycShift l) ^ k

noncomputable def cycFourier (l : ℕ) (f : Fin l → ℝ) (j : ℕ) : ℂ :=
  ∑ h : Fin l, (f h : ℂ) *
    Complex.exp (2 * pi * Complex.I * ((j * h.val : ℕ) : ℂ) / (l : ℂ))

theorem cycFourier_eq_e2pi (l : ℕ) (f : Fin l → ℝ) (j : ℕ) :
    cycFourier l f j = ∑ h : Fin l, (f h : ℂ) * e2pi ((j : ℝ) * (h.val : ℝ) / (l : ℝ)) := by
  unfold cycFourier e2pi
  exact sum_congr rfl fun h _ => by congr 2; push_cast; ring

theorem cycShift_pow_apply (l : ℕ) [NeZero l] (k : ℕ) (i j : Fin l) :
    ((cycShift l) ^ k) i j = if j.val = (i.val + k) % l then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, mod_eq_of_lt i.isLt]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Fin.val_ne_of_ne (Ne.symm h)]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih]; unfold cycShift; simp only [Matrix.of_apply]
    let m : Fin l := ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩
    rw [sum_eq_single m]
    · have hmod : ((i.val + k) % l + 1) % l = (i.val + (k + 1)) % l := by
        rw [Nat.add_mod, mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simp [m, hmod]
    · intro b _ hbm
      have hne : b.val ≠ (i.val + k) % l := fun hb => hbm (Fin.ext hb)
      simp [hne]
    · intro hm; exact absurd (mem_univ m) hm

theorem cycShift_pow_self (l : ℕ) [NeZero l] : (cycShift l) ^ l = 1 := by
  ext i j; rw [cycShift_pow_apply, Matrix.one_apply]
  have hmod : (i.val + l) % l = i.val := by rw [Nat.add_mod_right, mod_eq_of_lt i.isLt]
  simp only [hmod]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne (Ne.symm h)]

theorem cycShift_pow_mulVec (l : ℕ) [NeZero l] (k : ℕ) (f : Fin l → ℝ) (i : Fin l) :
    ((cycShift l) ^ k).mulVec f i = f ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let m : Fin l := ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩
  rw [sum_eq_single m]
  · simp [cycShift_pow_apply, m]
  · intro b _ hbm
    have hne : b.val ≠ (i.val + k) % l := fun hb => hbm (Fin.ext hb)
    simp [cycShift_pow_apply, hne]
  · intro hm; exact absurd (mem_univ m) hm

theorem one_sub_pow_ne_zero {l : ℕ} [NeZero l] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    1 - a ^ l ≠ 0 := by linarith [pow_lt_one₀ (le_of_lt ha0) ha1 (NeZero.ne l)]

theorem one_sub_smul_cycShift_mul_cycResolvent (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a • cycShift l) * cycResolvent l a = 1 :=
  mat_geom_right_inv (cycShift l) (NeZero.pos l) (cycShift_pow_self l) ha0 ha1

theorem cycResolvent_mul_one_sub_smul_cycShift (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    cycResolvent l a * (1 - a • cycShift l) = 1 :=
  mat_geom_left_inv (cycShift l) (NeZero.pos l) (cycShift_pow_self l) ha0 ha1

theorem isUnit_one_sub_smul_cycShift (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    IsUnit (1 - a • cycShift l) :=
  ⟨⟨1 - a • cycShift l, cycResolvent l a,
    one_sub_smul_cycShift_mul_cycResolvent l ha0 ha1,
    cycResolvent_mul_one_sub_smul_cycShift l ha0 ha1⟩, rfl⟩

theorem one_sub_smul_cycShift_inv_eq (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a • cycShift l)⁻¹ = cycResolvent l a :=
  Matrix.inv_eq_right_inv (one_sub_smul_cycShift_mul_cycResolvent l ha0 ha1)

theorem sum_e2pi_div_eq (l : ℕ) [NeZero l] (m : ℤ) :
    ∑ j ∈ range l, e2pi ((m : ℝ) * (j : ℝ) / (l : ℝ)) =
      if (l : ℤ) ∣ m then (l : ℂ) else 0 := by
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  by_cases hdvd : (l : ℤ) ∣ m
  · simp only [hdvd, ite_true]; rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ j ∈ range l, e2pi (((l : ℤ) * q : ℤ) * (j : ℝ) / (l : ℝ)) = 1 := fun j _ => by
      rw [show ((((l : ℤ) * q : ℤ) : ℝ) * (j : ℝ) / (l : ℝ)) = ((q * (j : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp, e2pi_int]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ite_false]
    let ζ : ℂ := e2pi ((m : ℝ) / (l : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rcases (e2pi_eq_one_iff _).mp h1 with ⟨k, hk⟩
      have hm : (m : ℝ) = (l : ℝ) * (k : ℝ) := by field_simp at hk; linarith
      exact hdvd ⟨k, by exact_mod_cast hm⟩
    have hpow : ∀ j : ℕ, e2pi ((m : ℝ) * (j : ℝ) / (l : ℝ)) = ζ ^ j := fun j => by
      rw [e2pi_pow_nat]; congr 1; ring
    have hζl : ζ ^ l = 1 := by rw [e2pi_pow_nat, mul_div_cancel₀ _ hlne, e2pi_int]
    have hsum : (∑ j ∈ range l, ζ ^ j) * (ζ - 1) = 0 := by
      have h := geom_sum_mul ζ l; rw [hζl, sub_self] at h; exact h
    simpa [hpow] using (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hζ_ne)

theorem cycFourier_shift_norm (l : ℕ) [NeZero l] (f : Fin l → ℝ) (h₀ : Fin l) (j : ℕ) :
    ‖cycFourier l (fun k => f ⟨(h₀.val + k.val) % l, mod_lt _ (NeZero.pos l)⟩) j‖ =
      ‖cycFourier l f j‖ := by
  let e := finShift l h₀
  have hrel : cycFourier l (fun k => f (e k)) j =
      e2pi (-((j : ℝ) * (h₀.val : ℝ) / (l : ℝ))) * cycFourier l f j := by
    rw [cycFourier_eq_e2pi, cycFourier_eq_e2pi]
    have hR := (Equiv.sum_comp e fun h : Fin l =>
      (f h : ℂ) * e2pi ((j : ℝ) * (h.val : ℝ) / (l : ℝ))).symm
    rw [hR, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    set q : ℕ := (h₀.val + k.val) / l
    have hdmN : (e k).val + q * l = h₀.val + k.val := by
      change (h₀.val + k.val) % l + ((h₀.val + k.val) / l) * l = h₀.val + k.val
      have h := Nat.mod_add_div (h₀.val + k.val) l; linarith
    have hdm : ((e k).val : ℝ) + (q : ℝ) * (l : ℝ) = (h₀.val : ℝ) + (k.val : ℝ) := by
      exact_mod_cast hdmN
    have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
    have harg : -((j : ℝ) * (h₀.val : ℝ) / (l : ℝ)) + (j : ℝ) * ((e k).val : ℝ) / (l : ℝ) =
        (j : ℝ) * (k.val : ℝ) / (l : ℝ) + ((-(↑(j * q) : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp; nlinarith
    rw [← mul_assoc, mul_comm (e2pi _), mul_assoc, ← e2pi_add, harg, e2pi_add_int]
  change ‖cycFourier l (fun k => f (e k)) j‖ = ‖cycFourier l f j‖
  rw [hrel, norm_mul, norm_e2pi, one_mul]

theorem cycFourier_zero (l : ℕ) [NeZero l] (f : Fin l → ℝ) :
    cycFourier l f 0 = ((∑ h : Fin l, f h : ℝ) : ℂ) := by
  rw [cycFourier_eq_e2pi]; simp [e2pi_zero]

theorem cycFourier_conj_neg (l : ℕ) [NeZero l] (f : Fin l → ℝ) (j : ℕ) :
    ∑ h : Fin l, (f h : ℂ) * e2pi ((-(j : ℤ) : ℝ) * (h.val : ℝ) / (l : ℝ)) =
      starRingEnd ℂ (cycFourier l f j) := by
  rw [cycFourier_eq_e2pi, map_sum]
  exact sum_congr rfl fun h _ => by
    rw [map_mul, Complex.conj_ofReal, conj_e2pi]; congr 2; push_cast; ring

theorem fourierMult_denom_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (θ : ℝ) :
    0 < 1 - 2 * a * cos θ + a ^ 2 := by
  have h1 : 1 - 2 * a * cos θ + a ^ 2 = (1 - a) ^ 2 + 2 * a * (1 - cos θ) := by ring
  rw [h1]; nlinarith [Real.cos_le_one θ, sq_pos_of_pos (show 0 < 1 - a by linarith)]

theorem fourierMult_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (θ : ℝ) :
    0 ≤ (1 - a * cos θ) / (1 - 2 * a * cos θ + a ^ 2) :=
  div_nonneg (by nlinarith [Real.cos_le_one θ]) (le_of_lt (fourierMult_denom_pos ha0 ha1 θ))

theorem fourierMult_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) :
    q / (q ^ 2 + θ ^ 2) ≤
      (1 - (1 - q) * cos θ) / (1 - 2 * (1 - q) * cos θ + (1 - q) ^ 2) := by
  have ha0 : 0 < 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  have hden_pos := fourierMult_denom_pos ha0 ha1 θ
  have h1mcos : 1 - cos θ ≤ θ ^ 2 / 2 := by
    have hsin : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
      have hcos := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hcos; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsq : sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (sin (θ / 2)), abs_nonneg (θ / 2)])
        Real.abs_sin_le_abs
    linarith
  have hden_le : 1 - 2 * (1 - q) * cos θ + (1 - q) ^ 2 ≤ q ^ 2 + θ ^ 2 := by nlinarith
  have hnum_ge : q ≤ 1 - (1 - q) * cos θ := by nlinarith [Real.cos_le_one θ]
  rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith

theorem fourierMult_ge_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) :
    q / (2 * (q ^ 2 + θ ^ 2)) ≤
      (1 - (1 - q) * cos θ) / (1 - 2 * (1 - q) * cos θ + (1 - q) ^ 2) := by
  refine le_trans ?_ (fourierMult_ge hq0 hq1 θ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem fourierMult_div_len_ge_lowFreq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {l : ℕ} (hl : 0 < l) {j : ℕ} (hj : (j : ℝ) ≤ q * (l : ℝ)) :
    1 / ((1 + 4 * pi ^ 2) * q * (l : ℝ)) ≤
      (1 / (l : ℝ)) *
        ((1 - (1 - q) * cos (2 * pi * (j : ℝ) / (l : ℝ))) /
          (1 - 2 * (1 - q) * cos (2 * pi * (j : ℝ) / (l : ℝ)) + (1 - q) ^ 2)) := by
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  set θ : ℝ := 2 * pi * (j : ℝ) / (l : ℝ)
  have hθ_le : θ ≤ 2 * pi * q := by
    simp only [θ]; rw [div_le_iff₀ hlR]; nlinarith [Real.pi_pos]
  have hθ_sq : θ ^ 2 ≤ 4 * pi ^ 2 * q ^ 2 := by
    have h1 := sq_le_sq' (by linarith [show 0 ≤ θ by positivity]) hθ_le; linarith
  have hstep : 1 / ((1 + 4 * pi ^ 2) * q) ≤ q / (q ^ 2 + θ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left (le_trans hstep (fourierMult_ge hq0 hq1 θ))
    (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ))
  have hlhs : 1 / (l : ℝ) * (1 / ((1 + 4 * pi ^ 2) * q)) =
      1 / ((1 + 4 * pi ^ 2) * q * (l : ℝ)) := by field_simp
  linarith

private theorem inv_one_sub_mul_e2pi_geom (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    (1 - (a : ℂ) * e2pi (-((j : ℝ) / (l : ℝ))))⁻¹ =
      (1 - (a : ℂ) ^ l)⁻¹ * ∑ k ∈ range l,
        (a : ℂ) ^ k * e2pi (-((k : ℝ) * (j : ℝ) / (l : ℝ))) := by
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have halne : (1 - (a : ℂ) ^ l) ≠ 0 := by exact_mod_cast one_sub_pow_ne_zero (l := l) ha0 ha1
  set r : ℂ := (a : ℂ) * e2pi (-((j : ℝ) / (l : ℝ)))
  have hrl : r ^ l = (a : ℂ) ^ l := by
    simp only [r, mul_pow, e2pi_pow_nat]
    rw [show (l : ℝ) * -((j : ℝ) / (l : ℝ)) = ((-(j : ℤ) : ℤ) : ℝ) by push_cast; field_simp,
      e2pi_int, mul_one]
  have h1mr : 1 - r ≠ 0 := by
    intro h0; have hr1 : r = 1 := by linear_combination -h0
    have hnorm : ‖r‖ = 1 := by rw [hr1, norm_one]
    have hnorm2 : ‖r‖ = a := by
      simp only [r, norm_mul, norm_real, Real.norm_of_nonneg (le_of_lt ha0),
        norm_e2pi, mul_one]
    linarith
  have hgeom : (1 - r) * (∑ k ∈ range l, r ^ k) = 1 - (a : ℂ) ^ l := by
    have h := geom_sum_mul r l; rw [hrl] at h; linear_combination -h
  have hinv : (1 - r)⁻¹ = (1 - (a : ℂ) ^ l)⁻¹ * ∑ k ∈ range l, r ^ k := by
    apply mul_left_cancel₀ h1mr
    rw [mul_inv_cancel₀ h1mr, ← mul_assoc, mul_comm (1 - r), mul_assoc, hgeom, inv_mul_cancel₀ halne]
  rw [hinv]; congr 1
  exact sum_congr rfl fun k _ => by simp only [r, mul_pow, e2pi_pow_nat]; congr 2; ring

private theorem cycResolvent_quadForm_expand (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (f : Fin l → ℝ) :
    ∑ i : Fin l, f i * ((1 - a • cycShift l)⁻¹.mulVec f i) =
      (1 - a ^ l)⁻¹ * ∑ k ∈ range l, a ^ k *
        ∑ i : Fin l, f i * f ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩ := by
  rw [one_sub_smul_cycShift_inv_eq l ha0 ha1]; unfold cycResolvent
  have hmv : ∀ i : Fin l,
      ((1 - a ^ l)⁻¹ • ∑ k ∈ range l, a ^ k • (cycShift l) ^ k).mulVec f i =
      (1 - a ^ l)⁻¹ * ∑ k ∈ range l, a ^ k *
        f ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩ := fun i => by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
    congr 1
    exact sum_congr rfl fun k _ => by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cycShift_pow_mulVec]
  simp_rw [hmv, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

private theorem cycResolvent_orth_inner (l : ℕ) [NeZero l] (f : Fin l → ℝ) (k : ℕ) (i : Fin l) :
    ∑ h : Fin l, (f i : ℂ) * (f h : ℂ) *
      ((1 / (l : ℂ)) * ∑ j ∈ range l,
        e2pi ((((h.val : ℤ) - (i.val : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ))) =
    (f i : ℂ) * (f ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩ : ℂ) := by
  have hlne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  let m : Fin l := ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩
  rw [sum_eq_single m]
  · rw [sum_e2pi_div_eq]
    have hdvd : (l : ℤ) ∣ ((m.val : ℤ) - (i.val : ℤ) - (k : ℤ)) := by
      refine ⟨-((i.val + k) / l : ℕ), ?_⟩
      have hdm : (((i.val + k) % l : ℕ) : ℤ) + (l : ℤ) * (((i.val + k) / l : ℕ) : ℤ) =
          (i.val : ℤ) + (k : ℤ) := by exact_mod_cast Nat.mod_add_div (i.val + k) l
      simp only [m]; linarith
    simp only [m, hdvd, ite_true, one_div, inv_mul_cancel₀ hlne, mul_one]
  · intro h _ hne; rw [sum_e2pi_div_eq]
    have hndvd : ¬ ((l : ℤ) ∣ ((h.val : ℤ) - (i.val : ℤ) - (k : ℤ))) := by
      intro hdvd
      have hmod_eq : (h.val : ℤ) % (l : ℤ) = ((i.val : ℤ) + (k : ℤ)) % (l : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show (h.val : ℤ) - ((i.val : ℤ) + (k : ℤ)) = (h.val : ℤ) - (i.val : ℤ) - (k : ℤ) by ring]
        exact Int.emod_eq_zero_of_dvd hdvd
      have hnat : h.val % l = (i.val + k) % l := by exact_mod_cast hmod_eq
      rw [mod_eq_of_lt h.isLt] at hnat; exact hne (Fin.ext hnat)
    simp [hndvd]
  · intro hm; exact absurd (mem_univ m) hm

private theorem cycFourier_norm_sq_expand (l : ℕ) (f : Fin l → ℝ) (j : ℕ) :
    ((‖cycFourier l f j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin l, ∑ h : Fin l, (f i : ℂ) * (f h : ℂ) *
        e2pi ((((h.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ)) := by
  have hmul : ((‖cycFourier l f j‖ ^ 2 : ℝ) : ℂ) =
      cycFourier l f j * starRingEnd ℂ (cycFourier l f j) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [hmul, cycFourier_eq_e2pi, map_sum, sum_mul]
  simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_e2pi]
  have harg : (j : ℝ) * (h.val : ℝ) / (l : ℝ) + -((j : ℝ) * (i.val : ℝ) / (l : ℝ)) =
      (((h.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ) := by push_cast; ring
  rw [← harg, e2pi_add]; ring

theorem cycResolvent_quadForm_eq_fourier (l : ℕ) [NeZero l] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (f : Fin l → ℝ) :
    ∑ i : Fin l, f i * ((1 - a • cycShift l)⁻¹.mulVec f i) =
      (1 / (l : ℝ)) * ∑ j ∈ range l,
        ((1 - a * cos (2 * pi * (j : ℝ) / (l : ℝ))) /
          (1 - 2 * a * cos (2 * pi * (j : ℝ) / (l : ℝ)) + a ^ 2)) *
        ‖cycFourier l f j‖ ^ 2 := by
  let S_C : ℂ := (1 / (l : ℂ)) * ∑ j ∈ range l,
    (1 - (a : ℂ) * e2pi (-((j : ℝ) / (l : ℝ))))⁻¹ * ((‖cycFourier l f j‖ ^ 2 : ℝ) : ℂ)
  have hS_re : S_C.re = (1 / (l : ℝ)) * ∑ j ∈ range l,
      ((1 - a * cos (2 * pi * (j : ℝ) / (l : ℝ))) /
        (1 - 2 * a * cos (2 * pi * (j : ℝ) / (l : ℝ)) + a ^ 2)) *
      ‖cycFourier l f j‖ ^ 2 := by
    simp only [S_C]
    rw [show (1 / (l : ℂ)) = ((1 / (l : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine sum_congr rfl fun j _ => ?_
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; congr 1
    set θ : ℝ := 2 * pi * (j : ℝ) / (l : ℝ)
    set z : ℂ := 1 - (a : ℂ) * e2pi (-((j : ℝ) / (l : ℝ)))
    have hre : z.re = 1 - a * cos θ := by
      simp only [z, Complex.sub_re, Complex.one_re, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, re_e2pi]
      rw [show 2 * pi * -((j : ℝ) / (l : ℝ)) = -θ by simp only [θ]; ring, Real.cos_neg]
    have him : z.im = a * sin θ := by
      simp only [z, Complex.sub_im, Complex.one_im, mul_im, ofReal_re,
        ofReal_im, zero_mul, add_zero, im_e2pi]
      rw [show 2 * pi * -((j : ℝ) / (l : ℝ)) = -θ by simp only [θ]; ring, Real.sin_neg]; ring
    have hns : Complex.normSq z = 1 - 2 * a * cos θ + a ^ 2 := by
      rw [Complex.normSq_apply, hre, him]; nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [Complex.inv_re, hre, hns]
  have hS_eq : S_C = (((1 - a ^ l)⁻¹ * ∑ k ∈ range l, a ^ k *
      ∑ i : Fin l, f i * f ⟨(i.val + k) % l, mod_lt _ (NeZero.pos l)⟩ : ℝ) : ℂ) := by
    let g : ℕ → ℕ → Fin l → Fin l → ℂ := fun j k i h =>
      (f i : ℂ) * (f h : ℂ) *
        e2pi ((((h.val : ℤ) - (i.val : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ))
    have hterm : ∀ j ∈ range l,
        (1 - (a : ℂ) * e2pi (-((j : ℝ) / (l : ℝ))))⁻¹ * ((‖cycFourier l f j‖ ^ 2 : ℝ) : ℂ) =
        (1 - (a : ℂ) ^ l)⁻¹ * ∑ k ∈ range l, (a : ℂ) ^ k *
          ∑ i : Fin l, ∑ h : Fin l, g j k i h := fun j _ => by
      rw [inv_one_sub_mul_e2pi_geom l ha0 ha1 j, cycFourier_norm_sq_expand l f j, mul_assoc,
        sum_mul]
      refine congrArg ((1 - (a : ℂ) ^ l)⁻¹ * ·) (sum_congr rfl fun k _ => ?_)
      rw [mul_assoc, mul_sum]
      refine congrArg ((a : ℂ) ^ k * ·) (sum_congr rfl fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      have harg : -((k : ℝ) * (j : ℝ) / (l : ℝ)) +
          (((h.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ) =
          (((h.val : ℤ) - (i.val : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ) := by
        push_cast; ring
      dsimp only [g]; rw [← harg, e2pi_add]; ring
    have hstep : S_C = (1 - (a : ℂ) ^ l)⁻¹ * ∑ k ∈ range l, (a : ℂ) ^ k *
        ∑ i : Fin l, ∑ h : Fin l, (f i : ℂ) * (f h : ℂ) *
          ((1 / (l : ℂ)) * ∑ j ∈ range l,
            e2pi ((((h.val : ℤ) - (i.val : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) / (l : ℝ))) := by
      simp only [S_C]
      rw [sum_congr rfl hterm, ← mul_sum, ← mul_assoc, mul_comm (1 / (l : ℂ)),
        mul_assoc]
      refine congrArg ((1 - (a : ℂ) ^ l)⁻¹ * ·) ?_
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun h _ => sum_congr rfl fun j _ => by dsimp only [g]; ring
    rw [hstep]; simp_rw [cycResolvent_orth_inner l f]; push_cast; rfl
  rw [cycResolvent_quadForm_expand l ha0 ha1 f, ← hS_re, hS_eq, ofReal_re]

/-! ## Part 2: Full-Permutation Block-Diagonal Resolvent & Cycle Decomposition -/

noncomputable def cycleLen {α : Type*} (σ : Equiv.Perm α) (x : α) : ℕ :=
  Function.minimalPeriod (σ : α → α) x

theorem iterate_cycleLen {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ : α → α)^[cycleLen σ x] x = x := Function.iterate_minimalPeriod

theorem iterate_mod_cycleLen {α : Type*} (σ : Equiv.Perm α) (x : α) (k : ℕ) :
    (σ : α → α)^[k % cycleLen σ x] x = (σ : α → α)^[k] x :=
  Function.iterate_mod_minimalPeriod_eq

theorem iterate_injOn_range_cycleLen {α : Type*} (σ : Equiv.Perm α) (x : α) :
    Set.InjOn (fun k : ℕ => (σ : α → α)^[k] x) (range (cycleLen σ x)) := by
  have haux : ∀ {u v : ℕ}, u < v → v < cycleLen σ x →
      (σ : α → α)^[u] x = (σ : α → α)^[v] x → False := by
    intro u v hlt hv huv
    have hiter : (σ : α → α)^[u] ((σ : α → α)^[v - u] x) = (σ : α → α)^[u] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), huv]
    have hfix : Function.IsPeriodicPt (σ : α → α) (v - u) x := (σ.injective.iterate u) hiter
    have hle : cycleLen σ x ≤ v - u := hfix.minimalPeriod_le (Nat.sub_pos_of_lt hlt)
    omega
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb; dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · exact absurd hab (haux hlt hb)
  · rfl
  · exact absurd hab.symm (haux hlt ha)

section PermBlockDiag

variable {α : Type*} [Fintype α] [DecidableEq α]

def permMat (σ : Equiv.Perm α) : Matrix α α ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

omit [DecidableEq α] in
theorem perm_isPeriodicPt (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts (σ : α → α) := by
  rw [Function.mem_periodicPts]
  refine ⟨orderOf σ, orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ), ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt,
    congrFun (Equiv.Perm.coe_pow σ (orderOf σ)).symm x, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

omit [DecidableEq α] in
theorem cycleLen_pos (σ : Equiv.Perm α) (x : α) : 0 < cycleLen σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (perm_isPeriodicPt σ x)

omit [DecidableEq α] in
theorem cycleLen_ne_zero (σ : Equiv.Perm α) (x : α) : cycleLen σ x ≠ 0 :=
  ne_of_gt (cycleLen_pos σ x)

omit [DecidableEq α] in
theorem cycleLen_apply (σ : Equiv.Perm α) (x : α) : cycleLen σ (σ x) = cycleLen σ x :=
  Function.minimalPeriod_apply (perm_isPeriodicPt σ x)

omit [DecidableEq α] in
theorem cycleLen_iterate (σ : Equiv.Perm α) (x : α) (k : ℕ) :
    cycleLen σ ((σ : α → α)^[k] x) = cycleLen σ x := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', cycleLen_apply, ih]

noncomputable def cycleFinset (σ : Equiv.Perm α) (x : α) : Finset α :=
  (range (cycleLen σ x)).image (fun k => (σ : α → α)^[k] x)

theorem mem_cycleFinset_self (σ : Equiv.Perm α) (x : α) : x ∈ cycleFinset σ x :=
  mem_image.mpr ⟨0, mem_range.mpr (cycleLen_pos σ x), rfl⟩

theorem cycleFinset_nonempty (σ : Equiv.Perm α) (x : α) : (cycleFinset σ x).Nonempty :=
  ⟨x, mem_cycleFinset_self σ x⟩

omit [Fintype α] in
theorem card_cycleFinset (σ : Equiv.Perm α) (x : α) : (cycleFinset σ x).card = cycleLen σ x := by
  unfold cycleFinset
  rw [card_image_of_injOn (iterate_injOn_range_cycleLen σ x), card_range]

theorem mem_cycleFinset_iff_exists_iterate (σ : Equiv.Perm α) (x y : α) :
    y ∈ cycleFinset σ x ↔ ∃ k : ℕ, (σ : α → α)^[k] x = y := by
  constructor
  · intro hy; rcases mem_image.mp hy with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact mem_image.mpr ⟨k % cycleLen σ x,
      mem_range.mpr (mod_lt k (cycleLen_pos σ x)), iterate_mod_cycleLen σ x k⟩

theorem cycleFinset_eq_of_mem (σ : Equiv.Perm α) {x y : α} (hy : y ∈ cycleFinset σ x) :
    cycleFinset σ y = cycleFinset σ x := by
  rcases (mem_cycleFinset_iff_exists_iterate σ x y).mp hy with ⟨k, rfl⟩
  ext z; rw [mem_cycleFinset_iff_exists_iterate, mem_cycleFinset_iff_exists_iterate]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m + k, Function.iterate_add_apply _ _ _ _⟩
  · rintro ⟨m, rfl⟩
    have hl := cycleLen_pos σ x
    let r := (m + (cycleLen σ x - k % cycleLen σ x)) % cycleLen σ x
    refine ⟨r, ?_⟩
    rw [← Function.iterate_add_apply, ← iterate_mod_cycleLen σ x (r + k),
      ← iterate_mod_cycleLen σ x m]
    congr 1
    have hkm : k % cycleLen σ x ≤ cycleLen σ x := le_of_lt (mod_lt k hl)
    have h1 : (r + k) % cycleLen σ x =
        (m + (cycleLen σ x - k % cycleLen σ x) + k % cycleLen σ x) % cycleLen σ x := by
      simp only [r]; rw [Nat.add_mod, mod_mod, ← Nat.add_mod, Nat.add_mod, Nat.add_mod (m + _)]
      simp
    rw [h1, show m + (cycleLen σ x - k % cycleLen σ x) + k % cycleLen σ x = m + cycleLen σ x by omega,
      Nat.add_mod_right]

noncomputable def permCycles (σ : Equiv.Perm α) : Finset (Finset α) :=
  univ.image (cycleFinset σ)

theorem permCycles_disjoint (σ : Equiv.Perm α) {C₁ C₂ : Finset α}
    (h1 : C₁ ∈ permCycles σ) (h2 : C₂ ∈ permCycles σ) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [disjoint_left]; intro y hy1 hy2
  rcases mem_image.mp h1 with ⟨x₁, _, rfl⟩
  rcases mem_image.mp h2 with ⟨x₂, _, rfl⟩
  exact hne ((cycleFinset_eq_of_mem σ hy1).symm.trans (cycleFinset_eq_of_mem σ hy2))

theorem permCycles_biUnion (σ : Equiv.Perm α) : (permCycles σ).biUnion id = univ := by
  ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩, mem_cycleFinset_self σ x⟩

theorem permCycles_nonempty (σ : Equiv.Perm α) {C : Finset α} (hC : C ∈ permCycles σ) :
    C.Nonempty := by rcases mem_image.mp hC with ⟨x, _, rfl⟩; exact cycleFinset_nonempty σ x

theorem permCycles_card_pos (σ : Equiv.Perm α) {C : Finset α} (hC : C ∈ permCycles σ) :
    0 < C.card := card_pos.mpr (permCycles_nonempty σ hC)

theorem cycleLen_eq_card_of_mem_permCycles (σ : Equiv.Perm α) {C : Finset α}
    (hC : C ∈ permCycles σ) {r : α} (hr : r ∈ C) : cycleLen σ r = C.card := by
  rcases mem_image.mp hC with ⟨x, _, rfl⟩
  rw [← card_cycleFinset σ r, cycleFinset_eq_of_mem σ hr]

theorem permMat_pow_apply (σ : Equiv.Perm α) (k : ℕ) (x y : α) :
    ((permMat σ) ^ k) x y = if (σ : α → α)^[k] x = y then 1 else 0 := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Function.iterate_zero_apply]
    by_cases h : x = y <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih]; unfold permMat; simp only [Matrix.of_apply]
    rw [sum_eq_single ((σ : α → α)^[k] x)]
    · simp [Function.iterate_succ_apply']
    · intro b _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (mem_univ _) hm

theorem permMat_pow_orderOf (σ : Equiv.Perm α) : (permMat σ) ^ (orderOf σ) = 1 := by
  ext x y; rw [permMat_pow_apply, Matrix.one_apply,
    congrFun (Equiv.Perm.coe_pow σ (orderOf σ)).symm x, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

theorem isUnit_one_sub_smul_permMat (σ : Equiv.Perm α) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsUnit (1 - a • permMat σ) := by
  have hm : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  exact ⟨⟨1 - a • permMat σ,
    (1 - a ^ orderOf σ)⁻¹ • ∑ k ∈ range (orderOf σ), a ^ k • (permMat σ) ^ k,
    mat_geom_right_inv (permMat σ) hm (permMat_pow_orderOf σ) ha0 ha1,
    mat_geom_left_inv (permMat σ) hm (permMat_pow_orderOf σ) ha0 ha1⟩, rfl⟩

theorem one_sub_smul_permMat_inv_mulVec (σ : Equiv.Perm α) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (f : α → ℝ) (x : α) :
    ((1 - a • permMat σ)⁻¹.mulVec f) x =
      (1 - a ^ (cycleLen σ x))⁻¹ *
        ∑ k ∈ range (cycleLen σ x), a ^ k * f ((σ : α → α)^[k] x) := by
  let v : α → ℝ := fun y =>
    (1 - a ^ (cycleLen σ y))⁻¹ *
      ∑ k ∈ range (cycleLen σ y), a ^ k * f ((σ : α → α)^[k] y)
  have hmul : (1 - a • permMat σ).mulVec v = f := by
    ext y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hP : (permMat σ).mulVec v y = v (σ y) := by
      rw [Matrix.mulVec, dotProduct, sum_eq_single (σ y)]
      · simp [permMat]
      · intro b _ hne; simp [permMat, Ne.symm hne]
      · intro hm; exact absurd (mem_univ _) hm
    rw [hP]; simp only [v, cycleLen_apply]
    set l := cycleLen σ y
    have h1al : 1 - a ^ l ≠ 0 := by
      linarith [pow_lt_one₀ (le_of_lt ha0) ha1 (cycleLen_ne_zero σ y)]
    have hshift :
        a * ((1 - a ^ l)⁻¹ * ∑ k ∈ range l, a ^ k * f ((σ : α → α)^[k] (σ y))) =
        (1 - a ^ l)⁻¹ * ∑ k ∈ range l, a ^ (k + 1) * f ((σ : α → α)^[k + 1] y) := by
      rw [← mul_assoc, mul_comm a, mul_assoc, mul_sum]
      congr 1; exact sum_congr rfl fun k _ => by
        rw [Function.iterate_succ_apply, ← mul_assoc, ← pow_succ']
    rw [hshift, ← mul_sub, ← sum_sub_distrib,
      sum_range_sub' (fun k => a ^ k * f ((σ : α → α)^[k] y)) l,
      pow_zero, one_mul, Function.iterate_zero_apply, iterate_cycleLen]
    field_simp
  have hinv_mul : (1 - a • permMat σ)⁻¹ * (1 - a • permMat σ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_permMat σ ha0 ha1))
  have hv : (1 - a • permMat σ)⁻¹.mulVec f = v := by
    rw [← hmul, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  exact congrFun hv x

noncomputable def cycleFun (σ : Equiv.Perm α) (r : α) (f : α → ℝ) :
    Fin (cycleLen σ r) → ℝ := fun k => f ((σ : α → α)^[k.val] r)

noncomputable def permCycleFourierNorm (σ : Equiv.Perm α) (C : Finset α)
    (f : α → ℝ) (j : ℕ) : ℝ :=
  if h : C.Nonempty then ‖cycFourier (cycleLen σ h.choose) (cycleFun σ h.choose f) j‖ else 0

theorem permCycleFourierNorm_eq (σ : Equiv.Perm α) {C : Finset α}
    (hC : C ∈ permCycles σ) {r : α} (hr : r ∈ C) (f : α → ℝ) (j : ℕ) :
    permCycleFourierNorm σ C f j = ‖cycFourier (cycleLen σ r) (cycleFun σ r f) j‖ := by
  have hne : C.Nonempty := ⟨r, hr⟩
  simp only [permCycleFourierNorm, hne, dite_eq_left]
  set r₀ := hne.choose
  have hr₀ : r₀ ∈ C := hne.choose_spec
  rcases mem_image.mp hC with ⟨x, _, rfl⟩
  have hr₀' : r₀ ∈ cycleFinset σ r := by rwa [cycleFinset_eq_of_mem σ hr]
  rcases mem_image.mp hr₀' with ⟨m, hm, hm_eq⟩
  have hl_eq : cycleLen σ r₀ = cycleLen σ r := by rw [← hm_eq, cycleLen_iterate]
  have : NeZero (cycleLen σ r) := ⟨cycleLen_ne_zero σ r⟩
  have hcf : cycFourier (cycleLen σ r₀) (cycleFun σ r₀ f) j =
      cycFourier (cycleLen σ r)
        (fun k => cycleFun σ r f ⟨(m + k.val) % cycleLen σ r, mod_lt _ (cycleLen_pos σ r)⟩) j := by
    unfold cycFourier; rw [← Equiv.sum_comp (finCongr hl_eq.symm)]
    refine sum_congr rfl fun k _ => ?_
    simp only [finCongr_apply, Fin.val_cast, cycleFun, hl_eq]
    rw [← hm_eq, ← Function.iterate_add_apply, iterate_mod_cycleLen, Nat.add_comm]
  rw [hcf]
  exact cycFourier_shift_norm (cycleLen σ r) (cycleFun σ r f) ⟨m, mem_range.mp hm⟩ j

theorem permResolvent_cycle_sum_eq (σ : Equiv.Perm α) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {C : Finset α} (hC : C ∈ permCycles σ) {r : α} (hr : r ∈ C) (f : α → ℝ) :
    ∑ x ∈ C, f x * ((1 - a • permMat σ)⁻¹.mulVec f x) =
      (1 / (C.card : ℝ)) * ∑ j ∈ range C.card,
        ((1 - a * cos (2 * pi * (j : ℝ) / (C.card : ℝ))) /
          (1 - 2 * a * cos (2 * pi * (j : ℝ) / (C.card : ℝ)) + a ^ 2)) *
        (permCycleFourierNorm σ C f j) ^ 2 := by
  have hl_eq := cycleLen_eq_card_of_mem_permCycles σ hC hr
  have : NeZero (cycleLen σ r) := ⟨cycleLen_ne_zero σ r⟩
  have hC_eq : C = cycleFinset σ r := by
    rcases mem_image.mp hC with ⟨x, _, rfl⟩; exact (cycleFinset_eq_of_mem σ hr).symm
  have hsumC : ∑ x ∈ C, f x * ((1 - a • permMat σ)⁻¹.mulVec f x) =
      ∑ i : Fin (cycleLen σ r), cycleFun σ r f i *
        ((1 - a • cycShift (cycleLen σ r))⁻¹.mulVec (cycleFun σ r f) i) := by
    rw [hC_eq, cycleFinset, sum_image (iterate_injOn_range_cycleLen σ r),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [one_sub_smul_permMat_inv_mulVec σ ha0 ha1,
      one_sub_smul_cycShift_inv_eq (cycleLen σ r) ha0 ha1, cycleLen_iterate]
    simp only [cycleFun, cycResolvent, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_mulVec, Finset.sum_apply, cycShift_pow_mulVec]
    congr 2; exact sum_congr rfl fun k _ => by
      rw [← Function.iterate_add_apply, iterate_mod_cycleLen, Nat.add_comm]
  rw [hsumC, cycResolvent_quadForm_eq_fourier (cycleLen σ r) ha0 ha1 (cycleFun σ r f)]
  simp_rw [← hl_eq]; congr 1
  exact sum_congr rfl fun j _ => by rw [permCycleFourierNorm_eq σ hC hr f j]

theorem permResolvent_quadForm_eq_sum_cycles (σ : Equiv.Perm α) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (f : α → ℝ) :
    ∑ x : α, f x * ((1 - a • permMat σ)⁻¹.mulVec f x) =
      ∑ C ∈ permCycles σ, (1 / (C.card : ℝ)) * ∑ j ∈ range C.card,
        ((1 - a * cos (2 * pi * (j : ℝ) / (C.card : ℝ))) /
          (1 - 2 * a * cos (2 * pi * (j : ℝ) / (C.card : ℝ)) + a ^ 2)) *
        (permCycleFourierNorm σ C f j) ^ 2 := by
  have hpart : ∑ x : α, f x * ((1 - a • permMat σ)⁻¹.mulVec f x) =
      ∑ C ∈ permCycles σ, ∑ x ∈ C, f x * ((1 - a • permMat σ)⁻¹.mulVec f x) := by
    rw [← permCycles_biUnion σ, sum_biUnion]
    · rfl
    · intro C₁ h1 C₂ h2 hne; exact permCycles_disjoint σ h1 h2 hne
  rw [hpart]
  refine sum_congr rfl fun C hC => ?_
  rcases permCycles_nonempty σ hC with ⟨r, hr⟩
  exact permResolvent_cycle_sum_eq σ ha0 ha1 hC hr f

omit [Fintype α] [DecidableEq α] in
private theorem permCycle_term_nonneg (σ : Equiv.Perm α) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : α → ℝ) (C : Finset α) :
    0 ≤ (1 / (C.card : ℝ)) * ∑ j ∈ range C.card,
      ((1 - a * cos (2 * pi * (j : ℝ) / (C.card : ℝ))) /
        (1 - 2 * a * cos (2 * pi * (j : ℝ) / (C.card : ℝ)) + a ^ 2)) *
      (permCycleFourierNorm σ C f j) ^ 2 :=
  mul_nonneg (by positivity) (sum_nonneg fun j _ =>
    mul_nonneg (fourierMult_nonneg ha0 ha1 _) (sq_nonneg _))

theorem permResolvent_quadForm_ge_subset_cycles (σ : Equiv.Perm α) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (f : α → ℝ)
    (S : Finset (Finset α)) (hS : S ⊆ permCycles σ)
    (N : Finset α → ℕ) (hN : ∀ C ∈ S, N C < C.card) :
    ∑ C ∈ S, (1 / (C.card : ℝ)) * ∑ j ∈ range (N C + 1),
      (q / (q ^ 2 + (2 * pi * (j : ℝ) / (C.card : ℝ)) ^ 2)) *
        (permCycleFourierNorm σ C f j) ^ 2 ≤
    ∑ x : α, f x * ((1 - (1 - q) • permMat σ)⁻¹.mulVec f x) := by
  have ha0 : 0 < 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  rw [permResolvent_quadForm_eq_sum_cycles σ ha0 ha1 f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS fun C _ _ =>
    permCycle_term_nonneg σ ha0 ha1 f C)
  refine sum_le_sum fun C hC => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (fourierMult_ge hq0 hq1 _) (sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt (hN C hC)))
      fun j _ _ => mul_nonneg (fourierMult_nonneg ha0 ha1 _) (sq_nonneg _))

theorem permResolvent_quadForm_ge_lowFreq_Q22 (σ : Equiv.Perm α) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (f : α → ℝ)
    (S : Finset (Finset α)) (hS : S ⊆ permCycles σ)
    (N : Finset α → ℕ) (hN : ∀ C ∈ S, (N C : ℝ) ≤ q * (C.card : ℝ)) :
    (1 / ((1 + 4 * pi ^ 2) * q * (Fintype.card α : ℝ))) *
      ∑ C ∈ S, ∑ j ∈ range (N C + 1), (permCycleFourierNorm σ C f j) ^ 2 ≤
    ∑ x : α, f x * ((1 - (1 - q) • permMat σ)⁻¹.mulVec f x) := by
  have ha0 : 0 < 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  have hN_lt : ∀ C ∈ S, N C < C.card := fun C hC => by
    have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (permCycles_card_pos σ (hS hC))
    have hlt : (N C : ℝ) < (C.card : ℝ) := lt_of_le_of_lt (hN C hC) (by nlinarith)
    exact_mod_cast hlt
  rw [permResolvent_quadForm_eq_sum_cycles σ ha0 ha1 f, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS fun C _ _ =>
    permCycle_term_nonneg σ ha0 ha1 f C)
  refine sum_le_sum fun C hC => ?_
  have hCpos := permCycles_card_pos σ (hS hC)
  have hCposR : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCpos
  have hV_ge : (C.card : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr (card_le_univ C)
  rw [mul_sum, mul_sum]
  refine le_trans (sum_le_sum fun j hj => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt (hN_lt C hC)))
      fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (fourierMult_nonneg ha0 ha1 _) (sq_nonneg _)))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hj_le : (j : ℝ) ≤ q * (C.card : ℝ) :=
    le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))) (hN C hC)
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hV_ge (by positivity)))
    (fourierMult_div_len_ge_lowFreq hq0 hq1 hCpos hj_le)

end PermBlockDiag

/-! ## Part 3: Fejér Kernel and Discrete Arc Discrepancy Bound (eq (Q23)) -/

noncomputable def fejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
    (1 - (|j| : ℝ) / ((N : ℝ) + 1)) * cos (2 * pi * (j : ℝ) * x)

noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem fejerKernel_ofReal_eq_sum_exp (N : ℕ) (x : ℝ) :
    (fejerKernel N x : ℂ) =
      ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        ((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * x) := by
  have hsin_zero : ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
      (1 - (|j| : ℝ) / ((N : ℝ) + 1)) * sin (2 * pi * (j : ℝ) * x) = 0 := by
    have hneg :
        ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
          (1 - (|j| : ℝ) / ((N : ℝ) + 1)) * sin (2 * pi * (j : ℝ) * x) =
        ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
          -((1 - (|j| : ℝ) / ((N : ℝ) + 1)) * sin (2 * pi * (j : ℝ) * x)) := by
      refine Finset.sum_bij (fun j _ => -j) (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j₁ _ j₂ _ h => by omega)
        (fun j hj => ⟨-j, by simp only [mem_Icc] at hj ⊢; omega, neg_neg j⟩) fun j _ => ?_
      rw [Int.cast_neg, abs_neg,
        show 2 * pi * -(j : ℝ) * x = -(2 * pi * (j : ℝ) * x) by ring, Real.sin_neg]; ring
    rw [sum_neg_distrib] at hneg; linarith
  apply Complex.ext
  · simp only [ofReal_re, Complex.re_sum, fejerKernel]
    exact sum_congr rfl fun j _ => by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_e2pi]
      congr 2; ring
  · simp only [ofReal_im, Complex.im_sum]
    have him : ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        (((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * x)).im =
        ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
          (1 - (|j| : ℝ) / ((N : ℝ) + 1)) * sin (2 * pi * (j : ℝ) * x) :=
      sum_congr rfl fun j _ => by
        rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, im_e2pi]
        congr 2; ring
    rw [him, hsin_zero]

theorem fejerKernel_eq_sq_norm (N : ℕ) (x : ℝ) :
    fejerKernel N x =
      (1 / ((N : ℝ) + 1)) * ‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2 := by
  have hC : (((1 / ((N : ℝ) + 1)) *
      ‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) = (fejerKernel N x : ℂ) := by
    rw [ofReal_mul, fejerKernel_ofReal_eq_sum_exp]
    have hnormsq : ((‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (range (N + 1)) ×ˢ (range (N + 1)),
          e2pi ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
      have hmul : ((‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
          (∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)) *
            starRingEnd ℂ (∑ m ∈ range (N + 1), e2pi ((m : ℝ) * x)) := by
        rw [mul_conj, normSq_eq_norm_sq]
      rw [hmul, map_sum, sum_mul, sum_product]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by rw [conj_e2pi, ← e2pi_add]; congr 1; push_cast; ring
    have hmaps : ∀ p ∈ (range (N + 1)) ×ˢ (range (N + 1)),
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Icc (-(N : ℤ)) (N : ℤ) := fun p hp => by
      simp only [mem_product, mem_range, mem_Icc] at hp ⊢; omega
    have hcard : ∀ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        (((range (N + 1)) ×ˢ (range (N + 1))).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card = N + 1 - j.natAbs := fun j hj => by
      simp only [mem_Icc] at hj; rw [← card_range (N + 1 - j.natAbs)]
      by_cases hj0 : 0 ≤ j
      · exact card_bij (fun (p : ℕ × ℕ) _ => p.2)
          (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega)
          (fun p₁ h₁ p₂ h₂ h => by simp only [mem_filter, mem_product, mem_range] at h₁ h₂; ext <;> omega)
          (fun m hm => ⟨(m + j.natAbs, m), by simp only [mem_filter, mem_product, mem_range] at hm ⊢; omega, rfl⟩)
      · exact card_bij (fun (p : ℕ × ℕ) _ => p.1)
          (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega)
          (fun p₁ h₁ p₂ h₂ h => by simp only [mem_filter, mem_product, mem_range] at h₁ h₂; ext <;> omega)
          (fun k hk => ⟨(k, k + j.natAbs), by simp only [mem_filter, mem_product, mem_range] at hk ⊢; omega, rfl⟩)
    rw [hnormsq, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hconst :
        ∑ p ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
          e2pi ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
        ((N + 1 - j.natAbs : ℕ) : ℂ) * e2pi ((j : ℝ) * x) := by
      have h1 : ∀ p ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
          e2pi ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) = e2pi ((j : ℝ) * x) := fun p hp => by
        rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl h1, sum_const, hcard j hj, nsmul_eq_mul]
    rw [hconst, ← mul_assoc]; congr 1
    simp only [mem_Icc] at hj
    have hjle : j.natAbs ≤ N + 1 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hreal : (1 / ((N : ℝ) + 1)) * ((N + 1 - j.natAbs : ℕ) : ℝ) =
        1 - (|j| : ℝ) / ((N : ℝ) + 1) := by
      rw [Nat.cast_sub hjle]
      have habs : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [habs]; push_cast; field_simp
    exact_mod_cast hreal
  exact_mod_cast hC.symm

theorem fejerKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fejerKernel N x := by
  rw [fejerKernel_eq_sq_norm]; positivity

theorem fejerKernel_even (N : ℕ) (x : ℝ) : fejerKernel N (-x) = fejerKernel N x := by
  unfold fejerKernel
  exact sum_congr rfl fun j _ => by
    rw [show 2 * pi * (j : ℝ) * (-x) = -(2 * pi * (j : ℝ) * x) by ring, Real.cos_neg]

theorem fejerKernel_periodic (N : ℕ) (x : ℝ) : fejerKernel N (x + 1) = fejerKernel N x := by
  have hC : (fejerKernel N (x + 1) : ℂ) = (fejerKernel N x : ℂ) := by
    rw [fejerKernel_ofReal_eq_sum_exp, fejerKernel_ofReal_eq_sum_exp]
    exact sum_congr rfl fun j _ => by congr 1; rw [mul_add, mul_one, e2pi_add_int]
  exact_mod_cast hC

theorem fejerKernel_continuous (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel; fun_prop

private theorem fejerKernel_ii (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fejerKernel N) volume a b :=
  (fejerKernel_continuous N).intervalIntegrable a b

theorem fejerKernel_integral_one (N : ℕ) (a : ℝ) :
    ∫ x in a..(a + 1), fejerKernel N x = 1 := by
  have hC : ((∫ x in a..(a + 1), fejerKernel N x : ℝ) : ℂ) = 1 := by
    rw [← integral_ofReal]; simp_rw [fejerKernel_ofReal_eq_sum_exp]
    rw [integral_finset_sum']
    · have hterm : ∀ j ∈ Icc (-(N : ℤ)) (N : ℤ),
          ∫ x in a..(a + 1), ((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * x) =
            if j = 0 then 1 else 0 := fun j _ => by
        rw [integral_const_mul, integral_e2pi_int_mul]; split_ifs with hj <;> simp [hj]
      rw [sum_congr rfl hterm, sum_ite_eq']
      have h0 : (0 : ℤ) ∈ Icc (-(N : ℤ)) (N : ℤ) := by simp only [mem_Icc]; omega
      simp [h0]
    · intro j _; exact (continuous_const.mul (continuous_e2pi_mul (j : ℝ))).intervalIntegrable _ _
  exact_mod_cast hC

theorem fejerKernel_integral_unit (N : ℕ) : ∫ x in (0 : ℝ)..1, fejerKernel N x = 1 := by
  simpa using fejerKernel_integral_one N 0

theorem abs_sin_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |sin (y + (k : ℝ) * pi)| = |sin y| := by
  rw [Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul]
  have hc : |cos ((k : ℝ) * pi)| = 1 := by
    have hsq := Real.sin_sq_add_cos_sq ((k : ℝ) * pi)
    rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at hsq
    have h1 : |cos ((k : ℝ) * pi)| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg (cos ((k : ℝ) * pi))]
  rw [hc, mul_one]

theorem abs_sin_pi_ge_two_distInt (x : ℝ) : 2 * distInt x ≤ |sin (pi * x)| := by
  set u := x - (round x : ℝ)
  rw [show pi * x = pi * u + (round x : ℝ) * pi by simp only [u]; ring,
    abs_sin_add_int_mul_pi]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round x
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ pi * |u|)
    (by nlinarith [Real.pi_pos] : pi * |u| ≤ pi / 2)
  have hsin_eq : sin (pi * |u|) = |sin (pi * u)| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [abs_of_nonneg hu0] at hu_le; nlinarith [Real.pi_pos]))]
    · have hneg_sin : 0 ≤ sin (pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by rw [abs_of_nonpos hu0] at hu_le; nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hneg_sin
      rw [abs_of_nonpos hu0, mul_neg, Real.sin_neg, abs_of_nonpos (by linarith)]
  have h2u : 2 / pi * (pi * |u|) = 2 * distInt x := by simp only [distInt, u]; field_simp
  linarith

theorem fejerKernel_le_inv_sin_sq (N : ℕ) {x : ℝ} (hs : sin (pi * x) ≠ 0) :
    fejerKernel N x ≤ 1 / (((N : ℝ) + 1) * sin (pi * x) ^ 2) := by
  rw [fejerKernel_eq_sq_norm]
  have hne : e2pi x ≠ 1 := by
    intro h1; have hn : ‖e2pi x - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [norm_e2pi_sub_one] at hn; exact hs (abs_eq_zero.mp (by linarith))
  have hgeom : ∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x) =
      ((e2pi x) ^ (N + 1) - 1) / (e2pi x - 1) := by
    rw [sum_congr rfl fun k _ => (e2pi_pow_nat x k).symm, geom_sum_eq hne]
  have hnum : ‖(e2pi x) ^ (N + 1) - 1‖ ≤ 2 := by
    calc ‖(e2pi x) ^ (N + 1) - 1‖ ≤ ‖(e2pi x) ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e2pi, one_pow, norm_one]; norm_num
  have hbound : ‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ≤ 1 / |sin (pi * x)| := by
    rw [hgeom, norm_div, norm_e2pi_sub_one]
    calc ‖(e2pi x) ^ (N + 1) - 1‖ / (2 * |sin (pi * x)|)
        ≤ 2 / (2 * |sin (pi * x)|) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos two_pos (abs_pos.mpr hs)))
      _ = 1 / |sin (pi * x)| := by field_simp
  have hsq : ‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2 ≤
      1 / sin (pi * x) ^ 2 := by
    have h1 := sq_le_sq' (by linarith [norm_nonneg (∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)),
      show (0 : ℝ) ≤ 1 / |sin (pi * x)| by positivity]) hbound
    rwa [div_pow, one_pow, sq_abs] at h1
  calc 1 / ((N : ℝ) + 1) * ‖∑ k ∈ range (N + 1), e2pi ((k : ℝ) * x)‖ ^ 2
      ≤ 1 / ((N : ℝ) + 1) * (1 / sin (pi * x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (((N : ℝ) + 1) * sin (pi * x) ^ 2) := one_div_mul_one_div _ _

theorem fejerKernel_tail_le (N : ℕ) {x : ℝ} (hx : 0 < distInt x) :
    fejerKernel N x ≤ 1 / (4 * ((N : ℝ) + 1) * (distInt x) ^ 2) := by
  have hsin_ge := abs_sin_pi_ge_two_distInt x
  have hsin_ne : sin (pi * x) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsin_ge; linarith
  have hsq : 4 * (distInt x) ^ 2 ≤ sin (pi * x) ^ 2 := by
    have h := sq_le_sq' (by linarith [abs_nonneg (sin (pi * x))]) hsin_ge
    rw [sq_abs] at h; linarith
  exact le_trans (fejerKernel_le_inv_sin_sq N hsin_ne)
    (one_div_le_one_div_of_le (show 0 < 4 * ((N : ℝ) + 1) * (distInt x) ^ 2 by positivity)
      (by nlinarith))

theorem fejerKernel_tail_integral_le (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫ x in δ..(1 - δ), fejerKernel N x ≤ 1 / (2 * ((N : ℝ) + 1) * δ) := by
  have hint1 := fejerKernel_ii N δ (1 / 2)
  have hint2 := fejerKernel_ii N (1 / 2) (1 - δ)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hsym : ∫ x in (1 / 2 : ℝ)..(1 - δ), fejerKernel N x =
      ∫ x in δ..(1 / 2 : ℝ), fejerKernel N x := by
    have h1 : ∫ x in (1 / 2 : ℝ)..(1 - δ), fejerKernel N x =
        ∫ x in (1 / 2 : ℝ)..(1 - δ), fejerKernel N (1 - x) :=
      integral_congr fun x _ => by
        rw [show 1 - x = (-x) + 1 by ring, fejerKernel_periodic, fejerKernel_even]
    rw [h1, integral_comp_sub_left (fejerKernel N) (1 : ℝ),
      show (1 : ℝ) - (1 - δ) = δ by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  rw [hsym]
  have hhalf : ∫ x in δ..(1 / 2 : ℝ), fejerKernel N x ≤ 1 / (4 * ((N : ℝ) + 1) * δ) := by
    let g : ℝ → ℝ := fun x => (1 / (4 * ((N : ℝ) + 1))) * (x ^ 2)⁻¹
    have hdom : ∀ x ∈ Set.Icc δ (1 / 2 : ℝ), fejerKernel N x ≤ g x := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le hδ0 hx.1
      have hsin_ge : 2 * x ≤ sin (pi * x) := by
        have h := Real.mul_le_sin (by positivity : 0 ≤ pi * x)
          (by nlinarith [hx.2, Real.pi_pos] : pi * x ≤ pi / 2)
        have h2 : 2 / pi * (pi * x) = 2 * x := by field_simp
        linarith
      have hsq : 4 * x ^ 2 ≤ sin (pi * x) ^ 2 := by
        have h := sq_le_sq' (by linarith) hsin_ge; linarith
      have hle := le_trans (fejerKernel_le_inv_sin_sq N (by linarith))
        (one_div_le_one_div_of_le (show 0 < 4 * ((N : ℝ) + 1) * x ^ 2 by positivity)
          (by nlinarith))
      have hg : 1 / (4 * ((N : ℝ) + 1) * x ^ 2) = g x := by simp only [g]; field_simp
      linarith
    have hg_cont : ContinuousOn g (Set.uIcc δ (1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le hδ1]
      exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx =>
          ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le hδ0 hx.1)))
    have hmono := integral_mono_on hδ1 hint1 hg_cont.intervalIntegrable hdom
    let G : ℝ → ℝ := fun x => -(1 / (4 * ((N : ℝ) + 1))) * x⁻¹
    have hderiv : ∀ x ∈ Set.uIcc δ (1 / 2 : ℝ), HasDerivAt G (g x) x := fun x hx => by
      rw [Set.uIcc_of_le hδ1] at hx
      have hd := (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le hδ0 hx.1))).const_mul
        (-(1 / (4 * ((N : ℝ) + 1))))
      convert hd using 1; simp only [g]; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable] at hmono
    have hbound : G (1 / 2) - G δ ≤ 1 / (4 * ((N : ℝ) + 1) * δ) := by
      simp only [G]
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 : -(1 / (4 * ((N : ℝ) + 1))) * (1 / 2 : ℝ)⁻¹ -
          (-(1 / (4 * ((N : ℝ) + 1))) * δ⁻¹) =
          1 / (4 * ((N : ℝ) + 1) * δ) - 1 / (2 * ((N : ℝ) + 1)) := by field_simp; ring
      rw [h1]; linarith [show 0 ≤ 1 / (2 * ((N : ℝ) + 1)) by positivity]
    exact le_trans hmono hbound
  have h2 : 1 / (4 * ((N : ℝ) + 1) * δ) + 1 / (4 * ((N : ℝ) + 1) * δ) =
      1 / (2 * ((N : ℝ) + 1) * δ) := by field_simp; ring
  linarith

/-! ## Parseval Identity for Trigonometric Polynomials -/

theorem trigPoly_parseval (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ j ∈ S, ‖c j‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ‖∑ j ∈ S, c j * e2pi ((j : ℝ) * x)‖ ^ 2 := by
  have hC : ((∑ j ∈ S, ‖c j‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x in (0 : ℝ)..1, ‖∑ j ∈ S, c j * e2pi ((j : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_ofReal]
    have hnormsq : ∀ x : ℝ,
        ((‖∑ j ∈ S, c j * e2pi ((j : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) * e2pi (((j - k : ℤ) : ℝ) * x) := fun x => by
      have h1 : ((‖∑ j ∈ S, c j * e2pi ((j : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
          (∑ j ∈ S, c j * e2pi ((j : ℝ) * x)) *
            starRingEnd ℂ (∑ k ∈ S, c k * e2pi ((k : ℝ) * x)) := by
        rw [mul_conj, normSq_eq_norm_sq]
      rw [h1, map_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [map_mul, conj_e2pi]
      have harg : (j : ℝ) * x + -((k : ℝ) * x) = ((j - k : ℤ) : ℝ) * x := by push_cast; ring
      rw [← harg, e2pi_add]; ring
    simp_rw [hnormsq]
    rw [integral_finset_sum']
    · rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [integral_finset_sum']
      · have hinner : ∀ k ∈ S,
            ∫ x in (0 : ℝ)..1, c j * starRingEnd ℂ (c k) * e2pi (((j - k : ℤ) : ℝ) * x) =
              if k = j then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := fun k _ => by
          rw [integral_const_mul]
          have hint := integral_e2pi_int_mul (j - k) 0; simp only [zero_add] at hint; rw [hint]
          by_cases hkj : k = j
          · subst hkj
            simp only [sub_self, ↓reduceIte, mul_one, mul_conj, normSq_eq_norm_sq]
          · simp [hkj, sub_ne_zero.mpr (Ne.symm hkj)]
        rw [sum_congr rfl hinner, sum_ite_eq' S j]; simp [hj]
      · intro k _
        exact (continuous_const.mul (continuous_e2pi_mul ((j - k : ℤ) : ℝ))).intervalIntegrable _ _
    · intro j _
      exact (continuous_finset_sum' S _ fun k _ =>
        continuous_const.mul (continuous_e2pi_mul _)).intervalIntegrable _ _
  exact_mod_cast hC

/-! ## Discrete Cyclic Arc Discrepancy Bound (eq (Q23)) -/

def cycArc (l : ℕ) [NeZero l] (h₀ : Fin l) (n : ℕ) : Finset (Fin l) :=
  (range n).image (fun k => ⟨(h₀.val + k) % l, mod_lt _ (NeZero.pos l)⟩)

def C_fejer : ℝ := 11

theorem C_fejer_pos : 0 < C_fejer := by unfold C_fejer; norm_num

private theorem cycArc_zero_eq (l : ℕ) [NeZero l] {n : ℕ} (hn : n ≤ l) :
    cycArc l ⟨0, NeZero.pos l⟩ n = univ.filter (fun h : Fin l => h.val < n) := by
  ext h
  simp only [cycArc, mem_image, mem_range, mem_filter, mem_univ,
    true_and, Nat.zero_add]
  constructor
  · rintro ⟨k, hk, hkh⟩
    have hval : h.val = k % l := by simpa using (congrArg Fin.val hkh).symm
    rwa [hval, mod_eq_of_lt (lt_of_lt_of_le hk hn)]
  · intro hh; exact ⟨h.val, hh, by ext; simp [mod_eq_of_lt h.isLt]⟩

private theorem cycArc_card (l : ℕ) [NeZero l] (h₀ : Fin l) {n : ℕ} (hn : n ≤ l) :
    (cycArc l h₀ n).card = n := by
  unfold cycArc
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hv : (h₀.val + a) % l = (h₀.val + b) % l := congrArg Fin.val hab
  have hcancel : ∀ t : ℕ, t < l → ((h₀.val + t) % l + (l - h₀.val)) % l = t := fun t ht => by
    rw [Nat.add_mod, mod_mod, ← Nat.add_mod,
      show h₀.val + t + (l - h₀.val) = l + t by omega, Nat.add_mod_left, mod_eq_of_lt ht]
  have h1 := hcancel a (lt_of_lt_of_le ha hn)
  have h2 := hcancel b (lt_of_lt_of_le hb hn)
  rw [hv] at h1; exact h1.symm.trans h2

private theorem sum_abs_total_bound (l : ℕ) [NeZero l] {V θ : ℝ} (hθ : 0 < θ)
    (N : ℕ) (μ f : Fin l → ℝ) :
    |∑ h : Fin l, (μ h - 1 / V)| ≤
      θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)| +
      θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
  have hsplit : ∑ h : Fin l, (μ h - 1 / V) =
      θ * ∑ h : Fin l, (θ⁻¹ * (μ h - 1 / V) - f h) + θ * ∑ h : Fin l, f h := by
    rw [← mul_add, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun h _ => by rw [sub_add_cancel, mul_inv_cancel_left₀ (ne_of_gt hθ)]
  have h1 : |θ * ∑ h : Fin l, (θ⁻¹ * (μ h - 1 / V) - f h)| ≤
      θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)| := by
    rw [abs_mul, abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) ?_) (le_of_lt hθ)
    exact sum_le_sum fun h _ => by rw [abs_sub_comm]
  have h0_le : |∑ h : Fin l, f h| ≤
      sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
    have h0eq : |∑ h : Fin l, f h| = ‖cycFourier l f 0‖ := by
      rw [cycFourier_zero, norm_real, Real.norm_eq_abs]
    rw [h0eq]
    have hsq : ‖cycFourier l f 0‖ ^ 2 ≤ ∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2 :=
      single_le_sum (f := fun j => ‖cycFourier l f j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (Nat.zero_lt_succ N))
    exact Real.le_sqrt_of_sq_le hsq
  have h2 : |θ * ∑ h : Fin l, f h| ≤
      θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
    rw [abs_mul, abs_of_pos hθ]; exact mul_le_mul_of_nonneg_left h0_le (le_of_lt hθ)
  rw [hsplit]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private theorem fejer_conv_bounds (N : ℕ) {α' β' : ℝ} (h0 : α' ≤ β') (h1 : β' - α' ≤ 1) (x : ℝ) :
    0 ≤ (∫ t in α'..β', fejerKernel N (x - t)) ∧ (∫ t in α'..β', fejerKernel N (x - t)) ≤ 1 := by
  rw [integral_comp_sub_left (fejerKernel N) x]
  refine ⟨integral_nonneg (by linarith) fun u _ => fejerKernel_nonneg N u, ?_⟩
  have hI1 := fejerKernel_ii N (x - β') (x - α')
  have hI2 := fejerKernel_ii N (x - α') (x - β' + 1)
  have hadd := integral_add_adjacent_intervals hI1 hI2
  have hnn : 0 ≤ ∫ u in (x - α')..(x - β' + 1), fejerKernel N u :=
    integral_nonneg (by linarith) fun u _ => fejerKernel_nonneg N u
  linarith [fejerKernel_integral_one N (x - β')]

private theorem fejer_conv_grid_sum_le (l : ℕ) [NeZero l] (N n : ℕ) (hn : n ≤ l)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hwrap : (n : ℝ) / (l : ℝ) + 2 * δ < 1) :
    let α' := -(1 / (2 * (l : ℝ))) - δ
    let β' := ((n : ℝ) - 1 / 2) / (l : ℝ) + δ
    ∑ h : Fin l, (∫ t in α'..β', fejerKernel N ((h.val : ℝ) / (l : ℝ) - t)) ≤
      (n : ℝ) + (4 * δ * (l : ℝ) + 2) + (l : ℝ) * (1 / (2 * ((N : ℝ) + 1) * δ)) := by
  intro α' β'
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  set ε : ℝ := 1 / (2 * ((N : ℝ) + 1) * δ)
  have hlen : β' - α' = (n : ℝ) / (l : ℝ) + 2 * δ := by simp only [α', β']; field_simp; ring
  have hQ_le1 : ∀ x : ℝ, (∫ t in α'..β', fejerKernel N (x - t)) ≤ 1 := fun x =>
    (fejer_conv_bounds N (by linarith [show 0 < (n : ℝ) / (l : ℝ) + 2 * δ by positivity])
      (by linarith) x).2
  let I_fin : Finset (Fin l) := univ.filter (fun h : Fin l => h.val < n)
  let B1 : Finset (Fin l) :=
    univ.filter (fun h : Fin l => n ≤ h.val ∧ (h.val : ℝ) < (n : ℝ) + 2 * δ * (l : ℝ))
  let B2 : Finset (Fin l) :=
    univ.filter (fun h : Fin l => n ≤ h.val ∧ (l : ℝ) - 2 * δ * (l : ℝ) - 1 < (h.val : ℝ))
  let M : ℕ := ⌊2 * δ * (l : ℝ)⌋₊ + 1
  have hM_le : (M : ℝ) ≤ 2 * δ * (l : ℝ) + 1 := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * δ * (l : ℝ) by positivity)]
  have hB1_card : B1.card ≤ M := by
    have h := card_le_card_of_injOn (s := B1) (t := range M) (fun h : Fin l => h.val - n)
      (fun h hh => by
        simp only [Finset.mem_coe, B1, mem_filter, mem_univ, true_and] at hh
        simp only [Finset.mem_coe, mem_range]
        have hltfl := Nat.lt_floor_add_one (2 * δ * (l : ℝ))
        have hnat : ((h.val - n : ℕ) : ℝ) < (M : ℝ) := by
          rw [Nat.cast_sub hh.1]; simp only [M, Nat.cast_add, Nat.cast_one]; linarith
        exact_mod_cast hnat)
      (fun h₁ hh₁ h₂ hh₂ heq => by
        simp only [Finset.mem_coe, B1, mem_filter, mem_univ, true_and] at hh₁ hh₂
        dsimp only at heq; ext; omega)
    simpa using h
  have hB2_card : B2.card ≤ M := by
    have h := card_le_card_of_injOn (s := B2) (t := range M)
      (fun h : Fin l => l - 1 - h.val)
      (fun h hh => by
        simp only [Finset.mem_coe, B2, mem_filter, mem_univ, true_and] at hh
        simp only [Finset.mem_coe, mem_range]
        have hltfl := Nat.lt_floor_add_one (2 * δ * (l : ℝ))
        have hcast : ((l - 1 - h.val : ℕ) : ℝ) = (l : ℝ) - 1 - (h.val : ℝ) := by
          rw [Nat.cast_sub (Nat.le_sub_one_of_lt h.isLt), Nat.cast_sub (NeZero.one_le)]; simp
        have hnat : ((l - 1 - h.val : ℕ) : ℝ) < (M : ℝ) := by
          rw [hcast]; simp only [M, Nat.cast_add, Nat.cast_one]; linarith
        exact_mod_cast hnat)
      (fun h₁ _ h₂ _ heq => by dsimp only at heq; have := h₁.isLt; have := h₂.isLt; ext; omega)
    simpa using h
  have hI_card : I_fin.card = n := by
    dsimp only [I_fin]; rw [← cycArc_zero_eq l hn]; exact cycArc_card l _ hn
  have hpt : ∀ h : Fin l, (∫ t in α'..β', fejerKernel N ((h.val : ℝ) / (l : ℝ) - t)) ≤
      (if h ∈ I_fin then (1 : ℝ) else 0) + (if h ∈ B1 then 1 else 0) +
        (if h ∈ B2 then 1 else 0) + ε := by
    intro h
    by_cases hI : h ∈ I_fin
    · simp only [hI, ite_true]
      have h2 : (0 : ℝ) ≤ if h ∈ B1 then 1 else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if h ∈ B2 then 1 else 0 := by split_ifs <;> norm_num
      linarith [hQ_le1 ((h.val : ℝ) / (l : ℝ)), show 0 ≤ ε by positivity]
    · by_cases hB1 : h ∈ B1
      · simp only [hI, ite_false, hB1, ite_true, zero_add]
        have h3 : (0 : ℝ) ≤ if h ∈ B2 then 1 else 0 := by split_ifs <;> norm_num
        linarith [hQ_le1 ((h.val : ℝ) / (l : ℝ)), show 0 ≤ ε by positivity]
      · by_cases hB2 : h ∈ B2
        · simp only [hI, hB1, ite_false, hB2, ite_true, zero_add]
          linarith [hQ_le1 ((h.val : ℝ) / (l : ℝ)), show 0 ≤ ε by positivity]
        · simp only [hI, hB1, hB2, ite_false, zero_add]
          have hge_n : n ≤ h.val := by
            simp only [I_fin, mem_filter, mem_univ, true_and, not_lt] at hI; exact hI
          have hfar1 : (n : ℝ) + 2 * δ * (l : ℝ) ≤ (h.val : ℝ) := by
            simp only [B1, mem_filter, mem_univ, true_and, not_and, not_lt] at hB1
            exact hB1 hge_n
          have hfar2 : (h.val : ℝ) ≤ (l : ℝ) - 2 * δ * (l : ℝ) - 1 := by
            simp only [B2, mem_filter, mem_univ, true_and, not_and, not_lt] at hB2
            exact hB2 hge_n
          set x : ℝ := (h.val : ℝ) / (l : ℝ)
          have hleft : δ ≤ x - β' := by
            have h2 : 2 * δ ≤ ((h.val : ℝ) - ((n : ℝ) - 1 / 2)) / (l : ℝ) := by
              rw [le_div_iff₀ hlpos]; linarith
            have h3 : x - β' = ((h.val : ℝ) - ((n : ℝ) - 1 / 2)) / (l : ℝ) - δ := by
              simp only [x, β']; ring
            linarith
          have hright : x - α' ≤ 1 - δ := by
            have h2 : ((h.val : ℝ) + 1 / 2) / (l : ℝ) ≤ 1 - 2 * δ := by
              rw [div_le_iff₀ hlpos]; linarith
            have h3 : x - α' = ((h.val : ℝ) + 1 / 2) / (l : ℝ) + δ := by
              simp only [x, α']; field_simp; ring
            linarith
          rw [integral_comp_sub_left (fejerKernel N) x]
          have hI1 := fejerKernel_ii N δ (x - β')
          have hI2 := fejerKernel_ii N (x - β') (x - α')
          have hI3 := fejerKernel_ii N (x - α') (1 - δ)
          have hadd1 := integral_add_adjacent_intervals hI1 hI2
          have hadd2 := integral_add_adjacent_intervals (hI1.trans hI2) hI3
          have hnn1 : 0 ≤ ∫ u in δ..(x - β'), fejerKernel N u :=
            integral_nonneg hleft fun u _ => fejerKernel_nonneg N u
          have hnn3 : 0 ≤ ∫ u in (x - α')..(1 - δ), fejerKernel N u :=
            integral_nonneg hright fun u _ => fejerKernel_nonneg N u
          linarith [fejerKernel_tail_integral_le N hδ0 hδ1]
  calc ∑ h : Fin l, (∫ t in α'..β', fejerKernel N ((h.val : ℝ) / (l : ℝ) - t))
      ≤ ∑ h : Fin l, ((if h ∈ I_fin then (1 : ℝ) else 0) + (if h ∈ B1 then 1 else 0) +
          (if h ∈ B2 then 1 else 0) + ε) := sum_le_sum fun h _ => hpt h
    _ = (I_fin.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) + (l : ℝ) * ε := by
      simp only [sum_add_distrib, sum_boole, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    _ ≤ (n : ℝ) + (4 * δ * (l : ℝ) + 2) + (l : ℝ) * ε := by
      have h1 : (B1.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hB1_card
      have h2 : (B2.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hB2_card
      rw [hI_card]; linarith

private theorem fejer_conv_spectral_le (l : ℕ) [NeZero l] (N : ℕ) (f : Fin l → ℝ)
    (α' β' s : ℝ)
    (hP_nn : ∀ x : ℝ, 0 ≤ s * ∫ t in α'..β', fejerKernel N (x - t))
    (hP_le : ∀ x : ℝ, s * ∫ t in α'..β', fejerKernel N (x - t) ≤ 2) :
    ∑ h : Fin l, (s * ∫ t in α'..β', fejerKernel N ((h.val : ℝ) / (l : ℝ) - t)) * f h ≤
      3 * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
  let P : ℝ → ℝ := fun x => s * ∫ t in α'..β', fejerKernel N (x - t)
  let c : ℤ → ℂ := fun j =>
    ((s * (1 - (|j| : ℝ) / ((N : ℝ) + 1)) : ℝ) : ℂ) * ∫ t in α'..β', e2pi (-((j : ℝ) * t))
  have hP_fourier : ∀ x : ℝ, (P x : ℂ) =
      ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), c j * e2pi ((j : ℝ) * x) := fun x => by
    simp only [P, ofReal_mul]
    rw [← integral_ofReal]; simp_rw [fejerKernel_ofReal_eq_sum_exp]
    rw [integral_finset_sum']
    · rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      have hsplit : ∀ t : ℝ,
          ((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * (x - t)) =
          (((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * x)) *
            e2pi (-((j : ℝ) * t)) := fun t => by rw [mul_assoc, ← e2pi_add]; congr 2; ring
      simp_rw [hsplit]; rw [integral_const_mul]
      simp only [c, ofReal_mul]; ring
    · intro j _
      have hcont : Continuous (fun t : ℝ =>
          ((1 - (|j| : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * e2pi ((j : ℝ) * (x - t))) := by
        unfold e2pi; fun_prop
      exact hcont.intervalIntegrable _ _
  have hc_l2 : ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ ^ 2 ≤ 4 := by
    rw [trigPoly_parseval]
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), c j * e2pi ((j : ℝ) * x)‖ ^ 2 ≤ 4 := fun x _ => by
      rw [← hP_fourier x, norm_real, Real.norm_of_nonneg (hP_nn x)]
      nlinarith [hP_le x, hP_nn x]
    have hint1 : IntervalIntegrable
        (fun x => ‖∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), c j * e2pi ((j : ℝ) * x)‖ ^ 2)
        volume 0 1 :=
      (Continuous.pow (Continuous.norm (continuous_finset_sum' _ _ fun j _ =>
        continuous_const.mul (continuous_e2pi_mul _))) 2).intervalIntegrable _ _
    simpa using integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1
      (continuous_const.intervalIntegrable _ _) hpt
  let A : ℤ → ℂ := fun j => ∑ h : Fin l, (f h : ℂ) * e2pi ((j : ℝ) * (h.val : ℝ) / (l : ℝ))
  have hsumC : ((∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h : ℝ) : ℂ) =
      ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), c j * A j := by
    push_cast
    have h1 : ∀ h : Fin l, (P ((h.val : ℝ) / (l : ℝ)) : ℂ) * (f h : ℂ) =
        ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ),
          c j * ((f h : ℂ) * e2pi ((j : ℝ) * (h.val : ℝ) / (l : ℝ))) := fun h => by
      rw [hP_fourier, sum_mul]; refine sum_congr rfl fun j _ => ?_
      rw [show (j : ℝ) * ((h.val : ℝ) / (l : ℝ)) = (j : ℝ) * (h.val : ℝ) / (l : ℝ) by ring]; ring
    simp_rw [h1]; rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp only [A, mul_sum]
  have hnorm_le : |∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h| ≤
      ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ * ‖A j‖ := by
    rw [show |∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h| =
        ‖((∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h : ℝ) : ℂ)‖ by
      rw [norm_real, Real.norm_eq_abs], hsumC]
    exact le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => by rw [norm_mul])
  have hCS : ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ * ‖A j‖ ≤
      sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ ^ 2) *
      sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖A j‖ ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ (fun j => ‖c j‖) (fun j => ‖A j‖))
  have hA_sym : ∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖A j‖ ^ 2 ≤
      2 * ∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2 := by
    let S₁ := (range (N + 1)).image (fun m : ℕ => (m : ℤ))
    let S₂ := (range (N + 1)).image (fun m : ℕ => -(m : ℤ))
    have hsplit : Icc (-(N : ℤ)) (N : ℤ) = S₁ ∪ S₂ := by
      ext j; simp only [S₁, S₂, mem_Icc, mem_union, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hj : 0 ≤ j
        · exact Or.inl ⟨j.toNat, by omega, by omega⟩
        · exact Or.inr ⟨(-j).toNat, by omega, by omega⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hunion : ∑ j ∈ S₁ ∪ S₂, ‖A j‖ ^ 2 ≤ ∑ j ∈ S₁, ‖A j‖ ^ 2 + ∑ j ∈ S₂, ‖A j‖ ^ 2 := by
      have h := sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun j => ‖A j‖ ^ 2)
      linarith [sum_nonneg (s := S₁ ∩ S₂) (fun j _ => sq_nonneg ‖A j‖)]
    have hp : ∑ j ∈ S₁, ‖A j‖ ^ 2 = ∑ m ∈ range (N + 1), ‖cycFourier l f m‖ ^ 2 := by
      dsimp only [S₁]
      rw [sum_image (fun a _ b _ h => Nat.cast_inj.mp h)]
      refine sum_congr rfl fun m _ => ?_
      simp only [A, cycFourier_eq_e2pi]; congr 2
    have hn : ∑ j ∈ S₂, ‖A j‖ ^ 2 = ∑ m ∈ range (N + 1), ‖cycFourier l f m‖ ^ 2 := by
      dsimp only [S₂]
      rw [sum_image (fun a _ b _ h => Nat.cast_inj.mp (neg_inj.mp h))]
      refine sum_congr rfl fun m _ => ?_
      have heq : A (-(m : ℤ)) = starRingEnd ℂ (cycFourier l f m) := cycFourier_conj_neg l f m
      rw [heq, Complex.norm_conj]
    rw [hsplit]; linarith
  have hsq_c : sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ ^ 2) ≤ 2 := by
    have h4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt hc_l2]
  have hsq_A : sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖A j‖ ^ 2) ≤
      sqrt 2 * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hA_sym
  have h2sq2 : 2 * sqrt 2 ≤ 3 := by
    have : sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hprod : sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ ^ 2) *
      sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖A j‖ ^ 2) ≤
      3 * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by
    calc sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖c j‖ ^ 2) *
          sqrt (∑ j ∈ Icc (-(N : ℤ)) (N : ℤ), ‖A j‖ ^ 2)
        ≤ 2 * (sqrt 2 * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2)) :=
          mul_le_mul hsq_c hsq_A (Real.sqrt_nonneg _) (by norm_num)
      _ = (2 * sqrt 2) * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) := by ring
      _ ≤ 3 * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h2sq2 (Real.sqrt_nonneg _)
  exact le_trans (le_abs_self _) (le_trans hnorm_le (le_trans hCS hprod))

private noncomputable def arcErr (l : ℕ) (V θ : ℝ) (N : ℕ) (μ f : Fin l → ℝ) : ℝ :=
  ((l : ℝ) / V) / sqrt (N : ℝ) + 1 / V +
    θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)| +
    θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2)

private theorem cycArc_upper_zero (l : ℕ) [NeZero l] {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ)
    {N : ℕ} (hN : 1 ≤ N) (μ f : Fin l → ℝ) (hμ : ∀ h, 0 ≤ μ h)
    {n : ℕ} (hn : n ≤ l) :
    ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) ≤ 10 * arcErr l V θ N μ f := by
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hsqN_pos : 0 < sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set t1 := ((l : ℝ) / V) / sqrt (N : ℝ)
  set t2 := 1 / V
  set t3 := θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)|
  set t4 := θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2)
  have hE : arcErr l V θ N μ f = t1 + t2 + t3 + t4 := rfl
  rw [hE]
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := mul_nonneg (le_of_lt hθ) (sum_nonneg fun _ _ => abs_nonneg _)
  have ht4 : 0 ≤ t4 := mul_nonneg (le_of_lt hθ) (Real.sqrt_nonneg _)
  have htot_le : ∑ h : Fin l, (μ h - 1 / V) ≤ t3 + t4 :=
    le_trans (le_abs_self _) (sum_abs_total_bound l (V := V) hθ N μ f)
  by_cases hN16 : N < 16
  · have hμ_le : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) ≤
        ∑ h : Fin l, (μ h - 1 / V) + (l : ℝ) / V := by
      have h1 := sum_le_sum (s := cycArc l ⟨0, NeZero.pos l⟩ n) fun h _ =>
        show μ h - 1 / V ≤ μ h by linarith [ht2]
      have h2 := sum_le_univ_sum_of_nonneg (s := cycArc l ⟨0, NeZero.pos l⟩ n) hμ
      have h3 : ∑ h : Fin l, μ h = ∑ h : Fin l, (μ h - 1 / V) + (l : ℝ) / V := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have hsq_le : sqrt (N : ℝ) ≤ 4 := by
      have h16 : sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_le_sqrt (show (N : ℝ) ≤ 16 by exact_mod_cast (show N ≤ 16 by omega))]
    have hlV_le : (l : ℝ) / V ≤ 4 * t1 := by
      have h1 : 1 ≤ 4 / sqrt (N : ℝ) := by rw [le_div_iff₀ hsqN_pos]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (l : ℝ) / V by positivity)
      have h3 : (l : ℝ) / V * (4 / sqrt (N : ℝ)) = 4 * t1 := by simp only [t1]; ring
      linarith
    linarith
  have hN_ge : 16 ≤ N := Nat.le_of_not_lt hN16
  set δ := 1 / sqrt ((N : ℝ) + 1)
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsqNp1_pos : 0 < sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hNp1_pos
  have hsqNp1_ge : 4 ≤ sqrt ((N : ℝ) + 1) := by
    have h4 : sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith [Real.sqrt_le_sqrt (show (16 : ℝ) ≤ (N : ℝ) + 1 by linarith)]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    simp only [δ]; rw [div_le_div_iff₀ hsqNp1_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hδ_le_inv_sqN : δ ≤ 1 / sqrt (N : ℝ) :=
    one_div_le_one_div_of_le hsqN_pos (Real.sqrt_le_sqrt (by linarith))
  by_cases hwrap : 1 ≤ (n : ℝ) / (l : ℝ) + 2 * δ
  · have hμ_le : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) ≤
        ∑ h : Fin l, (μ h - 1 / V) + ((l : ℝ) - (n : ℝ)) / V := by
      have hsum_sub : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) =
          (∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, μ h) - (n : ℝ) / V := by
        rw [sum_sub_distrib, sum_const, cycArc_card l _ hn, nsmul_eq_mul]; ring
      have htot_sub : ∑ h : Fin l, (μ h - 1 / V) = (∑ h : Fin l, μ h) - (l : ℝ) / V := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hmono := sum_le_univ_sum_of_nonneg (s := cycArc l ⟨0, NeZero.pos l⟩ n) hμ
      rw [sub_div]; linarith
    have hcomp : ((l : ℝ) - (n : ℝ)) / V ≤ 2 * t1 := by
      have hln : (l : ℝ) - (n : ℝ) ≤ 2 * δ * (l : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hwrap (le_of_lt hlpos)
        rw [one_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hlpos)] at h1; linarith
      have h2 := div_le_div_of_nonneg_right hln (le_of_lt hV)
      have h3 := mul_le_mul_of_nonneg_left hδ_le_inv_sqN (show 0 ≤ 2 * ((l : ℝ) / V) by positivity)
      have heq1 : (2 * δ * (l : ℝ)) / V = 2 * ((l : ℝ) / V) * δ := by ring
      have heq2 : 2 * ((l : ℝ) / V) * (1 / sqrt (N : ℝ)) = 2 * t1 := by simp only [t1]; ring
      linarith
    linarith
  push Not at hwrap
  set ε := 1 / (2 * ((N : ℝ) + 1) * δ)
  have hε_eq : ε = 1 / (2 * sqrt ((N : ℝ) + 1)) := by
    simp only [ε, δ]; have hsq := Real.sq_sqrt (le_of_lt hNp1_pos); field_simp; nlinarith
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le_eighth : ε ≤ 1 / 8 := by
    rw [hε_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]; linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hinv_le_two : (1 - ε)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1mε_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hinv_le_one_add : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ h1mε_pos]; nlinarith
  set α' := -(1 / (2 * (l : ℝ))) - δ
  set β' := ((n : ℝ) - 1 / 2) / (l : ℝ) + δ
  have hlen : β' - α' = (n : ℝ) / (l : ℝ) + 2 * δ := by simp only [α', β']; field_simp; ring
  let Q : ℝ → ℝ := fun x => ∫ t in α'..β', fejerKernel N (x - t)
  let P : ℝ → ℝ := fun x => (1 - ε)⁻¹ * Q x
  have hQb : ∀ x : ℝ, 0 ≤ Q x ∧ Q x ≤ 1 := fun x =>
    fejer_conv_bounds N (by linarith [show 0 < (n : ℝ) / (l : ℝ) + 2 * δ by positivity])
      (by linarith) x
  have hP_nn : ∀ x : ℝ, 0 ≤ P x := fun x => mul_nonneg (le_of_lt (inv_pos.mpr h1mε_pos)) (hQb x).1
  have hP_le2 : ∀ x : ℝ, P x ≤ 2 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (hQb x).2 (le_of_lt (inv_pos.mpr h1mε_pos)); linarith
  have hP_ge1 : ∀ h : Fin l, h.val < n → 1 ≤ P ((h.val : ℝ) / (l : ℝ)) := by
    intro h hh
    have hhle : (h.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
    have hcore : 1 - ε ≤ ∫ u in (-δ)..δ, fejerKernel N u := by
      have hadd := integral_add_adjacent_intervals (fejerKernel_ii N (-δ) δ) (fejerKernel_ii N δ (1 - δ))
      have hone : ∫ u in (-δ)..(1 - δ), fejerKernel N u = 1 := by
        rw [show 1 - δ = -δ + 1 by ring]; exact fejerKernel_integral_one N (-δ)
      linarith [fejerKernel_tail_integral_le N hδ_pos hδ_le_half]
    have hQ_ge : 1 - ε ≤ Q ((h.val : ℝ) / (l : ℝ)) := by
      simp only [Q]; rw [integral_comp_sub_left (fejerKernel N)]
      set x := (h.val : ℝ) / (l : ℝ)
      have hleft : x - β' ≤ -δ := by
        have h1 := div_nonpos_of_nonpos_of_nonneg (show (h.val : ℝ) - ((n : ℝ) - 1 / 2) ≤ 0 by linarith)
          (le_of_lt hlpos)
        have h2 : x - β' = ((h.val : ℝ) - ((n : ℝ) - 1 / 2)) / (l : ℝ) - δ := by simp only [x, β']; ring
        linarith
      have hright : δ ≤ x - α' := by
        have h1 : 0 ≤ (h.val : ℝ) / (l : ℝ) + 1 / (2 * (l : ℝ)) := by positivity
        simp only [x, α']; linarith
      have hI1 := fejerKernel_ii N (x - β') (-δ)
      have hI2 := fejerKernel_ii N (-δ) δ
      have hadd1 := integral_add_adjacent_intervals hI1 hI2
      have hadd2 := integral_add_adjacent_intervals (hI1.trans hI2) (fejerKernel_ii N δ (x - α'))
      have hnn1 : 0 ≤ ∫ u in (x - β')..(-δ), fejerKernel N u :=
        integral_nonneg hleft fun u _ => fejerKernel_nonneg N u
      have hnn3 : 0 ≤ ∫ u in δ..(x - α'), fejerKernel N u :=
        integral_nonneg hright fun u _ => fejerKernel_nonneg N u
      linarith
    have hmul := mul_le_mul_of_nonneg_left hQ_ge (le_of_lt (inv_pos.mpr h1mε_pos))
    rwa [inv_mul_cancel₀ (ne_of_gt h1mε_pos)] at hmul
  have hmass : (∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ))) * (1 / V) - (n : ℝ) / V ≤
      10 * t1 + 4 * t2 := by
    have hQsum := fejer_conv_grid_sum_le l N n hn hδ_pos hδ_le_half hwrap
    have hPsum : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) - (n : ℝ) ≤
        (8 * δ + 4 * ε) * (l : ℝ) + 4 := by
      have h1 : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) =
          (1 - ε)⁻¹ * ∑ h : Fin l, Q ((h.val : ℝ) / (l : ℝ)) := by simp only [P, ← mul_sum]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hQsum (le_of_lt (inv_pos.mpr h1mε_pos))
      have h3 := mul_le_mul_of_nonneg_right hinv_le_one_add (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      have h4 := mul_le_mul_of_nonneg_right hinv_le_two
        (show 0 ≤ (4 * δ * (l : ℝ) + 2) + (l : ℝ) * ε by positivity)
      have h5 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (show 0 ≤ 2 * ε by positivity)
      nlinarith
    have hcoeff : 8 * δ + 4 * ε ≤ 10 / sqrt (N : ℝ) := by
      rw [hε_eq]
      have h1 : 8 * δ + 4 * (1 / (2 * sqrt ((N : ℝ) + 1))) = 10 * δ := by simp only [δ]; ring
      have h2 : 10 * δ ≤ 10 / sqrt (N : ℝ) := by
        rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hδ_le_inv_sqN (by norm_num)
      linarith
    have hdiff : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) - (n : ℝ) ≤
        10 * ((l : ℝ) / sqrt (N : ℝ)) + 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hlpos)
      have heq : 10 / sqrt (N : ℝ) * (l : ℝ) = 10 * ((l : ℝ) / sqrt (N : ℝ)) := by ring
      linarith
    have hmulV := mul_le_mul_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 1 / V)
    have hL : (∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) - (n : ℝ)) * (1 / V) =
        (∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ))) * (1 / V) - (n : ℝ) / V := by ring
    have hR : (10 * ((l : ℝ) / sqrt (N : ℝ)) + 4) * (1 / V) = 10 * t1 + 4 * t2 := by
      simp only [t1, t2]; ring
    linarith
  have hspec : θ * ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h ≤ 3 * t4 := by
    have h := fejer_conv_spectral_le l N f α' β' (1 - ε)⁻¹ hP_nn hP_le2
    linarith [mul_le_mul_of_nonneg_left h (le_of_lt hθ)]
  have hP_diff : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (μ h - 1 / V) ≤ 2 * t3 + 3 * t4 := by
    have hsplit : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (μ h - 1 / V) =
        θ * ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (θ⁻¹ * (μ h - 1 / V) - f h) +
        θ * ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * f h := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun h _ => by
        rw [← mul_add, sub_add_cancel, mul_left_comm, mul_inv_cancel_left₀ (ne_of_gt hθ)]
    have h1 : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (θ⁻¹ * (μ h - 1 / V) - f h) ≤
        2 * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)| := by
      rw [mul_sum]; refine sum_le_sum fun h _ => ?_
      have habs : θ⁻¹ * (μ h - 1 / V) - f h ≤ |f h - θ⁻¹ * (μ h - 1 / V)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact le_trans (mul_le_mul_of_nonneg_left habs (hP_nn _))
        (mul_le_mul_of_nonneg_right (hP_le2 _) (abs_nonneg _))
    have hmulθ := mul_le_mul_of_nonneg_left h1 (le_of_lt hθ)
    have h2t3 : θ * (2 * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)|) = 2 * t3 := by simp only [t3]; ring
    linarith
  have hI_le_P : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) ≤
      ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (μ h - 1 / V) +
        ((∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ))) * (1 / V) - (n : ℝ) / V) := by
    have hL : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ h - 1 / V) =
        (∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, μ h) - (n : ℝ) / V := by
      rw [sum_sub_distrib, sum_const, cycArc_card l _ hn, nsmul_eq_mul]; ring
    have hR : ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * (μ h - 1 / V) =
        (∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * μ h) -
        (∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ))) * (1 / V) := by
      simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul]
    have hμP : ∑ h ∈ cycArc l ⟨0, NeZero.pos l⟩ n, μ h ≤
        ∑ h : Fin l, P ((h.val : ℝ) / (l : ℝ)) * μ h := by
      rw [cycArc_zero_eq l hn]
      refine le_trans (sum_le_sum fun h hh => ?_)
        (sum_le_univ_sum_of_nonneg fun h => mul_nonneg (hP_nn _) (hμ h))
      linarith [mul_le_mul_of_nonneg_right (hP_ge1 h (mem_filter.mp hh).2) (hμ h)]
    linarith
  linarith

private theorem cycArc_upper (l : ℕ) [NeZero l] {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ)
    {N : ℕ} (hN : 1 ≤ N) (μ f : Fin l → ℝ) (hμ : ∀ h, 0 ≤ μ h)
    (h₀ : Fin l) {n : ℕ} (hn : n ≤ l) :
    ∑ h ∈ cycArc l h₀ n, (μ h - 1 / V) ≤ 10 * arcErr l V θ N μ f := by
  let e := finShift l h₀
  let μ' : Fin l → ℝ := fun k => μ (e k)
  let f' : Fin l → ℝ := fun k => f (e k)
  have hsum_arc : ∑ h ∈ cycArc l h₀ n, (μ h - 1 / V) =
      ∑ k ∈ cycArc l ⟨0, NeZero.pos l⟩ n, (μ' k - 1 / V) := by
    have himg : cycArc l h₀ n = (cycArc l ⟨0, NeZero.pos l⟩ n).image e := by
      ext h; simp only [cycArc, mem_image, mem_range, Nat.zero_add]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨k % l, mod_lt _ (NeZero.pos l)⟩, ⟨k, hk, rfl⟩, ?_⟩
        ext; change (h₀.val + k % l) % l = (h₀.val + k) % l
        rw [Nat.add_mod, mod_mod, ← Nat.add_mod]
      · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨k, hk, ?_⟩
        ext; change (h₀.val + k) % l = (h₀.val + k % l) % l
        symm; rw [Nat.add_mod, mod_mod, ← Nat.add_mod]
    rw [himg, sum_image (fun a _ b _ hab => e.injective hab)]
  have hsum_l1 := Equiv.sum_comp e (fun h => |f h - θ⁻¹ * (μ h - 1 / V)|)
  have hsum_F : ∑ j ∈ range (N + 1), ‖cycFourier l f' j‖ ^ 2 =
      ∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2 :=
    sum_congr rfl fun j _ => by
      change ‖cycFourier l (fun k => f ⟨(h₀.val + k.val) % l, mod_lt _ (NeZero.pos l)⟩) j‖ ^ 2 = _
      rw [cycFourier_shift_norm l f h₀ j]
  rw [hsum_arc]
  have h := cycArc_upper_zero l hV hθ hN μ' f' (fun k => hμ (e k)) hn
  simpa only [arcErr, μ', f', hsum_l1, hsum_F] using h

theorem cyclic_arc_discrepancy_fejer (l : ℕ) [NeZero l] {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ)
    {N : ℕ} (hN : 1 ≤ N) (μ f : Fin l → ℝ) (hμ : ∀ h, 0 ≤ μ h)
    (h₀ : Fin l) {n : ℕ} (hn : n ≤ l) :
    |∑ h ∈ cycArc l h₀ n, (μ h - 1 / V)| ≤
      C_fejer * (((l : ℝ) / V) / sqrt (N : ℝ) + 1 / V +
        θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)| +
        θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2)) := by
  set t1 : ℝ := ((l : ℝ) / V) / sqrt (N : ℝ)
  set t2 : ℝ := 1 / V
  set t3 : ℝ := θ * ∑ h : Fin l, |f h - θ⁻¹ * (μ h - 1 / V)|
  set t4 : ℝ := θ * sqrt (∑ j ∈ range (N + 1), ‖cycFourier l f j‖ ^ 2)
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := mul_nonneg (le_of_lt hθ) (sum_nonneg fun _ _ => abs_nonneg _)
  have ht4 : 0 ≤ t4 := mul_nonneg (le_of_lt hθ) (Real.sqrt_nonneg _)
  have hup : ∑ h ∈ cycArc l h₀ n, (μ h - 1 / V) ≤ 10 * (t1 + t2 + t3 + t4) :=
    cycArc_upper l hV hθ hN μ f hμ h₀ hn
  let h₁ : Fin l := ⟨(h₀.val + n) % l, mod_lt _ (NeZero.pos l)⟩
  have hdisj : Disjoint (cycArc l h₀ n) (cycArc l h₁ (l - n)) := by
    rw [disjoint_left]; intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hx2 with ⟨b, hb, hba⟩
    have ha_lt := mem_range.mp ha; have hb_lt := mem_range.mp hb
    have hv : (h₁.val + b) % l = (h₀.val + a) % l := congrArg Fin.val hba
    have h1mod : (h₁.val + b) % l = (h₀.val + (n + b)) % l := by
      simp only [h₁]; rw [Nat.add_mod, mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h1mod] at hv
    have hcancel : ∀ t : ℕ, t < l → ((h₀.val + t) % l + (l - h₀.val)) % l = t := fun t ht => by
      rw [Nat.add_mod, mod_mod, ← Nat.add_mod,
        show h₀.val + t + (l - h₀.val) = l + t by omega, Nat.add_mod_left, mod_eq_of_lt ht]
    have h1 := hcancel (n + b) (by omega); have h2 := hcancel a (lt_of_lt_of_le ha_lt hn)
    rw [hv] at h1; omega
  have hunion : cycArc l h₀ n ∪ cycArc l h₁ (l - n) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hdisj, cycArc_card l h₀ hn,
      cycArc_card l h₁ (Nat.sub_le l n), Fintype.card_fin]; omega
  have hsum_split : ∑ h : Fin l, (μ h - 1 / V) =
      (∑ h ∈ cycArc l h₀ n, (μ h - 1 / V)) + ∑ h ∈ cycArc l h₁ (l - n), (μ h - 1 / V) := by
    rw [← hunion, sum_union hdisj]
  have hcomp_up : ∑ h ∈ cycArc l h₁ (l - n), (μ h - 1 / V) ≤ 10 * (t1 + t2 + t3 + t4) :=
    cycArc_upper l hV hθ hN μ f hμ h₁ (Nat.sub_le l n)
  have htot_neg : -(∑ h : Fin l, (μ h - 1 / V)) ≤ t3 + t4 :=
    le_trans (neg_le_abs _) (sum_abs_total_bound l (V := V) hθ N μ f)
  rw [abs_le]; unfold C_fejer; constructor <;> linarith

/-! ## Permutation-Cycle Corollary of Discrete Arc Discrepancy -/

theorem perm_arc_discrepancy_fejer {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {V θ : ℝ} (hV : 0 < V) (hθ : 0 < θ)
    {N : ℕ} (hN : 1 ≤ N) (μ f : α → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    {C : Finset α} (hC : C ∈ permCycles σ) {x₀ : α} (hx₀ : x₀ ∈ C)
    {n : ℕ} (hn : n ≤ C.card) :
    |∑ x ∈ (range n).image (fun k => (σ : α → α)^[k] x₀), (μ x - 1 / V)| ≤
      C_fejer * (((C.card : ℝ) / V) / sqrt (N : ℝ) + 1 / V +
        θ * ∑ x ∈ C, |f x - θ⁻¹ * (μ x - 1 / V)| +
        θ * sqrt (∑ j ∈ range (N + 1), (permCycleFourierNorm σ C f j) ^ 2)) := by
  have hl_eq := cycleLen_eq_card_of_mem_permCycles σ hC hx₀
  have : NeZero (cycleLen σ x₀) := ⟨cycleLen_ne_zero σ x₀⟩
  have hn' : n ≤ cycleLen σ x₀ := by omega
  have hC_eq : C = cycleFinset σ x₀ := by
    rcases mem_image.mp hC with ⟨y, _, rfl⟩; exact (cycleFinset_eq_of_mem σ hx₀).symm
  let μC : Fin (cycleLen σ x₀) → ℝ := cycleFun σ x₀ μ
  let fC : Fin (cycleLen σ x₀) → ℝ := cycleFun σ x₀ f
  have hbound := cyclic_arc_discrepancy_fejer (cycleLen σ x₀) hV hθ hN μC fC
    (fun k => hμ _) ⟨0, cycleLen_pos σ x₀⟩ hn'
  have harc_sum :
      ∑ x ∈ (range n).image (fun k => (σ : α → α)^[k] x₀), (μ x - 1 / V) =
      ∑ h ∈ cycArc (cycleLen σ x₀) ⟨0, cycleLen_pos σ x₀⟩ n, (μC h - 1 / V) := by
    have hinj1 := (iterate_injOn_range_cycleLen σ x₀).mono (range_mono hn')
    have hinj2 : Set.InjOn
        (fun k : ℕ => (⟨(0 + k) % cycleLen σ x₀, mod_lt _ (cycleLen_pos σ x₀)⟩ :
          Fin (cycleLen σ x₀)))
        (range n) := fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have hv : (0 + a) % cycleLen σ x₀ = (0 + b) % cycleLen σ x₀ := congrArg Fin.val hab
      rwa [Nat.zero_add, Nat.zero_add, mod_eq_of_lt (lt_of_lt_of_le ha hn'),
        mod_eq_of_lt (lt_of_lt_of_le hb hn')] at hv
    rw [sum_image hinj1, cycArc, sum_image hinj2]
    refine sum_congr rfl fun k hk => ?_
    simp only [μC, cycleFun, Nat.zero_add, mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hk) hn')]
  have hl1_sum : ∑ x ∈ C, |f x - θ⁻¹ * (μ x - 1 / V)| =
      ∑ h : Fin (cycleLen σ x₀), |fC h - θ⁻¹ * (μC h - 1 / V)| := by
    rw [hC_eq, cycleFinset, sum_image (iterate_injOn_range_cycleLen σ x₀),
      ← Fin.sum_univ_eq_sum_range]; rfl
  have hF_sum : ∑ j ∈ range (N + 1), (permCycleFourierNorm σ C f j) ^ 2 =
      ∑ j ∈ range (N + 1), ‖cycFourier (cycleLen σ x₀) fC j‖ ^ 2 :=
    sum_congr rfl fun j _ => by rw [permCycleFourierNorm_eq σ hC hx₀ f j]
  rw [harc_sum, hl1_sum, hF_sum, ← hl_eq]
  exact hbound

end Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
