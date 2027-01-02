import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.FreeBoson

open scoped BigOperators Real ComplexConjugate Matrix

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### 1D and 3D complex & real orthonormal Fourier bases on `TorX l = Fin 3 → ZMod (l + 3)` -/

def shiftCoord (l : ℕ) (r : Fin 3) (x : TorX l) : TorX l :=
  fun i => x i + if i = r then 1 else 0

def shiftCoordNeg (l : ℕ) (r : Fin 3) (x : TorX l) : TorX l :=
  fun i => x i - if i = r then 1 else 0

lemma shiftCoord_add_neg (l : ℕ) (r : Fin 3) (x : TorX l) :
    shiftCoord l r (shiftCoordNeg l r x) = x := by
  funext i; simp [shiftCoord, shiftCoordNeg]

lemma shiftCoordNeg_add (l : ℕ) (r : Fin 3) (x : TorX l) :
    shiftCoordNeg l r (shiftCoord l r x) = x := by
  funext i; simp [shiftCoord, shiftCoordNeg]

/-- 1D complex character on `ZMod (l + 3)`. -/
def cChar1 (l : ℕ) (k x : ZMod (l + 3)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℝ) * (x.val : ℝ) / R l : ℝ) : ℂ))

lemma cChar1_norm (l : ℕ) (k x : ZMod (l + 3)) : ‖cChar1 l k x‖ = 1 := by
  unfold cChar1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((k.val : ℝ) * (x.val : ℝ) / R l : ℝ) : ℂ) =
      (((2 * Real.pi * ((k.val : ℝ) * (x.val : ℝ) / R l) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma cChar1_eq_exp_int (l : ℕ) (k x : ZMod (l + 3)) :
    cChar1 l k x = Complex.exp (2 * Real.pi * Complex.I * ((((k * x).val : ℝ) / R l : ℝ) : ℂ)) := by
  have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
  have hRpos : R l ≠ 0 := (R_pos l).ne'
  have hmod : (k * x).val = (k.val * x.val) % (l + 3) := by
    simp [ZMod.val_mul]
  set q : ℕ := (k.val * x.val) / (l + 3)
  have hdiv : k.val * x.val = (k * x).val + q * (l + 3) := by
    rw [hmod, mul_comm q, Nat.mod_add_div]
  have hcast : ((k.val : ℝ) * (x.val : ℝ)) / R l = (((k * x).val : ℝ) / R l) + (q : ℝ) := by
    have h1 : (k.val : ℝ) * (x.val : ℝ) = ((k * x).val : ℝ) + (q : ℝ) * R l := by
      rw [hR]; exact_mod_cast hdiv
    rw [h1]; field_simp [hRpos]
  unfold cChar1
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k.val : ℝ) * (x.val : ℝ) / R l : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((((k * x).val : ℝ) / R l : ℝ) : ℂ) +
        (q : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cChar1_add_right (l : ℕ) (k x y : ZMod (l + 3)) :
    cChar1 l k (x + y) = cChar1 l k x * cChar1 l k y := by
  rw [cChar1_eq_exp_int, cChar1_eq_exp_int, cChar1_eq_exp_int, ← Complex.exp_add]
  have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
  have hRpos : R l ≠ 0 := (R_pos l).ne'
  have hmod : (k * (x + y)).val = ((k * x).val + (k * y).val) % (l + 3) := by
    rw [mul_add, ZMod.val_add]
  set q : ℕ := ((k * x).val + (k * y).val) / (l + 3)
  have hdiv : (k * x).val + (k * y).val = (k * (x + y)).val + q * (l + 3) := by
    rw [hmod, mul_comm q, Nat.mod_add_div]
  have hcast : (((k * x).val : ℝ) / R l) + (((k * y).val : ℝ) / R l) =
      (((k * (x + y)).val : ℝ) / R l) + (q : ℝ) := by
    have h1 : ((k * x).val : ℝ) + ((k * y).val : ℝ) = ((k * (x + y)).val : ℝ) + (q : ℝ) * R l := by
      rw [hR]; exact_mod_cast hdiv
    field_simp [hRpos]; linarith
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((((k * x).val : ℝ) / R l : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((((k * y).val : ℝ) / R l : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((((k * (x + y)).val : ℝ) / R l : ℝ) : ℂ) +
        (q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hcastC : ((((k * x).val : ℝ) / R l : ℝ) : ℂ) + ((((k * y).val : ℝ) / R l : ℝ) : ℂ) =
        ((((k * (x + y)).val : ℝ) / R l : ℝ) : ℂ) + (q : ℂ) := by exact_mod_cast hcast
    calc _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((((k * x).val : ℝ) / R l : ℝ) : ℂ) + ((((k * y).val : ℝ) / R l : ℝ) : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((((k * (x + y)).val : ℝ) / R l : ℝ) : ℂ) + (q : ℂ)) := by rw [hcastC]
      _ = _ := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cChar1_symm (l : ℕ) (k x : ZMod (l + 3)) : cChar1 l k x = cChar1 l x k := by
  unfold cChar1; congr 2; push_cast; ring

lemma cChar1_add_left (l : ℕ) (k j x : ZMod (l + 3)) :
    cChar1 l (k + j) x = cChar1 l k x * cChar1 l j x := by
  rw [cChar1_symm l (k + j) x, cChar1_add_right, cChar1_symm l x k, cChar1_symm l x j]

lemma cChar1_zero_left (l : ℕ) (x : ZMod (l + 3)) : cChar1 l 0 x = 1 := by
  simp [cChar1]

lemma cChar1_zero_right (l : ℕ) (k : ZMod (l + 3)) : cChar1 l k 0 = 1 := by
  simp [cChar1]

lemma cChar1_neg_left (l : ℕ) (k x : ZMod (l + 3)) :
    cChar1 l (-k) x = star (cChar1 l k x) := by
  have hmul : cChar1 l (-k) x * cChar1 l k x = 1 := by
    rw [← cChar1_add_left, neg_add_cancel, cChar1_zero_left]
  have hnorm : star (cChar1 l k x) * cChar1 l k x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, cChar1_norm]; simp
  have hne : cChar1 l k x ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; exact zero_ne_one hmul
  exact mul_right_cancel₀ hne (hmul.trans hnorm.symm)

lemma cChar1_neg_right (l : ℕ) (k x : ZMod (l + 3)) :
    cChar1 l k (-x) = star (cChar1 l k x) := by
  rw [cChar1_symm, cChar1_neg_left, cChar1_symm]

lemma cChar1_one_re (l : ℕ) (k : ZMod (l + 3)) :
    (cChar1 l k 1).re = Real.cos (2 * Real.pi * (k.val : ℝ) / R l) := by
  have hval1 : (1 : ZMod (l + 3)).val = 1 := by
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact ZMod.val_one (l + 3)
  unfold cChar1
  rw [hval1, Nat.cast_one]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((k.val : ℝ) * (1 : ℝ) / R l : ℝ) : ℂ) =
      (((2 * Real.pi * (k.val : ℝ) / R l : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma cChar1_laplacian (l : ℕ) (k x : ZMod (l + 3)) :
    (1 / 2 : ℂ) * (2 * cChar1 l k x - cChar1 l k (x + 1) - cChar1 l k (x - 1)) =
      ((1 - Real.cos (2 * Real.pi * (k.val : ℝ) / R l) : ℝ) : ℂ) * cChar1 l k x := by
  rw [show x - 1 = x + (-1) from sub_eq_add_neg x 1, cChar1_add_right, cChar1_add_right, cChar1_neg_right]
  have hadd : cChar1 l k 1 + star (cChar1 l k 1) = (2 * (cChar1 l k 1).re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [cChar1_one_re] at hadd
  calc (1 / 2 : ℂ) * (2 * cChar1 l k x - cChar1 l k x * cChar1 l k 1 - cChar1 l k x * star (cChar1 l k 1))
      = (1 / 2 : ℂ) * (2 - (cChar1 l k 1 + star (cChar1 l k 1))) * cChar1 l k x := by ring
    _ = (1 / 2 : ℂ) * (2 - (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / R l) : ℂ)) * cChar1 l k x := by
        rw [hadd]
    _ = ((1 - Real.cos (2 * Real.pi * (k.val : ℝ) / R l) : ℝ) : ℂ) * cChar1 l k x := by
        push_cast; ring

lemma cChar1_sum (l : ℕ) (k : ZMod (l + 3)) :
    ∑ x : ZMod (l + 3), cChar1 l k x = if k = 0 then (R l : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp_rw [cChar1_zero_left]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    unfold R; push_cast; rfl
  · have hshift : ∑ x : ZMod (l + 3), cChar1 l k x =
        cChar1 l k 1 * ∑ x : ZMod (l + 3), cChar1 l k x := by
      rw [Finset.mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod (l + 3))) _ _ fun x => ?_
      simp [cChar1_add_right, mul_comm]
    have hne1 : cChar1 l k 1 ≠ 1 := by
      intro h1
      have hval1 : (1 : ZMod (l + 3)).val = 1 := by
        have : Fact (1 < l + 3) := ⟨by omega⟩
        exact ZMod.val_one (l + 3)
      unfold cChar1 at h1
      rw [hval1, Nat.cast_one] at h1
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k.val : ℝ) * (1 : ℝ) / R l : ℝ) : ℂ) =
          (((2 * Real.pi * ((k.val : ℝ) / R l) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hre : (k.val : ℝ) / R l = (n : ℝ) := by
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h2 : (((k.val : ℝ) / R l : ℝ) : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc (2 * Real.pi : ℂ) * Complex.I * (((k.val : ℝ) / R l : ℝ) : ℂ)
              = (((2 * Real.pi * ((k.val : ℝ) / R l) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
        exact_mod_cast h2
      have hlt : (k.val : ℝ) < R l := by
        have : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
        rw [this]; exact_mod_cast k.val_lt
      have hpos : 0 < (k.val : ℝ) := by
        have : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).mp h)
        exact_mod_cast Nat.pos_of_ne_zero this
      have h01 : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
        rw [← hre]
        exact ⟨div_pos hpos (R_pos l), (div_lt_one (R_pos l)).mpr hlt⟩
      have h01z : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h01.1, by exact_mod_cast h01.2⟩
      omega
    have hmul0 : (1 - cChar1 l k 1) * ∑ x : ZMod (l + 3), cChar1 l k x = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- 3D complex orthonormal Fourier basis `cMode l k x = V^{-1/2} ∏_i cChar1 l (k i) (x i)`. -/
def cMode (l : ℕ) (k x : TorX l) : ℂ :=
  ((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) * ∏ i : Fin 3, cChar1 l (k i) (x i)

lemma cMode_norm (l : ℕ) (k x : TorX l) :
    ‖cMode l k x‖ = (Real.sqrt (V (torus l) : ℝ))⁻¹ := by
  unfold cMode
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    norm_prod]
  simp [cChar1_norm]

lemma cMode_orthonormal (l : ℕ) (k j : TorX l) :
    ∑ x : TorX l, star (cMode l k x) * cMode l j x = if k = j then 1 else 0 := by
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hsq : (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) := by
    have : (Real.sqrt (V (torus l) : ℝ))⁻¹ * (Real.sqrt (V (torus l) : ℝ))⁻¹ = (V (torus l) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hVpos.le]
    exact_mod_cast this
  have hterm : ∀ x : TorX l, star (cMode l k x) * cMode l j x =
      (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) * ∏ i : Fin 3, cChar1 l (j i - k i) (x i) := by
    intro x
    unfold cMode
    rw [star_mul', star_prod, Complex.star_def, Complex.conj_ofReal]
    calc (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (∏ i, star (cChar1 l (k i) (x i))) *
            ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * ∏ i, cChar1 l (j i) (x i))
        = ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ)) *
            ∏ i, (star (cChar1 l (k i) (x i)) * cChar1 l (j i) (x i)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) * ∏ i, cChar1 l (j i - k i) (x i) := by
          rw [hsq]; congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← cChar1_neg_left, ← cChar1_add_left, neg_add_eq_sub]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (a : ZMod (l + 3)) => cChar1 l (j i - k i) a)]
  simp_rw [cChar1_sum]
  split_ifs with hkj
  · subst hkj
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hV : (((V (torus l) : ℝ) : ℂ)) = (R l : ℂ) ^ 3 := by
      rw [V_eq_R_pow]; push_cast; rfl
    rw [Complex.ofReal_inv, hV, inv_mul_cancel₀ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (R_pos l).ne'))]
  · obtain ⟨i, hi⟩ : ∃ i : Fin 3, j i - k i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hkj (funext fun i => (sub_eq_zero.mp (hall i)).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

lemma cMode_dual_orthonormal (l : ℕ) (x y : TorX l) :
    ∑ k : TorX l, star (cMode l k x) * cMode l k y = if x = y then 1 else 0 := by
  have hsym : ∀ k z : TorX l, cMode l k z = cMode l z k := fun k z => by
    unfold cMode
    refine congrArg ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * ·) ?_
    exact Finset.prod_congr rfl fun i _ => cChar1_symm l (k i) (z i)
  have hrew : ∀ k : TorX l, star (cMode l k x) * cMode l k y = star (cMode l x k) * cMode l y k :=
    fun k => by rw [hsym k x, hsym k y]
  simp_rw [hrew]
  exact cMode_orthonormal l x y

def cHat (l : ℕ) (f : TorX l → ℂ) (k : TorX l) : ℂ :=
  ∑ x : TorX l, star (cMode l k x) * f x

lemma cMode_expand (l : ℕ) (f : TorX l → ℂ) (x : TorX l) :
    ∑ k : TorX l, cHat l f k * cMode l k x = f x := by
  simp_rw [cHat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : TorX l,
      (∑ k : TorX l, star (cMode l k y) * f y * cMode l k x) =
      f y * ∑ k : TorX l, star (cMode l k y) * cMode l k x := fun y => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm, cMode_dual_orthonormal]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma cMode_parseval (l : ℕ) (f : TorX l → ℂ) :
    ∑ x : TorX l, ‖f x‖ ^ 2 = ∑ k : TorX l, ‖cHat l f k‖ ^ 2 := by
  have hC : (∑ x : TorX l, (‖f x‖ ^ 2 : ℂ)) = ∑ k : TorX l, (‖cHat l f k‖ ^ 2 : ℂ) := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnorm]
    conv_lhs =>
      arg 2; ext x
      rw [← cMode_expand l f x]
    simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j : TorX l,
        (∑ x : TorX l, star (cHat l f k) * star (cMode l k x) * (cHat l f j * cMode l j x)) =
        (star (cHat l f k) * cHat l f j) * ∑ x : TorX l, star (cMode l k x) * cMode l j x := fun j => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hinner, cMode_orthonormal]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact_mod_cast hC

/-! ### Explicit 1D & 3D REAL orthonormal Fourier basis `rMode` and `fMode` -/

/-- 1D real orthonormal eigenbasis on `ZMod (l + 3)`. -/
def rMode (l : ℕ) (k x : ZMod (l + 3)) : ℝ :=
  if k.val = 0 then (Real.sqrt (R l))⁻¹
  else if 2 * k.val = l + 3 then (Real.sqrt (R l))⁻¹ * (cChar1 l k x).re
  else if 2 * k.val < l + 3 then Real.sqrt (2 / R l) * (cChar1 l k x).re
  else Real.sqrt (2 / R l) * (cChar1 l (-k) x).im

lemma neg_val_zmod {M : ℕ} [NeZero M] (k : ZMod M) (hk : k.val ≠ 0) :
    (-k).val = M - k.val := by
  have hlt1 : k.val < M := k.val_lt
  have hlt2 : (-k).val < M := (-k).val_lt
  have hadd : ((-k).val + k.val) % M = 0 := by
    rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
  have hne : (-k).val ≠ 0 := by
    intro h0
    have hneg0 : -k = 0 := (ZMod.val_eq_zero (-k)).mp h0
    have hk0 : k = 0 := neg_eq_zero.mp hneg0
    exact hk (by simp [hk0])
  have hdvd : M ∣ (-k).val + k.val := Nat.dvd_of_mod_eq_zero hadd
  rcases hdvd with ⟨q, hq⟩
  rcases q with _ | _ | q
  · simp only [mul_zero] at hq; omega
  · simp only [Nat.zero_add, mul_one] at hq; omega
  · have hge : 2 * M ≤ M * (q + 1 + 1) := by nlinarith
    omega

lemma cos_neg_zmod (l : ℕ) (k : ZMod (l + 3)) :
    Real.cos (2 * Real.pi * ((-k).val : ℝ) / R l) = Real.cos (2 * Real.pi * (k.val : ℝ) / R l) := by
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := (ZMod.val_eq_zero k).mp hk
    subst hk0; simp
  · rw [neg_val_zmod k hk]
    have hlt : k.val ≤ l + 3 := k.val_lt.le
    have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
    have hRpos : R l ≠ 0 := (R_pos l).ne'
    rw [Nat.cast_sub hlt, ← hR]
    have harg : 2 * Real.pi * (R l - (k.val : ℝ)) / R l =
        2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / R l := by field_simp [hRpos]
    rw [harg, Real.cos_two_pi_sub]

lemma cChar1_re_eq_half (l : ℕ) (k x : ZMod (l + 3)) :
    ((cChar1 l k x).re : ℂ) = (cChar1 l k x + cChar1 l (-k) x) / 2 := by
  rw [cChar1_neg_left, Complex.star_def, Complex.add_conj]; push_cast; ring

lemma cChar1_im_eq_half (l : ℕ) (k x : ZMod (l + 3)) :
    ((cChar1 l k x).im : ℂ) = (cChar1 l k x - cChar1 l (-k) x) / (2 * Complex.I) := by
  rw [cChar1_neg_left, Complex.star_def, Complex.sub_conj]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hI]; push_cast; ring

lemma rMode_ofReal (l : ℕ) (k x : ZMod (l + 3)) :
    (rMode l k x : ℂ) =
      if k.val = 0 then ((Real.sqrt (R l))⁻¹ : ℝ) * cChar1 l 0 x
      else if 2 * k.val = l + 3 then ((Real.sqrt (R l))⁻¹ : ℝ) * cChar1 l k x
      else if 2 * k.val < l + 3 then
        ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)
      else
        ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I) := by
  unfold rMode
  split_ifs with h0 heq hlt
  · simp [cChar1_zero_left]
  · have hneg : -k = k := by
      have hlt' : k.val < l + 3 := k.val_lt
      have hnv := neg_val_zmod k h0
      exact ZMod.val_injective (l + 3) (by omega)
    push_cast
    rw [cChar1_re_eq_half, hneg]; ring
  · push_cast
    rw [cChar1_re_eq_half]; ring
  · push_cast
    rw [cChar1_im_eq_half, neg_neg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]

lemma rMode_orthonormal (l : ℕ) (k j : ZMod (l + 3)) :
    ∑ x : ZMod (l + 3), rMode l k x * rMode l j x = if k = j then 1 else 0 := by
  have hC : (∑ x : ZMod (l + 3), (rMode l k x : ℂ) * (rMode l j x : ℂ)) =
      if k = j then 1 else 0 := by
    have hRpos : 0 < R l := R_pos l
    have hsq1 : (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * (R l : ℂ) = 1 := by
      have : (Real.sqrt (R l))⁻¹ * (Real.sqrt (R l))⁻¹ * R l = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hRpos.le, inv_mul_cancel₀ hRpos.ne']
      exact_mod_cast this
    have hsq2 : (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) * (R l : ℂ) = 1 / 2 := by
      have hr : (Real.sqrt (2 / R l) / 2) * (Real.sqrt (2 / R l) / 2) * R l = 1 / 2 := by
        have h1 : Real.sqrt (2 / R l) * Real.sqrt (2 / R l) = 2 / R l :=
          Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt (2 / R l) / 2) * (Real.sqrt (2 / R l) / 2) * R l
            = (Real.sqrt (2 / R l) * Real.sqrt (2 / R l)) / 4 * R l := by ring
          _ = (2 / R l) / 4 * R l := by rw [h1]
          _ = 1 / 2 := by field_simp [hRpos.ne']; ring
      calc (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) * (R l : ℂ)
          = (((Real.sqrt (2 / R l) / 2) * (Real.sqrt (2 / R l) / 2) * R l : ℝ) : ℂ) := by push_cast; ring
        _ = ((1 / 2 : ℝ) : ℂ) := by rw [hr]
        _ = 1 / 2 := by push_cast; rfl
    have hsum_pair : ∀ a b : ZMod (l + 3),
        ∑ x : ZMod (l + 3), cChar1 l a x * cChar1 l b x = if a + b = 0 then (R l : ℂ) else 0 := by
      intro a b
      simp_rw [← cChar1_add_left]
      exact cChar1_sum l (a + b)
    have hadd_zero : ∀ a b : ZMod (l + 3), a + b = 0 ↔ b = -a := fun a b => by
      constructor
      · intro h; exact eq_neg_of_add_eq_zero_right h
      · rintro rfl; exact add_neg_cancel a
    -- Helper: classify k into 4 disjoint buckets: (1) k=0, (2) 2k=M, (3) 0<2k<M, (4) 2k>M
    have hk_neg_val : ∀ a : ZMod (l + 3), a.val ≠ 0 → (-a).val = l + 3 - a.val := neg_val_zmod
    have hneg_eq_iff : ∀ a : ZMod (l + 3), a ≠ 0 → (-a = a ↔ 2 * a.val = l + 3) := by
      intro a ha
      have ha' : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).mp h)
      have hlt := a.val_lt
      constructor
      · intro h; have := congr_arg ZMod.val h; rw [hk_neg_val a ha'] at this; omega
      · intro h; apply ZMod.val_injective; rw [hk_neg_val a ha']; omega
    simp_rw [rMode_ofReal]
    by_cases hk0 : k.val = 0 <;> by_cases hj0 : j.val = 0
    · have hk' : k = 0 := (ZMod.val_eq_zero k).mp hk0
      have hj' : j = 0 := (ZMod.val_eq_zero j).mp hj0
      subst hk'; subst hj'
      simp only [hk0, ↓reduceIte, cChar1_zero_left, mul_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      have hRc : ((l + 3 : ℕ) : ℂ) = (R l : ℂ) := by unfold R; push_cast; rfl
      rw [hRc]; linear_combination hsq1
    · have hk' : k = 0 := (ZMod.val_eq_zero k).mp hk0
      have hjne : j ≠ 0 := fun h => hj0 (by simp [h])
      have hnegjne : -j ≠ 0 := neg_ne_zero.mpr hjne
      subst hk'
      simp only [hk0, hj0, ↓reduceIte, cChar1_zero_left, mul_one, hjne.symm]
      split_ifs with hj2 hjlt
      · have hpull : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l j x) =
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ)) * cChar1 l j x := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, cChar1_sum]; simp [hjne]
      · have hpull : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l j x + cChar1 l (-j) x)) =
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) *
              (cChar1 l j x + cChar1 l (-j) x) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib, cChar1_sum]; simp [hjne, hnegjne]
      · have hpull : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-j) x - cChar1 l j x) / Complex.I)) =
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) *
              (cChar1 l (-j) x - cChar1 l j x) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib, cChar1_sum]; simp [hjne, hnegjne]
    · have hkne : k ≠ 0 := fun h => hk0 (by simp [h])
      have hnegkne : -k ≠ 0 := neg_ne_zero.mpr hkne
      have hj' : j = 0 := (ZMod.val_eq_zero j).mp hj0
      subst hj'
      simp only [hk0, hj0, ↓reduceIte, cChar1_zero_left, mul_one, hkne]
      split_ifs with hk2 hklt
      · have hpull : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) =
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ)) * cChar1 l k x := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, cChar1_sum]; simp [hkne]
      · have hpull : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)) *
            (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) =
            ((((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ))) *
              (cChar1 l k x + cChar1 l (-k) x) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib, cChar1_sum]; simp [hkne, hnegkne]
      · have hpull : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I)) *
            (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) =
            ((((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ)) / Complex.I) *
              (cChar1 l (-k) x - cChar1 l k x) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib, cChar1_sum]; simp [hkne, hnegkne]
    · have hkne : k ≠ 0 := fun h => hk0 (by simp [h])
      have hjne : j ≠ 0 := fun h => hj0 (by simp [h])
      simp only [hk0, hj0, ↓reduceIte]
      by_cases hk2 : 2 * k.val = l + 3 <;> by_cases hj2 : 2 * j.val = l + 3
      · simp only [hk2, hj2, ↓reduceIte]
        have heq : k = j := ZMod.val_injective (l + 3) (by omega)
        subst heq
        have hnk : -k = k := (hneg_eq_iff k hkne).mpr hk2
        have hterm : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x *
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x) =
            ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ)) * (cChar1 l k x * cChar1 l k x) :=
          fun x => by ring
        simp_rw [hterm, ← Finset.mul_sum, hsum_pair, hadd_zero, hnk]; simp only [↓reduceIte]; exact hsq1
      · simp only [hk2, hj2, ↓reduceIte]
        have hne : k ≠ j := fun h => hj2 (h ▸ hk2)
        have hne' : j ≠ -k := fun h => by
          have : -k = k := (hneg_eq_iff k hkne).mpr hk2
          exact hne (h.trans this).symm
        have hne'' : -j ≠ -k := fun h => hne (neg_inj.mp h).symm
        simp only [hne, ↓reduceIte]
        split_ifs with hjlt
        · have hterm : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x *
              ((((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l j x + cChar1 l (-j) x))) =
              ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) *
                (cChar1 l k x * cChar1 l j x + cChar1 l k x * cChar1 l (-j) x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_pair, hadd_zero, hne', hne'',
            ite_false, add_zero, mul_zero]
        · have hterm : ∀ x, (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x *
              ((((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-j) x - cChar1 l j x) / Complex.I))) =
              ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) *
                (cChar1 l k x * cChar1 l (-j) x - cChar1 l k x * cChar1 l j x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_pair, hadd_zero, hne', hne'',
            ite_false, sub_self, mul_zero]
      · simp only [hk2, hj2, ↓reduceIte]
        have hne : k ≠ j := fun h => hk2 (h ▸ hj2)
        have hnj : -j = j := (hneg_eq_iff j hjne).mpr hj2
        have hne1 : j ≠ -k := fun h => by
          have : k = -j := by rw [h, neg_neg]
          exact hne (this.trans hnj)
        have hne2 : j ≠ -(-k) := by rw [neg_neg]; exact hne.symm
        simp only [hne, ↓reduceIte]
        split_ifs with hklt
        · have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)) *
              ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l j x) =
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ)) *
                (cChar1 l k x * cChar1 l j x + cChar1 l (-k) x * cChar1 l j x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_pair, hadd_zero, hne1, hne2,
            ite_false, add_zero, mul_zero]
        · have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I)) *
              ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l j x) =
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) / Complex.I) *
                (cChar1 l (-k) x * cChar1 l j x - cChar1 l k x * cChar1 l j x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_pair, hadd_zero, hne1, hne2,
            ite_false, sub_self, mul_zero]
      · simp only [hk2, hj2, ↓reduceIte]
        by_cases hklt : 2 * k.val < l + 3 <;> by_cases hjlt : 2 * j.val < l + 3
        · simp only [hklt, hjlt, ↓reduceIte]
          have hno_opp : j ≠ -k := by
            intro h; have hv := congr_arg ZMod.val h; rw [hk_neg_val k hk0] at hv; omega
          have hno_opp' : -j ≠ k := fun h => hno_opp (by rw [← h, neg_neg])
          have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)) *
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l j x + cChar1 l (-j) x)) =
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) *
                (cChar1 l k x * cChar1 l j x + cChar1 l k x * cChar1 l (-j) x +
                 cChar1 l (-k) x * cChar1 l j x + cChar1 l (-k) x * cChar1 l (-j) x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_pair, hadd_zero, neg_neg,
            hno_opp, show (-j = -k) ↔ k = j by constructor <;> intro h <;> [exact (neg_inj.mp h).symm; exact congr_arg Neg.neg h.symm],
            show (j = k) ↔ k = j from eq_comm,
            show (-j = k) ↔ False from iff_false_intro hno_opp', ite_false]
          split_ifs with hkj
          · linear_combination 2 * hsq2
          · ring
        · simp only [hklt, hjlt, ↓reduceIte]
          have hne : k ≠ j := fun h => hjlt (h ▸ hklt)
          simp only [hne, ↓reduceIte]
          have hne_eq : j ≠ k := hne.symm
          have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)) *
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-j) x - cChar1 l j x) / Complex.I)) =
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) *
                (cChar1 l k x * cChar1 l (-j) x - cChar1 l k x * cChar1 l j x +
                 cChar1 l (-k) x * cChar1 l (-j) x - cChar1 l (-k) x * cChar1 l j x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, hsum_pair, hadd_zero, neg_neg,
            show (-j = -k) ↔ False from iff_false_intro (fun h => hne (neg_inj.mp h).symm),
            show (j = k) ↔ False from iff_false_intro hne_eq,
            show (-j = k) ↔ j = -k by constructor <;> intro h <;> [exact (neg_eq_iff_eq_neg.mp h); exact neg_eq_iff_eq_neg.mpr h],
            ite_false]
          split_ifs <;> ring
        · simp only [hklt, hjlt, ↓reduceIte]
          have hne : k ≠ j := fun h => hklt (h ▸ hjlt)
          simp only [hne, ↓reduceIte]
          have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I)) *
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l j x + cChar1 l (-j) x)) =
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) *
                (cChar1 l (-k) x * cChar1 l j x + cChar1 l (-k) x * cChar1 l (-j) x -
                 cChar1 l k x * cChar1 l j x - cChar1 l k x * cChar1 l (-j) x) := fun x => by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            hsum_pair, hadd_zero, neg_neg,
            show (-j = -k) ↔ False from iff_false_intro (fun h => hne (neg_inj.mp h).symm),
            show (j = k) ↔ False from iff_false_intro hne.symm,
            show (-j = k) ↔ j = -k by constructor <;> intro h <;> [exact (neg_eq_iff_eq_neg.mp h); exact neg_eq_iff_eq_neg.mpr h],
            ite_false]
          split_ifs <;> ring
        · simp only [hklt, hjlt, ↓reduceIte]
          have hno_opp : j ≠ -k := by
            intro h; have hv := congr_arg ZMod.val h; rw [hk_neg_val k hk0] at hv
            have := k.val_lt; have := j.val_lt; omega
          have hno_opp' : -j ≠ k := fun h => hno_opp (by rw [← h, neg_neg])
          have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
          have hterm : ∀ x, (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I)) *
              (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-j) x - cChar1 l j x) / Complex.I)) =
              (-(((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ))) *
                (cChar1 l (-k) x * cChar1 l (-j) x - cChar1 l (-k) x * cChar1 l j x -
                 cChar1 l k x * cChar1 l (-j) x + cChar1 l k x * cChar1 l j x) := by
            intro x
            have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
            field_simp [hI]; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            hsum_pair, hadd_zero, neg_neg,
            show (-j = k) ↔ False from iff_false_intro hno_opp',
            show (j = -k) ↔ False from iff_false_intro hno_opp,
            show (j = k) ↔ k = j from eq_comm,
            show (-j = -k) ↔ k = j by constructor <;> intro h <;> [exact (neg_inj.mp h).symm; exact congr_arg Neg.neg h.symm],
            ite_false]
          split_ifs with hkj
          · linear_combination 2 * hsq2
          · ring
  have hL : (∑ x : ZMod (l + 3), (rMode l k x : ℂ) * (rMode l j x : ℂ)) =
      ((∑ x : ZMod (l + 3), rMode l k x * rMode l j x : ℝ) : ℂ) := by push_cast; rfl
  have hR : (if k = j then (1 : ℂ) else 0) = (((if k = j then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hL, hR] at hC
  exact Complex.ofReal_injective hC

lemma rMode_laplacian (l : ℕ) (k x : ZMod (l + 3)) :
    (1 / 2 : ℝ) * (2 * rMode l k x - rMode l k (x + 1) - rMode l k (x - 1)) =
      (1 - Real.cos (2 * Real.pi * (k.val : ℝ) / R l)) * rMode l k x := by
  have hC : ((1 / 2 : ℝ) * (2 * rMode l k x - rMode l k (x + 1) - rMode l k (x - 1)) : ℂ) =
      ((1 - Real.cos (2 * Real.pi * (k.val : ℝ) / R l)) * rMode l k x : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    simp_rw [rMode_ofReal]
    have hlam_k := cChar1_laplacian l k x
    have hlam_nk := cChar1_laplacian l (-k) x
    rw [cos_neg_zmod l k] at hlam_nk
    simp only [Complex.ofReal_sub, Complex.ofReal_one] at hlam_k hlam_nk
    split_ifs with h0 heq hlt
    · have hk0 : k = 0 := (ZMod.val_eq_zero k).mp h0
      subst hk0; simp [cChar1_zero_left]; ring
    · linear_combination (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * hlam_k
    · linear_combination (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) * (hlam_k + hlam_nk)
    · have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hsub : (1 / 2 : ℂ) * (2 * (cChar1 l (-k) x - cChar1 l k x) -
          (cChar1 l (-k) (x + 1) - cChar1 l k (x + 1)) - (cChar1 l (-k) (x - 1) - cChar1 l k (x - 1))) =
          (1 - (Real.cos (2 * Real.pi * (k.val : ℝ) / R l) : ℂ)) * (cChar1 l (-k) x - cChar1 l k x) := by
        linear_combination hlam_nk - hlam_k
      linear_combination (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) * hsub
  exact_mod_cast hC

lemma rMode_abs_le (l : ℕ) (k x : ZMod (l + 3)) :
    |rMode l k x| ≤ Real.sqrt (2 / R l) := by
  have hRpos : 0 < R l := R_pos l
  have h1 : (Real.sqrt (R l))⁻¹ ≤ Real.sqrt (2 / R l) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      (Real.sqrt_nonneg _)
  have hre : |(cChar1 l k x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (cChar1_norm l k x)
  have him : |(cChar1 l (-k) x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (cChar1_norm l (-k) x)
  unfold rMode
  split_ifs
  · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact h1
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (R l))⁻¹ * |(cChar1 l k x).re|
        ≤ (Real.sqrt (R l))⁻¹ * 1 := mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (2 / R l) := by linarith
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (2 / R l) * |(cChar1 l k x).re|
        ≤ Real.sqrt (2 / R l) * 1 := mul_le_mul_of_nonneg_left hre (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 / R l) := mul_one _
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (2 / R l) * |(cChar1 l (-k) x).im|
        ≤ Real.sqrt (2 / R l) * 1 := mul_le_mul_of_nonneg_left him (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 / R l) := mul_one _

/-- 3D real orthonormal eigenbasis on `TorX l`. -/
def fMode (l : ℕ) (k x : TorX l) : ℝ := ∏ i : Fin 3, rMode l (k i) (x i)

lemma fMode_zero (l : ℕ) (x : TorX l) : fMode l 0 x = (Real.sqrt (V (torus l) : ℝ))⁻¹ := by
  unfold fMode rMode
  simp only [Pi.zero_apply, ZMod.val_zero, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [V_eq_R_pow, inv_pow]
  congr 1
  symm
  rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg (R_pos l).le 3) (pow_nonneg (Real.sqrt_nonneg _) 3)]
  rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (R_pos l).le]

lemma fMode_orthonormal (l : ℕ) (k j : TorX l) :
    ∑ x : TorX l, fMode l k x * fMode l j x = if k = j then 1 else 0 := by
  have hterm : ∀ x : TorX l, fMode l k x * fMode l j x =
      ∏ i : Fin 3, (rMode l (k i) (x i) * rMode l (j i) (x i)) := fun x => by
    unfold fMode; rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (a : ZMod (l + 3)) => rMode l (k i) a * rMode l (j i) a)]
  simp_rw [rMode_orthonormal]
  split_ifs with hkj
  · subst hkj; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin 3, k i ≠ j i := by
      by_contra hall; push Not at hall; exact hkj (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma fMode_sum_eq_zero {l : ℕ} {k : TorX l} (hk : k ≠ 0) :
    ∑ x : TorX l, fMode l k x = 0 := by
  have hV : (Real.sqrt (V (torus l) : ℝ))⁻¹ ≠ 0 := by
    rw [V_eq_R_pow]; exact inv_ne_zero (Real.sqrt_pos.mpr (pow_pos (R_pos l) 3)).ne'
  have h0 := fMode_orthonormal l 0 k
  simp only [hk.symm, ↓reduceIte] at h0
  simp_rw [fMode_zero, ← Finset.mul_sum] at h0
  exact (mul_eq_zero.mp h0).resolve_left hV

lemma fMode_abs_le (l : ℕ) (k x : TorX l) :
    |fMode l k x| ≤ Real.sqrt (8 / (V (torus l) : ℝ)) := by
  have hRpos : 0 < R l := R_pos l
  unfold fMode
  rw [Finset.abs_prod]
  calc ∏ i : Fin 3, |rMode l (k i) (x i)|
      ≤ ∏ _i : Fin 3, Real.sqrt (2 / R l) := by
        gcongr with i _
        exact rMode_abs_le l (k i) (x i)
    _ = (Real.sqrt (2 / R l)) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.sqrt (8 / (V (torus l) : ℝ)) := by
        symm
        rw [Real.sqrt_eq_iff_eq_sq (by rw [V_eq_R_pow]; positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)]
        rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), div_pow, V_eq_R_pow]
        norm_num

lemma fMode_laplacian (l : ℕ) (k x : TorX l) :
    (1 / 2 : ℝ) * ∑ r : Fin 3, (2 * fMode l k x - fMode l k (shiftCoord l r x) - fMode l k (shiftCoordNeg l r x)) =
      en l k * fMode l k x := by
  rw [en, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfac : ∀ y : ZMod (l + 3),
      fMode l k (Function.update x r y) =
        rMode l (k r) y * ∏ i ∈ Finset.univ.erase r, rMode l (k i) (x i) := by
    intro y
    unfold fMode
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Function.update_self]
    refine congrArg (rMode l (k r) y * ·) ?_
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h0 : fMode l k x = rMode l (k r) (x r) * ∏ i ∈ Finset.univ.erase r, rMode l (k i) (x i) := by
    have := hfac (x r)
    rwa [Function.update_eq_self] at this
  have hp : shiftCoord l r x = Function.update x r (x r + 1) := by
    funext i; by_cases h : i = r <;> simp [shiftCoord, h]
  have hm : shiftCoordNeg l r x = Function.update x r (x r - 1) := by
    funext i; by_cases h : i = r <;> simp [shiftCoordNeg, h]
  rw [hp, hm, hfac (x r + 1), hfac (x r - 1), h0]
  have h1 := rMode_laplacian l (k r) (x r)
  linear_combination (∏ i ∈ Finset.univ.erase r, rMode l (k i) (x i)) * h1

def fHat (l : ℕ) (f : TorX l → ℝ) (k : TorX l) : ℝ :=
  ∑ x : TorX l, fMode l k x * f x

lemma fMode_dual_orthonormal (l : ℕ) (x y : TorX l) :
    ∑ k : TorX l, fMode l k x * fMode l k y = if x = y then 1 else 0 := by
  let M : Matrix (TorX l) (TorX l) ℝ := fun k x => fMode l k x
  have hMMt : M * Mᵀ = 1 := by
    ext k j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    exact fMode_orthonormal l k j
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  have h := congr_fun (congr_fun hMtM x) y
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply] at h
  exact h

lemma fMode_expand (l : ℕ) (f : TorX l → ℝ) (x : TorX l) :
    ∑ k : TorX l, fHat l f k * fMode l k x = f x := by
  simp_rw [fHat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : TorX l, (∑ k : TorX l, fMode l k y * f y * fMode l k x) =
      f y * ∑ k : TorX l, fMode l k y * fMode l k x := fun y => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm, fMode_dual_orthonormal]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma fMode_parseval (l : ℕ) (f : TorX l → ℝ) :
    ∑ x : TorX l, (f x) ^ 2 = ∑ k : TorX l, (fHat l f k) ^ 2 := by
  conv_lhs =>
    arg 2; ext x
    rw [sq, ← fMode_expand l f x]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j : TorX l,
      (∑ x : TorX l, fHat l f k * fMode l k x * (fHat l f j * fMode l j x)) =
      (fHat l f k * fHat l f j) * ∑ x : TorX l, fMode l k x * fMode l j x := fun j => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hinner, fMode_orthonormal]
  rw [Finset.sum_eq_single k]
  · simp [sq]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma fMode_dirichlet (l : ℕ) (f : TorX l → ℝ) :
    (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ x : TorX l, (f (shiftCoord l r x) - f x) ^ 2 =
      ∑ k : TorX l, en l k * (fHat l f k) ^ 2 := by
  have hquad : (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ x : TorX l, (f (shiftCoord l r x) - f x) ^ 2 =
      ∑ x : TorX l, f x * ((1 / 2 : ℝ) * ∑ r : Fin 3, (2 * f x - f (shiftCoord l r x) - f (shiftCoordNeg l r x))) := by
    have h1 : ∀ r : Fin 3,
        (1 / 2 : ℝ) * ∑ x : TorX l, (f (shiftCoord l r x) - f x) ^ 2 =
        (1 / 2 : ℝ) * ∑ x : TorX l, f x * (2 * f x - f (shiftCoord l r x) - f (shiftCoordNeg l r x)) := by
      intro r
      congr 1
      have hsq : ∑ x : TorX l, (f (shiftCoord l r x)) ^ 2 = ∑ x : TorX l, (f x) ^ 2 := by
        let e : TorX l ≃ TorX l :=
          { toFun := shiftCoord l r, invFun := shiftCoordNeg l r
            left_inv := shiftCoordNeg_add l r, right_inv := shiftCoord_add_neg l r }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hneg : ∑ x : TorX l, f x * f (shiftCoordNeg l r x) = ∑ x : TorX l, f x * f (shiftCoord l r x) := by
        let e : TorX l ≃ TorX l :=
          { toFun := shiftCoordNeg l r, invFun := shiftCoord l r
            left_inv := shiftCoord_add_neg l r, right_inv := shiftCoordNeg_add l r }
        refine Fintype.sum_equiv e (fun x => f x * f (shiftCoordNeg l r x))
          (fun y => f y * f (shiftCoord l r y)) fun x => ?_
        dsimp [e]; rw [shiftCoord_add_neg, mul_comm]
      have hexp1 : ∑ x : TorX l, (f (shiftCoord l r x) - f x) ^ 2 =
          (∑ x, (f (shiftCoord l r x)) ^ 2) - 2 * (∑ x, f x * f (shiftCoord l r x)) + ∑ x, (f x) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hexp2 : ∑ x : TorX l, f x * (2 * f x - f (shiftCoord l r x) - f (shiftCoordNeg l r x)) =
          2 * (∑ x, (f x) ^ 2) - (∑ x, f x * f (shiftCoord l r x)) - (∑ x, f x * f (shiftCoordNeg l r x)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib,
          show ∀ x, f x * (2 * f x) = 2 * (f x) ^ 2 from fun x => by ring, ← Finset.mul_sum]
      rw [hexp1, hsq, hexp2, hneg]; ring
    rw [Finset.mul_sum]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hquad]
  have hLap : ∀ x : TorX l,
      (1 / 2 : ℝ) * ∑ r : Fin 3, (2 * f x - f (shiftCoord l r x) - f (shiftCoordNeg l r x)) =
      ∑ k : TorX l, (en l k * fHat l f k) * fMode l k x := by
    intro x
    conv_lhs =>
      arg 2; arg 2; ext r
      rw [← fMode_expand l f x, ← fMode_expand l f (shiftCoord l r x), ← fMode_expand l f (shiftCoordNeg l r x)]
    have hswap : ∑ r : Fin 3, (2 * (∑ k, fHat l f k * fMode l k x) -
        (∑ k, fHat l f k * fMode l k (shiftCoord l r x)) -
        (∑ k, fHat l f k * fMode l k (shiftCoordNeg l r x))) =
        ∑ k : TorX l, fHat l f k * ∑ r : Fin 3, (2 * fMode l k x - fMode l k (shiftCoord l r x) -
          fMode l k (shiftCoordNeg l r x)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hl := fMode_laplacian l k x
    linear_combination fHat l f k * hl
  simp_rw [hLap]
  conv_lhs =>
    arg 2; ext x
    rw [← fMode_expand l f x]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j : TorX l,
      (∑ x : TorX l, fHat l f k * fMode l k x * (en l j * fHat l f j * fMode l j x)) =
      (fHat l f k * (en l j * fHat l f j)) * ∑ x : TorX l, fMode l k x * fMode l j x := fun j => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hinner, fMode_orthonormal]
  rw [Finset.sum_eq_single k]
  · simp [sq]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Free `p`-particle Fourier mode count and Free `(Qa3)` near-density bound -/

abbrev Tuple (l p : ℕ) := Fin p → TorX l

def enP (l p : ℕ) (k : Tuple l p) : ℝ := ∑ j : Fin p, en l (k j)

def cModeP (l p : ℕ) (k x : Tuple l p) : ℂ := ∏ j : Fin p, cMode l (k j) (x j)

def cHatP (l p : ℕ) (φ : Tuple l p → ℂ) (k : Tuple l p) : ℂ :=
  ∑ x : Tuple l p, star (cModeP l p k x) * φ x

lemma cModeP_orthonormal (l p : ℕ) (k j : Tuple l p) :
    ∑ x : Tuple l p, star (cModeP l p k x) * cModeP l p j x = if k = j then 1 else 0 := by
  have hterm : ∀ x : Tuple l p, star (cModeP l p k x) * cModeP l p j x =
      ∏ r : Fin p, (star (cMode l (k r) (x r)) * cMode l (j r) (x r)) := fun x => by
    unfold cModeP; rw [star_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (r : Fin p) (a : TorX l) => star (cMode l (k r) a) * cMode l (j r) a)]
  simp_rw [cMode_orthonormal]
  split_ifs with hkj
  · subst hkj; simp
  · obtain ⟨r, hr⟩ : ∃ r : Fin p, k r ≠ j r := by
      by_contra hall; push Not at hall; exact hkj (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

lemma cModeP_dual_orthonormal (l p : ℕ) (x y : Tuple l p) :
    ∑ k : Tuple l p, star (cModeP l p k x) * cModeP l p k y = if x = y then 1 else 0 := by
  have hsym : ∀ k z : Tuple l p, cModeP l p k z = cModeP l p z k := fun k z => by
    unfold cModeP
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold cMode
    refine congrArg ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * ·) ?_
    exact Finset.prod_congr rfl fun i _ => cChar1_symm l (k r i) (z r i)
  have hrew : ∀ k : Tuple l p, star (cModeP l p k x) * cModeP l p k y = star (cModeP l p x k) * cModeP l p y k :=
    fun k => by rw [hsym k x, hsym k y]
  simp_rw [hrew]
  exact cModeP_orthonormal l p x y

lemma cModeP_expand (l p : ℕ) (φ : Tuple l p → ℂ) (x : Tuple l p) :
    ∑ k : Tuple l p, cHatP l p φ k * cModeP l p k x = φ x := by
  simp_rw [cHatP, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Tuple l p, (∑ k : Tuple l p, star (cModeP l p k y) * φ y * cModeP l p k x) =
      φ y * ∑ k : Tuple l p, star (cModeP l p k y) * cModeP l p k x := fun y => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm, cModeP_dual_orthonormal]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma cModeP_parseval (l p : ℕ) (φ : Tuple l p → ℂ) :
    ∑ x : Tuple l p, ‖φ x‖ ^ 2 = ∑ k : Tuple l p, ‖cHatP l p φ k‖ ^ 2 := by
  have hC : (∑ x : Tuple l p, (‖φ x‖ ^ 2 : ℂ)) = ∑ k : Tuple l p, (‖cHatP l p φ k‖ ^ 2 : ℂ) := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnorm]
    conv_lhs =>
      arg 2; ext x
      rw [← cModeP_expand l p φ x]
    simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j : Tuple l p,
        (∑ x : Tuple l p, star (cHatP l p φ k) * star (cModeP l p k x) * (cHatP l p φ j * cModeP l p j x)) =
        (star (cHatP l p φ k) * cHatP l p φ j) * ∑ x : Tuple l p, star (cModeP l p k x) * cModeP l p j x := fun j => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hinner, cModeP_orthonormal]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma card_low_modes (l : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ((Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ L).card : ℝ) ≤
      27 * L ^ ((3 : ℝ) / 2) := by
  set M : ℕ := Nat.floor (Real.sqrt L)
  have hM_le : (M : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg _)
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsub : (Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ L).image (cVec l) ⊆ box := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hkle : R l ^ 2 * en l k ≤ L := (Finset.mem_filter.mp hk).2
    have h8 : 8 * cSq l k ≤ L := by
      have hen := en_ge_cSq l k
      have hR : R l ≠ 0 := (R_pos l).ne'
      have hmul : R l ^ 2 * (8 * cSq l k / R l ^ 2) = 8 * cSq l k := by field_simp [hR]
      have := mul_le_mul_of_nonneg_left hen (sq_nonneg (R l))
      linarith
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hsq : (cVec l k i : ℝ) ^ 2 ≤ L := by
      have h1 : (cVec l k i : ℝ) ^ 2 ≤ cSq l k :=
        Finset.single_le_sum (f := fun j : Fin 3 => (cVec l k j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ cSq l k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have habs : |(cVec l k i : ℝ)| ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have hnat : (cVec l k i).natAbs ≤ M := by
      apply Nat.le_floor
      have hcast : ((cVec l k i).natAbs : ℝ) = |(cVec l k i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]; exact habs
    constructor <;> omega
  have hcard1 : (Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ L).card ≤ box.card := by
    rw [← Finset.card_image_of_injective _ (cVec_injective l)]
    exact Finset.card_le_card hsub
  have hbox_card : (box.card : ℝ) ≤ (2 * Real.sqrt L + 1) ^ 3 := by
    dsimp [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    rw [hIcc]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : 2 * Real.sqrt L + 1 ≤ 3 * Real.sqrt L := by
    have : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
    linarith
  calc ((Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ L).card : ℝ)
      ≤ (box.card : ℝ) := by exact_mod_cast hcard1
    _ ≤ (2 * Real.sqrt L + 1) ^ 3 := hbox_card
    _ ≤ (3 * Real.sqrt L) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    _ = 27 * L ^ ((3 : ℝ) / 2) := by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ L)]
        norm_num

/-- Free `(Qa3)` single-pair bound: on the `[0, L]` spectral subspace of `R² H0`,
    any fixed pair `(i, j)` has collision/displacement probability `≤ 27 L^{3/2} / V`. -/
theorem free_pair_density (l p : ℕ) {L : ℝ} (hL : 1 ≤ L) (φ : Tuple l p → ℂ)
    (hspec : ∀ k : Tuple l p, L < R l ^ 2 * enP l p k → cHatP l p φ k = 0)
    (i j : Fin p) (hij : i ≠ j) (a : TorX l) :
    (∑ x : Tuple l p, if x i - x j = a then ‖φ x‖ ^ 2 else 0) ≤
      (27 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ x : Tuple l p, ‖φ x‖ ^ 2 := by
  -- Slice out coordinates i and j; fix y on the remaining p - 2 coordinates!
  let Rest := {r : Fin p // r ≠ i ∧ r ≠ j}
  let merge : TorX l × TorX l × (Rest → TorX l) ≃ Tuple l p :=
    { toFun := fun ⟨u, v, y⟩ r =>
        if h1 : r = i then u else if h2 : r = j then v else y ⟨r, h1, h2⟩
      invFun := fun x => (x i, x j, fun r => x r.1)
      left_inv := fun ⟨u, v, y⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [hij.symm]) ?_)
        funext r; simp [r.2.1, r.2.2]
      right_inv := fun x => by
        funext r
        by_cases h1 : r = i
        · simp [h1]
        · by_cases h2 : r = j
          · subst h2; simp [h1]
          · simp [h1, h2] }
  have hmerge_i : ∀ u v y, merge (u, v, y) i = u := fun _ _ _ => by simp [merge]
  have hmerge_j : ∀ u v y, merge (u, v, y) j = v := fun _ _ _ => by simp [merge, hij.symm]
  have hmerge_r : ∀ u v y (r : Rest), merge (u, v, y) r.1 = y r := fun _ _ _ r => by
    simp [merge, r.2.1, r.2.2]
  have hcMode_split : ∀ k₁ k₂ ky u v y,
      cModeP l p (merge (k₁, k₂, ky)) (merge (u, v, y)) =
        cMode l k₁ u * cMode l k₂ v * ∏ r : Rest, cMode l (ky r) (y r) := by
    intro k₁ k₂ ky u v y
    unfold cModeP
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    rw [hmerge_i, hmerge_i, hmerge_j, hmerge_j, ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun (r : Fin p) (hr : r ∈ (Finset.univ.erase i).erase j) =>
        (⟨r, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1⟩ : Rest))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2.2, Finset.mem_erase.mpr ⟨r.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun r hr => by
        have h1 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h2 : r ≠ j := (Finset.mem_erase.mp hr).1
        simp [merge, h1, h2])
  -- Define 2D + Rest Fourier transform: fix `y` in real space, expand in `(u, v)` via `cMode`
  -- Even simpler: expand in ALL `p` coordinates using `cModeP`!
  -- Sum over `(u, v, y)` with `u - v = a`, i.e., `u = v + a`:
  have hLHS : (∑ x : Tuple l p, if x i - x j = a then ‖φ x‖ ^ 2 else 0) =
      ∑ y : Rest → TorX l, ∑ v : TorX l, ‖φ (merge (v + a, v, y))‖ ^ 2 := by
    rw [← Fintype.sum_equiv merge (fun q => if (merge q) i - (merge q) j = a then ‖φ (merge q)‖ ^ 2 else 0)
      (fun x => if x i - x j = a then ‖φ x‖ ^ 2 else 0) (fun _ => rfl)]
    simp_rw [hmerge_i, hmerge_j]
    simp_rw [Fintype.sum_prod_type]
    -- Rearrange ∑ u, ∑ v, ∑ y, ite (u - v = a) ... = ∑ y, ∑ v, ... (u = v + a)
    conv_lhs =>
      arg 2; ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (v + a)]
    · simp
    · intro u _ hu
      have : u - v ≠ a := fun h => hu (eq_add_of_sub_eq' h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now for each fixed `v`, `∑_y ‖φ (merge (v + a, v, y))‖² = ∑_{ky} ‖ψ(v, ky)‖²` by Parseval in `y`!
  -- Define `ψ_hat (k₁ k₂ : TorX l) (ky : Rest → TorX l) := cHatP l p φ (merge (k₁, k₂, ky))`!
  -- By `cModeP_expand`, for every `v, y`:
  --   `φ (merge (v + a, v, y)) = ∑_{ky} (∏ r, cMode l (ky r) (y r)) * (∑_{k₁, k₂} ψ_hat k₁ k₂ ky * cMode l k₁ (v + a) * cMode l k₂ v)`!
  -- And `cMode l k₁ (v + a) * cMode l k₂ v = V^{-1/2} * cMode l (k₁ + k₂) v * (∏_d cChar1 l (k₁ d) (a d))`!
  let F : TorX l → (Rest → TorX l) → ℂ := fun s ky =>
    ∑ k₁ : TorX l, cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d)
  have hexp_slice : ∀ v y,
      φ (merge (v + a, v, y)) =
        (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r) := by
    intro v y
    rw [← cModeP_expand l p φ (merge (v + a, v, y))]
    rw [← Fintype.sum_equiv merge
      (fun q => cHatP l p φ (merge q) * cModeP l p (merge q) (merge (v + a, v, y)))
      (fun k => cHatP l p φ k * cModeP l p k (merge (v + a, v, y))) (fun _ => rfl)]
    simp_rw [hcMode_split]
    simp_rw [Fintype.sum_prod_type]
    -- Re-index (k₁, k₂) ↦ (k₁, s = k₁ + k₂)
    have hshift : ∀ k₁ : TorX l,
        (∑ k₂ : TorX l, ∑ ky : Rest → TorX l,
          cHatP l p φ (merge (k₁, k₂, ky)) *
            (cMode l k₁ (v + a) * cMode l k₂ v * ∏ r : Rest, cMode l (ky r) (y r))) =
        ∑ s : TorX l, ∑ ky : Rest → TorX l,
          cHatP l p φ (merge (k₁, s - k₁, ky)) *
            (cMode l k₁ (v + a) * cMode l (s - k₁) v * ∏ r : Rest, cMode l (ky r) (y r)) := fun k₁ =>
      Fintype.sum_equiv (Equiv.addLeft k₁) _ _ (fun k₂ => by simp)
    simp_rw [hshift]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ky _ => ?_
    dsimp [F]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hcm : cMode l k₁ (v + a) * cMode l (s - k₁) v =
        (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * cMode l s v * ∏ d : Fin 3, cChar1 l (k₁ d) (a d) := by
      unfold cMode
      have hprod : (∏ d : Fin 3, cChar1 l (k₁ d) ((v + a) d)) * (∏ d : Fin 3, cChar1 l ((s - k₁) d) (v d)) =
          (∏ d : Fin 3, cChar1 l (s d) (v d)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ => ?_
        simp only [Pi.add_apply, Pi.sub_apply, cChar1_add_right]
        calc cChar1 l (k₁ d) (v d) * cChar1 l (k₁ d) (a d) * cChar1 l (s d - k₁ d) (v d)
            = (cChar1 l (k₁ d) (v d) * cChar1 l (s d - k₁ d) (v d)) * cChar1 l (k₁ d) (a d) := by ring
          _ = cChar1 l (k₁ d + (s d - k₁ d)) (v d) * cChar1 l (k₁ d) (a d) := by rw [← cChar1_add_left]
          _ = cChar1 l (s d) (v d) * cChar1 l (k₁ d) (a d) := by rw [add_sub_cancel]
      calc (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (∏ d, cChar1 l (k₁ d) ((v + a) d)) *
              ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * ∏ d, cChar1 l ((s - k₁) d) (v d))
          = ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((∏ d, cChar1 l (k₁ d) ((v + a) d)) * (∏ d, cChar1 l ((s - k₁) d) (v d))) := by ring
        _ = ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((∏ d, cChar1 l (s d) (v d)) * ∏ d, cChar1 l (k₁ d) (a d)) := by rw [hprod]
        _ = _ := by ring
    rw [hcm]; ring
  -- Parseval on `(v, y) : TorX l × (Rest → TorX l)` using orthonormal basis `cMode l s v * ∏ r, cMode l (ky r) (y r)`!
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hPar : (∑ y : Rest → TorX l, ∑ v : TorX l, ‖φ (merge (v + a, v, y))‖ ^ 2) =
      ((V (torus l) : ℝ))⁻¹ * ∑ s : TorX l, ∑ ky : Rest → TorX l, ‖F s ky‖ ^ 2 := by
    have hC : (∑ y : Rest → TorX l, ∑ v : TorX l, (‖φ (merge (v + a, v, y))‖ ^ 2 : ℂ)) =
        (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s : TorX l, ∑ ky : Rest → TorX l, (‖F s ky‖ ^ 2 : ℂ) := by
      have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hsqV : (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) =
          (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) := by
        have : (Real.sqrt (V (torus l) : ℝ))⁻¹ * (Real.sqrt (V (torus l) : ℝ))⁻¹ = (V (torus l) : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hVpos.le]
        exact_mod_cast this
      have horth_rest : ∀ ky ky' : Rest → TorX l,
          ∑ y : Rest → TorX l, (∏ r : Rest, star (cMode l (ky r) (y r))) * (∏ r : Rest, cMode l (ky' r) (y r)) =
            if ky = ky' then 1 else 0 := by
        intro ky ky'
        have ht : ∀ y : Rest → TorX l, (∏ r : Rest, star (cMode l (ky r) (y r))) * (∏ r : Rest, cMode l (ky' r) (y r)) =
            ∏ r : Rest, (star (cMode l (ky r) (y r)) * cMode l (ky' r) (y r)) := fun y => by
          rw [Finset.prod_mul_distrib]
        simp_rw [ht]
        rw [← Fintype.prod_sum (fun (r : Rest) (z : TorX l) => star (cMode l (ky r) z) * cMode l (ky' r) z)]
        simp_rw [cMode_orthonormal]
        split_ifs with hEq
        · subst hEq; simp
        · obtain ⟨r, hr⟩ : ∃ r : Rest, ky r ≠ ky' r := by
            by_contra hall; push Not at hall; exact hEq (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      have hstarR : star (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [hnorm, hexp_slice, star_mul', hstarR]
      -- Pull out V^{-1}:
      have hpull : ∀ (y : Rest → TorX l) (v : TorX l),
          (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) *
            star (∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) *
            ((((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) *
              ∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) =
          (((V (torus l) : ℝ)⁻¹ : ℝ) : ℂ) *
            (star (∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) *
              ∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) := by
        intro y v
        rw [← hsqV]
        ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      -- Now evaluate double sum over (y, v) of |∑_{s, ky} F s ky * cMode s v * ∏ cMode (ky r) (y r)|^2
      set B : (TorX l × (Rest → TorX l)) → (TorX l × (Rest → TorX l)) → ℂ :=
        fun ⟨s, ky⟩ ⟨v, y⟩ => cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)
      have hB_orth : ∀ p1 p2 : TorX l × (Rest → TorX l),
          ∑ q : TorX l × (Rest → TorX l), star (B p1 q) * B p2 q = if p1 = p2 then 1 else 0 := by
        rintro ⟨s, ky⟩ ⟨s', ky'⟩
        rw [Fintype.sum_prod_type]
        have ht : ∀ v y, star (B (s, ky) (v, y)) * B (s', ky') (v, y) =
            (star (cMode l s v) * cMode l s' v) *
              ((∏ r : Rest, star (cMode l (ky r) (y r))) * ∏ r : Rest, cMode l (ky' r) (y r)) := fun v y => by
          dsimp only [B]; rw [star_mul', star_prod]; ring
        simp_rw [ht, ← Finset.mul_sum, horth_rest]
        by_cases hky : ky = ky'
        · subst hky
          simp only [↓reduceIte, mul_one]
          rw [cMode_orthonormal]
          by_cases hs : s = s'
          · subst hs; simp
          · simp [hs]
        · have hne : (s, ky) ≠ (s', ky') := fun h => hky (congr_arg Prod.snd h)
          simp [hky, hne]
      have hrew_lhs : (∑ y : Rest → TorX l, ∑ v : TorX l,
          star (∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) *
            ∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) =
          ∑ q : TorX l × (Rest → TorX l),
            star (∑ p1 : TorX l × (Rest → TorX l), F p1.1 p1.2 * B p1 q) *
              ∑ p2 : TorX l × (Rest → TorX l), F p2.1 p2.2 * B p2 q := by
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
        have hs : (∑ s : TorX l, ∑ ky : Rest → TorX l, F s ky * cMode l s v * ∏ r : Rest, cMode l (ky r) (y r)) =
            ∑ p1 : TorX l × (Rest → TorX l), F p1.1 p1.2 * B p1 (v, y) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun ky _ => by dsimp only [B]; ring
        rw [hs]
      rw [hrew_lhs]
      simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hfin : (∑ p1 : TorX l × (Rest → TorX l), ∑ q : TorX l × (Rest → TorX l),
            ∑ p2 : TorX l × (Rest → TorX l), star (F p1.1 p1.2) * star (B p1 q) * (F p2.1 p2.2 * B p2 q)) =
          ∑ p1 : TorX l × (Rest → TorX l), star (F p1.1 p1.2) * F p1.1 p1.2 := by
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        have hi : ∀ p2, (∑ q, star (F p1.1 p1.2) * star (B p1 q) * (F p2.1 p2.2 * B p2 q)) =
            (star (F p1.1 p1.2) * F p2.1 p2.2) * ∑ q, star (B p1 q) * B p2 q := fun p2 => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [hi, hB_orth]
        rw [Finset.sum_eq_single p1]
        · simp
        · intro p2 _ hp2; simp [Ne.symm hp2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hfin, Fintype.sum_prod_type]
    exact_mod_cast hC
  -- Now bound `‖F s ky‖²` by Cauchy-Schwarz on `S_L = {k₁ | R² en l k₁ ≤ L}`!
  set SL := Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ L
  have hF_bound : ∀ s ky, ‖F s ky‖ ^ 2 ≤ (SL.card : ℝ) * ∑ k₁ : TorX l, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2 := by
    intro s ky
    have hF_eq : F s ky = ∑ k₁ ∈ SL, cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d) := by
      dsimp [F]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k₁ : TorX l => R l ^ 2 * en l k₁ ≤ L)]
      have h0 : (∑ k₁ ∈ Finset.univ.filter (fun k₁ : TorX l => ¬ R l ^ 2 * en l k₁ ≤ L),
          cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d)) = 0 := by
        refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
        have hgt : L < R l ^ 2 * en l k₁ := lt_of_not_ge (Finset.mem_filter.mp hk₁).2
        have hgtP : L < R l ^ 2 * enP l p (merge (k₁, s - k₁, ky)) := by
          have hle : en l k₁ ≤ enP l p (merge (k₁, s - k₁, ky)) := by
            unfold enP
            have := Finset.single_le_sum (f := fun r : Fin p => en l (merge (k₁, s - k₁, ky) r))
              (fun r _ => en_nonneg l _) (Finset.mem_univ i)
            simpa [hmerge_i] using this
          have := mul_le_mul_of_nonneg_left hle (sq_nonneg (R l))
          linarith
        rw [hspec _ hgtP, zero_mul]
      rw [h0, add_zero]
    rw [hF_eq]
    have hnorm_le : ‖∑ k₁ ∈ SL, cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d)‖ ≤
        ∑ k₁ ∈ SL, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ := by
      calc ‖∑ k₁ ∈ SL, _‖
          ≤ ∑ k₁ ∈ SL, ‖cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d)‖ :=
            norm_sum_le _ _
        _ = ∑ k₁ ∈ SL, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [norm_mul, norm_prod]; simp [cChar1_norm]
    have hcs := sq_sum_le_card_mul_sum_sq (s := SL) (f := fun k₁ => ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖)
    have hsq : ‖∑ k₁ ∈ SL, cHatP l p φ (merge (k₁, s - k₁, ky)) * ∏ d : Fin 3, cChar1 l (k₁ d) (a d)‖ ^ 2 ≤
        (∑ k₁ ∈ SL, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hsub_sum : (∑ k₁ ∈ SL, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2) ≤
        ∑ k₁ : TorX l, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _)))
  -- Sum over `s` and `ky`, re-index `(s, k₁) ↦ (k₁, k₂)` and apply `cModeP_parseval`!
  have hsum_F : (∑ s : TorX l, ∑ ky : Rest → TorX l, ‖F s ky‖ ^ 2) ≤
      (SL.card : ℝ) * ∑ k : Tuple l p, ‖cHatP l p φ k‖ ^ 2 := by
    calc ∑ s : TorX l, ∑ ky : Rest → TorX l, ‖F s ky‖ ^ 2
        ≤ ∑ s : TorX l, ∑ ky : Rest → TorX l,
            (SL.card : ℝ) * ∑ k₁ : TorX l, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun ky _ => hF_bound s ky
      _ = (SL.card : ℝ) * ∑ s : TorX l, ∑ ky : Rest → TorX l, ∑ k₁ : TorX l,
            ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = (SL.card : ℝ) * ∑ k : Tuple l p, ‖cHatP l p φ k‖ ^ 2 := by
          congr 1
          conv_lhs =>
            arg 2; ext s
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          have hsh : ∀ k₁ : TorX l,
              (∑ s : TorX l, ∑ ky : Rest → TorX l, ‖cHatP l p φ (merge (k₁, s - k₁, ky))‖ ^ 2) =
              ∑ k₂ : TorX l, ∑ ky : Rest → TorX l, ‖cHatP l p φ (merge (k₁, k₂, ky))‖ ^ 2 := fun k₁ =>
            (Fintype.sum_equiv (Equiv.addLeft k₁) _ _ (fun k₂ => by simp)).symm
          simp_rw [hsh]
          have hpair1 : ∀ k₁ : TorX l,
              (∑ k₂ : TorX l, ∑ ky : Rest → TorX l, ‖cHatP l p φ (merge (k₁, k₂, ky))‖ ^ 2) =
              ∑ p₂ : TorX l × (Rest → TorX l), ‖cHatP l p φ (merge (k₁, p₂))‖ ^ 2 := fun k₁ =>
            (Fintype.sum_prod_type (fun p₂ : TorX l × (Rest → TorX l) => ‖cHatP l p φ (merge (k₁, p₂))‖ ^ 2)).symm
          simp_rw [hpair1]
          rw [← Fintype.sum_prod_type (fun q : TorX l × TorX l × (Rest → TorX l) => ‖cHatP l p φ (merge q)‖ ^ 2)]
          exact Fintype.sum_equiv merge _ _ (fun _ => rfl)
  rw [hLHS, hPar, cModeP_parseval]
  calc (V (torus l) : ℝ)⁻¹ * ∑ s, ∑ ky, ‖F s ky‖ ^ 2
      ≤ (V (torus l) : ℝ)⁻¹ * ((SL.card : ℝ) * ∑ k, ‖cHatP l p φ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_F (inv_nonneg.mpr hVpos.le)
    _ ≤ (V (torus l) : ℝ)⁻¹ * (27 * L ^ ((3 : ℝ) / 2) * ∑ k, ‖cHatP l p φ k‖ ^ 2) := by
        gcongr
        exact card_low_modes l hL
    _ = (27 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ k, ‖cHatP l p φ k‖ ^ 2 := by
        rw [div_eq_mul_inv]; ring

/-- Free `(Qa3)` collision mass bound: on `[0, L]` of `R² H0`,
    `∑_{x : ¬ Injective x} (φ x)² ≤ (27 * p² * L^{3/2} / V) * ∑_x (φ x)²`. -/
theorem free_collision_bound (l p : ℕ) {L : ℝ} (hL : 1 ≤ L) (φ : Tuple l p → ℝ)
    (hspec : ∀ k : Tuple l p, L < R l ^ 2 * enP l p k → cHatP l p (fun x => (φ x : ℂ)) k = 0) :
    (∑ x : Tuple l p, if Function.Injective x then 0 else (φ x) ^ 2) ≤
      (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ x : Tuple l p, (φ x) ^ 2 := by
  have hpoint : ∀ x : Tuple l p,
      (if Function.Injective x then (0 : ℝ) else (φ x) ^ 2) ≤
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j ∧ x i - x j = 0 then (φ x) ^ 2 else 0 := by
    intro x
    split_ifs with hinj
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i0, j0, hEq, hne⟩
      have hterm : (φ x) ^ 2 = (if i0 ≠ j0 ∧ x i0 - x j0 = 0 then (φ x) ^ 2 else 0) := by
        simp [hne, sub_eq_zero.mpr hEq]
      conv_lhs => rw [hterm]
      refine le_trans (Finset.single_le_sum (f := fun j : Fin p => if i0 ≠ j ∧ x i0 - x j = 0 then (φ x) ^ 2 else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ j0)) ?_
      exact Finset.single_le_sum (f := fun i : Fin p => ∑ j : Fin p, if i ≠ j ∧ x i - x j = 0 then (φ x) ^ 2 else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
  have h1 : (∑ x : Tuple l p, if Function.Injective x then (0 : ℝ) else (φ x) ^ 2) ≤
      ∑ i : Fin p, ∑ j : Fin p, if i = j then 0 else
        ∑ x : Tuple l p, if x i - x j = 0 then (φ x) ^ 2 else 0 := by
    calc (∑ x : Tuple l p, if Function.Injective x then (0 : ℝ) else (φ x) ^ 2)
        ≤ ∑ x : Tuple l p, ∑ i : Fin p, ∑ j : Fin p, if i ≠ j ∧ x i - x j = 0 then (φ x) ^ 2 else 0 :=
          Finset.sum_le_sum fun x _ => hpoint x
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ x : Tuple l p, if i ≠ j ∧ x i - x j = 0 then (φ x) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin p, if i = j then 0 else
            ∑ x : Tuple l p, if x i - x j = 0 then (φ x) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j <;> simp [h]
  have hnorm : ∀ x : Tuple l p, ‖(φ x : ℂ)‖ ^ 2 = (φ x) ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (∑ i : Fin p, ∑ j : Fin p, if i = j then 0 else
        ∑ x : Tuple l p, if x i - x j = 0 then (φ x) ^ 2 else 0) ≤
      ∑ _i : Fin p, ∑ _j : Fin p,
        (27 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ x : Tuple l p, (φ x) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · simp only [h, ↓reduceIte]
      have hV : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
      positivity
    · simp only [h, ↓reduceIte]
      have hp := free_pair_density l p hL (fun x => (φ x : ℂ)) hspec i j h 0
      simpa only [hnorm] using hp
  have hsum_const : (∑ _i : Fin p, ∑ _j : Fin p,
      (27 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ x : Tuple l p, (φ x) ^ 2) =
      (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * ∑ x : Tuple l p, (φ x) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact h1.trans (h2.trans_eq hsum_const)

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
