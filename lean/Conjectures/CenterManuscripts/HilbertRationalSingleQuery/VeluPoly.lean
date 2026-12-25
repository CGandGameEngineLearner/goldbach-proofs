import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluDefs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse

open Polynomial Finset

namespace VeluStrip

section Polynomials

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def veluQ (Fpos : Finset (K × K)) : K[X] :=
  Fpos.prod (fun Q => X - C Q.1)

noncomputable def veluP (A : K) (Fpos : Finset (K × K)) : K[X] :=
  X * veluQ Fpos ^ 2 + Fpos.sum (fun Q =>
    (C (veluV A Q) * (X - C Q.1) + C (veluU Q)) *
      (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 2)

noncomputable def veluRyNum (A : K) (Fpos : Finset (K × K)) : K[X] :=
  veluQ Fpos ^ 3 - Fpos.sum (fun Q =>
    (C (veluV A Q) * (X - C Q.1) + C (2 * veluU Q)) *
      (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 3)

noncomputable def veluDiffPoly (A B : K) (Fpos : Finset (K × K)) : K[X] :=
  (X ^ 3 + C A * X + C B) * veluRyNum A Fpos ^ 2 -
    (veluP A Fpos ^ 3 + C (veluA A Fpos) * veluP A Fpos * veluQ Fpos ^ 4 +
      C (veluB A B Fpos) * veluQ Fpos ^ 6)

noncomputable def veluQRev (Fpos : Finset (K × K)) : K[X] :=
  Fpos.prod (fun Q => 1 - C Q.1 * X)

noncomputable def veluPRev (A : K) (Fpos : Finset (K × K)) : K[X] :=
  veluQRev Fpos ^ 2 + X ^ 2 * Fpos.sum (fun Q =>
    (C (veluV A Q) * (1 - C Q.1 * X) + C (veluU Q) * X) *
      (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 2)

noncomputable def veluRyRev (A : K) (Fpos : Finset (K × K)) : K[X] :=
  veluQRev Fpos ^ 3 - X ^ 2 * Fpos.sum (fun Q =>
    (C (veluV A Q) * (1 - C Q.1 * X) + C (2 * veluU Q) * X) *
      (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 3)

noncomputable def veluDiffRev (A B : K) (Fpos : Finset (K × K)) : K[X] :=
  (1 + C A * X ^ 2 + C B * X ^ 3) * veluRyRev A Fpos ^ 2 -
    (veluPRev A Fpos ^ 3 + C (veluA A Fpos) * X ^ 2 * veluPRev A Fpos * veluQRev Fpos ^ 4 +
      C (veluB A B Fpos) * X ^ 3 * veluQRev Fpos ^ 6)

omit [DecidableEq K] in
lemma veluQ_monic (Fpos : Finset (K × K)) : (veluQ Fpos).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

omit [DecidableEq K] in
lemma veluQ_natDegree (Fpos : Finset (K × K)) : (veluQ Fpos).natDegree = Fpos.card := by
  unfold veluQ; rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

lemma veluQ_erase (Fpos : Finset (K × K)) {Q : K × K} (hQ : Q ∈ Fpos) :
    veluQ Fpos = (X - C Q.1) * (Fpos.erase Q).prod (fun Q' => X - C Q'.1) :=
  (Finset.mul_prod_erase Fpos _ hQ).symm

lemma veluQRev_erase (Fpos : Finset (K × K)) {Q : K × K} (hQ : Q ∈ Fpos) :
    veluQRev Fpos = (1 - C Q.1 * X) * (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) :=
  (Finset.mul_prod_erase Fpos _ hQ).symm

omit [DecidableEq K] in
lemma eval₂_finset_prod' {L : Type*} [CommSemiring L] (f : K →+* L) (x : L)
    {ι : Type*} (s : Finset ι) (g : ι → K[X]) :
    (s.prod g).eval₂ f x = s.prod (fun i => (g i).eval₂ f x) :=
  map_prod (eval₂RingHom f x) g s

omit [DecidableEq K] in
lemma eval₂_finset_sum' {L : Type*} [CommSemiring L] (f : K →+* L) (x : L)
    {ι : Type*} (s : Finset ι) (g : ι → K[X]) :
    (s.sum g).eval₂ f x = s.sum (fun i => (g i).eval₂ f x) :=
  map_sum (eval₂RingHom f x) g s

omit [DecidableEq K] in
lemma veluQ_eval₂_ne_zero {L : Type*} [Field L] (f : K →+* L)
    (Fpos : Finset (K × K)) {x : L} (hx : ∀ Q ∈ Fpos, x ≠ f Q.1) :
    (veluQ Fpos).eval₂ f x ≠ 0 := by
  rw [veluQ, eval₂_finset_prod']
  exact Finset.prod_ne_zero_iff.mpr fun Q hQ => by
    simpa only [eval₂_sub, eval₂_X, eval₂_C] using sub_ne_zero.mpr (hx Q hQ)

lemma veluP_eval₂ {L : Type*} [Field L] (f : K →+* L) (A : K) (Fpos : Finset (K × K))
    {x : L} (hx : ∀ Q ∈ Fpos, x ≠ f Q.1) :
    (veluP A Fpos).eval₂ f x / ((veluQ Fpos).eval₂ f x) ^ 2 =
      x + Fpos.sum (fun Q => f (veluV A Q) / (x - f Q.1) + f (veluU Q) / (x - f Q.1) ^ 2) := by
  have hq := veluQ_eval₂_ne_zero f Fpos hx
  rw [veluP, eval₂_add, eval₂_mul, eval₂_X, eval₂_pow, eval₂_finset_sum', add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hq), div_eq_mul_inv, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun Q hQ => ?_
  have hr : ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).eval₂ f x ≠ 0 := by
    rw [eval₂_finset_prod']; exact Finset.prod_ne_zero_iff.mpr fun Q' hQ' => by
      simpa only [eval₂_sub, eval₂_X, eval₂_C] using sub_ne_zero.mpr (hx Q' (Finset.mem_of_mem_erase hQ'))
  have hne := sub_ne_zero.mpr (hx Q hQ)
  rw [← div_eq_mul_inv, veluQ_erase Fpos hQ]
  simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X]
  field_simp [hne, hr]

lemma veluRyNum_eval₂ {L : Type*} [Field L] (f : K →+* L) (A : K) (Fpos : Finset (K × K))
    {x : L} (hx : ∀ Q ∈ Fpos, x ≠ f Q.1) :
    (veluRyNum A Fpos).eval₂ f x / ((veluQ Fpos).eval₂ f x) ^ 3 =
      1 - Fpos.sum (fun Q => f (veluV A Q) / (x - f Q.1) ^ 2 + 2 * f (veluU Q) / (x - f Q.1) ^ 3) := by
  have hq := veluQ_eval₂_ne_zero f Fpos hx
  rw [veluRyNum, eval₂_sub, eval₂_pow, eval₂_finset_sum', sub_div,
    div_self (pow_ne_zero 3 hq), div_eq_mul_inv, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun Q hQ => ?_
  have hr : ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).eval₂ f x ≠ 0 := by
    rw [eval₂_finset_prod']; exact Finset.prod_ne_zero_iff.mpr fun Q' hQ' => by
      simpa only [eval₂_sub, eval₂_X, eval₂_C] using sub_ne_zero.mpr (hx Q' (Finset.mem_of_mem_erase hQ'))
  have hne := sub_ne_zero.mpr (hx Q hQ)
  rw [← div_eq_mul_inv, veluQ_erase Fpos hQ]
  simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, eval₂_ofNat, map_mul, map_ofNat]
  field_simp [hne, hr]

lemma veluDiffPoly_eval₂ {L : Type*} [Field L] (f : K →+* L) (A B : K) (Fpos : Finset (K × K))
    {x : L} (hx : ∀ Q ∈ Fpos, x ≠ f Q.1) :
    (veluDiffPoly A B Fpos).eval₂ f x / ((veluQ Fpos).eval₂ f x) ^ 6 =
      (x ^ 3 + f A * x + f B) *
        (1 - Fpos.sum (fun Q => f (veluV A Q) / (x - f Q.1) ^ 2 + 2 * f (veluU Q) / (x - f Q.1) ^ 3)) ^ 2 -
      ((x + Fpos.sum (fun Q => f (veluV A Q) / (x - f Q.1) + f (veluU Q) / (x - f Q.1) ^ 2)) ^ 3 +
        f (veluA A Fpos) *
          (x + Fpos.sum (fun Q => f (veluV A Q) / (x - f Q.1) + f (veluU Q) / (x - f Q.1) ^ 2)) +
        f (veluB A B Fpos)) := by
  have hq := veluQ_eval₂_ne_zero f Fpos hx
  rw [← veluP_eval₂ f A Fpos hx, ← veluRyNum_eval₂ f A Fpos hx, veluDiffPoly]
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  field_simp [hq]

lemma X_pow_four_dvd_veluDiffRev (A B : K) (Fpos : Finset (K × K)) :
    (X : K[X]) ^ 4 ∣ veluDiffRev A B Fpos := by
  set q := veluQRev Fpos; set V := Fpos.sum (veluV A); set W := Fpos.sum (veluW A)
  have hP : (X : K[X]) ^ 4 ∣ veluPRev A Fpos - (1 + C V * X ^ 2 + C W * X ^ 3) * q ^ 2 := by
    have heq : veluPRev A Fpos - (1 + C V * X ^ 2 + C W * X ^ 3) * q ^ 2 =
        Fpos.sum (fun Q =>
          X ^ 2 * ((C (veluV A Q) * (1 - C Q.1 * X) + C (veluU Q) * X) -
            (C (veluV A Q) + C (veluW A Q) * X) * (1 - C Q.1 * X) ^ 2) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 2) := by
      have hterm : ∀ Q ∈ Fpos,
          X ^ 2 * (C (veluV A Q) * (1 - C Q.1 * X) + C (veluU Q) * X) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 2 -
          (C (veluV A Q) * X ^ 2 + C (veluW A Q) * X ^ 3) * q ^ 2 =
          X ^ 2 * ((C (veluV A Q) * (1 - C Q.1 * X) + C (veluU Q) * X) -
            (C (veluV A Q) + C (veluW A Q) * X) * (1 - C Q.1 * X) ^ 2) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 2 := fun Q hQ => by
        rw [show q = veluQRev Fpos from rfl, veluQRev_erase Fpos hQ]; ring
      rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, ← map_sum, ← show V = Fpos.sum (veluV A) from rfl,
        ← show W = Fpos.sum (veluW A) from rfl, veluPRev, Finset.mul_sum]
      simp only [mul_assoc]; ring
    rw [heq]; refine Finset.dvd_sum fun Q _ => dvd_mul_of_dvd_left ?_ _
    refine ⟨C (2 * veluU Q * Q.1 + veluV A Q * Q.1 ^ 2) -
      C (veluU Q * Q.1 ^ 2 + veluV A Q * Q.1 ^ 3) * X, ?_⟩
    simp only [veluW, map_add, map_mul, map_pow, map_ofNat]; ring
  have hRy : (X : K[X]) ^ 4 ∣ veluRyRev A Fpos - (1 - C V * X ^ 2 - C (2 * W) * X ^ 3) * q ^ 3 := by
    have heq : veluRyRev A Fpos - (1 - C V * X ^ 2 - C (2 * W) * X ^ 3) * q ^ 3 =
        Fpos.sum (fun Q =>
          X ^ 2 * ((C (veluV A Q) + C (2 * veluW A Q) * X) * (1 - C Q.1 * X) ^ 3 -
            (C (veluV A Q) * (1 - C Q.1 * X) + C (2 * veluU Q) * X)) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 3) := by
      have hterm : ∀ Q ∈ Fpos,
          (C (veluV A Q) * X ^ 2 + C (2 * veluW A Q) * X ^ 3) * q ^ 3 -
          X ^ 2 * (C (veluV A Q) * (1 - C Q.1 * X) + C (2 * veluU Q) * X) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 3 =
          X ^ 2 * ((C (veluV A Q) + C (2 * veluW A Q) * X) * (1 - C Q.1 * X) ^ 3 -
            (C (veluV A Q) * (1 - C Q.1 * X) + C (2 * veluU Q) * X)) *
            (Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X) ^ 3 := fun Q hQ => by
        rw [show q = veluQRev Fpos from rfl, veluQRev_erase Fpos hQ]; ring
      have hW2 : Fpos.sum (fun Q => C (2 * veluW A Q)) = C (2 * W) := by
        rw [← map_sum, ← Finset.mul_sum]
      rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, hW2, ← show V = Fpos.sum (veluV A) from rfl, veluRyRev, Finset.mul_sum]
      simp only [mul_assoc]; ring
    rw [heq]; refine Finset.dvd_sum fun Q _ => dvd_mul_of_dvd_left ?_ _
    refine ⟨C (-6 * veluU Q * Q.1 - 3 * veluV A Q * Q.1 ^ 2) +
      C (6 * veluU Q * Q.1 ^ 2 + 5 * veluV A Q * Q.1 ^ 3) * X +
      C (-2 * veluU Q * Q.1 ^ 3 - 2 * veluV A Q * Q.1 ^ 4) * X ^ 2, ?_⟩
    simp only [veluW, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  rcases hP with ⟨sP, hsP⟩; rcases hRy with ⟨sRy, hsRy⟩
  have hPeq : veluPRev A Fpos = (1 + C V * X ^ 2 + C W * X ^ 3) * q ^ 2 + X ^ 4 * sP := by
    linear_combination hsP
  have hRyeq : veluRyRev A Fpos = (1 - C V * X ^ 2 - C (2 * W) * X ^ 3) * q ^ 3 + X ^ 4 * sRy := by
    linear_combination hsRy
  have hmain : (X : K[X]) ^ 4 ∣
      (1 + C A * X ^ 2 + C B * X ^ 3) * (1 - C V * X ^ 2 - C (2 * W) * X ^ 3) ^ 2 -
        ((1 + C V * X ^ 2 + C W * X ^ 3) ^ 3 +
          C (A - 5 * V) * X ^ 2 * (1 + C V * X ^ 2 + C W * X ^ 3) + C (B - 7 * W) * X ^ 3) := by
    refine ⟨C (-3 * A * V + 3 * V ^ 2) +
      C (-5 * A * W - 2 * B * V + 3 * V * W) * X +
      C (A * V ^ 2 - 4 * B * W - V ^ 3 + W ^ 2) * X ^ 2 +
      C (4 * A * V * W + B * V ^ 2 - 3 * V ^ 2 * W) * X ^ 3 +
      C (4 * A * W ^ 2 + 4 * B * V * W - 3 * V * W ^ 2) * X ^ 4 +
      C (4 * B * W ^ 2 - W ^ 3) * X ^ 5, ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  rcases hmain with ⟨sM, hsM⟩
  unfold veluDiffRev; rw [hPeq, hRyeq, veluA, veluB]
  exact ⟨q ^ 6 * sM + (1 + C A * X ^ 2 + C B * X ^ 3) *
      (2 * (1 - C V * X ^ 2 - C (2 * W) * X ^ 3) * q ^ 3 * sRy + X ^ 4 * sRy ^ 2) -
    (3 * ((1 + C V * X ^ 2 + C W * X ^ 3) * q ^ 2) ^ 2 * sP +
      3 * (1 + C V * X ^ 2 + C W * X ^ 3) * q ^ 2 * X ^ 4 * sP ^ 2 + X ^ 8 * sP ^ 3 +
      C (A - 5 * V) * X ^ 2 * q ^ 4 * sP), by linear_combination q ^ 6 * hsM⟩

lemma veluDiffRev_eval₂ {L : Type*} [Field L] (f : K →+* L) (A B : K) (Fpos : Finset (K × K))
    {u : L} (hu : u ≠ 0) :
    (veluDiffRev A B Fpos).eval₂ f u =
      u ^ (6 * Fpos.card + 3) * (veluDiffPoly A B Fpos).eval₂ f u⁻¹ := by
  have hQ : (veluQRev Fpos).eval₂ f u = u ^ Fpos.card * (veluQ Fpos).eval₂ f u⁻¹ := by
    rw [veluQRev, veluQ, eval₂_finset_prod', eval₂_finset_prod',
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Q _ => by
      simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X]; field_simp [hu]
  have hQe : ∀ Q ∈ Fpos, ((Fpos.erase Q).prod (fun Q' => 1 - C Q'.1 * X)).eval₂ f u =
      u ^ (Fpos.card - 1) * ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).eval₂ f u⁻¹ := fun Q hQ => by
    rw [eval₂_finset_prod', eval₂_finset_prod', ← Finset.card_erase_of_mem hQ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Q' _ => by
      simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X]; field_simp [hu]
  have hP : (veluPRev A Fpos).eval₂ f u = u ^ (2 * Fpos.card + 1) * (veluP A Fpos).eval₂ f u⁻¹ := by
    rw [veluPRev, veluP, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_finset_sum',
      eval₂_add, eval₂_mul, eval₂_X, eval₂_pow, eval₂_finset_sum', hQ,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [eval₂_X]; field_simp [hu]; ring
    · refine Finset.sum_congr rfl fun Q hQ' => ?_
      have hc : 1 ≤ Fpos.card := Finset.card_pos.mpr ⟨Q, hQ'⟩
      simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_one, eval₂_pow, eval₂_C, eval₂_X]
      rw [hQe Q hQ']; field_simp [hu]
      have hp : u ^ 3 * (u ^ (Fpos.card - 1)) ^ 2 = u ^ (2 * Fpos.card + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      linear_combination (f (veluV A Q) * (1 - u * f Q.1) + u * f (veluU Q)) *
        ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).eval₂ f (1 / u) ^ 2 * hp
  have hRy : (veluRyRev A Fpos).eval₂ f u = u ^ (3 * Fpos.card) * (veluRyNum A Fpos).eval₂ f u⁻¹ := by
    rw [veluRyRev, veluRyNum, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_finset_sum',
      eval₂_sub, eval₂_pow, eval₂_finset_sum', hQ, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun Q hQ' => ?_
      have hc : 1 ≤ Fpos.card := Finset.card_pos.mpr ⟨Q, hQ'⟩
      simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_one, eval₂_pow, eval₂_C, eval₂_X,
        eval₂_ofNat, map_mul, map_ofNat]
      rw [hQe Q hQ']; field_simp [hu]
      have hp : u ^ 3 * (u ^ (Fpos.card - 1)) ^ 3 = u ^ (3 * Fpos.card) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      linear_combination (f (veluV A Q) * (1 - u * f Q.1) + 2 * u * f (veluU Q)) *
        ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).eval₂ f (1 / u) ^ 3 * hp
  rw [veluDiffRev, veluDiffPoly]
  simp only [eval₂_sub, eval₂_add, eval₂_one, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  rw [hQ, hP, hRy]; field_simp [hu]; ring

private lemma velu_deg_le_6m3 (A B : K) (Fpos : Finset (K × K)) :
    (veluDiffPoly A B Fpos).natDegree ≤ 6 * Fpos.card + 3 := by
  have hq : (veluQ Fpos).natDegree = Fpos.card := veluQ_natDegree Fpos
  have hqe : ∀ Q ∈ Fpos, ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).natDegree ≤ Fpos.card - 1 :=
    fun Q hQ => by
      rw [← Finset.card_erase_of_mem hQ]
      exact (natDegree_prod_le _ _).trans (by simp)
  have hP : (veluP A Fpos).natDegree ≤ 2 * Fpos.card + 1 := by
    refine (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_X, natDegree_pow, hq]; omega))
      ((natDegree_sum_le _ _).trans (Finset.sup_le fun Q hQ => by
        have hc : 1 ≤ Fpos.card := Finset.card_pos.mpr ⟨Q, hQ⟩
        refine natDegree_mul_le.trans ?_
        have hlin : (C (veluV A Q) * (X - C Q.1) + C (veluU Q)).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le
            (natDegree_mul_le.trans (by simp [natDegree_C])) (by simp [natDegree_C]))
        have hp2 := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hqe Q hQ)); omega)))
  have hRy : (veluRyNum A Fpos).natDegree ≤ 3 * Fpos.card := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by rw [hq]))
      ((natDegree_sum_le _ _).trans (Finset.sup_le fun Q hQ => by
        have hc : 1 ≤ Fpos.card := Finset.card_pos.mpr ⟨Q, hQ⟩
        refine natDegree_mul_le.trans ?_
        have hlin : (C (veluV A Q) * (X - C Q.1) + C (2 * veluU Q)).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le
            (natDegree_mul_le.trans (by simp [natDegree_C]))
            (by rw [natDegree_C]; exact Nat.zero_le _))
        have hp3 := natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (hqe Q hQ)); omega)))
  unfold veluDiffPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have hf : (X ^ 3 + C A * X + C B : K[X]).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by simp [natDegree_C])))) (by simp [natDegree_C]))
    have := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hRy); omega
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · have := natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hP); omega
    · refine natDegree_mul_le.trans ?_
      have h1 : (C (veluA A Fpos) * veluP A Fpos).natDegree ≤ 2 * Fpos.card + 1 :=
        natDegree_mul_le.trans (by simpa [natDegree_C] using hP)
      have h2 := natDegree_pow_le.trans (Nat.mul_le_mul_left 4 hq.le); omega
    · refine natDegree_mul_le.trans ?_
      have h2 := natDegree_pow_le.trans (Nat.mul_le_mul_left 6 hq.le)
      rw [natDegree_C, zero_add]; omega

lemma veluDiffPoly_coeff_eq_zero_of_ge [CharZero K] (A B : K) (Fpos : Finset (K × K))
    {d : ℕ} (hd : 6 * Fpos.card ≤ d) :
    (veluDiffPoly A B Fpos).coeff d = 0 := by
  let N := 6 * Fpos.card + 3
  by_cases hgt : N < d
  · exact coeff_eq_zero_of_natDegree_lt ((velu_deg_le_6m3 A B Fpos).trans_lt hgt)
  · have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    have hrev_eq : reflect N (veluDiffPoly A B Fpos) = veluDiffRev A B Fpos := by
      have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
      refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun u hu => ?_)
      have hune : u ≠ 0 := hu
      change (reflect N (veluDiffPoly A B Fpos)).eval u = (veluDiffRev A B Fpos).eval u
      have h1 := veluDiffRev_eval₂ (RingHom.id K) A B Fpos hune
      simp only [eval₂_id] at h1
      rw [h1]
      have hdeg := velu_deg_le_6m3 A B Fpos
      have hdegR : (reflect N (veluDiffPoly A B Fpos)).natDegree ≤ N :=
        natDegree_reflect_le.trans (max_le le_rfl hdeg)
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegR),
        eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => N - i)
        (fun i hi => Finset.mem_range.mpr (by omega))
        (fun i₁ hi₁ i₂ hi₂ h => by
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
        (fun j hj => ⟨N - j, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega), by
          have := Finset.mem_range.mp hj; omega⟩)
        (fun i hi => by
          have hle : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [coeff_reflect, revAt_le hle, inv_pow]
          field_simp [hune]
          rw [show 6 * Fpos.card + 3 = N from rfl, mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hle])
    have hdvd : (X : K[X]) ^ 4 ∣ reflect N (veluDiffPoly A B Fpos) :=
      hrev_eq ▸ X_pow_four_dvd_veluDiffRev A B Fpos
    have hcoeff : (reflect N (veluDiffPoly A B Fpos)).coeff (N - d) = 0 := by
      rcases hdvd with ⟨r, hr⟩
      rw [hr, coeff_X_pow_mul']
      simp [show ¬ 4 ≤ N - d by omega]
    rw [coeff_reflect] at hcoeff
    have hrevAt : revAt N (N - d) = d := by
      rw [revAt_le (by omega : N - d ≤ N)]; omega
    rwa [hrevAt] at hcoeff

lemma veluP_natDegree_eq (A : K) (Fpos : Finset (K × K)) :
    (veluP A Fpos).natDegree = 2 * Fpos.card + 1 ∧ (veluP A Fpos).Monic := by
  have h1 : (X * veluQ Fpos ^ 2).Monic := monic_X.mul ((veluQ_monic Fpos).pow 2)
  have hdeg1 : (X * veluQ Fpos ^ 2).natDegree = 2 * Fpos.card + 1 := by
    rw [natDegree_mul X_ne_zero ((veluQ_monic Fpos).pow 2).ne_zero,
      natDegree_X, natDegree_pow, veluQ_natDegree]; omega
  have hlt : (Fpos.sum (fun Q =>
      (C (veluV A Q) * (X - C Q.1) + C (veluU Q)) *
        (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 2)).degree <
      (X * veluQ Fpos ^ 2).degree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (by rw [degree_eq_natDegree h1.ne_zero]; exact WithBot.bot_lt_coe _)).mpr fun Q hQ => ?_)
    have hc : 1 ≤ Fpos.card := Finset.card_pos.mpr ⟨Q, hQ⟩
    have hqe : ((Fpos.erase Q).prod (fun Q' => X - C Q'.1)).natDegree ≤ Fpos.card - 1 := by
      rw [← Finset.card_erase_of_mem hQ]
      exact (natDegree_prod_le _ _).trans (by simp)
    have hd : ((C (veluV A Q) * (X - C Q.1) + C (veluU Q)) *
        (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 2).natDegree ≤ 2 * Fpos.card - 1 := by
      refine natDegree_mul_le.trans ?_
      have hlin : (C (veluV A Q) * (X - C Q.1) + C (veluU Q)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans (by simp [natDegree_C])) (by simp [natDegree_C]))
      have hp2 := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hqe); omega
    refine (natDegree_le_iff_degree_le.mp hd).trans_lt ?_
    rw [degree_eq_natDegree h1.ne_zero, hdeg1]
    exact_mod_cast (show 2 * Fpos.card - 1 < 2 * Fpos.card + 1 by omega)
  exact ⟨by rw [veluP, natDegree_add_eq_left_of_degree_lt hlt, hdeg1],
    by rw [veluP]; exact h1.add_of_left hlt⟩

lemma velu_deriv_identity (A : K) (Fpos : Finset (K × K)) :
    derivative (veluP A Fpos) * veluQ Fpos - 2 * veluP A Fpos * derivative (veluQ Fpos) =
      veluRyNum A Fpos := by
  let q := veluQ Fpos
  have hQterm : ∀ Q ∈ Fpos,
      let r := (Fpos.erase Q).prod (fun Q' => X - C Q'.1)
      let T := (C (veluV A Q) * (X - C Q.1) + C (veluU Q)) * r ^ 2
      derivative T * q - 2 * T * derivative q =
        -((C (veluV A Q) * (X - C Q.1) + C (2 * veluU Q)) * r ^ 3) := fun Q hQ => by
    dsimp only
    rw [show q = veluQ Fpos from rfl, veluQ_erase Fpos hQ]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow,
      derivative_X, derivative_C, map_mul]
    simp only [Nat.cast_ofNat, map_ofNat]
    push_cast; ring
  have hL : derivative (veluP A Fpos) * q - 2 * veluP A Fpos * derivative q =
      (1 * q ^ 2 + X * (↑2 * q ^ 1 * derivative q)) * q -
        2 * X * q ^ 2 * derivative q +
      Fpos.sum (fun Q =>
        derivative ((C (veluV A Q) * (X - C Q.1) + C (veluU Q)) *
          (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 2) * q -
        2 * ((C (veluV A Q) * (X - C Q.1) + C (veluU Q)) *
          (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 2) * derivative q) := by
    rw [veluP, derivative_add, derivative_mul, derivative_pow, derivative_X,
      derivative_sum, add_mul, Finset.sum_mul, Finset.sum_sub_distrib,
      show veluQ Fpos = q from rfl]
    simp only [mul_add, Finset.mul_sum, add_mul, Nat.cast_ofNat, map_ofNat]
    rw [Finset.sum_mul]; ring
  rw [show veluQ Fpos = q from rfl, hL, veluRyNum, show veluQ Fpos = q from rfl]
  rw [show q ^ 3 - Fpos.sum (fun Q =>
        (C (veluV A Q) * (X - C Q.1) + C (2 * veluU Q)) *
          (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 3) =
      q ^ 3 + Fpos.sum (fun Q =>
        -((C (veluV A Q) * (X - C Q.1) + C (2 * veluU Q)) *
          (Fpos.erase Q).prod (fun Q' => X - C Q'.1) ^ 3)) by
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]]
  congr 1
  · ring
  · exact Finset.sum_congr rfl hQterm

end Polynomials

end VeluStrip
