import Mathlib
namespace RoughSparseGramAux
open scoped BigOperators
open Matrix

private theorem pairing {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) (y : Fin m → ℂ) :
    star (A.mulVec x) ⬝ᵥ y = star x ⬝ᵥ A.conjTranspose.mulVec y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem energy_re {n : ℕ} (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  unfold dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (x i) * x i).re = _
  rw [mul_comm]
  change (x i * starRingEnd ℂ (x i)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem norm_pairing {n : ℕ} (x y : Fin n → ℂ) :
    (star x ⬝ᵥ y).re ≤ ∑ i, ‖x i‖ * ‖y i‖ := calc
  _ ≤ ‖star x ⬝ᵥ y‖ := Complex.re_le_norm _
  _ ≤ ∑ i, ‖star x i * y i‖ := norm_sum_le _ _
  _ = _ := by simp

theorem bound (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (M : ℝ) (c : Fin n → ℂ)
    (hM : 0 ≤ M) (hrow : ∀ i : Fin m, (∑ j : Fin m, ‖(A * A.conjTranspose) i j‖) ≤ M) :
    (∑ i : Fin m, ‖(A.mulVec c) i‖ ^ 2) ≤ M * (∑ k : Fin n, ‖c k‖ ^ 2) := by
  classical
  let z := A.mulVec c
  let y := A.conjTranspose.mulVec z
  let G := A * A.conjTranspose
  let S : ℝ := ∑ i : Fin m, ‖z i‖ ^ 2
  let C : ℝ := ∑ k : Fin n, ‖c k‖ ^ 2
  let Y : ℝ := ∑ k : Fin n, ‖y k‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : S = (star c ⬝ᵥ y).re := by
    change (∑ i : Fin m, ‖z i‖ ^ 2) = _
    rw [← energy_re z]
    change (star (A.mulVec c) ⬝ᵥ z).re = _
    rw [pairing]
  have hY : Y = (star z ⬝ᵥ G.mulVec z).re := by
    change (∑ k : Fin n, ‖y k‖ ^ 2) = _
    rw [← energy_re y]
    change (star (A.conjTranspose.mulVec z) ⬝ᵥ y).re = _
    rw [pairing, Matrix.conjTranspose_conjTranspose]
    change (star z ⬝ᵥ A.mulVec (A.conjTranspose.mulVec z)).re = _
    rw [Matrix.mulVec_mulVec]
  have hCS : S ^ 2 ≤ C * Y := calc
    _ ≤ (∑ k : Fin n, ‖c k‖ * ‖y k‖) ^ 2 :=
      pow_le_pow_left₀ hS0 (hS.trans_le (norm_pairing c y)) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖c k‖) (fun k => ‖y k‖)
  have hG : G.conjTranspose = G := by
    simp [G, Matrix.conjTranspose_mul]
  have hsym (i j : Fin m) : ‖G i j‖ = ‖G j i‖ := by
    have he := congrArg (fun B : Matrix (Fin m) (Fin m) ℂ => B j i) hG
    change star (G i j) = G j i at he
    rw [← he, norm_star]
  have hY' : Y ≤ ∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z i‖ * ‖z j‖ := calc
    _ = (star z ⬝ᵥ G.mulVec z).re := hY
    _ ≤ ∑ i, ‖z i‖ * ‖G.mulVec z i‖ := norm_pairing z (G.mulVec z)
    _ ≤ ∑ i, ‖z i‖ * ∑ j, ‖G i j * z j‖ := by
      apply Finset.sum_le_sum
      intro i _
      have h : ‖G.mulVec z i‖ ≤ ∑ j, ‖G i j * z j‖ := by
        change ‖∑ j, G i j * z j‖ ≤ _
        exact norm_sum_le _ _
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by
      simp only [norm_mul, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  have hflip :
      (∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z j‖ ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z i‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have htwo :
      2 * (∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z i‖ * ‖z j‖) ≤
        (∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z i‖ ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z j‖ ^ 2) := calc
    _ = ∑ i : Fin m, ∑ j : Fin m, 2 * (‖G i j‖ * ‖z i‖ * ‖z j‖) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (‖G i j‖ * ‖z i‖ ^ 2 + ‖G i j‖ * ‖z j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [mul_nonneg (norm_nonneg (G i j)) (sq_nonneg (‖z i‖ - ‖z j‖))]
    _ = _ := by simp only [Finset.sum_add_distrib]
  have hE :
      (∑ i : Fin m, ∑ j : Fin m, ‖G i j‖ * ‖z i‖ ^ 2) ≤ M * S := calc
    _ = ∑ i : Fin m, (∑ j : Fin m, ‖G i j‖) * ‖z i‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ ∑ i : Fin m, M * ‖z i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
    _ = _ := by simp only [S, Finset.mul_sum]
  have hYb : Y ≤ M * S := by linarith only [hY', hflip, htwo, hE]
  change S ≤ M * C
  by_cases hs : S = 0
  · rw [hs]; positivity
  · have hspos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hs)
    have hh := mul_le_mul_of_nonneg_left hYb hC0
    apply le_of_mul_le_mul_right _ hspos
    nlinarith only [hCS, hh]

end RoughSparseGramAux

namespace RoughSparseFrequencyAux
open scoped BigOperators
open Finset

private theorem side_bound (m : ℕ) (s : Fin m → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (i : Fin m) (L : Finset (Fin m)) (hne : ∀ j ∈ L, i ≠ j)
    (hinj : Set.InjOn (fun j : Fin m => Nat.dist i.val j.val) (↑L : Set (Fin m)))
    (hdist : ∀ j : Fin m, (Nat.dist i.val j.val : ℝ) ≤ |s i - s j|) :
    (∑ j ∈ L, U / (1 + |s i - s j|)) ≤ U * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
  classical
  have hD : L.image (fun j : Fin m => Nat.dist i.val j.val) ⊆ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    have hij : i.val ≠ j.val := fun e => hne j hj (Fin.ext e)
    refine Finset.mem_Icc.mpr ⟨Nat.dist_pos_of_ne hij, ?_⟩
    rcases le_total i.val j.val with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_comm i.val j.val, Nat.dist_eq_sub_of_le h]
      omega
  calc
    _ ≤ ∑ j ∈ L, U / (Nat.dist i.val j.val : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hn : 0 < (Nat.dist i.val j.val : ℝ) := by
        exact_mod_cast Nat.dist_pos_of_ne (fun e => hne j hj (Fin.ext e))
      exact div_le_div_of_nonneg_left hU hn (by linarith [hdist j])
    _ = ∑ d ∈ L.image (fun j : Fin m => Nat.dist i.val j.val), U / (d : ℝ) :=
      (Finset.sum_image (f := fun d : ℕ => U / (d : ℝ)) hinj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 m, U / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

private theorem row_sorted (m : ℕ) (s : Fin m → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (i : Fin m) (hdist : ∀ j : Fin m, (Nat.dist i.val j.val : ℝ) ≤ |s i - s j|) :
    (∑ j : Fin m, U / (1 + |s i - s j|)) ≤
      U * (1 + 2 * (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ))) := by
  classical
  let B := Finset.univ.erase i
  let L := B.filter (fun j => j < i)
  let R := B.filter (fun j => ¬j < i)
  have hL (j : Fin m) (hj : j ∈ L) : j.val < i.val := (Finset.mem_filter.mp hj).2
  have hR (j : Fin m) (hj : j ∈ R) : i.val < j.val := by
    have h := (Finset.mem_filter.mp hj).2
    have hn := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hv : i.val ≠ j.val := fun e => hn (Fin.ext e.symm)
    exact lt_of_le_of_ne (le_of_not_gt h) hv
  have IL : Set.InjOn (fun j : Fin m => Nat.dist i.val j.val) (↑L : Set (Fin m)) := by
    intro j hj k hk he
    have hj' := hL j hj
    have hk' := hL k hk
    change Nat.dist i.val j.val = Nat.dist i.val k.val at he
    rw [Nat.dist_comm i.val j.val, Nat.dist_eq_sub_of_le hj'.le,
      Nat.dist_comm i.val k.val, Nat.dist_eq_sub_of_le hk'.le] at he
    exact Fin.ext (by omega)
  have IR : Set.InjOn (fun j : Fin m => Nat.dist i.val j.val) (↑R : Set (Fin m)) := by
    intro j hj k hk he
    have hj' := hR j hj
    have hk' := hR k hk
    change Nat.dist i.val j.val = Nat.dist i.val k.val at he
    rw [Nat.dist_eq_sub_of_le hj'.le, Nat.dist_eq_sub_of_le hk'.le] at he
    exact Fin.ext (by omega)
  have hleft := side_bound m s U hU i L (fun j hj => fun e => by subst j; exact (lt_irrefl _ (hL i hj))) IL hdist
  have hright := side_bound m s U hU i R (fun j hj => fun e => by subst j; exact (lt_irrefl _ (hR i hj))) IR hdist
  let f : Fin m → ℝ := fun j => U / (1 + |s i - s j|)
  have he := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hf := Finset.sum_filter_add_sum_filter_not B (fun j => j < i) f
  change (∑ j ∈ B, f j) + f i = ∑ j, f j at he
  change (∑ j ∈ L, f j) + (∑ j ∈ R, f j) = ∑ j ∈ B, f j at hf
  have hfi : f i = U := by simp [f]
  rw [hfi] at he
  change (∑ j ∈ L, f j) ≤ U * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) at hleft
  change (∑ j ∈ R, f j) ≤ U * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) at hright
  change (∑ j, f j) ≤ _
  linarith only [hleft, hright, he, hf]

theorem bound (m : ℕ) (t : Fin m → ℝ) (U sY : ℝ) (hU : 0 ≤ U) (_hY : 0 ≤ sY)
    (hsep : ∀ i j : Fin m, i ≠ j → 1 ≤ |t i - t j|) (i : Fin m) :
    (∑ j : Fin m, (U / (1 + |t i - t j|) + sY)) ≤
      U * (1 + 2 * (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ))) + (m : ℝ) * sY := by
  classical
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ := Tuple.sort t
    let s := t ∘ σ
    have hm : Monotone s := Tuple.monotone_sort t
    have hg : Monotone (fun j : Fin (m+1) => s j - (j.val : ℝ)) := by
      rw [Fin.monotone_iff_le_succ]
      intro j
      have hs := hsep (σ j.castSucc) (σ j.succ)
        (fun h => Fin.castSucc_lt_succ.ne (σ.injective h))
      change 1 ≤ |s j.castSucc - s j.succ| at hs
      rw [abs_of_nonpos (sub_nonpos.mpr (hm Fin.castSucc_lt_succ.le))] at hs
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith only [hs]
    let a := σ.symm i
    have hd (j : Fin (m+1)) : (Nat.dist a.val j.val : ℝ) ≤ |s a - s j| := by
      rcases le_total a j with h | h
      · have hv : a.val ≤ j.val := h
        rw [Nat.dist_eq_sub_of_le hv, Nat.cast_sub hv,
          abs_of_nonpos (sub_nonpos.mpr (hm h))]
        linarith only [hg h]
      · have hv : j.val ≤ a.val := h
        rw [Nat.dist_comm a.val j.val, Nat.dist_eq_sub_of_le hv, Nat.cast_sub hv,
          abs_of_nonneg (sub_nonneg.mpr (hm h))]
        linarith only [hg h]
    have hr := row_sorted (m+1) s U hU a hd
    have he : (∑ j : Fin (m+1), U / (1 + |t i - t j|)) =
        ∑ j : Fin (m+1), U / (1 + |s a - s j|) := calc
      _ = ∑ j : Fin (m+1), U / (1 + |t i - t (σ j)|) :=
        (Equiv.sum_comp σ (fun j => U / (1 + |t i - t j|))).symm
      _ = _ := by simp [s, a]
    rw [Finset.sum_add_distrib, he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add hr le_rfl

end RoughSparseFrequencyAux

namespace RoughSparseMellinAux

theorem integral_bound (T0 R0 C L Serr Ierr : ℝ) (N : ℕ)
    (hT : 0 ≤ T0) (hR : 1 ≤ R0) (hL : 0 < L) (hC : 0 ≤ C)
    (hS : Serr ≤ R0 * L ^ (-(N : ℤ)))
    (hI : Ierr ≤ C * (4 * T0 + R0 * Real.log (2 * R0)) * Serr) :
    Ierr / R0 ^ 2 ≤ C * L ^ (-(N : ℤ)) * (4 * T0 / R0 + Real.log (2 * R0)) := by
  have hR0 : 0 < R0 := by linarith
  have hlog : 0 ≤ Real.log (2 * R0) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ C * (4 * T0 + R0 * Real.log (2 * R0)) := by positivity
  have hh := hI.trans (mul_le_mul_of_nonneg_left hS hcoef)
  calc
    _ ≤ (C * (4 * T0 + R0 * Real.log (2 * R0)) * (R0 * L ^ (-(N : ℤ)))) / R0 ^ 2 :=
      div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by field_simp

theorem endpoint (A r B Hp : ℝ) (hA : 0 < A) (hAr : A ≤ r) (hrB : r ≤ B) (hHp : 0 < Hp) :
    1 / r + r / Hp ≤ 1 / A + B / Hp := by
  have h1 := one_div_le_one_div_of_le hA hAr
  have h2 := div_le_div_of_nonneg_right hrB hHp.le
  linarith only [h1, h2]

theorem log_bound (w v : ℝ) (hw : 0 < w) (hv : 0 < v) (h : |w - v| ≤ v / 2) :
    |(w - v) - v * Real.log (w / v)| ≤ (w - v) ^ 2 / v ∧
    (∀ H : ℝ, 0 < H → |w - v| ≤ H →
      |(w - v) / H - v * Real.log (w / v) / H| ≤ H / v) := by
  let u := (w - v) / v
  have hu : |u| ≤ 1 / 2 := by
    rw [show |u| = |w-v| / v by simp [u, abs_div, abs_of_pos hv]]
    apply (div_le_iff₀ hv).mpr
    linarith only [h]
  have hue : 1 + u = w / v := by
    dsimp [u]
    field_simp
    ring
  have hu1 : 0 ≤ 1 + u := by rw [hue]; positivity
  have huC : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hc := Complex.norm_log_one_add_sub_self_le huC
  rw [show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hu1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs] at hc
  have hinv : (1 - |u|)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - |u|)).mpr
    linarith only [hu]
  have hsmall : |u - Real.log (1 + u)| ≤ u ^ 2 := calc
    _ = |Real.log (1 + u) - u| := abs_sub_comm _ _
    _ ≤ |u| ^ 2 * (1 - |u|)⁻¹ / 2 := hc
    _ ≤ u ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hinv (sq_nonneg |u|)
      nlinarith only [hm, sq_abs u]
  have he : (w-v) - v * Real.log (w / v) = v * (u - Real.log (1 + u)) := by
    rw [hue]
    dsimp [u]
    field_simp
  have hmain : |(w - v) - v * Real.log (w / v)| ≤ (w - v) ^ 2 / v := calc
    _ = v * |u - Real.log (1+u)| := by rw [he, abs_mul, abs_of_pos hv]
    _ ≤ v * u ^ 2 := mul_le_mul_of_nonneg_left hsmall hv.le
    _ = _ := by dsimp [u]; field_simp
  refine ⟨hmain, ?_⟩
  intro H hH hh
  have hq : (w - v)^2 ≤ H^2 := by
    rw [← sq_abs (w-v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [← sub_div, abs_div, abs_of_pos hH]
  calc
    _ ≤ ((w - v)^2 / v) / H := div_le_div_of_nonneg_right hmain hH.le
    _ ≤ (H^2 / v) / H :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hq hv.le) hH.le
    _ = _ := by field_simp

end RoughSparseMellinAux

theorem Conjectures.Goldbach.RoughSparseGramAndMellinEnergyScaling : (by
  classical
  exact
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (M : ℝ) (c : Fin n → ℂ), 0 ≤ M →
      (∀ i : Fin m, (∑ j : Fin m, ‖(A * A.conjTranspose) i j‖) ≤ M) →
      (∑ i : Fin m, ‖(A.mulVec c) i‖ ^ 2) ≤ M * (∑ k : Fin n, ‖c k‖ ^ 2)) ∧
    (∀ (m : ℕ) (t : Fin m → ℝ) (U sY : ℝ), 0 ≤ U → 0 ≤ sY →
      (∀ i j : Fin m, i ≠ j → 1 ≤ |t i - t j|) →
      ∀ i : Fin m,
        (∑ j : Fin m, (U / (1 + |t i - t j|) + sY)) ≤
          U * (1 + 2 * (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ))) + (m : ℝ) * sY) ∧
    ((∀ (T0 R0 C L Serr Ierr : ℝ) (N : ℕ),
        0 ≤ T0 → 1 ≤ R0 → 0 < L → 0 ≤ C →
        Serr ≤ R0 * L ^ (-(N : ℤ)) →
        Ierr ≤ C * (4 * T0 + R0 * Real.log (2 * R0)) * Serr →
        Ierr / R0 ^ 2 ≤ C * L ^ (-(N : ℤ)) * (4 * T0 / R0 + Real.log (2 * R0))) ∧
      (∀ A r B Hp : ℝ, 0 < A → A ≤ r → r ≤ B → 0 < Hp →
        1 / r + r / Hp ≤ 1 / A + B / Hp)) ∧
    (∀ w v : ℝ, 0 < w → 0 < v → |w - v| ≤ v / 2 →
      |(w - v) - v * Real.log (w / v)| ≤ (w - v) ^ 2 / v ∧
      (∀ H : ℝ, 0 < H → |w - v| ≤ H →
        |(w - v) / H - v * Real.log (w / v) / H| ≤ H / v))) := by
  exact ⟨RoughSparseGramAux.bound, RoughSparseFrequencyAux.bound,
    ⟨RoughSparseMellinAux.integral_bound, RoughSparseMellinAux.endpoint⟩,
    RoughSparseMellinAux.log_bound⟩
