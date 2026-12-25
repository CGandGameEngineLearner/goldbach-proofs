import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.LinearSysK
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.Transcendence
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.SingularPlaces

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField Curve WithZero FunctionField
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

-- Part 1: Abstract tangent-derivative lemma at a smooth point with D(a) != 0

private lemma ramified_smooth_dy_aux {K L ML : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Algebra K L] [Field ML] [Algebra L ML] [IsFunctionField L ML]
    {n : ℕ} {G D : MvPolynomial (Fin 2) L} {r : Fin n → MvPolynomial (Fin 2) L}
    {xL yL : ML} (hG_eval : MvPolynomial.aeval ![xL, yL] G = 0)
    (htop : L⟮xL, yL⟯ = ⊤)
    {a0 a1 : L} (ha_curve : MvPolynomial.aeval ![a0, a1] G = 0)
    (hD_ne : MvPolynomial.aeval ![a0, a1] D ≠ 0)
    (hdy : MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 G) ≠ 0)
    (hmem_K : ∀ p ∈ ({G, D} ∪ Set.range r : Set (MvPolynomial (Fin 2) L)),
      MvPolynomial.aeval ![a0, a1] p ∈ IntermediateField.adjoin K ({a0, a1} : Set L) ∧
      MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 p) ∈ IntermediateField.adjoin K ({a0, a1} : Set L) ∧
      MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 p) ∈ IntermediateField.adjoin K ({a0, a1} : Set L))
    {sigL : Fin n → ML}
    (hsig_eq : ∀ i : Fin n, sigL i = MvPolynomial.aeval ![xL, yL] (r i) / MvPolynomial.aeval ![xL, yL] D)
    {ix : Fin n} (hsig_ix : sigL ix = xL)
    {P : Place L ML} (hx : P ∈ fibre L xL a0) (hy : P ∈ fibre L yL a1)
    {c1 c2 : Fin n → L} {y0 z0 : L}
    (hord_y : 2 ≤ P.ord (∑ i : Fin n, algebraMap L ML (c1 i) * sigL i - algebraMap L ML y0))
    (hord_z : 2 ≤ P.ord (∑ i : Fin n, algebraMap L ML (c2 i) * sigL i - algebraMap L ML z0)) :
    ∃ α : Fin n → L,
      (∀ i : Fin n, α i ∈ IntermediateField.adjoin K ({a0, a1} : Set L)) ∧
      (∃ i0 : Fin n, α i0 ≠ 0) ∧
      (∑ i : Fin n, c1 i * α i = 0) ∧
      (∑ i : Fin n, c2 i * α i = 0) := by
  classical
  have hord_pi : P.ord (xL - algebraMap L ML a0) = 1 :=
    (smooth_dy_localAt_eq hG_eval htop ha_curve hdy hx hy).2
  set π : ML := xL - algebraMap L ML a0
  have hpi_ne : π ≠ 0 := by
    intro h0; rw [h0] at hord_pi
    have h0' : P.ord (0 : ML) = 0 := by simp
    omega
  obtain ⟨GA, GB, hG_tay, hGA, hGB⟩ := bivariate_taylor G a0 a1
  have hGB_ne : MvPolynomial.aeval ![a0, a1] GB ≠ 0 := hGB.symm ▸ hdy
  have hGB_val1 : P.1 (MvPolynomial.aeval ![xL, yL] GB) = 1 := by
    have hm := aeval_mem_fibre_two hx hy GB
    exact le_antisymm (fibre.valuation_le_one hm)
      (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hGB_ne))
  have hGB_x_ne : MvPolynomial.aeval ![xL, yL] GB ≠ 0 := P.ne_zero_of_valuation_eq hGB_val1
  have hG_rel : MvPolynomial.aeval ![xL, yL] GA * π +
      MvPolynomial.aeval ![xL, yL] GB * (yL - algebraMap L ML a1) = 0 := by
    have h1 := congrArg (MvPolynomial.aeval ![xL, yL]) hG_tay
    simp only [hG_eval, ha_curve, map_zero, sub_zero, map_add, map_mul, map_sub, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.symm
  set slopeL : ML := -(MvPolynomial.aeval ![xL, yL] GA) / MvPolynomial.aeval ![xL, yL] GB
  set slope0 : L := -(MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 G)) /
    MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 G)
  have hy_eq : yL - algebraMap L ML a1 = slopeL * π := by
    dsimp only [slopeL]
    rw [div_mul_eq_mul_div, eq_div_iff hGB_x_ne]
    linear_combination hG_rel
  have hslope_fib : P ∈ fibre L slopeL slope0 := by
    dsimp only [slopeL, slope0]
    rw [← hGA, ← hGB, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_mem_fibre ?_ (inv_mem_fibre (aeval_mem_fibre_two hx hy GB) hGB_ne)
    simpa [mem_fibre, map_neg] using aeval_mem_fibre_two hx hy (-GA)
  have hG_K := hmem_K G (Or.inl (Set.mem_insert G _))
  have hD_K := hmem_K D (Or.inl (Set.mem_insert_of_mem G (Set.mem_singleton D)))
  have hslope0_Ka : slope0 ∈ IntermediateField.adjoin K ({a0, a1} : Set L) :=
    div_mem (neg_mem hG_K.2.1) hG_K.2.2
  have hD_val1 : P.1 (MvPolynomial.aeval ![xL, yL] D) = 1 := by
    have hm := aeval_mem_fibre_two hx hy D
    exact le_antisymm (fibre.valuation_le_one hm)
      (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hD_ne))
  have hD_x_ne : MvPolynomial.aeval ![xL, yL] D ≠ 0 := P.ne_zero_of_valuation_eq hD_val1
  let val : Fin n → L := fun i =>
    MvPolynomial.aeval ![a0, a1] (r i) / MvPolynomial.aeval ![a0, a1] D
  let α : Fin n → L := fun i =>
    ((MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 (r i)) +
      MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 (r i)) * slope0) *
      MvPolynomial.aeval ![a0, a1] D -
     MvPolynomial.aeval ![a0, a1] (r i) *
      (MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 D) +
       MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 D) * slope0)) /
    (MvPolynomial.aeval ![a0, a1] D) ^ 2
  have hα_Ka : ∀ i : Fin n, α i ∈ IntermediateField.adjoin K ({a0, a1} : Set L) := fun i => by
    have hr_K := hmem_K (r i) (Or.inr ⟨i, rfl⟩)
    exact div_mem (sub_mem (mul_mem (add_mem hr_K.2.1 (mul_mem hr_K.2.2 hslope0_Ka)) hD_K.1)
      (mul_mem hr_K.1 (add_mem hD_K.2.1 (mul_mem hD_K.2.2 hslope0_Ka))))
      (pow_mem hD_K.1 2)
  have hsig_fib : ∀ i : Fin n, P ∈ fibre L (sigL i) (val i) := fun i => by
    dsimp only [val]
    rw [hsig_eq i, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_mem_fibre (aeval_mem_fibre_two hx hy _)
      (inv_mem_fibre (aeval_mem_fibre_two hx hy _) hD_ne)
  have hquot_fib : ∀ i : Fin n, P ∈ fibre L ((sigL i - algebraMap L ML (val i)) / π) (α i) := by
    intro i
    let qi : MvPolynomial (Fin 2) L :=
      r i * MvPolynomial.C (MvPolynomial.aeval ![a0, a1] D) -
      MvPolynomial.C (MvPolynomial.aeval ![a0, a1] (r i)) * D
    have hqi0 : MvPolynomial.aeval ![a0, a1] qi = 0 := by simp [qi, mul_comm]
    obtain ⟨QA, QB, hq_tay, hQA, hQB⟩ := bivariate_taylor qi a0 a1
    have hqi_eq : MvPolynomial.aeval ![xL, yL] qi =
        (MvPolynomial.aeval ![xL, yL] QA + MvPolynomial.aeval ![xL, yL] QB * slopeL) * π := by
      have h1 := congrArg (MvPolynomial.aeval ![xL, yL]) hq_tay
      simp only [hqi0, map_zero, sub_zero, map_add, map_mul, map_sub, aeval_X, aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [h1, hy_eq]; ring
    have hsub_eq : (sigL i - algebraMap L ML (val i)) / π =
        (MvPolynomial.aeval ![xL, yL] QA + MvPolynomial.aeval ![xL, yL] QB * slopeL) /
        (MvPolynomial.aeval ![xL, yL] D * algebraMap L ML (MvPolynomial.aeval ![a0, a1] D)) := by
      have hD_alg_ne : algebraMap L ML (MvPolynomial.aeval ![a0, a1] D) ≠ 0 :=
        (map_ne_zero_iff (algebraMap L ML) (algebraMap L ML).injective).mpr hD_ne
      rw [hsig_eq i]
      dsimp only [val]
      rw [map_div₀, div_sub_div _ _ hD_x_ne hD_alg_ne, div_div, mul_comm _ π, ← div_div]
      have hnum : MvPolynomial.aeval ![xL, yL] (r i) * algebraMap L ML (MvPolynomial.aeval ![a0, a1] D) -
          MvPolynomial.aeval ![xL, yL] D * algebraMap L ML (MvPolynomial.aeval ![a0, a1] (r i)) =
          MvPolynomial.aeval ![xL, yL] qi := by
        simp only [qi, map_sub, map_mul, aeval_C]; ring
      rw [hnum, hqi_eq, mul_div_cancel_right₀ _ hpi_ne]
    rw [hsub_eq, div_eq_mul_inv]
    have hα_eq : α i = (MvPolynomial.aeval ![a0, a1] QA + MvPolynomial.aeval ![a0, a1] QB * slope0) *
        (MvPolynomial.aeval ![a0, a1] D * MvPolynomial.aeval ![a0, a1] D)⁻¹ := by
      rw [hQA, hQB]
      simp only [qi, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        zero_mul, zero_add, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, α, sq, div_eq_mul_inv]
      ring
    rw [hα_eq]
    refine mul_mem_fibre ?_ (inv_mem_fibre ?_ (mul_ne_zero hD_ne hD_ne))
    · have h1 := aeval_mem_fibre_two hx hy QA
      have h2 := mul_mem_fibre (aeval_mem_fibre_two hx hy QB) hslope_fib
      rw [mem_fibre] at h1 h2 ⊢
      rw [map_add, show MvPolynomial.aeval ![xL, yL] QA + MvPolynomial.aeval ![xL, yL] QB * slopeL -
          (algebraMap L ML (MvPolynomial.aeval ![a0, a1] QA) +
            algebraMap L ML (MvPolynomial.aeval ![a0, a1] QB * slope0)) =
          (MvPolynomial.aeval ![xL, yL] QA - algebraMap L ML (MvPolynomial.aeval ![a0, a1] QA)) +
          (MvPolynomial.aeval ![xL, yL] QB * slopeL -
            algebraMap L ML (MvPolynomial.aeval ![a0, a1] QB * slope0)) by ring]
      exact lt_of_le_of_lt (P.1.map_add _ _) (max_lt h1 h2)
    · exact mul_mem_fibre (aeval_mem_fibre_two hx hy D) (by rw [mem_fibre]; simp)
  have hα_ne : ∃ i0 : Fin n, α i0 ≠ 0 := by
    refine ⟨ix, ?_⟩
    have hval_ix : val ix = a0 := by
      have h1 := hsig_fib ix
      rw [hsig_ix] at h1
      exact fibre.unique h1 hx
    have hq_ix := hquot_fib ix
    rw [hsig_ix, hval_ix, div_self hpi_ne] at hq_ix
    have h1_fib : P ∈ fibre L (1 : ML) 1 := by rw [mem_fibre]; simp
    have hα_eq1 : α ix = 1 := fibre.unique hq_ix h1_fib
    rw [hα_eq1]; exact one_ne_zero
  have hsum_zero : ∀ (c' : Fin n → L) (w0 : L),
      2 ≤ P.ord (∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) →
      ∑ i : Fin n, c' i * α i = 0 := by
    intro c' w0 hord2
    have hsum_fib : ∀ (s : Finset (Fin n)) (f : Fin n → ML) (v : Fin n → L),
        (∀ i ∈ s, P ∈ fibre L (f i) (v i)) →
        P ∈ fibre L (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
      intro s f v hf
      induction s using Finset.induction_on with
      | empty => simp [mem_fibre]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
        rw [mem_fibre] at h1 h2 ⊢
        rw [map_add, show f a + ∑ i ∈ s, f i - (algebraMap L ML (v a) + algebraMap L ML (∑ i ∈ s, v i)) =
            (f a - algebraMap L ML (v a)) + ((∑ i ∈ s, f i) - algebraMap L ML (∑ i ∈ s, v i)) by ring]
        exact lt_of_le_of_lt (P.1.map_add _ _) (max_lt h1 h2)
    have hY_fib : P ∈ fibre L (∑ i : Fin n, algebraMap L ML (c' i) * sigL i)
        (∑ i : Fin n, c' i * val i) :=
      hsum_fib Finset.univ _ _ fun i _ =>
        mul_mem_fibre (by rw [mem_fibre]; simp) (hsig_fib i)
    have hY_lt1 : P.1 (∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) < 1 := by
      by_cases h0 : ∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · exact (P.valuation_lt_one_iff h0).mpr (by omega)
    have hw0_eq : ∑ i : Fin n, c' i * val i = w0 :=
      fibre.unique hY_fib (mem_fibre.mpr hY_lt1)
    have hQ_eq : (∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) / π =
        ∑ i : Fin n, algebraMap L ML (c' i) * ((sigL i - algebraMap L ML (val i)) / π) := by
      rw [← hw0_eq, map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← mul_sub, mul_div_assoc]
    have hQ_fib : P ∈ fibre L
        ((∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) / π)
        (∑ i : Fin n, c' i * α i) := by
      rw [hQ_eq]
      exact hsum_fib Finset.univ _ _ fun i _ =>
        mul_mem_fibre (by rw [mem_fibre]; simp) (hquot_fib i)
    have hQ_lt1 : P.1 ((∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) / π) < 1 := by
      by_cases h0 : ∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0 = 0
      · rw [h0, zero_div, map_zero]; exact zero_lt_one
      · refine (P.valuation_lt_one_iff (div_ne_zero h0 hpi_ne)).mpr ?_
        have hord_div : P.ord ((∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) / π) =
            P.ord (∑ i : Fin n, algebraMap L ML (c' i) * sigL i - algebraMap L ML w0) - P.ord π :=
          P.1.ord_div h0 hpi_ne
        omega
    exact fibre.unique hQ_fib (by rw [mem_fibre]; simpa using hQ_lt1)
  exact ⟨α, hα_Ka, hα_ne, hsum_zero c1 y0 hord_y, hsum_zero c2 z0 hord_z⟩

lemma no_ramified_smooth_point (cd : CurveData)
    {a0 a1 : cd.L} (ha_curve : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.l) = 0)
    (hD_ne : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.D) ≠ 0)
    (hsmooth : MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 (fE cd.L cd.l)) ≠ 0 ∨
      MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 (fE cd.L cd.l)) ≠ 0)
    {y0 z0 : cd.L} :
    letI := planeCoord_isPrime cd.fL_irred
    letI : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
      planeFunc_isFunctionField cd cd.fL_irred
    ∀ (P : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l))),
      P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) a0 →
      P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) a1 →
      2 ≤ P.ord (∑ i : Fin cd.n, algebraMap cd.L _ (genC cd (Fin.castAdd cd.n i)) *
        cd.sig cd.L cd.fL_irred i - algebraMap cd.L _ y0) →
      2 ≤ P.ord (∑ i : Fin cd.n, algebraMap cd.L _ (genC cd (Fin.natAdd cd.n i)) *
        cd.sig cd.L cd.fL_irred i - algebraMap cd.L _ z0) → False := by
  classical
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
    planeFunc_isFunctionField cd cd.fL_irred
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ KQ cd.L := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ cd.L q = embedKL cd (algebraMap ℚ KQ q)
    exact ((embedKL cd).commutes q).symm
  intro P hx hy hord_y hord_z
  have hmem_Ka : ∀ (u0 u1 : cd.L) (p : MvPolynomial (Fin 2) ℤ),
      MvPolynomial.aeval ![u0, u1] (MvPolynomial.map (Int.castRingHom cd.L) p) ∈
        IntermediateField.adjoin KQ ({u0, u1} : Set cd.L) := by
    intro u0 u1 p
    induction p using MvPolynomial.induction_on with
    | C z =>
      simp only [MvPolynomial.map_C, aeval_C]
      rw [show (algebraMap cd.L cd.L) ((Int.castRingHom cd.L) z) = algebraMap KQ cd.L (z : KQ) by simp]
      exact IntermediateField.algebraMap_mem _ _
    | add p1 p2 ih1 ih2 => rw [map_add, map_add]; exact add_mem ih1 ih2
    | mul_X p1 i ih =>
      rw [map_mul, map_mul, MvPolynomial.map_X, aeval_X]
      refine mul_mem ih ?_
      fin_cases i
      · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert u0 _)
      · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert_of_mem u0 (Set.mem_singleton u1))
  have hmem_fE : ∀ (u0 u1 : cd.L) (a : AList),
      MvPolynomial.aeval ![u0, u1] (fE cd.L a) ∈ IntermediateField.adjoin KQ ({u0, u1} : Set cd.L) ∧
      MvPolynomial.aeval ![u0, u1] (MvPolynomial.pderiv 0 (fE cd.L a)) ∈ IntermediateField.adjoin KQ ({u0, u1} : Set cd.L) ∧
      MvPolynomial.aeval ![u0, u1] (MvPolynomial.pderiv 1 (fE cd.L a)) ∈ IntermediateField.adjoin KQ ({u0, u1} : Set cd.L) := by
    intro u0 u1 a
    dsimp only [fE]
    refine ⟨hmem_Ka u0 u1 _, ?_, ?_⟩
    · rw [MvPolynomial.pderiv_map]; exact hmem_Ka u0 u1 _
    · rw [MvPolynomial.pderiv_map]; exact hmem_Ka u0 u1 _
  have hG_eval : MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] (fE cd.L cd.l) = 0 :=
    (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
  have htop : cd.L⟮cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred⟯ = ⊤ :=
    planeFunc_adjoin_eq_top cd cd.fL_irred
  rcases hsmooth with hdx | hdy
  · let sw : MvPolynomial (Fin 2) cd.L →ₐ[cd.L] MvPolynomial (Fin 2) cd.L :=
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    have hsw_aeval : ∀ (u0 u1 : cd.L) (p : MvPolynomial (Fin 2) cd.L),
        MvPolynomial.aeval ![u1, u0] (sw p) = MvPolynomial.aeval ![u0, u1] p := fun u0 u1 p => by
      simp only [sw, MvPolynomial.aeval_rename]
      have hcomp : ![u1, u0] ∘ Equiv.swap (0 : Fin 2) 1 = ![u0, u1] := by ext i; fin_cases i <;> rfl
      rw [hcomp]
    have hsw_aevalM : ∀ p : MvPolynomial (Fin 2) cd.L,
        MvPolynomial.aeval ![cd.coordY cd.L cd.fL_irred, cd.coordX cd.L cd.fL_irred] (sw p) =
          MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] p := fun p => by
      simp only [sw, MvPolynomial.aeval_rename]
      have hcomp : ![cd.coordY cd.L cd.fL_irred, cd.coordX cd.L cd.fL_irred] ∘ Equiv.swap (0 : Fin 2) 1 =
          ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] := by ext i; fin_cases i <;> rfl
      rw [hcomp]
    have hsw_pd0 : ∀ p : MvPolynomial (Fin 2) cd.L,
        MvPolynomial.pderiv 0 (sw p) = sw (MvPolynomial.pderiv 1 p) := fun p =>
      MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 p
    have hsw_pd1 : ∀ p : MvPolynomial (Fin 2) cd.L,
        MvPolynomial.pderiv 1 (sw p) = sw (MvPolynomial.pderiv 0 p) := fun p =>
      MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 p
    have hmem_sw : ∀ p ∈ ({sw (fE cd.L cd.l), sw (fE cd.L cd.D)} ∪
          Set.range (fun i => sw (fE cd.L (cd.r i))) : Set (MvPolynomial (Fin 2) cd.L)),
        MvPolynomial.aeval ![a1, a0] p ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) ∧
        MvPolynomial.aeval ![a1, a0] (MvPolynomial.pderiv 0 p) ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) ∧
        MvPolynomial.aeval ![a1, a0] (MvPolynomial.pderiv 1 p) ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) := by
      have hle_pair : IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) ≤
          IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) :=
        IntermediateField.adjoin_le_iff.mpr (by
          intro z hz; rcases hz with rfl | rfl
          · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert_of_mem a1 (Set.mem_singleton z))
          · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert z _))
      intro p hp
      have hsw_a : ∀ a : AList,
          MvPolynomial.aeval ![a1, a0] (sw (fE cd.L a)) ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) ∧
          MvPolynomial.aeval ![a1, a0] (MvPolynomial.pderiv 0 (sw (fE cd.L a))) ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) ∧
          MvPolynomial.aeval ![a1, a0] (MvPolynomial.pderiv 1 (sw (fE cd.L a))) ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) := by
        intro a
        rw [hsw_aeval, hsw_pd0, hsw_pd1, hsw_aeval, hsw_aeval]
        have h := hmem_fE a0 a1 a
        exact ⟨hle_pair h.1, hle_pair h.2.2, hle_pair h.2.1⟩
      rcases hp with (rfl | rfl) | ⟨i, rfl⟩
      · exact hsw_a cd.l
      · exact hsw_a cd.D
      · exact hsw_a (cd.r i)
    obtain ⟨α, hα_Ka', hα_ne, h1, h2⟩ :=
      ramified_smooth_dy_aux (K := KQ) (G := sw (fE cd.L cd.l)) (D := sw (fE cd.L cd.D))
        (r := fun i => sw (fE cd.L (cd.r i)))
        (by rw [hsw_aevalM]; exact hG_eval) (by rwa [Set.pair_comm])
        (by rw [hsw_aeval]; exact ha_curve) (by rw [hsw_aeval]; exact hD_ne)
        (by rw [hsw_pd1, hsw_aeval]; exact hdx) hmem_sw
        (fun i => by rw [hsw_aevalM, hsw_aevalM]; rfl)
        (cd.sig_iy cd.L cd.fL_irred) hy hx hord_y hord_z
    have hα_Ka : ∀ i : Fin cd.n, α i ∈ IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) := fun i =>
      (IntermediateField.adjoin_le_iff.mpr (by
        intro z hz; rcases hz with rfl | rfl
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert_of_mem a0 (Set.mem_singleton z))
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert z _)) :
        IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) ≤
          IntermediateField.adjoin KQ ({a0, a1} : Set cd.L)) (hα_Ka' i)
    exact no_double_linear_relation_on_curve cd ha_curve hα_Ka hα_ne h1 h2
  · have hmem_all : ∀ p ∈ ({fE cd.L cd.l, fE cd.L cd.D} ∪
          Set.range (fun i => fE cd.L (cd.r i)) : Set (MvPolynomial (Fin 2) cd.L)),
        MvPolynomial.aeval ![a0, a1] p ∈ IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) ∧
        MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 p) ∈ IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) ∧
        MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 p) ∈ IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) := by
      intro p hp
      rcases hp with (rfl | rfl) | ⟨i, rfl⟩
      · exact hmem_fE a0 a1 cd.l
      · exact hmem_fE a0 a1 cd.D
      · exact hmem_fE a0 a1 (cd.r i)
    obtain ⟨α, hα_Ka, hα_ne, h1, h2⟩ :=
      ramified_smooth_dy_aux (K := KQ) (G := fE cd.L cd.l) (D := fE cd.L cd.D)
        (r := fun i => fE cd.L (cd.r i))
        hG_eval htop ha_curve hD_ne hdy hmem_all
        (fun _ => rfl) (cd.sig_ix cd.L cd.fL_irred) hx hy hord_y hord_z
    exact no_double_linear_relation_on_curve cd ha_curve hα_Ka hα_ne h1 h2

-- Part 2: Embedding MK -> ML and abstract place restriction

def embedFuncKL (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    PlaneFunc KQ (fE KQ cd.l) →+* PlaneFunc cd.L (fE cd.L cd.l) := by
  letI := planeCoord_isPrime cd.hl_absq
  letI := planeCoord_isPrime cd.fL_irred
  letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  have hmap_fE : MvPolynomial.map (embedKL cd).toRingHom (fE KQ cd.l) = fE cd.L cd.l := by
    simp only [fE, MvPolynomial.map_map]
    rw [show (embedKL cd).toRingHom.comp (Int.castRingHom KQ) = Int.castRingHom cd.L from
      Subsingleton.elim _ _]
  exact (planeFuncMapEq cd.hl_absq cd.fL_irred hmap_fE).toRingHom

lemma embedFuncKL_injective (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    Function.Injective (embedFuncKL cd) := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  exact (embedFuncKL cd).injective

lemma embedFuncKL_algebraMap (cd : CurveData) (c : KQ) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    embedFuncKL cd (algebraMap KQ (PlaneFunc KQ (fE KQ cd.l)) c) =
      algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l)) (embedKL cd c) := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  have hmap_fE : MvPolynomial.map (embedKL cd).toRingHom (fE KQ cd.l) = fE cd.L cd.l := by
    simp only [fE, MvPolynomial.map_map]
    rw [show (embedKL cd).toRingHom.comp (Int.castRingHom KQ) = Int.castRingHom cd.L from
      Subsingleton.elim _ _]
  exact (planeFuncMapEq cd.hl_absq cd.fL_irred hmap_fE).commutes c

lemma embedFuncKL_sig (cd : CurveData) (i : Fin cd.n) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    embedFuncKL cd (cd.sig KQ cd.hl_absq i) = cd.sig cd.L cd.fL_irred i := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  exact cd.planeFuncMapEq_sig cd.hl_absq cd.fL_irred i

lemma embedFuncKL_coordX (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    embedFuncKL cd (cd.coordX KQ cd.hl_absq) = cd.coordX cd.L cd.fL_irred := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  rw [← cd.sig_ix KQ cd.hl_absq, ← cd.sig_ix cd.L cd.fL_irred]
  exact embedFuncKL_sig cd cd.ix

lemma embedFuncKL_coordY (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    embedFuncKL cd (cd.coordY KQ cd.hl_absq) = cd.coordY cd.L cd.fL_irred := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  rw [← cd.sig_iy KQ cd.hl_absq, ← cd.sig_iy cd.L cd.fL_irred]
  exact embedFuncKL_sig cd cd.iy

private lemma place_restrict_aux {K L MK ML : Type*}
    [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra K L]
    [Field MK] [Algebra K MK] [IsFunctionField K MK]
    [Field ML] [Algebra L ML] [IsFunctionField L ML]
    (φ : MK →+* ML) (hφ_alg : ∀ c : K, φ (algebraMap K MK c) = algebraMap L ML (algebraMap K L c))
    {xK yK : MK} (hxy_not_alg : ¬ (IsAlgebraic K xK ∧ IsAlgebraic K yK))
    (htopL : L⟮φ xK, φ yK⟯ = ⊤)
    {a0 a1 : K} {P : Place L ML}
    (hx : P ∈ fibre L (φ xK) (algebraMap K L a0))
    (hy : P ∈ fibre L (φ yK) (algebraMap K L a1)) :
    ∃ P0 : Place K MK,
      P0.ring = P.ring.comap φ ∧
      (∀ f : MK, P0.1 f ≤ 1 → P.1 (φ f) ≤ 1 ∧ P.value (φ f) = algebraMap K L (P0.value f)) ∧
      P.ord (φ P0.uniformizer) = 1 ∧
      (∀ Q : Place L ML, P0.ring = Q.ring.comap φ → Q = P) := by
  classical
  let V : ValuationSubring MK := P.ring.comap φ
  have hV_over : V.IsOver K := fun c => by
    change φ (algebraMap K MK c) ∈ P.ring
    rw [hφ_alg]
    exact P.algebraMap_mem_ring (algebraMap K L c)
  have hV_ne_top : V ≠ ⊤ := by
    intro htopV
    have hx_sub : xK - algebraMap K MK a0 ≠ 0 ∨ yK - algebraMap K MK a1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hxy_not_alg ⟨(sub_eq_zero.mp hboth.1) ▸ isAlgebraic_algebraMap a0,
        (sub_eq_zero.mp hboth.2) ▸ isAlgebraic_algebraMap a1⟩
    rcases hx_sub with hne | hne
    · have hinv : (xK - algebraMap K MK a0)⁻¹ ∈ V := by rw [htopV]; trivial
      have hinvP : P.1 (φ xK - algebraMap L ML (algebraMap K L a0))⁻¹ ≤ 1 := by
        have h1 : P.1 (φ (xK - algebraMap K MK a0)⁻¹) ≤ 1 := hinv
        simpa [map_inv₀, map_sub, hφ_alg] using h1
      have hlt : P.1 (φ xK - algebraMap L ML (algebraMap K L a0)) < 1 := mem_fibre.mp hx
      have hneL : φ xK - algebraMap L ML (algebraMap K L a0) ≠ 0 := by
        intro h0; apply hne; apply φ.injective
        simpa [map_sub, hφ_alg] using h0
      rw [map_inv₀] at hinvP
      have hmul := mul_le_mul_of_nonneg_left hinvP (bot_le : (0 : ℤᵐ⁰) ≤ P.1 (φ xK - algebraMap L ML (algebraMap K L a0)))
      rw [mul_inv_cancel₀ (P.1.ne_zero_iff.mpr hneL), mul_one] at hmul
      exact not_lt_of_ge hmul hlt
    · have hinv : (yK - algebraMap K MK a1)⁻¹ ∈ V := by rw [htopV]; trivial
      have hinvP : P.1 (φ yK - algebraMap L ML (algebraMap K L a1))⁻¹ ≤ 1 := by
        have h1 : P.1 (φ (yK - algebraMap K MK a1)⁻¹) ≤ 1 := hinv
        simpa [map_inv₀, map_sub, hφ_alg] using h1
      have hlt : P.1 (φ yK - algebraMap L ML (algebraMap K L a1)) < 1 := mem_fibre.mp hy
      have hneL : φ yK - algebraMap L ML (algebraMap K L a1) ≠ 0 := by
        intro h0; apply hne; apply φ.injective
        simpa [map_sub, hφ_alg] using h0
      rw [map_inv₀] at hinvP
      have hmul := mul_le_mul_of_nonneg_left hinvP (bot_le : (0 : ℤᵐ⁰) ≤ P.1 (φ yK - algebraMap L ML (algebraMap K L a1)))
      rw [mul_inv_cancel₀ (P.1.ne_zero_iff.mpr hneL), mul_one] at hmul
      exact not_lt_of_ge hmul hlt
  obtain ⟨P0, hP0⟩ := (eq_top_or_exists_ring_eq V hV_over).resolve_left hV_ne_top
  have hval_agree : ∀ (Q : Place L ML), P0.ring = Q.ring.comap φ →
      ∀ f : MK, P0.1 f ≤ 1 →
        Q.1 (φ f) ≤ 1 ∧ Q.value (φ f) = algebraMap K L (P0.value f) := by
    intro Q hQ f hf
    have hmem : φ f ∈ Q.ring := by
      have h1 : f ∈ Q.ring.comap φ := hQ ▸ (show f ∈ P0.ring from hf)
      exact h1
    refine ⟨hmem, ?_⟩
    have hf_sub : P0.1 (f - algebraMap K MK (P0.value f)) < 1 :=
      mem_fibre.mp ((Place.mem_fibre_iff P0).mpr ⟨hf, rfl⟩)
    have hQ_sub : Q.1 (φ f - algebraMap L ML (algebraMap K L (P0.value f))) < 1 := by
      by_cases h0 : f - algebraMap K MK (P0.value f) = 0
      · have h0' : φ f - algebraMap L ML (algebraMap K L (P0.value f)) = 0 := by
          have := congrArg φ h0; simpa [map_sub, hφ_alg] using this
        rw [h0', map_zero]; exact zero_lt_one
      · have hinv_not : (f - algebraMap K MK (P0.value f))⁻¹ ∉ P0.ring := by
          intro hmem_inv
          have hinv_le : P0.1 (f - algebraMap K MK (P0.value f))⁻¹ ≤ 1 := hmem_inv
          rw [map_inv₀] at hinv_le
          have hmul := mul_le_mul_of_nonneg_left hinv_le (bot_le : (0 : ℤᵐ⁰) ≤ P0.1 (f - algebraMap K MK (P0.value f)))
          rw [mul_inv_cancel₀ (P0.1.ne_zero_iff.mpr h0), mul_one] at hmul
          exact not_lt_of_ge hmul hf_sub
        rw [hQ] at hinv_not
        have hlt_le : Q.1 (φ f - algebraMap L ML (algebraMap K L (P0.value f))) ≤ 1 := by
          rw [sub_eq_add_neg]
          exact le_trans (Q.1.map_add _ _) (max_le hmem (by rw [Q.1.map_neg]; exact Q.algebraMap_mem_ring _))
        refine lt_of_le_of_ne hlt_le fun heq1 => hinv_not ?_
        change Q.1 (φ (f - algebraMap K MK (P0.value f))⁻¹) ≤ 1
        rw [map_inv₀, map_sub, hφ_alg, map_inv₀, heq1, inv_one]
    exact ((Place.mem_fibre_iff Q).mp (mem_fibre.mpr hQ_sub)).2
  let L_P0 : Submodule L ML := Submodule.span L (φ '' (P0.ring : Set MK))
  let u0 : MK := P0.uniformizer
  have hu0_ord : P0.ord u0 = 1 := P0.ord_uniformizer
  have hu0_ne : u0 ≠ 0 := P0.ne_zero_of_valuation_eq P0.valuation_uniformizer
  have hφu0_ne : φ u0 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hu0_ne
  have hφu0_lt1 : P.1 (φ u0) < 1 := by
    have h1 := hval_agree P hP0 u0 (P0.valuation_le_one_iff.mpr (by omega))
    have hval0 : P0.value u0 = 0 := by
      have hm : P0 ∈ fibre K u0 0 := by
        rw [mem_fibre]; simpa using (P0.valuation_lt_one_iff hu0_ne).mpr (by omega)
      exact ((Place.mem_fibre_iff P0).mp hm).2
    rw [hval0, map_zero] at h1
    have h2 : P ∈ fibre L (φ u0) 0 := (Place.mem_fibre_iff P).mpr ⟨h1.1, by simpa using h1.2⟩
    simpa [mem_fibre] using h2
  have hφu0_ord_pos : 0 < P.ord (φ u0) := (P.valuation_lt_one_iff hφu0_ne).mp hφu0_lt1
  have hLP0_le : ∀ (Q : Place L ML), P0.ring = Q.ring.comap φ → ∀ h ∈ L_P0, Q.1 h ≤ 1 := by
    intro Q hQ h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨f, hf, rfl⟩; exact (hval_agree Q hQ f hf).1
    · simp
    · intro a b _ _ ha hb; exact le_trans (Q.1.map_add a b) (max_le ha hb)
    · intro c a _ ha
      rw [Algebra.smul_def, map_mul]
      exact mul_le_one' (Q.algebraMap_mem_ring c) ha
  have hLP0_decomp : ∀ h ∈ L_P0,
      (P.1 h < 1 → h / φ u0 ∈ L_P0) ∧
      (P.1 h = 1 → ∀ Q : Place L ML, P0.ring = Q.ring.comap φ → Q.1 h = 1) := by
    intro h hh
    have hh_orig : h ∈ L_P0 := hh
    rw [Submodule.mem_span_image_iff_exists_fun] at hh
    rcases hh with ⟨s, hs_sub, c, hc_eq⟩
    let Vc : Submodule K L := Submodule.span K (Set.range c)
    haveI : FiniteDimensional K Vc :=
      FiniteDimensional.span_of_finite K (Set.finite_range c)
    let b := Module.finBasis K Vc
    let d := Module.finrank K Vc
    let a : s → Fin d → K := fun f j => b.repr ⟨c f, Submodule.subset_span ⟨f, rfl⟩⟩ j
    have hc_repr : ∀ f : s, c f = ∑ j : Fin d, algebraMap K L (a f j) * (b j).1 := by
      intro f
      have h1 := b.sum_repr ⟨c f, Submodule.subset_span ⟨f, rfl⟩⟩
      have h2 := congrArg (Vc.subtype : Vc →ₗ[K] L) h1
      rw [map_sum] at h2
      change Vc.subtype ⟨c f, Submodule.subset_span ⟨f, rfl⟩⟩ = _
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (a f j) • (b j).1 = algebraMap K L (a f j) * (b j).1
      rw [Algebra.smul_def]
    let g : Fin d → MK := fun j => ∑ f : s, algebraMap K MK (a f j) * f.1
    have hg_ring : ∀ j : Fin d, g j ∈ P0.ring := fun j =>
      P0.ring.toSubring.sum_mem fun f _ => P0.ring.toSubring.mul_mem (P0.algebraMap_mem_ring _) (hs_sub f.2)
    have hh_eq : h = ∑ j : Fin d, (b j).1 • φ (g j) := by
      rw [← hc_eq]
      calc ∑ f : s, c f • φ f.1
          = ∑ f : s, (∑ j : Fin d, algebraMap K L (a f j) * (b j).1) • φ f.1 :=
              Finset.sum_congr rfl fun f _ => by rw [hc_repr f]
        _ = ∑ f : s, ∑ j : Fin d, (b j).1 • (algebraMap L ML (algebraMap K L (a f j)) * φ f.1) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Algebra.smul_def, map_mul]; ring
        _ = ∑ j : Fin d, ∑ f : s, (b j).1 • (algebraMap L ML (algebraMap K L (a f j)) * φ f.1) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, (b j).1 • φ (g j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.smul_sum]
              congr 1
              simp only [g, map_sum, map_mul, hφ_alg]
    have hQ_val : ∀ (Q : Place L ML), P0.ring = Q.ring.comap φ →
        Q.value h = ∑ j : Fin d, (b j).1 * algebraMap K L (P0.value (g j)) := by
      intro Q hQ
      have hstep : ∀ t : Finset (Fin d),
          Q ∈ fibre L (∑ j ∈ t, (b j).1 • φ (g j))
            (∑ j ∈ t, (b j).1 * algebraMap K L (P0.value (g j))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [mem_fibre]
        | insert j t hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          have h1 : Q ∈ fibre L ((b j).1 • φ (g j)) ((b j).1 * algebraMap K L (P0.value (g j))) := by
            rw [Algebra.smul_def]
            exact mul_mem_fibre (by rw [mem_fibre]; simp)
              ((Place.mem_fibre_iff Q).mpr (hval_agree Q hQ (g j) (hg_ring j)))
          rw [mem_fibre] at h1 ih ⊢
          rw [map_add, show (b j).1 • φ (g j) + ∑ x ∈ t, (b x).1 • φ (g x) -
              (algebraMap L ML ((b j).1 * algebraMap K L (P0.value (g j))) +
                algebraMap L ML (∑ x ∈ t, (b x).1 * algebraMap K L (P0.value (g x)))) =
              ((b j).1 • φ (g j) - algebraMap L ML ((b j).1 * algebraMap K L (P0.value (g j)))) +
              ((∑ x ∈ t, (b x).1 • φ (g x)) -
                algebraMap L ML (∑ x ∈ t, (b x).1 * algebraMap K L (P0.value (g x)))) by ring]
          exact lt_of_le_of_lt (Q.1.map_add _ _) (max_lt h1 ih)
      have hmem := hstep Finset.univ
      rw [← hh_eq] at hmem
      exact ((Place.mem_fibre_iff Q).mp hmem).2
    constructor
    · intro hlt
      have hval0 : P.value h = 0 := by
        have hm : P ∈ fibre L h 0 := by rw [mem_fibre]; simpa using hlt
        exact ((Place.mem_fibre_iff P).mp hm).2
      rw [hQ_val P hP0] at hval0
      have hlin : ∑ j : Fin d, P0.value (g j) • (b j : Vc) = 0 := by
        apply Subtype.ext
        change Vc.subtype (∑ j : Fin d, P0.value (g j) • b j) = 0
        rw [map_sum, ← hval0]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (P0.value (g j)) • (b j).1 = (b j).1 * algebraMap K L (P0.value (g j))
        rw [Algebra.smul_def]; ring
      have hall0 : ∀ j : Fin d, P0.value (g j) = 0 := fun j =>
        (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j => P0.value (g j)) hlin j
      have hdiv_ring : ∀ j : Fin d, g j / u0 ∈ P0.ring := by
        intro j
        by_cases hj0 : g j = 0
        · rw [hj0, zero_div]; exact P0.ring.zero_mem
        · have hlt_j : P0.1 (g j) < 1 := by
            have hm : P0 ∈ fibre K (g j) 0 := (Place.mem_fibre_iff P0).mpr ⟨hg_ring j, hall0 j⟩
            simpa [mem_fibre] using hm
          have hord_j : 0 < P0.ord (g j) := (P0.valuation_lt_one_iff hj0).mp hlt_j
          have hord_div : 0 ≤ P0.ord (g j / u0) := by
            change 0 ≤ P0.1.ord (g j / u0)
            rw [P0.1.ord_div hj0 hu0_ne]
            have h1 : 0 < P0.1.ord (g j) := hord_j
            have h2 : P0.1.ord u0 = 1 := P0.ord_uniformizer
            omega
          exact P0.valuation_le_one_iff.mpr hord_div
      have hdiv_eq : h / φ u0 = ∑ j : Fin d, (b j).1 • φ (g j / u0) := by
        rw [hh_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_div₀, smul_div_assoc]
      rw [hdiv_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g j / u0, hdiv_ring j, rfl⟩)
    · intro h1 Q hQ
      have hPval_ne : P.value h ≠ 0 := by
        intro h0
        have hm : P ∈ fibre L h 0 := (Place.mem_fibre_iff P).mpr ⟨le_of_eq h1, h0⟩
        exact ne_of_lt (by simpa [mem_fibre] using hm) h1
      have hQval_ne : Q.value h ≠ 0 := by
        rw [hQ_val Q hQ, ← hQ_val P hP0]; exact hPval_ne
      refine le_antisymm (hLP0_le Q hQ h hh_orig) (le_of_not_gt fun hlt => hQval_ne ?_)
      have hm : Q ∈ fibre L h 0 := by rw [mem_fibre]; simpa using hlt
      exact ((Place.mem_fibre_iff Q).mp hm).2
  have hfactor : ∀ (n : ℕ) (h : ML), h ∈ L_P0 → h ≠ 0 → P.ord h = n →
      ∃ u ∈ L_P0, P.1 u = 1 ∧ ∃ k : ℕ, h = u * (φ u0) ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h hh hhne hord
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨h, hh, (P.1.ord_eq_zero_iff hhne).mp hord, 0, by simp⟩
      · have hlt1 : P.1 h < 1 := (P.valuation_lt_one_iff hhne).mpr (by omega)
        have hdiv : h / φ u0 ∈ L_P0 := (hLP0_decomp h hh).1 hlt1
        have hdiv_ne : h / φ u0 ≠ 0 := div_ne_zero hhne hφu0_ne
        have hdiv_ord : P.ord (h / φ u0) = P.ord h - P.ord (φ u0) := P.1.ord_div hhne hφu0_ne
        have hdiv_nonneg : 0 ≤ P.ord (h / φ u0) := P.valuation_le_one_iff.mp (hLP0_le P hP0 _ hdiv)
        set m : ℕ := (P.ord (h / φ u0)).toNat
        have hm_eq : P.ord (h / φ u0) = m := by omega
        have hm_lt : m < n := by omega
        obtain ⟨u, hu, hu1, k, hk⟩ := ih m hm_lt (h / φ u0) hdiv hdiv_ne hm_eq
        refine ⟨u, hu, hu1, k + 1, ?_⟩
        rw [pow_succ, ← mul_assoc, ← hk, div_mul_cancel₀ _ hφu0_ne]
  have hadj_le : ∀ w ∈ Algebra.adjoin L ({φ xK, φ yK} : Set ML), w ∈ L_P0 := by
    intro w hw
    have hw' : w ∈ (Algebra.adjoin L ({φ xK, φ yK} : Set ML) : Set ML) := hw
    rw [adjoin_pair_eq_range_aeval] at hw'
    rcases hw' with ⟨p, rfl⟩
    clear hw
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, show algebraMap L ML c = c • φ 1 by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, P0.ring.one_mem, rfl⟩)
    | add p1 p2 ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | mul_X p1 i ih =>
      rw [map_mul, aeval_X]
      have hmul_mem : ∀ z ∈ L_P0, ∀ f ∈ P0.ring, z * φ f ∈ L_P0 := by
        intro z hz f hf
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨g, hg, rfl⟩
          rw [← map_mul]; exact Submodule.subset_span ⟨g * f, P0.ring.toSubring.mul_mem hg hf, rfl⟩
        · simp
        · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]; exact Submodule.smul_mem _ c ha
      fin_cases i
      · exact hmul_mem _ ih xK (by change xK ∈ P0.ring; rw [hP0]; exact fibre.valuation_le_one hx)
      · exact hmul_mem _ ih yK (by change yK ∈ P0.ring; rw [hP0]; exact fibre.valuation_le_one hy)
  refine ⟨P0, hP0, hval_agree P hP0, ?_, ?_⟩
  · obtain ⟨f, hfB, g, hgB, hgne, hfg⟩ := exists_div_of_adjoin_eq_top htopL P.uniformizer
    have hfne : f ≠ 0 := by
      intro h0; have := P.ne_zero_of_valuation_eq P.valuation_uniformizer
      rw [hfg, h0, zero_div] at this; exact this rfl
    have hfL : f ∈ L_P0 := hadj_le f hfB
    have hgL : g ∈ L_P0 := hadj_le g hgB
    have hf_nonneg : 0 ≤ P.ord f := P.valuation_le_one_iff.mp (hLP0_le P hP0 f hfL)
    have hg_nonneg : 0 ≤ P.ord g := P.valuation_le_one_iff.mp (hLP0_le P hP0 g hgL)
    obtain ⟨u, _, hu1, j, hj⟩ := hfactor (P.ord f).toNat f hfL hfne (by omega)
    obtain ⟨v, _, hv1, k, hk⟩ := hfactor (P.ord g).toNat g hgL hgne (by omega)
    have hu_ne' : u ≠ 0 := P.ne_zero_of_valuation_eq hu1
    have hv_ne' : v ≠ 0 := P.ne_zero_of_valuation_eq hv1
    have hord_f : P.ord f = (j : ℤ) * P.ord (φ u0) := by
      rw [hj]; change P.1.ord (u * φ u0 ^ j) = _
      rw [P.1.ord_mul hu_ne' (pow_ne_zero j hφu0_ne), P.1.ord_pow (φ u0) j,
        (P.1.ord_eq_zero_iff hu_ne').mpr hu1, zero_add]
    have hord_g : P.ord g = (k : ℤ) * P.ord (φ u0) := by
      rw [hk]; change P.1.ord (v * φ u0 ^ k) = _
      rw [P.1.ord_mul hv_ne' (pow_ne_zero k hφu0_ne), P.1.ord_pow (φ u0) k,
        (P.1.ord_eq_zero_iff hv_ne').mpr hv1, zero_add]
    have h1 : (1 : ℤ) = ((j : ℤ) - k) * P.ord (φ u0) := by
      have hord_u := P.ord_uniformizer
      rw [hfg] at hord_u
      change P.1.ord (f / g) = 1 at hord_u
      rw [P.1.ord_div hfne hgne] at hord_u
      have hord_f' : P.1.ord f = (j : ℤ) * P.1.ord (φ u0) := hord_f
      have hord_g' : P.1.ord g = (k : ℤ) * P.1.ord (φ u0) := hord_g
      nlinarith
    have hjk_pos : 0 < (j : ℤ) - k := by nlinarith
    nlinarith
  · intro Q hQ
    refine (Curve.Place.eq_of_ring_le (P := P) (Q := Q) fun w hw => ?_).symm
    by_cases hw0 : w = 0
    · rw [hw0]; exact Q.ring.zero_mem
    · obtain ⟨f, hfB, g, hgB, hgne, rfl⟩ := exists_div_of_adjoin_eq_top htopL w
      have hfne : f ≠ 0 := fun h0 => hw0 (by rw [h0, zero_div])
      have hfL : f ∈ L_P0 := hadj_le f hfB
      have hgL : g ∈ L_P0 := hadj_le g hgB
      have hf_nonneg : 0 ≤ P.ord f := P.valuation_le_one_iff.mp (hLP0_le P hP0 f hfL)
      have hg_nonneg : 0 ≤ P.ord g := P.valuation_le_one_iff.mp (hLP0_le P hP0 g hgL)
      obtain ⟨u, huL, hu1, j, hj⟩ := hfactor (P.ord f).toNat f hfL hfne (by omega)
      obtain ⟨v, hvL, hv1, k, hk⟩ := hfactor (P.ord g).toNat g hgL hgne (by omega)
      have hu_ne' : u ≠ 0 := P.ne_zero_of_valuation_eq hu1
      have hv_ne' : v ≠ 0 := P.ne_zero_of_valuation_eq hv1
      have hw_nonneg : 0 ≤ P.ord (f / g) := P.valuation_le_one_iff.mp hw
      have hord_f : P.ord f = (j : ℤ) * P.ord (φ u0) := by
        rw [hj]; change P.1.ord (u * φ u0 ^ j) = _
        rw [P.1.ord_mul hu_ne' (pow_ne_zero j hφu0_ne), P.1.ord_pow (φ u0) j,
          (P.1.ord_eq_zero_iff hu_ne').mpr hu1, zero_add]
      have hord_g : P.ord g = (k : ℤ) * P.ord (φ u0) := by
        rw [hk]; change P.1.ord (v * φ u0 ^ k) = _
        rw [P.1.ord_mul hv_ne' (pow_ne_zero k hφu0_ne), P.1.ord_pow (φ u0) k,
          (P.1.ord_eq_zero_iff hv_ne').mpr hv1, zero_add]
      have hord_div : P.ord (f / g) = P.ord f - P.ord g := P.1.ord_div hfne hgne
      have hkj : k ≤ j := by
        have h1 : 0 ≤ ((j : ℤ) - k) * P.ord (φ u0) := by linarith
        have h2 : (0 : ℤ) ≤ (j : ℤ) - k := by nlinarith
        omega
      have hfg_eq : f / g = u / v * (φ u0) ^ (j - k) := by
        calc f / g = (u * φ u0 ^ j) / (v * φ u0 ^ k) := by rw [hj, hk]
          _ = (u * φ u0 ^ (k + (j - k))) / (v * φ u0 ^ k) := by rw [Nat.add_sub_of_le hkj]
          _ = (u * (φ u0 ^ k * φ u0 ^ (j - k))) / (v * φ u0 ^ k) := by rw [pow_add]
          _ = u / v * (φ u0) ^ (j - k) := by
              have hpk : φ u0 ^ k ≠ 0 := pow_ne_zero k hφu0_ne
              field_simp [hv_ne', hpk]
      rw [hfg_eq]
      change Q.1 (u / v * (φ u0) ^ (j - k)) ≤ 1
      have hQv1 : Q.1 v = 1 := (hLP0_decomp v hvL).2 hv1 Q hQ
      have hQu1 : Q.1 u ≤ 1 := hLP0_le Q hQ u huL
      have hQφu0 : Q.1 (φ u0) ≤ 1 := (hval_agree Q hQ u0 (P0.valuation_le_one_iff.mpr (by omega))).1
      rw [map_mul, map_div₀, map_pow, hQv1, div_one]
      exact mul_le_one' hQu1 (pow_le_one' hQφu0 (j - k))

lemma place_restrict_K (cd : CurveData) {a0 a1 : KQ} :
    letI := planeCoord_isPrime cd.hl_absq
    letI : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    letI : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
      planeFunc_isFunctionField cd cd.fL_irred
    ∀ (P : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l))),
      P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) (embedKL cd a0) →
      P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) (embedKL cd a1) →
      ∃ P0 : Place KQ (PlaneFunc KQ (fE KQ cd.l)),
        P0.ring = P.ring.comap (embedFuncKL cd) ∧
        (∀ f : PlaneFunc KQ (fE KQ cd.l), P0.1 f ≤ 1 →
          P.1 (embedFuncKL cd f) ≤ 1 ∧ P.value (embedFuncKL cd f) = embedKL cd (P0.value f)) ∧
        P.ord (embedFuncKL cd P0.uniformizer) = 1 ∧
        (∀ Q : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l)),
          P0.ring = Q.ring.comap (embedFuncKL cd) → Q = P) := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
    planeFunc_isFunctionField cd cd.fL_irred
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  intro P hx hy
  have htopL : cd.L⟮embedFuncKL cd (cd.coordX KQ cd.hl_absq),
      embedFuncKL cd (cd.coordY KQ cd.hl_absq)⟯ = ⊤ := by
    rw [embedFuncKL_coordX, embedFuncKL_coordY]
    exact planeFunc_adjoin_eq_top cd cd.fL_irred
  exact place_restrict_aux (embedFuncKL cd) (embedFuncKL_algebraMap cd)
    cd.coordXY_not_both_alg htopL
    (by rwa [embedFuncKL_coordX]) (by rwa [embedFuncKL_coordY])

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch
