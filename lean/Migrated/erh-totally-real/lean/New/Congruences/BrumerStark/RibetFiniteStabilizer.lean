import New.Congruences.BrumerStark.RibetOrdinaryBasis
import New.Congruences.BrumerStark.RibetHenselRoots

/-! # Finite-index line stabilizers at Eisenstein congruences

In an irreducible two-dimensional representation, a finite orbit of lines with
a regular element in its common stabilizer consists of two lines. Outside the
stabilizer the trace vanishes. We prove the trace assertion in an arbitrary basis
whose first column spans the line. The two traces at t and tg then identify the
residual characters on every g in the stabilizer. -/

namespace ERH.DKRibet

open Matrix Submodule IsLocalRing

variable {K G : Type*} [Field K] [Group G] (ρ : G →* GL (Fin 2) K) (M : GL (Fin 2) K)

private theorem lowerLeft_of_stabilizes {K G : Type*} [Field K] [Group G] (ρ : G →* GL (Fin 2) K)
    {τ : G} (M : GL (Fin 2) K) (hτ : τ ∈ ordinaryLineStabilizer ρ (K ∙ M.val.col 0)) :
    (M⁻¹ * ρ τ * M).val 1 0 = 0 := by
  obtain ⟨r, hr⟩ := mem_span_singleton.1 ((hτ (M.val.col 0)).2 (mem_span_singleton_self _))
  have h : (M⁻¹ * ρ τ * M).val.col 0 = r • (1 : Matrix (Fin 2) (Fin 2) K).col 0 := by
    calc
      _ = (M⁻¹).val *ᵥ ((ρ τ).val *ᵥ M.val.col 0) := by
        rw [Units.val_mul, Units.val_mul, Matrix.col_mul_eq_mulVec_col, ← Matrix.mulVec_mulVec]
      _ = r • (M⁻¹ * M).val.col 0 := by
        rw [← hr, Matrix.mulVec_smul, Units.val_mul, Matrix.col_mul_eq_mulVec_col]
      _ = _ := by rw [inv_mul_cancel]; rfl
  simpa [Matrix.col, Matrix.one_apply] using congrFun h 1

private theorem stabilizes_of_lowerLeft {g : G} (h : (M⁻¹ * ρ g * M).val 1 0 = 0) :
    g ∈ ordinaryLineStabilizer ρ (K ∙ M.val.col 0) := by
  let T := M⁻¹ * ρ g * M
  have hn : T.val 0 0 ≠ 0 := by
    intro hz
    apply (GeneralLinearGroup.det T).ne_zero
    change T.val.det = 0
    rw [Matrix.det_fin_two, hz, h]
    ring
  apply stable_eigenline ρ g _ (Units.mk0 _ hn)
  have hm : ρ g * M = M * T := by simp [T, mul_assoc]
  change (ρ g).val *ᵥ M.val.col 0 = T.val 0 0 • M.val.col 0
  rw [← Matrix.col_mul_eq_mulVec_col, ← Units.val_mul, hm, Units.val_mul]
  change T.val 1 0 = 0 at h
  ext i
  simp [Matrix.col, Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]

private theorem trace_zero_of_triangular_conjugates (S T : GL (Fin 2) K)
    (regular : S.val.trace ^ 2 ≠ 4 * S.val.det) (hS : S.val 1 0 = 0)
    (outside : T.val 1 0 ≠ 0) (hfor : (T * S * T⁻¹).val 1 0 = 0)
    (hback : (T⁻¹ * S * T).val 1 0 = 0) : T.val.trace = 0 := by
  have gap : S.val 0 0 - S.val 1 1 ≠ 0 := by
    intro hz
    apply regular
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, hS, sub_eq_zero.mp hz]
    ring
  have clear : (GeneralLinearGroup.det T : K) • T⁻¹.val = T.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, smul_smul]
    change (T.val.det * Ring.inverse T.val.det) • _ = _
    rw [Ring.mul_inverse_cancel T.val.det (show IsUnit T.val.det from (GeneralLinearGroup.det T).isUnit), one_smul]
  have front : ((T.val * S.val) * T.val.adjugate) 1 0 = 0 := by
    rw [← clear, Matrix.mul_smul]
    change (GeneralLinearGroup.det T : K) * (T*S*T⁻¹).val 1 0 = 0
    rw [hfor, mul_zero]
  have back : ((T.val.adjugate * S.val) * T.val) 1 0 = 0 := by
    rw [← clear, Matrix.smul_mul, Matrix.smul_mul]
    change (GeneralLinearGroup.det T : K) * (T⁻¹*S*T).val 1 0 = 0
    rw [hback, mul_zero]
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hS,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply] at front back
  rw [Matrix.trace_fin_two]
  apply (mul_eq_zero.mp (show T.val 1 0 * (S.val 0 0 - S.val 1 1) *
      (T.val 0 0 + T.val 1 1) = 0 by linear_combination front - back)).resolve_left
    (mul_ne_zero outside gap)

/-- A regular element in the normal core of the line stabilizer forces zero trace
on its complement. This works for any subgroup index and over any field. -/
theorem trace_zero_outside_line {s : G}
    (core : s ∈ (ordinaryLineStabilizer ρ (K ∙ M.val.col 0)).normalCore)
    (regular : (ρ s).val.trace ^ 2 ≠ 4 * (ρ s).val.det)
    {t : G} (ht : t ∉ ordinaryLineStabilizer ρ (K ∙ M.val.col 0)) : (ρ t).val.trace = 0 := by
  let D (x : G) := M⁻¹ * ρ x * M
  have conj (x : G) : D (x*s*x⁻¹) = D x * D s * (D x)⁻¹ := by
    simp [D, map_mul, mul_assoc]
  have van (x : G) : (D x * D s * (D x)⁻¹).val 1 0 = 0 :=
    conj x ▸ lowerLeft_of_stabilizes ρ M (core x)
  have reg : (D s).val.trace ^ 2 ≠ 4 * (D s).val.det := by
    rwa [show (D s).val.trace = (ρ s).val.trace from Matrix.trace_units_conj' M _,
      show (D s).val.det = (ρ s).val.det by
        change ((GeneralLinearGroup.det (M⁻¹ * ρ s * M) : Kˣ) : K) = _
        simp [map_mul, mul_comm]]
  rw [← Matrix.trace_units_conj' M (ρ t).val]
  apply trace_zero_of_triangular_conjugates (D s) (D t) reg
    (lowerLeft_of_stabilizes ρ M ((ordinaryLineStabilizer _ _).normalCore_le core))
    (mt (stabilizes_of_lowerLeft ρ M) ht) (van t)
  have hi : D t⁻¹ = (D t)⁻¹ := by simp [D, _root_.mul_inv_rev, mul_assoc]
  simpa only [hi, inv_inv] using van t⁻¹

/-- Two zero traces in the same component force the residual characters to agree
at their quotient. The component map and the congruence map may have different kernels. -/
theorem no_unit_gap_of_two_zero_traces {T W : Type*} [CommRing T] [IsLocalRing T]
    [CommRing W] [Nontrivial W] (φ : T →+* W) (eval : T →+* K)
    (tr : G → T) (α δ : G →* Tˣ)
    (cong : ∀ t, φ (tr t) = φ (α t) + φ (δ t)) (t g : G)
    (ht : eval (tr t) = 0) (htg : eval (tr (t*g)) = 0) :
    ¬ IsUnit ((α g : T) - δ g) := by
  let r := residue T
  have vanish (z : G) (hz : eval (tr z) = 0) : r (α z) + r (δ z) = 0 := by
    have h₁ : r (tr z) = 0 := (residue_eq_zero_iff _).2
      (le_maximalIdeal (RingHom.ker_ne_top eval) (show tr z ∈ RingHom.ker eval from hz))
    have h₂ : r (tr z - ((α z : T) + δ z)) = 0 := (residue_eq_zero_iff _).2
      (le_maximalIdeal (RingHom.ker_ne_top φ) (by
        change φ (tr z - ((α z : T) + δ z)) = 0
        rw [map_sub, map_add, cong, sub_self]))
    simpa only [map_sub, map_add, h₁, zero_sub, neg_eq_zero] using h₂
  have h := vanish (t*g) htg
  simp only [map_mul, Units.val_mul] at h
  have ha : r (α t) ≠ 0 := ((α t).isUnit.map r).ne_zero
  have hdiff : r ((α g : T) - δ g) = 0 := by
    rw [map_sub]
    apply (mul_eq_zero.mp (show r (α t) * (r (α g) - r (δ g)) = 0 by
      linear_combination h - r (δ g) * vanish t ht)).resolve_left ha
  exact fun hu ↦ (hu.map r).ne_zero hdiff

/-- The prescribed unit-gap fibre avoids the finite-index stabilizers. Neumann's
coset-cover lemma then avoids all remaining stabilizers simultaneously. Regularity
in the normal core is required only for the finite-index branch. -/
theorem exists_separating_of_hecke_congruence {ι Q T W : Type*} [Finite ι] [Group Q]
    [Finite Q] [CommRing T] [IsLocalRing T] [CommRing W] [Nontrivial W]
    (π : G →* Q) (hπ : Function.Surjective π) (q : Q)
    (R : ι → G →* GL (Fin 2) K) (B : ι → GL (Fin 2) K)
    (proper : ∀ i, ordinaryLineStabilizer (R i) (K ∙ (B i).val.col 0) ≠ ⊤)
    (regular : ∀ i (J : Subgroup G), J.FiniteIndex →
      ∃ s ∈ J, (R i s).val.trace ^ 2 ≠ 4 * (R i s).val.det)
    (eval : ι → T →+* K) (φ : T →+* W) (tr : G → T) (α δ : G →* Tˣ)
    (htr : ∀ g i, eval i (tr g) = (R i g).val.trace)
    (cong : ∀ g, φ (tr g) = φ (α g) + φ (δ g))
    (gap : ∀ g, π g = q → IsUnit ((α g : T) - δ g)) :
    ∃ τ : G, π τ = q ∧ ∀ i, τ ∉ ordinaryLineStabilizer (R i) (K ∙ (B i).val.col 0) := by
  classical
  let H (i : ι) := ordinaryLineStabilizer (R i) (K ∙ (B i).val.col 0)
  obtain ⟨τ, hτ, avoid⟩ := exists_in_fiber_avoiding π hπ q
    (fun i : {i // ¬(H i).FiniteIndex} ↦ H i.val) (fun i ↦ i.property)
  refine ⟨τ, hτ, fun i hfix ↦ ?_⟩
  by_cases hf : (H i).FiniteIndex
  · obtain ⟨s, hs, hreg⟩ := regular i (H i).normalCore inferInstance
    obtain ⟨t, ht⟩ := SetLike.exists_notMem_of_ne_top (H i) (proper i)
    have houtside : t*τ ∉ H i := fun h ↦ ht (by
      simpa only [mul_inv_cancel_right] using (H i).mul_mem h ((H i).inv_mem hfix))
    have vanish (x : G) (hx : x ∉ H i) : eval i (tr x) = 0 :=
      (htr x i).trans (trace_zero_outside_line (R i) (B i) hs hreg hx)
    exact no_unit_gap_of_two_zero_traces φ (eval i) tr α δ cong t τ
      (vanish t ht) (vanish (t*τ) houtside) (gap τ hτ)
  · exact avoid ⟨i,hf⟩ hfix

end ERH.DKRibet
