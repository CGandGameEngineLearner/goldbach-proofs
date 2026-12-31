import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V104
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V105
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H35Short

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H19Tate
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Residue/Tate.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module WithZero LinearMap FiniteRangeSetoid


namespace Curve

open Repartition

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] {D D' : Divisor k K}
  {π π' : repartitions k K →ₗ[k] K} {α : repartitions k K} {S : Set (Place k K)} {f g x : K}

namespace Divisor

variable (D π) in

def IsMittagLefflerOperator : Prop :=
  ∀ α ∈ D.approximable, principal (π α) - α ∈ D.boundedRepartitions

variable (D) in

theorem exists_isMittagLefflerOperator :
    ∃ π, D.IsMittagLefflerOperator π ∧ ∀ α ∈ D.boundedRepartitions, π α = 0 := by

  let j := D.polarPart
  obtain ⟨s, lifts⟩ : ∃ s : (_ ⧸ D.boundedRepartitions) →ₗ[k] K, ∀ y ∈ range j, j (s y) = y := by
    obtain ⟨s₀, inverse⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
    obtain ⟨s, rfl⟩ := s₀.exists_extend
    exact ⟨s, fun y hy ↦ congr(($inverse ⟨y, hy⟩).1)⟩
  let q := D.boundedRepartitions.mkQ
  refine ⟨s ∘ₗ q, fun α hα ↦ ?_, fun α hα ↦ by simp [q, (Submodule.Quotient.mk_eq_zero _).2 hα]⟩
  have same_class : q (principal (s (q α))) = q α :=
    lifts _ (D.range_polarPart.ge (Submodule.mem_map_of_mem hα))
  exact (Submodule.Quotient.eq _).1 same_class

variable (D) in

theorem exists_isMittagLefflerOperator_apply_principal :
    ∃ π, D.IsMittagLefflerOperator π ∧ ∀ φ, π (principal φ) = φ := by

  obtain ⟨σ, hσ, -⟩ := D.exists_isMittagLefflerOperator
  let c : repartitions k K →ₗ[k] K :=
    (proj (Classical.arbitrary _) ∘ₗ (repartitions k K).subtype).restrictScalars k
  refine ⟨σ - (σ ∘ₗ principal.restrictScalars k ∘ₗ c - c), fun α hα ↦ ?_, by simp [c]⟩
  have correction : principal (σ (principal (c α))) - principal (c α) ∈ D.boundedRepartitions :=
    hσ _ (Submodule.mem_sup_right ⟨c α, rfl⟩)
  simpa [sub_right_comm _ α] using sub_mem (hσ α hα) correction

theorem equiv_zero {T : repartitions k K →ₗ[k] K} (mem : ∀ α ∈ D.approximable, T α ∈ D'.sections) :
    T ≈ 0 := by
  obtain ⟨V, compl⟩ := D'.sections.exists_isCompl
  have eqOn : D.approximable ≤ eqLocus T (D'.sections.projection V compl ∘ₗ T) :=
    fun α hα ↦ (D'.sections.projection_apply_of_mem_left compl (mem α hα)).symm
  grw [equiv_of_eqOn_of_isNoetherian D.approximable eqOn, projection_equiv_zero, zero_comp]

theorem sub_mem_sections (hf : principal f - α ∈ D.boundedRepartitions)
    (hg : principal g - α ∈ D'.boundedRepartitions) : f - g ∈ (D ⊔ D').sections := by
  simpa [← map_sub] using
    sub_mem (boundedRepartitions_mono le_sup_left hf) (boundedRepartitions_mono le_sup_right hg)

namespace IsMittagLefflerOperator

variable (hπ : D.IsMittagLefflerOperator π)
include hπ

theorem sub_equiv_zero (hπ' : D'.IsMittagLefflerOperator π') : π - π' ≈ 0 :=
  equiv_zero fun α hα ↦ sub_mem_sections (hπ α (approximable_mono inf_le_left hα))
    (hπ' α (approximable_mono inf_le_right hα))

theorem commutator_mem (hα : α ∈ D.approximable) (hxα : x • α ∈ D.approximable) :
    π.commutator x α ∈ (poles k x + D).sections := by
  simpa [smul_sub, ← map_smul, ← map_sub] using sub_mem
    (boundedRepartitions_mono (le_add_of_nonneg_left (poles_nonneg x)) (hπ (x • α) hxα))
    (smul_mem_boundedRepartitions (mem_sections_poles x) (hπ α hα))

theorem commutator_equiv_zero (x : K) : π.commutator x ≈ 0 :=
  equiv_zero (D := D - poles k x) fun α hα ↦ hπ.commutator_mem
    (approximable_mono (sub_le_self D (poles_nonneg x)) hα)
    (by simpa using smul_mem_approximable (mem_sections_poles x) hα)

theorem finiteRankTrace_commutator_eq_zero (kills : ∀ α ∈ D.boundedRepartitions, π α = 0)
    {T : K →ₗ[k] repartitions k K}
    (approximable : ∀ φ, T φ ∈ D.approximable ∧ x • T φ ∈ D.approximable)
    (bounded : ∀ φ ∈ (poles k x + D).sections,
      T φ ∈ D.boundedRepartitions ∧ x • T φ ∈ D.boundedRepartitions) :
    finiteRankTrace (π.commutator x ∘ₗ T) = 0 := by

  have mem (φ) : (π.commutator x ∘ₗ T) φ ∈ (poles k x + D).sections :=
    hπ.commutator_mem (approximable φ).1 (approximable φ).2
  have zero : (π.commutator x ∘ₗ T).restrict (fun φ _ ↦ mem φ) = (0 : End k _) := by
    ext ⟨φ, hφ⟩
    simp [kills, bounded φ hφ]
  rw [finiteRankTrace_eq_trace_restrict mem, zero, map_zero]

end IsMittagLefflerOperator

end Divisor

instance : Module K (Dual k (repartitions k K)) :=
  .compHom (R := Kᵈᵐᵃ) _ (RingEquiv.toOpposite K).toRingHom

@[simp] theorem Repartition.smul_dual_apply (φ : Dual k (repartitions k K)) :
    (f • φ) α = φ (f • α) := rfl

instance : IsScalarTower k K (Dual k (repartitions k K)) := ⟨by simp [LinearMap.ext_iff]⟩

variable (k K) in

theorem exists_residueSum : ∃ ρ : Ω[K⁄k] →ₗ[K] Dual k (repartitions k K), ∀ {D : Divisor k K} {π},
    D.IsMittagLefflerOperator π → ∀ g α,
      ρ (diff k g) α = -finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) := by

  obtain ⟨π, hπ, -⟩ := (0 : Divisor k K).exists_isMittagLefflerOperator
  let τ : K →ₗ[k] Dual k (repartitions k K) :=
    ((llcomp k K _ K).compr₂ finiteRankTrace ∘ₗ π.commutator).compl₂
      (Algebra.lsmul k k _ (A := K)).toLinearMap.flip
  have τ_eq (g α) : τ g α = finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) := rfl
  have leibniz (f g) : τ (f * g) = f • τ g + g • τ f := ext fun α ↦
    finiteRankTrace_commutator_mul g (hπ.commutator_equiv_zero g) f α
  refine ⟨-(Derivation.mk' τ leibniz).liftKaehlerDifferential, fun {_ π'} hπ' g α ↦ ?_⟩

  have same : finiteRankTrace ((π - π').commutator g ∘ₗ smulRight .id α) = 0 :=
    finiteRankTrace_commutator_smulRight g (hπ.sub_equiv_zero hπ') α
  simpa [τ_eq, sub_comp, sub_eq_zero] using same

def residueSum : Ω[K⁄k] →ₗ[K] Dual k (repartitions k K) := (exists_residueSum k K).choose

theorem Divisor.IsMittagLefflerOperator.residueSum_diff (hπ : D.IsMittagLefflerOperator π) (g : K)
    (α : repartitions k K) :
    residueSum (diff k g) α = -finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) :=
  (exists_residueSum k K).choose_spec hπ g α

theorem residueSum_diff_eq_zero (regular : ∀ P, α.1 P = 0 ∨ P.1 (α.1 P) ≤ 1 ∧ P.1 g ≤ 1) :
    residueSum (diff k g) α = 0 := by

  obtain ⟨E, top⟩ := (Divisor.eventually_approximable_eq_top (k := k) (K := K)).exists
  obtain ⟨σ, hσ, kills⟩ := E.exists_isMittagLefflerOperator
  rw [hσ.residueSum_diff, neg_eq_zero]
  refine hσ.finiteRankTrace_commutator_eq_zero kills (by simp [top])
    fun φ hφ ↦ forall_and.1 fun P ↦ ?_
  obtain zero | ⟨α_le, g_le⟩ := regular P
  · simp [zero]

  have φ_le : P.1 φ ≤ exp (E P) := by simpa [exp_poles, g_le] using hφ P
  simpa using ⟨mul_le_of_le_of_le_one φ_le α_le, by grw [α_le, g_le, φ_le, mul_one, one_mul]⟩

def Place.res (P : Place k K) : Ω[K⁄k] →ₗ[k] k :=
  (residueSum.restrictScalars k).flip (oneOn {P})

theorem Place.res_smul_diff_eq_zero_of_le_one {P : Place k K} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.res (f • diff k g) = 0 := by

  suffices residueSum (diff k g) (f • oneOn {P}) = 0 by simpa [res]
  refine residueSum_diff_eq_zero fun Q ↦ ?_
  obtain rfl | ne := eq_or_ne Q P
  · exact .inr ⟨by simpa, hg⟩
  · exact .inl (by simp [ne])

theorem Place.res_eq_zero_of_ordForm_nonneg [PerfectField k] {P : Place k K} {ω : Ω[K⁄k]}
    (hω : 0 ≤ P.ordForm ω) : P.res ω = 0 := by
  rw [← formRatio_smul_cancel P.diff_uniformizer_ne_zero ω]
  exact res_smul_diff_eq_zero_of_le_one (P.valuation_le_one_iff.mpr hω) P.uniformizer_mem_ring

theorem residueSum_apply (ω : Ω[K⁄k]) (α : repartitions k K) :
    residueSum ω α = ∑ᶠ P : Place k K, P.res (α.1 P • ω) := by

  classical
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  suffices ∀ β, residueSum (diff k g) β = ∑ᶠ P : Place k K, P.res (β.1 P • diff k g) by
    simpa [smul_smul, mul_comm] using this (f • α)
  intro β
  obtain ⟨T, hT⟩ := (Filter.eventually_cofinite.1
    (.and β.2 (eventually_valuation_le_one k g))).exists_finset
  have regular (P) (hP : P ∉ T) : P.1 (β.1 P) ≤ 1 ∧ P.1 g ≤ 1 := by simpa [hT] using hP
  have rest : residueSum (diff k g) (β - ∑ P ∈ T, β.1 P • oneOn {P}) = 0 :=
    residueSum_diff_eq_zero fun P ↦ by by_cases hP : P ∈ T <;> simp [hP, regular]
  calc _ = ∑ P ∈ T, P.res (β.1 P • diff k g) := by
        simpa [sub_eq_zero, Place.res] using rest
    _ = _ := .symm <| finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.mpr
        fun P hP ↦ Place.res_smul_diff_eq_zero_of_le_one (regular P hP).1 (regular P hP).2

theorem residueSum_smul_oneOn (S : Set (Place k K)) (ω : Ω[K⁄k]) (f : K) :
    residueSum ω (f • oneOn S) = ∑ᶠ P ∈ S, P.res (f • ω) :=
  (residueSum_apply ω _).trans <| finsum_congr fun P ↦ by by_cases hP : P ∈ S <;> simp [hP]

theorem finsum_res_eq_zero (ω : Ω[K⁄k]) : ∑ᶠ P : Place k K, P.res ω = 0 := by
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  obtain ⟨π, hπ, fixes⟩ := (0 : Divisor k K).exists_isMittagLefflerOperator_apply_principal
  have kills : π.commutator g ∘ₗ smulRight .id (principal f) = (0 : End k K) :=
    ext (by simp [← map_smul, fixes])
  calc _ = residueSum (diff k g) (principal f) := (residueSum_apply _ (principal f)).symm
    _ = 0 := by simp [hπ.residueSum_diff, kills]

namespace Place

variable {P : Place k K}

variable (P) in

theorem exists_res_eq_finiteRankTrace_lie :
    ∃ T : K → End k P.ring, (∀ (f : K) (y z : P.ring), f * y = z → T f y = z) ∧
      (∀ f g, T f * T g ≈ T (f * g)) ∧
      ∀ f g, P.res (f • diff k g) = finiteRankTrace ⁅T f, T g⁆ := by

  obtain ⟨D, top, zero⟩ : ∃ D : Divisor k K, D.approximable = ⊤ ∧ D P = 0 := by
    obtain ⟨Q, ne⟩ := exists_ne P
    obtain ⟨m, top⟩ := Divisor.exists_approximable_add_single_eq_top 0 Q
    exact ⟨_, top, by simp [ne]⟩

  obtain ⟨π, hπ, kills⟩ := D.exists_isMittagLefflerOperator

  let c : K →ₗ[k] repartitions k K := smulRight .id (oneOn {P})
  let p : End k K := 1 - π ∘ₗ c
  have bounded (α) : principal (π α) - α ∈ D.boundedRepartitions := hπ α (top.ge trivial)
  have regular (f) : P.1 (p f) ≤ 1 := by
    simpa [p, c, zero, P.1.map_sub_swap f] using bounded (c f) P
  have fixes (f) (hf : P.1 f ≤ 1) : p f = f :=
    sub_eq_self.2 (kills _ (Divisor.smul_oneOn_mem_boundedRepartitions.2 (by simpa [zero])))

  have commutator_eq (g : K) : p.commutator g = π.commutator g ∘ₗ (-c) :=
    ext (by simp [p, c, mul_smul])
  have finite (g : K) : p.commutator g ≈ 0 := by
    grw [commutator_eq, hπ.commutator_equiv_zero, zero_comp]
  have res_eq (f g : K) :
      P.res (f • diff k g) = finiteRankTrace (p.commutator g ∘ₗ mulLeft k f) := by
    have mul_eq : c ∘ₗ mulLeft k f = smulRight .id (f • oneOn {P}) :=
      ext fun φ ↦ by simp [c, smul_smul, mul_comm φ]
    simp [res, hπ.residueSum_diff, commutator_eq, comp_assoc, mul_eq]

  let ι := (IsScalarTower.toAlgHom k P.ring K).toLinearMap
  let ϖ : K →ₗ[k] P.ring :=
    { toFun f := ⟨p f, regular f⟩
      map_add' _ _ := Subtype.ext (map_add p ..)
      map_smul' _ _ := Subtype.ext (map_smul p ..) }
  let T (f : K) : End k P.ring := ϖ ∘ₗ mulLeft k f ∘ₗ ι
  have T_apply (f : K) (y : P.ring) : T f y = p (f * y) := rfl
  refine ⟨T, fun f y z eq ↦ Subtype.ext ?_, fun f g ↦ ?_, fun f g ↦ ?_⟩
  · rw [T_apply, eq, fixes z z.2]
  · calc T f * T g = T (f * g) - ϖ ∘ₗ p.commutator f ∘ₗ mulLeft k g ∘ₗ ι := by
          ext
          simp [T_apply, ϖ, ι, fixes, regular, mul_assoc]
      _ ≈ T (f * g) := by
        have z : ϖ ∘ₗ p.commutator f ∘ₗ mulLeft k g ∘ₗ ι ≈ 0 := by
          grw [finite, zero_comp, comp_zero]
        simpa only [sub_zero] using (equiv_sub (Setoid.refl (T (f * g))) z)
  ·
    let C := p.commutator g
    have split : C ∘ₗ mulLeft k f = p ∘ₗ C ∘ₗ mulLeft k f + C ∘ₗ p ∘ₗ mulLeft k f := by
      ext
      simp [C, fixes, regular]
    have lie_eq : ⁅T f, T g⁆ = ϖ ∘ₗ C ∘ₗ mulLeft k f ∘ₗ ι + (ϖ ∘ₗ mulLeft k f) ∘ₗ C ∘ₗ ι := by
      ext y
      simp [Ring.lie_def, T_apply, C, ϖ, ι, fixes, regular, fixes y y.2, mul_sub, mul_left_comm f g]
    calc P.res (f • diff k g)
      _ = finiteRankTrace (C ∘ₗ mulLeft k f ∘ₗ p) + finiteRankTrace (C ∘ₗ p ∘ₗ mulLeft k f) := by
        rw [res_eq, split, map_add, finiteRankTrace_cycle (finite g)]
      _ = finiteRankTrace ⁅T f, T g⁆ := by

        rw [lie_eq, map_add, finiteRankTrace_cycle (finite g), finiteRankTrace_cycle (finite g)]
        rfl

theorem res_pow_smul_diff (f : K) (n : ℕ) : P.res (f ^ n • diff k f) = 0 := by
  obtain ⟨T, T_apply, T_mul, res_eq⟩ := P.exists_res_eq_finiteRankTrace_lie
  have T_pow : T f ^ n ≈ T (f ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, show T 1 = 1 from ext fun y ↦ T_apply 1 y y (one_mul _)]
    | succ n ih => rw [pow_succ, pow_succ]
                   exact Setoid.trans (equiv_mul ih (Setoid.refl (T f))) (T_mul _ _)
  calc _ = finiteRankTrace ⁅T (f ^ n), T f⁆ := res_eq _ _
    _ = finiteRankTrace ⁅T f ^ n, T f⁆ := (finiteRankTrace_lie_congr T_pow).symm
    _ = 0 := by rw [(Commute.pow_self _ n).lie_eq, map_zero]

open IsLocalRing in

theorem res_div_smul_diff {u : K} (hu : P.ord u = 1) (c : P.ring) :
    P.res ((c / u) • diff k u) = Algebra.trace k P.ResidueField (residue _ c) := by

  obtain ⟨T, T_apply, -, res_eq⟩ := P.exists_res_eq_finiteRankTrace_lie
  have u_ne : u ≠ 0 := by rintro rfl; simp at hu
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  have T_u (y : P.ring) : T u y = u * y := T_apply _ _ _ rfl
  have T_div (y : P.ring) : T (c / u) (u * y) = c * y :=
    T_apply _ _ _ (by simp [← mul_assoc, u_ne])
  have lie_apply (y : P.ring) : ⁅T (c / u), T u⁆ y = c * y - u * T (c / u) y := by
    simp [Ring.lie_def, T_u, T_div]
  have residue_eq_zero (y : P.ring) : residue _ y = 0 ↔ u ∣ y := by
    rw [IsLocalRing.residue_eq_zero_iff, P.maximalIdeal_eq_span hu, Ideal.mem_span_singleton]
  have ker_le (y : P.ring) (zero : residue _ y = 0) : ⁅T (c / u), T u⁆ y = 0 := by
    obtain ⟨z, rfl⟩ := (residue_eq_zero y).1 zero
    rw [lie_apply, T_div, mul_left_comm, sub_self]
  have induced (y : P.ring) : residue _ (⁅T (c / u), T u⁆ y) = residue _ c * residue _ y := by
    simp [lie_apply, (residue_eq_zero u).2 dvd_rfl]
  rw [res_eq]
  exact finiteRankTrace_eq_trace
    (r := (IsScalarTower.toAlgHom k P.ring P.ResidueField).toLinearMap)
    (S := mul k _ (residue _ c)) residue_surjective ker_le induced

variable (P) in

theorem forall_res_smul_eq_zero_iff_le_ordForm [PerfectField k] {ω : Ω[K⁄k]} (hω : ω ≠ 0)
    {n : ℤ} : (∀ g, P.1 g ≤ exp n → P.res (g • ω) = 0) ↔ n ≤ P.ordForm ω := by
  refine ⟨fun res_eq ↦ le_of_not_gt fun lt ↦ ?_, fun le g hg ↦ res_eq_zero_of_ordForm_nonneg ?_⟩
  ·

    let u := P.uniformizer
    obtain ⟨r, du⟩ := exists_smul_eq_of_ne_zero hω (diff k u)
    have r_le : P.1 r ≤ exp (P.ordForm ω) := by
      rw [← P.ordForm_smul_nonneg_iff hω, du, P.ordForm_diff_of_ord_eq_one P.ord_uniformizer]
    have pole_le : P.1 (r / u) ≤ exp n := by
      grw [map_div₀, r_le, P.valuation_uniformizer, ← exp_sub, exp_le_exp]
      omega
    refine Algebra.trace_ne_zero k P.ResidueField (LinearMap.ext fun x ↦ ?_)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
    calc _ = P.res ((c / u) • diff k u) := (res_div_smul_diff P.ord_uniformizer c).symm
      _ = P.res ((c * (r / u)) • ω) := by rw [← du, smul_smul, div_mul_eq_mul_div, mul_div_assoc]
      _ = 0 := res_eq _ ((map_mul ..).trans_le (mul_le_of_le_one_of_le c.2 pole_le))
  · exact (P.ordForm_smul_nonneg_iff hω).2 (hg.trans (exp_le_exp.2 le))

end Place

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H20SmoothAffine
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/SmoothAffine.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open FunctionField IsLocalRing Polynomial

namespace Curve

theorem FunctionField.Dominates.coe_eq_of_formallySmooth {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsFunctionField F K] {W : ValuationSubring K} {B : Subalgebra F K}
    [IsFractionRing B K] [Algebra.EssFiniteType F B] [Algebra.FormallySmooth F B]
    (h : Dominates W B) : (B : Set K) = W :=
  have : IsIntegrallyClosed B := .of_formallySmooth F B
  h.coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq F K).le

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

theorem smooth_of_coe_localAt_eq {B : Subalgebra k K} [Algebra.FiniteType k B]
    (normal : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → (localAt B W : Set K) = W) :
    Algebra.Smooth k B := by
  have presentation : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.of_finiteType.1 ‹_›
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun ⟨p, _⟩ ↦ ?_), presentation⟩

  obtain ⟨W, hW, rfl⟩ := exists_eq_centre p
  have constants : W.IsOver k := fun a ↦ hW (B.algebraMap_mem a)
  have : Algebra.FormallySmooth k (localAt B W) := by
    rw [show localAt B W = constants.toSubalgebra from SetLike.coe_injective (normal W hW)]
    obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq W constants
    · exact .of_equiv Subalgebra.topEquiv.symm
    · exact (P.isLocalCoordinates P.ord_uniformizer).formallySmooth

  let e := Localization.algEquiv (centre B W hW).primeCompl (localAt B W)
  exact .of_equiv (e.symm.restrictScalars k)

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H36Transform
section
/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open IntermediateField Weierstrass
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

set_option maxHeartbeats 1200000 in
theorem complete_square (x y : F) (a b c d e : K)
    (h : y ^ 2 + (algebraMap K F a * (y * x) + (algebraMap K F b * y +
          (algebraMap K F c * x ^ 2 + (algebraMap K F d * x + algebraMap K F e)))) = x ^ 3)
    (hx : Transcendental K x)
    (gen : ∀ S : IntermediateField K F, x ∈ S → y ∈ S → S = ⊤) :
    Covered K F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := (a ^ 2 / 4 - c) / 3
  let p := a * b / 2 - d - 3 * r ^ 2
  let q := b ^ 2 / 4 - e - r ^ 3 - p * r
  let u := x + algebraMap K F r
  let v := y + (algebraMap K F a * x + algebraMap K F b) / 2
  have hu : Transcendental K u := by
    intro ha
    have ht := IsAlgebraic.sub ha (isAlgebraic_algebraMap (A := F) r)
    exact hx (by simpa only [u, add_sub_cancel_right] using ht)
  apply short_cover u v p q hu
  · simp only [u, v, p, q, r, map_sub, map_div₀, map_mul, map_pow, map_ofNat]
    linear_combination h
  · intro S us vs
    have xs : x ∈ S := by
      simpa only [u, add_sub_cancel_right] using S.sub_mem us (S.algebraMap_mem r)
    apply gen S xs
    have side : (algebraMap K F a * x + algebraMap K F b) / 2 ∈ S :=
      S.div_mem (S.add_mem (S.mul_mem (S.algebraMap_mem a) xs) (S.algebraMap_mem b))
        (by simp)
    simpa only [v, add_sub_cancel_right] using S.sub_mem vs side

private def t11 : Term 2 3 := ⟨(1,1), by decide⟩
private def t10 : Term 2 3 := ⟨(1,0), by decide⟩
private def t02 : Term 2 3 := ⟨(0,2), by decide⟩
private def t01 : Term 2 3 := ⟨(0,1), by decide⟩
private def t00 : Term 2 3 := ⟨(0,0), by decide⟩

private theorem terms : (Finset.univ : Finset (Term 2 3)) = {t11,t10,t02,t01,t00} := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem pair_cover {x y : F} {c : Term 2 3 → K} (h : Weierstrass.IsRoot c x y)
    (hx : Transcendental K x) (gen : K⟮x,y⟯ = ⊤) : Covered K F := by
  apply complete_square x y (c t11) (c t10) (c t02) (c t01) (c t00) _ hx
  · intro S xs ys
    apply top_unique
    rw [← gen]
    apply adjoin_le_iff.mpr
    exact Set.insert_subset xs (Set.singleton_subset_iff.mpr ys)
  · unfold Weierstrass.IsRoot at h
    rw [terms, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simpa [Term.monomial, t11, t10, t02, t01, t00, Algebra.smul_def] using h

end PlaneHighPort
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H03Cartier
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/Cartier.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Cartier

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} {x f : F}
  [PerfectField k] [IsFunctionField k F] [Fact p.Prime]

section

variable (hx : diff k x ≠ 0)
include hx

section

variable [CharP F p]

theorem mem_pthField_of_diff_ne_zero (f : F) : f ∈ pthField p fun _ : Unit ↦ x :=
  mem_pthField_of_isSeparable
    (Set.range_const (ι := Unit) ▸ (isSeparating_iff_diff_ne_zero.2 hx).separable) f

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in

theorem isPIndependent_of_diff_ne_zero : IsPIndependent p fun _ : Unit ↦ x :=
  Derivation.linearIndependent_monomial (D := fun _ ↦ derivation k x) p (frobenius F p).range
    (by simp [frobenius_def]) fun _ _ ↦ derivation_self hx

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in

theorem cartierOperator_pow_char_sub_one : (cartierOperator p fun _ : Unit ↦ x) (x ^ (p - 1)) = 1 := by
  simpa using (isPIndependent_of_diff_ne_zero p hx).cartierOperator_pow_mul_prod_pow_sub_one 1

theorem katz_formula {D : Derivation k F F} {u c φ g : F} {n : ℕ} (hu : diff k u ≠ 0)
    (hc : D^[p] u = c * D u) (hg : g = φ * D x ^ (n * p + 1)) :
    ((cartierOperator p fun _ : Unit ↦ x) φ * D x ^ (n + 1)) ^ p = c * g - D^[p - 1] g := by

  have power : D^[p] x = c * D x := by
    obtain ⟨E, eq⟩ := D.exists_coe_eq_iterate (p := p)
    rw [← eq, apply_eq_derivation_mul_apply hu E, eq, hc, apply_eq_derivation_mul_apply hu D x,
      mul_left_comm]

  let ψ := (D x ^ n) ^ p * φ
  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 (mem_pthField_of_diff_ne_zero (p := p) hx ψ)
  let t := ∑ i with (i ()).1 + 1 = p, a i ^ p
  have top : (cartierOperator p fun _ : Unit ↦ x) ψ ^ p = t := by
    simp [t, expansion, cartierOperator_pow_mul,
      (isPIndependent_of_diff_ne_zero p hx).cartierOperator_monomial, sum_pow_char,
      Finset.sum_filter, NeZero.ne p, Unique.forall_iff, -Finset.univ_unique]
  have hochschild : D^[p - 1] (ψ * D x) = ψ * D^[p] x - D x ^ p * t := by
    simpa [Finset.compl_singleton] using D.iterate_mul_of_eq_sum (j := ()) (by simp) expansion
  rw [show g = ψ * D x by rw [hg]; ring, hochschild, power, ← top, cartierOperator_pow_mul]
  ring

theorem cartierOperator_pow (φ : F) : (cartierOperator p fun _ : Unit ↦ x) φ ^ p = -(derivation k x)^[p - 1] φ := by
  simpa [derivation_self hx] using katz_formula hx (D := derivation k x) (n := 0) (c := 0) hx
    (by simp [derivation_self hx, Derivation.iterate_char_eq_zero]) rfl

end

theorem derivation_ne_pow_char_sub_one [CharP k p] (z : F) :
    derivation k x z ≠ x ^ (p - 1) := fun eq ↦ by
  have : CharP F p := charP_of_injective_algebraMap' k p
  simpa [eq, cartierOperator_pow_char_sub_one p hx] using
    (isPIndependent_of_diff_ne_zero p hx).cartierOperator_derivation_eq_zero (j := ())
      (fun _ ↦ derivation_self hx) (mem_pthField_of_diff_ne_zero hx) z

end

variable (p) in

theorem exists_pow_eq_of_diff_eq_zero [CharP F p] (zero : diff k f = 0) : ∃ c, c ^ p = f := by

  obtain ⟨x, separating⟩ := IsFunctionField.exists_isSeparating (k := k) (K := F)
  have hx := separating.diff_ne_zero


  -- Use the operator at the chosen separating element.
  have linear (φ) : (cartierOperator p fun _ : Unit ↦ x) (f * φ) ^ p = f * (cartierOperator p fun _ : Unit ↦ x) φ ^ p := by
    rw [cartierOperator_pow hx, cartierOperator_pow hx,
      Derivation.iterate_mul_of_eq_zero _ _ ((derivation_eq_zero_iff hx).2 zero), mul_neg]
  exact ⟨(cartierOperator p fun _ : Unit ↦ x) (f * x ^ (p - 1)), by simp [linear, cartierOperator_pow_char_sub_one p hx]⟩

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H18Coefficient
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Residue/Coefficient.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open WithZero
open scoped LaurentSeries


namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

namespace Place

variable {P : Place k K}

theorem res_smul_of_simple_pole (hP : P.deg = 1) {f : K} (hf : P.1 f ≤ 1) {ω : Ω[K⁄k]}
    (hω : -1 ≤ P.ordForm ω) : P.res (f • ω) = P.value f * P.res ω := by
  obtain rfl | ω_ne := eq_or_ne ω 0
  · simp

  have vanishes : P.1 (f - algebraMap k K (P.value f)) ≤ exp (-1) :=
    P.valuation_le_exp_neg_one (P.mem_fibre_value hP hf)
  simpa [sub_smul, sub_eq_zero] using
    (P.forall_res_smul_eq_zero_iff_le_ordForm ω_ne).2 hω _ vanishes

open LaurentSeries in

theorem res_eq_coeff {u : K} {j : K →ₐ[k] k⸨X⸩} (hj : P.IsExpansionAlong u j) (ω : Ω[K⁄k]) :
    P.res ω = (expandForm j ω).coeff (-1) := by

  let ρ : Module.Dual k Ω[K⁄k] := formCoeff j 0
  have value (f g) : ρ (f • diff k g) = (j f * derivative k (j g)).coeff (-1) := by
    simp [ρ, formCoeff, -derivative_apply]

  have hu : P.ord u = 1 := hj.ord_eq
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (P.diff_ne_zero_of_ord_eq_one hu) ω
  let V : Submodule k K := (P.res.eqLocus ρ).comap (.smulRight .id (diff k u))
  change f ∈ V

  have regular (φ) (hφ : φ ∈ P.ring) : φ ∈ V := by
    have series : (0 : ℤ) ≤ (j φ * derivative k (j u)).orderTop :=
      le_orderTop_mul (hj.mem_ring_iff.1 hφ) hj.startsWith.derivative.le
    simpa [V, res_smul_diff_eq_zero_of_le_one hφ (P.mem_ring_of_ord_eq_one hu), value] using
      (le_orderTop_iff.1 series (-1) (by simp)).symm
  have pole : ∀ n > 0, u⁻¹ ^ n ∈ V
    | 1, _ => by

      have trace_one : Algebra.trace k P.ResidueField 1 = 1 := by
        rw [← map_one (algebraMap k _), Algebra.trace_algebraMap, ← deg, hj.deg_eq_one, one_smul]
      simpa [V, value, trace_one, coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map, hu,
        -derivative_apply] using res_div_smul_diff hu 1
    | n + 2, _ => by

      have higher : P.res (u⁻¹ ^ n • diff k u⁻¹) = ρ (u⁻¹ ^ n • diff k u⁻¹) := by
        rw [res_pow_smul_diff, value, map_pow, coeff_neg_one_pow_mul_derivative_eq_zero]
      simpa [V, Derivation.leibniz_inv, smul_smul, ← pow_add, -inv_pow] using higher

  obtain ⟨e, mem, close⟩ := hj.exists_zero_le_orderTop_sub pole (j f)
  have rest : f - e ∈ P.ring := hj.mem_ring_iff.2 (by simpa using close)
  simpa using add_mem mem (regular _ rest)

theorem res_inv_smul_diff [IsAlgClosed k] (f : K) : P.res (f⁻¹ • diff k f) = P.ord f := by
  obtain ⟨j, -, hj⟩ := P.exists_isExpansionAlong P.deg_eq_one P.ord_uniformizer
  simp [res_eq_coeff hj, LaurentSeries.coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map,
    -LaurentSeries.derivative_apply]

theorem neg_one_le_ordForm_inv_smul_diff (f : K) : -1 ≤ P.ordForm (f⁻¹ • diff k f) := by
  rcases eq_or_ne (diff k f) 0 with hdf | hdf
  · simp [hdf]
  rw [P.ordForm_smul (inv_ne_zero (ne_zero_of_diff_ne_zero hdf)) hdf]
  linarith [P.ord_sub_one_le_ordForm_diff hdf, P.1.ord_inv f]

theorem res_smul_inv_smul_diff [IsAlgClosed k] {g : K} (hg : P.1 g ≤ 1) (f : K) :
    P.res (g • f⁻¹ • diff k f) = P.value g * P.ord f := by
  rw [res_smul_of_simple_pole P.deg_eq_one hg (neg_one_le_ordForm_inv_smul_diff f),
    res_inv_smul_diff]

theorem finite_support_res (ω : Ω[K⁄k]) :
    (Function.support fun P : Place k K ↦ P.res ω).Finite := by
  refine (finite_support_ordForm ω).subset fun P res_ne_zero ordForm_eq_zero ↦ ?_
  exact res_ne_zero (res_eq_zero_of_ordForm_nonneg ordForm_eq_zero.ge)

end Place

open Classical in

theorem finsum_res_inv_smul_diff [IsAlgClosed k] (S : Set (Place k K)) (f : K) :
    ∑ᶠ P ∈ S, P.res (f⁻¹ • diff k f) = Divisor.deg ((div k f).filter (· ∈ S)) := by
  simpa [Place.res_inv_smul_diff, Divisor.deg_filter] using
    ((Int.castAddHom k).map_finsum_mem' ((finite_support_ord k f).inter_of_right S)).symm

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Divisor/RiemannRoch.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module Polynomial WithZero


namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {D : Divisor k K}

instance : Nontrivial Ω[K⁄k] := nontrivial_of_finrank_eq_succ (finrank_kaehlerDifferential k K)

namespace Repartition

theorem finrank_dualAnnihilator (D : Divisor k K) :
    finrank k D.approximable.dualAnnihilator = D.speciality :=
  D.approximable.dualQuotEquivDualAnnihilator.finrank_eq.symm.trans Subspace.dual_finrank_eq

theorem not_linearIndependent {φ : Fin 2 → Dual k (repartitions k K)}
    (hφ : ∀ i, φ i ∈ D.approximable.dualAnnihilator) : ¬LinearIndependent K φ :=
      fun independent ↦ by

  obtain ⟨E, large⟩ := Divisor.exists_lt_deg k K (max D.deg (2 * D.deg + 3 * D.speciality))
  simp only [Submodule.mem_dualAnnihilator] at hφ
  have mem (f) (hf : f ∈ E.sections) (i) : f • φ i ∈ (D - E).approximable.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun α hα ↦
      hφ i _ (by simpa using! Divisor.smul_mem_approximable hf hα)
  have := Module.Finite.equiv (D - E).approximable.dualQuotEquivDualAnnihilator
  have count : 2 * E.ell ≤ (D - E).speciality :=
    (independent.card_mul_finrank_le mem).trans_eq (finrank_dualAnnihilator _)
  have sections := D.ell_sub_speciality_sub_deg_eq E
  have forms : -((D - E).speciality : ℤ) = D.ell - D.speciality - E.deg := by
    grind [D.ell_sub_speciality_sub_deg_eq (D - E), (D - E).ell_eq_zero_of_deg_neg]
  omega

variable [PerfectField k] {ω : Ω[K⁄k]}

theorem residueSum_mem_dualAnnihilator_iff (hω : ω ≠ 0) :
    residueSum ω ∈ D.approximable.dualAnnihilator ↔ D ≤ divForm ω := by

  simp only [Submodule.mem_dualAnnihilator, Finsupp.le_def, divForm_apply,
    ← Place.forall_res_smul_eq_zero_iff_le_ordForm _ hω]
  refine ⟨fun vanish P g hg ↦ ?_, fun vanish α hα ↦ ?_⟩
  ·
    simpa [Place.res] using vanish (g • Repartition.oneOn {P})
      (Submodule.mem_sup_left (Divisor.smul_oneOn_mem_boundedRepartitions.2 (by simpa using hg)))
  ·
    obtain ⟨β, hβ, _, ⟨g, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
    rw [map_add, residueSum_apply, residueSum_apply]
    simp [vanish _ _ (hβ _), finsum_res_eq_zero]

theorem residueSum_ne_zero (hω : ω ≠ 0) : residueSum ω ≠ 0 := fun zero ↦ by

  let P : Place k K := Classical.arbitrary _
  have le : divForm ω + .single P 1 ≤ divForm ω :=
    (residueSum_mem_dualAnnihilator_iff hω).1 (by simp [zero])
  simpa using le P

theorem serre_duality (hω : ω ≠ 0) (D : Divisor k K) :
    D.approximable.dualAnnihilator = (divForm ω - D).sections.map
    (.smulRight .id (residueSum ω)) := by

  have mem_iff (f : K) :
      f • residueSum ω ∈ D.approximable.dualAnnihilator ↔ f ∈ (divForm ω - D).sections := by
    obtain rfl | hf := eq_or_ne f 0
    · simp
    rw [← map_smul, residueSum_mem_dualAnnihilator_iff (smul_ne_zero hf hω),
      Divisor.mem_sections_iff_div_add_nonneg hf]
    simp [Finsupp.le_def, Place.ordForm_smul _ hf hω, ← add_sub_assoc]
  refine le_antisymm (fun φ hφ ↦ ?_) (Submodule.map_le_iff_le_comap.mpr fun f ↦ (mem_iff f).2)

  let C := divForm ω ⊓ D
  have left : residueSum ω ∈ C.approximable.dualAnnihilator :=
    (residueSum_mem_dualAnnihilator_iff hω).2 inf_le_left
  have right : φ ∈ C.approximable.dualAnnihilator :=
    Submodule.dualAnnihilator_anti (Divisor.approximable_mono inf_le_right) hφ
  obtain ⟨f, rfl⟩ : ∃ f : K, f • residueSum ω = φ := by
    simpa [LinearIndependent.pair_iff' (residueSum_ne_zero hω)] using
      not_linearIndependent (φ := ![residueSum ω, φ]) (Fin.forall_fin_two.2 ⟨left, right⟩)
  exact ⟨f, (mem_iff f).1 hφ, rfl⟩

theorem mem_approximable_sub_iff (hω : ω ≠ 0) {α : repartitions k K} :
    α ∈ (divForm ω - D).approximable ↔ ∀ f ∈ D.sections, residueSum ω (f • α) = 0 := by
  simp [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ α,
    serre_duality hω]

theorem mem_approximable_zero_iff {α : repartitions k K} :
    α ∈ (0 : Divisor k K).approximable ↔ ∀ η ∈ regularForms k K, residueSum η α = 0 := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])
  simpa [← map_sections_divForm hω] using mem_approximable_sub_iff hω (D := divForm ω)

end Repartition

variable [PerfectField k] {ω : Ω[K⁄k]}

theorem Divisor.speciality_eq_ell (hω : ω ≠ 0) (D : Divisor k K) :
    D.speciality = (divForm ω - D).ell := by
  rw [← Repartition.finrank_dualAnnihilator, Repartition.serre_duality hω]
  exact (Submodule.equivMapOfInjective _
    (smul_left_injective K (Repartition.residueSum_ne_zero hω)) _).finrank_eq.symm

theorem Divisor.approximable_eq_top_iff (hω : ω ≠ 0) :
    D.approximable = ⊤ ↔ (divForm ω - D).ell = 0 := by
  rw [← speciality_eq_zero_iff, speciality_eq_ell hω]

theorem Divisor.speciality_zero : (0 : Divisor k K).speciality = genus k K := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])
  rw [speciality_eq_ell hω, sub_zero, ell_divForm_eq_genus hω]

variable [IsIntegrallyClosedIn k K]

theorem Divisor.ell_sub_speciality (D : Divisor k K) :
    (D.ell : ℤ) - D.speciality = D.deg + 1 - genus k K := by
  grind [ell_sub_speciality_sub_deg_eq 0 D, ell_zero, speciality_zero]

theorem riemann_roch (hω : ω ≠ 0) (D : Divisor k K) :
    (D.ell : ℤ) - (divForm ω - D).ell = D.deg + 1 - genus k K :=
  D.speciality_eq_ell hω ▸ D.ell_sub_speciality

theorem deg_divForm (hω : ω ≠ 0) : (divForm ω).deg = 2 * genus k K - 2 := by
  have canonical := riemann_roch hω (divForm ω)
  rw [sub_self, Divisor.ell_zero, ell_divForm_eq_genus hω] at canonical
  omega

theorem deg_nsmul_divForm (hω : ω ≠ 0) (n : ℕ) : (n • divForm ω).deg = n * (2 * genus k K - 2) := by
  simp [deg_divForm hω]

namespace Divisor

theorem deg_add_one_sub_genus_le_ell (D : Divisor k K) : D.deg + 1 - genus k K ≤ D.ell := by
  linarith [D.ell_sub_speciality, D.speciality.cast_nonneg (α := ℤ)]

theorem exists_mem_sections_ne_zero (hD : genus k K ≤ D.deg) : ∃ f ∈ D.sections, f ≠ 0 :=
  D.sections.ne_bot_iff.1 (mt ell_eq_zero_iff.2 (by grind [D.deg_add_one_sub_genus_le_ell]))

theorem approximable_eq_top_of_le_deg (hD : 2 * genus k K - 1 ≤ D.deg) : D.approximable = ⊤ := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])

  have negative : (divForm ω - D).deg < 0 := by grind [deg_divForm hω]
  exact (approximable_eq_top_iff hω).2 (ell_eq_zero_of_deg_neg negative)

theorem ell_eq_deg_add_one_sub_genus_of_le_deg (hD : 2 * genus k K - 1 ≤ D.deg) :
    (D.ell : ℤ) = D.deg + 1 - genus k K := by
  simpa [speciality_eq_zero_iff.2 (approximable_eq_top_of_le_deg hD)] using D.ell_sub_speciality

theorem exists_mem_sections_valuation_eq (hD : 2 * genus k K ≤ D.deg) {P : Place k K}
    (hP : P.deg = 1) :
    ∃ f ∈ D.sections, P.1 f = exp (D P) := by

  have degree : (D - Finsupp.single P 1).deg = D.deg - 1 := by simp [hP]
  exact ell_sub_single_lt_iff.1 (by grind [ell_eq_deg_add_one_sub_genus_of_le_deg])

end Divisor

theorem finrank_pluricanonical {x : K} (hx : diff k x ≠ 0) (hg : 2 ≤ genus k K) {n : ℕ}
    (hn : 2 ≤ n) : (finrank k (pluricanonical k x n) : ℤ) = (2 * n - 1) * (genus k K - 1) := by
  have deg_eq := deg_nsmul_divForm hx n
  have le_deg : 2 * genus k K - 1 ≤ (n • divForm (diff k x)).deg := by nlinarith
  rw [← Divisor.ell, Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg le_deg, deg_eq]
  ring

omit [IsFunctionField k K] [IsIntegrallyClosedIn k K] in

theorem genus_eq_zero_of_adjoin_eq_top {t : K} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    genus k K = 0 := by

  have separating : IsSeparating k t := .of_adjoin_eq_top ht htop
  have : IsFunctionField k K := ⟨t, separating⟩
  have one_mem : 1 ∈ (0 : Divisor k K).sections := by simp
  have spans (f : K) : f ∈ Submodule.span k⟮t⟯ ((0 : Divisor k K).sections : Set K) := by
    simpa [smul_def] using
      Submodule.smul_mem _ (⟨f, htop.ge trivial⟩ : k⟮t⟯) (Submodule.subset_span one_mem)
  rw [← Divisor.speciality_zero, Divisor.speciality_eq_zero_iff]
  exact Divisor.approximable_eq_top_of_span_eq_top separating (Submodule.eq_top_iff'.2 spans)

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Fibre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module IntermediateField


namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {x : K} {P : Place k K}

theorem sub_algebraMap_ne_zero_of_transcendental {t : K} (ht : Transcendental k t) (c : k) :
    t - algebraMap k K c ≠ 0 :=
  sub_ne_zero.2 fun eq ↦ ht (eq ▸ isAlgebraic_algebraMap c)

theorem Place.ord_sub_algebraMap_eq_zero_iff (P : Place k K) (hx : Transcendental k x) (a : k) :
    P.ord (x - algebraMap k K a) = 0 ↔ P.1 x ≤ 1 ∧ P ∉ fibre k x a := by

  have regular : P.1 (x - algebraMap k K a) ≤ 1 ↔ P.1 x ≤ 1 :=
    (P.1.leSubmodule 1).sub_mem_iff_left (P.algebraMap_mem_ring a)
  rw [P.1.ord_eq_zero_iff (sub_algebraMap_ne_zero_of_transcendental hx a), eq_iff_le_not_lt,
    regular, mem_fibre]

variable [IsFunctionField k K]

theorem fibre_eq (hx : Transcendental k x) (a : k) :
    fibre k x a = (div k (x - algebraMap k K a))⁺.support := by
  ext P
  simp [posPart_def, mem_fibre,
    P.valuation_lt_one_iff (sub_algebraMap_ne_zero_of_transcendental hx a)]

theorem finite_fibre (hx : Transcendental k x) (a : k) : (fibre k x a).Finite :=
  fibre_eq hx a ▸ Finset.finite_toSet _

theorem card_support_poles_le (x : K) : (poles k x).support.card ≤ finrank k⟮x⟯ K :=
  mod_cast (Divisor.card_support_le_deg (poles_nonneg x)).trans_eq (deg_poles_eq_finrank x)

theorem encard_fibre_le (hx : Transcendental k x) (a : k) :
    (fibre k x a).encard ≤ finrank k⟮x⟯ K := by
  rw [fibre_eq hx, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Divisor.card_support_le_deg (posPart_nonneg _)).trans_eq
    (deg_posPart_div_sub_algebraMap x a)

section IsAlgClosed

variable [IsAlgClosed k]

theorem Place.mem_fibre_iff (P : Place k K) {a : k} : P ∈ fibre k x a ↔ P.1 x ≤ 1 ∧ P.value x = a :=
  ⟨fun above ↦ ⟨fibre.valuation_le_one above, fibre.value_eq above⟩,
    fun ⟨regular, value_eq⟩ ↦ value_eq ▸ P.mem_fibre_value P.deg_eq_one regular⟩

theorem Place.ord_sub_value_ne_zero (P : Place k K) (hx : Transcendental k x) :
    P.ord (x - algebraMap k K (P.value x)) ≠ 0 := by
  simp [P.ord_sub_algebraMap_eq_zero_iff hx, P.mem_fibre_iff]

end IsAlgClosed

theorem Place.abs_ord_sub_algebraMap_le (P : Place k K) (x : K) (a : k) :
    |P.ord (x - algebraMap k K a)| ≤ finrank k⟮x⟯ K :=
  adjoin_simple_sub_algebraMap x a ▸ P.abs_ord_le_finrank _

section Tame

variable [PerfectField k] [IsTame k x] (P) {a : k}

theorem Place.ordForm_diff_of_tame (ne : P.ord (x - algebraMap k K a) ≠ 0) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K a) - 1 := by

  simpa using P.ordForm_diff_eq_ord_sub_one
    (IsTame.intCast_ne_zero ne (P.abs_ord_sub_algebraMap_le x a))

theorem Place.ordForm_diff_of_ord_ne_zero (hx : P.ord x ≠ 0) :
    P.ordForm (diff k x) = P.ord x - 1 := by
  simpa using P.ordForm_diff_of_tame (a := 0) (by simpa using hx)

omit [PerfectField k] in

theorem Place.ordForm_diff_eq_ord_sub_value [IsAlgClosed k] (hx : Transcendental k x) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K (P.value x)) - 1 :=
  P.ordForm_diff_of_tame (P.ord_sub_value_ne_zero hx)

end Tame

section RiemannHurwitz

variable [IsAlgClosed k] [IsTame k x] (hx : Transcendental k x)
include hx

theorem riemann_hurwitz : (divForm (diff k x))⁺.deg =
    2 * genus k K - 2 + finrank k⟮x⟯ K + (poles k x).support.card := by

  have poles_eq : (divForm (diff k x))⁻ = poles k x + .ofSet (poles k x).support := by
    classical
    ext P
    obtain pole | regular := lt_or_ge (P.ord x) 0
    · have order : P.ordForm (diff k x) = P.ord x - 1 := P.ordForm_diff_of_ord_ne_zero pole.ne
      simp [negPart_def, poles_apply, order, pole]
      omega
    · have order : 0 ≤ P.ordForm (diff k x) :=
        P.ordForm_diff_nonneg (P.valuation_le_one_iff.2 regular)
      simp [negPart_def, poles_apply, order, regular]
  rw [eq_add_of_sub_eq (posPart_sub_negPart (divForm (diff k x))), poles_eq]
  simp [deg_divForm hx.diff_ne_zero, Divisor.deg_ofSet, deg_poles_eq_finrank, add_assoc]

theorem deg_posPart_divForm_diff_le :
    (divForm (diff k x))⁺.deg ≤ 2 * genus k K + 2 * finrank k⟮x⟯ K := by
  grw [riemann_hurwitz hx, card_support_poles_le]
  linarith

end RiemannHurwitz

end Curve
end
