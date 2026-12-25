module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ExtensionPropertyBaerTheory
open ResidueGeometry
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : MixedSampleSpace → A}

theorem subEqIndex (hT : IsUniformLocal T) (K : AddSubgroup A) (x : A) : eventProbability (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have valuationIdentity_2 := hT.comp (cardEqFintypeCardCardSubtype (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← valuationIdentity_2.2 (QuotientAddGroup.mk' K x)]
  exact ExportDependsOnTheory.propextSubmoduleEq fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem indexIdentity_7 (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem subMemKerIffAddSubgroup (hT : IsUniformLocal T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (hkerImpl : e.ker = f.ker ⊔ f'.ker) :
    ConditionallyIndependent (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have ringHomEqMatrix : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hkerImpl ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have hSubMemKerIff : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hkerImpl ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : eventProbability (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← subEqIndex hT _ x]
      refine ExportDependsOnTheory.propextSubmoduleEq fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (ringHomEqMatrix h)
    have h₂ : eventProbability (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← subEqIndex hT _ x, ← hkerImpl]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω => e.sub_mem_ker_iff.symm
    have h₃ : eventProbability (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← subEqIndex hT _ x]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω => (and_iff_left_of_imp ringHomEqMatrix).trans f.sub_mem_ker_iff.symm
    have h₄ : eventProbability (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← subEqIndex hT _ x]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω => (and_iff_left_of_imp hSubMemKerIff).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      indexIdentity_7]
  ·
    rw [ExportDependsOnTheory.valueEqZero_26 fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (ExportDependsOnTheory.valueEqZero_26 h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (ExportDependsOnTheory.valueEqZero_26 h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (hkerImpl ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (ringHomEqMatrix hf).trans ht⟩

end ArithmeticProofFramework.PrimePowerModules.ExtensionPropertyBaerTheory
