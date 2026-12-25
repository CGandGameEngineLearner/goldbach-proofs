module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SupportedIUnionMemFrangeTheory
open ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : subringInProof_5 p m := Finsupp.supported _ _ s

theorem subgroupZModEqFinsupp (a : ℕ) : hyp (1 : stableGLModPow p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem submoduleIdentity_68 (a : ℕ) : Submodule.span _ {(basisVec a : VectorModPow p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem subgroupZModIff_2 {a : ℕ} {v : VectorModPow p m} : v ∈ hyp (1 : stableGLModPow p m) a ↔ v a = 0 := by
  simp [subgroupZModEqFinsupp, Finsupp.mem_supported']

theorem finsuppSupportedEqSpanSingle (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem cofiniteEqAtTopSubset {s : Set ℕ} (hs : sᶜ.Finite) : AtTopCondition_4 (co p m s) := by
  rw [AtTopCondition_4, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem isComplInProof_2 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

theorem isComplSubmodule {a : ℕ} {v : VectorModPow p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyp (1 : stableGLModPow p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using subgroupZModIff_2.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (subgroupZModIff_2.2 (by simp [h]))

theorem subgroupZMod_11 (a : ℕ) : AtTopCondition_4 (hyp (1 : stableGLModPow p m) a) := subgroupZModEqFinsupp (p := p) (m := m) a ▸ cofiniteEqAtTopSubset (by simp)

def adjoinEqTop (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem valueEqZero_113 (k : ℕ →₀ ℤ) : adjoinEqTop k 0 = 0 := by
  ext l
  simp [adjoinEqTop]

theorem finsuppMapRangeApplyEq (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : adjoinEqTop k c l = if k l = c then 1 else 0 := by
  rw [adjoinEqTop, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sumEqCountP (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • adjoinEqTop k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [adjoinEqTop, h]
  · intro c _ hc
    simp [adjoinEqTop, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem finsuppSupportedIUnionNe (k : ℕ →₀ ℤ) (c : ℤ) : co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem nIdentity_14 {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end ArithmeticProofFramework.PrimePowerModules.SupportedIUnionMemFrangeTheory
