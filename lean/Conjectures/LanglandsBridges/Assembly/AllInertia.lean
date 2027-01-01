import Conjectures.LanglandsBridges.Assembly.Open
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {P : Type} {Δ : P → Type} [∀ i, LinearOrderedCommGroupWithZero (Δ i)]
variable (v : ∀ i, Valuation (AlgebraicClosure F) (Δ i)) (U : Set P)
local notation "S" => inertiaSet k F v U
def allGaloisInertia : Set (G F) :=
  {g | ∃ i ∈ U, ∃ V : ValuationSubring (AlgebraicClosure F),
    (V.valuation.comap (algebraMap F _)).IsEquiv ((v i).comap (algebraMap F _)) ∧
    ∀ x, V.valuation x ≤ 1 → V.valuation ((show Gal(AlgebraicClosure F/F) from g) x - x) < 1}

theorem chosen_image :
    j k F '' S = {g : G F | ∃ i ∈ U, ∀ x, v i x ≤ 1 → v i ((show Gal(AlgebraicClosure F/F) from g) x - x) < 1} := by
  ext g
  constructor
  · rintro ⟨w,⟨i,hi,hw⟩,rfl⟩
    exact ⟨i,hi,hw.2.2⟩
  · rintro ⟨i,hi,h⟩
    have h' : ∀ x, v i x ≤ 1 → v i ((show Gal(AlgebraicClosure F/F) from g) x - x^1) < 1 := by simpa using h
    have hg := isometric F (v i) 1 one_ne_zero g h'
    let z : ArithmeticLift k F (v i) 0 := ⟨g,hg,by simpa using h⟩
    have he : res k F g = 1 := z.restriction.trans (pow_zero _)
    let w : W k F := ⟨(g,1),he.trans (zpow_zero _).symm⟩
    exact ⟨w,⟨i,hi,(inertia_iff k F v i w).mpr ⟨hg,h⟩⟩,rfl⟩

theorem closed_inertia :
    NG k F S = (Subgroup.normalClosure (allGaloisInertia F v U)).topologicalClosure := by
  unfold NG
  rw [chosen_image]
  congr 1
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨i,hi,hg⟩
    apply Subgroup.subset_normalClosure
    let V := (v i).valuationSubring
    have hv : V.valuation.IsEquiv (v i) := by
      apply Valuation.isEquiv_iff_val_le_one.mpr
      intro x
      rw [ValuationSubring.valuation_le_one_iff];rfl
    refine ⟨i,hi,V,Valuation.isEquiv_iff_val_le_one.mpr (by intro x; exact Valuation.isEquiv_iff_val_le_one.mp hv),?_⟩
    exact fun x hx => hv.lt_one_iff_lt_one.mpr (hg x ((Valuation.isEquiv_iff_val_le_one.mp hv).mp hx))
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨i,hi,V,he,hg⟩
    obtain ⟨a,ha⟩ := extends_conjugate F V.valuation (v i) he
    let aG : G F := a
    let T := {g : G F | ∃ i ∈ U, ∀ x, v i x ≤ 1 → v i ((show Gal(AlgebraicClosure F/F) from g) x - x) < 1}
    have hmem : aG * g * aG⁻¹ ∈ T := by
      refine ⟨i,hi,fun x hx => ?_⟩
      have hx' : V.valuation (a.symm x) ≤ 1 := by
        apply (Valuation.isEquiv_iff_val_le_one.mp ha).mpr
        change v i (a (a.symm x)) ≤ 1
        simpa using hx
      have hh := ha.lt_one_iff_lt_one.mp (hg _ hx')
      change v i (a ((show Gal(AlgebraicClosure F/F) from g) (a.symm x) - a.symm x)) < 1 at hh
      rw [map_sub,AlgEquiv.apply_symm_apply] at hh
      exact hh
    have normal : (Subgroup.normalClosure T).Normal := inferInstance
    have hm := normal.conj_mem _ (Subgroup.subset_normalClosure hmem) aG⁻¹
    rw [show aG⁻¹ * (aG * g * aG⁻¹) * (aG⁻¹)⁻¹ = g by group] at hm
    exact hm
#print axioms closed_inertia
end DanusWeil.Places
