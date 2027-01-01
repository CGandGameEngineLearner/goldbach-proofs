import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.PlaceDvr
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.PlaceFrob

namespace TS

theorem place :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F : Type) (inst : Field F),
      letI := inst
      ∃ (_ : CharP F p) (v : ValuationSubring F) (_ : IsDiscreteValuationRing v)
        (_ : Finite (IsLocalRing.ResidueField v))
        (V : ValuationSubring (AlgebraicClosure F)) (g : V.decompositionSubgroup F) (π : F),
        V.comap (algebraMap F (AlgebraicClosure F)) = v ∧
        (∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v)) < 1) ∧
        π ∈ v ∧ π ≠ 0 ∧ π⁻¹ ∉ v ∧
        (∀ x : F, x ≠ 0 → ∃ a : ℤ, x / π ^ a ∈ v ∧ (x / π ^ a)⁻¹ ∈ v) ∧
        (∀ x : F, x ∈ v → x⁻¹ ∉ v → x / π ∈ v) := by
  obtain ⟨v,V,g,hv,hq,hV,hg⟩ := placeFrob
  obtain ⟨π,hπ⟩ := dvrGenerator v
  exact ⟨2,inferInstance,RatFunc (ZMod 2),inferInstance,inferInstance,v,hv,hq,V,g,π,hV,hg,hπ⟩

end TS
