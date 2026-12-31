-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Congruence.Smoothing.ConstantAutomorphisms
import GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
noncomputable section
namespace Maass.Congruence.Smoothing
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Function Filter Topology Equiv

variable {ι κ : Type} [Finite ι] [Finite κ] {R R' S A : Set Site}

theorem exists_room (c : R.Countable) (c' : R'.Countable) (d : Disjoint R R') :
    ∃ U : Set Site, U.Countable ∧ Disjoint U R' ∧ ∀ A : Set Site, A.Countable → ∃ g : Perm Site, (∀ s ∈ R, g s = s) ∧ g '' A ⊆ U := by
  have e := Set.Infinite.natEmbedding (R ∪ R')ᶜ fun f => Set.not_countable_univ (Set.union_compl_self _ ▸ (c.union c').union f.countable)
  refine ⟨R ∪ .range (e · |>.1), c.union (Set.countable_range _), d.union_left (Set.disjoint_left.2 fun _ ⟨n, h⟩ m => (e n).2 (.inr (h ▸ m :))), fun A a => ?_⟩
  have a := a.mono (Set.sdiff_subset (t := R))
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 a
  obtain ⟨h, k⟩ := Site.exists_extend a ((Subtype.val_injective.comp e.injective).comp_injOn i)
  obtain ⟨g, x, y⟩ := Site.exists_glue₂ c a 1 h Set.disjoint_sdiff_right
    (Set.disjoint_right.2 fun _ ⟨s, m, q⟩ r => (e (f s)).2 (.inl (by simpa [← q, k s m] using r)))
  refine ⟨g, x, Set.image_subset_iff.2 fun s m => ?_⟩
  by_cases r : s ∈ R
  exacts [.inl ((x s r).symm ▸ r), .inr ⟨f s, ((y s ⟨m, r⟩).trans (k s ⟨m, r⟩)).symm⟩]

variable {Ω Ω' : Lin} {Θ : Ω.Sub (Unit ⊕ κ)} {X : Ω.Sub ι} {U Q : Ω.Sub Unit} {P : Class Ω} {n : ℕ}

variable (ι) in
def spread (Θ : Ω.Sub (Unit ⊕ κ)) : Ω.Sub (ι ⊕ ι × κ) := (Θ.right ι).reindex ((prodSumDistrib ι Unit κ).trans (.sumCongr (.prodPUnit ι) (.refl _)))

def lower (Θ : Ω.Sub (Unit ⊕ κ)) (X : Ω.Sub ι) : Ω.Sub ι := (spread ι Θ).relPreimage (X.left κ)

variable [Tensor Ω]

end Maass.Congruence.Smoothing
