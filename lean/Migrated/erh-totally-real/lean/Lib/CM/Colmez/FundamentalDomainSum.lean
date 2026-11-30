import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The fundamental domain of a product of two lattices in `ℂ^{ι_A ⊕ ι_B}`

Let `Λ_A ⊂ ℂ^{ι_A}`, `Λ_B ⊂ ℂ^{ι_B}` be subgroups with fundamental domains `D_A`, `D_B` for the
Lebesgue measure. In `ℂ^{ι_A ⊕ ι_B}` the subgroup `Λ = {v | v ∘ inl ∈ Λ_A, v ∘ inr ∈ Λ_B}` has the
fundamental domain `D = {v | v ∘ inl ∈ D_A, v ∘ inr ∈ D_B}` (`isAddFundamentalDomain_sumLattice`),
of volume `vol D_A · vol D_B` (`volume_sumDomain`). Use: the period datum of a product `A × B` of
group schemes, for the product formula of the Faltings height.
-/

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace New.Colmez

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- The lattice `{v | v ∘ inl ∈ Λ_A, v ∘ inr ∈ Λ_B}` of `ℂ^{ι_A ⊕ ι_B}`. -/
def sumLattice (ΛA : Submodule ℤ (ιA → ℂ)) (ΛB : Submodule ℤ (ιB → ℂ)) :
    Submodule ℤ (ιA ⊕ ιB → ℂ) :=
  ΛA.comap ((LinearMap.funLeft ℂ ℂ Sum.inl).restrictScalars ℤ) ⊓
    ΛB.comap ((LinearMap.funLeft ℂ ℂ Sum.inr).restrictScalars ℤ)

omit [Fintype ιA] [Fintype ιB] in
lemma mem_sumLattice {ΛA : Submodule ℤ (ιA → ℂ)} {ΛB : Submodule ℤ (ιB → ℂ)}
    {v : ιA ⊕ ιB → ℂ} : v ∈ sumLattice ΛA ΛB ↔ v ∘ Sum.inl ∈ ΛA ∧ v ∘ Sum.inr ∈ ΛB := Iff.rfl

/-- The set `{v | v ∘ inl ∈ D_A, v ∘ inr ∈ D_B}`. -/
def sumDomain (DA : Set (ιA → ℂ)) (DB : Set (ιB → ℂ)) : Set (ιA ⊕ ιB → ℂ) :=
  {v | v ∘ Sum.inl ∈ DA ∧ v ∘ Sum.inr ∈ DB}

omit [Fintype ιA] [Fintype ιB] in
lemma sumDomain_eq_preimage (DA : Set (ιA → ℂ)) (DB : Set (ιB → ℂ)) :
    sumDomain DA DB = MeasurableEquiv.sumPiEquivProdPi (fun _ : ιA ⊕ ιB ↦ ℂ) ⁻¹' (DA ×ˢ DB) := rfl

/-- Restriction to the first block is quasi measure preserving. -/
lemma quasiMeasurePreserving_comp_inl :
    QuasiMeasurePreserving (fun v : ιA ⊕ ιB → ℂ ↦ v ∘ Sum.inl) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : ιA ⊕ ιB ↦ ℂ)).quasiMeasurePreserving

/-- Restriction to the second block is quasi measure preserving. -/
lemma quasiMeasurePreserving_comp_inr :
    QuasiMeasurePreserving (fun v : ιA ⊕ ιB → ℂ ↦ v ∘ Sum.inr) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : ιA ⊕ ιB ↦ ℂ)).quasiMeasurePreserving

/-- **The volume of the product domain.** -/
theorem volume_sumDomain {DA : Set (ιA → ℂ)} {DB : Set (ιB → ℂ)}
    (hA : NullMeasurableSet DA volume) (hB : NullMeasurableSet DB volume) :
    volume (sumDomain DA DB) = volume DA * volume DB := by
  rw [sumDomain_eq_preimage,
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : ιA ⊕ ιB ↦ ℂ)).measure_preimage
      (hA.prod hB)]
  exact Measure.prod_prod DA DB

/-- **A product of fundamental domains is a fundamental domain of the product lattice.** -/
theorem isAddFundamentalDomain_sumLattice {ΛA : Submodule ℤ (ιA → ℂ)}
    {ΛB : Submodule ℤ (ιB → ℂ)} {DA : Set (ιA → ℂ)} {DB : Set (ιB → ℂ)}
    (hA : IsAddFundamentalDomain ΛA.toAddSubgroup DA volume)
    (hB : IsAddFundamentalDomain ΛB.toAddSubgroup DB volume) :
    IsAddFundamentalDomain (sumLattice ΛA ΛB).toAddSubgroup (sumDomain DA DB) volume where
  nullMeasurableSet := by
    rw [sumDomain_eq_preimage]
    exact (hA.nullMeasurableSet.prod hB.nullMeasurableSet).preimage
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : ιA ⊕ ιB ↦ ℂ)).quasiMeasurePreserving
  ae_covers := by
    filter_upwards [QuasiMeasurePreserving.ae
        (quasiMeasurePreserving_comp_inl (ιA := ιA) (ιB := ιB)) hA.ae_covers,
      QuasiMeasurePreserving.ae (quasiMeasurePreserving_comp_inr (ιA := ιA) (ιB := ιB))
        hB.ae_covers] with v ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨Sum.elim (a : ιA → ℂ) (b : ιB → ℂ), ?_⟩, ?_⟩
    · exact mem_sumLattice.2 ⟨by simp, by simp⟩
    · exact ⟨ha, hb⟩
  aedisjoint := by
    intro g h hgh
    have h_ne : (g : ιA ⊕ ιB → ℂ) ∘ Sum.inl ≠ (h : ιA ⊕ ιB → ℂ) ∘ Sum.inl ∨
        (g : ιA ⊕ ιB → ℂ) ∘ Sum.inr ≠ (h : ιA ⊕ ιB → ℂ) ∘ Sum.inr := by
      by_contra h_eq
      rw [not_or, not_not, not_not] at h_eq
      refine hgh (Subtype.ext (funext fun i ↦ ?_))
      rcases i with i | i
      · exact congrFun h_eq.1 i
      · exact congrFun h_eq.2 i
    rcases h_ne with h_ne | h_ne
    · -- the first blocks differ
      let gA : ΛA.toAddSubgroup := ⟨(g : ιA ⊕ ιB → ℂ) ∘ Sum.inl, (mem_sumLattice.1 g.2).1⟩
      let hA' : ΛA.toAddSubgroup := ⟨(h : ιA ⊕ ιB → ℂ) ∘ Sum.inl, (mem_sumLattice.1 h.2).1⟩
      have h_dis := hA.aedisjoint (i := gA) (j := hA') fun h_eq ↦ h_ne (congrArg Subtype.val h_eq)
      refine measure_mono_null ?_ (QuasiMeasurePreserving.preimage_null
        (quasiMeasurePreserving_comp_inl (ιA := ιA) (ιB := ιB)) h_dis)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      refine ⟨⟨x ∘ Sum.inl, hx.1, rfl⟩, ⟨y ∘ Sum.inl, hy.1, ?_⟩⟩
      exact congrArg (fun v : ιA ⊕ ιB → ℂ ↦ v ∘ Sum.inl) hxy
    · let gB : ΛB.toAddSubgroup := ⟨(g : ιA ⊕ ιB → ℂ) ∘ Sum.inr, (mem_sumLattice.1 g.2).2⟩
      let hB' : ΛB.toAddSubgroup := ⟨(h : ιA ⊕ ιB → ℂ) ∘ Sum.inr, (mem_sumLattice.1 h.2).2⟩
      have h_dis := hB.aedisjoint (i := gB) (j := hB') fun h_eq ↦ h_ne (congrArg Subtype.val h_eq)
      refine measure_mono_null ?_ (QuasiMeasurePreserving.preimage_null
        (quasiMeasurePreserving_comp_inr (ιA := ιA) (ιB := ιB)) h_dis)
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      refine ⟨⟨x ∘ Sum.inr, hx.2, rfl⟩, ⟨y ∘ Sum.inr, hy.2, ?_⟩⟩
      exact congrArg (fun v : ιA ⊕ ιB → ℂ ↦ v ∘ Sum.inr) hxy

end New.Colmez
