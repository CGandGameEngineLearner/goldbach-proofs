import New.Reduction.Zeros.HeckeThetaFold
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.Shimura.ComplexTheta.AppellHumbertData

/-!
# The fractional ideal lattices of the actual bottom CM types

At each infinite place we take the embedding selected by the specified CM type.
The image of each nonzero fractional ideal under this embedding is discrete
and spans the complex coordinate space over the reals.
-/

noncomputable section
open New NumberField
open scoped Classical nonZeroDivisors

namespace ERH.Colmez
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable (P : Parameters k) (Φ : P.BottomCMType)

/-- The place underlying each chosen complex embedding of the type. -/
def bottomTypePlaces : Φ.1 ≃ InfinitePlace P.F := by
  let f (σ : Φ.1) := InfinitePlace.mk σ.val.toRingHom
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro σ σ' h
    rcases InfinitePlace.mk_eq_iff.mp h with he | he
    · exact Subtype.ext (AlgHom.ext (RingHom.congr_fun he))
    · have he' : P.conjEmb σ.val = σ'.val := AlgHom.ext (RingHom.congr_fun he)
      exact False.elim ((Φ.property σ.val).mp σ.property (he' ▸ σ'.property))
  · intro w
    let σ := w.embedding.toRatAlgHom
    by_cases h : σ ∈ Φ.val
    · exact ⟨⟨σ, h⟩, InfinitePlace.mk_embedding w⟩
    · refine ⟨⟨P.conjEmb σ, (Φ.property _).mpr (by rwa [P.conjEmb_conjEmb])⟩, ?_⟩
      exact (InfinitePlace.mk_conjugate_eq w.embedding).trans (InfinitePlace.mk_embedding w)

/-- The diagonal embedding with coordinates indexed by the chosen CM type. -/
def typeEmbedding : P.F →+* Φ.1 → ℂ :=
  RingHom.pi fun σ ↦ σ.val.toRingHom

theorem typeEmbedding_injective : Function.Injective (typeEmbedding P Φ) := by
  let i := (bottomTypePlaces P Φ).symm (Classical.arbitrary (InfinitePlace P.F))
  exact fun x y h ↦ i.val.injective (congrFun h i)

/-- Real Minkowski coordinates and the coordinates of this CM type agree on the
diagonal field through an invertible real-linear map. -/
theorem exists_mixedEquiv_type :
    ∃ e : mixedEmbedding.mixedSpace P.F ≃L[ℝ] (Φ.val → ℂ),
      ∀ x : P.F, e (mixedEmbedding P.F x) = typeEmbedding P Φ x := by
  let j := bottomTypePlaces P Φ
  let : PlaceEmbedding P.F := ⟨fun w ↦ (j.symm w).val.toRingHom, j.apply_symm_apply⟩
  obtain ⟨e, _, he⟩ := New.exists_mixedEquiv (E := P.F)
  let e' := LinearEquiv.funCongrLeft ℝ ℂ j
  refine ⟨(e.trans e').toContinuousLinearEquiv, fun x ↦ ?_⟩
  ext σ
  change e (mixedEmbedding P.F x) (j σ) = _
  rw [he]
  change (j.symm (j σ)).val x = σ.val x
  rw [j.symm_apply_apply]

/-- The complex period lattice of a fractional ideal in the specified type. -/
def typeIdealLattice (I : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule ℤ (Φ.val → ℂ) :=
  ((I : Submodule (𝓞 P.F) P.F).restrictScalars ℤ).map (typeEmbedding P Φ).toIntAlgHom.toLinearMap

theorem typeIdealLattice_full (I : FractionalIdeal (𝓞 P.F)⁰ P.F) (hI : I ≠ 0) :
    IsFullRankLattice (typeIdealLattice P Φ I) := by
  obtain ⟨e, he⟩ := exists_mixedEquiv_type P Φ
  let U := Units.mk0 I hI
  let L := mixedEmbedding.idealLattice P.F U
  have heq : typeIdealLattice P Φ I = ZLattice.comap ℝ L e.symm.toLinearMap := by
    ext v
    change (∃ x, x ∈ (I : Set P.F) ∧ typeEmbedding P Φ x = v) ↔ e.symm v ∈ L
    rw [mixedEmbedding.mem_idealLattice]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
      rw [← he]
      exact e.toEquiv.eq_symm_apply.symm
  rw [heq]
  constructor

end ERH.Colmez
