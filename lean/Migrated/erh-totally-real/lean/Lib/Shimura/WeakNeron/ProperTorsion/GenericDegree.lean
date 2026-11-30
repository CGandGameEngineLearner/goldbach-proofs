import Lib.Shimura.WeakNeron.ProperTorsion.GenericFieldMap
import Lib.Shimura.WeakNeron.ProperTorsion.TorsionPowers

/-! # Generic degree of a finite étale endomorphism -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.GenericDegree

variable {k : Type} [Field k] {B : Over (Spec (.of k))} [IsIntegral B.left]

theorem kernel_finrank {A : Over (Spec (.of k))} [AddObj B]
    (f : A ⟶ B) [IsFinite f.left] [Etale f.left]
    {D : CommAlgCat k} {j : specOver k D ⟶ A} (h : Variety.IsFiniteKernelRing f D j)
    (x : B.left) : Module.finrank k D = f.left.finrank x := by
  have := h.isClosedImmersion
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  have pb : IsPullback j (toUnit _) f (AddMonObj.zero : 𝟙_ _ ⟶ B) := by
    refine .mk' h.comp_eq_zero (fun _ _ _ eq _ ↦ (cancel_mono j).mp eq) ?_
    intro T a b e
    obtain ⟨z,hz⟩ := h.exists_comp_eq a (by rwa [toUnit_unique b (toUnit T)] at e)
    exact ⟨z,hz,toUnit_unique _ _⟩
  have H : IsPullback j.left (specOver k D).hom f.left (AddMonObj.zero : 𝟙_ _ ⟶ B).left := pb.map (Over.forget _)
  let b : PrimeSpectrum k := ⊥
  have := h.finite
  have := h.flat
  rw [← rankAtStalk_bot]
  refine Eq.trans (Scheme.Hom.finrank_SpecMap_algebraMap k D b).symm
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ H b).trans ?_)
  exact (Scheme.Hom.isLocallyConstant_finrank f.left).apply_eq_of_preconnectedSpace _ _

/-- The cardinality is the generic degree of the actual multiplication map. -/
theorem card_pow_eq_fieldRange_finrank [IsAlgClosed k] [GrpObj B] [IsCommMonObj B]
    [IsProper B.hom] {n : ℕ} (hn : (n : k) ≠ 0) {g : ℕ} (hg : SmoothOfRelativeDimension g B.hom)
    [GeometricallyConnected B.hom] :
    letI := (baseMap B).toAlgebra
    let f := 𝟙 B ^ n
    letI := (TorsionDegree.finite_etale_surjective_pow hg hn).2.2
    Nat.card {a : 𝟙_ _ ⟶ B // a ^ n = 1} =
      Module.finrank (endMap f (generic_eq_of_surjective f.left)).fieldRange B.left.functionField := by
  let := (baseMap B).toAlgebra
  let f := 𝟙 B ^ n
  obtain ⟨hfin,het,hs⟩ := TorsionDegree.finite_etale_surjective_pow hg hn
  let _ := TorsionDegree.additiveGroup B
  obtain ⟨D,j,h⟩ := Variety.exists_finite_kernel_ring (f := f) hfin
  let x := genericPoint B.left
  change Nat.card {a : 𝟙_ _ ⟶ B // a ^ n = 1} = Module.finrank (endMap f (generic_eq_of_surjective f.left)).fieldRange B.left.functionField
  rw [fieldRange_finrank f x, ← kernel_finrank f h x, ← TorsionDegree.finiteKernel_card_eq h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
    change a ^ n = 1 ↔ a ≫ (𝟙 B ^ n) = 1
    rw [MonObj.comp_pow, Category.comp_id])

/-- The image field of the pullback along each iterated multiplication map
has finite index, at least the corresponding power of the given torsion count. -/
theorem finite_and_card_pow_le_finrank [IsAlgClosed k] [GrpObj B] [IsCommMonObj B]
    [IsProper B.hom] [GeometricallyConnected B.hom] {m g : ℕ}
    (hg : SmoothOfRelativeDimension g B.hom) (hm : (m : k) ≠ 0)
    (s : Finset (𝟙_ _ ⟶ B)) (hs : ∀ x ∈ s, x ^ m = 1) (j : ℕ) :
    letI := (baseMap B).toAlgebra
    let n := m^j
    let hn : (n : k) ≠ 0 := by simpa only [n, Nat.cast_pow] using pow_ne_zero j hm
    let f := 𝟙 B ^ n
    letI := (TorsionDegree.finite_etale_surjective_pow hg hn).2.2
    let e := endMap f (generic_eq_of_surjective f.left)
    FiniteDimensional e.fieldRange B.left.functionField ∧
      s.card ^ j ≤ Module.finrank e.fieldRange B.left.functionField := by
  let := (baseMap B).toAlgebra
  let n := m^j
  have hn : (n : k) ≠ 0 := by simpa only [n, Nat.cast_pow] using pow_ne_zero j hm
  let f := 𝟙 B ^ n
  have := (TorsionDegree.finite_etale_surjective_pow hg hn).2.2
  let e := endMap f (generic_eq_of_surjective f.left)
  change FiniteDimensional e.fieldRange B.left.functionField ∧ s.card^j ≤ Module.finrank e.fieldRange B.left.functionField
  have hcard : Nat.card {x : 𝟙_ _ ⟶ B // x ^ n = 1} = Module.finrank e.fieldRange B.left.functionField :=
    card_pow_eq_fieldRange_finrank hn hg
  have := TorsionDegree.finite_pow_torsion hg hn
  have : Nonempty {x : 𝟙_ _ ⟶ B // x ^ n = 1} := ⟨1,one_pow n⟩
  exact ⟨Module.finite_of_finrank_pos (hcard ▸ Nat.card_pos),
    (card_pow_le_torsion hg hm s hs j).trans hcard.le⟩

end New.WeakNeron.ProperTorsion.GenericDegree
