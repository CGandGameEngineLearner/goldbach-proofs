import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Coordinates

open scoped TensorProduct
open MvPolynomial
namespace WRT

variable {R B C κ ι σ : Type} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Fintype κ] [Finite ι] [Finite σ]

variable (b : Module.Basis κ R B) (P : Algebra.Presentation B C ι σ)
    (z : ι → B ⊗[R] MvPolynomial (ι × κ) R)
    (hz : ∀ (i : ι) (j : κ), coord b _ (z i) j = X (i,j))

noncomputable def rel (s : σ × κ) : MvPolynomial (ι × κ) R :=
  coord b _ (aeval z (P.relation s.1)) s.2

set_option maxHeartbeats 400000 in
include hz in
lemma mkMap {D : Type} [CommRing D] [Algebra R D]
    (q : MvPolynomial (ι × κ) R →ₐ[R] D)
    (hq : ∀ s, q (rel b P z s) = 0) :
    ∃ u : C →ₐ[B] B ⊗[R] D, ∀ i j, coord b D (u (P.val i)) j = q (X (i,j)) := by
  let U := (Algebra.TensorProduct.map (AlgHom.id B B) q).comp (aeval z)
  have hu : RingHom.ker (aeval (R := B) P.val).toRingHom ≤ RingHom.ker U.toRingHom := by
    change RingHom.ker (aeval (R := B) P.val) ≤ RingHom.ker U.toRingHom
    rw [← P.ker_eq_ker_aeval_val,
      ← P.span_range_relation_eq_ker, Ideal.span_le, Set.range_subset_iff]
    intro s
    change U (P.relation s) = 0
    apply coord_ext b
    intro j
    rw [coord_zero, show U = (Algebra.TensorProduct.map (AlgHom.id B B) q).comp (aeval z) from rfl, AlgHom.comp_apply, coord_map]
    exact hq (s,j)
  let u := AlgHom.liftOfSurjective (aeval P.val) P.aeval_val_surjective U hu
  refine ⟨u, ?_⟩
  intro i j
  ·
    have he : u (P.val i) = Algebra.TensorProduct.map (AlgHom.id B B) q (z i) := by
      have hh := AlgHom.liftOfSurjective_apply (aeval P.val) P.aeval_val_surjective U hu (X i)
      simp only [aeval_X, U, AlgHom.comp_apply] at hh
      exact hh
    rw [he, coord_map, hz]

set_option maxHeartbeats 400000 in
include hz in
lemma liftMap {L : Type} [CommRing L] [Algebra R L] (g : C →ₐ[B] B ⊗[R] L) :
    ∃ l : MvPolynomial (ι × κ) R →ₐ[R] L, (∀ s, l (rel b P z s) = 0) ∧
      ∀ i j, l (X (i,j)) = coord b L (g (P.val i)) j := by
    let S := MvPolynomial (ι × κ) R
    let l : S →ₐ[R] L := aeval (fun w : ι × κ => coord b L (g (P.val w.1)) w.2)
    have hl (i : ι) (j : κ) : l (X (i,j)) = coord b L (g (P.val i)) j :=
      aeval_X _ _
    have hg : (Algebra.TensorProduct.map (AlgHom.id B B) l).comp (aeval z) =
        g.comp (aeval P.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X]
      apply coord_ext b
      intro j
      rw [coord_map, hz, hl]
    refine ⟨l, ?_, hl⟩
    rintro ⟨s,j⟩
    change l (coord b S (aeval z (P.relation s)) j) = 0
    rw [← coord_map, ← AlgHom.comp_apply, hg, AlgHom.comp_apply,
      P.aeval_val_relation, map_zero, coord_zero]

set_option maxHeartbeats 400000 in
lemma testEq {L : Type} [CommRing L] [Algebra R L] {f g : C →ₐ[B] B ⊗[R] L}
    (hf : ∀ i j, coord b L (f (P.val i)) j = coord b L (g (P.val i)) j) : f = g := by
  have he : f.comp (aeval P.val) = g.comp (aeval P.val) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    exact coord_ext b (hf i)
  exact AlgHom.ext fun x => by
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective x
    exact AlgHom.congr_fun he p

set_option maxHeartbeats 400000 in
theorem rep (b : Module.Basis κ R B) (P : Algebra.Presentation B C ι σ) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.FinitePresentation R D)
      (u : C →ₐ[B] B ⊗[R] D), ∀ (L : Type) [CommRing L] [Algebra R L],
      Function.Bijective (fun f : D →ₐ[R] L =>
        (Algebra.TensorProduct.map (AlgHom.id B B) f).comp u) := by
  classical
  let S := MvPolynomial (ι × κ) R
  let z : ι → B ⊗[R] S := fun i => (coord b S).symm (fun j => X (i,j))
  have hz (i : ι) (j : κ) : coord b S (z i) j = X (i,j) :=
    congrFun ((coord b S).apply_symm_apply _) j
  let a : σ × κ → S := rel b P z
  let I := Ideal.span (Set.range a)
  let D := S ⧸ I
  have hI : I.FG := Submodule.fg_span (Set.finite_range a)
  have hD : Algebra.FinitePresentation R D := Algebra.FinitePresentation.quotient hI
  let q := Ideal.Quotient.mkₐ R I
  obtain ⟨u, hv⟩ := mkMap b P z hz q (fun s => Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span ⟨s, rfl⟩))
  refine ⟨D, inferInstance, inferInstance, hD, u, ?_⟩
  intro L _ _
  constructor
  · intro f g h
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    have hh := congrArg (fun x => coord b L x j) (AlgHom.congr_fun h (P.val i))
    simp only [AlgHom.comp_apply, coord_map] at hh
    exact (congrArg f (hv i j)).symm.trans (hh.trans (congrArg g (hv i j)))
  · intro g
    obtain ⟨l, hl, hg⟩ := liftMap b P z hz g
    have hker : I ≤ RingHom.ker l.toRingHom := by
      rw [show I = Ideal.span (Set.range a) from rfl, Ideal.span_le, Set.range_subset_iff]
      exact hl
    let f : D →ₐ[R] L := Ideal.Quotient.liftₐ I l hker
    refine ⟨f, testEq b P ?_⟩
    intro i j
    simp only [AlgHom.comp_apply, coord_map]
    exact (congrArg f (hv i j)).trans (hg i j)
end WRT
