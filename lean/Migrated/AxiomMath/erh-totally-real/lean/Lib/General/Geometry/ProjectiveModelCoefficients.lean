import Lib.General.Geometry.ProjectiveSpace
import Lib.General.Geometry.SchemeModelIsomorphism

/-! # Spreading a projective embedding on a proper family

The two projections of the kernel pair of the coordinate map agree on the
complex fibre. Equality descends over finitely many coefficients. Properness
then turns the resulting monomorphism into a closed immersion.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace New.ModelDescent

/-- If two maps over a base agree after extension to an algebra, they agree
after extension to a finitely generated subalgebra. -/
private theorem equal_after_finite_extension {k C : Type} [CommRing k] [CommRing C] [Algebra k C]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [QuasiCompact p] [LocallyOfFiniteType q] (a b : X ⟶ Y) (ha : a ≫ q = p)
    (hb : b ≫ q = p) (hc : pullback.fst p (specMap (algebraMap k C)) ≫ a = pullback.fst _ _ ≫ b) :
    ∃ R : Subalgebra k C, R.FG ∧ pullback.fst p (specMap (algebraMap k R)) ≫ a = pullback.fst _ _ ≫ b := by
  let R₀ : Subalgebra k C := ⊥
  let v := pullback.fst p (specMap (algebraMap k R₀))
  obtain ⟨R, _, fin, eqn⟩ := exists_fg_comp_eq_comp p q R₀ Subalgebra.fg_bot (v ≫ a) (v ≫ b)
    (by simp [ha, v]) (by simp [hb, v]) (by simpa [v] using hc)
  exact ⟨R, fin, by simpa [v] using eqn⟩

/-- Shrink the coefficient algebra until the coordinates separate all points
over the base, including points over nonreduced rings. The target can be any
scheme. -/
theorem exists_mono_coordinates {k C : Type} [CommRing k] [CommRing C] [Algebra k C]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (.of k)) [QuasiCompact p] [LocallyOfFiniteType p]
    (u : X ⟶ Y) [QuasiCompact (prod.lift u p)]
    (separates : Mono (prod.lift (pullback.fst p (specMap (algebraMap k C)) ≫ u) (pullback.snd _ _))) :
    ∃ R : Subalgebra k C, R.FG ∧
      Mono (prod.lift (pullback.fst p (specMap (algebraMap k R)) ≫ u) (pullback.snd _ _)) := by
  let j := prod.lift u p
  let a := pullback.fst j j
  let b := pullback.snd j j
  have hu : a ≫ u = b ≫ u := by
    simpa [a, b, j] using (pullback.condition (f := j) (g := j) =≫ prod.fst)
  have hp : a ≫ p = b ≫ p := by
    simpa [a, b, j] using (pullback.condition (f := j) (g := j) =≫ prod.snd)
  let t := a ≫ p
  let ι := specMap (algebraMap k C)
  let x := pullback.fst t ι
  let y := pullback.snd t ι
  have w : (x ≫ a) ≫ p = y ≫ ι := by rw [Category.assoc]; exact pullback.condition
  let f := pullback.lift (x ≫ a) y w
  let g := pullback.lift (x ≫ b) y (by rw [Category.assoc, ← hp, ← Category.assoc]; exact w)
  have fg : f = g := by
    apply (cancel_mono (prod.lift (pullback.fst p ι ≫ u) (pullback.snd _ _))).mp
    apply prod.hom_ext
    · simp [f, g, hu]
    · simp [f, g]
  have : QuasiCompact t := inferInstanceAs (QuasiCompact (pullback.fst j j ≫ p))
  obtain ⟨R, fin, eqn⟩ := equal_after_finite_extension t p a b rfl hp.symm
    (by simpa [f, g, x, ι] using (fg =≫ pullback.fst p ι))
  let σ := specMap (algebraMap k R)
  let l := pullback.fst p σ
  let r := pullback.snd p σ
  refine ⟨R, fin, ⟨fun c d e ↦ ?_⟩⟩
  have eu : (c ≫ l) ≫ u = (d ≫ l) ≫ u := by simpa [l] using (e =≫ prod.fst)
  have er : c ≫ r = d ≫ r := by simpa [r] using (e =≫ prod.snd)
  have ep : (c ≫ l) ≫ p = (d ≫ l) ≫ p := by
    simp only [Category.assoc, l, pullback.condition]
    exact er =≫ σ
  let pair := pullback.lift (c ≫ l) (d ≫ l) (show (c ≫ l) ≫ j = (d ≫ l) ≫ j from
    prod.hom_ext (by simpa [j] using eu) (by simpa [j] using ep))
  let liftPair := pullback.lift pair (c ≫ r) (show pair ≫ t = (c ≫ r) ≫ σ by
    simp [t, a, pair, l, r, pullback.condition])
  apply pullback.hom_ext
  · have h := liftPair ≫= eqn
    change liftPair ≫ pullback.fst t σ ≫ a = liftPair ≫ pullback.fst t σ ≫ b at h
    rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_snd] at h
    exact h
  · exact er

end New.ModelDescent
