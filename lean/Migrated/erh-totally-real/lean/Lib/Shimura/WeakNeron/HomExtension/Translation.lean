import Lib.Shimura.WeakNeron.HomExtension.ProperDomain
import Lib.Shimura.WeakNeron.Group.StrictGroup

/-! # Translating the extension domain of an additive generic map -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace New.WeakNeron.HomExtension

variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
    {A B : Over (Spec (.of K))} [AddObj A] [AddObj B]

/-- Transport a local extension along an integral translation. The image of the
translating section extends by properness of the target. -/
theorem defAt_translation (hR : SH R K) (M : Model R A) (N : Model R B)
    [AddObj M.Y] [AddObj N.Y] [IsProper N.Y.hom]
    (p : (Over.map (specMap (algebraMap R K))).obj A ⟶ M.Y)
    (q : (Over.map (specMap (algebraMap R K))).obj B ⟶ N.Y)
    (hp : ModelDescent.AdditiveModelChange _ p) (hq : ModelDescent.AdditiveModelChange _ q)
    (ep : p.left = M.j) (eq : q.left = N.j) (f : A ⟶ B) [IsAdditive f]
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ M.Y) {x : M.Y.left} (hx : DefAt M N f x) :
    DefAt M N f ((translation s).left x) := by
  have := hR.1
  have := hR.2.2.2
  let a := hp.pullSection s
  let b := a ≫ f
  obtain ⟨t, ht, ht'⟩ := lift_point N.Y.hom (b.left ≫ N.j) (𝟙 (Spec (.of R))) (by
    rw [Category.assoc, N.j_hom, Over.w_assoc, Category.comp_id]; rfl)
  let u : 𝟙_ (Over (Spec (.of R))) ⟶ N.Y := Over.homMk t ht
  have hu : hq.pullSection u = b := by
    apply Over.OverMorphism.ext
    apply hq.isPullback.hom_ext
    · rw [hq.pullSection_comp, eq]
      exact ht'
    · exact (Over.w _).trans (Over.w _).symm
  have htr : N.j ≫ (translation u).left = (translation b).left ≫ N.j := by
    rw [← eq, ← hu]
    exact (hq.translation_comp u).symm
  have htr' : M.j ≫ (translation s).left = (transl a).hom.left ≫ M.j := by
    rw [← ep]
    exact (hp.translation_comp s).symm
  have he : f ≫ translation b = (transl a).hom ≫ f := by
    simp [transl, b, comp_add, add_comp]
  have : IsIso (translation s).left := inferInstanceAs (IsIso ((Over.forget _).map (translation s)))
  exact StrictGrp.defAt_transport htr' htr he hx

/-- Over a Henselian DVR with algebraically closed residue field, every additive
generic map extends uniquely between the marked models if the source fibres
are geometrically integral and the target is proper. -/
theorem existsUnique_hom (hR : SH R K) (M : Model R A) (N : Model R B)
    [AddObj M.Y] [AddObj N.Y] [GeometricallyIntegral M.Y.hom] [IsProper N.Y.hom]
    (p : (Over.map (specMap (algebraMap R K))).obj A ⟶ M.Y)
    (q : (Over.map (specMap (algebraMap R K))).obj B ⟶ N.Y)
    (hp : ModelDescent.AdditiveModelChange _ p) (hq : ModelDescent.AdditiveModelChange _ q)
    (ep : p.left = M.j) (eq : q.left = N.j) (f : A ⟶ B) [IsAdditive f] :
    ∃! g : M.Y ⟶ N.Y, M.j ≫ g.left = f.left ≫ N.j := by
  have := hR.1
  have := hR.2.2.2
  obtain ⟨y, hy, hd⟩ := exists_special_domain M N f
  have ho := StrictGrp.isOpen_defAt M N f
  obtain ⟨s, hs⟩ := StrictGrp.exists_section hR M ho.isLocallyClosed ⟨y, hd, hy⟩
  apply existsUnique_extension_of_forall_defAt
  intro x
  by_contra hx
  have hxsp : x ∈ M.sp := by
    by_contra hn
    exact hx (StrictGrp.defAt_generic M N f hn)
  obtain ⟨t, ht⟩ := StrictGrp.exists_section hR M ho.isClosed_compl.isLocallyClosed ⟨x, hx, hxsp⟩
  apply ht
  have H := defAt_translation hR M N p q hp hq ep eq f (t - s) hs
  have e : s ≫ translation (t - s) = t := by simp [comp_add]
  rw [← e]
  exact H

end New.WeakNeron.HomExtension
