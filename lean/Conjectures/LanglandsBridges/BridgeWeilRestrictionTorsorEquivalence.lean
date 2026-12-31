import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Sheaf
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Etale
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.SmoothLocal
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.AffineSection

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence : (by
  classical
  exact
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (u : Quiver.Hom Y X),
    AlgebraicGeometry.IsFinite u → AlgebraicGeometry.Flat u →
    AlgebraicGeometry.LocallyOfFinitePresentation u →
    let Site := fun Z : AlgebraicGeometry.Scheme.{0} => Opposite (CategoryTheory.Over Z)
    let J := fun Z => AlgebraicGeometry.Scheme.fpqcTopology.over Z
    let Gr := fun Z => CategoryTheory.Functor (Site Z) GrpCat.{0}
    let Ps := fun Z => CategoryTheory.Functor (Site Z) (Type 0)
    let Act := fun Z (G : Gr Z) (P : Ps Z) =>
      ∀ T : Site Z, P.obj T → G.obj T → P.obj T
    let torsor := fun Z (G : Gr Z) (P : Ps Z) (a : Act Z G P) =>
      CategoryTheory.Presheaf.IsSheaf (J Z) P ∧
      (∀ T x, a T x 1 = x) ∧ (∀ T x g h, a T (a T x g) h = a T x (g*h)) ∧
      (∀ T x y, ∃! g, a T x g = y) ∧
      (∀ (T W : Site Z) (f : Quiver.Hom T W) x g, P.map f (a T x g) = a W (P.map f x) (G.map f g)) ∧
      ∀ T : CategoryTheory.Over Z, ∃ R : CategoryTheory.Sieve T, R ∈ J Z T ∧
        ∀ (W : CategoryTheory.Over Z) (f : Quiver.Hom W T), R f → Nonempty (P.obj (Opposite.op W))
    let eqv := fun Z (G : Gr Z) (P Q : Ps Z) (a : Act Z G P) (b : Act Z G Q)
      (f : CategoryTheory.NatTrans P Q) =>
        ∀ T x g, f.app T (a T x g) = b T (f.app T x) g
    let F := (CategoryTheory.Over.pullback u).op
    ∀ G : Gr Y, CategoryTheory.Presheaf.IsSheaf (J Y) (G.comp (CategoryTheory.forget GrpCat.{0})) →
    (AlgebraicGeometry.Etale u ∨
      (∃ A : CategoryTheory.Over Y, AlgebraicGeometry.Smooth A.hom ∧ AlgebraicGeometry.IsAffineHom A.hom ∧
        Nonempty (CategoryTheory.Iso (G.comp (CategoryTheory.forget GrpCat.{0}))
          (CategoryTheory.yoneda.obj A)))) →
    let H := F.comp G
    let down := fun (P : Ps Y) (a : Act Y G P) => fun T : Site X => a (F.obj T)
    CategoryTheory.Presheaf.IsSheaf (J X) (H.comp (CategoryTheory.forget GrpCat.{0})) ∧
    (∀ (P : Ps Y) (a : Act Y G P), torsor Y G P a → torsor X H (F.comp P) (down P a)) ∧
    (∀ (P Q : Ps Y) (a : Act Y G P) (b : Act Y G Q), torsor Y G P a → torsor Y G Q b →
      ∀ f : CategoryTheory.NatTrans (F.comp P) (F.comp Q),
        eqv X H (F.comp P) (F.comp Q) (down P a) (down Q b) f →
        ∃! g : CategoryTheory.NatTrans P Q, eqv Y G P Q a b g ∧
          ∀ T, g.app (F.obj T) = f.app T) ∧
    ∀ (P : Ps X) (a : Act X H P), torsor X H P a →
      ∃ (Q : Ps Y) (b : Act Y G Q) (e : CategoryTheory.Iso P (F.comp Q)),
        torsor Y G Q b ∧ eqv X H P (F.comp Q) a (down Q b) e.hom) := by
  classical
  intro X Y u hfin hflat hfp Site J Gr Ps Act torsor eqv F G hG hh H down
  refine WRT.shapiro u G hG ?_
  intro P a ha
  have hL := ha.2.2.2.2.2
  rcases hh with het | ⟨A,hs,haff,⟨e⟩⟩
  · exact WRT.etaleLocal u P ha.1 hL
  exact WRT.smoothLocal u P (WRT.affineSection P G a ha A e)
