import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Inserter.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Basic

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Modification -/

/-! A fibre of the Hecke correspondence over a fixed curve and tuple of legs.
With groupoid fibres the framing and the Frobenius gluing are isomorphisms.
Both constructions retain morphisms and their stabilizers. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay
open CategoryTheory

variable {B H I Λ : Type*} [Category* B] [Category* H]

/-- B is the fibre of Bun_G, H is the fibre of modifications away from the legs.
A relative position bound can be added independently of a chosen presentation. -/
def Modification (B H : Type*) [Category* B] [Category* H] :=
  (H ⥤ B) × (H ⥤ B)

namespace Modification
variable (M : Modification B H)

abbrev mk
    (source : H ⥤ B) (target : H ⥤ B) : Modification B H :=
  ⟨source, target⟩

abbrev source := M.1
abbrev target := M.2

/-- In the groupoid case a frame identifies the source with the chosen bundle. -/
abbrev AffineGr (b : B) := StructuredArrow b M.source

def endpoint (b : B) : M.AffineGr b ⥤ B :=
  StructuredArrow.proj b M.source ⋙ M.target

def reframe {b b' : B} (e : b ≅ b') : M.AffineGr b ≌ M.AffineGr b' :=
  StructuredArrow.mapIso e

theorem endpoint_reframe {b b' : B} (e : b ≅ b') :
    (M.reframe e).functor ⋙ M.endpoint b' = M.endpoint b := rfl

abbrev Shtuka (Φ : B ⥤ B) := Inserter M.target (M.source ⋙ Φ)

def forget (Φ : B ⥤ B) : M.Shtuka Φ ⥤ H :=
  Inserter.proj _ _

def gluing [IsGroupoid B] (Φ : B ⥤ B) :
    M.forget Φ ⋙ M.target ≅ M.forget Φ ⋙ M.source ⋙ Φ :=
  NatIso.ofComponents (fun z => @asIso B _ _ _ z.hom (IsGroupoid.all_isIso z.hom)) (fun f => Inserter.comm f)

theorem groupoid [IsGroupoid H] (Φ : B ⥤ B) : IsGroupoid (M.Shtuka Φ) where
  all_isIso f := (Inserter.isIso_iff _ _ f).mpr (IsGroupoid.all_isIso _)

theorem finite_inertia (Φ : B ⥤ B) (z : M.Shtuka Φ) [Finite (z.obj ⟶ z.obj)] :
    Finite (z ⟶ z) :=
  Finite.of_injective (fun f : z ⟶ z => f.hom) fun _ _ h => Inserter.hom_ext h

/-- A family of modifications with one closing arrow for each object.
Naturality is precisely the condition on changes of trivialization. -/
def family {T : Type*} [Category* T] (Φ : B ⥤ B) (p : T ⥤ H)
    (close : p ⋙ M.target ≅ p ⋙ M.source ⋙ Φ) : T ⥤ M.Shtuka Φ where
  obj t := { obj := p.obj t, hom := close.hom.app t }
  map f := ⟨p.map f, close.hom.naturality f⟩
  map_id t := Inserter.hom_ext (p.map_id t)
  map_comp f g := Inserter.hom_ext (p.map_comp f g)

theorem family_forget {T : Type*} [Category* T] (Φ : B ⥤ B) (p : T ⥤ H)
    (close : p ⋙ M.target ≅ p ⋙ M.source ⋙ Φ) :
    M.family Φ p close ⋙ M.forget Φ = p := rfl

/-- The Hecke groupoid at the source need not be thin.
The frame removes its source inertia when the source projection is faithful. -/
theorem frame_subsingleton [IsGroupoid B] [M.source.Faithful] {b : B}
    (x y : M.AffineGr b) : Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => StructuredArrow.hom_ext f g (M.source.map_injective ?_)⟩
  have := IsGroupoid.all_isIso x.hom
  exact (cancel_epi x.hom).mp ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)

/-- The identity correspondence gives exactly one arrow between any two frames. -/
theorem identity_fibre [IsGroupoid B] (b : B) (x y : StructuredArrow b (𝟭 B)) :
    Nonempty (Unique (x ⟶ y)) := by
  have := IsGroupoid.all_isIso x.hom
  let f : x ⟶ y := StructuredArrow.homMk (inv x.hom ≫ y.hom) (by simp)
  have : Subsingleton (x ⟶ y) := (Modification.mk (𝟭 B) (𝟭 B)).frame_subsingleton x y
  exact ⟨⟨⟨f⟩, fun _ => Subsingleton.elim _ _⟩⟩

end Modification

/-- The position tuple is invariant along all changes of framing.
The order is supplied by the dominant coweight poset in geometric examples. -/
def Position (H I Λ : Type*) [Category* H] :=
  { value : H → I → Λ // ∀ {x y : H}, (x ⟶ y) → value x = value y }

namespace Position
variable (p : Position H I Λ)

def mk (value : H → I → Λ) (h : ∀ {x y : H}, (x ⟶ y) → value x = value y) :
    Position H I Λ := ⟨value, h⟩

abbrev value := p.1

theorem invariant : ∀ {x y : H}, (x ⟶ y) → p.value x = p.value y := p.2

variable [Preorder Λ]

def bound (μ : I → Λ) : ObjectProperty H := fun h => p.value h ≤ μ

def schubert (M : Modification B H) (b : B) (μ : I → Λ) : ObjectProperty (M.AffineGr b) :=
  fun z => p.bound μ z.right

def bounded (M : Modification B H) (μ : I → Λ) : Modification B (p.bound μ).FullSubcategory :=
  ⟨(p.bound μ).ι ⋙ M.source, (p.bound μ).ι ⋙ M.target⟩

theorem schubert_reframe (M : Modification B H) {b b' : B} (e : b ≅ b')
    (μ : I → Λ) (x : M.AffineGr b) :
    p.schubert M b' μ ((M.reframe e).functor.obj x) ↔ p.schubert M b μ x := Iff.rfl

theorem mono {μ ν : I → Λ} (h : μ ≤ ν) : p.bound μ ≤ p.bound ν :=
  fun _ hx => le_trans hx h

theorem transport {x y : H} (f : x ⟶ y) (μ : I → Λ) : p.bound μ x ↔ p.bound μ y := by
  unfold bound
  rw [p.invariant f]

end Position
end RelayProof.ForAll.LanglandsGaloisGeo.Relay
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Descent -/

/-! Descent of a twisted modification. A change of presentation is allowed to
commute with both legs up to specified natural isomorphisms. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay
open CategoryTheory

namespace Gluing
variable {H B H' B' : Type*} [Category* H] [Category* B] [Category* H'] [Category* B']
  {F G : H ⥤ B} {F' G' : H' ⥤ B'} {E : H ⥤ H'} {D : B ⥤ B'}
  (a : E ⋙ F' ≅ F ⋙ D) (b : E ⋙ G' ≅ G ⋙ D)

def link (z : Inserter F G) : F'.obj (E.obj z.obj) ⟶ G'.obj (E.obj z.obj) :=
  a.hom.app z.obj ≫ D.map z.hom ≫ b.inv.app z.obj

theorem square {z w : Inserter F G} (f : z.obj ⟶ w.obj) :
    F'.map (E.map f) ≫ link a b w = link a b z ≫ G'.map (E.map f) ↔
      D.map (F.map f ≫ w.hom) = D.map (z.hom ≫ G.map f) := by
  have ha : F'.map (E.map f) ≫ a.hom.app w.obj =
      a.hom.app z.obj ≫ D.map (F.map f) := a.hom.naturality f
  have hb : b.inv.app z.obj ≫ G'.map (E.map f) =
      D.map (G.map f) ≫ b.inv.app w.obj := (b.inv.naturality f).symm
  unfold link
  rw [← Category.assoc, ha, Category.assoc, Category.assoc, Category.assoc, hb]
  simp only [Functor.map_comp, cancel_epi]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]

def compare : Inserter F G ⥤ Inserter F' G' where
  obj z := { obj := E.obj z.obj, hom := link a b z }
  map f := ⟨E.map f.hom, (square a b f.hom).mpr (congrArg D.map f.comm)⟩
  map_id z := Inserter.hom_ext (E.map_id z.obj)
  map_comp f g := Inserter.hom_ext (E.map_comp f.hom g.hom)

/-- An equivalence on modifications and fully faithful descent on bundles suffice. -/
theorem comparison [E.IsEquivalence] [D.Full] [D.Faithful] :
    (compare a b).IsEquivalence where
  faithful := by
    refine ⟨fun {z w} f g h => Inserter.hom_ext (E.map_injective ?_)⟩
    exact congrArg (fun u : (compare a b).obj z ⟶ (compare a b).obj w => u.hom) h
  full := by
    refine ⟨fun {z w} f => ?_⟩
    obtain ⟨u, hu⟩ := E.map_surjective (show E.obj z.obj ⟶ E.obj w.obj from f.hom)
    have h : F.map u ≫ w.hom = z.hom ≫ G.map u := by
      apply D.map_injective
      rw [← square a b, hu]
      exact f.comm
    exact ⟨⟨u, h⟩, Inserter.hom_ext hu⟩
  essSurj := by
    refine ⟨fun y => ?_⟩
    let x := E.objPreimage y.obj
    let e : E.obj x ≅ y.obj := E.objObjPreimageIso y.obj
    let t : D.obj (F.obj x) ⟶ D.obj (G.obj x) :=
      a.inv.app x ≫ F'.map e.hom ≫ y.hom ≫ G'.map e.inv ≫ b.hom.app x
    let z : Inserter F G := { obj := x, hom := D.preimage t }
    refine ⟨z, ⟨Inserter.mkIso e ?_⟩⟩
    change F'.map e.hom ≫ y.hom =
      (a.hom.app x ≫ D.map (D.preimage t) ≫ b.inv.app x) ≫ G'.map e.hom
    rw [D.map_preimage]
    simp [t, ← G'.map_comp]

end Gluing

/-- Bun_G is supplied as a groupoid-valued pseudofunctor on a chosen site.
The curve, group, level and moduli interpretation belong to the realization. -/
abbrev BunG {T : Type*} [Category* T] (F : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat)
    (U : T) := (F.obj (.mk (Opposite.op U)) : Type _)

/-- For a cover, global Shtukas are equivalent to compatible local modifications
with the gluing arrow in bundle descent data. Descent of the two underlying stacks
and comparison of the endpoint functors are separate geometric inputs. -/
def shtukaDescent {T I : Type*} [Category* T] {J : GrothendieckTopology T} {U : T}
    {V : I → T} (f : ∀ i, V i ⟶ U) (hf : Sieve.ofArrows V f ∈ J U)
    (B H : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat) [B.IsStack J] [H.IsStack J]
    (M : Modification (BunG B U) (BunG H U)) (Φ : BunG B U ⥤ BunG B U)
    (L R : H.DescentData f ⥤ B.DescentData f)
    (a : H.toDescentData f ⋙ L ≅ M.target ⋙ B.toDescentData f)
    (b : H.toDescentData f ⋙ R ≅ (M.source ⋙ Φ) ⋙ B.toDescentData f) :
    M.Shtuka Φ ≌ Inserter L R := by
  letI := H.isEquivalence_toDescentData f hf
  letI := B.isEquivalence_toDescentData f hf
  letI := Gluing.comparison a b
  exact (Gluing.compare a b).asEquivalence

end RelayProof.ForAll.LanglandsGaloisGeo.Relay

/-- Descent commutes with forgetting the Frobenius gluing arrow. The two
local endpoint functors can be compared by isomorphisms. -/
theorem RelayProof.ForAll.LanglandsGaloisGeo.Relay.twisted_descent :
    open CategoryTheory in
    ∀ (T I : Type) [SmallCategory T] (J : GrothendieckTopology T) (U : T)
      (V : I → T) (f : ∀ i, V i ⟶ U)
      (B H : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat.{0, 0}) [B.IsStack J] [H.IsStack J]
      (s t : (H.obj (.mk (Opposite.op U)) : Type) ⥤ (B.obj (.mk (Opposite.op U)) : Type))
      (Φ : (B.obj (.mk (Opposite.op U)) : Type) ⥤ (B.obj (.mk (Opposite.op U)) : Type))
      (L R : H.DescentData f ⥤ B.DescentData f)
      (_a : H.toDescentData f ⋙ L ≅ t ⋙ B.toDescentData f)
      (_b : H.toDescentData f ⋙ R ≅ (s ⋙ Φ) ⋙ B.toDescentData f),
    Sieve.ofArrows V f ∈ J U →
    ∃ e : Inserter t (s ⋙ Φ) ≌ Inserter L R,
      e.functor ⋙ Inserter.proj L R = Inserter.proj t (s ⋙ Φ) ⋙ H.toDescentData f := by
  intro T I _ J U V f B H _ _ s t Φ L R a b cover
  exact ⟨RelayProof.ForAll.LanglandsGaloisGeo.Relay.shtukaDescent f cover B H (.mk s t) Φ L R a b, rfl⟩
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Rotation -/

/-! Two successive modifications and Frobenius at one leg. The first modification
moves to the end, with its two comparison isomorphisms kept in the formula. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay
open CategoryTheory

variable {B H K : Type*} [Category* B] [Category* H] [Category* K]

/-- Lift of the base Frobenius to one bounded Hecke correspondence. -/
def Frobenius (M : Modification B H) (Φ : B ⥤ B) :=
  Σ lift : H ⥤ H, (lift ⋙ M.source ≅ M.source ⋙ Φ) × (lift ⋙ M.target ≅ M.target ⋙ Φ)

namespace Frobenius
variable {M : Modification B H} {Φ : B ⥤ B} (F : Frobenius M Φ)

def mk (lift : H ⥤ H) (src : lift ⋙ M.source ≅ M.source ⋙ Φ)
    (dst : lift ⋙ M.target ≅ M.target ⋙ Φ) : Frobenius M Φ :=
  ⟨lift, src, dst⟩

abbrev lift := F.1
abbrev src : F.lift ⋙ M.source ≅ M.source ⋙ Φ := F.2.1
abbrev dst : F.lift ⋙ M.target ≅ M.target ⋙ Φ := F.2.2

end Frobenius

namespace Modification
variable (M : Modification B H) (N : Modification B K) (Φ : B ⥤ B)

/-- The two links have types t₁ → s₂ and t₂ → Φ s₁ respectively. -/
abbrev Chain := Inserter (M.target.prod N.target)
  (CategoryTheory.Prod.swap H K ⋙ N.source.prod (M.source ⋙ Φ))

end Modification

namespace Frobenius
variable {M : Modification B H} {N : Modification B K} {Φ : B ⥤ B}
  (F : Frobenius M Φ) (E : Frobenius N Φ)

def rotateObj (z : M.Chain N Φ) : N.Chain M Φ where
  obj := (z.obj.2, F.lift.obj z.obj.1)
  hom := ⟨z.hom.2 ≫ F.src.inv.app z.obj.1, F.dst.hom.app z.obj.1 ≫ Φ.map z.hom.1⟩

def rotate (N : Modification B K) : M.Chain N Φ ⥤ N.Chain M Φ where
  obj := F.rotateObj
  map {x y} f := by
    have a : M.target.map f.hom.1 ≫ y.hom.1 = x.hom.1 ≫ N.source.map f.hom.2 :=
      congrArg Prod.fst f.comm
    have b : N.target.map f.hom.2 ≫ y.hom.2 = x.hom.2 ≫ Φ.map (M.source.map f.hom.1) :=
      congrArg Prod.snd f.comm
    refine ⟨⟨f.hom.2, F.lift.map f.hom.1⟩, CategoryTheory.Prod.hom_ext ?_ ?_⟩
    · change N.target.map f.hom.2 ≫ y.hom.2 ≫ F.src.inv.app y.obj.1 =
        (x.hom.2 ≫ F.src.inv.app x.obj.1) ≫ M.source.map (F.lift.map f.hom.1)
      rw [← Category.assoc, b, Category.assoc, Category.assoc]
      exact congrArg (x.hom.2 ≫ ·) (F.src.inv.naturality _)
    · change M.target.map (F.lift.map f.hom.1) ≫ F.dst.hom.app y.obj.1 ≫ Φ.map y.hom.1 =
        (F.dst.hom.app x.obj.1 ≫ Φ.map x.hom.1) ≫ Φ.map (N.source.map f.hom.2)
      have d : M.target.map (F.lift.map f.hom.1) ≫ F.dst.hom.app y.obj.1 =
          F.dst.hom.app x.obj.1 ≫ Φ.map (M.target.map f.hom.1) := F.dst.hom.naturality _
      rw [← Category.assoc, d, Category.assoc, Category.assoc, ← Φ.map_comp, a, Φ.map_comp]
  map_id x := Inserter.hom_ext (CategoryTheory.Prod.hom_ext rfl (F.lift.map_id _))
  map_comp f g := Inserter.hom_ext (CategoryTheory.Prod.hom_ext rfl (F.lift.map_comp _ _))

/-- Both original links are acted upon after two rotations. -/
theorem two_links (z : M.Chain N Φ) :
    ((F.rotate N ⋙ E.rotate M).obj z).hom =
      (F.dst.hom.app z.obj.1 ≫ Φ.map z.hom.1 ≫ E.src.inv.app z.obj.2,
        E.dst.hom.app z.obj.2 ≫ Φ.map z.hom.2 ≫ Φ.map (F.src.inv.app z.obj.1)) := by
  apply CategoryTheory.Prod.hom_ext
  · exact Category.assoc _ _ _
  · change E.dst.hom.app z.obj.2 ≫ Φ.map (z.hom.2 ≫ F.src.inv.app z.obj.1) = _
    rw [Φ.map_comp]

theorem two_arrows {x y : M.Chain N Φ} (f : x ⟶ y) :
    ((F.rotate N ⋙ E.rotate M).map f).hom =
      (F.lift.map f.hom.1, E.lift.map f.hom.2) := rfl

end Frobenius
end RelayProof.ForAll.LanglandsGaloisGeo.Relay
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six -/

/-! A 1-categorical interface for a stratified Hecke transform.
All pairs of adjoints and every exchange square are explicit parameters. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six
open CategoryTheory CategoryTheory.MonoidalCategory

variable {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]

/-- Pull, tensor with the kernel, and push with proper support. -/
def transform [MonoidalCategory Z] (pull : X ⥤ Z) (K : Z) (shriek : Z ⥤ Y) : X ⥤ Y :=
  pull ⋙ tensorLeft K ⋙ shriek

/-- The other three functors are forced by adjunction. Only K needs to be closed. -/
def adjunction [MonoidalCategory Z] {pull : X ⥤ Z} {push : Z ⥤ X}
    {shriek : Z ⥤ Y} {exceptional : Y ⥤ Z}
    (star : pull ⊣ push) (K : Z) [Closed K] (bang : shriek ⊣ exceptional) :
    transform pull K shriek ⊣ exceptional ⋙ ihom K ⋙ push :=
  star.comp ((ihom.adjunction K).comp bang)

section Test
variable {I : Type*} {D : I → Type*} [∀ i, Category (D i)] {r : ∀ i, Y ⥤ D i}

/-- Test on each stratum and only on the chosen subcategory of coefficients. -/
theorem restricted_iff (detect : JointlyReflectIsomorphisms r) {F G : X ⥤ Y}
    (α : F ⟶ G) (w : Z ⥤ X) :
    IsIso (Functor.whiskerLeft w α) ↔
      ∀ i z, IsIso ((r i).map (α.app (w.obj z))) := by
  constructor
  · intro h i z
    have h' : IsIso (α.app (w.obj z)) := by
      change IsIso ((Functor.whiskerLeft w α).app z)
      infer_instance
    infer_instance
  · intro h
    have : ∀ z, IsIso ((Functor.whiskerLeft w α).app z) := fun z =>
      (detect.isIso_iff (α.app (w.obj z))).mpr (fun i => h i z)
    exact NatIso.isIso_of_isIso_app _

end Test

section Exchange
variable {X' Y' : Type*} [Category* X'] [Category* Y']
  {u : X ⥤ X'} {uStar : X' ⥤ X} {v : Y ⥤ Y'} {vStar : Y' ⥤ Y}
  {f : X ⥤ Y} {g : X' ⥤ Y'} (a : u ⊣ uStar) (b : v ⊣ vStar)
  (cell : TwoSquare uStar g f vStar)
  {I : Type*} {D : I → Type*} [∀ i, Category (D i)] {r : ∀ i, Y' ⥤ D i}

/-- The specified mixed square determines the actual base change map. -/
def exchange : f ⋙ v ⟶ u ⋙ g := (mateEquiv a b).symm cell

def baseChange (detect : JointlyReflectIsomorphisms r) (w : Z ⥤ X)
    (localIso : ∀ i z, IsIso ((r i).map ((exchange a b cell).app (w.obj z)))) :
    w ⋙ f ⋙ v ≅ w ⋙ u ⋙ g := by
  letI := (restricted_iff detect (exchange a b cell) w).mpr localIso
  exact asIso (Functor.whiskerLeft w (exchange a b cell))

/-- The comparison is the specified mate, even after restriction to a stratum.
This equality prevents replacing it by an unrelated isomorphism. -/
theorem baseChange_unit (detect : JointlyReflectIsomorphisms r) (w : Z ⥤ X)
    (localIso : ∀ i z, IsIso ((r i).map ((exchange a b cell).app (w.obj z)))) (z : Z) :
    b.unit.app (f.obj (w.obj z)) ≫ vStar.map ((baseChange a b cell detect w localIso).hom.app z) =
      f.map (a.unit.app (w.obj z)) ≫ cell.app (u.obj (w.obj z)) :=
  (unit_mateEquiv_symm a b cell _).symm

end Exchange
end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Detection -/

/-! Detect missing and repeated points in a finite exchange map. A single
nonzero constant coefficient suffices, without any dimension hypothesis. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six
open CategoryTheory CategoryTheory.Limits

variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
  {I J : Type} [Finite I] [Finite J] (T : D) (r : J → I)

def rowMap : (⨁ fun _ : I => T) ⟶ (⨁ fun _ : J => T) :=
  biproduct.lift (fun j => biproduct.π (fun _ : I => T) (r j))

theorem row_proj (j : J) : rowMap T r ≫ biproduct.π (fun _ : J => T) j =
    biproduct.π (fun _ : I => T) (r j) :=
  biproduct.lift_π _ _

variable (nonzero : 𝟙 T ≠ 0)

include nonzero in
theorem no_duplicates [Epi (rowMap T r)] : Function.Injective r := by
  intro a b h
  by_contra ne
  have e : biproduct.π (fun _ : J => T) a = biproduct.π (fun _ : J => T) b := by
    apply (cancel_epi (rowMap T r)).mp
    rw [row_proj, row_proj, h]
  apply nonzero
  exact (biproduct.ι_π_self (fun _ : J => T) a).symm.trans
    ((congrArg (fun f => biproduct.ι (fun _ : J => T) a ≫ f) e).trans
      (biproduct.ι_π_ne _ ne))

include nonzero in
theorem no_omissions [Mono (rowMap T r)] : Function.Surjective r := by
  intro i
  by_contra missing
  have e : biproduct.ι (fun _ : I => T) i = 0 := by
    apply (cancel_mono (rowMap T r)).mp
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, row_proj, biproduct.ι_π_ne _ (fun h => missing ⟨j, h.symm⟩),
      zero_comp, zero_comp]
  apply nonzero
  exact (biproduct.ι_π_self (fun _ : I => T) i).symm.trans (by rw [e, zero_comp])

include nonzero in
theorem row_iso_iff : IsIso (rowMap T r) ↔ Function.Bijective r := by
  constructor
  · intro _
    exact ⟨no_duplicates T r nonzero, no_omissions T r nonzero⟩
  · intro h
    exact (biproduct.reindex (Equiv.ofBijective r h) (fun _ : I => T)).isIso_inv

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake -/

/-! A split generation criterion for the one-categorical Satake functor.
The tensor structure, faithfulness, generation and Hom calculations are inputs.
The criterion is intended for a semisimple heart or a separately justified split case. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Preadditive

variable {C D I : Type*} [Category* C] [Category* D]

/-- Split the inverse image of the actual idempotent supplied by the target retract. -/
theorem retract_image [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful]
    {Y : D} {X : C} (r : Retract Y (F.obj X)) : F.essImage Y := by
  let p := F.preimage (r.r ≫ r.i)
  have hp : F.map p = r.r ≫ r.i := F.map_preimage _
  have idem : p ≫ p = p := by
    apply F.map_injective
    rw [F.map_comp, hp]
    simp
  obtain ⟨Z, i, e, a, b⟩ := IsIdempotentComplete.idempotents_split X p idem
  have hb : F.map e ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, b, hp]
  refine ⟨Z, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map e, ?_, ?_⟩⟩⟩
  · calc
      _ = F.map i ≫ (r.r ≫ r.i) ≫ F.map e := by simp only [Category.assoc]
      _ = _ := by rw [← hb, ← F.map_comp, ← F.map_comp, ← F.map_comp]; simp [a]
  · rw [Category.assoc, ← Category.assoc (F.map e), hb]
    simp

section Sums
variable [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  (F : C ⥤ D) [F.Additive] (T : I → C)

/-- The empty sum is permitted. No semisimplicity of an ambient derived category is used. -/
def Generates (T : I → C) : Prop :=
  ∀ X, ∃ n, ∃ w : Fin n → I, Nonempty (Retract X (⨁ (T ∘ w)))

theorem generates_decomposition (h : Generates T) (X : C) :
    ∃ n, ∃ w : Fin n → I, ∃ p : ∀ i, X ⟶ T (w i), ∃ q : ∀ i, T (w i) ⟶ X,
      ∑ i, p i ≫ q i = 𝟙 X := by
  obtain ⟨n, w, ⟨r⟩⟩ := h X
  refine ⟨n, w, fun i => r.i ≫ biproduct.π (T ∘ w) i,
    fun i => biproduct.ι (T ∘ w) i ≫ r.r, ?_⟩
  have e := congrArg (fun f => r.i ≫ f ≫ r.r) (biproduct.total (f := T ∘ w))
  simpa only [sum_comp, comp_sum, Category.assoc, Category.id_comp, r.retract] using e

omit [HasFiniteBiproducts D] in
/-- Surjectivity is needed on pairs of generators alone. -/
theorem full_of_generators (h : Generates T)
    (lift : ∀ i j, Function.Surjective (F.map (X := T i) (Y := T j))) : F.Full := by
  constructor
  intro X Y f
  obtain ⟨n, u, p, q, hx⟩ := generates_decomposition T h X
  obtain ⟨m, v, a, b, hy⟩ := generates_decomposition T h Y
  choose g hg using fun i j => lift (u i) (v j) (F.map (q i) ≫ f ≫ F.map (a j))
  let t (i : Fin n) := ∑ j, g i j ≫ b j
  have ht (i : Fin n) : F.map (t i) = F.map (q i) ≫ f := by
    calc
      _ = (F.map (q i) ≫ f) ≫ F.map (∑ j, a j ≫ b j) := by
        simp only [t, F.map_sum, F.map_comp, hg, comp_sum, Category.assoc]
      _ = _ := by rw [hy, F.map_id, Category.comp_id]
  refine ⟨∑ i, p i ≫ t i, ?_⟩
  calc
    _ = F.map (∑ i, p i ≫ q i) ≫ f := by
      simp only [F.map_sum, F.map_comp, ht, sum_comp, Category.assoc]
    _ = _ := by rw [hx, F.map_id, Category.id_comp]

theorem essentially_surjective [IsIdempotentComplete C] [F.Full] [F.Faithful]
    (V : I → D) (matchObj : ∀ i, F.obj (T i) ≅ V i) (h : Generates V) : F.EssSurj := by
  constructor
  intro Y
  obtain ⟨n, w, ⟨r⟩⟩ := h Y
  let e : F.obj (⨁ (T ∘ w)) ≅ ⨁ (V ∘ w) :=
    F.mapBiproduct _ ≪≫ biproduct.mapIso (fun i => matchObj (w i))
  exact retract_image F (r.trans (Retract.ofIso e.symm))

end Sums

variable [MonoidalCategory C] [MonoidalCategory D]

def word (T : I → C) : List I → C
  | [] => 𝟙_ C
  | i :: w => T i ⊗ word T w

def onWords (F : C ⥤ D) [F.Monoidal] {T : I → C} {V : I → D}
    (e : ∀ i, F.obj (T i) ≅ V i) : ∀ w, F.obj (word T w) ≅ word V w
  | [] => (Functor.Monoidal.εIso F).symm
  | i :: w => (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso (e i) (onWords F e w)

variable [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  [IsIdempotentComplete C]

/-- For geometric Satake, T labels the IC objects and V their highest weight images.
The functor retains its given tensor structure. Symmetry is a further geometric input. -/
theorem equivalence (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Faithful]
    {T : I → C} {V : I → D} (e : ∀ i, F.obj (T i) ≅ V i)
    (source : Generates (word T)) (target : Generates (word V))
    (lift : ∀ u v, Function.Surjective (F.map (X := word T u) (Y := word T v))) :
    F.IsEquivalence := by
  have := full_of_generators F _ source lift
  exact ⟨inferInstance, inferInstance, essentially_surjective F _ _ (onWords F e) target⟩

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake

/-- A test for the underlying equivalence on arbitrary split generators.
For tensor words the image isomorphisms come from the monoidal constraints. -/
theorem RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake.split_iff :
    open CategoryTheory CategoryTheory.Limits in
    ∀ (C D I : Type) [SmallCategory C] [SmallCategory D]
      [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
      [IsIdempotentComplete C] (F : C ⥤ D) [F.Additive] [F.Faithful]
      (T : I → C) (V : I → D) (_e : ∀ i, F.obj (T i) ≅ V i),
    (∀ X, ∃ n, ∃ u : Fin n → I, Nonempty (Retract X (⨁ (T ∘ u)))) →
    (∀ Y, ∃ n, ∃ v : Fin n → I, Nonempty (Retract Y (⨁ (V ∘ v)))) →
    (F.IsEquivalence ↔ ∀ i j, Function.Surjective (F.map (X := T i) (Y := T j))) := by
  intro C D I _ _ _ _ _ _ _ F _ _ T V e source target
  constructor
  · intro h i j
    exact F.map_surjective
  · intro lift
    have := RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake.full_of_generators F T source lift
    exact ⟨inferInstance, inferInstance,
      RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake.essentially_surjective F T V e target⟩
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Braiding -/

/-! A prescribed braiding on the source must pass a separate compatibility test.
The test is local to pairs of split generators. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Preadditive CategoryTheory.Functor.LaxMonoidal CategoryTheory.BraidedCategory

variable {C D I : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Monoidal]

def PreservesSwap (X Y : C) : Prop :=
  μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X

theorem swap_after {X Y W Z : C} (i : W ⟶ X) (j : Z ⟶ Y) (h : PreservesSwap F W Z) :
    (F.map i ⊗ₘ F.map j) ≫ μ F X Y ≫ F.map (β_ X Y).hom =
      (F.map i ⊗ₘ F.map j) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  unfold PreservesSwap at h
  rw [μ_natural_assoc, ← F.map_comp, braiding_naturality, F.map_comp, ← Category.assoc, h,
    braiding_naturality_assoc, μ_natural, Category.assoc]

variable [Preadditive C] [HasFiniteBiproducts C] [Preadditive D] [MonoidalPreadditive D]
  [F.Additive] {T : I → C} (gen : Generates T)

include gen in
theorem swap_iff : (∀ X Y, PreservesSwap F X Y) ↔ ∀ i j, PreservesSwap F (T i) (T j) := by
  refine ⟨fun h i j => h (T i) (T j), ?_⟩
  intro test X Y
  obtain ⟨n, u, p, q, hx⟩ := generates_decomposition _ gen X
  obtain ⟨m, v, a, b, hy⟩ := generates_decomposition _ gen Y
  let l := μ F X Y ≫ F.map (β_ X Y).hom
  let r := (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
  have step (i : Fin n) (j : Fin m) :
      (F.map (p i ≫ q i) ⊗ₘ F.map (a j ≫ b j)) ≫ l =
        (F.map (p i ≫ q i) ⊗ₘ F.map (a j ≫ b j)) ≫ r := by
    rw [F.map_comp, F.map_comp, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
    exact congrArg ((F.map (p i) ⊗ₘ F.map (a j)) ≫ ·)
      (swap_after F (q i) (b j) (test (u i) (v j)))
  have e : (F.map (∑ i, p i ≫ q i) ⊗ₘ F.map (∑ j, a j ≫ b j)) ≫ l =
      (F.map (∑ i, p i ≫ q i) ⊗ₘ F.map (∑ j, a j ≫ b j)) ≫ r := by
    simp only [F.map_sum, sum_tensor, tensor_sum, sum_comp, step]
  rw [hx, hy, F.map_id, F.map_id, id_tensorHom_id, Category.id_comp, Category.id_comp] at e
  exact e

/-- The supplied monoidal structure is retained. Install this evidence
only in the scope where the chosen geometric compatibility is available. -/
abbrev braided (test : ∀ i j, PreservesSwap F (T i) (T j)) (h : Generates T) :
    F.Braided where
  braided := (swap_iff F h).mpr test

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weights -/

/-! Pointwise weight estimates for complex realizations of Frobenius.
The input is a bound on eigenvalues, after choosing a coefficient embedding.
No diagonalization or purity of a geometric object is presumed. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil
open Module
open scoped TensorProduct

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {q : ℝ} {w z : ℤ} {A : Module.End ℂ V} {B : Module.End ℂ W}

def WeightLE (q : ℝ) (w : ℤ) (A : Module.End ℂ V) : Prop :=
  ∀ α, A.HasEigenvalue α → ‖α‖ ≤ q ^ ((w : ℝ) / 2)

def moment (A : Module.End ℂ V) (n : ℕ) : ℂ := LinearMap.trace ℂ V (A ^ n)

theorem invariant {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : V ≃ₗ[ℂ] E) (n : ℕ) :
    moment (e.conj A) n = moment A n := by
  change LinearMap.trace ℂ E ((e.conjAlgEquiv ℂ A) ^ n) = _
  rw [← map_pow]
  exact LinearMap.trace_conj' (A ^ n) e

variable [FiniteDimensional ℂ V]

theorem moment_bound (hp : WeightLE q w A) (n : ℕ) :
    ‖moment A n‖ ≤ (finrank ℂ V : ℝ) * (q ^ ((w : ℝ) / 2)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [moment, LinearMap.trace_one]
  have split := IsAlgClosed.splits (A ^ n).charpoly
  rw [moment, End.trace_eq_sum_roots_charpoly_of_splits split]
  refine (norm_multiset_sum_le _).trans ?_
  have h (α : ℂ) (ha : α ∈ (A ^ n).charpoly.roots) :
      ‖α‖ ≤ (q ^ ((w : ℝ) / 2)) ^ n := by
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← End.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_pos A hn] at ha
    obtain ⟨β, hb, rfl⟩ := ha
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp β (End.hasEigenvalue_iff_mem_spectrum.mpr hb)) _
  have e := Multiset.sum_map_le_sum_map (fun x : ℂ => ‖x‖)
    (fun _ => (q ^ ((w : ℝ) / 2)) ^ n) h
  rwa [Multiset.map_const', Multiset.sum_replicate, ← split.natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree, nsmul_eq_mul] at e

variable [FiniteDimensional ℂ W]

theorem tensor (A : Module.End ℂ V) (B : Module.End ℂ W) (n : ℕ) :
    moment (TensorProduct.map A B) n = moment A n * moment B n := by
  unfold moment
  rw [TensorProduct.map_pow, LinearMap.trace_tensorProduct']

theorem fusion_bound (hq : 0 < q) (ha : WeightLE q w A) (hb : WeightLE q z B) (n : ℕ) :
    ‖moment (TensorProduct.map A B) n‖ ≤
      (finrank ℂ V : ℝ) * (finrank ℂ W : ℝ) * (q ^ (((w + z : ℤ) : ℝ) / 2)) ^ n := by
  rw [tensor, norm_mul, Int.cast_add, add_div, Real.rpow_add hq, mul_pow, mul_mul_mul_comm]
  exact mul_le_mul (moment_bound ha n) (moment_bound hb n) (norm_nonneg _)
    ((norm_nonneg _).trans (moment_bound ha n))

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil

/-- Trace and weight bound for tensor products, including power zero and
endomorphisms with nontrivial nilpotent part. -/
theorem RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil.tensor_traces :
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (A : Module.End ℂ V)
      (B : Module.End ℂ W) (q : ℝ) (w z : ℤ),
    0 < q → (∀ α, A.HasEigenvalue α → ‖α‖ ≤ q ^ ((w : ℝ) / 2)) →
    (∀ β, B.HasEigenvalue β → ‖β‖ ≤ q ^ ((z : ℝ) / 2)) →
    ∀ n : ℕ, let t := LinearMap.trace ℂ (TensorProduct ℂ V W) ((TensorProduct.map A B) ^ n)
    t = LinearMap.trace ℂ V (A ^ n) * LinearMap.trace ℂ W (B ^ n) ∧
      ‖t‖ ≤ (Module.finrank ℂ V : ℝ) * (Module.finrank ℂ W : ℝ) *
        (q ^ (((w + z : ℤ) : ℝ) / 2)) ^ n := by
  intro V W _ _ _ _ _ _ A B q w z hq ha hb n
  exact ⟨RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil.tensor A B n,
    RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil.fusion_bound (w := w) (z := z) (A := A) (B := B) hq ha hb n⟩
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Fiber -/

/-! The tensor constraint of the actual fibre functor transports endomorphisms.
This applies to a category equipped with Weil structures and to its tensor words. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake
open CategoryTheory CategoryTheory.MonoidalCategory Weil
open scoped TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{0} ℂ) [F.Monoidal] {X Y : C} (a : X ⟶ X) (b : Y ⟶ Y)

def comparison (X Y : C) :
    ((F.obj X) ⊗[ℂ] (F.obj Y)) ≃ₗ[ℂ] F.obj (X ⊗ Y) :=
  (Functor.Monoidal.μIso F X Y).toLinearEquiv

theorem transport :
    (F.map (a ⊗ₘ b)).hom = (comparison F X Y).conj
      (TensorProduct.map (F.map a).hom (F.map b).hom) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (comparison F X Y).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F a b).symm x

variable [FiniteDimensional ℂ (F.obj X)] [FiniteDimensional ℂ (F.obj Y)]

theorem convolution (n : ℕ) :
    moment (F.map (a ⊗ₘ b)).hom n =
      moment (F.map a).hom n * moment (F.map b).hom n := by
  rw [transport, Weil.invariant, Weil.tensor]

theorem convolution_bound {q : ℝ} {w z : ℤ} (hq : 0 < q)
    (ha : WeightLE q w (F.map a).hom) (hb : WeightLE q z (F.map b).hom) (n : ℕ) :
    ‖moment (F.map (a ⊗ₘ b)).hom n‖ ≤
      (Module.finrank ℂ (F.obj X) : ℝ) * (Module.finrank ℂ (F.obj Y) : ℝ) *
        (q ^ (((w + z : ℤ) : ℝ) / 2)) ^ n := by
  rw [transport, Weil.invariant]
  exact fusion_bound hq ha hb n

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Character -/

/-! A trace with values in the group ring of the coweight lattice.
Weights need not be distinct. Only the graded bases are finite. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Character
open AddMonoidAlgebra
open scoped Kronecker

variable {Λ R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
  (u : I → Λ) (v : J → Λ)

def series (A : Matrix I I R) : AddMonoidAlgebra R Λ :=
  ∑ i, single (u i) (A i i)

/-- The coefficient is the whole diagonal block trace. -/
theorem coefficient (A : Matrix I I R) (μ : Λ) [DecidableEq Λ] :
    (series u A).coeff μ =
      (A.submatrix (fun i : {i // u i = μ} => i.val) (fun i : {i // u i = μ} => i.val)).trace := by
  simp only [series, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [← Finset.sum_filter (fun i => u i = μ) (fun i => A i i)]
  exact Finset.sum_subtype _ (fun i => by simp) (fun i => A i i)

theorem fusion [AddCommGroup Λ] (A : Matrix I I R) (B : Matrix J J R) :
    series (fun p : I × J => u p.1 + v p.2) (A ⊗ₖ B) = series u A * series v B := by
  simp only [series, Fintype.sum_prod_type, Finset.sum_mul_sum, Matrix.kronecker_apply,
    single_mul_single]

private theorem singleSum {T : Type*} [Fintype T] (μ : Λ) (f : T → R) :
    single μ (∑ i, f i) = ∑ i, single μ (f i) := map_sum (singleAddHom μ) _ _

/-- A graded cyclic trace identity. Only one of the arrows has to respect the grading. -/
theorem cyclic (A : Matrix I J R) (B : Matrix J I R)
    (grade : ∀ i j, u i ≠ v j → A i j = 0) :
    series u (A * B) = series v (B * A) := by
  simp only [series, Matrix.mul_apply, singleSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases e : u i = v j
  · rw [e, mul_comm]
  · rw [grade i j e, zero_mul, mul_zero, single_zero, single_zero]

theorem reindex (f : I ≃ J) (A : Matrix I I R) (B : Matrix J J R)
    (weights : ∀ i, v (f i) = u i) (diag : ∀ i, B (f i) (f i) = A i i) :
    series u A = series v B := by
  unfold series
  rw [← Equiv.sum_comp f]
  simp only [weights, diag]

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Character
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion -/

/-! Creation, simultaneous motion, and contraction. All theorems use a single
base space V. The action is on the space before contraction. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay

variable {R Γ I J V W U Z : Type*} [CommSemiring R] [Monoid Γ]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]

/-- One decorated coefficient and its arithmetic realization. -/
def Excursion (R Γ I V W : Type*) [CommSemiring R] [Monoid Γ]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] :=
  (V →ₗ[R] W) × Representation R (I → Γ) W × (W →ₗ[R] V)

namespace Excursion
variable (A : Excursion R Γ I V W)

def mk
    (create : V →ₗ[R] W) (move : Representation R (I → Γ) W) (annihilate : W →ₗ[R] V) :
    Excursion R Γ I V W :=
  ⟨create, move, annihilate⟩

abbrev create := A.1
abbrev move := A.2.1
abbrev annihilate := A.2.2

end Excursion

namespace Excursion

def run (A : Excursion R Γ I V W) (γ : I → Γ) : Module.End R V :=
  A.annihilate ∘ₗ A.move γ ∘ₗ A.create

theorem run_apply (A : Excursion R Γ I V W) (γ : I → Γ) (v : V) :
    A.run γ v = A.annihilate (A.move γ (A.create v)) := rfl

/-- No invertibility of the comparison map is needed. -/
theorem on_coordinates [Finite I] [DecidableEq I] (P : (I → Γ) → Prop)
    (id : P 1) (comp : ∀ a b, P a → P b → P (a * b))
    (single : ∀ i g, P (Pi.mulSingle i g)) (γ : I → Γ) : P γ := by
  let := Fintype.ofFinite I
  rw [← Finset.noncommProd_mulSingle γ]
  exact Finset.noncommProd_induction _ _ _ _ comp id (fun i _ => single i _)

/-- Arbitrary leg maps, including collisions and maps missing some targets. -/
def along (A : Excursion R Γ I V W) (ζ : I → J) : Excursion R Γ J V W :=
  Excursion.mk A.create
    (A.move.comp (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ : J => Γ) (ζ i))) A.annihilate

theorem along_apply (A : Excursion R Γ I V W) (ζ : I → J) (γ : J → Γ) :
    (A.along ζ).run γ = A.run (γ ∘ ζ) := rfl

/-- The comparison acts between different coefficient spaces. It intertwines
one target coordinate at a time, with all members of its fibre moved together. -/
structure Comparison.Laws [DecidableEq J] (ζ : I → J)
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U)
    (map : W →ₗ[R] U) : Prop where
  cup : ∀ v, map (A.create v) = B.create v
  cap : ∀ w, B.annihilate (map w) = A.annihilate w
  leg : ∀ j g w, map (A.move (Pi.mulSingle j g ∘ ζ) w) = B.move (Pi.mulSingle j g) (map w)

def Comparison [DecidableEq J] (ζ : I → J)
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U) :=
  { d : W →ₗ[R] U //
    Comparison.Laws ζ A B d }

namespace Comparison
variable [DecidableEq J] {ζ : I → J} {A : Excursion R Γ I V W} {B : Excursion R Γ J V U}
variable (e : Comparison ζ A B)

def mk
    (map : W →ₗ[R] U)
    (h : Laws ζ A B map) : Comparison ζ A B :=
  ⟨map, h⟩

abbrev map := e.1

theorem cup : ∀ v, e.map (A.create v) = B.create v := e.2.cup

theorem cap : ∀ w, B.annihilate (e.map w) = A.annihilate w := e.2.cap

theorem leg : ∀ j g w, e.map (A.move (Pi.mulSingle j g ∘ ζ) w) = B.move (Pi.mulSingle j g) (e.map w) :=
  e.2.leg

end Comparison

namespace Comparison
variable [Finite J] [DecidableEq J] {ζ : I → J} {A : Excursion R Γ I V W}
  {B : Excursion R Γ J V U} (e : Comparison ζ A B)

theorem intertwine (γ : J → Γ) (w : W) :
    e.map (A.move (γ ∘ ζ) w) = B.move γ (e.map w) := by
  refine on_coordinates (fun t : J → Γ => ∀ z,
    e.map (A.move (t ∘ ζ) z) = B.move t (e.map z)) ?_ ?_ e.leg γ w
  · intro z
    change e.map (A.move 1 z) = B.move 1 (e.map z)
    rw [map_one A.move, map_one B.move]
    rfl
  · intro a b ha hb z
    change e.map (A.move ((a ∘ ζ) * (b ∘ ζ)) z) = _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, hb]

include e in
theorem coalescence (γ : J → Γ) : A.run (γ ∘ ζ) = B.run γ := by
  apply LinearMap.ext
  intro v
  rw [run_apply, run_apply, ← e.cap, e.intertwine, e.cup]

end Comparison

/-- Independent insertions and contractions for disjoint legs. The middle
identity is a tensor contraction and involves no arithmetic action. -/
structure Fusion.Laws [DecidableEq I] [DecidableEq J]
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U)
    (C : Excursion R Γ (I ⊕ J) V Z)
    (insert : U →ₗ[R] Z) (contract : Z →ₗ[R] W) : Prop where
  cup : ∀ v, insert (B.create v) = C.create v
  cap : ∀ z, A.annihilate (contract z) = C.annihilate z
  middle : ∀ u, contract (insert u) = A.create (B.annihilate u)
  right : ∀ j g u, C.move (Sum.elim 1 (Pi.mulSingle j g)) (insert u) =
    insert (B.move (Pi.mulSingle j g) u)
  left : ∀ i g z, contract (C.move (Sum.elim (Pi.mulSingle i g) 1) z) =
    A.move (Pi.mulSingle i g) (contract z)

def Fusion [DecidableEq I] [DecidableEq J]
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U)
    (C : Excursion R Γ (I ⊕ J) V Z) :=
  { d : (U →ₗ[R] Z) × (Z →ₗ[R] W) //
    Fusion.Laws A B C d.1 d.2 }

namespace Fusion
variable [DecidableEq I] [DecidableEq J]
  {A : Excursion R Γ I V W} {B : Excursion R Γ J V U} {C : Excursion R Γ (I ⊕ J) V Z}
variable (F : Fusion A B C)

def mk
    (insert : U →ₗ[R] Z) (contract : Z →ₗ[R] W)
    (h : Laws A B C insert contract) : Fusion A B C :=
  ⟨⟨insert, contract⟩, h⟩

abbrev insert := F.1.1
abbrev contract := F.1.2

theorem cup : ∀ v, F.insert (B.create v) = C.create v := F.2.cup

theorem cap : ∀ z, A.annihilate (F.contract z) = C.annihilate z := F.2.cap

theorem middle : ∀ u, F.contract (F.insert u) = A.create (B.annihilate u) := F.2.middle

theorem right : ∀ j g u, C.move (Sum.elim 1 (Pi.mulSingle j g)) (F.insert u) =
    F.insert (B.move (Pi.mulSingle j g) u) := F.2.right

theorem left : ∀ i g z, F.contract (C.move (Sum.elim (Pi.mulSingle i g) 1) z) =
    A.move (Pi.mulSingle i g) (F.contract z) := F.2.left

end Fusion

namespace Fusion
variable [DecidableEq I] [DecidableEq J]
  {A : Excursion R Γ I V W} {B : Excursion R Γ J V U}
  {C : Excursion R Γ (I ⊕ J) V Z} (F : Fusion A B C)

theorem insert_move [Finite J] (δ : J → Γ) (u : U) :
    C.move (Sum.elim 1 δ) (F.insert u) = F.insert (B.move δ u) := by
  refine on_coordinates (fun y : J → Γ => ∀ v,
    C.move (Sum.elim 1 y) (F.insert v) = F.insert (B.move y v)) ?_ ?_ F.right δ u
  · intro v
    rw [show Sum.elim (1 : I → Γ) (1 : J → Γ) = 1 by ext (_|_) <;> rfl,
      map_one C.move, map_one B.move]
    rfl
  · intro a b ha hb v
    rw [show Sum.elim (1 : I → Γ) (a*b) = Sum.elim (1 : I → Γ) a * Sum.elim (1 : I → Γ) b by
          funext i; cases i <;> simp,
      map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, ha]

theorem contract_move [Finite I] (γ : I → Γ) (z : Z) :
    F.contract (C.move (Sum.elim γ 1) z) = A.move γ (F.contract z) := by
  refine on_coordinates (fun x : I → Γ => ∀ u,
    F.contract (C.move (Sum.elim x 1) u) = A.move x (F.contract u)) ?_ ?_ F.left γ z
  · intro v
    rw [show Sum.elim (1 : I → Γ) (1 : J → Γ) = 1 by ext (_|_) <;> rfl,
      map_one C.move, map_one A.move]
    rfl
  · intro a b ha hb v
    rw [show Sum.elim (a*b) (1 : J → Γ) = Sum.elim a (1 : J → Γ) * Sum.elim b (1 : J → Γ) by
          funext i; cases i <;> simp,
      map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, hb]

variable [Finite I] [Finite J]

include F in
theorem product (γ : I → Γ) (δ : J → Γ) : C.run (Sum.elim γ δ) = A.run γ * B.run δ := by
  apply LinearMap.ext
  intro v
  have e : Sum.elim γ δ = Sum.elim γ (1 : J → Γ) * Sum.elim (1 : I → Γ) δ := by
    funext i; cases i <;> simp
  rw [mul_apply_eq_comp, run_apply, run_apply, run_apply, e, map_mul, mul_apply_eq_comp,
    ← F.cup, F.insert_move, ← F.cap, F.contract_move, F.middle]

include F in
theorem commute (G : Fusion B A (C.along Sum.swap)) (γ : I → Γ) (δ : J → Γ) :
    Commute (A.run γ) (B.run δ) := by
  rw [Commute, SemiconjBy, ← F.product, ← G.product, along_apply]
  exact congrArg C.run (funext fun i => by cases i <;> rfl)

end Fusion
end Excursion
end RelayProof.ForAll.LanglandsGaloisGeo.Relay
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Observation -/

/-! Closing a moved state may forget some directions. Its full family of
observations carries a canonical action by right translation. Weak transport
of all closed states gives strict transport on this image. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion

variable {R Γ I J K V W U Z : Type*} [CommSemiring R] [Monoid Γ]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]

section Image
variable (A : Excursion R Γ I V W)

def observe : W →ₗ[R] ((I → Γ) → V) where
  toFun w γ := A.annihilate (A.move γ w)
  map_add' x y := funext fun _ => by rw [map_add, map_add, Pi.add_apply]
  map_smul' r x := funext fun _ => by rw [map_smul, map_smul, Pi.smul_apply, RingHom.id_apply]

theorem observe_move (w : W) (γ δ : I → Γ) :
    A.observe (A.move γ w) δ = A.observe w (δ * γ) := by
  change A.annihilate (A.move δ (A.move γ w)) = A.annihilate (A.move (δ * γ) w)
  rw [map_mul, mul_apply_eq_comp]

def translation (γ : I → Γ) : Module.End R A.observe.range :=
  ((LinearMap.funLeft R V (· * γ)).comp A.observe.range.subtype).codRestrict _ (by
    rintro ⟨_, w, rfl⟩
    exact ⟨A.move γ w, funext fun δ => A.observe_move w γ δ⟩)

theorem translate_apply (γ : I → Γ) (f : A.observe.range) (δ : I → Γ) :
    (A.translation γ f).val δ = f.val (δ * γ) := rfl

def reduced : Excursion R Γ I V A.observe.range :=
  Excursion.mk (A.observe.rangeRestrict.comp A.create)
    ({
      toFun := A.translation
      map_one' := by
        apply LinearMap.ext
        intro f
        refine Subtype.ext (funext fun δ => ?_)
        change f.val (δ * 1) = f.val δ
        rw [mul_one]
      map_mul' := by
        intro γ δ
        apply LinearMap.ext
        intro f
        refine Subtype.ext (funext fun x => ?_)
        change f.val (x * (γ * δ)) = f.val (x * γ * δ)
        rw [mul_assoc] }) ((LinearMap.proj 1).comp A.observe.range.subtype)

theorem reduce_run (γ : I → Γ) : A.reduced.run γ = A.run γ := by
  apply LinearMap.ext
  intro v
  change A.observe (A.create v) (1 * γ) = A.observe (A.create v) γ
  rw [one_mul]

theorem reduced_faithful : Function.Injective A.reduced.observe := by
  intro f g e
  refine Subtype.ext (funext fun γ => ?_)
  have h : f.val (1 * γ) = g.val (1 * γ) := congrFun e γ
  rwa [one_mul] at h

end Image

/-- A substitution on tuples can be a word involving products and inverses.
It need not be a homomorphism. Only closed states are tested. -/
structure Substitution.Laws (p : (J → Γ) → I → Γ)
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U)
    (pull : W →ₗ[R] U) : Prop where
  cup : ∀ v, pull (A.create v) = B.create v
  close : ∀ δ w, B.observe (pull w) δ = A.observe w (p δ)

def Substitution (p : (J → Γ) → I → Γ)
    (A : Excursion R Γ I V W) (B : Excursion R Γ J V U) :=
  { d : W →ₗ[R] U //
    Substitution.Laws p A B d }

namespace Substitution
variable {p : (J → Γ) → I → Γ} {A : Excursion R Γ I V W} {B : Excursion R Γ J V U}
variable (t : Substitution p A B)

def mk
    (pull : W →ₗ[R] U)
    (h : Laws p A B pull) : Substitution p A B :=
  ⟨pull, h⟩

abbrev pull := t.1

theorem cup : ∀ v, t.pull (A.create v) = B.create v := t.2.cup

theorem close : ∀ δ w, B.observe (t.pull w) δ = A.observe w (p δ) := t.2.close

end Substitution

namespace Substitution
variable {p : (J → Γ) → I → Γ} {q : (K → Γ) → J → Γ}
  {A : Excursion R Γ I V W} {B : Excursion R Γ J V U} {C : Excursion R Γ K V Z}
  (t : Substitution p A B)

def descend : A.observe.range →ₗ[R] B.observe.range :=
  ((LinearMap.funLeft R V p).comp A.observe.range.subtype).codRestrict _ (by
    rintro ⟨_, w, rfl⟩
    exact ⟨t.pull w, funext fun δ => t.close δ w⟩)

theorem on_state (w : W) :
    t.descend (A.observe.rangeRestrict w) = B.observe.rangeRestrict (t.pull w) :=
  Subtype.ext (funext fun δ => (t.close δ w).symm)

include t in
theorem coalescence (γ : J → Γ) : A.run (p γ) = B.run γ := by
  apply LinearMap.ext
  intro v
  exact (t.close γ (A.create v)).symm.trans
    (congrArg (fun w => B.observe w γ) (t.cup v))

/-- Closed transport yields equivariance exactly up to the distinctions
that the family of observations can detect. -/
theorem shift_iff (δ : J → Γ) :
    (∀ f, t.descend (A.translation (p δ) f) = B.translation δ (t.descend f)) ↔
    ∀ w γ, A.observe w (p γ * p δ) = A.observe w (p (γ * δ)) := by
  constructor
  · exact fun h w γ => congrFun (congrArg Subtype.val (h (A.observe.rangeRestrict w))) γ
  · rintro h ⟨_, w, rfl⟩
    exact Subtype.ext (funext (h w))

theorem multiplicative_iff (sep : ∀ x y, (∀ w, A.observe w x = A.observe w y) → x = y) :
    (∀ δ f, t.descend (A.translation (p δ) f) = B.translation δ (t.descend f)) ↔
    ∀ γ δ, p (γ * δ) = p γ * p δ := by
  constructor
  · exact fun h γ δ => sep _ _ fun w => ((t.shift_iff δ).mp (h δ) w γ).symm
  · intro h δ
    exact (t.shift_iff δ).mpr fun w γ => congrArg (A.observe w) (h γ δ).symm

def comp (u : Substitution q B C) : Substitution (p ∘ q) A C :=
  Substitution.mk (u.pull.comp t.pull) {
    cup v := by rw [LinearMap.comp_apply, t.cup, u.cup]
    close δ w := (u.close δ _).trans (t.close _ w) }

theorem coherent (u : Substitution q B C) :
    (t.comp u).descend = u.descend.comp t.descend := rfl

theorem independent (t' : Substitution p A B) : t.descend = t'.descend := rfl

end Substitution

abbrev Transport (ζ : I → J) (A : Excursion R Γ I V W) (B : Excursion R Γ J V U) :=
  Substitution (fun δ => δ ∘ ζ) A B

namespace Transport
variable {ζ : I → J} {A : Excursion R Γ I V W} {B : Excursion R Γ J V U} (t : Transport ζ A B)

theorem natural (γ : J → Γ) (f : A.observe.range) :
    t.descend (A.translation (γ ∘ ζ) f) = B.translation γ (t.descend f) := rfl

def strict [DecidableEq J] : Comparison ζ A.reduced B.reduced :=
  Comparison.mk t.descend {
    cup v := (t.on_state _).trans (congrArg B.observe.rangeRestrict (t.cup v))
    cap _ := rfl
    leg _ _ _ := rfl }

end Transport
end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion
end

/- RelayProof.ForAll.LanglandsGaloisGeo.Relay.Release -/

/-! One entry point for the stratified exchange test. Only the specified
components on a split generating family need to be checked. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

variable {C D X Λ : Type*} [Category* C] [Category* D] [Category* X]
  [Preadditive C] [HasFiniteBiproducts C] [Preadditive D]
  {T : Λ → C} (gen : Satake.Generates T)

include gen in
theorem generators {F G : C ⥤ D} [F.Additive] [G.Additive] (a : F ⟶ G)
    (test : ∀ i, IsIso (a.app (T i))) : IsIso a := by
  have : ∀ Y, IsIso (a.app Y) := by
    intro Y
    obtain ⟨n, w, p, q, h⟩ := Satake.generates_decomposition T gen Y
    refine ⟨∑ i, G.map (p i) ≫ inv (a.app (T (w i))) ≫ F.map (q i), ?_, ?_⟩
    · calc
        _ = F.map (∑ i, p i ≫ q i) := by
          rw [comp_sum, F.map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Category.assoc, ← a.naturality, Category.assoc,
            IsIso.hom_inv_id_assoc, F.map_comp]
        _ = _ := by rw [h, F.map_id]
    · calc
        _ = G.map (∑ i, p i ≫ q i) := by
          rw [sum_comp, G.map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Category.assoc, Category.assoc, a.naturality,
            IsIso.inv_hom_id_assoc, G.map_comp]
        _ = _ := by rw [h, G.map_id]
  exact NatIso.isIso_of_isIso_app _

variable {I : Type*} {S : I → Type*} [∀ i, Category (S i)] {r : ∀ i, D ⥤ S i}

include gen in
/-- The stratum functors only need to detect isomorphisms.
Additivity is required on the composite functors out of the coefficient category. -/
theorem on_strata (detect : JointlyReflectIsomorphisms r) {F G : X ⥤ D}
    (a : F ⟶ G) (w : C ⥤ X) [(w ⋙ F).Additive] [(w ⋙ G).Additive] :
    IsIso (Functor.whiskerLeft w a) ↔
      ∀ i j, IsIso ((r i).map (a.app (w.obj (T j)))) := by
  constructor
  · exact fun h i j => (restricted_iff detect a w).mp h i (T j)
  · intro h
    exact generators gen _ (fun j =>
      (detect.isIso_iff (a.app (w.obj (T j)))).mpr (fun i => h i j))

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six

/-- A fusion identity on every tuple from two single-coordinate tests.
The three actions are given separately. The coefficient spaces need not be finite. -/
theorem RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion.coordinate_product :
    ∀ (R Γ I J V W U Z : Type) [CommSemiring R] [Monoid Γ]
      [Finite I] [Finite J] [DecidableEq I] [DecidableEq J]
      [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
      [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
      (a : V →ₗ[R] W) (b : V →ₗ[R] U) (c : V →ₗ[R] Z)
      (x : W →ₗ[R] V) (y : U →ₗ[R] V) (z : Z →ₗ[R] V)
      (ρ : Representation R (I → Γ) W) (σ : Representation R (J → Γ) U)
      (τ : Representation R ((I ⊕ J) → Γ) Z) (l : U →ₗ[R] Z) (p : Z →ₗ[R] W),
    (∀ v, l (b v) = c v) → (∀ t, x (p t) = z t) → (∀ u, p (l u) = a (y u)) →
    (∀ j g u, τ (Sum.elim 1 (Pi.mulSingle j g)) (l u) = l (σ (Pi.mulSingle j g) u)) →
    (∀ i g t, p (τ (Sum.elim (Pi.mulSingle i g) 1) t) = ρ (Pi.mulSingle i g) (p t)) →
    ∀ γ δ v, z (τ (Sum.elim γ δ) (c v)) = x (ρ γ (a (y (σ δ (b v))))) := by
  intro R Γ I J V W U Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c x y z ρ σ τ l p
    cup cap middle right left γ δ v
  let A : RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion R Γ I V W := .mk a ρ x
  let B : RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion R Γ J V U := .mk b σ y
  let C : RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion R Γ (I ⊕ J) V Z := .mk c τ z
  let F : RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion.Fusion A B C :=
    .mk l p ⟨cup, cap, middle, right, left⟩
  exact LinearMap.congr_fun (F.product γ δ) v

/-- The actual mate, restricted to the coefficient functor, can be tested
on one split generating family after passing to all strata. -/
theorem RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six.stratified_mate :
    open CategoryTheory CategoryTheory.Limits in
    ∀ (C X X' Y Y' I Λ : Type) [SmallCategory C] [SmallCategory X] [SmallCategory X']
      [SmallCategory Y] [SmallCategory Y'] [Preadditive C] [HasFiniteBiproducts C]
      [Preadditive Y'] (D : I → Type) [∀ i, SmallCategory (D i)]
      (r : ∀ i, Y' ⥤ D i) (T : Λ → C) (w : C ⥤ X)
      (u : X ⥤ X') (uStar : X' ⥤ X) (v : Y ⥤ Y') (vStar : Y' ⥤ Y)
      (f : X ⥤ Y) (g : X' ⥤ Y') (a : u ⊣ uStar) (b : v ⊣ vStar)
      (cell : TwoSquare uStar g f vStar)
      [(w ⋙ f ⋙ v).Additive] [(w ⋙ u ⋙ g).Additive],
    JointlyReflectIsomorphisms r →
    (∀ A, ∃ n, ∃ p : Fin n → Λ, Nonempty (Retract A (⨁ (T ∘ p)))) →
    let m : f ⋙ v ⟶ u ⋙ g := (mateEquiv a b).symm cell
    IsIso (Functor.whiskerLeft w m) ↔
      ∀ i j, IsIso ((r i).map (m.app (w.obj (T j)))) := by
  intro C X X' Y Y' I Λ _ _ _ _ _ _ _ _ D _ r T w u uStar v vStar f g a b cell _ _ detect gen m
  exact RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six.on_strata (T := T) gen detect m w
end
