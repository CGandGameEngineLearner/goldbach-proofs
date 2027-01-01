import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Triangulated.Triangulated


noncomputable section
private lemma rmap_sub {F M N : Type*} [AddGroup M] [AddGroup N] [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (x y : M) : f (x - y) = f x - f y := map_sub f x y
private lemma rmap_add {F M N : Type*} [AddMonoid M] [AddMonoid N] [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (x y : M) : f (x + y) = f x + f y := map_add f x y
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
namespace LFInfra.StratifiedSixFunctors.SixFunctors

open MonoidalCategory MonoidalClosed BraidedCategory

/-- Keep the chosen triangulation and closed structure on the very same category. -/
structure ClosedFibre (D : Type*) [Category* D] where
  [add : Preadditive D]
  [zero : HasZeroObject D]
  [shift : HasShift D ℤ]
  [linear : ∀ n : ℤ, (shiftFunctor D n).Additive]
  [pre : Pretriangulated D]
  [tri : IsTriangulated D]
  [mon : MonoidalCategory D]
  [symm : SymmetricCategory D]
  [closed : MonoidalClosed D]

variable {D E S : Type*} [Category* D] [Category* E] [Category* S]

def ClosedFibre.tensor (d : ClosedFibre D) : D ⥤ D ⥤ D :=
  letI := d.mon
  curriedTensor D

def ClosedFibre.hom (d : ClosedFibre D) : Dᵒᵖ ⥤ D ⥤ D :=
  letI := d.mon
  letI := d.closed
  internalHom

def ClosedFibre.adj (d : ClosedFibre D) (A : D) : d.tensor.obj A ⊣ d.hom.obj (op A) :=
  letI := d.mon
  letI := d.closed
  ihom.adjunction A

structure Operations (D E : Type*) [Category* D] [Category* E] where
  pull : E ⥤ D
  push : D ⥤ E
  shriek : D ⥤ E
  exceptional : E ⥤ D
  starAdj : pull ⊣ push
  bangAdj : shriek ⊣ exceptional

def Operations.comp (f : Operations D E) (g : Operations E S) : Operations D S :=
  ⟨g.pull ⋙ f.pull, f.push ⋙ g.push, f.shriek ⋙ g.shriek, g.exceptional ⋙ f.exceptional,
    g.starAdj.comp f.starAdj, f.bangAdj.comp g.bangAdj⟩

section Mates
variable {P : Type*} [Category* P] {L M : P ⥤ D ⥤ E} {R T : Pᵒᵖ ⥤ E ⥤ D}
  (a : ∀ p, L.obj p ⊣ R.obj (op p)) (b : ∀ p, M.obj p ⊣ T.obj (op p))
  (ha : ∀ {p q} (u : p ⟶ q), conjugateEquiv (a q) (a p) (L.map u) = R.map u.op)
  (hb : ∀ {p q} (u : p ⟶ q), conjugateEquiv (b q) (b p) (M.map u) = T.map u.op)

include ha hb in
private theorem mateNatural (e : M ≅ L) {p q : Pᵒᵖ} (u : p ⟶ q) :
    R.map u ≫ (conjugateIsoEquiv (a q.unop) (b q.unop) (e.app q.unop)).hom =
    (conjugateIsoEquiv (a p.unop) (b p.unop) (e.app p.unop)).hom ≫ T.map u := by
  rw [← show _ = R.map u from ha u.unop, ← show _ = T.map u from hb u.unop]
  simp only [conjugateIsoEquiv_apply_hom, Iso.app_hom, conjugateEquiv_comp, e.hom.naturality]

include ha hb in
private theorem unmateNatural (e : R ≅ T) {p q : P} (u : p ⟶ q) :
    M.map u ≫ ((conjugateIsoEquiv (a q) (b q)).symm (e.app (op q))).hom =
    ((conjugateIsoEquiv (a p) (b p)).symm (e.app (op p))).hom ≫ L.map u := by
  apply (conjugateEquiv (a q) (b p)).injective
  rw [← conjugateEquiv_comp (a q) (b q), ← conjugateEquiv_comp (a q) (a p), ha, hb]
  simp only [conjugateIsoEquiv_symm_apply_hom, Iso.app_hom, Equiv.apply_symm_apply,
    e.hom.naturality]

/-- Conjugation in the functor category, including naturality in the parameter. -/
def familyEquiv (ha' : ∀ {p q} (u : p ⟶ q), conjugateEquiv (a q) (a p) (L.map u) = R.map u.op)
    (hb' : ∀ {p q} (u : p ⟶ q), conjugateEquiv (b q) (b p) (M.map u) = T.map u.op) :
    (M ≅ L) ≃ (R ≅ T) where
  toFun e := NatIso.ofComponents (fun p => conjugateIsoEquiv (a p.unop) (b p.unop)
    (e.app p.unop)) (fun u => mateNatural a b ha' hb' e u)
  invFun e := NatIso.ofComponents (fun p => (conjugateIsoEquiv (a p) (b p)).symm
    (e.app (op p))) (fun u => unmateNatural a b ha' hb' e u)
  left_inv e := by
    apply Iso.ext
    apply NatTrans.ext
    funext p
    exact congrArg Iso.hom ((conjugateIsoEquiv (a p) (b p)).left_inv (e.app p))
  right_inv e := by
    apply Iso.ext
    apply NatTrans.ext
    funext p
    exact congrArg Iso.hom ((conjugateIsoEquiv (a p.unop) (b p.unop)).right_inv (e.app p))
end Mates

section Formulas
variable [MonoidalCategory D] [MonoidalCategory E] (f : Operations D E)

/-- LHS and RHS of the projection formula as actual bifunctors. -/
abbrev source : D ⥤ E ⥤ E :=
  curriedTensor D ⋙ (whiskeringLeft E D D).obj f.pull ⋙
    (whiskeringRight E D E).obj f.shriek

abbrev target : D ⥤ E ⥤ E := f.shriek ⋙ curriedTensor E

abbrev ProjectionFormula := source f ≅ target f

def projectionApp (p : ProjectionFormula f) (A : D) (B : E) :
    f.shriek.obj (A ⊗ f.pull.obj B) ≅ f.shriek.obj A ⊗ B := (p.app A).app B

abbrev source' : E ⥤ D ⥤ E :=
  f.pull ⋙ curriedTensor D ⋙ (whiskeringRight D D E).obj f.shriek
abbrev target' : E ⥤ D ⥤ E := curriedTensor E ⋙ (whiskeringLeft D E E).obj f.shriek

variable [SymmetricCategory D] [SymmetricCategory E]

def swapSource : source' f ≅ (source f).flip :=
  isoWhiskerLeft f.pull (isoWhiskerRight (curriedBraidingNatIso D)
    ((whiskeringRight D D E).obj f.shriek))

def swapTarget : target' f ≅ (target f).flip :=
  isoWhiskerRight (curriedBraidingNatIso E) ((whiskeringLeft D E E).obj f.shriek)

def rotateProjection : ProjectionFormula f ≃ (source' f ≅ target' f) where
  toFun e := swapSource f ≪≫ (flipFunctor D E E).mapIso e ≪≫ (swapTarget f).symm
  invFun e := (flipFunctor E D E).mapIso ((swapSource f).symm ≪≫ e ≪≫ swapTarget f)
  left_inv e := by
    have h : (swapSource f).symm ≪≫ (swapSource f ≪≫ (flipFunctor D E E).mapIso e ≪≫
        (swapTarget f).symm) ≪≫ swapTarget f = (flipFunctor D E E).mapIso e := by simp
    exact congrArg (flipFunctor E D E).mapIso h
  right_inv e := by
    change swapSource f ≪≫ ((swapSource f).symm ≪≫ e ≪≫ swapTarget f) ≪≫ (swapTarget f).symm = e
    simp

variable [MonoidalClosed D] [MonoidalClosed E]

abbrev pushHom : Dᵒᵖ ⥤ E ⥤ E :=
  (internalHom : Dᵒᵖ ⥤ D ⥤ D) ⋙ (whiskeringLeft E D D).obj f.exceptional ⋙
    (whiskeringRight E D E).obj f.push

def pushHomEquiv : ProjectionFormula f ≃ (f.shriek.op ⋙ internalHom ≅ pushHom f) :=
  familyEquiv (L := target f) (M := source f)
    (fun A => ihom.adjunction (f.shriek.obj A))
    (fun A => (f.starAdj.comp (ihom.adjunction A)).comp f.bangAdj) (fun _ => rfl)
    (fun {A B} u =>
      (conjugateEquiv_whiskerRight (f.starAdj.comp (ihom.adjunction B))
        (f.starAdj.comp (ihom.adjunction A)) f.bangAdj
        (whiskerLeft f.pull ((curriedTensor D).map u))).trans
        (congrArg (whiskerLeft f.exceptional)
          (conjugateEquiv_whiskerLeft (ihom.adjunction B) (ihom.adjunction A) f.starAdj
            ((curriedTensor D).map u))))

abbrev exceptionalHom : Eᵒᵖ ⥤ E ⥤ D :=
  (internalHom : Eᵒᵖ ⥤ E ⥤ E) ⋙ (whiskeringRight E E D).obj f.exceptional

abbrev pullHom : Eᵒᵖ ⥤ E ⥤ D :=
  f.pull.op ⋙ internalHom ⋙ (whiskeringLeft E D D).obj f.exceptional

def exceptionalHomEquiv : ProjectionFormula f ≃ (exceptionalHom f ≅ pullHom f) :=
  (rotateProjection f).trans <| familyEquiv (L := target' f) (M := source' f)
    (fun A => f.bangAdj.comp (ihom.adjunction A))
    (fun A => (ihom.adjunction (f.pull.obj A)).comp f.bangAdj)
    (fun u => conjugateEquiv_whiskerLeft _ _ _ ((curriedTensor E).map u))
    (fun u => conjugateEquiv_whiskerRight _ _ _ ((curriedTensor D).map (f.pull.map u)))

def shriekHom (p : ProjectionFormula f) (A : D) (B : E) :
    (f.shriek.obj A ⟶[E] B) ≅ f.push.obj (A ⟶[D] f.exceptional.obj B) :=
  ((pushHomEquiv f p).app (op A)).app B

def bangHom (p : ProjectionFormula f) (A B : E) :
    f.exceptional.obj (A ⟶[E] B) ≅ (f.pull.obj A ⟶[D] f.exceptional.obj B) :=
  ((exceptionalHomEquiv f p).app (op A)).app B
end Formulas

section Verdier
variable [MonoidalCategory D] [MonoidalClosed D]

def dual (ω : D) : Dᵒᵖ ⥤ D := internalHom.flip.obj ω

def dualizing [MonoidalCategory S] (a : Operations D S) : D := a.exceptional.obj (𝟙_ S)

def verdier [MonoidalCategory S] (a : Operations D S) : Dᵒᵖ ⥤ D := dual (dualizing a)

abbrev Biduality (ω : D) := (dual ω).rightOp ⋙ dual ω ≅ 𝟭 D

variable [MonoidalCategory E] [MonoidalClosed E] (f : Operations D E)
  (p : ProjectionFormula f) (ω : E)

/-- These exchanges hold even before imposing reflexivity. -/
def dualShriek : f.shriek.op ⋙ dual ω ≅ dual (f.exceptional.obj ω) ⋙ f.push :=
  ((flipFunctor _ _ _).mapIso (pushHomEquiv f p)).app ω

variable [SymmetricCategory D] [SymmetricCategory E]

def dualPull : f.pull.op ⋙ dual (f.exceptional.obj ω) ≅ dual ω ⋙ f.exceptional :=
  (((flipFunctor _ _ _).mapIso (exceptionalHomEquiv f p)).app ω).symm

variable [MonoidalCategory S] (a : Operations E S)

def verdierShriek : f.shriek.op ⋙ verdier a ≅ verdier (f.comp a) ⋙ f.push :=
  dualShriek f p (dualizing a)

def verdierPull : f.pull.op ⋙ verdier (f.comp a) ≅ verdier a ⋙ f.exceptional :=
  dualPull f p (dualizing a)

def recoverPush (h : Biduality (dualizing (f.comp a))) :
    (verdier (f.comp a)).rightOp ⋙ f.shriek.op ⋙ verdier a ≅ f.push :=
  isoWhiskerLeft _ (verdierShriek f p a) ≪≫ isoWhiskerRight h f.push ≪≫ f.push.leftUnitor

def recoverExceptional (h : Biduality (dualizing a)) :
    (verdier a).rightOp ⋙ f.pull.op ⋙ verdier (f.comp a) ≅ f.exceptional :=
  isoWhiskerLeft _ (verdierPull f p a) ≪≫ isoWhiskerRight h _ ≪≫ f.exceptional.leftUnitor
end Verdier

/- One-periodic complexes over a field in split (homology) normal form.
   A triangle is distinguished precisely when its cyclic sequence is exact.
   The choice of splittings below is used only to construct fillers. -/
namespace Periodic
variable {k : Type} [Field k] {X Y Z A B C P Q R : ModuleCat k}

def Ex (f : X ⟶ Y) (g : Y ⟶ Z) := ∀ y, g y = 0 ↔ ∃ x, f x = y

theorem Ex.zero {f : X ⟶ Y} {g : Y ⟶ Z} (h : Ex f g) (x : X) : g (f x) = 0 :=
  (h _).2 ⟨x, rfl⟩

structure Cycle (f : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ X) : Prop where
  fv : Ex f v
  vw : Ex v w
  wf : Ex w f

variable {f : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X}
  {g : A ⟶ B} {p : B ⟶ C} {q : C ⟶ A}

theorem rotate : Cycle f v w ↔ Cycle v w (-f) := by
  have e (t : X ⟶ Y) (z : Z ⟶ X) : Ex z (-t) ↔ Ex z t := by
    simp [Ex]
  have e' : Ex (-f) v ↔ Ex f v := by
    unfold Ex
    apply forall_congr'
    intro y
    apply iff_congr Iff.rfl
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨-x, by simp⟩
  exact ⟨fun h => ⟨h.vw, (e _ _).2 h.wf, e'.2 h.fv⟩,
    fun h => ⟨e'.1 h.wf, h.fv, (e _ _).1 h.vw⟩⟩

theorem transport (h : Ex f v) (a : A ≅ X) (b : B ≅ Y) (c : C ≅ Z)
    (l : g ≫ b.hom = a.hom ≫ f) (r : p ≫ c.hom = b.hom ≫ v) : Ex g p := by
  intro y
  have e (t : A) : b.hom (g t) = f (a.hom t) := DFunLike.congr_fun (congrArg
    ModuleCat.Hom.hom l) t
  rw [← (ConcreteCategory.bijective_of_isIso c.hom).1.eq_iff, map_zero,
    show c.hom (p y) = v (b.hom y) from DFunLike.congr_fun (congrArg ModuleCat.Hom.hom r) y, h (b.hom y)]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso a.hom).2 x
    exact ⟨t, (ConcreteCategory.bijective_of_isIso b.hom).1 ((e t).trans hx)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (e t).symm⟩

theorem cone (t : X ⟶ Y) : ∃ (Z : ModuleCat k) (v : Y ⟶ Z) (w : Z ⟶ X), Cycle t v w := by
  let S := LinearMap.range t.hom
  let K := LinearMap.ker t.hom
  refine ⟨ModuleCat.of k ((Y ⧸ S) × K), ModuleCat.ofHom (S.mkQ.prod 0),
    ModuleCat.ofHom (K.subtype.comp (LinearMap.snd _ _ _)), ?_, ?_, ?_⟩
  · intro y
    change (S.mkQ y, (0 : K)) = (0, 0) ↔ y ∈ S
    simp [Submodule.Quotient.mk_eq_zero]
  · rintro ⟨y, x⟩
    change (x : X) = 0 ↔ ∃ z, (S.mkQ z, (0 : K)) = (y, x)
    obtain ⟨z, rfl⟩ := S.mkQ_surjective y
    exact ⟨fun h => ⟨z, Prod.ext rfl (Subtype.ext h.symm)⟩,
      fun ⟨_, h⟩ => congrArg Subtype.val (congrArg Prod.snd h.symm)⟩
  · exact fun x => ⟨fun h => ⟨(0, ⟨x, h⟩), rfl⟩, fun ⟨_, h⟩ => h ▸
      (show ∀ t : (Y ⧸ S) × K, t.2.val ∈ K from fun t => t.2.property) _⟩

private theorem split (t : X ⟶ Y) : ∃ r : Y ⟶ X, ∀ x, t (r (t x)) = t x := by
  obtain ⟨s, h⟩ := t.hom.rangeRestrict.exists_rightInverse_of_surjective t.hom.range_rangeRestrict
  obtain ⟨r, e⟩ := s.exists_extend
  refine ⟨ModuleCat.ofHom r, fun x => ?_⟩
  have eq : r (t x) = s (t.hom.rangeRestrict x) := DFunLike.congr_fun e (t.hom.rangeRestrict x)
  change t (r (t x)) = _
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun h (t.hom.rangeRestrict x))

def sec (t : X ⟶ Y) := (split t).choose

theorem sec_spec (t : X ⟶ Y) (x : X) : t (sec t (t x)) = t x := (split t).choose_spec x

/-- Use the same splitting at each occurrence of a cone. -/
def fill (v : Y ⟶ Z) (w : Z ⟶ X) (p : B ⟶ C) (q : C ⟶ A) (a : X ⟶ A) (b : Y ⟶ B) :=
  (𝟙 Z - w ≫ sec w) ≫ sec v ≫ b ≫ p + w ≫ a ≫ sec q

theorem filler (h : Cycle f v w) (i : Cycle g p q) (a : X ⟶ A) (b : Y ⟶ B)
    (e : f ≫ b = a ≫ g) :
    v ≫ fill v w p q a b = b ≫ p ∧ w ≫ a = fill v w p q a b ≫ q := by
  have eq (x : X) : b (f x) = g (a x) := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x
  constructor
  · ext y
    change p (b (sec v (v y - sec w (w (v y))))) + sec q (a (w (v y))) = p (b y)
    rw [h.vw.zero, map_zero, sub_zero, map_zero, map_zero, add_zero]
    obtain ⟨x, hx⟩ := (h.fv (sec v (v y) - y)).1 (by rw [rmap_sub, sec_spec, sub_self])
    apply sub_eq_zero.mp
    rw [← rmap_sub, ← rmap_sub, ← hx, eq, i.fv.zero]
  · ext z
    obtain ⟨t, ht⟩ := (i.wf (a (w z))).1 (by rw [← eq, h.wf.zero, map_zero])
    change a (w z) = q (p (b (sec v (z - sec w (w z)))) + sec q (a (w z)))
    rw [rmap_add, i.vw.zero, zero_add, ← ht, sec_spec]

theorem fill_zero {u : Y ⟶ Q} {s : Q ⟶ R} {t : R ⟶ Y}
    (h : Cycle f v w) (i : Cycle g p q) (j : Cycle u s t)
    {a : X ⟶ A} {b : Y ⟶ B} {c : A ⟶ Y} {d : B ⟶ Q}
    (e : f ≫ b = a ≫ g) (l : g ≫ d = c ≫ u) (ab : a ≫ c = f) (bd : b ≫ d = u)
    (z : Z) : fill p q s t c d (fill v w p q a b z) = 0 := by
  have eq : q (fill v w p q a b z) = a (w z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (filler h i a b e).2.symm) z
  have cc : c (a (w z)) = f (w z) := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ab) _
  let y := sec v (z - sec w (w z))
  have dd : d (b y) = u y := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom bd) _
  have vv : fill p q s t c d (p (b y)) = 0 := by
    change ((p ≫ fill p q s t c d) (b y)) = 0
    rw [(filler i j c d l).1]
    exact (congrArg s dd).trans (j.fv.zero _)
  change fill p q s t c d (p (b y) + sec q (a (w z))) = 0
  rw [rmap_add, vv, zero_add, ← eq]
  let x := fill v w p q a b z
  change s (d (sec p (sec q (q x) - sec q (q (sec q (q x)))))) + sec t (c (q (sec q (q x)))) = 0
  rw [sec_spec, sub_self, show q x = _ from eq, cc, h.wf.zero]
  simp

/-- Exactness around the fourth face of the octahedron. -/
theorem oct {u : Y ⟶ A} {s : A ⟶ P} {t : P ⟶ Y} {r : A ⟶ Q} {d : Q ⟶ X}
    (h : Cycle f v w) (i : Cycle u s t) (j : Cycle (f ≫ u) r d)
    (m : Z ⟶ Q) (n : Q ⟶ P) (mv : ∀ y, m (v y) = r (u y)) (dm : ∀ z, d (m z) = w z)
    (nr : ∀ y, n (r y) = s y) (tn : ∀ z, t (n z) = f (d z)) (nm : ∀ z, n (m z) = 0) :
    Cycle m n (t ≫ v) := by
  constructor
  · intro z
    refine ⟨fun hz => ?_, by rintro ⟨x, rfl⟩; exact nm x⟩
    obtain ⟨a, ha⟩ := (h.wf (d z)).1 (by rw [← tn, hz, map_zero])
    obtain ⟨b, hb⟩ := (j.vw (z - m a)).1 (by rw [rmap_sub, dm, ha, sub_self])
    obtain ⟨c, hc⟩ := (i.fv b).1 (by rw [← nr, hb, rmap_sub, hz, nm, sub_self])
    exact ⟨v c + a, by rw [rmap_add, mv, hc, hb, sub_add_cancel]⟩
  · intro z
    change v (t z) = 0 ↔ _
    refine ⟨fun hz => ?_, by rintro ⟨x, rfl⟩; rw [tn, h.fv.zero]⟩
    obtain ⟨a, ha⟩ := (h.fv (t z)).1 hz
    obtain ⟨b, hb⟩ := (j.wf a).1 (show u (f a) = 0 by rw [ha, i.wf.zero])
    obtain ⟨c, hc⟩ := (i.vw (z - n b)).1 (by rw [rmap_sub, tn, hb, ha, sub_self])
    exact ⟨r c + b, by rw [rmap_add, nr, hc, sub_add_cancel]⟩
  · intro z
    change m z = 0 ↔ ∃ x, v (t x) = z
    refine ⟨fun hz => ?_, by rintro ⟨x, rfl⟩; rw [mv, i.wf.zero, map_zero]⟩
    obtain ⟨a, ha⟩ := (h.vw z).1 (by rw [← dm, hz, map_zero])
    obtain ⟨b, hb⟩ := (j.fv (u a)).1 (by rw [← mv, ha, hz])
    change u (f b) = u a at hb
    obtain ⟨c, hc⟩ := (i.wf (a - f b)).1 (by rw [rmap_sub, hb, sub_self])
    exact ⟨c, by rw [hc, rmap_sub, h.fv.zero, sub_zero, ha]⟩

theorem trivialCycle {X Y : ModuleCat k} (h : ∀ y : Y, y = 0) :
    Cycle (𝟙 X) (0 : X ⟶ Y) 0 :=
  ⟨fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩,
    fun y => ⟨fun _ => ⟨0, (h y).symm⟩, fun _ => rfl⟩,
    fun x => ⟨fun hx => ⟨0, Eq.symm hx⟩, by rintro ⟨_, rfl⟩; rfl⟩⟩

theorem applyEq {X Y : ModuleCat k} {f g : X ⟶ Y} (e : f = g) (x : X) : f x = g x :=
  e ▸ rfl

end Periodic
end LFInfra.StratifiedSixFunctors.SixFunctors
