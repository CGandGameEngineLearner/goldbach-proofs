import Mathlib

namespace Hgl
open CategoryTheory Bicategory Opposite

abbrev Bs (C : Type 1) [Category.{0} C] := LocallyDiscrete (Opposite C)
abbrev Fb (C : Type 1) [Category.{0} C] := Pseudofunctor (Bs C) Cat.{1, 1}

variable {C : Type 1} [Category.{0} C] {A B D Y : Fb C}

theorem ra2 {R : Type*} [Category R] {a b b' c d : R} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ c} (e : f ≫ g = f' ≫ g') (k : c ⟶ d) : f ≫ g ≫ k = f' ≫ g' ≫ k := by
  rw [← Category.assoc, e, Category.assoc]

theorem ra3 {R : Type*} [Category R] {a b b' b'' c d : R} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ b''} {g'' : b'' ⟶ c} (e : f ≫ g = f' ≫ g' ≫ g'') (k : c ⟶ d) :
    f ≫ g ≫ k = f' ≫ g' ≫ g'' ≫ k := by
  rw [← Category.assoc, e, Category.assoc, Category.assoc]

theorem ra1 {R : Type*} [Category R] {a b d : R} {f : a ⟶ b} {g : b ⟶ a}
    (e : f ≫ g = 𝟙 _) (k : a ⟶ d) : f ≫ g ≫ k = k := by
  rw [← Category.assoc, e, Category.id_comp]

abbrev nt (T : Pseudofunctor.StrongTrans B A) {U V : Bs C} (f : U ⟶ V) (x : B.obj U) :
    (T.app V).toFunctor.obj ((B.map f).toFunctor.obj x) ≅
      (A.map f).toFunctor.obj ((T.app U).toFunctor.obj x) :=
  (Cat.Hom.toNatIso (T.naturality f)).app x

theorem nt_nat (T : Pseudofunctor.StrongTrans B A) {U V : Bs C} (f : U ⟶ V) {x x' : B.obj U}
    (h : x ⟶ x') : (T.app V).toFunctor.map ((B.map f).toFunctor.map h) ≫ (nt T f x').hom =
      (nt T f x).hom ≫ (A.map f).toFunctor.map ((T.app U).toFunctor.map h) :=
  (T.naturality f).hom.toNatTrans.naturality h

theorem nt_id (T : Pseudofunctor.StrongTrans B A) (U : Bs C) (x : B.obj U) :
    (nt T (𝟙 U) x).hom ≫ (A.mapId U).hom.toNatTrans.app ((T.app U).toFunctor.obj x) =
      (T.app U).toFunctor.map ((B.mapId U).hom.toNatTrans.app x) := by
  have h := congrArg (fun z => z.toNatTrans.app x) (T.naturality_id U)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  refine h.trans ?_
  simp

theorem nt_comp (T : Pseudofunctor.StrongTrans B A) {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W)
    (x : B.obj U) :
    (nt T (f ≫ g) x).hom ≫ (A.mapComp f g).hom.toNatTrans.app ((T.app U).toFunctor.obj x) =
      (T.app W).toFunctor.map ((B.mapComp f g).hom.toNatTrans.app x) ≫
        (nt T g ((B.map f).toFunctor.obj x)).hom ≫ (A.map g).toFunctor.map (nt T f x).hom := by
  have h := congrArg (fun z => z.toNatTrans.app x) (T.naturality_comp f g)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  refine h.trans ?_
  simp

/-- transport of a gluing morphism along the base -/
def tr (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A) {U V : Bs C}
    (f : U ⟶ V) {x : B.obj U} {y : D.obj U}
    (i : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y) :
    (T.app V).toFunctor.obj ((B.map f).toFunctor.obj x) ⟶
      (L.app V).toFunctor.obj ((D.map f).toFunctor.obj y) :=
  (nt T f x).hom ≫ (A.map f).toFunctor.map i ≫ (nt L f y).inv

theorem tr_hom (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    {U V : Bs C} (f : U ⟶ V) {x x' : B.obj U} {y y' : D.obj U}
    (i : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y)
    (i' : (T.app U).toFunctor.obj x' ⟶ (L.app U).toFunctor.obj y') (h : x ⟶ x') (k : y ⟶ y')
    (H : i ≫ (L.app U).toFunctor.map k = (T.app U).toFunctor.map h ≫ i') :
    tr T L f i ≫ (L.app V).toFunctor.map ((D.map f).toFunctor.map k) =
      (T.app V).toFunctor.map ((B.map f).toFunctor.map h) ≫ tr T L f i' := by
  have h1 := nt_nat L f k
  have h2 := nt_nat T f h
  have h3 := congrArg (A.map f).toFunctor.map H
  rw [Functor.map_comp, Functor.map_comp] at h3
  unfold tr
  rw [← cancel_mono (nt L f y').hom]
  simp only [Category.assoc]
  rw [h1, Iso.inv_hom_id_assoc, h3, ra2 h2, Iso.inv_hom_id, Category.comp_id]

theorem tr_id (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    (U : Bs C) {x : B.obj U} {y : D.obj U}
    (i : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y) :
    tr T L (𝟙 U) i ≫ (L.app U).toFunctor.map ((D.mapId U).hom.toNatTrans.app y) =
      (T.app U).toFunctor.map ((B.mapId U).hom.toNatTrans.app x) ≫ i := by
  unfold tr
  rw [← nt_id L, ← nt_id T]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg _ ((A.mapId U).hom.toNatTrans.naturality i)

theorem tr_comp (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) {x : B.obj U} {y : D.obj U}
    (i : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y) :
    tr T L (f ≫ g) i ≫ (L.app W).toFunctor.map ((D.mapComp f g).hom.toNatTrans.app y) =
      (T.app W).toFunctor.map ((B.mapComp f g).hom.toNatTrans.app x) ≫ tr T L g (tr T L f i) := by
  have h1 := nt_comp L f g y
  have h2 := nt_comp T f g x
  have h3 := (A.mapComp f g).hom.toNatTrans.naturality i
  unfold tr
  rw [← cancel_mono ((nt L g ((D.map f).toFunctor.obj y)).hom ≫ (A.map g).toFunctor.map (nt L f y).hom)]
  simp only [Category.assoc, Functor.map_comp]
  rw [← h1, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  refine (congrArg _ h3).trans ?_
  rw [← Category.assoc, h2]
  simp only [Category.assoc]
  rfl

variable (t : Pseudofunctor.StrongTrans B A) (u : Pseudofunctor.StrongTrans D A)

structure Ob (U : Bs C) where
  x : B.obj U
  y : D.obj U
  i : (t.app U).toFunctor.obj x ⟶ (u.app U).toFunctor.obj y

variable {t u}

structure Hm {U : Bs C} (z z' : Ob t u U) where
  h : z.x ⟶ z'.x
  k : z.y ⟶ z'.y
  hi : z.i ≫ (u.app U).toFunctor.map k = (t.app U).toFunctor.map h ≫ z'.i

theorem Hm.ext {U : Bs C} {z z' : Ob t u U} {a b : Hm z z'} (h1 : a.h = b.h)
    (h2 : a.k = b.k) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance (U : Bs C) : Category (Ob t u U) where
  Hom z z' := Hm z z'
  id z := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp a b := ⟨a.h ≫ b.h, a.k ≫ b.k, by
    rw [Functor.map_comp, Functor.map_comp, ra2 a.hi, b.hi, Category.assoc]⟩
  id_comp a := Hm.ext (Category.id_comp _) (Category.id_comp _)
  comp_id a := Hm.ext (Category.comp_id _) (Category.comp_id _)
  assoc a b c := Hm.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

theorem hm_ext {U : Bs C} {z z' : Ob t u U} {a b : z ⟶ z'} (h1 : a.h = b.h)
    (h2 : a.k = b.k) : a = b := Hm.ext h1 h2

theorem comp_h {U : Bs C} {z z' z'' : Ob t u U} (a : z ⟶ z') (b : z' ⟶ z'') :
    (a ≫ b).h = a.h ≫ b.h := rfl
theorem comp_k {U : Bs C} {z z' z'' : Ob t u U} (a : z ⟶ z') (b : z' ⟶ z'') :
    (a ≫ b).k = a.k ≫ b.k := rfl
theorem id_h {U : Bs C} (z : Ob t u U) : (𝟙 z : z ⟶ z).h = 𝟙 _ := rfl
theorem id_k {U : Bs C} (z : Ob t u U) : (𝟙 z : z ⟶ z).k = 𝟙 _ := rfl

theorem eq_h {U : Bs C} {z z' : Ob t u U} (e : z = z') :
    (eqToHom e).h = eqToHom (congrArg Ob.x e) := by subst e; rfl
theorem eq_k {U : Bs C} {z z' : Ob t u U} (e : z = z') :
    (eqToHom e).k = eqToHom (congrArg Ob.y e) := by subst e; rfl

def obIso {U : Bs C} {z z' : Ob t u U} (e : z.x ≅ z'.x) (e' : z.y ≅ z'.y)
    (hi : z.i ≫ (u.app U).toFunctor.map e'.hom = (t.app U).toFunctor.map e.hom ≫ z'.i) :
    z ≅ z' where
  hom := ⟨e.hom, e'.hom, hi⟩
  inv := ⟨e.inv, e'.inv, by
      rw [← cancel_epi ((t.app U).toFunctor.map e.hom), ← ra2 hi, ← Functor.map_comp,
        ← Functor.map_comp_assoc]; simp⟩
  hom_inv_id := Hm.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Hm.ext e.inv_hom_id e'.inv_hom_id

def mapF {U V : Bs C} (f : U ⟶ V) : Ob t u U ⥤ Ob t u V where
  obj z := ⟨(B.map f).toFunctor.obj z.x, (D.map f).toFunctor.obj z.y, tr t u f z.i⟩
  map a := ⟨(B.map f).toFunctor.map a.h, (D.map f).toFunctor.map a.k,
    tr_hom t u f _ _ _ _ a.hi⟩
  map_id z := Hm.ext (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
  map_comp a b := Hm.ext (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)

theorem co_assoc (F : Fb C) {b₀ b₁ b₂ b₃ : Bs C} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
      (F.mapComp (f ≫ g) h).hom ≫
        (F.mapComp f g).hom ▷ F.map h ≫ (α_ (F.map f) (F.map g) (F.map h)).hom ≫
          F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv = eqToHom (by simp) := by
  rw [← F.map₂_associator, Subsingleton.elim (α_ f g h).hom (eqToHom (by simp)),
    PrelaxFunctor.map₂_eqToHom]

theorem co_left (F : Fb C) {b₀ b₁ : Bs C} (f : b₀ ⟶ b₁) :
      (F.mapComp (𝟙 b₀) f).hom ≫ (F.mapId b₀).hom ▷ F.map f ≫ (λ_ (F.map f)).hom =
        eqToHom (by simp) := by
  rw [← F.map₂_left_unitor, Subsingleton.elim (λ_ f).hom (eqToHom (by simp)),
    PrelaxFunctor.map₂_eqToHom]

theorem co_right (F : Fb C) {b₀ b₁ : Bs C} (f : b₀ ⟶ b₁) :
      (F.mapComp f (𝟙 b₁)).hom ≫ F.map f ◁ (F.mapId b₁).hom ≫ (ρ_ (F.map f)).hom =
        eqToHom (by simp) := by
  rw [← F.map₂_right_unitor, Subsingleton.elim (ρ_ f).hom (eqToHom (by simp)),
    PrelaxFunctor.map₂_eqToHom]

theorem app_eqToHom {P Q : Cat.{1,1}} {F G : P ⟶ Q} (e : F = G) (x : P) :
    (eqToHom e).toNatTrans.app x = eqToHom (by rw [e]) := by subst e; rfl

variable (t u)

def zId (U : Bs C) : (mapF (𝟙 U) : Ob t u U ⥤ Ob t u U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun z => obIso ((Cat.Hom.toNatIso (B.mapId U)).app z.x)
    ((Cat.Hom.toNatIso (D.mapId U)).app z.y) (tr_id t u U z.i))
    (fun a => Hm.ext ((B.mapId U).hom.toNatTrans.naturality a.h)
      ((D.mapId U).hom.toNatTrans.naturality a.k))

def zComp {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) :
    (mapF (f ≫ g) : Ob t u U ⥤ Ob t u W) ≅ mapF f ⋙ mapF g :=
  NatIso.ofComponents (fun z => obIso ((Cat.Hom.toNatIso (B.mapComp f g)).app z.x)
    ((Cat.Hom.toNatIso (D.mapComp f g)).app z.y) (tr_comp t u f g z.i))
    (fun a => Hm.ext ((B.mapComp f g).hom.toNatTrans.naturality a.h)
      ((D.mapComp f g).hom.toNatTrans.naturality a.k))

def zz : Fb C :=
  pseudofunctorOfIsLocallyDiscrete (fun U => Cat.of (Ob t u U)) (fun f => (mapF f).toCatHom)
    (fun U => Cat.Hom.isoMk (zId t u U)) (fun f g => Cat.Hom.isoMk (zComp t u f g))
    (fun f g h => by
      ext z
      rw [app_eqToHom]
      apply hm_ext
      · rw [eq_h]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.x) (co_assoc B f g h)).trans
          (app_eqToHom _ _))
        rfl
      · rw [eq_k]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.y) (co_assoc D f g h)).trans
          (app_eqToHom _ _))
        rfl)
    (fun f => by
      ext z
      rw [app_eqToHom]
      apply hm_ext
      · rw [eq_h]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.x) (co_left B f)).trans
          (app_eqToHom _ _))
        rfl
      · rw [eq_k]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.y) (co_left D f)).trans
          (app_eqToHom _ _))
        rfl)
    (fun f => by
      ext z
      rw [app_eqToHom]
      apply hm_ext
      · rw [eq_h]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.x) (co_right B f)).trans
          (app_eqToHom _ _))
        rfl
      · rw [eq_k]
        refine Eq.trans ?_ ((congrArg (fun q => q.toNatTrans.app z.y) (co_right D f)).trans
          (app_eqToHom _ _))
        rfl)

variable {t u}

def pxF (U : Bs C) : Ob t u U ⥤ B.obj U where
  obj z := z.x
  map a := a.h
def pyF (U : Bs C) : Ob t u U ⥤ D.obj U where
  obj z := z.y
  map a := a.k

def mkST {P Q : Fb C} (F : ∀ U, P.obj U ⥤ Q.obj U)
    (n : ∀ {U V : Bs C} (f : U ⟶ V), (P.map f).toFunctor ⋙ F V ≅ F U ⋙ (Q.map f).toFunctor)
    (hid : ∀ (U : Bs C) (x : P.obj U), (n (𝟙 U)).hom.app x ≫
      (Q.mapId U).hom.toNatTrans.app ((F U).obj x) = (F U).map ((P.mapId U).hom.toNatTrans.app x))
    (hcomp : ∀ {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (x : P.obj U), (n (f ≫ g)).hom.app x ≫
      (Q.mapComp f g).hom.toNatTrans.app ((F U).obj x) =
        (F W).map ((P.mapComp f g).hom.toNatTrans.app x) ≫
          (n g).hom.app ((P.map f).toFunctor.obj x) ≫ (Q.map g).toFunctor.map ((n f).hom.app x)) :
    Pseudofunctor.StrongTrans P Q where
  app U := (F U).toCatHom
  naturality f := Cat.Hom.isoMk (n f)
  naturality_naturality {U V f g} e := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id U := by
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    refine (hid U x).trans ?_
    simp
  naturality_comp f g := by
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    refine (hcomp f g x).trans ?_
    simp

variable (t u)

def pp : Pseudofunctor.StrongTrans (zz t u) B :=
  mkST (P := zz t u) (Q := B) (fun U => pxF U) (fun {U V} f => NatIso.ofComponents
    (F := (mapF f : Ob t u U ⥤ Ob t u V) ⋙ pxF V) (G := pxF U ⋙ (B.map f).toFunctor)
    (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ _ => Category.id_comp _)
    (fun f g z => by
      refine (Category.id_comp _).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => _ ≫ 𝟙 _ ≫ q)
        (CategoryTheory.Functor.map_id (B.map g).toFunctor _)).symm
      exact ((congrArg (fun q => _ ≫ q) (Category.comp_id _)).trans (Category.comp_id _)).symm)

def qq : Pseudofunctor.StrongTrans (zz t u) D :=
  mkST (P := zz t u) (Q := D) (fun U => pyF U) (fun {U V} f => NatIso.ofComponents
    (F := (mapF f : Ob t u U ⥤ Ob t u V) ⋙ pyF V) (G := pyF U ⋙ (D.map f).toFunctor)
    (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ _ => Category.id_comp _)
    (fun f g z => by
      refine (Category.id_comp _).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => _ ≫ 𝟙 _ ≫ q)
        (CategoryTheory.Functor.map_id (D.map g).toFunctor _)).symm
      exact ((congrArg (fun q => _ ≫ q) (Category.comp_id _)).trans (Category.comp_id _)).symm)

theorem nt_vcomp (P : Pseudofunctor.StrongTrans Y B) (T : Pseudofunctor.StrongTrans B A)
    {U V : Bs C} (f : U ⟶ V) (x : Y.obj U) :
    (nt (P.vcomp T) f x).hom = (T.app V).toFunctor.map (nt P f x).hom ≫
      (nt T f ((P.app U).toFunctor.obj x)).hom := by
  have h : ((P.vcomp T).naturality f).hom = (α_ _ _ _).inv ≫ (P.naturality f).hom ▷ T.app V ≫
      (α_ _ _ _).hom ≫ P.app U ◁ (T.naturality f).hom ≫ (α_ _ _ _).inv := by
    simp [Pseudofunctor.StrongTrans.vcomp, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
      Oplax.OplaxTrans.vcomp]
    rfl
  refine (congrArg (fun z => z.toNatTrans.app x) h).trans ?_
  simp
  rfl

theorem tr_aux (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    {U V : Bs C} (f : U ⟶ V) {x : B.obj U} {y : D.obj U} {x0 : B.obj V} {y0 : D.obj V}
    (i0 : (T.app V).toFunctor.obj x0 ⟶ (L.app V).toFunctor.obj y0)
    (i1 : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y)
    (g : x0 ⟶ (B.map f).toFunctor.obj x) (g' : y0 ⟶ (D.map f).toFunctor.obj y) :
    i0 ≫ (L.app V).toFunctor.map g' ≫ (nt L f y).hom =
        ((T.app V).toFunctor.map g ≫ (nt T f x).hom) ≫ (A.map f).toFunctor.map i1 ↔
      i0 ≫ (L.app V).toFunctor.map g' = (T.app V).toFunctor.map g ≫ tr T L f i1 := by
  unfold tr
  rw [← cancel_mono (nt L f y).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem md_nat {P Q : Pseudofunctor.StrongTrans Y A} (m : Pseudofunctor.StrongTrans.Modification P Q)
    {U V : Bs C} (f : U ⟶ V) (x : Y.obj U) :
    (m.app V).toNatTrans.app ((Y.map f).toFunctor.obj x) ≫ (nt Q f x).hom =
      (nt P f x).hom ≫ (A.map f).toFunctor.map ((m.app U).toNatTrans.app x) := by
  have h := congrArg (fun z => z.toNatTrans.app x) (m.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  exact h

def mkMd {P Q : Pseudofunctor.StrongTrans Y A} (m : ∀ U, (P.app U).toFunctor ⟶ (Q.app U).toFunctor)
    (h : ∀ {U V : Bs C} (f : U ⟶ V) (x : Y.obj U),
      (m V).app ((Y.map f).toFunctor.obj x) ≫ (nt Q f x).hom =
        (nt P f x).hom ≫ (A.map f).toFunctor.map ((m U).app x)) :
    Pseudofunctor.StrongTrans.Modification P Q where
  app U := NatTrans.toCatHom₂ (m U)
  naturality f := by
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    exact h f x

def aa : Pseudofunctor.StrongTrans.Modification ((pp t u).vcomp t) ((qq t u).vcomp u) :=
  mkMd (P := (pp t u).vcomp t) (Q := (qq t u).vcomp u)
    (fun U => (show pxF U ⋙ (t.app U).toFunctor ⟶ pyF U ⋙ (u.app U).toFunctor from
      { app := fun z => z.i, naturality := fun _ _ a => a.hi.symm }))
    (fun {U V} f z => by
      refine (congrArg (fun q => _ ≫ q) (nt_vcomp (qq t u) u f z)).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => q ≫ _) (nt_vcomp (pp t u) t f z)).symm
      refine (tr_aux t u f (tr t u f (Ob.i z)) (Ob.i z) (𝟙 _) (𝟙 _)).2 ?_
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp])

variable {t u}

theorem nt_comp' (T : Pseudofunctor.StrongTrans B A) {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W)
    (fg : U ⟶ W) (e : f ≫ g = fg) (x : B.obj U) :
    (nt T fg x).hom ≫ (A.mapComp' f g fg e).hom.toNatTrans.app ((T.app U).toFunctor.obj x) =
      (T.app W).toFunctor.map ((B.mapComp' f g fg e).hom.toNatTrans.app x) ≫
        (nt T g ((B.map f).toFunctor.obj x)).hom ≫ (A.map g).toFunctor.map (nt T f x).hom := by
  subst e
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact nt_comp T f g x

abbrev mc (F : Fb C) {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W)
    (fg : U ⟶ W) (e : f ≫ g = fg) (x : F.obj U) :
    (F.map fg).toFunctor.obj x ≅ (F.map g).toFunctor.obj ((F.map f).toFunctor.obj x) :=
  (Cat.Hom.toNatIso (F.mapComp' f g fg e)).app x

theorem mc_h {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u U) : Hm.h (mc (zz t u) f g fg e z).hom = (mc B f g fg e z.x).hom := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_k {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u U) : Hm.k (mc (zz t u) f g fg e z).hom = (mc D f g fg e z.y).hom := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_h' {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u U) : Hm.h (mc (zz t u) f g fg e z).inv = (mc B f g fg e z.x).inv := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_k' {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u U) : Hm.k (mc (zz t u) f g fg e z).inv = (mc D f g fg e z.y).inv := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

def ut (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A) {U V : Bs C}
    (f : U ⟶ V) {x : B.obj U} {y : D.obj U}
    (i : (T.app V).toFunctor.obj ((B.map f).toFunctor.obj x) ⟶
      (L.app V).toFunctor.obj ((D.map f).toFunctor.obj y)) :
    (A.map f).toFunctor.obj ((T.app U).toFunctor.obj x) ⟶
      (A.map f).toFunctor.obj ((L.app U).toFunctor.obj y) :=
  (nt T f x).inv ≫ i ≫ (nt L f y).hom

theorem tr_ut (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A) {U V : Bs C}
    (f : U ⟶ V) {x : B.obj U} {y : D.obj U}
    (i : (T.app V).toFunctor.obj ((B.map f).toFunctor.obj x) ⟶
      (L.app V).toFunctor.obj ((D.map f).toFunctor.obj y))
    (i0 : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y)
    (h : (A.map f).toFunctor.map i0 = ut T L f i) : tr T L f i0 = i := by
  unfold tr
  rw [h]
  unfold ut
  simp

theorem ut_comp (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    {x : B.obj U} {y : D.obj U}
    (i : (T.app V).toFunctor.obj ((B.map f).toFunctor.obj x) ⟶
      (L.app V).toFunctor.obj ((D.map f).toFunctor.obj y)) :
    (mc A f g fg e _).hom ≫ (A.map g).toFunctor.map (ut T L f i) =
      ut T L fg ((T.app W).toFunctor.map (mc B f g fg e x).hom ≫ tr T L g i ≫
        (L.app W).toFunctor.map (mc D f g fg e y).inv) ≫ (mc A f g fg e _).hom := by
  have h1 : (nt T fg x).hom ≫ (mc A f g fg e _).hom = _ := nt_comp' T f g fg e x
  have h2 : (nt L fg y).hom ≫ (mc A f g fg e _).hom = _ := nt_comp' L f g fg e y
  unfold ut tr
  rw [← cancel_epi (nt T fg x).hom]
  simp only [Category.assoc, Functor.map_comp, Iso.hom_inv_id_assoc]
  rw [ra3 h1, h2]
  have s1 : (A.map g).toFunctor.map (nt T f x).hom ≫ (A.map g).toFunctor.map (nt T f x).inv = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg _ (nt T f x).hom_inv_id).trans (CategoryTheory.Functor.map_id _ _)
  have h3 : (L.app W).toFunctor.map (mc D f g fg e y).inv ≫
      (L.app W).toFunctor.map ((D.mapComp' f g fg e).hom.toNatTrans.app y) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg _ (mc D f g fg e y).inv_hom_id).trans (CategoryTheory.Functor.map_id _ _)
  rw [ra1 s1, ra1 h3, Iso.inv_hom_id_assoc]
  rfl

theorem tr_faith (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    {U V : Bs C} (f : U ⟶ V) {x x' : B.obj U} {y y' : D.obj U}
    (i : (T.app U).toFunctor.obj x ⟶ (L.app U).toFunctor.obj y)
    (i' : (T.app U).toFunctor.obj x' ⟶ (L.app U).toFunctor.obj y') (h : x ⟶ x') (k : y ⟶ y')
    (H : tr T L f i ≫ (L.app V).toFunctor.map ((D.map f).toFunctor.map k) =
      (T.app V).toFunctor.map ((B.map f).toFunctor.map h) ≫ tr T L f i') :
    (A.map f).toFunctor.map (i ≫ (L.app U).toFunctor.map k) =
      (A.map f).toFunctor.map ((T.app U).toFunctor.map h ≫ i') := by
  have h1 := nt_nat L f k
  have h2 := nt_nat T f h
  unfold tr at H
  rw [← cancel_mono (nt L f y').hom, ← cancel_epi (nt T f x).inv] at H
  simp only [Category.assoc] at H
  rw [h1, Iso.inv_hom_id_assoc, ra2 h2, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at H
  rw [Functor.map_comp, Functor.map_comp, H]

theorem keyL {P Q R : Type*} [Category P] [Category Q] [Category R] (T : P ⥤ R) (L : Q ⥤ R)
    {b0 b1 b2 b1' b2' : P} {c0 c1 c2 c1' c2' : Q} (a1 : b0 ≅ b1) (a2 : b0 ≅ b2) (d1 : c0 ≅ c1)
    (d2 : c0 ≅ c2) (p1 : T.obj b1 ⟶ L.obj c1) (p2 : T.obj b2 ⟶ L.obj c2) (e1 : b1 ⟶ b1')
    (e2 : b2 ⟶ b2') (g1 : c1 ⟶ c1') (g2 : c2 ⟶ c2') (hg : IsIso g2) (m1 : T.obj b1' ⟶ L.obj c1')
    (m2 : T.obj b2' ⟶ L.obj c2') (β : b1' ⟶ b2') (γ : c1' ⟶ c2')
    (t1 : p1 ≫ L.map g1 = T.map e1 ≫ m1) (t2 : p2 ≫ L.map g2 = T.map e2 ≫ m2)
    (cx : e1 ≫ β = (a1.inv ≫ a2.hom) ≫ e2) (cy : g1 ≫ γ = (d1.inv ≫ d2.hom) ≫ g2)
    (hm : m1 ≫ L.map γ = T.map β ≫ m2) :
    T.map a1.hom ≫ p1 ≫ L.map d1.inv = T.map a2.hom ≫ p2 ≫ L.map d2.inv := by
  rw [← cancel_mono (L.map (d2.hom ≫ g2))]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc] at cx cy ⊢
  rw [← cy, Functor.map_comp, ra2 t1, hm, t2, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, cx, Iso.hom_inv_id_assoc]

theorem conjL {R : Type*} [Category R] {r s x1 x2 y1 y2 : R} (a1 : r ≅ x1) (a2 : r ≅ x2)
    (d1 : s ≅ y1) (d2 : s ≅ y2) (n1 : x1 ⟶ y1) (n2 : x2 ⟶ y2) (k : r ⟶ s)
    (c1 : a1.hom ≫ n1 = k ≫ d1.hom) (c2 : a2.hom ≫ n2 = k ≫ d2.hom) :
    n1 ≫ d1.inv ≫ d2.hom = (a1.inv ≫ a2.hom) ≫ n2 := by
  rw [← cancel_epi a1.hom, ra2 c1]
  simp [c2]

section desc
variable {ι : Type 1} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

theorem ob_hom (F : Fb C) (M : F.obj (.mk (op S))) {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q) :
    ((F.toDescentData f).obj M).hom q f₁ f₂ h1 h2 =
      (mc F (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by subst h1; rfl) M).inv ≫
        (mc F (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by subst h2; rfl) M).hom := rfl

variable {f}

theorem ob_h (z : Ob t u (.mk (op S))) {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q) :
    Hm.h ((((zz t u).toDescentData f).obj z).hom q f₁ f₂ h1 h2) =
      ((B.toDescentData f).obj z.x).hom q f₁ f₂ h1 h2 :=
  congrArg₂ (fun a b => a ≫ b) (mc_h' _ _ _ (by subst h1; rfl) z) (mc_h _ _ _ (by subst h2; rfl) z)

theorem ob_k (z : Ob t u (.mk (op S))) {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q) :
    Hm.k ((((zz t u).toDescentData f).obj z).hom q f₁ f₂ h1 h2) =
      ((D.toDescentData f).obj z.y).hom q f₁ f₂ h1 h2 :=
  congrArg₂ (fun a b => a ≫ b) (mc_k' _ _ _ (by subst h1; rfl) z) (mc_k _ _ _ (by subst h2; rfl) z)


def eB (E : (zz t u).DescentData f) : B.DescentData f where
  obj i := Ob.x (E.obj i)
  hom Y q i₁ i₂ f₁ f₂ h1 h2 := Hm.h (E.hom q f₁ f₂ h1 h2)
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2 := by
    refine Eq.trans ?_ (congrArg Hm.h (E.pullHom_hom g q q' hq f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2))
    refine congrArg₂ (fun a b => a ≫ (B.map g.op.toLoc).toFunctor.map (Hm.h (E.hom q f₁ f₂ h1 h2)) ≫ b)
      (mc_h _ _ _ (by subst hg1; rfl) _).symm (mc_h' _ _ _ (by subst hg2; rfl) _).symm
  hom_self Y q i g h := congrArg Hm.h (E.hom_self q g h)
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ h1 h2 h3 := congrArg Hm.h (E.hom_comp q f₁ f₂ f₃ h1 h2 h3)

def eD (E : (zz t u).DescentData f) : D.DescentData f where
  obj i := Ob.y (E.obj i)
  hom Y q i₁ i₂ f₁ f₂ h1 h2 := Hm.k (E.hom q f₁ f₂ h1 h2)
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2 := by
    refine Eq.trans ?_ (congrArg Hm.k (E.pullHom_hom g q q' hq f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2))
    refine congrArg₂ (fun a b => a ≫ (D.map g.op.toLoc).toFunctor.map (Hm.k (E.hom q f₁ f₂ h1 h2)) ≫ b)
      (mc_k _ _ _ (by subst hg1; rfl) _).symm (mc_k' _ _ _ (by subst hg2; rfl) _).symm
  hom_self Y q i g h := congrArg Hm.k (E.hom_self q g h)
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ h1 h2 h3 := congrArg Hm.k (E.hom_comp q f₁ f₂ f₃ h1 h2 h3)

/-- descent of one gluing morphism -/
theorem glue (T : Pseudofunctor.StrongTrans B A) (L : Pseudofunctor.StrongTrans D A)
    [(A.toDescentData f).Full] {EB : B.DescentData f} {ED : D.DescentData f}
    {x : B.obj (.mk (op S))} {y : D.obj (.mk (op S))}
    (ex : (B.toDescentData f).obj x ≅ EB) (ey : (D.toDescentData f).obj y ≅ ED)
    (m : ∀ i, (T.app _).toFunctor.obj (EB.obj i) ⟶ (L.app _).toFunctor.obj (ED.obj i))
    (hm : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q),
      tr T L f₁.op.toLoc (m i₁) ≫ (L.app _).toFunctor.map (ED.hom q f₁ f₂ h1 h2) =
        (T.app _).toFunctor.map (EB.hom q f₁ f₂ h1 h2) ≫ tr T L f₂.op.toLoc (m i₂)) :
    ∃ i0 : (T.app _).toFunctor.obj x ⟶ (L.app _).toFunctor.obj y, ∀ i,
      tr T L (f i).op.toLoc i0 ≫ (L.app _).toFunctor.map (ey.hom.hom i) =
        (T.app _).toFunctor.map (ex.hom.hom i) ≫ m i := by
  let ψ : ∀ i, (T.app _).toFunctor.obj ((B.map (f i).op.toLoc).toFunctor.obj x) ⟶
      (L.app _).toFunctor.obj ((D.map (f i).op.toLoc).toFunctor.obj y) := fun i =>
    (T.app _).toFunctor.map (ex.hom.hom i) ≫ m i ≫ (L.app _).toFunctor.map (ey.inv.hom i)
  have ey1 : ∀ i, ey.inv.hom i ≫ ey.hom.hom i = 𝟙 _ := fun i =>
    congrArg (fun q => q.hom i) ey.inv_hom_id
  have ey2 : ∀ i, ey.hom.hom i ≫ ey.inv.hom i = 𝟙 _ := fun i =>
    congrArg (fun q => q.hom i) ey.hom_inv_id
  have hψ : ∀ i, ψ i ≫ (L.app _).toFunctor.map (ey.hom.hom i) =
      (T.app _).toFunctor.map (ex.hom.hom i) ≫ m i := by
    intro i
    have h := (L.app _).toFunctor.congr_map (ey1 i)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    simp only [ψ, Category.assoc]
    refine (congrArg (fun q => _ ≫ _ ≫ q) h).trans ?_
    rw [Category.comp_id]
    rfl
  let Φ : (A.toDescentData f).obj ((T.app _).toFunctor.obj x) ⟶
      (A.toDescentData f).obj ((L.app _).toFunctor.obj y) :=
    { hom := fun i => ut T L (f i).op.toLoc (ψ i)
      comm := by
        intro Y q i₁ i₂ f₁ f₂ h1 h2
        have t1 := tr_hom T L f₁.op.toLoc _ _ _ _ (hψ i₁)
        have t2 := tr_hom T L f₂.op.toLoc _ _ _ _ (hψ i₂)
        have cx := ex.hom.comm q f₁ f₂ h1 h2
        have cy := ey.hom.comm q f₁ f₂ h1 h2
        rw [ob_hom] at cx cy
        have hmm := hm q f₁ f₂ h1 h2
        have hiso : IsIso (ey.hom.hom i₂) := ⟨ey.inv.hom i₂, ey2 i₂, ey1 i₂⟩
        have hg := Functor.map_isIso (D.map f₂.op.toLoc).toFunctor (ey.hom.hom i₂)
        have key := keyL _ _ _ _ _ _ _ _ _ _ _ _ hg _ _ _ _ t1 t2 cx cy hmm
        rw [ob_hom, ob_hom]
        have c1 := ut_comp T L (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by subst h1; rfl) (ψ i₁)
        have c2 := ut_comp T L (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by subst h2; rfl) (ψ i₂)
        rw [key] at c1
        exact conjL _ _ _ _ _ _ _ c1 c2 }
  obtain ⟨i0, hi0⟩ := (A.toDescentData f).map_surjective Φ
  refine ⟨i0, fun i => ?_⟩
  rw [tr_ut T L (f i).op.toLoc (ψ i) i0 (congrArg (fun q => q.hom i) hi0)]
  exact hψ i

theorem zz_equiv [(A.toDescentData f).Full] [(A.toDescentData f).Faithful]
    [(B.toDescentData f).IsEquivalence] [(D.toDescentData f).IsEquivalence] :
    ((zz t u).toDescentData f).IsEquivalence where
  faithful := ⟨fun {z z'} g g' h => by
    apply hm_ext
    · apply (B.toDescentData f).map_injective
      ext i
      exact congrArg (fun q => Hm.h (q.hom i)) h
    · apply (D.toDescentData f).map_injective
      ext i
      exact congrArg (fun q => Hm.k (q.hom i)) h⟩
  full := ⟨fun {z z'} Φ => by
    let ΦB : (B.toDescentData f).obj (Ob.x z) ⟶ (B.toDescentData f).obj (Ob.x z') :=
      { hom := fun i => Hm.h (Φ.hom i)
        comm := fun Y q i₁ i₂ f₁ f₂ h1 h2 => by
          have h := congrArg Hm.h (Φ.comm q f₁ f₂ h1 h2)
          exact (congrArg (fun r => _ ≫ r) (ob_h z' q f₁ f₂ h1 h2)).symm.trans
            (h.trans (congrArg (fun r => r ≫ _) (ob_h z q f₁ f₂ h1 h2))) }
    let ΦD : (D.toDescentData f).obj (Ob.y z) ⟶ (D.toDescentData f).obj (Ob.y z') :=
      { hom := fun i => Hm.k (Φ.hom i)
        comm := fun Y q i₁ i₂ f₁ f₂ h1 h2 => by
          have h := congrArg Hm.k (Φ.comm q f₁ f₂ h1 h2)
          exact (congrArg (fun r => _ ≫ r) (ob_k z' q f₁ f₂ h1 h2)).symm.trans
            (h.trans (congrArg (fun r => r ≫ _) (ob_k z q f₁ f₂ h1 h2))) }
    obtain ⟨h, hh⟩ := (B.toDescentData f).map_surjective ΦB
    obtain ⟨k, hk⟩ := (D.toDescentData f).map_surjective ΦD
    have hh' : ∀ i, (B.map (f i).op.toLoc).toFunctor.map h = Hm.h (Φ.hom i) := fun i =>
      congrArg (fun q => q.hom i) hh
    have hk' : ∀ i, (D.map (f i).op.toLoc).toFunctor.map k = Hm.k (Φ.hom i) := fun i =>
      congrArg (fun q => q.hom i) hk
    refine ⟨⟨h, k, ?_⟩, ?_⟩
    · apply (A.toDescentData f).map_injective
      ext i
      apply tr_faith
      rw [hh', hk']
      exact Hm.hi (Φ.hom i)
    · ext i
      exact hm_ext (hh' i) (hk' i)⟩
  essSurj := ⟨fun E => by
    let ex := (B.toDescentData f).objObjPreimageIso (eB E)
    let ey := (D.toDescentData f).objObjPreimageIso (eD E)
    obtain ⟨i0, h0⟩ := glue t u ex ey (fun i => Ob.i (E.obj i))
      (fun q _ _ f₁ f₂ h1 h2 => Hm.hi (E.hom q f₁ f₂ h1 h2))
    refine ⟨⟨_, _, i0⟩, ⟨Pseudofunctor.DescentData.isoMk (fun i => obIso
      ⟨ex.hom.hom i, ex.inv.hom i, congrArg (fun q => q.hom i) ex.hom_inv_id,
        congrArg (fun q => q.hom i) ex.inv_hom_id⟩
      ⟨ey.hom.hom i, ey.inv.hom i, congrArg (fun q => q.hom i) ey.hom_inv_id,
        congrArg (fun q => q.hom i) ey.inv_hom_id⟩ (h0 i)) ?_⟩⟩
    intro Y q i₁ i₂ f₁ f₂ h1 h2
    apply hm_ext
    · exact (ex.hom.comm q f₁ f₂ h1 h2).trans (congrArg (fun r => r ≫ _)
        (ob_h (t := t) (u := u) ⟨_, _, i0⟩ q f₁ f₂ h1 h2)).symm
    · exact (ey.hom.comm q f₁ f₂ h1 h2).trans (congrArg (fun r => r ≫ _)
        (ob_k (t := t) (u := u) ⟨_, _, i0⟩ q f₁ f₂ h1 h2)).symm⟩

end desc

theorem zz_stack (J : GrothendieckTopology C) (hA : A.IsStack J) (hB : B.IsStack J)
    (hD : D.IsStack J) : (zz t u).IsStack J := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  rw [Pseudofunctor.isStackFor_iff]
  have h1 := (Pseudofunctor.isStackFor_iff _ _).1 (A.isStackFor' R hR)
  have h2 := (Pseudofunctor.isStackFor_iff _ _).1 (B.isStackFor' R hR)
  have h3 := (Pseudofunctor.isStackFor_iff _ _).1 (D.isStackFor' R hR)
  exact zz_equiv

theorem zz_iso (hB : ∀ (U : Bs C) (x y : B.obj U) (g : x ⟶ y), IsIso g)
    (hD : ∀ (U : Bs C) (x y : D.obj U) (g : x ⟶ y), IsIso g) (U : Bs C)
    (x y : (zz t u).obj U) (g : x ⟶ y) : IsIso g := by
  have h1 := hB U _ _ (Hm.h g)
  have h2 := hD U _ _ (Hm.k g)
  exact (obIso (asIso (Hm.h g)) (asIso (Hm.k g)) (Hm.hi g)).isIso_hom


section base
open Pseudofunctor.LocallyDiscreteOpToCat Limits
variable {K : Type 1} [Category.{0} K] (G : C ⥤ K) (F : Fb K)

abbrev bc : Fb C := G.op.toPseudofunctor.comp F

theorem bc_mc {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (fg : W ⟶ U) (e : g ≫ f = fg)
    (x : F.obj (.mk (op (G.obj U)))) :
    mc (bc G F) f.op.toLoc g.op.toLoc fg.op.toLoc (by subst e; rfl) x =
      mc F (G.map f).op.toLoc (G.map g).op.toLoc (G.map fg).op.toLoc
        (by subst e; rw [G.map_comp]; rfl) x := by
  subst e
  ext
  have h : ((bc G F).mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).hom =
      (F.mapComp' (G.map f).op.toLoc (G.map g).op.toLoc (G.map (g ≫ f)).op.toLoc
        (by rw [G.map_comp]; rfl)).hom := ?_
  · exact congrArg (fun q : F.map (G.map (g ≫ f)).op.toLoc ⟶
      F.map (G.map f).op.toLoc ≫ F.map (G.map g).op.toLoc => q.toNatTrans.app x) h
  change (bc G F).map₂ _ ≫ (F.map₂ _ ≫ (F.mapComp _ _).hom) = F.map₂ _ ≫ (F.mapComp _ _).hom
  change F.map₂ _ ≫ (F.map₂ _ ≫ (F.mapComp _ _).hom) = F.map₂ _ ≫ (F.mapComp _ _).hom
  rw [← Category.assoc, ← F.map₂_comp]
  congr 1
  exact congrArg F.map₂ (Subsingleton.elim _ _)

theorem bc_pull {X₁ X₂ : C} {M₁ : F.obj (.mk (op (G.obj X₁)))} {M₂ : F.obj (.mk (op (G.obj X₂)))}
    {Y : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (F.map (G.map f₁).op.toLoc).toFunctor.obj M₁ ⟶ (F.map (G.map f₂).op.toLoc).toFunctor.obj M₂)
    {Y' : C} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h1 : g ≫ f₁ = gf₁) (h2 : g ≫ f₂ = gf₂) :
    pullHom (F := bc G F) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ g gf₁ gf₂ h1 h2 =
      pullHom (F := F) φ (G.map g) (G.map gf₁) (G.map gf₂) (by rw [← h1, G.map_comp])
        (by rw [← h2, G.map_comp]) :=
  congrArg₂ (fun a b => a ≫ (F.map (G.map g).op.toLoc).toFunctor.map φ ≫ b)
    (congrArg Iso.hom (bc_mc G F f₁ g gf₁ h1 M₁)) (congrArg Iso.inv (bc_mc G F f₂ g gf₂ h2 M₂))

theorem pull_nat (F : Fb K) {X₁ X₂ : K} {M₁ N₁ : F.obj (.mk (op X₁))} {M₂ N₂ : F.obj (.mk (op X₂))}
    {Y : K} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj N₂)
    (a : M₁ ⟶ N₁) (b : M₂ ⟶ N₂)
    (H : (F.map f₁.op.toLoc).toFunctor.map a ≫ ψ = φ ≫ (F.map f₂.op.toLoc).toFunctor.map b)
    {Y' : K} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h1 : g ≫ f₁ = gf₁) (h2 : g ≫ f₂ = gf₂) :
    (F.map gf₁.op.toLoc).toFunctor.map a ≫ pullHom ψ g gf₁ gf₂ h1 h2 =
      pullHom φ g gf₁ gf₂ h1 h2 ≫ (F.map gf₂.op.toLoc).toFunctor.map b := by
  have n1 := (F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by subst h1; rfl)).hom.toNatTrans.naturality a
  have n2 := (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by subst h2; rfl)).inv.toNatTrans.naturality b
  have H' := congrArg (F.map g.op.toLoc).toFunctor.map H
  rw [Functor.map_comp, Functor.map_comp] at H'
  unfold pullHom
  refine (ra2 n1 _).trans ?_
  simp only [Category.assoc]
  refine congrArg _ ?_
  refine (ra2 H' _).trans ?_
  exact congrArg _ n2

theorem pull_id' (F : Fb K) {X₁ : K} {M₁ : F.obj (.mk (op X₁))} {Y : K} {f₁ : Y ⟶ X₁}
    {Y' : K} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (h1 : g ≫ f₁ = gf₁) :
    pullHom (𝟙 ((F.map f₁.op.toLoc).toFunctor.obj M₁)) g gf₁ gf₁ h1 h1 = 𝟙 _ := by
  simp [pullHom]

theorem pull_comp (F : Fb K) {X₁ X₂ X₃ : K} {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {M₃ : F.obj (.mk (op X₃))} {Y : K} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    {Y' : K} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (h1 : g ≫ f₁ = gf₁) (h2 : g ≫ f₂ = gf₂) (h3 : g ≫ f₃ = gf₃) :
    pullHom φ g gf₁ gf₂ h1 h2 ≫ pullHom ψ g gf₂ gf₃ h2 h3 = pullHom (φ ≫ ψ) g gf₁ gf₃ h1 h3 := by
  simp [pullHom]

variable {G F}
variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan G]
variable {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

theorem ex_lift {P Q R : C} (a : P ⟶ R) (b : Q ⟶ R) {Y : K} (g₁ : Y ⟶ G.obj P) (g₂ : Y ⟶ G.obj Q)
    (h : g₁ ≫ G.map a = g₂ ≫ G.map b) : ∃ φ : Y ⟶ G.obj (pullback a b),
      φ ≫ G.map (pullback.fst a b) = g₁ ∧ φ ≫ G.map (pullback.snd a b) = g₂ :=
  ⟨((IsPullback.of_hasPullback a b).map G).lift g₁ g₂ h, IsPullback.lift_fst _ _ _ _,
    IsPullback.lift_snd _ _ _ _⟩

theorem lift_ext {P Q R : C} (a : P ⟶ R) (b : Q ⟶ R) {Y : K} {φ ψ : Y ⟶ G.obj (pullback a b)}
    (h1 : φ ≫ G.map (pullback.fst a b) = ψ ≫ G.map (pullback.fst a b))
    (h2 : φ ≫ G.map (pullback.snd a b) = ψ ≫ G.map (pullback.snd a b)) : φ = ψ :=
  ((IsPullback.of_hasPullback a b).map G).hom_ext h1 h2

noncomputable def eh (E : (bc G F).DescentData f) {Y : K} (q : Y ⟶ G.obj S) {i₁ i₂ : ι}
    (g₁ : Y ⟶ G.obj (X i₁)) (g₂ : Y ⟶ G.obj (X i₂)) (h1 : g₁ ≫ G.map (f i₁) = q)
    (h2 : g₂ ≫ G.map (f i₂) = q) :
    (F.map g₁.op.toLoc).toFunctor.obj (E.obj i₁) ⟶ (F.map g₂.op.toLoc).toFunctor.obj (E.obj i₂) :=
  pullHom (F := F) (f₁ := G.map (pullback.fst (f i₁) (f i₂))) (f₂ := G.map (pullback.snd (f i₁) (f i₂)))
    (E.hom (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
      (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm)
    (ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)).choose g₁ g₂
    (ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)).choose_spec.1
    (ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)).choose_spec.2

theorem eh_eq (E : (bc G F).DescentData f) {Y : K} (q : Y ⟶ G.obj S) {i₁ i₂ : ι}
    (g₁ : Y ⟶ G.obj (X i₁)) (g₂ : Y ⟶ G.obj (X i₂)) (h1 : g₁ ≫ G.map (f i₁) = q)
    (h2 : g₂ ≫ G.map (f i₂) = q) {W : C} (r : W ⟶ S) (w₁ : W ⟶ X i₁) (w₂ : W ⟶ X i₂)
    (e1 : w₁ ≫ f i₁ = r) (e2 : w₂ ≫ f i₂ = r) (φ : Y ⟶ G.obj W) (p1 : φ ≫ G.map w₁ = g₁)
    (p2 : φ ≫ G.map w₂ = g₂) :
    eh E q g₁ g₂ h1 h2 = pullHom (F := F) (f₁ := G.map w₁) (f₂ := G.map w₂)
      (E.hom r w₁ w₂ e1 e2) φ g₁ g₂ p1 p2 := by
  have H := E.pullHom_hom (pullback.lift w₁ w₂ (e1.trans e2.symm)) (pullback.fst (f i₁) (f i₂) ≫ f i₁) r
    (by rw [pullback.lift_fst_assoc, e1]) (pullback.fst (f i₁) (f i₂))
      (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm w₁ w₂ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  rw [← H]
  refine Eq.trans ?_ (congrArg (fun z => pullHom (F := F) (f₁ := G.map w₁) (f₂ := G.map w₂) z φ g₁ g₂ p1 p2)
    (bc_pull G F _ _ _ _ _ _)).symm
  refine Eq.trans ?_ (pullHom_pullHom (F := F) _ _ _ _ _ _ _ _ _ _ _).symm
  unfold eh
  have hs := (ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)).choose_spec
  congr 1
  apply lift_ext
  · rw [hs.1, Category.assoc, ← G.map_comp, pullback.lift_fst, p1]
  · rw [hs.2, Category.assoc, ← G.map_comp, pullback.lift_snd, p2]

theorem eh_map (E : (bc G F).DescentData f) {i₁ i₂ : ι} {W : C} (r : W ⟶ S) (w₁ : W ⟶ X i₁)
    (w₂ : W ⟶ X i₂) (e1 : w₁ ≫ f i₁ = r) (e2 : w₂ ≫ f i₂ = r) :
    eh E (G.map r) (G.map w₁) (G.map w₂) (by rw [← G.map_comp, e1]) (by rw [← G.map_comp, e2]) =
      E.hom r w₁ w₂ e1 e2 := by
  rw [eh_eq E _ _ _ _ _ r w₁ w₂ e1 e2 (𝟙 _) (Category.id_comp _) (Category.id_comp _)]
  exact pullHom_id _

noncomputable def eE (E : (bc G F).DescentData f) : F.DescentData (fun i => G.map (f i)) where
  obj i := E.obj i
  hom Y q i₁ i₂ g₁ g₂ h1 h2 := eh E q g₁ g₂ h1 h2
  pullHom_hom Y' Y g q q' hq i₁ i₂ g₁ g₂ h1 h2 gg₁ gg₂ p1 p2 := by
    obtain ⟨φ, a1, a2⟩ := ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)
    rw [eh_eq E q g₁ g₂ h1 h2 _ _ _ rfl pullback.condition.symm φ a1 a2,
      eh_eq E q' gg₁ gg₂ _ _ _ _ _ rfl pullback.condition.symm (g ≫ φ)
        (by rw [Category.assoc, a1, p1]) (by rw [Category.assoc, a2, p2])]
    exact pullHom_pullHom _ _ _ _ _ _ _ _ _ _ _
  hom_self Y q i g h := by
    rw [eh_eq E q g g h h (f i) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) g
      (by rw [G.map_id, Category.comp_id]) (by rw [G.map_id, Category.comp_id]), E.hom_self _ _ (Category.id_comp _)]
    exact pull_id' F _ _ _
  hom_comp Y q i₁ i₂ i₃ g₁ g₂ g₃ h1 h2 h3 := by
    obtain ⟨φ, a1, a2⟩ := ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)
    obtain ⟨ψ, b1, b2⟩ := ex_lift (pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃) φ g₃
      (by rw [G.map_comp, ← Category.assoc, a1, h1, h3])
    have c1 : ψ ≫ G.map (pullback.fst (pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃) ≫
        pullback.fst (f i₁) (f i₂)) = g₁ := by rw [G.map_comp, ← Category.assoc, b1, a1]
    have c2 : ψ ≫ G.map (pullback.fst (pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃) ≫
        pullback.snd (f i₁) (f i₂)) = g₂ := by rw [G.map_comp, ← Category.assoc, b1, a2]
    have e1 : (pullback.fst (pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃) ≫
        pullback.fst (f i₁) (f i₂)) ≫ f i₁ = pullback.snd _ _ ≫ f i₃ :=
      (Category.assoc _ _ _).trans pullback.condition
    have e2 : (pullback.fst (pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃) ≫
        pullback.snd (f i₁) (f i₂)) ≫ f i₂ = pullback.snd _ _ ≫ f i₃ :=
      (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) pullback.condition.symm).trans
        pullback.condition)
    rw [eh_eq E q g₁ g₂ h1 h2 _ _ _ e1 e2 ψ c1 c2, eh_eq E q g₂ g₃ h2 h3 _ _ _ e2 rfl ψ c2 b2,
      eh_eq E q g₁ g₃ h1 h3 _ _ _ e1 rfl ψ c1 b2, ← E.hom_comp _ _ _ _ e1 e2 rfl]
    exact pull_comp F _ _ _ _ _ _ _ _ _

theorem bc_equiv [(F.toDescentData (fun i => G.map (f i))).IsEquivalence] :
    ((bc G F).toDescentData f).IsEquivalence where
  faithful := ⟨fun {M N} a b h => by
    apply (F.toDescentData (fun i => G.map (f i))).map_injective
    ext i
    exact congrArg (fun q => q.hom i) h⟩
  full := ⟨fun {M N} Φ => by
    have key : ∀ (M : F.obj (.mk (op (G.obj S)))) {W : C} (r : W ⟶ S) {i₁ i₂ : ι} (w₁ : W ⟶ X i₁)
        (w₂ : W ⟶ X i₂) (e1 : w₁ ≫ f i₁ = r) (e2 : w₂ ≫ f i₂ = r),
        (((bc G F).toDescentData f).obj M).hom r w₁ w₂ e1 e2 =
        ((F.toDescentData (fun i => G.map (f i))).obj M).hom (G.map r) (G.map w₁) (G.map w₂)
          (by rw [← G.map_comp, e1]) (by rw [← G.map_comp, e2]) := by
      intro M W r i₁ i₂ w₁ w₂ e1 e2
      exact congrArg₂ (fun a b => a ≫ b) (congrArg Iso.inv (bc_mc G F (f i₁) w₁ r e1 M))
        (congrArg Iso.hom (bc_mc G F (f i₂) w₂ r e2 M))
    let Ψ : (F.toDescentData (fun i => G.map (f i))).obj M ⟶
        (F.toDescentData (fun i => G.map (f i))).obj N :=
      { hom := fun i => Φ.hom i
        comm := fun Y q i₁ i₂ g₁ g₂ h1 h2 => by
          obtain ⟨φ, a1, a2⟩ := ex_lift (f i₁) (f i₂) g₁ g₂ (h1.trans h2.symm)
          have hc := Φ.comm (pullback.fst (f i₁) (f i₂) ≫ f i₁) (pullback.fst (f i₁) (f i₂))
            (pullback.snd (f i₁) (f i₂)) rfl pullback.condition.symm
          have hq : φ ≫ G.map (pullback.fst (f i₁) (f i₂) ≫ f i₁) = q := by
            rw [G.map_comp, ← Category.assoc, a1, h1]
          rw [← (((F.toDescentData (fun i => G.map (f i))).obj M)).pullHom_hom φ _ q hq _ _
              (by rw [← G.map_comp]) (by rw [← G.map_comp, pullback.condition]) g₁ g₂ a1 a2,
            ← (((F.toDescentData (fun i => G.map (f i))).obj N)).pullHom_hom φ _ q hq _ _
              (by rw [← G.map_comp]) (by rw [← G.map_comp, pullback.condition]) g₁ g₂ a1 a2]
          apply pull_nat F
          exact (congrArg (fun z => _ ≫ z) (key N _ _ _ _ _)).symm.trans
            (hc.trans (congrArg (fun z => z ≫ _) (key M _ _ _ _ _))) }
    obtain ⟨a, ha⟩ := (F.toDescentData (fun i => G.map (f i))).map_surjective Ψ
    refine ⟨a, ?_⟩
    ext i
    exact congrArg (fun q => q.hom i) ha⟩
  essSurj := ⟨fun E => by
    have key : ∀ (M : F.obj (.mk (op (G.obj S)))) {W : C} (r : W ⟶ S) {i₁ i₂ : ι} (w₁ : W ⟶ X i₁)
        (w₂ : W ⟶ X i₂) (e1 : w₁ ≫ f i₁ = r) (e2 : w₂ ≫ f i₂ = r),
        (((bc G F).toDescentData f).obj M).hom r w₁ w₂ e1 e2 =
        ((F.toDescentData (fun i => G.map (f i))).obj M).hom (G.map r) (G.map w₁) (G.map w₂)
          (by rw [← G.map_comp, e1]) (by rw [← G.map_comp, e2]) := by
      intro M W r i₁ i₂ w₁ w₂ e1 e2
      exact congrArg₂ (fun a b => a ≫ b) (congrArg Iso.inv (bc_mc G F (f i₁) w₁ r e1 M))
        (congrArg Iso.hom (bc_mc G F (f i₂) w₂ r e2 M))
    let ex := (F.toDescentData (fun i => G.map (f i))).objObjPreimageIso (eE E)
    refine ⟨_, ⟨Pseudofunctor.DescentData.isoMk (F := bc G F) (fun i =>
      ⟨ex.hom.hom i, ex.inv.hom i, congrArg (fun q => q.hom i) ex.hom_inv_id,
        congrArg (fun q => q.hom i) ex.inv_hom_id⟩) ?_⟩⟩
    intro W r i₁ i₂ w₁ w₂ e1 e2
    have h := ex.hom.comm (G.map r) (G.map w₁) (G.map w₂) (by rw [← G.map_comp, e1])
      (by rw [← G.map_comp, e2])
    exact (congrArg (fun z => _ ≫ z) (eh_map E r w₁ w₂ e1 e2)).symm.trans
      (h.trans (congrArg (fun z => z ≫ _) (key _ r w₁ w₂ e1 e2)).symm)⟩

variable (G F) in
theorem bc_stack (J : GrothendieckTopology C) (L : GrothendieckTopology K)
    (hG : CoverPreserving J L G) (hF : F.IsStack L) : (bc G F).IsStack J := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  rw [Pseudofunctor.isStackFor_iff]
  have h := hG.cover_preserve hR
  have h1 : (F.toDescentData (fun i : R.arrows.category => G.map i.obj.hom)).IsEquivalence := by
    apply F.isEquivalence_toDescentData (J := L)
    refine L.superset_covering ?_ h
    rintro Y g ⟨Z, a, b, ha, rfl⟩
    exact ⟨_, b, _, ⟨(⟨Over.mk a, ha⟩ : R.arrows.category)⟩, rfl⟩
  exact bc_equiv

end base


section res
variable {K : Type 1} [Category.{0} K] (F : Fb K)

theorem asc {a b c d : Bs K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (fg : a ⟶ c) (gh : b ⟶ d)
    (k : a ⟶ d) (e1 : f ≫ g = fg) (e2 : g ≫ h = gh) (e3 : fg ≫ h = k) (e4 : f ≫ gh = k)
    (x : F.obj a) :
    (mc F fg h k e3 x).hom ≫ (F.map h).toFunctor.map (mc F f g fg e1 x).hom =
      (mc F f gh k e4 x).hom ≫ (mc F g h gh e2 ((F.map f).toFunctor.obj x)).hom := by
  subst e1 e2 e3
  have H := congrArg (fun q => q.toNatTrans.app x) (F.mapComp_assoc_left_hom f g h)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at H
  have h4 : (mc F f (g ≫ h) ((f ≫ g) ≫ h) e4 x).hom =
      (F.map₂ (α_ f g h).hom).toNatTrans.app x ≫ (F.mapComp f (g ≫ h)).hom.toNatTrans.app x := by
    rw [Subsingleton.elim (α_ f g h).hom (eqToIso e4.symm).hom]
    rfl
  rw [h4]
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  refine H.trans ?_
  simp

theorem mc_id {a b : Bs K} (e k : a ⟶ b) (i : a ⟶ a) (θ : i ⟶ 𝟙 a) (h : i ≫ e = k) (z : k ⟶ e)
    (x : F.obj a) : (mc F i e k h x).hom ≫ (F.map e).toFunctor.map
      ((F.map₂ θ ≫ (F.mapId a).hom).toNatTrans.app x) = (F.map₂ z).toNatTrans.app x := by
  obtain rfl : i = 𝟙 a := LocallyDiscrete.eq_of_hom θ
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  subst h
  rw [Subsingleton.elim z (λ_ e).hom, F.map₂_left_unitor, F.map₂_id, Category.id_comp (F.mapId a).hom]
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp, Cat.Hom₂.comp_app, Cat.whiskerRight_app]
  simp

theorem id_mc {a b : Bs K} (e k : a ⟶ b) (i : b ⟶ b) (θ : i ⟶ 𝟙 b) (h : e ≫ i = k) (z : k ⟶ e)
    (x : F.obj a) : (mc F e i k h x).hom ≫
      (F.map₂ θ ≫ (F.mapId b).hom).toNatTrans.app ((F.map e).toFunctor.obj x) =
        (F.map₂ z).toNatTrans.app x := by
  obtain rfl : i = 𝟙 b := LocallyDiscrete.eq_of_hom θ
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  subst h
  rw [Subsingleton.elim z (ρ_ e).hom, F.map₂_right_unitor, F.map₂_id, Category.id_comp (F.mapId b).hom]
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp, Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
  simp

theorem cube {x0 x1 x2 y0 y1 y2 : Bs K} (a : x0 ⟶ x1) (a' : x1 ⟶ x2) (aa : x0 ⟶ x2)
    (b : y0 ⟶ y1) (b' : y1 ⟶ y2) (bb : y0 ⟶ y2) (e0 : x0 ⟶ y0) (e1 : x1 ⟶ y1) (e2 : x2 ⟶ y2)
    (d01 : x0 ⟶ y1) (d12 : x1 ⟶ y2) (d02 : x0 ⟶ y2) (ha : a ≫ a' = aa) (hb : b ≫ b' = bb)
    (h1 : a ≫ e1 = d01) (h1' : e0 ≫ b = d01) (h2 : a' ≫ e2 = d12) (h2' : e1 ≫ b' = d12)
    (h3 : aa ≫ e2 = d02) (h3' : e0 ≫ bb = d02) (x : F.obj x0) :
    ((mc F aa e2 d02 h3 x).inv ≫ (mc F e0 bb d02 h3' x).hom) ≫
      (mc F b b' bb hb ((F.map e0).toFunctor.obj x)).hom =
    (F.map e2).toFunctor.map (mc F a a' aa ha x).hom ≫
      ((mc F a' e2 d12 h2 ((F.map a).toFunctor.obj x)).inv ≫
        (mc F e1 b' d12 h2' ((F.map a).toFunctor.obj x)).hom) ≫
      (F.map b').toFunctor.map ((mc F a e1 d01 h1 x).inv ≫ (mc F e0 b d01 h1' x).hom) := by
  have k1 : d01 ≫ b' = d02 := by rw [← h1', Category.assoc, hb, h3']
  have k2 : a ≫ d12 = d02 := by rw [← h2, ← Category.assoc, ha, h3]
  have s1 := asc F e0 b b' d01 bb d02 h1' hb k1 h3' x
  have s2 := asc F a e1 b' d01 d12 d02 h1 h2' k1 k2 x
  have s3 := asc F a a' e2 aa d12 d02 ha h2 h3 k2 x
  rw [← cancel_epi (mc F aa e2 d02 h3 x).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← s1, ra2 s3, Iso.hom_inv_id_assoc, ← ra2 s2, ← Functor.map_comp, Iso.hom_inv_id_assoc]

theorem nn_app {x0 x1 y0 y1 : Bs K} (a : x0 ⟶ x1) (e1 : x1 ⟶ y1) (e0 : x0 ⟶ y0) (b : y0 ⟶ y1)
    (h : a ≫ e1 = e0 ≫ b) (x : F.obj x0) :
    ((F.mapComp a e1).inv ≫ eqToHom (congrArg F.map h) ≫ (F.mapComp e0 b).hom).toNatTrans.app x =
      (mc F a e1 (a ≫ e1) rfl x).inv ≫ (mc F e0 b (a ≫ e1) h.symm x).hom := by
  have h4 : (F.mapComp' e0 b (a ≫ e1) h.symm).hom =
      eqToHom (congrArg F.map h) ≫ (F.mapComp e0 b).hom := by
    rw [← PrelaxFunctor.map₂_eqToHom F.toPrelaxFunctor _ _ h]
    rfl
  have h5 : (mc F e0 b (a ≫ e1) h.symm x).hom =
      (eqToHom (congrArg F.map h) ≫ (F.mapComp e0 b).hom).toNatTrans.app x :=
    congrArg (fun q : F.map (a ≫ e1) ⟶ F.map e0 ≫ F.map b => q.toNatTrans.app x) h4
  rw [h5]
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

variable (G₁ G₂ : C ⥤ K) (η : G₂ ⟶ G₁)

theorem bc_mc2 (G : C ⥤ K) {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (x : (bc G F).obj U) :
    ((bc G F).mapComp f g).hom.toNatTrans.app x =
      (mc F (G.map f.as.unop).op.toLoc (G.map g.as.unop).op.toLoc
        (G.map (g.as.unop ≫ f.as.unop)).op.toLoc (by rw [G.map_comp]; rfl) x).hom := by
  rw [← Pseudofunctor.mapComp'_eq_mapComp]
  exact congrArg Iso.hom (bc_mc G F f.as.unop g.as.unop _ rfl x)

theorem et_nat {U V : Bs C} (f : U ⟶ V) :
    (G₁.map f.as.unop).op.toLoc ≫ (η.app V.as.unop).op.toLoc =
      (η.app U.as.unop).op.toLoc ≫ (G₂.map f.as.unop).op.toLoc := by
  have h := congrArg (fun q => (Quiver.Hom.op q).toLoc) (η.naturality f.as.unop)
  exact h.symm

def rs : Pseudofunctor.StrongTrans (bc G₁ F) (bc G₂ F) :=
  mkST (P := bc G₁ F) (Q := bc G₂ F) (fun U => (F.map (η.app U.as.unop).op.toLoc).toFunctor)
    (fun {U V} f => Cat.Hom.toNatIso ((F.mapComp (G₁.map f.as.unop).op.toLoc
      (η.app V.as.unop).op.toLoc).symm ≪≫ eqToIso (congrArg F.map (et_nat G₁ G₂ η f)) ≪≫
        F.mapComp (η.app U.as.unop).op.toLoc (G₂.map f.as.unop).op.toLoc))
    (fun U x => by
      refine (congrArg (fun q => q ≫ _) (nn_app F _ _ _ _ (et_nat G₁ G₂ η (𝟙 U)) x)).trans ?_
      have z : (G₁.map (𝟙 U : U ⟶ U).as.unop).op.toLoc ≫ (η.app U.as.unop).op.toLoc ⟶
          (η.app U.as.unop).op.toLoc := eqToHom (by
        change (G₁.map (𝟙 U.as.unop)).op.toLoc ≫ _ = _
        rw [G₁.map_id]; exact Category.id_comp _)
      have h1 := mc_id F (η.app U.as.unop).op.toLoc _ _ (G₁.op.toPseudofunctor.mapId U).hom rfl z x
      have h2 := id_mc F (η.app U.as.unop).op.toLoc _ _ (G₂.op.toPseudofunctor.mapId U).hom
        (et_nat G₁ G₂ η (𝟙 U)).symm z x
      exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (h2.trans h1.symm)))
    (fun {U V W} f g x => by
      refine (congrArg₂ (fun q q' => q ≫ q') (nn_app F _ _ _ _ (et_nat G₁ G₂ η (f ≫ g)) x)
        (bc_mc2 F G₂ f g _)).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun q q' => q ≫ q')
        (congrArg (F.map (η.app W.as.unop).op.toLoc).toFunctor.map (bc_mc2 F G₁ f g x))
        (congrArg₂ (fun q q' => q ≫ q') (nn_app F _ _ _ _ (et_nat G₁ G₂ η g) _)
          (congrArg (F.map (G₂.map g.as.unop).op.toLoc).toFunctor.map
            (nn_app F _ _ _ _ (et_nat G₁ G₂ η f) x)))).symm
      exact cube F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x)

end res

end Hgl

theorem Hgl_map_pres {U X : AlgebraicGeometry.Scheme.{0}} (j : U ⟶ X) :
    CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan
      (CategoryTheory.Over.map j) := by
  have h : CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan
      ((CategoryTheory.Over.map j).comp (CategoryTheory.Over.forget X)) :=
    inferInstanceAs (CategoryTheory.Limits.PreservesLimitsOfShape
      CategoryTheory.Limits.WalkingCospan (CategoryTheory.Over.forget U))
  exact CategoryTheory.Limits.preservesLimitsOfShape_of_reflects_of_preserves _
    (CategoryTheory.Over.forget X)

theorem Hgl_pb_pres {U X : AlgebraicGeometry.Scheme.{0}} (j : U ⟶ X) :
    CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan
      (CategoryTheory.Over.pullback j) := by
  have h : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} (CategoryTheory.Over.pullback j) :=
    (CategoryTheory.Over.mapPullbackAdj j).rightAdjoint_preservesLimits
  infer_instance

theorem Conjectures.LanglandsBridges.BridgeHeckeModificationFpqcStack : (by
  classical
  exact
    ∀ (S X : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X S),
    AlgebraicGeometry.IsSeparated f →
    ∀ (I : Type) [Finite I] (s : I → Quiver.Hom S X),
    (∀ i, CategoryTheory.CategoryStruct.comp (s i) f = CategoryTheory.CategoryStruct.id S) →
    let J := AlgebraicGeometry.Scheme.fpqcTopology
    let Base := fun W : AlgebraicGeometry.Scheme.{0} =>
      CategoryTheory.LocallyDiscrete (Opposite (CategoryTheory.Over W))
    let Fib := fun W : AlgebraicGeometry.Scheme.{0} =>
      CategoryTheory.Pseudofunctor (Base W) CategoryTheory.Cat.{1,1}
    let stack := fun (W : AlgebraicGeometry.Scheme.{0}) (P : Fib W) =>
      P.IsStack (J.over W) ∧ ∀ (T : Base W) (x y : P.obj T) (g : Quiver.Hom x y),
        CategoryTheory.IsIso g
    ∃ U : X.Opens, (∀ x : X, x ∈ U ↔ (∀ i, x ∉ Set.range (s i))) ∧
      let j := U.ι
      let F := CategoryTheory.Over.pullback f
      let V := F.comp ((CategoryTheory.Over.pullback j).comp (CategoryTheory.Over.map j))
      let inc := fun T => (CategoryTheory.Over.mapPullbackAdj j).counit.app (F.obj T)
      ∀ B : Fib X, stack X B →
      let A := F.op.toPseudofunctor.comp B
      let D := V.op.toPseudofunctor.comp B
      stack S A ∧ stack S D ∧
      ∃ (r : CategoryTheory.Pseudofunctor.StrongTrans A D),
        (∀ T : CategoryTheory.Over S,
          r.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T)) = B.map (inc T).op.toLoc) ∧
        (∀ (T T' : CategoryTheory.Over S) (g : Quiver.Hom T' T),
          ∃ h : CategoryTheory.CategoryStruct.comp (F.map g).op.toLoc (inc T').op.toLoc =
            CategoryTheory.CategoryStruct.comp (inc T).op.toLoc (V.map g).op.toLoc,
          HEq (r.naturality g.op.toLoc).hom
            (CategoryTheory.CategoryStruct.comp (B.mapComp (F.map g).op.toLoc (inc T').op.toLoc).inv
              (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom (congrArg B.map h))
                (B.mapComp (inc T).op.toLoc (V.map g).op.toLoc).hom))) ∧
        ∃ (H : Fib S) (p q : CategoryTheory.Pseudofunctor.StrongTrans H A)
          (a : CategoryTheory.Pseudofunctor.StrongTrans.Modification (p.vcomp r) (q.vcomp r)),
          stack S H ∧ ∀ T : Base S,
          let P := (p.app T).toFunctor
          let Q := (q.app T).toFunctor
          let R := (r.app T).toFunctor
          let α := (a.app T).toNatTrans
          (∀ (x y : A.obj T) (i : CategoryTheory.Iso (R.obj x) (R.obj y)),
            ∃ (z : H.obj T) (h : CategoryTheory.Iso (P.obj z) x) (k : CategoryTheory.Iso (Q.obj z) y),
              CategoryTheory.CategoryStruct.comp (α.app z) (R.map k.hom) =
                CategoryTheory.CategoryStruct.comp (R.map h.hom) i.hom) ∧
          ∀ (z w : H.obj T) (h : Quiver.Hom (P.obj z) (P.obj w)) (k : Quiver.Hom (Q.obj z) (Q.obj w)),
            CategoryTheory.CategoryStruct.comp (α.app z) (R.map k) =
              CategoryTheory.CategoryStruct.comp (R.map h) (α.app w) →
            ∃! g : Quiver.Hom z w, P.map g = h ∧ Q.map g = k) := by
  intro S X f hf I _ s hs J Base Fib stack
  have hc : IsClosed (⋃ i, Set.range (s i)) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    have h1 : AlgebraicGeometry.IsClosedImmersion (CategoryTheory.CategoryStruct.comp (s i) f) := by
      rw [hs i]; infer_instance
    have h2 : AlgebraicGeometry.IsClosedImmersion (s i) := .of_comp (s i) f
    exact (s i).isClosedEmbedding.isClosed_range
  refine ⟨⟨(⋃ i, Set.range (s i))ᶜ, hc.isOpen_compl⟩, fun x => ?_, ?_⟩
  · change x ∈ (⋃ i, Set.range (s i))ᶜ ↔ _
    rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro j F V inc B hB A D
  have p1 : CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan F :=
    Hgl_pb_pres f
  have p2 : CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan V := by
    have q1 := Hgl_pb_pres j
    have q2 := Hgl_map_pres j
    exact CategoryTheory.Limits.comp_preservesLimitsOfShape _ _
  have c1 : CategoryTheory.CoverPreserving (J.over S) (J.over X) F :=
    J.coverPreserving_overPullback f
  have c2 : CategoryTheory.CoverPreserving (J.over S) (J.over X) V :=
    by
    refine CategoryTheory.CoverPreserving.comp _ _ c1 ?_
    exact CategoryTheory.CoverPreserving.comp _ _ (J.coverPreserving_overPullback j)
      (J.over_map_coverPreserving j)
  have hA : stack S A := ⟨Hgl.bc_stack F B _ _ c1 hB.1, fun T x y g => hB.2 _ _ _ g⟩
  have hD : stack S D := ⟨Hgl.bc_stack V B _ _ c2 hB.1, fun T x y g => hB.2 _ _ _ g⟩
  let η : V ⟶ F := { app := fun T => inc T,
                     naturality := fun _ _ g =>
                      (CategoryTheory.Over.mapPullbackAdj j).counit.naturality (F.map g) }
  refine ⟨hA, hD, Hgl.rs B F V η, fun T => rfl, fun T T' g => ⟨Hgl.et_nat F V η g.op.toLoc, HEq.rfl⟩,
    Hgl.zz (Hgl.rs B F V η) (Hgl.rs B F V η), Hgl.pp _ _, Hgl.qq _ _, Hgl.aa _ _,
    ⟨Hgl.zz_stack _ hD.1 hA.1 hA.1, Hgl.zz_iso hA.2 hA.2⟩, fun T => ?_⟩
  refine ⟨fun x y i => ⟨⟨x, y, i.hom⟩, CategoryTheory.Iso.refl _, CategoryTheory.Iso.refl _, ?_⟩,
    fun z w h k H1 => ⟨⟨h, k, H1⟩, ⟨rfl, rfl⟩, ?_⟩⟩
  · refine (congrArg (fun r => CategoryTheory.CategoryStruct.comp _ r)
      (CategoryTheory.Functor.map_id _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun r => CategoryTheory.CategoryStruct.comp r _)
      (CategoryTheory.Functor.map_id _ _)).symm
    exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
  · rintro g ⟨h1, h2⟩
    exact Hgl.hm_ext h1 h2
