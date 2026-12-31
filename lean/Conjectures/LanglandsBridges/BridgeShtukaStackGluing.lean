import Mathlib

namespace Sgl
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
  (v : Pseudofunctor.StrongTrans D A) (w : Pseudofunctor.StrongTrans B A)

structure Ob (U : Bs C) where
  x : B.obj U
  y : D.obj U
  i : (t.app U).toFunctor.obj x ⟶ (u.app U).toFunctor.obj y
  j : (v.app U).toFunctor.obj y ⟶ (w.app U).toFunctor.obj x

variable {t u v w}

structure Hm {U : Bs C} (z z' : Ob t u v w U) where
  h : z.x ⟶ z'.x
  k : z.y ⟶ z'.y
  hi : z.i ≫ (u.app U).toFunctor.map k = (t.app U).toFunctor.map h ≫ z'.i
  hj : z.j ≫ (w.app U).toFunctor.map h = (v.app U).toFunctor.map k ≫ z'.j

theorem Hm.ext {U : Bs C} {z z' : Ob t u v w U} {a b : Hm z z'} (h1 : a.h = b.h)
    (h2 : a.k = b.k) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance (U : Bs C) : Category (Ob t u v w U) where
  Hom z z' := Hm z z'
  id z := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩
  comp a b := ⟨a.h ≫ b.h, a.k ≫ b.k, by
    rw [Functor.map_comp, Functor.map_comp, ra2 a.hi, b.hi, Category.assoc], by
    rw [Functor.map_comp, Functor.map_comp, ra2 a.hj, b.hj, Category.assoc]⟩
  id_comp a := Hm.ext (Category.id_comp _) (Category.id_comp _)
  comp_id a := Hm.ext (Category.comp_id _) (Category.comp_id _)
  assoc a b c := Hm.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

theorem hm_ext {U : Bs C} {z z' : Ob t u v w U} {a b : z ⟶ z'} (h1 : a.h = b.h)
    (h2 : a.k = b.k) : a = b := Hm.ext h1 h2

theorem comp_h {U : Bs C} {z z' z'' : Ob t u v w U} (a : z ⟶ z') (b : z' ⟶ z'') :
    (a ≫ b).h = a.h ≫ b.h := rfl
theorem comp_k {U : Bs C} {z z' z'' : Ob t u v w U} (a : z ⟶ z') (b : z' ⟶ z'') :
    (a ≫ b).k = a.k ≫ b.k := rfl
theorem id_h {U : Bs C} (z : Ob t u v w U) : (𝟙 z : z ⟶ z).h = 𝟙 _ := rfl
theorem id_k {U : Bs C} (z : Ob t u v w U) : (𝟙 z : z ⟶ z).k = 𝟙 _ := rfl

theorem eq_h {U : Bs C} {z z' : Ob t u v w U} (e : z = z') :
    (eqToHom e).h = eqToHom (congrArg Ob.x e) := by subst e; rfl
theorem eq_k {U : Bs C} {z z' : Ob t u v w U} (e : z = z') :
    (eqToHom e).k = eqToHom (congrArg Ob.y e) := by subst e; rfl

def obIso {U : Bs C} {z z' : Ob t u v w U} (e : z.x ≅ z'.x) (e' : z.y ≅ z'.y)
    (hi : z.i ≫ (u.app U).toFunctor.map e'.hom = (t.app U).toFunctor.map e.hom ≫ z'.i)
    (hj : z.j ≫ (w.app U).toFunctor.map e.hom = (v.app U).toFunctor.map e'.hom ≫ z'.j) :
    z ≅ z' where
  hom := ⟨e.hom, e'.hom, hi, hj⟩
  inv := ⟨e.inv, e'.inv, by
      rw [← cancel_epi ((t.app U).toFunctor.map e.hom), ← ra2 hi, ← Functor.map_comp,
        ← Functor.map_comp_assoc]; simp, by
      rw [← cancel_epi ((v.app U).toFunctor.map e'.hom), ← ra2 hj, ← Functor.map_comp,
        ← Functor.map_comp_assoc]; simp⟩
  hom_inv_id := Hm.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Hm.ext e.inv_hom_id e'.inv_hom_id

def mapF {U V : Bs C} (f : U ⟶ V) : Ob t u v w U ⥤ Ob t u v w V where
  obj z := ⟨(B.map f).toFunctor.obj z.x, (D.map f).toFunctor.obj z.y, tr t u f z.i, tr v w f z.j⟩
  map a := ⟨(B.map f).toFunctor.map a.h, (D.map f).toFunctor.map a.k,
    tr_hom t u f _ _ _ _ a.hi, tr_hom v w f _ _ _ _ a.hj⟩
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

variable (t u v w)

def zId (U : Bs C) : (mapF (𝟙 U) : Ob t u v w U ⥤ Ob t u v w U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun z => obIso ((Cat.Hom.toNatIso (B.mapId U)).app z.x)
    ((Cat.Hom.toNatIso (D.mapId U)).app z.y) (tr_id t u U z.i) (tr_id v w U z.j))
    (fun a => Hm.ext ((B.mapId U).hom.toNatTrans.naturality a.h)
      ((D.mapId U).hom.toNatTrans.naturality a.k))

def zComp {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) :
    (mapF (f ≫ g) : Ob t u v w U ⥤ Ob t u v w W) ≅ mapF f ⋙ mapF g :=
  NatIso.ofComponents (fun z => obIso ((Cat.Hom.toNatIso (B.mapComp f g)).app z.x)
    ((Cat.Hom.toNatIso (D.mapComp f g)).app z.y) (tr_comp t u f g z.i) (tr_comp v w f g z.j))
    (fun a => Hm.ext ((B.mapComp f g).hom.toNatTrans.naturality a.h)
      ((D.mapComp f g).hom.toNatTrans.naturality a.k))

def zz : Fb C :=
  pseudofunctorOfIsLocallyDiscrete (fun U => Cat.of (Ob t u v w U)) (fun f => (mapF f).toCatHom)
    (fun U => Cat.Hom.isoMk (zId t u v w U)) (fun f g => Cat.Hom.isoMk (zComp t u v w f g))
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

variable {t u v w}

def pxF (U : Bs C) : Ob t u v w U ⥤ B.obj U where
  obj z := z.x
  map a := a.h
def pyF (U : Bs C) : Ob t u v w U ⥤ D.obj U where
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

variable (t u v w)

def pp : Pseudofunctor.StrongTrans (zz t u v w) B :=
  mkST (P := zz t u v w) (Q := B) (fun U => pxF U) (fun {U V} f => NatIso.ofComponents
    (F := (mapF f : Ob t u v w U ⥤ Ob t u v w V) ⋙ pxF V) (G := pxF U ⋙ (B.map f).toFunctor)
    (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ _ => Category.id_comp _)
    (fun f g z => by
      refine (Category.id_comp _).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => _ ≫ 𝟙 _ ≫ q)
        (CategoryTheory.Functor.map_id (B.map g).toFunctor _)).symm
      exact ((congrArg (fun q => _ ≫ q) (Category.comp_id _)).trans (Category.comp_id _)).symm)

def qq : Pseudofunctor.StrongTrans (zz t u v w) D :=
  mkST (P := zz t u v w) (Q := D) (fun U => pyF U) (fun {U V} f => NatIso.ofComponents
    (F := (mapF f : Ob t u v w U ⥤ Ob t u v w V) ⋙ pyF V) (G := pyF U ⋙ (D.map f).toFunctor)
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

def aa : Pseudofunctor.StrongTrans.Modification ((pp t u v w).vcomp t) ((qq t u v w).vcomp u) :=
  mkMd (P := (pp t u v w).vcomp t) (Q := (qq t u v w).vcomp u)
    (fun U => (show pxF U ⋙ (t.app U).toFunctor ⟶ pyF U ⋙ (u.app U).toFunctor from
      { app := fun z => z.i, naturality := fun _ _ a => a.hi.symm }))
    (fun {U V} f z => by
      refine (congrArg (fun q => _ ≫ q) (nt_vcomp (qq t u v w) u f z)).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => q ≫ _) (nt_vcomp (pp t u v w) t f z)).symm
      refine (tr_aux t u f (tr t u f (Ob.i z)) (Ob.i z) (𝟙 _) (𝟙 _)).2 ?_
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp])

def bb : Pseudofunctor.StrongTrans.Modification ((qq t u v w).vcomp v) ((pp t u v w).vcomp w) :=
  mkMd (P := (qq t u v w).vcomp v) (Q := (pp t u v w).vcomp w)
    (fun U => (show pyF U ⋙ (v.app U).toFunctor ⟶ pxF U ⋙ (w.app U).toFunctor from
      { app := fun z => z.j, naturality := fun _ _ a => a.hj.symm }))
    (fun {U V} f z => by
      refine (congrArg (fun q => _ ≫ q) (nt_vcomp (pp t u v w) w f z)).trans ?_
      refine Eq.trans ?_ (congrArg (fun q => q ≫ _) (nt_vcomp (qq t u v w) v f z)).symm
      refine (tr_aux v w f (tr v w f (Ob.j z)) (Ob.j z) (𝟙 _) (𝟙 _)).2 ?_
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp])

variable {t u v w}

theorem md_tr {T : Pseudofunctor.StrongTrans B A} {L : Pseudofunctor.StrongTrans D A}
    {P : Pseudofunctor.StrongTrans Y B} {Q : Pseudofunctor.StrongTrans Y D}
    (m : Pseudofunctor.StrongTrans.Modification (P.vcomp T) (Q.vcomp L))
    {U V : Bs C} (f : U ⟶ V) (x : Y.obj U) :
    (m.app V).toNatTrans.app ((Y.map f).toFunctor.obj x) ≫ (L.app V).toFunctor.map (nt Q f x).hom =
      (T.app V).toFunctor.map (nt P f x).hom ≫ tr T L f ((m.app U).toNatTrans.app x) := by
  have h := md_nat m f x
  rw [nt_vcomp, nt_vcomp] at h
  exact (tr_aux T L f _ _ _ _).1 h

section lift
variable {P : Pseudofunctor.StrongTrans Y B} {Q : Pseudofunctor.StrongTrans Y D}
    (a' : Pseudofunctor.StrongTrans.Modification (P.vcomp t) (Q.vcomp u))
    (b' : Pseudofunctor.StrongTrans.Modification (Q.vcomp v) (P.vcomp w))

def lfF (U : Bs C) : Y.obj U ⥤ Ob t u v w U where
  obj x := ⟨(P.app U).toFunctor.obj x, (Q.app U).toFunctor.obj x, (a'.app U).toNatTrans.app x,
    (b'.app U).toNatTrans.app x⟩
  map g := ⟨(P.app U).toFunctor.map g, (Q.app U).toFunctor.map g,
    ((a'.app U).toNatTrans.naturality g).symm, ((b'.app U).toNatTrans.naturality g).symm⟩
  map_id z := Hm.ext (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
  map_comp a b := Hm.ext (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)

def lf : Pseudofunctor.StrongTrans Y (zz t u v w) :=
  mkST (P := Y) (Q := zz t u v w) (fun U => lfF a' b' U) (fun {U V} f => NatIso.ofComponents
    (F := (Y.map f).toFunctor ⋙ lfF a' b' V) (G := lfF a' b' U ⋙ mapF f)
    (fun x => obIso (nt P f x) (nt Q f x) (md_tr a' f x) (md_tr b' f x))
    (fun g => Hm.ext (nt_nat P f g) (nt_nat Q f g)))
    (fun U x => Hm.ext (nt_id P U x) (nt_id Q U x))
    (fun f g x => Hm.ext (nt_comp P f g x) (nt_comp Q f g x))

def lh : Pseudofunctor.StrongTrans.Modification ((lf a' b').vcomp (pp t u v w)) P where
  app U := 𝟙 (P.app U)
  naturality {U V} f := by
    ext x
    have h1 := nt_vcomp (lf a' b') (pp t u v w) f x
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => q ≫ (B.map f).toFunctor.map (𝟙 _)) h1).symm
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.comp_id _).symm

def lk : Pseudofunctor.StrongTrans.Modification ((lf a' b').vcomp (qq t u v w)) Q where
  app U := 𝟙 (Q.app U)
  naturality {U V} f := by
    ext x
    have h1 := nt_vcomp (lf a' b') (qq t u v w) f x
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => q ≫ (D.map f).toFunctor.map (𝟙 _)) h1).symm
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.comp_id _).symm

end lift

section two
variable {r r' : Pseudofunctor.StrongTrans Y (zz t u v w)}
  (h : Pseudofunctor.StrongTrans.Modification (r.vcomp (pp t u v w)) (r'.vcomp (pp t u v w)))
  (k : Pseudofunctor.StrongTrans.Modification (r.vcomp (qq t u v w)) (r'.vcomp (qq t u v w)))

theorem pp_nat (r : Pseudofunctor.StrongTrans Y (zz t u v w)) {U V : Bs C} (f : U ⟶ V)
    (x : Y.obj U) : (nt (r.vcomp (pp t u v w)) f x).hom = Hm.h (nt r f x).hom :=
  (nt_vcomp r (pp t u v w) f x).trans (Category.comp_id _)
theorem qq_nat (r : Pseudofunctor.StrongTrans Y (zz t u v w)) {U V : Bs C} (f : U ⟶ V)
    (x : Y.obj U) : (nt (r.vcomp (qq t u v w)) f x).hom = Hm.k (nt r f x).hom :=
  (nt_vcomp r (qq t u v w) f x).trans (Category.comp_id _)

def l2 (H : ∀ (U : Bs C) (x : Y.obj U),
    Ob.i ((r.app U).toFunctor.obj x) ≫ (u.app U).toFunctor.map ((k.app U).toNatTrans.app x) =
      (t.app U).toFunctor.map ((h.app U).toNatTrans.app x) ≫ Ob.i ((r'.app U).toFunctor.obj x) ∧
    Ob.j ((r.app U).toFunctor.obj x) ≫ (w.app U).toFunctor.map ((h.app U).toNatTrans.app x) =
      (v.app U).toFunctor.map ((k.app U).toNatTrans.app x) ≫ Ob.j ((r'.app U).toFunctor.obj x)) :
    Pseudofunctor.StrongTrans.Modification r r' where
  app U := NatTrans.toCatHom₂
    { app := fun x => ⟨(h.app U).toNatTrans.app x, (k.app U).toNatTrans.app x, (H U x).1, (H U x).2⟩
      naturality := fun _ _ g => Hm.ext ((h.app U).toNatTrans.naturality g)
        ((k.app U).toNatTrans.naturality g) }
  naturality {U V} f := by
    ext x
    apply hm_ext
    · have h1 := md_nat h f x
      rw [pp_nat, pp_nat] at h1
      exact h1
    · have h1 := md_nat k f x
      rw [qq_nat, qq_nat] at h1
      exact h1

end two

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
    (z : Ob t u v w U) : Hm.h (mc (zz t u v w) f g fg e z).hom = (mc B f g fg e z.x).hom := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_k {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u v w U) : Hm.k (mc (zz t u v w) f g fg e z).hom = (mc D f g fg e z.y).hom := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_h' {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u v w U) : Hm.h (mc (zz t u v w) f g fg e z).inv = (mc B f g fg e z.x).inv := by
  subst e
  simp only [mc, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem mc_k' {U V W : Bs C} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W) (e : f ≫ g = fg)
    (z : Ob t u v w U) : Hm.k (mc (zz t u v w) f g fg e z).inv = (mc D f g fg e z.y).inv := by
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

theorem ob_h (z : Ob t u v w (.mk (op S))) {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q) :
    Hm.h ((((zz t u v w).toDescentData f).obj z).hom q f₁ f₂ h1 h2) =
      ((B.toDescentData f).obj z.x).hom q f₁ f₂ h1 h2 :=
  congrArg₂ (fun a b => a ≫ b) (mc_h' _ _ _ (by subst h1; rfl) z) (mc_h _ _ _ (by subst h2; rfl) z)

theorem ob_k (z : Ob t u v w (.mk (op S))) {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (h1 : f₁ ≫ f i₁ = q) (h2 : f₂ ≫ f i₂ = q) :
    Hm.k ((((zz t u v w).toDescentData f).obj z).hom q f₁ f₂ h1 h2) =
      ((D.toDescentData f).obj z.y).hom q f₁ f₂ h1 h2 :=
  congrArg₂ (fun a b => a ≫ b) (mc_k' _ _ _ (by subst h1; rfl) z) (mc_k _ _ _ (by subst h2; rfl) z)


def eB (E : (zz t u v w).DescentData f) : B.DescentData f where
  obj i := Ob.x (E.obj i)
  hom Y q i₁ i₂ f₁ f₂ h1 h2 := Hm.h (E.hom q f₁ f₂ h1 h2)
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2 := by
    refine Eq.trans ?_ (congrArg Hm.h (E.pullHom_hom g q q' hq f₁ f₂ h1 h2 gf₁ gf₂ hg1 hg2))
    refine congrArg₂ (fun a b => a ≫ (B.map g.op.toLoc).toFunctor.map (Hm.h (E.hom q f₁ f₂ h1 h2)) ≫ b)
      (mc_h _ _ _ (by subst hg1; rfl) _).symm (mc_h' _ _ _ (by subst hg2; rfl) _).symm
  hom_self Y q i g h := congrArg Hm.h (E.hom_self q g h)
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ h1 h2 h3 := congrArg Hm.h (E.hom_comp q f₁ f₂ f₃ h1 h2 h3)

def eD (E : (zz t u v w).DescentData f) : D.DescentData f where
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
    ((zz t u v w).toDescentData f).IsEquivalence where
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
    refine ⟨⟨h, k, ?_, ?_⟩, ?_⟩
    · apply (A.toDescentData f).map_injective
      ext i
      apply tr_faith
      rw [hh', hk']
      exact Hm.hi (Φ.hom i)
    · apply (A.toDescentData f).map_injective
      ext i
      apply tr_faith
      rw [hh', hk']
      exact Hm.hj (Φ.hom i)
    · ext i
      exact hm_ext (hh' i) (hk' i)⟩
  essSurj := ⟨fun E => by
    let ex := (B.toDescentData f).objObjPreimageIso (eB E)
    let ey := (D.toDescentData f).objObjPreimageIso (eD E)
    obtain ⟨i0, h0⟩ := glue t u ex ey (fun i => Ob.i (E.obj i))
      (fun q _ _ f₁ f₂ h1 h2 => Hm.hi (E.hom q f₁ f₂ h1 h2))
    obtain ⟨j0, h1⟩ := glue v w ey ex (fun i => Ob.j (E.obj i))
      (fun q _ _ f₁ f₂ h1 h2 => Hm.hj (E.hom q f₁ f₂ h1 h2))
    refine ⟨⟨_, _, i0, j0⟩, ⟨Pseudofunctor.DescentData.isoMk (fun i => obIso
      ⟨ex.hom.hom i, ex.inv.hom i, congrArg (fun q => q.hom i) ex.hom_inv_id,
        congrArg (fun q => q.hom i) ex.inv_hom_id⟩
      ⟨ey.hom.hom i, ey.inv.hom i, congrArg (fun q => q.hom i) ey.hom_inv_id,
        congrArg (fun q => q.hom i) ey.inv_hom_id⟩ (h0 i) (h1 i)) ?_⟩⟩
    intro Y q i₁ i₂ f₁ f₂ h1 h2
    apply hm_ext
    · exact (ex.hom.comm q f₁ f₂ h1 h2).trans (congrArg (fun r => r ≫ _)
        (ob_h (t := t) (u := u) (v := v) (w := w) ⟨_, _, i0, j0⟩ q f₁ f₂ h1 h2)).symm
    · exact (ey.hom.comm q f₁ f₂ h1 h2).trans (congrArg (fun r => r ≫ _)
        (ob_k (t := t) (u := u) (v := v) (w := w) ⟨_, _, i0, j0⟩ q f₁ f₂ h1 h2)).symm⟩

end desc

theorem zz_stack (J : GrothendieckTopology C) (hA : A.IsStack J) (hB : B.IsStack J)
    (hD : D.IsStack J) : (zz t u v w).IsStack J := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  rw [Pseudofunctor.isStackFor_iff]
  have h1 := (Pseudofunctor.isStackFor_iff _ _).1 (A.isStackFor' R hR)
  have h2 := (Pseudofunctor.isStackFor_iff _ _).1 (B.isStackFor' R hR)
  have h3 := (Pseudofunctor.isStackFor_iff _ _).1 (D.isStackFor' R hR)
  exact zz_equiv

theorem zz_iso (hB : ∀ (U : Bs C) (x y : B.obj U) (g : x ⟶ y), IsIso g)
    (hD : ∀ (U : Bs C) (x y : D.obj U) (g : x ⟶ y), IsIso g) (U : Bs C)
    (x y : (zz t u v w).obj U) (g : x ⟶ y) : IsIso g := by
  have h1 := hB U _ _ (Hm.h g)
  have h2 := hD U _ _ (Hm.k g)
  exact (obIso (asIso (Hm.h g)) (asIso (Hm.k g)) (Hm.hi g) (Hm.hj g)).isIso_hom

end Sgl

theorem Conjectures.LanglandsBridges.BridgeShtukaStackGluing : (by
  classical
  exact
    ∀ (C : Type 1) [CategoryTheory.Category.{0} C] (J : CategoryTheory.GrothendieckTopology C),
    let Base := CategoryTheory.LocallyDiscrete (Opposite C)
    let Fib := CategoryTheory.Pseudofunctor Base CategoryTheory.Cat.{1,1}
    let stack := fun P : Fib => P.IsStack J ∧
      ∀ (U : Base) (x y : P.obj U) (g : Quiver.Hom x y), CategoryTheory.IsIso g
    ∀ (A B D : Fib), stack A → stack B → stack D →
    ∀ (s t : CategoryTheory.Pseudofunctor.StrongTrans B A)
      (u v : CategoryTheory.Pseudofunctor.StrongTrans D A)
      (τ : CategoryTheory.Pseudofunctor.StrongTrans A A),
    ∃ (Z : Fib) (p : CategoryTheory.Pseudofunctor.StrongTrans Z B)
      (q : CategoryTheory.Pseudofunctor.StrongTrans Z D)
      (a : CategoryTheory.Pseudofunctor.StrongTrans.Modification (p.vcomp t) (q.vcomp u))
      (b : CategoryTheory.Pseudofunctor.StrongTrans.Modification (q.vcomp v) (p.vcomp (s.vcomp τ))),
      stack Z ∧ (∀ U : Base,
      let P := (p.app U).toFunctor
      let Q := (q.app U).toFunctor
      let T := (t.app U).toFunctor
      let S := (s.app U).toFunctor.comp (τ.app U).toFunctor
      let L := (u.app U).toFunctor
      let R := (v.app U).toFunctor
      let α := (a.app U).toNatTrans
      let β := (b.app U).toNatTrans
      (∀ (x : B.obj U) (y : D.obj U) (i : Quiver.Hom (T.obj x) (L.obj y))
        (j : Quiver.Hom (R.obj y) (S.obj x)),
        ∃ (z : Z.obj U) (h : CategoryTheory.Iso (P.obj z) x) (k : CategoryTheory.Iso (Q.obj z) y),
          CategoryTheory.CategoryStruct.comp (α.app z) (L.map k.hom) =
            CategoryTheory.CategoryStruct.comp (T.map h.hom) i ∧
          CategoryTheory.CategoryStruct.comp (β.app z) (S.map h.hom) =
            CategoryTheory.CategoryStruct.comp (R.map k.hom) j) ∧
      ∀ (z w : Z.obj U) (h : Quiver.Hom (P.obj z) (P.obj w)) (k : Quiver.Hom (Q.obj z) (Q.obj w)),
        (CategoryTheory.CategoryStruct.comp (α.app z) (L.map k) =
          CategoryTheory.CategoryStruct.comp (T.map h) (α.app w)) →
        (CategoryTheory.CategoryStruct.comp (β.app z) (S.map h) =
          CategoryTheory.CategoryStruct.comp (R.map k) (β.app w)) →
        ∃! g : Quiver.Hom z w, P.map g = h ∧ Q.map g = k) ∧
      ∀ (Y : Fib), stack Y →
      (∀ (p' : CategoryTheory.Pseudofunctor.StrongTrans Y B)
         (q' : CategoryTheory.Pseudofunctor.StrongTrans Y D)
         (a' : CategoryTheory.Pseudofunctor.StrongTrans.Modification (p'.vcomp t) (q'.vcomp u))
         (b' : CategoryTheory.Pseudofunctor.StrongTrans.Modification (q'.vcomp v) (p'.vcomp (s.vcomp τ))),
        ∃ (r : CategoryTheory.Pseudofunctor.StrongTrans Y Z)
          (h : CategoryTheory.Pseudofunctor.StrongTrans.Modification (r.vcomp p) p')
          (k : CategoryTheory.Pseudofunctor.StrongTrans.Modification (r.vcomp q) q'),
        ∀ (U : Base) (x : Y.obj U),
          let z := (r.app U).toFunctor.obj x
          let H := (h.app U).toNatTrans.app x
          let K := (k.app U).toNatTrans.app x
          CategoryTheory.CategoryStruct.comp ((a.app U).toNatTrans.app z) ((u.app U).toFunctor.map K) =
            CategoryTheory.CategoryStruct.comp ((t.app U).toFunctor.map H) ((a'.app U).toNatTrans.app x) ∧
          CategoryTheory.CategoryStruct.comp ((b.app U).toNatTrans.app z)
            ((τ.app U).toFunctor.map ((s.app U).toFunctor.map H)) =
            CategoryTheory.CategoryStruct.comp ((v.app U).toFunctor.map K) ((b'.app U).toNatTrans.app x)) ∧
      ∀ (r r' : CategoryTheory.Pseudofunctor.StrongTrans Y Z)
        (h : CategoryTheory.Pseudofunctor.StrongTrans.Modification (r.vcomp p) (r'.vcomp p))
        (k : CategoryTheory.Pseudofunctor.StrongTrans.Modification (r.vcomp q) (r'.vcomp q)),
        (∀ (U : Base) (x : Y.obj U),
          let z := (r.app U).toFunctor.obj x
          let w := (r'.app U).toFunctor.obj x
          let H := (h.app U).toNatTrans.app x
          let K := (k.app U).toNatTrans.app x
          CategoryTheory.CategoryStruct.comp ((a.app U).toNatTrans.app z) ((u.app U).toFunctor.map K) =
            CategoryTheory.CategoryStruct.comp ((t.app U).toFunctor.map H) ((a.app U).toNatTrans.app w) ∧
          CategoryTheory.CategoryStruct.comp ((b.app U).toNatTrans.app z)
            ((τ.app U).toFunctor.map ((s.app U).toFunctor.map H)) =
            CategoryTheory.CategoryStruct.comp ((v.app U).toFunctor.map K) ((b.app U).toNatTrans.app w)) →
        ∃! m : CategoryTheory.Pseudofunctor.StrongTrans.Modification r r',
          ∀ (U : Base) (x : Y.obj U),
            (p.app U).toFunctor.map ((m.app U).toNatTrans.app x) = (h.app U).toNatTrans.app x ∧
            (q.app U).toFunctor.map ((m.app U).toNatTrans.app x) = (k.app U).toNatTrans.app x) := by
  intro C _ J Base Fib stack A B D hA hB hD s t u v τ
  refine ⟨Sgl.zz t u v (s.vcomp τ), Sgl.pp t u v (s.vcomp τ), Sgl.qq t u v (s.vcomp τ),
    Sgl.aa t u v (s.vcomp τ), Sgl.bb t u v (s.vcomp τ),
    ⟨Sgl.zz_stack J hA.1 hB.1 hD.1, Sgl.zz_iso hB.2 hD.2⟩, ?_, ?_⟩
  · intro U
    refine ⟨fun x y i j => ⟨⟨x, y, i, j⟩, CategoryTheory.Iso.refl _, CategoryTheory.Iso.refl _,
      ?_, ?_⟩, fun z w h k H1 H2 => ⟨⟨h, k, H1, H2⟩, ⟨rfl, rfl⟩, ?_⟩⟩
    · refine (congrArg (fun r => CategoryTheory.CategoryStruct.comp _ r)
        (CategoryTheory.Functor.map_id _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun r => CategoryTheory.CategoryStruct.comp r _)
        (CategoryTheory.Functor.map_id _ _)).symm
      exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
    · refine (congrArg (fun r => CategoryTheory.CategoryStruct.comp _ r)
        (CategoryTheory.Functor.map_id _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun r => CategoryTheory.CategoryStruct.comp r _)
        (CategoryTheory.Functor.map_id _ _)).symm
      exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
    · rintro g ⟨h1, h2⟩
      exact Sgl.hm_ext h1 h2
  · intro Y hY
    refine ⟨fun p' q' a' b' => ⟨Sgl.lf a' b', Sgl.lh a' b', Sgl.lk a' b', fun U x => ⟨?_, ?_⟩⟩,
      fun r r' h k H => ⟨Sgl.l2 h k H, fun U x => ⟨rfl, rfl⟩, ?_⟩⟩
    · refine (congrArg (fun r => CategoryTheory.CategoryStruct.comp _ r)
        (CategoryTheory.Functor.map_id _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun r => CategoryTheory.CategoryStruct.comp r _)
        (CategoryTheory.Functor.map_id _ _)).symm
      exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
    · refine (congrArg (fun r => CategoryTheory.CategoryStruct.comp _ r)
        (CategoryTheory.Functor.map_id ((s.vcomp τ).app U).toFunctor _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun r => CategoryTheory.CategoryStruct.comp r _)
        (CategoryTheory.Functor.map_id _ _)).symm
      exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
    · intro m hm
      ext U x
      exact Sgl.hm_ext (hm U x).1 (hm U x).2
