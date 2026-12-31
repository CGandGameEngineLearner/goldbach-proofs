import Mathlib


namespace CategoryTheory

abbrev Tsd.Sh {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (U : C) := Sheaf (J.over U) (Type 0)

abbrev Tsd.Act {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) (P : Tsd.Sh J U) :=
  ∀ V : Over U, P.obj.obj (Opposite.op V) → G.obj (Opposite.op V.left) → P.obj.obj (Opposite.op V)

def Tsd.Val {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) (P : Tsd.Sh J U)
    (a : Tsd.Act J G U P) : Prop :=
  (∀ V x, a V x 1 = x) ∧ (∀ V x g h, a V (a V x g) h = a V x (g*h)) ∧
  (∀ V x y, ∃! g, a V x g = y) ∧
  (∀ (V W : Over U) (f : V ⟶ W) x g,
    P.obj.map f.op (a W x g) = a V (P.obj.map f.op x) (G.map f.left.op g)) ∧
  ∃ R : Sieve U, R ∈ J U ∧
    ∀ (V : C) (f : V ⟶ U), R f → Nonempty (P.obj.obj (Opposite.op (Over.mk f)))

abbrev Tsd.Obj {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) :=
  (P : Tsd.Sh J U) × {a : Tsd.Act J G U P // Tsd.Val J G U P a}

structure Tsd.T {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) : Type 1 where
  o : Tsd.Obj J G U

structure Tsd.Hm {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X Y : Tsd.T J G U) : Type 1 where
  f : X.o.1 ⟶ Y.o.1
  e : ∀ V z g, f.hom.app (Opposite.op V) (X.o.2.val V z g) = Y.o.2.val V (f.hom.app (Opposite.op V) z) g

theorem Tsd.Hm.ext {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U}
    {a b : Tsd.Hm X Y} (h : a.f = b.f) : a = b := by
  cases a; cases b; cases h; rfl

instance {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} : Category.{1} (Tsd.T J G U) where
  Hom := Tsd.Hm
  id X := ⟨𝟙 _, fun V z g => rfl⟩
  comp a b := ⟨a.f ≫ b.f, fun V z g => (congrArg (b.f.hom.app (Opposite.op V)) (a.e V z g)).trans (b.e V _ g)⟩
  id_comp a := Tsd.Hm.ext (Category.id_comp a.f)
  comp_id a := Tsd.Hm.ext (Category.comp_id a.f)
  assoc a b c := Tsd.Hm.ext (Category.assoc a.f b.f c.f)

theorem Tsd.hext {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U}
    {a b : X ⟶ Y} (h : a.f = b.f) : a = b := Tsd.Hm.ext h

theorem Tsd.comp_f {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y Z : Tsd.T J G U}
    (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).f = a.f ≫ b.f := rfl

def Tsd.fg {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) : Tsd.T J G U ⥤ Tsd.Sh J U where
  obj X := X.o.1
  map a := a.f

def Tsd.iso {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U}
    (i : X.o.1 ≅ Y.o.1) (e : ∀ V z g, i.hom.hom.app (Opposite.op V) (X.o.2.val V z g) = Y.o.2.val V (i.hom.hom.app (Opposite.op V) z) g) : X ≅ Y where
  hom := ⟨i.hom, e⟩
  inv := ⟨i.inv, fun V z g => by
    have h1 : ∀ w, i.hom.hom.app (Opposite.op V) (i.inv.hom.app (Opposite.op V) w) = w := fun w =>
      congrArg (fun k : Y.o.1 ⟶ Y.o.1 => k.hom.app (Opposite.op V) w) i.inv_hom_id
    have h2 : ∀ w, i.inv.hom.app (Opposite.op V) (i.hom.hom.app (Opposite.op V) w) = w := fun w =>
      congrArg (fun k : X.o.1 ⟶ X.o.1 => k.hom.app (Opposite.op V) w) i.hom_inv_id
    have h3 := congrArg (i.inv.hom.app (Opposite.op V)) (e V (i.inv.hom.app (Opposite.op V) z) g)
    rw [h2, h1] at h3
    exact h3.symm⟩
  hom_inv_id := Tsd.Hm.ext i.hom_inv_id
  inv_hom_id := Tsd.Hm.ext i.inv_hom_id

def Tsd.pull {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) {V U : C} (f : V ⟶ U) :
    Tsd.T J G U ⥤ Tsd.T J G V where
  obj X := ⟨⟨(J.overMapPullback (Type 0) f).obj X.o.1, fun W z g => X.o.2.val ((Over.map f).obj W) z g, by
    obtain ⟨⟨P, a, h1, h2, h3, h4, R, hR, h5⟩⟩ := X
    exact ⟨fun W x => h1 _ x, fun W x g h => h2 _ x g h, fun W x y => h3 _ x y,
      fun W W' k x g => h4 _ _ ((Over.map f).map k) x g, R.pullback f, J.pullback_stable f hR, fun W k hk => h5 W (k ≫ f) hk⟩⟩⟩
  map a := ⟨(J.overMapPullback (Type 0) f).map a.f, fun W z g => a.e ((Over.map f).obj W) z g⟩
  map_id X := Tsd.Hm.ext ((J.overMapPullback (Type 0) f).map_id _)
  map_comp a b := Tsd.Hm.ext ((J.overMapPullback (Type 0) f).map_comp _ _)

def Tsd.pullId {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C) :
    Tsd.pull J G (𝟙 U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Tsd.iso ((J.overMapPullbackId (Type 0) U).app X.o.1) (fun V z g => by
    have h := X.o.2.2.2.2.2.1 _ _ ((Over.mapId U).inv.app V) z g
    have h' : G.map ((Over.mapId U).inv.app V).left.op g = g := by
      have : ((Over.mapId U).inv.app V).left = 𝟙 _ := by simp
      rw [this]; simp
    rw [h'] at h
    exact h)) (fun a => Tsd.Hm.ext ((J.overMapPullbackId (Type 0) U).hom.naturality a.f))

def Tsd.pullComp {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) {W V U : C} (g : W ⟶ V) (f : V ⟶ U) :
    Tsd.pull J G (g ≫ f) ≅ Tsd.pull J G f ⋙ Tsd.pull J G g :=
  NatIso.ofComponents (fun X => Tsd.iso ((J.overMapPullbackComp (Type 0) g f).symm.app X.o.1) (fun V z k => by
    have h := X.o.2.2.2.2.2.1 _ _ ((Over.mapComp g f).inv.app V) z k
    have h' : G.map ((Over.mapComp g f).inv.app V).left.op k = k := by
      have : ((Over.mapComp g f).inv.app V).left = 𝟙 _ := by simp
      rw [this]; simp
    rw [h'] at h
    exact h)) (fun a => Tsd.Hm.ext ((J.overMapPullbackComp (Type 0) g f).inv.naturality a.f))

theorem Tsd.eqTo {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) {V U : C} {f g : V ⟶ U} (h : f = g)
    (h' : (Tsd.pull J G f).toCatHom = (Tsd.pull J G g).toCatHom) (X : Tsd.T J G U) :
    ((eqToHom h').toNatTrans.app X).f = (J.overMapPullbackCongr (Type 0) h).hom.app X.o.1 := by
  subst h
  rw [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso]
  rfl

def Tsd.B {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Tsd.T J G X.unop))
    (fun f => (Tsd.pull J G f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (Tsd.pullId J G X.unop))
    (fun f g => Cat.Hom.isoMk (Tsd.pullComp J G g.unop f.unop))
    (fun f g h => by
      ext1; ext X; apply Tsd.hext
      refine Eq.trans ?_ (Tsd.eqTo J G (by simp) _ X).symm
      exact NatTrans.congr_app (J.overMapPullback_assoc (Type 0) h.unop g.unop f.unop) X.o.1)
    (fun f => by
      ext1; ext X; apply Tsd.hext
      refine Eq.trans ?_ (Tsd.eqTo J G (by simp) _ X).symm
      exact NatTrans.congr_app (J.overMapPullback_comp_id (Type 0) f.unop) X.o.1)
    (fun f => by
      ext1; ext X; apply Tsd.hext
      refine Eq.trans ?_ (Tsd.eqTo J G (by simp) _ X).symm
      exact NatTrans.congr_app (J.overMapPullback_id_comp (Type 0) f.unop) X.o.1)

end CategoryTheory


namespace CategoryTheory

def Tsd.r {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) {V W : Over U} (k : V ⟶ W)
    (x : P.obj.obj (Opposite.op W)) : P.obj.obj (Opposite.op V) := P.obj.map k.op x

theorem Tsd.r_r {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) {V W Z : Over U} (k : V ⟶ W) (l : W ⟶ Z)
    (x : P.obj.obj (Opposite.op Z)) : Tsd.r P k (Tsd.r P l x) = Tsd.r P (k ≫ l) x := by
  change P.obj.map k.op (P.obj.map l.op x) = P.obj.map (k ≫ l).op x
  rw [op_comp, Functor.map_comp]; rfl

theorem Tsd.r_id {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) {V : Over U}
    (x : P.obj.obj (Opposite.op V)) : Tsd.r P (𝟙 V) x = x := by
  change P.obj.map (𝟙 _) x = x
  rw [Functor.map_id]; rfl

theorem Tsd.r_eq {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) {V W : Over U} {k l : V ⟶ W}
    (h : k.left = l.left) (x : P.obj.obj (Opposite.op W)) : Tsd.r P k x = Tsd.r P l x := by
  rw [Over.OverMorphism.ext h]

theorem Tsd.nat {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} {P Q : Tsd.Sh J U} (f : P ⟶ Q) {V W : Over U} (k : V ⟶ W)
    (x : P.obj.obj (Opposite.op W)) : f.hom.app (Opposite.op V) (Tsd.r P k x) = Tsd.r Q k (f.hom.app (Opposite.op W) x) :=
  NatTrans.naturality_apply f.hom k.op x

theorem Tsd.act_r {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {V W : Over U} (k : V ⟶ W)
    (x : X.o.1.obj.obj (Opposite.op W)) (g : G.obj (Opposite.op W.left)) :
    Tsd.r X.o.1 k (X.o.2.val W x g) = X.o.2.val V (Tsd.r X.o.1 k x) (G.map k.left.op g) := X.o.2.2.2.2.2.1 _ _ k x g

theorem Tsd.glue {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) (V : Over U) (S : Sieve V.left) (hS : S ∈ J V.left)
    (s : ∀ (Y : C) (a : Y ⟶ V.left), S a → P.obj.obj (Opposite.op (Over.mk (a ≫ V.hom))))
    (hs : ∀ (Y : C) (a : Y ⟶ V.left) (ha : S a) (Z : C) (c : Z ⟶ Y),
      Tsd.r P (Over.homMk c : Over.mk ((c ≫ a) ≫ V.hom) ⟶ Over.mk (a ≫ V.hom)) (s Y a ha) = s Z (c ≫ a) (S.downward_closed ha c)) :
    ∃! x : P.obj.obj (Opposite.op V), ∀ (Y : C) (a : Y ⟶ V.left) (ha : S a),
      Tsd.r P (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) x = s Y a ha := by
  have h0 := (isSheaf_iff_isSheaf_of_type _ _).1 P.property
  let T : Sieve V := (Sieve.overEquiv V).symm S
  have hT : T ∈ (J.over U) V := by
    rw [J.mem_over_iff]; simpa [T] using hS
  have hTS : ∀ {W : Over U} (k : W ⟶ V), T k → S k.left := fun k hk => (Sieve.overEquiv_symm_iff _ _).1 hk
  let x : Presieve.FamilyOfElements P.obj T.arrows := fun W k hk =>
    Tsd.r P (Over.homMk (𝟙 _) : W ⟶ Over.mk (k.left ≫ V.hom)) (s W.left k.left (hTS k hk))
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' k c hk
    change Tsd.r P _ (s W'.left (c.left ≫ k.left) _) = Tsd.r P c (Tsd.r P _ (s W.left k.left (hTS k hk)))
    rw [← hs W.left k.left (hTS k hk) W'.left c.left, Tsd.r_r, Tsd.r_r]
    exact Tsd.r_eq P (by simp) _
  obtain ⟨y, hy, hu⟩ := h0 T hT x hx
  refine ⟨y, fun Y a ha => ?_, fun z hz => hu z fun W k hk => ?_⟩
  · have hk : T (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) := (Sieve.overEquiv_symm_iff _ _).2 ha
    refine (hy _ hk).trans ?_
    change Tsd.r P _ (s Y a _) = _
    refine Eq.trans ?_ (Tsd.r_id P _)
    exact Tsd.r_eq P (by simp) _
  · change Tsd.r P k z = Tsd.r P _ (s W.left k.left _)
    rw [← hz W.left k.left (hTS k hk), Tsd.r_r]
    exact Tsd.r_eq P (by simp) _

theorem Tsd.sep {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {U : C} (P : Tsd.Sh J U) (V : Over U) (S : Sieve V.left) (hS : S ∈ J V.left)
    (x y : P.obj.obj (Opposite.op V)) (h : ∀ (Y : C) (a : Y ⟶ V.left), S a →
      Tsd.r P (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) x = Tsd.r P (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) y) : x = y := by
  refine (Tsd.glue P V S hS (fun Y a _ => Tsd.r P (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) y) fun Y a ha Z c => ?_).unique h fun Y a ha => rfl
  rw [Tsd.r_r]
  exact Tsd.r_eq P (by simp) _

theorem Tsd.gglue {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}}
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (V : C) (S : Sieve V) (hS : S ∈ J V)
    (s : ∀ (Y : C) (a : Y ⟶ V), S a → G.obj (Opposite.op Y))
    (hs : ∀ (Y : C) (a : Y ⟶ V) (ha : S a) (Z : C) (c : Z ⟶ Y), G.map c.op (s Y a ha) = s Z (c ≫ a) (S.downward_closed ha c)) :
    ∃ x : G.obj (Opposite.op V), ∀ (Y : C) (a : Y ⟶ V) (ha : S a), G.map a.op x = s Y a ha := by
  have h0 := (isSheaf_iff_isSheaf_of_type _ _).1 hG
  let x : Presieve.FamilyOfElements (G ⋙ forget GrpCat.{0}) S.arrows := fun W k hk => s W k hk
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' k c hk
    exact (hs W k hk W' c).symm
  obtain ⟨y, hy, hu⟩ := h0 S hS x hx
  exact ⟨y, fun Y a ha => hy a ha⟩

theorem Tsd.inj {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U} (f : X ⟶ Y)
    (V : Over U) (x x' : X.o.1.obj.obj (Opposite.op V)) (h : f.f.hom.app (Opposite.op V) x = f.f.hom.app (Opposite.op V) x') : x = x' := by
  obtain ⟨g, hg, _⟩ := X.o.2.2.2.2.1 V x x'
  have h1 := f.e V x g
  rw [hg, ← h] at h1
  have h2 := (Y.o.2.2.2.2.1 V (f.f.hom.app (Opposite.op V) x) (f.f.hom.app (Opposite.op V) x)).unique h1.symm (Y.o.2.2.1 V _)
  rw [← hg, h2]
  exact (X.o.2.2.1 V x).symm

theorem Tsd.surj {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U} (f : X ⟶ Y)
    (V : Over U) (y : Y.o.1.obj.obj (Opposite.op V)) : ∃ x, f.f.hom.app (Opposite.op V) x = y := by
  obtain ⟨R, hR, hne⟩ := X.o.2.2.2.2.2.2
  have h1 : ∀ (Z : C) (a : Z ⟶ V.left), (R.pullback V.hom) a → ∃ x, f.f.hom.app (Opposite.op (Over.mk (a ≫ V.hom))) x =
      Tsd.r Y.o.1 (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) y := by
    intro Z a ha
    obtain ⟨x0⟩ := hne Z (a ≫ V.hom) ha
    obtain ⟨g, hg, _⟩ := Y.o.2.2.2.2.1 _ (f.f.hom.app (Opposite.op (Over.mk (a ≫ V.hom))) x0) (Tsd.r Y.o.1 (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) y)
    exact ⟨X.o.2.val _ x0 g, (f.e _ x0 g).trans hg⟩
  choose s hs using h1
  obtain ⟨x, hx, _⟩ := Tsd.glue X.o.1 V (R.pullback V.hom) (J.pullback_stable _ hR) s fun Z a ha Z' c => by
    apply Tsd.inj f
    rw [Tsd.nat, hs, hs, Tsd.r_r]
    exact Tsd.r_eq _ (by simp) _
  refine ⟨x, Tsd.sep Y.o.1 V _ (J.pullback_stable V.hom hR) _ _ fun Z a ha => ?_⟩
  rw [← Tsd.nat, hx Z a ha, hs]

theorem Tsd.isIso {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U} (f : X ⟶ Y) : IsIso f := by
  have h1 : ∀ V, IsIso (f.f.hom.app V) := fun V =>
    (isIso_iff_bijective _).mpr ⟨fun x x' h => Tsd.inj f V.unop x x' h, fun y => Tsd.surj f V.unop y⟩
  have h2 : IsIso f.f.hom := NatIso.isIso_of_isIso_app _
  have h3 : IsIso ((sheafToPresheaf _ _).map f.f) := h2
  have h4 : IsIso f.f := isIso_of_reflects_iso f.f (sheafToPresheaf _ _)
  exact (Tsd.iso (asIso f.f) f.e).isIso_hom

end CategoryTheory


namespace CategoryTheory

theorem Tsd.mch {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (k : W ⟶ U)
    (h : g ≫ f = k) (h' : f.op.toLoc ≫ g.op.toLoc = k.op.toLoc) (X : Tsd.T J G U) (Z : Over W) (x : X.o.1.obj.obj (Opposite.op ((Over.map k).obj Z))) :
    (Tsd.Hm.f (((Tsd.B J G).mapComp' f.op.toLoc g.op.toLoc k.op.toLoc h').hom.toNatTrans.app X)).hom.app (Opposite.op Z) x =
      Tsd.r X.o.1 (Over.homMk (𝟙 _) (by simp [← h]) : (Over.map f).obj ((Over.map g).obj Z) ⟶ (Over.map k).obj Z) x := by
  subst h
  rw [show (Tsd.B J G).mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc h' = (Tsd.B J G).mapComp f.op.toLoc g.op.toLoc from Pseudofunctor.mapComp'_eq_mapComp _ _ _]
  change Tsd.r X.o.1 ((Over.mapComp g f).inv.app Z) x = _
  exact Tsd.r_eq _ (by simp) _

theorem Tsd.mci {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (k : W ⟶ U)
    (h : g ≫ f = k) (h' : f.op.toLoc ≫ g.op.toLoc = k.op.toLoc) (X : Tsd.T J G U) (Z : Over W) (x : X.o.1.obj.obj (Opposite.op ((Over.map f).obj ((Over.map g).obj Z)))) :
    (Tsd.Hm.f (((Tsd.B J G).mapComp' f.op.toLoc g.op.toLoc k.op.toLoc h').inv.toNatTrans.app X)).hom.app (Opposite.op Z) x =
      Tsd.r X.o.1 (Over.homMk (𝟙 _) (by simp [← h]) : (Over.map k).obj Z ⟶ (Over.map f).obj ((Over.map g).obj Z)) x := by
  subst h
  rw [show (Tsd.B J G).mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc h' = (Tsd.B J G).mapComp f.op.toLoc g.op.toLoc from Pseudofunctor.mapComp'_eq_mapComp _ _ _]
  change Tsd.r X.o.1 ((Over.mapComp g f).hom.app Z) x = _
  exact Tsd.r_eq _ (by simp) _

def Tsd.sc {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) (V : Over U) : Type :=
  X.o.1.obj.obj (Opposite.op V)

def Tsd.q {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {V W : Over U} (k : V ⟶ W)
    (x : Tsd.sc X W) : Tsd.sc X V := Tsd.r X.o.1 k x

theorem Tsd.q_q {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {V W Z : Over U} (k : V ⟶ W) (l : W ⟶ Z)
    (x : Tsd.sc X Z) : Tsd.q X k (Tsd.q X l x) = Tsd.q X (k ≫ l) x := Tsd.r_r _ _ _ _

theorem Tsd.q_eq {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {V W : Over U} {k l : V ⟶ W}
    (h : k.left = l.left) (x : Tsd.sc X W) : Tsd.q X k x = Tsd.q X l x := Tsd.r_eq _ h _

theorem Tsd.q_id {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {V : Over U} (k : V ⟶ V)
    (h : k.left = 𝟙 _) (x : Tsd.sc X V) : Tsd.q X k x = x := (Tsd.r_eq _ (l := 𝟙 V) h _).trans (Tsd.r_id _ _)

/-- Sections of a torsor over an arrow. -/
abbrev Tsd.E {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C} (b : Y ⟶ U) : Type := Tsd.sc X (Over.mk b)

def Tsd.res {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y Z : C} {b : Y ⟶ U} {b' : Z ⟶ U}
    (c : Z ⟶ Y) (h : c ≫ b = b') (x : Tsd.E X b) : Tsd.E X b' := Tsd.q X (Over.homMk c h : Over.mk b' ⟶ Over.mk b) x

def Tsd.ac {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C} {b : Y ⟶ U}
    (x : Tsd.E X b) (g : G.obj (Opposite.op Y)) : Tsd.E X b := X.o.2.val (Over.mk b) x g

theorem Tsd.res_res {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y Z W : C}
    {b : Y ⟶ U} {b' : Z ⟶ U} {b'' : W ⟶ U} (c : Z ⟶ Y) (h : c ≫ b = b') (c' : W ⟶ Z) (h' : c' ≫ b' = b'') (x : Tsd.E X b) :
    Tsd.res X c' h' (Tsd.res X c h x) = Tsd.res X (c' ≫ c) (by rw [Category.assoc, h, h']) x :=
  (Tsd.r_r _ _ _ _).trans (Tsd.r_eq _ rfl _)

theorem Tsd.res_id {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    {b : Y ⟶ U} (h : 𝟙 Y ≫ b = b) (x : Tsd.E X b) : Tsd.res X (𝟙 Y) h x = x :=
  (Tsd.r_eq _ rfl _).trans (Tsd.r_id _ _)

theorem Tsd.res_ac {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y Z : C}
    {b : Y ⟶ U} {b' : Z ⟶ U} (c : Z ⟶ Y) (h : c ≫ b = b') (x : Tsd.E X b) (g : G.obj (Opposite.op Y)) :
    Tsd.res X c h (Tsd.ac X x g) = Tsd.ac X (Tsd.res X c h x) (G.map c.op g) := Tsd.act_r X _ x g

theorem Tsd.ac_one {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    {b : Y ⟶ U} (x : Tsd.E X b) : Tsd.ac X x 1 = x := X.o.2.2.1 _ x

theorem Tsd.ac_mul {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    {b : Y ⟶ U} (x : Tsd.E X b) (g h : G.obj (Opposite.op Y)) : Tsd.ac X (Tsd.ac X x g) h = Tsd.ac X x (g * h) := X.o.2.2.2.1 _ x g h

theorem Tsd.ac_ex {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    {b : Y ⟶ U} (x y : Tsd.E X b) : ∃! g, Tsd.ac X x g = y := X.o.2.2.2.2.1 _ x y

theorem Tsd.Esep {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    {b : Y ⟶ U} (S : Sieve Y) (hS : S ∈ J Y) (x y : Tsd.E X b) (h : ∀ (Z : C) (c : Z ⟶ Y), S c → Tsd.res X c rfl x = Tsd.res X c rfl y) : x = y :=
  Tsd.sep X.o.1 (Over.mk b) S hS x y h

theorem Tsd.Eglue {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} (X : Tsd.T J G U) {Y : C}
    (b : Y ⟶ U) (S : Sieve Y) (hS : S ∈ J Y) (s : ∀ (Z : C) (c : Z ⟶ Y), S c → Tsd.E X (c ≫ b))
    (hs : ∀ (Z : C) (c : Z ⟶ Y) (hc : S c) (W : C) (c' : W ⟶ Z), Tsd.res X c' (Category.assoc _ _ _).symm (s Z c hc) = s W (c' ≫ c) (S.downward_closed hc c')) :
    ∃ x : Tsd.E X b, ∀ (Z : C) (c : Z ⟶ Y) (hc : S c), Tsd.res X c rfl x = s Z c hc := by
  obtain ⟨x, hx, _⟩ := Tsd.glue X.o.1 (Over.mk b) S hS s fun Y a ha Z c => hs Y a ha Z c
  exact ⟨x, hx⟩

def Tsd.d {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (i : ι) : Tsd.T J G (X i) := D.obj i

def Tsd.dh {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (Tsd.pull J G a).obj (Tsd.d D i) ⟶ (Tsd.pull J G b).obj (Tsd.d D j) := D.hom q a b ha hb

def Tsd.dhe {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) (Z : Over Y)
    (x : Tsd.sc (Tsd.d D i) ((Over.map a).obj Z)) : Tsd.sc (Tsd.d D j) ((Over.map b).obj Z) := (Tsd.dh D q a b ha hb).f.hom.app (Opposite.op Z) x

theorem Tsd.dhe_nat {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) {Z Z' : Over Y} (k : Z' ⟶ Z)
    (x : Tsd.sc (Tsd.d D i) ((Over.map a).obj Z)) : Tsd.dhe D q a b ha hb Z' (Tsd.q _ ((Over.map a).map k) x) = Tsd.q _ ((Over.map b).map k) (Tsd.dhe D q a b ha hb Z x) :=
  Tsd.nat (Tsd.dh D q a b ha hb).f k x

theorem Tsd.ev_congr {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {U : C} {X Y : Tsd.T J G U} {a b : X ⟶ Y} (h : a = b)
    (V : Over U) (x : X.o.1.obj.obj (Opposite.op V)) : a.f.hom.app (Opposite.op V) x = b.f.hom.app (Opposite.op V) x := by rw [h]

theorem Tsd.dhe_self {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i : ι} (a : Y ⟶ X i) (ha : a ≫ f i = q) (hb : a ≫ f i = q) (Z : Over Y)
    (x : Tsd.sc (Tsd.d D i) ((Over.map a).obj Z)) : Tsd.dhe D q a a ha hb Z x = x :=
  Tsd.ev_congr (show Tsd.dh D q a a ha hb = 𝟙 _ from D.hom_self q a ha) Z x

theorem Tsd.dhe_comp {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i j l : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X l) (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f l = q) (Z : Over Y)
    (x : Tsd.sc (Tsd.d D i) ((Over.map a).obj Z)) : Tsd.dhe D q b c hb hc Z (Tsd.dhe D q a b ha hb Z x) = Tsd.dhe D q a c ha hc Z x :=
  Tsd.ev_congr (show Tsd.dh D q a b ha hb ≫ Tsd.dh D q b c hb hc = Tsd.dh D q a c ha hc from D.hom_comp q a b c ha hb hc) Z x

theorem Tsd.dhe_pull {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y Y' : C} (q : Y ⟶ S) (q' : Y' ⟶ S) (g : Y' ⟶ Y) (hq : g ≫ q = q') {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (a' : Y' ⟶ X i) (b' : Y' ⟶ X j) (ha' : g ≫ a = a') (hb' : g ≫ b = b') (h1 : a' ≫ f i = q') (h2 : b' ≫ f j = q') (W : Over Y')
    (x : Tsd.sc (Tsd.d D i) ((Over.map a').obj W)) : Tsd.dhe D q' a' b' h1 h2 W x =
      Tsd.q _ (Over.homMk (𝟙 _) (by simp [← hb']) : (Over.map b').obj W ⟶ (Over.map b).obj ((Over.map g).obj W))
        (Tsd.dhe D q a b ha hb ((Over.map g).obj W) (Tsd.q _ (Over.homMk (𝟙 _) (by simp [← ha']) : (Over.map a).obj ((Over.map g).obj W) ⟶ (Over.map a').obj W) x)) := by
  obtain ⟨α, hα⟩ : ∃ α : (Tsd.pull J G a').obj (Tsd.d D i) ⟶ (Tsd.pull J G g).obj ((Tsd.pull J G a).obj (Tsd.d D i)), α =
    ((Tsd.B J G).mapComp' a.op.toLoc g.op.toLoc a'.op.toLoc (by simp [← ha'])).hom.toNatTrans.app (Tsd.d D i) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : (Tsd.pull J G g).obj ((Tsd.pull J G b).obj (Tsd.d D j)) ⟶ (Tsd.pull J G b').obj (Tsd.d D j), γ =
    ((Tsd.B J G).mapComp' b.op.toLoc g.op.toLoc b'.op.toLoc (by simp [← hb'])).inv.toNatTrans.app (Tsd.d D j) := ⟨_, rfl⟩
  have h3 : Tsd.dh D q' a' b' h1 h2 = α ≫ (Tsd.pull J G g).map (Tsd.dh D q a b ha hb) ≫ γ := by
    rw [hα, hγ]
    exact (D.pullHom_hom g q q' hq a b ha hb a' b' ha' hb').symm
  have h4 : ∀ z, α.f.hom.app (Opposite.op W) z = Tsd.r (Tsd.d D i).o.1 (Over.homMk (𝟙 _) (by simp [← ha']) : (Over.map a).obj ((Over.map g).obj W) ⟶ (Over.map a').obj W) z := by
    rw [hα]; exact fun z => Tsd.mch a g a' ha' _ (Tsd.d D i) W z
  have h5 : ∀ z, γ.f.hom.app (Opposite.op W) z = Tsd.r (Tsd.d D j).o.1 (Over.homMk (𝟙 _) (by simp [← hb']) : (Over.map b').obj W ⟶ (Over.map b).obj ((Over.map g).obj W)) z := by
    rw [hγ]; exact fun z => Tsd.mci b g b' hb' _ (Tsd.d D j) W z
  refine (Tsd.ev_congr h3 W x).trans ?_
  refine (h5 (((Tsd.pull J G g).map (Tsd.dh D q a b ha hb)).f.hom.app (Opposite.op W) (α.f.hom.app (Opposite.op W) x))).trans ?_
  exact congrArg (fun z => Tsd.q (Tsd.d D j) (Over.homMk (𝟙 _) (by simp [← hb']) : (Over.map b').obj W ⟶ (Over.map b).obj ((Over.map g).obj W)) (Tsd.dhe D q a b ha hb ((Over.map g).obj W) z)) (h4 x)

/-- Transition map on sections. -/
def Tsd.t {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) (x : Tsd.sc (Tsd.d D i) (Over.mk a)) : Tsd.sc (Tsd.d D j) (Over.mk b) :=
  Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 Y)))
    (Tsd.dhe D (b ≫ f j) a b h rfl (Over.mk (𝟙 Y)) (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a) x))

theorem Tsd.t_q {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) (q : Y ⟶ S) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : Tsd.sc (Tsd.d D i) (Over.mk a)) : Tsd.t D a b h x = Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 Y)))
    (Tsd.dhe D q a b ha hb (Over.mk (𝟙 Y)) (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a) x)) := by
  subst hb; rfl

theorem Tsd.t_res0 {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y Z : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) (c : Z ⟶ Y) (a' : Z ⟶ X i) (b' : Z ⟶ X j)
    (ha : c ≫ a = a') (hb : c ≫ b = b') (h' : a' ≫ f i = b' ≫ f j) (x : Tsd.sc (Tsd.d D i) (Over.mk a)) :
    Tsd.t D a' b' h' (Tsd.q _ (Over.homMk c ha : Over.mk a' ⟶ Over.mk a) x) = Tsd.q _ (Over.homMk c hb : Over.mk b' ⟶ Over.mk b) (Tsd.t D a b h x) := by
  let k : (Over.map c).obj (Over.mk (𝟙 Z)) ⟶ Over.mk (𝟙 Y) := Over.homMk c (by simp)
  rw [Tsd.t, Tsd.t, Tsd.dhe_pull D (b ≫ f j) (b' ≫ f j) c (by rw [← hb, Category.assoc]) a b h rfl a' b' ha hb]
  have h3 : Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp [← ha]) : (Over.map a).obj ((Over.map c).obj (Over.mk (𝟙 Z))) ⟶ (Over.map a').obj (Over.mk (𝟙 Z)))
      (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : (Over.map a').obj (Over.mk (𝟙 Z)) ⟶ Over.mk a') (Tsd.q _ (Over.homMk c ha : Over.mk a' ⟶ Over.mk a) x)) =
      Tsd.q _ ((Over.map a).map k) (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a) x) := by
    rw [Tsd.q_q, Tsd.q_q, Tsd.q_q]
    exact Tsd.q_eq _ (by simp [k]) _
  rw [h3, Tsd.dhe_nat, Tsd.q_q, Tsd.q_q, Tsd.q_q]
  exact Tsd.q_eq _ (by simp [k]) _

theorem Tsd.t_self {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} {i : ι} (a : Y ⟶ X i) (h : a ≫ f i = a ≫ f i) (x : Tsd.sc (Tsd.d D i) (Over.mk a)) : Tsd.t D a a h x = x := by
  rw [Tsd.t, Tsd.dhe_self, Tsd.q_q]
  exact Tsd.q_id _ _ (by simp) _

theorem Tsd.t_t {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} {i j l : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X l) (h : a ≫ f i = b ≫ f j) (h' : b ≫ f j = c ≫ f l)
    (x : Tsd.sc (Tsd.d D i) (Over.mk a)) : Tsd.t D b c h' (Tsd.t D a b h x) = Tsd.t D a c (h.trans h') x := by
  rw [Tsd.t_q D b c h' (b ≫ f j) rfl h'.symm, Tsd.t_q D a c (h.trans h') (b ≫ f j) h h'.symm, Tsd.t, Tsd.q_q _ _ _ (Tsd.dhe D _ _ _ _ _ _ _),
    Tsd.q_id _ _ (by simp), Tsd.dhe_comp]

theorem Tsd.t_ac {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) (x : Tsd.sc (Tsd.d D i) (Over.mk a)) (g : G.obj (Opposite.op Y)) :
    Tsd.t D a b h (Tsd.ac (Tsd.d D i) x g) = Tsd.ac (Tsd.d D j) (Tsd.t D a b h x) g := by
  have hg : G.map (𝟙 Y).op g = g := by simp
  have h1 : Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a) (Tsd.ac (Tsd.d D i) x g) =
      (Tsd.d D i).o.2.val _ (Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a) x) (G.map (𝟙 Y).op g) :=
    Tsd.act_r (Tsd.d D i) _ x g
  have h2 : ∀ y (g : G.obj (Opposite.op Y)), Tsd.dhe D (b ≫ f j) a b h rfl (Over.mk (𝟙 Y)) ((Tsd.d D i).o.2.val _ y g) = (Tsd.d D j).o.2.val _ (Tsd.dhe D (b ≫ f j) a b h rfl (Over.mk (𝟙 Y)) y) g :=
    fun y g => (Tsd.dh D (b ≫ f j) a b h rfl).e (Over.mk (𝟙 Y)) y g
  have h3 : ∀ y (g : G.obj (Opposite.op Y)), Tsd.q (Tsd.d D j) (Over.homMk (𝟙 _) (by simp) : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 Y))) ((Tsd.d D j).o.2.val _ y g) =
      Tsd.ac (Tsd.d D j) (Tsd.q (Tsd.d D j) (Over.homMk (𝟙 _) (by simp) : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 Y))) y) (G.map (𝟙 Y).op g) :=
    fun y g => Tsd.act_r (Tsd.d D j) _ y g
  rw [Tsd.t, h1, hg]
  refine (congrArg _ (h2 _ g)).trans ((h3 _ g).trans ?_)
  rw [hg]; rfl

theorem Tsd.t_res {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y Z : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) (c : Z ⟶ Y) (a' : Z ⟶ X i) (b' : Z ⟶ X j)
    (ha : c ≫ a = a') (hb : c ≫ b = b') (h' : a' ≫ f i = b' ≫ f j) (x : Tsd.E (Tsd.d D i) a) :
    Tsd.t D a' b' h' (Tsd.res _ c ha x) = Tsd.res _ c hb (Tsd.t D a b h x) := Tsd.t_res0 D a b h c a' b' ha hb h' x

theorem Tsd.key {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (Z : Over Y) (h' : (Z.hom ≫ a) ≫ f i = (Z.hom ≫ b) ≫ f j) (x : Tsd.sc (Tsd.d D i) ((Over.map a).obj Z)) :
    Tsd.t D (Z.hom ≫ a) (Z.hom ≫ b) h' (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk (Z.hom ≫ a) ⟶ (Over.map a).obj Z) x) =
      Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk (Z.hom ≫ b) ⟶ (Over.map b).obj Z) (Tsd.dhe D q a b ha hb Z x) := by
  let k : (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ Z := Over.homMk (𝟙 _) (by simp)
  rw [Tsd.t, Tsd.dhe_pull D q ((Z.hom ≫ b) ≫ f j) Z.hom (by rw [Category.assoc, hb]) a b ha hb _ _ rfl rfl]
  have h3 : Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : (Over.map a).obj ((Over.map Z.hom).obj (Over.mk (𝟙 Z.left))) ⟶ (Over.map (Z.hom ≫ a)).obj (Over.mk (𝟙 Z.left)))
      (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : (Over.map (Z.hom ≫ a)).obj (Over.mk (𝟙 Z.left)) ⟶ Over.mk (Z.hom ≫ a)) (Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk (Z.hom ≫ a) ⟶ (Over.map a).obj Z) x)) =
      Tsd.q _ ((Over.map a).map k) x := by
    rw [Tsd.q_q, Tsd.q_q]
    exact Tsd.q_eq _ (by simp [k]) _
  rw [h3, Tsd.dhe_nat, Tsd.q_q, Tsd.q_q]
  exact Tsd.q_eq _ (by simp [k]) _

end CategoryTheory


namespace CategoryTheory

theorem Tsd.gsep {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}}
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (V : C) (S : Sieve V) (hS : S ∈ J V) (x y : G.obj (Opposite.op V))
    (h : ∀ (Y : C) (a : Y ⟶ V), S a → G.map a.op x = G.map a.op y) : x = y :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 hG) S hS).isSeparatedFor.ext fun Y a ha => h Y a ha

/-- Compatible families of sections of a descent datum. -/
def Tsd.PP {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (V : Over S) : Type 1 :=
  {s : ∀ (i : ι) (Y : C) (a : Y ⟶ V.left) (b : Y ⟶ X i), a ≫ V.hom = b ≫ f i → Tsd.E (Tsd.d D i) b //
    (∀ i j Y a b b' w w' h, Tsd.t D b b' h (s i Y a b w) = s j Y a b' w') ∧
    ∀ i Y a b w Z (c : Z ⟶ Y) a' b' (_ : c ≫ a = a') (hb : c ≫ b = b') w', Tsd.res _ c hb (s i Y a b w) = s i Z a' b' w'}

theorem Tsd.PP_ext {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} {s s' : Tsd.PP D V} (h : ∀ i Y a b w, s.1 i Y a b w = s'.1 i Y a b w) : s = s' :=
  Subtype.ext (funext fun i => funext fun Y => funext fun a => funext fun b => funext fun w => h i Y a b w)

theorem Tsd.PP_congr {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} (s : Tsd.PP D V) (i : ι) (Y : C) (a a' : Y ⟶ V.left) (h : a = a') (b : Y ⟶ X i) (w : a ≫ V.hom = b ≫ f i) (w' : a' ≫ V.hom = b ≫ f i) :
    s.1 i Y a b w = s.1 i Y a' b w' := by subst h; rfl

def Tsd.PPm {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V V' : Over S} (k : V' ⟶ V) (s : Tsd.PP D V) : Tsd.PP D V' :=
  ⟨fun i Y a b w => s.1 i Y (a ≫ k.left) b (by rw [Category.assoc, Over.w k, w]),
    fun i j Y a b b' w w' h => s.2.1 i j Y _ b b' _ _ h,
    fun i Y a b w Z c a' b' ha hb w' => s.2.2 i Y _ b _ Z c _ b' (by rw [← ha, Category.assoc]) hb _⟩

def Tsd.PF {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) : (Over S)ᵒᵖ ⥤ Type 1 where
  obj V := Tsd.PP D V.unop
  map k := ↾(Tsd.PPm D k.unop)
  map_id V := by
    ext s
    exact Tsd.PP_ext D fun i Y a b w => Tsd.PP_congr D s i Y _ _ (Category.comp_id a) b _ _
  map_comp k l := by
    ext s
    exact Tsd.PP_ext D fun i Y a b w => Tsd.PP_congr D s i Y _ _ (Category.assoc _ _ _).symm b _ _

theorem Tsd.PF_sheaf {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) : Presieve.IsSheaf (J.over S) (Tsd.PF D) := by
  intro V T hT x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  let T0 : Sieve V.left := Sieve.overEquiv V T
  have hT0 : T0 ∈ J V.left := by rw [J.mem_over_iff] at hT; exact hT
  have hT1 : ∀ {Z : C} (e : Z ⟶ V.left), T0 e → T (Over.homMk e : Over.mk (e ≫ V.hom) ⟶ V) := fun e he => (Sieve.overEquiv_iff _ _).1 he
  let xe : ∀ {Z : C} (e : Z ⟶ V.left), T0 e → Tsd.PP D (Over.mk (e ≫ V.hom)) := fun e he => x _ (hT1 e he)
  have hx1 : ∀ (W : Over S) (k : W ⟶ V) (hk : T k) (Y : C) (a : Y ⟶ W.left) (e : Y ⟶ V.left) (he : a ≫ k.left = e) (h0 : T0 e) (i : ι) (b : Y ⟶ X i) (w : a ≫ W.hom = b ≫ f i)
      (w' : 𝟙 Y ≫ e ≫ V.hom = b ≫ f i), (show Tsd.PP D W from x k hk).1 i Y a b w = (xe e h0).1 i Y (𝟙 Y) b w' := by
    intro W k hk Y a e he h0 i b w w'
    let g : Over.mk (e ≫ V.hom) ⟶ W := Over.homMk a (by rw [← he, Category.assoc, Over.w k]; rfl)
    have h1 := hx k g hk
    have h2 : g ≫ k = Over.homMk e := Over.OverMorphism.ext he
    have h3 : ∀ (l : Over.mk (e ≫ V.hom) ⟶ V) (hl : T l), l = g ≫ k → x l hl = Tsd.PPm D g (x k hk) := by
      intro l hl h; subst h; exact h1
    have h4 := h3 _ (hT1 e h0) h2.symm
    change _ = (show Tsd.PP D (Over.mk (e ≫ V.hom)) from x _ (hT1 e h0)).1 i Y (𝟙 Y) b w'
    rw [h4]
    exact Tsd.PP_congr D _ i Y _ _ (Category.id_comp a).symm b _ _
  have hu0 : ∀ (i : ι) (Y : C) (a : Y ⟶ V.left) (b : Y ⟶ X i) (w : a ≫ V.hom = b ≫ f i), ∃ u : Tsd.E (Tsd.d D i) b,
      ∀ (Z : C) (c : Z ⟶ Y) (b' : Z ⟶ X i) (hb : c ≫ b = b') (e : Z ⟶ V.left) (he : c ≫ a = e) (h0 : T0 e) (w' : 𝟙 Z ≫ e ≫ V.hom = b' ≫ f i),
        Tsd.res _ c hb u = (xe e h0).1 i Z (𝟙 Z) b' w' := by
    intro i Y a b w
    obtain ⟨u, hu⟩ := Tsd.Eglue (Tsd.d D i) b (T0.pullback a) (J.pullback_stable a hT0)
      (fun Z c hc => (xe (c ≫ a) hc).1 i Z (𝟙 Z) (c ≫ b) (by simp [w])) (fun Z c hc W c' => by
        rw [(xe (c ≫ a) hc).2.2 i Z (𝟙 Z) (c ≫ b) _ W c' (c' ≫ 𝟙 Z) ((c' ≫ c) ≫ b) rfl _ (by simp [w])]
        exact hx1 (Over.mk ((c ≫ a) ≫ V.hom)) (Over.homMk (c ≫ a)) (hT1 _ hc) W (c' ≫ 𝟙 Z) ((c' ≫ c) ≫ a) (by simp) (Sieve.downward_closed (T0.pullback a) hc c') i _ _ _)
    refine ⟨u, fun Z c b' hb e he h0 w' => ?_⟩
    subst hb he
    exact hu Z c h0
  choose u hu using hu0
  have hut : ∀ i j Y a b b' w w' h, Tsd.t D b b' h (u i Y a b w) = u j Y a b' w' := by
    intro i j Y a b b' w w' h
    refine Tsd.Esep (Tsd.d D j) (T0.pullback a) (J.pullback_stable a hT0) _ _ fun Z c hc => ?_
    have h1 : (c ≫ b) ≫ f i = (c ≫ b') ≫ f j := by rw [Category.assoc, h, Category.assoc]
    rw [← Tsd.t_res D b b' h c (c ≫ b) (c ≫ b') rfl rfl h1, hu i Y a b w Z c _ rfl _ rfl hc (by simp [w]), hu j Y a b' w' Z c _ rfl _ rfl hc (by simp [w'])]
    exact (xe _ hc).2.1 i j Z (𝟙 Z) _ _ _ _ _
  have hur : ∀ i Y a b w Z (c : Z ⟶ Y) a' b' (_ : c ≫ a = a') (hb : c ≫ b = b') w', Tsd.res _ c hb (u i Y a b w) = u i Z a' b' w' := by
    intro i Y a b w Z c a' b' ha hb w'
    refine Tsd.Esep (Tsd.d D i) (T0.pullback a') (J.pullback_stable a' hT0) _ _ fun W c' hc => ?_
    rw [Tsd.res_res, hu i Y a b w W (c' ≫ c) _ _ (c' ≫ a') (by rw [← ha, Category.assoc]) hc (by simp [w']), hu i Z a' b' w' W c' _ rfl _ rfl hc (by simp [w'])]
  let U : Tsd.PP D V := ⟨u, hut, hur⟩
  refine ⟨U, fun W k hk => ?_, fun z hz => ?_⟩
  · refine Tsd.PP_ext D fun i Y a b w => ?_
    have h0 : T0 (a ≫ k.left) := by
      refine (Sieve.overEquiv_iff _ _).2 ?_
      have : (Over.homMk (a ≫ k.left) : Over.mk ((a ≫ k.left) ≫ V.hom) ⟶ V) = (Over.homMk a (by simp) : Over.mk ((a ≫ k.left) ≫ V.hom) ⟶ W) ≫ k := Over.OverMorphism.ext rfl
      rw [this]; exact T.downward_closed hk _
    have h1 := hx1 W k hk Y a (a ≫ k.left) rfl h0 i b w (by simp [w])
    refine Eq.trans ?_ h1.symm
    have h2 := hu i Y (a ≫ k.left) b (by simp [w]) Y (𝟙 Y) b (Category.id_comp _) (a ≫ k.left) (Category.id_comp _) h0 (by simp [w])
    rw [Tsd.res_id] at h2
    exact h2
  · refine Tsd.PP_ext D fun i Y a b w => ?_
    refine Tsd.Esep (Tsd.d D i) (T0.pullback a) (J.pullback_stable a hT0) _ _ fun Z c hc => ?_
    have h1 := hz _ (hT1 (c ≫ a) hc)
    have h2 : Tsd.PPm D (Over.homMk (c ≫ a) : Over.mk ((c ≫ a) ≫ V.hom) ⟶ V) z = xe (c ≫ a) hc := h1
    refine ((z.2.2 i Y a b w Z c (𝟙 Z ≫ c ≫ a) _ (by simp) rfl (by simp [w])).trans ?_).trans (hu i Y a b w Z c _ rfl _ rfl hc (by simp [w])).symm
    rw [← h2]; rfl

def Tsd.PPa {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} (s : Tsd.PP D V) (g : G.obj (Opposite.op V.left)) : Tsd.PP D V :=
  ⟨fun i Y a b w => Tsd.ac _ (s.1 i Y a b w) (G.map a.op g),
    fun i j Y a b b' w w' h => by rw [Tsd.t_ac, s.2.1 i j Y a b b' w w' h],
    fun i Y a b w Z c a' b' ha hb w' => by
      subst ha
      refine (Tsd.res_ac _ _ _ _ _).trans ?_
      rw [s.2.2 i Y a b w Z c (c ≫ a) b' rfl hb w']
      refine congrArg (Tsd.ac _ _) ?_
      rw [op_comp, Functor.map_comp]; rfl⟩

theorem Tsd.PPa_one {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} (s : Tsd.PP D V) : Tsd.PPa D s 1 = s :=
  Tsd.PP_ext D fun i Y a b w => by
    change Tsd.ac _ _ (G.map a.op 1) = _
    rw [map_one, Tsd.ac_one]

theorem Tsd.PPa_mul {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} (s : Tsd.PP D V) (g h : G.obj (Opposite.op V.left)) : Tsd.PPa D (Tsd.PPa D s g) h = Tsd.PPa D s (g * h) :=
  Tsd.PP_ext D fun i Y a b w => by
    change Tsd.ac _ (Tsd.ac _ _ (G.map a.op g)) (G.map a.op h) = Tsd.ac _ _ (G.map a.op (g * h))
    rw [map_mul, Tsd.ac_mul]

theorem Tsd.PPa_map {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V V' : Over S} (k : V' ⟶ V) (s : Tsd.PP D V) (g : G.obj (Opposite.op V.left)) :
    Tsd.PPm D k (Tsd.PPa D s g) = Tsd.PPa D (Tsd.PPm D k s) (G.map k.left.op g) :=
  Tsd.PP_ext D fun i Y a b w => by
    change Tsd.ac _ _ (G.map (a ≫ k.left).op g) = Tsd.ac _ _ (G.map a.op (G.map k.left.op g))
    rw [op_comp, Functor.map_comp]; rfl

theorem Tsd.PPa_ex {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) {V : Over S} (s s' : Tsd.PP D V) : ∃! g, Tsd.PPa D s g = s' := by
  have h1 : ∀ (Y : C) (a : Y ⟶ V.left), (R.pullback V.hom) a → ∃ g : G.obj (Opposite.op Y), ∀ i b w, Tsd.ac _ (s.1 i Y a b w) g = s'.1 i Y a b w := by
    intro Y a ha
    obtain ⟨i, b, hb⟩ := cov Y (a ≫ V.hom) ha
    obtain ⟨g, hg, _⟩ := Tsd.ac_ex _ (s.1 i Y a b hb.symm) (s'.1 i Y a b hb.symm)
    refine ⟨g, fun j b' w => ?_⟩
    rw [← s.2.1 i j Y a b b' hb.symm w (hb.trans w), ← Tsd.t_ac]
    exact (congrArg _ hg).trans (s'.2.1 i j Y a b b' hb.symm w (hb.trans w))
  have h2 : ∀ (Y : C) (a : Y ⟶ V.left), (R.pullback V.hom) a → ∀ g g' : G.obj (Opposite.op Y), (∀ i b w, Tsd.ac _ (s.1 i Y a b w) g = s'.1 i Y a b w) →
      (∀ i b w, Tsd.ac _ (s.1 i Y a b w) g' = s'.1 i Y a b w) → g = g' := by
    intro Y a ha g g' h h'
    obtain ⟨i, b, hb⟩ := cov Y (a ≫ V.hom) ha
    exact (Tsd.ac_ex _ (s.1 i Y a b hb.symm) (s'.1 i Y a b hb.symm)).unique (h i b hb.symm) (h' i b hb.symm)
  choose γ hγ using h1
  obtain ⟨g, hg⟩ := Tsd.gglue hG V.left (R.pullback V.hom) (J.pullback_stable _ hR) γ fun Y a ha Z c => by
    refine h2 Z (c ≫ a) (Sieve.downward_closed _ ha c) _ _ (fun i b w => ?_) (hγ Z (c ≫ a) _)
    obtain ⟨j, b0, hb0⟩ := cov Y (a ≫ V.hom) ha
    have w0 : (c ≫ a) ≫ V.hom = (c ≫ b0) ≫ f j := by rw [Category.assoc, Category.assoc, hb0]
    have h3 := congrArg (Tsd.res _ c rfl) (hγ Y a ha j b0 hb0.symm)
    rw [Tsd.res_ac, s.2.2 j Y a b0 _ Z c _ _ rfl rfl w0, s'.2.2 j Y a b0 _ Z c _ _ rfl rfl w0] at h3
    rw [← s.2.1 j i Z _ _ b w0 w (w0.symm.trans w), ← Tsd.t_ac, h3]
    exact s'.2.1 j i Z _ _ b w0 w (w0.symm.trans w)
  refine ⟨g, Tsd.PP_ext D fun i Y a b w => ?_, fun g' hg' => ?_⟩
  · refine Tsd.Esep (Tsd.d D i) ((R.pullback V.hom).pullback a) (J.pullback_stable a (J.pullback_stable _ hR)) _ _ fun Z c hc => ?_
    have w0 : (c ≫ a) ≫ V.hom = (c ≫ b) ≫ f i := by rw [Category.assoc, Category.assoc, w]
    rw [(Tsd.PPa D s g).2.2 i Y a b w Z c _ _ rfl rfl w0, s'.2.2 i Y a b w Z c _ _ rfl rfl w0]
    change Tsd.ac _ _ (G.map (c ≫ a).op g) = _
    rw [hg Z (c ≫ a) hc]
    exact hγ Z (c ≫ a) hc i _ w0
  · refine Tsd.gsep hG V.left (R.pullback V.hom) (J.pullback_stable _ hR) _ _ fun Y a ha => ?_
    refine h2 Y a ha _ _ (fun i b w => ?_) (fun i b w => ?_)
    · exact congrArg (fun z : Tsd.PP D V => z.1 i Y a b w) hg'
    · rw [hg Y a ha]; exact hγ Y a ha i b w

theorem Tsd.PP_small {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) (V : Over S) : Small.{0} (Tsd.PP D V) := by
  rcases isEmpty_or_nonempty (Tsd.PP D V) with h | ⟨⟨s⟩⟩
  · infer_instance
  · exact small_of_surjective (f := fun g : G.obj (Opposite.op V.left) => Tsd.PPa D s g) fun s' => (Tsd.PPa_ex D hG R hR cov s s').exists

end CategoryTheory


namespace CategoryTheory

theorem Tsd.PPm_id {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V : Over S} (s : Tsd.PP D V) : Tsd.PPm D (𝟙 V) s = s :=
  ConcreteCategory.congr_hom ((Tsd.PF D).map_id (Opposite.op V)) s

theorem Tsd.PPm_comp {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {V W Z : Over S} (k : W ⟶ V) (l : Z ⟶ W) (s : Tsd.PP D V) : Tsd.PPm D (l ≫ k) s = Tsd.PPm D l (Tsd.PPm D k s) :=
  ConcreteCategory.congr_hom ((Tsd.PF D).map_comp k.op l.op) s

noncomputable def Tsd.QF {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) : (Over S)ᵒᵖ ⥤ Type 0 where
  obj V := Shrink.{0} (Tsd.PP D V.unop)
  map k := ↾(fun s => equivShrink _ (Tsd.PPm D k.unop ((equivShrink _).symm s)))
  map_id V := ConcreteCategory.hom_ext _ _ fun s => by
    change equivShrink _ (Tsd.PPm D (𝟙 V.unop) ((equivShrink _).symm s)) = s
    rw [Tsd.PPm_id]
    exact (equivShrink _).apply_symm_apply s
  map_comp k l := ConcreteCategory.hom_ext _ _ fun s => by
    change equivShrink _ (Tsd.PPm D (l.unop ≫ k.unop) ((equivShrink _).symm s)) = equivShrink _ (Tsd.PPm D l.unop ((equivShrink _).symm (equivShrink _ (Tsd.PPm D k.unop ((equivShrink _).symm s)))))
    rw [Tsd.PPm_comp, Equiv.symm_apply_apply]

noncomputable def Tsd.si {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V : Over S} (s : Tsd.PP D V) : (Tsd.QF D h).obj (Opposite.op V) :=
  equivShrink (Tsd.PP D V) s

noncomputable def Tsd.so {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V : Over S} (s : (Tsd.QF D h).obj (Opposite.op V)) : Tsd.PP D V :=
  (equivShrink (Tsd.PP D V)).symm s

theorem Tsd.so_si {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V : Over S} (s : Tsd.PP D V) : Tsd.so D h (Tsd.si D h s) = s :=
  (equivShrink (Tsd.PP D V)).symm_apply_apply s

theorem Tsd.si_so {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V : Over S} (s : (Tsd.QF D h).obj (Opposite.op V)) : Tsd.si D h (Tsd.so D h s) = s :=
  (equivShrink (Tsd.PP D V)).apply_symm_apply s

theorem Tsd.so_map {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V W : Over S} (k : W ⟶ V) (s : (Tsd.QF D h).obj (Opposite.op V)) :
    Tsd.so D h ((Tsd.QF D h).map k.op s) = Tsd.PPm D k (Tsd.so D h s) :=
  Tsd.so_si D h (Tsd.PPm D k (Tsd.so D h s))

theorem Tsd.so_inj {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) {V : Over S} (s s' : (Tsd.QF D h).obj (Opposite.op V)) (e : Tsd.so D h s = Tsd.so D h s') : s = s' :=
  (equivShrink (Tsd.PP D V)).symm.injective e

theorem Tsd.QF_sheaf {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) : Presheaf.IsSheaf (J.over S) (Tsd.QF D h) := by
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ?_
  refine Presieve.isSheaf_of_nat_equiv (P₁ := Tsd.PF D) (P₂ := Tsd.QF D h) (fun V => (equivShrink (Tsd.PP D V))) (fun V W k s => ?_) (Tsd.PF_sheaf D)
  exact Tsd.so_inj D h _ _ ((Tsd.so_si D h (Tsd.PPm D k s)).trans ((congrArg (Tsd.PPm D k) (Tsd.so_si D h s)).symm.trans (Tsd.so_map D h k (Tsd.si D h s)).symm))

/-- The section of the glued torsor attached to a local section. -/
def Tsd.mkP {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) {Z : C} (i : ι) (y : Z ⟶ X i) (x : Tsd.E (Tsd.d D i) y) : Tsd.PP D (Over.mk (y ≫ f i)) :=
  ⟨fun j Y a b w => Tsd.t D (a ≫ y) b (by rw [Category.assoc]; exact w) (Tsd.res _ a rfl x),
    fun j l Y a b b' w w' h => Tsd.t_t D _ _ _ _ _ _,
    fun j Y a b w Z' c a' b' ha hb w' => by
      subst ha
      have h1 : (c ≫ a) ≫ y = c ≫ a ≫ y := Category.assoc _ _ _
      rw [← Tsd.t_res D (a ≫ y) b _ c ((c ≫ a) ≫ y) b' h1.symm hb (by rw [Category.assoc]; exact w'), Tsd.res_res]⟩

noncomputable def Tsd.Qa {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) : Tsd.Act J G S ⟨Tsd.QF D h, Tsd.QF_sheaf D h⟩ :=
  fun _ s g => Tsd.si D h (Tsd.PPa D (Tsd.so D h s) g)

theorem Tsd.so_Qa {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (h : ∀ V, Small.{0} (Tsd.PP D V)) (V : Over S) (s : (Tsd.QF D h).obj (Opposite.op V)) (g : G.obj (Opposite.op V.left)) :
    Tsd.so D h (Tsd.Qa D h V s g) = Tsd.PPa D (Tsd.so D h s) g := Tsd.so_si D h _

theorem Tsd.QF_val {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) (h : ∀ V, Small.{0} (Tsd.PP D V)) :
    Tsd.Val J G S ⟨Tsd.QF D h, Tsd.QF_sheaf D h⟩ (Tsd.Qa D h) := by
  refine ⟨fun V x => ?_, fun V x g k => ?_, fun V x y => ?_, fun V W k x g => ?_, ?_⟩
  · exact Tsd.so_inj D h _ _ ((Tsd.so_Qa D h V x 1).trans (Tsd.PPa_one D _))
  · refine Tsd.so_inj D h _ _ ?_
    refine (Tsd.so_Qa D h V _ k).trans ((congrArg (fun z => Tsd.PPa D z k) (Tsd.so_Qa D h V x g)).trans ((Tsd.PPa_mul D _ g k).trans (Tsd.so_Qa D h V x _).symm))
  · obtain ⟨g, hg, hu⟩ := Tsd.PPa_ex D hG R hR cov (Tsd.so D h x) (Tsd.so D h y)
    exact ⟨g, Tsd.so_inj D h _ _ ((Tsd.so_Qa D h V x g).trans hg), fun g' hg' => hu g' ((Tsd.so_Qa D h V x g').symm.trans (congrArg (Tsd.so D h) hg'))⟩
  · refine Tsd.so_inj D h _ _ ?_
    refine (Tsd.so_map D h k _).trans ((congrArg (Tsd.PPm D k) (Tsd.so_Qa D h _ x g)).trans ((Tsd.PPa_map D k _ g).trans ?_))
    exact ((Tsd.so_Qa D h _ _ _).trans (congrArg (fun z => Tsd.PPa D z _) (Tsd.so_map D h k x))).symm
  · let R' : Sieve S :=
      { arrows := fun Y q => Nonempty (Tsd.PP D (Over.mk q))
        downward_closed := by
          rintro Y Z q ⟨s⟩ g
          exact ⟨Tsd.PPm D (Over.homMk g : Over.mk (g ≫ q) ⟶ Over.mk q) s⟩ }
    refine ⟨R', J.transitive hR R' fun Y q hq => ?_, fun V q ⟨s⟩ => ⟨Tsd.si D h s⟩⟩
    obtain ⟨i, b, rfl⟩ := cov Y q hq
    obtain ⟨Ri, hRi, hne⟩ := (Tsd.d D i).o.2.2.2.2.2.2
    refine J.superset_covering ?_ (J.pullback_stable b hRi)
    intro Z c hc
    obtain ⟨x⟩ := hne Z (c ≫ b) hc
    have h1 : c ≫ b ≫ f i = (c ≫ b) ≫ f i := (Category.assoc _ _ _).symm
    change Nonempty (Tsd.PP D (Over.mk (c ≫ b ≫ f i)))
    rw [h1]
    exact ⟨Tsd.mkP D i (c ≫ b) x⟩

/-- The glued torsor. -/
noncomputable def Tsd.M {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) (h : ∀ V, Small.{0} (Tsd.PP D V)) : Tsd.T J G S :=
  ⟨⟨⟨Tsd.QF D h, Tsd.QF_sheaf D h⟩, _, Tsd.QF_val D hG R hR cov h⟩⟩

/-- The value of a compatible family at an object over `X i`. -/
def Tsd.vl {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (i : ι) {V : Over (X i)} (s : Tsd.PP D ((Over.map (f i)).obj V)) : (Tsd.d D i).o.1.obj.obj (Opposite.op V) :=
  Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : V ⟶ Over.mk V.hom) (s.1 i V.left (𝟙 _) V.hom (Category.id_comp _))

theorem Tsd.vl_nat {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (i : ι) {V W : Over (X i)} (k : W ⟶ V) (s : Tsd.PP D ((Over.map (f i)).obj V)) :
    Tsd.vl D i (Tsd.PPm D ((Over.map (f i)).map k) s) = Tsd.q (Tsd.d D i) k (Tsd.vl D i s) := by
  have h1 := s.2.2 i V.left (𝟙 _) V.hom (Category.id_comp _) W.left k.left (𝟙 _ ≫ ((Over.map (f i)).map k).left) W.hom (by simp) (Over.w k)
    (by simp)
  refine (congrArg (Tsd.q (Tsd.d D i) _) h1.symm).trans ?_
  rw [Tsd.res, Tsd.vl, Tsd.q_q, Tsd.q_q]
  exact Tsd.q_eq _ (by simp) _

theorem Tsd.vl_act {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (i : ι) {V : Over (X i)} (s : Tsd.PP D ((Over.map (f i)).obj V)) (g : G.obj (Opposite.op V.left)) :
    Tsd.vl D i (Tsd.PPa D s g) = (Tsd.d D i).o.2.val V (Tsd.vl D i s) g := by
  have hg : G.map (𝟙 V.left).op g = g := by simp
  change Tsd.q (Tsd.d D i) _ (Tsd.ac _ _ (G.map (𝟙 V.left).op g)) = _
  rw [hg]
  refine (Tsd.act_r (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : V ⟶ Over.mk V.hom) _ g).trans ?_
  exact congrArg ((Tsd.d D i).o.2.val V _) hg

noncomputable def Tsd.Me {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) (h : ∀ V, Small.{0} (Tsd.PP D V)) (i : ι) :
    (Tsd.pull J G (f i)).obj (Tsd.M D hG R hR cov h) ⟶ Tsd.d D i where
  f := ⟨{
    app := fun V => ↾(fun s => Tsd.vl D i (Tsd.so D h s))
    naturality := fun V W k => by
      ext s
      exact (congrArg (Tsd.vl D i) (Tsd.so_map D h ((Over.map (f i)).map k.unop) s)).trans (Tsd.vl_nat D i k.unop _) }⟩
  e V s g := (congrArg (Tsd.vl D i) (Tsd.so_Qa D h _ s g)).trans (Tsd.vl_act D i _ g)

end CategoryTheory


namespace CategoryTheory

def Tsd.D0 {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} (f' : ∀ i, X i ⟶ S) (M : Tsd.T J G S) : (Tsd.B J G).DescentData f' :=
  ((Tsd.B J G).toDescentData f').obj M

theorem Tsd.dhe0 {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (M : Tsd.T J G S) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (Z : Over Y) (x : Tsd.sc M ((Over.map (f i)).obj ((Over.map a).obj Z))) :
    (Tsd.dhe (f := f) (Tsd.D0 f M) q a b ha hb Z x : Tsd.sc M ((Over.map (f j)).obj ((Over.map b).obj Z))) = Tsd.q M (Over.homMk (𝟙 _) (by simp [ha, hb]) : (Over.map (f j)).obj ((Over.map b).obj Z) ⟶ (Over.map (f i)).obj ((Over.map a).obj Z)) x := by
  obtain ⟨α, hα⟩ : ∃ α : (Tsd.pull J G a).obj ((Tsd.pull J G (f i)).obj M) ⟶ (Tsd.pull J G q).obj M, α =
    ((Tsd.B J G).mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc (by simp [← ha])).inv.toNatTrans.app M := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : (Tsd.pull J G q).obj M ⟶ (Tsd.pull J G b).obj ((Tsd.pull J G (f j)).obj M), γ =
    ((Tsd.B J G).mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc (by simp [← hb])).hom.toNatTrans.app M := ⟨_, rfl⟩
  have h3 : Tsd.dh (f := f) (Tsd.D0 f M) q a b ha hb = α ≫ γ := by rw [hα, hγ]; rfl
  have h4 : ∀ z, α.f.hom.app (Opposite.op Z) z = Tsd.r M.o.1 (Over.homMk (𝟙 _) (by simp [← ha]) : (Over.map q).obj Z ⟶ (Over.map (f i)).obj ((Over.map a).obj Z)) z := by
    rw [hα]; exact fun z => Tsd.mci (f i) a q ha _ M Z z
  have h5 : ∀ z, γ.f.hom.app (Opposite.op Z) z = Tsd.r M.o.1 (Over.homMk (𝟙 _) (by simp [← hb]) : (Over.map (f j)).obj ((Over.map b).obj Z) ⟶ (Over.map q).obj Z) z := by
    rw [hγ]; exact fun z => Tsd.mch (f j) b q hb _ M Z z
  refine (Tsd.ev_congr h3 Z x).trans ((h5 (α.f.hom.app (Opposite.op Z) x)).trans ((congrArg (Tsd.r M.o.1 _) (h4 x)).trans ((Tsd.r_r _ _ _ _).trans ?_)))
  exact Tsd.r_eq _ (by simp) _

theorem Tsd.Me_comm {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (D : (Tsd.B J G).DescentData f) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) (h : ∀ V, Small.{0} (Tsd.PP D V)) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (Tsd.pull J G a).map (Tsd.Me D hG R hR cov h i) ≫ Tsd.dh D q a b ha hb =
      (show (Tsd.pull J G a).obj ((Tsd.pull J G (f i)).obj (Tsd.M D hG R hR cov h)) ⟶ (Tsd.pull J G b).obj ((Tsd.pull J G (f j)).obj (Tsd.M D hG R hR cov h)) from
        Tsd.dh (f := f) (Tsd.D0 f (Tsd.M D hG R hR cov h)) q a b ha hb) ≫ (Tsd.pull J G b).map (Tsd.Me D hG R hR cov h j) := by
  apply Tsd.hext
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ConcreteCategory.hom_ext _ _ fun x => ?_))
  obtain ⟨Z⟩ := Z
  let s : Tsd.PP D ((Over.map (f i)).obj ((Over.map a).obj Z)) := Tsd.so D h x
  let k : (Over.map (f j)).obj ((Over.map b).obj Z) ⟶ (Over.map (f i)).obj ((Over.map a).obj Z) := Over.homMk (𝟙 _) (by simp [ha, hb])
  change Tsd.dhe D q a b ha hb Z (Tsd.vl D i s) = Tsd.vl D j (Tsd.so D h (Tsd.dhe (f := f) (Tsd.D0 f (Tsd.M D hG R hR cov h)) q a b ha hb Z x))
  have h1 : Tsd.so D h (Tsd.dhe (f := f) (Tsd.D0 f (Tsd.M D hG R hR cov h)) q a b ha hb Z x) = Tsd.PPm D k s :=
    (congrArg (Tsd.so D h) (Tsd.dhe0 (f := f) (Tsd.M D hG R hR cov h) q a b ha hb Z x)).trans (Tsd.so_map D h k x)
  refine Eq.trans ?_ (congrArg (Tsd.vl D j) h1).symm
  have w1 : (Z.hom ≫ a) ≫ f i = (Z.hom ≫ b) ≫ f j := by rw [Category.assoc, Category.assoc, ha, hb]
  have w2 : 𝟙 Z.left ≫ (Z.hom ≫ a) ≫ f i = (Z.hom ≫ b) ≫ f j := by rw [Category.id_comp, w1]
  have h2 := Tsd.key D q a b ha hb Z w1 (Tsd.vl D i s)
  have h3 : Tsd.q (Tsd.d D i) (Over.homMk (𝟙 _) (by simp) : Over.mk (Z.hom ≫ a) ⟶ (Over.map a).obj Z) (Tsd.vl D i s) = s.1 i Z.left (𝟙 _) (Z.hom ≫ a) (Category.id_comp _) :=
    (Tsd.q_q _ _ _ _).trans (Tsd.q_id _ _ (by simp) _)
  have h4 : s.1 j Z.left (𝟙 _) (Z.hom ≫ b) w2 = Tsd.q _ (Over.homMk (𝟙 _) (by simp) : Over.mk (Z.hom ≫ b) ⟶ (Over.map b).obj Z) (Tsd.dhe D q a b ha hb Z (Tsd.vl D i s)) :=
    (s.2.1 i j Z.left (𝟙 _) (Z.hom ≫ a) (Z.hom ≫ b) (Category.id_comp _) w2 w1).symm.trans ((congrArg _ h3).symm.trans h2)
  have h5 : (Tsd.PPm D k s).1 j Z.left (𝟙 _) (Z.hom ≫ b) (Category.id_comp _) = s.1 j Z.left (𝟙 _) (Z.hom ≫ b) w2 :=
    Tsd.PP_congr D s j Z.left _ _ (Category.id_comp _) _ _ _
  refine Eq.trans ?_ (congrArg (Tsd.q (Tsd.d D j) _) (h5.trans h4)).symm
  exact ((Tsd.q_q _ _ _ _).trans (Tsd.q_id _ _ (by simp) _)).symm

theorem Tsd.ess {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) : ((Tsd.B J G).toDescentData f).EssSurj := by
  refine ⟨fun D => ?_⟩
  have h := Tsd.PP_small D hG R hR cov
  have : ∀ i, IsIso (Tsd.Me D hG R hR cov h i) := fun i => Tsd.isIso _
  exact ⟨Tsd.M D hG R hR cov h, ⟨Pseudofunctor.DescentData.isoMk (fun i => @asIso (Tsd.T J G (X i)) _ _ _ (Tsd.Me D hG R hR cov h i) (this i))
    (fun Y q i j a b ha hb => Tsd.Me_comm D hG R hR cov h q a b ha hb)⟩⟩

theorem Tsd.faith {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) : ((Tsd.B J G).toDescentData f).Faithful := by
  refine ⟨fun {M N} φ ψ e => ?_⟩
  change Tsd.T J G S at M N
  have h1 : ∀ i, (Tsd.pull J G (f i)).map φ = (Tsd.pull J G (f i)).map ψ := fun i => congrArg (fun k => Pseudofunctor.DescentData.Hom.hom k i) e
  apply Tsd.hext
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ConcreteCategory.hom_ext _ _ fun x => ?_))
  obtain ⟨V⟩ := Z
  refine Tsd.sep N.o.1 V (R.pullback V.hom) (J.pullback_stable _ hR) _ _ fun Y a ha => ?_
  obtain ⟨i, b, hb⟩ := cov Y (a ≫ V.hom) ha
  let k : Over.mk (a ≫ V.hom) ⟶ (Over.map (f i)).obj (Over.mk b) := Over.homMk (𝟙 _) (by simp [hb])
  let l : (Over.map (f i)).obj (Over.mk b) ⟶ V := Over.homMk a (by simp [hb])
  have h2 : (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) = k ≫ l := Over.OverMorphism.ext (by simp [k, l])
  rw [h2, ← Tsd.r_r, ← Tsd.r_r]
  refine congrArg (Tsd.r N.o.1 k) ?_
  exact (Tsd.nat φ.f l x).symm.trans ((Tsd.ev_congr (h1 i) (Over.mk b) (Tsd.r M.o.1 l x)).trans (Tsd.nat ψ.f l x))

def Tsd.gv {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {S X : C} {f : X ⟶ S} {M N : Tsd.T J G S} (α : (Tsd.pull J G f).obj M ⟶ (Tsd.pull J G f).obj N) (Z : Over X)
    (x : Tsd.sc M ((Over.map f).obj Z)) : Tsd.sc N ((Over.map f).obj Z) := α.f.hom.app (Opposite.op Z) x

theorem Tsd.gv_nat {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {S X : C} {f : X ⟶ S} {M N : Tsd.T J G S} (α : (Tsd.pull J G f).obj M ⟶ (Tsd.pull J G f).obj N) {Z Z' : Over X} (u : Z' ⟶ Z)
    (x : Tsd.sc M ((Over.map f).obj Z)) : Tsd.gv α Z' (Tsd.q M ((Over.map f).map u) x) = Tsd.q N ((Over.map f).map u) (Tsd.gv α Z x) :=
  Tsd.nat α.f u x

def Tsd.psi {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {S X : C} {f : X ⟶ S} {M N : Tsd.T J G S} (α : (Tsd.pull J G f).obj M ⟶ (Tsd.pull J G f).obj N) {Y : C} {q : Y ⟶ S} (b : Y ⟶ X)
    (hb : b ≫ f = q) (x : Tsd.sc M (Over.mk q)) : Tsd.sc N (Over.mk q) :=
  Tsd.q N (Over.homMk (𝟙 _) (by simp [hb]) : Over.mk q ⟶ (Over.map f).obj (Over.mk b))
    (Tsd.gv α (Over.mk b) (Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map f).obj (Over.mk b) ⟶ Over.mk q) x))

theorem Tsd.psi_nat {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {S X : C} {f : X ⟶ S} {M N : Tsd.T J G S} (α : (Tsd.pull J G f).obj M ⟶ (Tsd.pull J G f).obj N) {Y Z : C} {q : Y ⟶ S} {q' : Z ⟶ S} (b : Y ⟶ X) (b' : Z ⟶ X)
    (hb : b ≫ f = q) (hb' : b' ≫ f = q') (c : Z ⟶ Y) (hc : c ≫ b = b') (hq : c ≫ q = q') (x : Tsd.sc M (Over.mk q)) :
    Tsd.psi α b' hb' (Tsd.q M (Over.homMk c hq : Over.mk q' ⟶ Over.mk q) x) = Tsd.q N (Over.homMk c hq : Over.mk q' ⟶ Over.mk q) (Tsd.psi α b hb x) := by
  have h1 : Tsd.q M (Over.homMk (𝟙 _) (by simp [hb']) : (Over.map f).obj (Over.mk b') ⟶ Over.mk q') (Tsd.q M (Over.homMk c hq : Over.mk q' ⟶ Over.mk q) x) =
      Tsd.q M ((Over.map f).map (Over.homMk c hc : Over.mk b' ⟶ Over.mk b)) (Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map f).obj (Over.mk b) ⟶ Over.mk q) x) := by
    rw [Tsd.q_q, Tsd.q_q]; exact Tsd.q_eq _ (by simp) _
  rw [Tsd.psi, Tsd.psi, h1, Tsd.gv_nat, Tsd.q_q, Tsd.q_q]
  exact Tsd.q_eq _ (by simp) _

theorem Tsd.psi_act {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {S X : C} {f : X ⟶ S} {M N : Tsd.T J G S} (α : (Tsd.pull J G f).obj M ⟶ (Tsd.pull J G f).obj N) {Y : C} {q : Y ⟶ S} (b : Y ⟶ X)
    (hb : b ≫ f = q) (x : Tsd.sc M (Over.mk q)) (g : G.obj (Opposite.op Y)) : Tsd.psi α b hb (Tsd.ac M x g) = Tsd.ac N (Tsd.psi α b hb x) g := by
  have hg : G.map (𝟙 Y).op g = g := by simp
  have h1 : Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map f).obj (Over.mk b) ⟶ Over.mk q) (Tsd.ac M x g) =
      M.o.2.val _ (Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map f).obj (Over.mk b) ⟶ Over.mk q) x) (G.map (𝟙 Y).op g) := Tsd.act_r M _ x g
  have h2 : ∀ y (g : G.obj (Opposite.op Y)), Tsd.gv α (Over.mk b) (M.o.2.val _ y g) = N.o.2.val _ (Tsd.gv α (Over.mk b) y) g := fun y g => α.e (Over.mk b) y g
  have h3 : ∀ y (g : G.obj (Opposite.op Y)), Tsd.q N (Over.homMk (𝟙 _) (by simp [hb]) : Over.mk q ⟶ (Over.map f).obj (Over.mk b)) (N.o.2.val _ y g) =
      Tsd.ac N (Tsd.q N (Over.homMk (𝟙 _) (by simp [hb]) : Over.mk q ⟶ (Over.map f).obj (Over.mk b)) y) (G.map (𝟙 Y).op g) := fun y g => Tsd.act_r N _ y g
  rw [Tsd.psi, h1, hg]
  refine (congrArg _ (h2 _ g)).trans ((h3 _ g).trans ?_)
  rw [hg]; rfl

theorem Tsd.psi_ind {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {M N : Tsd.T J G S} (g : Tsd.D0 f M ⟶ Tsd.D0 f N) {Y : C} {q : Y ⟶ S} (i j : ι) (b : Y ⟶ X i) (b' : Y ⟶ X j)
    (hb : b ≫ f i = q) (hb' : b' ≫ f j = q) (x : Tsd.sc M (Over.mk q)) : Tsd.psi (M := M) (N := N) (g.hom i) b hb x = Tsd.psi (M := M) (N := N) (g.hom j) b' hb' x := by
  let T : Over Y := Over.mk (𝟙 Y)
  let u : (Over.map b).obj T ⟶ Over.mk b := Over.homMk (𝟙 _) (by simp [T])
  let v : Over.mk b' ⟶ (Over.map b').obj T := Over.homMk (𝟙 _) (by simp [T])
  let w : (Over.map (f j)).obj ((Over.map b').obj T) ⟶ (Over.map (f i)).obj ((Over.map b).obj T) := Over.homMk (𝟙 _) (by simp [hb, hb'])
  have h0 : ∀ z, Tsd.q N w (Tsd.gv (M := M) (N := N) (g.hom i) ((Over.map b).obj T) z) = Tsd.gv (M := M) (N := N) (g.hom j) ((Over.map b').obj T) (Tsd.q M w z) := by
    intro z
    have h1 : (Tsd.pull J G b).map (show (Tsd.pull J G (f i)).obj M ⟶ (Tsd.pull J G (f i)).obj N from g.hom i) ≫ (show (Tsd.pull J G b).obj ((Tsd.pull J G (f i)).obj N) ⟶ (Tsd.pull J G b').obj ((Tsd.pull J G (f j)).obj N) from Tsd.dh (f := f) (Tsd.D0 f N) q b b' hb hb') =
      (show (Tsd.pull J G b).obj ((Tsd.pull J G (f i)).obj M) ⟶ (Tsd.pull J G b').obj ((Tsd.pull J G (f j)).obj M) from Tsd.dh (f := f) (Tsd.D0 f M) q b b' hb hb') ≫ (Tsd.pull J G b').map (show (Tsd.pull J G (f j)).obj M ⟶ (Tsd.pull J G (f j)).obj N from g.hom j) := g.comm q b b' hb hb'
    have h2 := Tsd.ev_congr h1 T z
    exact (Tsd.dhe0 (f := f) N q b b' hb hb' T _).symm.trans (h2.trans (congrArg (Tsd.gv (M := M) (N := N) (g.hom j) ((Over.map b').obj T)) (Tsd.dhe0 (f := f) M q b b' hb hb' T z)))
  have h3 : Tsd.q M (Over.homMk (𝟙 _) (by simp [hb']) : (Over.map (f j)).obj (Over.mk b') ⟶ Over.mk q) x = Tsd.q M ((Over.map (f j)).map v) (Tsd.q M w
      (Tsd.q M ((Over.map (f i)).map u) (Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map (f i)).obj (Over.mk b) ⟶ Over.mk q) x))) := by
    rw [Tsd.q_q, Tsd.q_q, Tsd.q_q]; exact Tsd.q_eq _ (by simp [u, v, w]) _
  let x1 := Tsd.q M (Over.homMk (𝟙 _) (by simp [hb]) : (Over.map (f i)).obj (Over.mk b) ⟶ Over.mk q) x
  have h4 : Tsd.gv (M := M) (N := N) (g.hom j) (Over.mk b') (Tsd.q M (Over.homMk (𝟙 _) (by simp [hb']) : (Over.map (f j)).obj (Over.mk b') ⟶ Over.mk q) x) =
      Tsd.q N ((Over.map (f j)).map v) (Tsd.q N w (Tsd.q N ((Over.map (f i)).map u) (Tsd.gv (M := M) (N := N) (g.hom i) (Over.mk b) x1))) :=
    (congrArg (Tsd.gv (M := M) (N := N) (g.hom j) (Over.mk b')) h3).trans ((Tsd.gv_nat (M := M) (N := N) (g.hom j) v _).trans (congrArg (Tsd.q N ((Over.map (f j)).map v))
      ((h0 _).symm.trans (congrArg (Tsd.q N w) (Tsd.gv_nat (M := M) (N := N) (g.hom i) u x1)))))
  refine Eq.trans ?_ (congrArg (Tsd.q N (Over.homMk (𝟙 _) (by simp [hb']) : Over.mk q ⟶ (Over.map (f j)).obj (Over.mk b'))) h4).symm
  exact ((Tsd.q_q _ _ _ _).trans ((Tsd.q_q _ _ _ _).trans ((Tsd.q_q _ _ _ _).trans (Tsd.q_eq _ (by
    change ((𝟙 Y ≫ 𝟙 Y) ≫ 𝟙 Y) ≫ 𝟙 Y = 𝟙 Y
    simp only [Category.id_comp]) _)))).symm

theorem Tsd.full {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{0}} {ι : Type 1} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (R : Sieve S) (hR : R ∈ J S)
    (cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : ι) (b : Y ⟶ X i), b ≫ f i = q) : ((Tsd.B J G).toDescentData f).Full := by
  refine ⟨fun {M N} g => ?_⟩
  change Tsd.T J G S at M N
  change Tsd.D0 f M ⟶ Tsd.D0 f N at g
  have h1 : ∀ (V : Over S) (x : Tsd.sc M V), ∃ y : Tsd.sc N V, ∀ (Y : C) (a : Y ⟶ V.left), R (a ≫ V.hom) → ∀ (i : ι) (b : Y ⟶ X i) (hb : b ≫ f i = a ≫ V.hom),
      Tsd.q N (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) y = Tsd.psi (M := M) (N := N) (g.hom i) b hb (Tsd.q M (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) x) := by
    intro V x
    choose i b hb using cov
    obtain ⟨y, hy, _⟩ := Tsd.glue N.o.1 V (R.pullback V.hom) (J.pullback_stable _ hR)
      (fun Y a ha => Tsd.psi (M := M) (N := N) (g.hom (i Y _ ha)) (b Y _ ha) (hb Y _ ha) (Tsd.q M (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) x)) (fun Y a ha Z c => by
        have h2 : (c ≫ b Y _ ha) ≫ f _ = (c ≫ a) ≫ V.hom := by rw [Category.assoc, hb Y _ ha, Category.assoc]
        refine (Tsd.psi_nat (M := M) (N := N) (g.hom (i Y _ ha)) (b Y _ ha) (c ≫ b Y _ ha) (hb Y _ ha) h2 c rfl (by simp) _).symm.trans ?_
        refine (Tsd.psi_ind g _ _ _ _ _ (hb Z _ (Sieve.downward_closed (R.pullback V.hom) ha c)) _).trans ?_
        refine congrArg (Tsd.psi (M := M) (N := N) (g.hom _) _ _) ?_
        exact (Tsd.q_q _ _ _ _).trans (Tsd.q_eq _ (by simp) _))
    exact ⟨y, fun Y a ha j b' hb' => (hy Y a ha).trans (Tsd.psi_ind g _ _ _ _ _ _ _)⟩
  choose y hy using h1
  have hs : ∀ (V : Over S) (z z' : Tsd.sc N V), (∀ (Y : C) (a : Y ⟶ V.left), R (a ≫ V.hom) → Tsd.q N (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) z = Tsd.q N (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) z') → z = z' :=
    fun V z z' hz => Tsd.sep N.o.1 V (R.pullback V.hom) (J.pullback_stable _ hR) z z' hz
  have hn : ∀ (V W : Over S) (k : W ⟶ V) (x : Tsd.sc M V), y W (Tsd.q M k x) = Tsd.q N k (y V x) := by
    intro V W k x
    refine hs W _ _ fun Y a ha => ?_
    obtain ⟨i, b, hb⟩ := cov Y _ ha
    have e1 : (a ≫ k.left) ≫ V.hom = a ≫ W.hom := by rw [Category.assoc, Over.w k]
    have hb1 : b ≫ f i = (a ≫ k.left) ≫ V.hom := hb.trans e1.symm
    let l : Over.mk (a ≫ W.hom) ⟶ Over.mk ((a ≫ k.left) ≫ V.hom) := Over.homMk (𝟙 _) (by simp)
    have h2 := hy V x Y (a ≫ k.left) (by rw [e1]; exact ha) i b hb1
    have h3 := congrArg (Tsd.q N l) h2
    have h4 := h3.trans (Tsd.psi_nat (M := M) (N := N) (g.hom i) b b hb1 hb (𝟙 _) (Category.id_comp _) (by simp) _).symm
    refine (hy W _ Y a ha i b hb).trans (Eq.trans ?_ (h4.symm.trans ?_))
    · refine congrArg (Tsd.psi (M := M) (N := N) (g.hom i) b hb) ?_
      rw [Tsd.q_q, Tsd.q_q]
      exact Tsd.q_eq _ (by simp) _
    · rw [Tsd.q_q, Tsd.q_q]
      exact Tsd.q_eq _ (by simp [l]) _
  have he : ∀ (V : Over S) (x : Tsd.sc M V) (c : G.obj (Opposite.op V.left)), y V (M.o.2.val V x c) = N.o.2.val V (y V x) c := by
    intro V x c
    refine hs V _ _ fun Y a ha => ?_
    obtain ⟨i, b, hb⟩ := cov Y _ ha
    refine (hy V _ Y a ha i b hb).trans ?_
    have h2 : Tsd.q M (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) (M.o.2.val V x c) = Tsd.ac M (Tsd.q M (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) x) (G.map a.op c) := Tsd.act_r M _ x c
    have h3 : Tsd.q N (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) (N.o.2.val V (y V x) c) = Tsd.ac N (Tsd.q N (Over.homMk a : Over.mk (a ≫ V.hom) ⟶ V) (y V x)) (G.map a.op c) := Tsd.act_r N _ _ c
    exact (congrArg (Tsd.psi (M := M) (N := N) (g.hom i) b hb) h2).trans ((Tsd.psi_act (M := M) (N := N) (g.hom i) b hb _ _).trans
      ((congrArg (fun z => Tsd.ac N z (G.map a.op c)) (hy V _ Y a ha i b hb)).symm.trans h3.symm))
  let φ : M ⟶ N := ⟨⟨{
    app := fun V => ↾(fun x => y V.unop x)
    naturality := fun V W k => ConcreteCategory.hom_ext _ _ fun x => hn V.unop W.unop k.unop x }⟩, he⟩
  refine ⟨φ, Pseudofunctor.DescentData.hom_ext fun i => ?_⟩
  change (Tsd.pull J G (f i)).map φ = (show (Tsd.pull J G (f i)).obj M ⟶ (Tsd.pull J G (f i)).obj N from g.hom i)
  apply Tsd.hext
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ConcreteCategory.hom_ext _ _ fun x => ?_))
  obtain ⟨Z⟩ := Z
  change y ((Over.map (f i)).obj Z) x = Tsd.gv (M := M) (N := N) (g.hom i) Z x
  refine hs _ _ _ fun Y a ha => ?_
  have hb : (a ≫ Z.hom) ≫ f i = a ≫ ((Over.map (f i)).obj Z).hom := by simp
  refine (hy _ _ Y a ha i (a ≫ Z.hom) hb).trans ?_
  let u : Over.mk (a ≫ Z.hom) ⟶ Z := Over.homMk a
  have h2 : Tsd.q M (Over.homMk (𝟙 _) (by simp) : (Over.map (f i)).obj (Over.mk (a ≫ Z.hom)) ⟶ Over.mk (a ≫ ((Over.map (f i)).obj Z).hom))
      (Tsd.q M (Over.homMk a : Over.mk (a ≫ ((Over.map (f i)).obj Z).hom) ⟶ (Over.map (f i)).obj Z) x) = Tsd.q M ((Over.map (f i)).map u) x := by
    exact (Tsd.q_q _ _ _ _).trans (Tsd.q_eq _ (by simp [u]) _)
  refine (congrArg (Tsd.q N (Over.homMk (𝟙 _) (by simp) : Over.mk (a ≫ ((Over.map (f i)).obj Z).hom) ⟶ (Over.map (f i)).obj (Over.mk (a ≫ Z.hom))))
    ((congrArg (Tsd.gv (M := M) (N := N) (g.hom i) (Over.mk (a ≫ Z.hom))) h2).trans (Tsd.gv_nat (M := M) (N := N) (g.hom i) u x))).trans ?_
  exact (Tsd.q_q _ _ _ _).trans (Tsd.q_eq _ (Category.id_comp a) _)

theorem Tsd.stack {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0}) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) :
    (Tsd.B J G).IsStack J := by
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  rw [Pseudofunctor.isStackFor_iff]
  have cov : ∀ (Y : C) (q : Y ⟶ S), R q → ∃ (i : R.arrows.category) (b : Y ⟶ i.obj.left), b ≫ i.obj.hom = q :=
    fun Y q hq => ⟨⟨Over.mk q, hq⟩, 𝟙 _, Category.id_comp _⟩
  have h1 := Tsd.ess (f := fun i : R.arrows.category => i.obj.hom) hG R hR cov
  have h2 := Tsd.faith (G := G) (f := fun i : R.arrows.category => i.obj.hom) R hR cov
  have h3 := Tsd.full (G := G) (f := fun i : R.arrows.category => i.obj.hom) R hR cov
  exact { }

end CategoryTheory

theorem Conjectures.LanglandsBridges.BridgeTorsorStackEffectiveDescent : (by
  classical
  exact
    ∀ (C : Type 1) [CategoryTheory.Category.{0} C] (J : CategoryTheory.GrothendieckTopology C)
      (G : CategoryTheory.Functor (Opposite C) GrpCat.{0}),
    CategoryTheory.Presheaf.IsSheaf J (G.comp (CategoryTheory.forget GrpCat.{0})) →
    let Sh := fun U : C => CategoryTheory.Sheaf (J.over U) (Type 0)
    let sec := fun (U : C) (P : Sh U) (V : CategoryTheory.Over U) => P.obj.obj (Opposite.op V)
    let act := fun (U : C) (P : Sh U) =>
      ∀ V : CategoryTheory.Over U, sec U P V → G.obj (Opposite.op V.left) → sec U P V
    let valid := fun (U : C) (P : Sh U) (a : act U P) =>
      (∀ V x, a V x 1 = x) ∧ (∀ V x g h, a V (a V x g) h = a V x (g*h)) ∧
      (∀ V x y, ∃! g, a V x g = y) ∧
      (∀ (V W : CategoryTheory.Over U) (f : Quiver.Hom V W) x g,
        P.obj.map f.op (a W x g) = a V (P.obj.map f.op x) (G.map f.left.op g)) ∧
      ∃ R : CategoryTheory.Sieve U, R ∈ J U ∧
        ∀ (V : C) (f : Quiver.Hom V U), R f → Nonempty (sec U P (CategoryTheory.Over.mk f))
    let Obj := fun U : C => (P : Sh U) × {a : act U P // valid U P a}
    let eqv := fun (U : C) (x y : Obj U) (f : Quiver.Hom x.1 y.1) =>
      ∀ V z g, f.hom.app (Opposite.op V) (x.2.val V z g) =
        y.2.val V (f.hom.app (Opposite.op V) z) g
    let ob := fun U : C => CategoryTheory.LocallyDiscrete.mk (Opposite.op U)
    ∃ (B : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (Opposite C))
        CategoryTheory.Cat.{1,1})
      (e : ∀ U, B.obj (ob U) ≃ Obj U)
      (F : ∀ U, CategoryTheory.Functor (B.obj (ob U)) (Sh U))
      (i : ∀ U x, CategoryTheory.Iso ((F U).obj x) (e U x).1),
      B.IsStack J ∧
      (∀ U (x y : B.obj (ob U)) (f : Quiver.Hom x y), CategoryTheory.IsIso f) ∧
      (∀ U (x y : B.obj (ob U)),
        let out := fun f : Quiver.Hom x y =>
          CategoryTheory.CategoryStruct.comp (i U x).inv
            (CategoryTheory.CategoryStruct.comp ((F U).map f) (i U y).hom)
        Function.Injective out ∧ ∀ h, h ∈ Set.range out ↔ eqv U (e U x) (e U y) h) ∧
      ∃ α : ∀ (U V : C) (f : Quiver.Hom V U),
        CategoryTheory.Iso ((B.map f.op.toLoc).toFunctor.comp (F V)) ((F U).comp (J.overMapPullback (Type 0) f)),
        (∀ (U V : C) (f : Quiver.Hom V U),
          let pull := (B.map f.op.toLoc).toFunctor
          ∀ x : B.obj (ob U),
          let h := CategoryTheory.CategoryStruct.comp (i V (pull.obj x)).inv
            (CategoryTheory.CategoryStruct.comp ((α U V f).hom.app x) ((J.overMapPullback (Type 0) f).map (i U x).hom))
          ∀ (W : CategoryTheory.Over V) z g,
            h.hom.app (Opposite.op W) ((e V (pull.obj x)).2.val W z g) =
              (e U x).2.val ((CategoryTheory.Over.map f).obj W) (h.hom.app (Opposite.op W) z) g) ∧
        (∀ (U : C) (x : B.obj (ob U)),
          CategoryTheory.CategoryStruct.comp ((α U U (CategoryTheory.CategoryStruct.id U)).hom.app x)
            ((J.overMapPullbackId (Type 0) U).hom.app ((F U).obj x)) =
          (F U).map ((B.mapId (ob U)).hom.toNatTrans.app x)) ∧
        ∀ (U V W : C) (f : Quiver.Hom V U) (g : Quiver.Hom W V) (x : B.obj (ob U)),
          (α U W (CategoryTheory.CategoryStruct.comp g f)).hom.app x =
            CategoryTheory.CategoryStruct.comp
              ((F W).map ((B.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x))
              (CategoryTheory.CategoryStruct.comp
                ((α V W g).hom.app ((B.map f.op.toLoc).toFunctor.obj x))
                (CategoryTheory.CategoryStruct.comp
                  ((J.overMapPullback (Type 0) g).map ((α U V f).hom.app x))
                  ((J.overMapPullbackComp (Type 0) g f).hom.app ((F U).obj x))))) := by
  classical
  intro C _ J G hG Sh sec act valid Obj eqv ob
  refine ⟨CategoryTheory.Tsd.B J G, fun U => ⟨fun x => x.o, fun o => ⟨o⟩, fun _ => rfl, fun _ => rfl⟩,
    fun U => CategoryTheory.Tsd.fg J G U, fun U x => CategoryTheory.Iso.refl _, CategoryTheory.Tsd.stack J G hG,
    fun U x y f => CategoryTheory.Tsd.isIso f, fun U x y => ?_, fun U V f => CategoryTheory.Iso.refl _, ?_, ?_, ?_⟩
  · have h1 : ∀ f : Quiver.Hom x y, CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.refl ((CategoryTheory.Tsd.fg J G U).obj x)).inv
        (CategoryTheory.CategoryStruct.comp ((CategoryTheory.Tsd.fg J G U).map f) (CategoryTheory.Iso.refl ((CategoryTheory.Tsd.fg J G U).obj y)).hom) = CategoryTheory.Tsd.Hm.f f := fun f =>
      (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _)
    refine ⟨fun f g h => ?_, fun h => ⟨?_, fun hh => ⟨⟨h, hh⟩, h1 _⟩⟩⟩
    · exact CategoryTheory.Tsd.Hm.ext ((h1 f).symm.trans (h.trans (h1 g)))
    · rintro ⟨f, rfl⟩
      intro V z g
      have h2 := CategoryTheory.Tsd.Hm.e f V z g
      rw [← h1 f] at h2
      exact h2
  · intro U V f pull x h W z g
    rfl
  · intro U x
    exact CategoryTheory.Category.id_comp _
  · intro U V W f g x
    have h := (J.overMapPullbackComp (Type 0) g f).inv_hom_id_app x.o.1
    refine h.symm.trans ?_
    refine congrArg (CategoryTheory.CategoryStruct.comp ((J.overMapPullbackComp (Type 0) g f).inv.app x.o.1)) ?_
    refine Eq.trans ?_ (CategoryTheory.Category.id_comp _).symm
    refine Eq.trans ?_ (congrArg (fun k => CategoryTheory.CategoryStruct.comp k ((J.overMapPullbackComp (Type 0) g f).hom.app x.o.1))
      ((J.overMapPullback (Type 0) g).map_id _).symm)
    exact (CategoryTheory.Category.id_comp _).symm
