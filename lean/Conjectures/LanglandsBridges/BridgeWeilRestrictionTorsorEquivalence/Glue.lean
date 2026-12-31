import Mathlib

open CategoryTheory Opposite
namespace WRT

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {P Q R : Cᵒᵖ ⥤ Type}

def Local (J : GrothendieckTopology C) (R : Cᵒᵖ ⥤ Type) :=
  ∀ T : C, ∃ S : Sieve T, S ∈ J T ∧ ∀ (W : C) (f : W ⟶ T), S f → Nonempty (R.obj (op W))

theorem local_ext (hQ : Presheaf.IsSheaf J Q) (hR : Local J R)
    {T : Cᵒᵖ} {y z : Q.obj T}
    (h : ∀ (W : Cᵒᵖ) (f : T ⟶ W) (_ : R.obj W), Q.map f y = Q.map f z) : y = z := by
  obtain ⟨S,hS,hs⟩ := hR T.unop
  apply (((isSheaf_iff_isSheaf_of_type J Q).mp hQ).isSeparated S hS).ext
  exact fun W f hf => h (op W) f.op (hs W f hf).some

variable (φ : ∀ T, R.obj T → P.obj T → Q.obj T)
    (hi : ∀ T r r' p, φ T r p = φ T r' p)
    (hn : ∀ T W (f : T ⟶ W) r p,
      Q.map f (φ T r p) = φ W (R.map f r) (P.map f p))

include hi hn in
private theorem gluePoint (hQ : Presheaf.IsSheaf J Q) (hR : Local J R)
    (T : Cᵒᵖ) (p : P.obj T) :
    ∃ y : Q.obj T, ∀ W (f : T ⟶ W) r, Q.map f y = φ W r (P.map f p) := by
  classical
  obtain ⟨S,hS,hs⟩ := hR T.unop
  let α : Presieve.FamilyOfElements Q S.arrows :=
    fun W f hf => φ (op W) (hs W f hf).some (P.map f.op p)
  have hc : α.Compatible := by
    intro W₁ W₂ A g₁ g₂ f₁ f₂ h₁ h₂ e
    dsimp [α]
    rw [hn,hn,← Functor.map_comp_apply,← Functor.map_comp_apply,← op_comp,← op_comp,e]
    exact hi _ _ _ _
  have hsheaf := (isSheaf_iff_isSheaf_of_type J Q).mp hQ
  have H := hsheaf S hS
  refine ⟨H.amalgamate α hc, fun W f r => ?_⟩
  apply (hsheaf.isSeparated _ (J.pullback_stable f.unop hS)).ext
  intro V g hg
  rw [← Functor.map_comp_apply,show f ≫ g.op = (g ≫ f.unop).op from rfl,
    H.valid_glue hc _ hg,hn,← Functor.map_comp_apply]
  exact hi _ _ _ _

include hi hn in
theorem glue (hQ : Presheaf.IsSheaf J Q) (hR : Local J R) :
    ∃ g : P ⟶ Q, ∀ T r p, g.app T p = φ T r p := by
  classical
  choose y hy using gluePoint φ hi hn hQ hR
  let g : P ⟶ Q := {
    app T := TypeCat.ofHom (y T)
    naturality T W f := by
      ext p
      change y W (P.map f p) = Q.map f (y T p)
      apply local_ext hQ hR
      intro Z v r
      rw [hy _ _ _ v r,← Functor.map_comp_apply,← Functor.map_comp_apply,hy _ _ _ _ r] }
  refine ⟨g,fun T r p => ?_⟩
  change y T p = _
  simpa using hy T p T (𝟙 T) r

end WRT

open CategoryTheory Opposite
namespace WRT

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Cᵒᵖ ⥤ GrpCat.{0}} {P Q R : Cᵒᵖ ⥤ Type}

abbrev Act (G : Cᵒᵖ ⥤ GrpCat.{0}) (P : Cᵒᵖ ⥤ Type) :=
  ∀ T, P.obj T → G.obj T → P.obj T

def Tor (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{0})
    (P : Cᵒᵖ ⥤ Type) (a : Act G P) :=
  Presheaf.IsSheaf J P ∧
  (∀ T x, a T x 1 = x) ∧ (∀ T x g h, a T (a T x g) h = a T x (g*h)) ∧
  (∀ T x y, ∃! g, a T x g = y) ∧
  (∀ (T W : Cᵒᵖ) (f : T ⟶ W) x g, P.map f (a T x g) = a W (P.map f x) (G.map f g)) ∧
  Local J P

def Eqt (a : Act G P) (b : Act G Q) (f : P ⟶ Q) :=
  ∀ T x g, f.app T (a T x g) = b T (f.app T x) g

variable {a : Act G P} {b : Act G Q} (ha : Tor J G P a) (hb : Tor J G Q b)
    (u : R ⟶ P) (v : R ⟶ Q)
    (hab : ∀ T r r', ∃ g : G.obj T,
      a T (u.app T r) g = u.app T r' ∧ b T (v.app T r) g = v.app T r')

noncomputable def transport (ha : Tor J G P a) (b : Act G Q)
    (u : R ⟶ P) (v : R ⟶ Q) (T : Cᵒᵖ) (r : R.obj T) (p : P.obj T) : Q.obj T :=
  b T (v.app T r) (ha.2.2.2.1 T (u.app T r) p).exists.choose

theorem transport_act (T : Cᵒᵖ) (r : R.obj T) (g : G.obj T) :
    transport ha b u v T r (a T (u.app T r) g) = b T (v.app T r) g := by
  let h := ha.2.2.2.1 T (u.app T r) (a T (u.app T r) g)
  exact congrArg (b T (v.app T r)) (h.unique h.exists.choose_spec rfl)

include hb hab in
theorem transport_eq (T : Cᵒᵖ) (r r' : R.obj T) (p : P.obj T) :
    transport ha b u v T r p = transport ha b u v T r' p := by
  obtain ⟨h,rfl,_⟩ := ha.2.2.2.1 T (u.app T r') p
  obtain ⟨g,hg,hg'⟩ := hab T r r'
  rw [transport_act, ← hg, ← hg', ha.2.2.1, transport_act, hb.2.2.1]

include hb in
theorem transport_nat (T W : Cᵒᵖ) (f : T ⟶ W) (r : R.obj T) (p : P.obj T) :
    Q.map f (transport ha b u v T r p) =
      transport ha b u v W (R.map f r) (P.map f p) := by
  obtain ⟨g,rfl,_⟩ := ha.2.2.2.1 T (u.app T r) p
  rw [transport_act, ha.2.2.2.2.1, hb.2.2.2.2.1, ← NatTrans.naturality_apply u,
    ← NatTrans.naturality_apply v, transport_act]

include ha hb hab in
theorem extend_map (hR : Local J R) :
    ∃! g : P ⟶ Q, Eqt a b g ∧ ∀ T r, g.app T (u.app T r) = v.app T r := by
  obtain ⟨g,hg⟩ := glue (transport ha b u v) (transport_eq ha hb u v hab)
    (transport_nat ha hb u v) hb.1 hR
  have hgu (T : Cᵒᵖ) (r : R.obj T) : g.app T (u.app T r) = v.app T r := by
    rw [hg T r]
    simpa only [ha.2.1,hb.2.1] using transport_act ha (b := b) u v T r 1
  refine ⟨g, ⟨?_,hgu⟩, ?_⟩
  · intro T p l
    apply local_ext hb.1 hR
    intro W f r
    rw [← NatTrans.naturality_apply g, ha.2.2.2.2.1, hb.2.2.2.2.1,
      ← NatTrans.naturality_apply g, hg W r, hg W r]
    obtain ⟨h,e,_⟩ := ha.2.2.2.1 W (u.app W r) (P.map f p)
    rw [← e,ha.2.2.1,transport_act,transport_act,hb.2.2.1]
  · rintro g' ⟨he,hu⟩
    ext T p
    change g'.app T p = g.app T p
    apply local_ext hb.1 hR
    intro W f r
    rw [← NatTrans.naturality_apply g', ← NatTrans.naturality_apply g, hg W r]
    obtain ⟨h,e,_⟩ := ha.2.2.2.1 W (u.app W r) (P.map f p)
    rw [← e,he,hu,transport_act]

end WRT

open CategoryTheory Opposite AlgebraicGeometry
namespace WRT
noncomputable section

abbrev Site (X : Scheme.{0}) := (Over X)ᵒᵖ
abbrev Ps (X : Scheme.{0}) := Site X ⥤ Type
abbrev Gr (X : Scheme.{0}) := Site X ⥤ GrpCat.{0}
abbrev J (X : Scheme.{0}) := Scheme.fpqcTopology.over X

variable {X Y : Scheme.{0}} (u : Y ⟶ X)
abbrev F := (Over.pullback u).op
abbrev M := (Over.map u).op
abbrev eta (T : Site Y) : (F u).obj ((M u).obj T) ⟶ T :=
  ((Over.mapPullbackAdj u).unit.app T.unop).op
abbrev delta (T : Site X) : T ⟶ (M u).obj ((F u).obj T) :=
  ((Over.mapPullbackAdj u).counit.app T.unop).op

theorem eta_nat (T W : Site Y) (f : T ⟶ W) :
    (F u).map ((M u).map f) ≫ eta u W = eta u T ≫ f :=
  congrArg Quiver.Hom.op ((Over.mapPullbackAdj u).unit.naturality f.unop).symm

theorem triangle (T : Site X) :
    (F u).map (delta u T) ≫ eta u ((F u).obj T) = 𝟙 _ :=
  congrArg Quiver.Hom.op ((Over.mapPullbackAdj u).right_triangle_components T.unop)

def cut (P : Ps Y) : M u ⋙ F u ⋙ P ⟶ P where
  app T := P.map (eta u T)
  naturality T W f := by
    change P.map ((F u).map ((M u).map f)) ≫ P.map (eta u W) = P.map (eta u T) ≫ P.map f
    rw [← Functor.map_comp,← Functor.map_comp,eta_nat]

theorem localMap (R : Ps X) (hr : Local (J X) R) : Local (J Y) (M u ⋙ R) := by
  intro T
  obtain ⟨S,hS,h⟩ := hr ((Over.map u).obj T)
  exact ⟨S.functorPullback (Over.map u), (Over.map u).cover_lift (J Y) (J X) hS,
    fun W f hf => h _ ((Over.map u).map f) hf⟩

theorem groupSheaf (G : Gr Y) (hG : Presheaf.IsSheaf (J Y) (G ⋙ forget GrpCat.{0})) :
    Presheaf.IsSheaf (J X) ((F u ⋙ G) ⋙ forget GrpCat.{0}) :=
  (Over.pullback u).op_comp_isSheaf_of_isSheaf (J X) (J Y) _ hG

variable {G : Gr Y} {P Q : Ps Y} {a : Act G P} {b : Act G Q}

abbrev down (a : Act G P) : Act (F u ⋙ G) (F u ⋙ P) := fun T => a ((F u).obj T)

theorem pushTor (ha : Tor (J Y) G P a) (hR : Local (J X) (F u ⋙ P)) :
    Tor (J X) (F u ⋙ G) (F u ⋙ P) (down u a) := by
  exact ⟨(Over.pullback u).op_comp_isSheaf_of_isSheaf (J X) (J Y) _ ha.1,
    fun T => ha.2.1 _, fun T => ha.2.2.1 _, fun T => ha.2.2.2.1 _,
    fun T W f => ha.2.2.2.2.1 _ _ ((F u).map f), hR⟩

theorem full (ha : Tor (J Y) G P a) (hb : Tor (J Y) G Q b)
    (hR : Local (J X) (F u ⋙ P))
    (f : F u ⋙ P ⟶ F u ⋙ Q) (he : Eqt (down u a) (down u b) f) :
    ∃! g : P ⟶ Q, Eqt a b g ∧ ∀ T, g.app ((F u).obj T) = f.app T := by
  let j : M u ⋙ F u ⋙ P ⟶ Q := Functor.whiskerLeft (M u) f ≫ cut u Q
  have hab (T : Site Y) (r r' : (M u ⋙ F u ⋙ P).obj T) :
      ∃ g : G.obj T, a T ((cut u P).app T r) g = (cut u P).app T r' ∧
        b T (j.app T r) g = j.app T r' := by
    obtain ⟨g,hg,_⟩ := ha.2.2.2.1 ((F u).obj ((M u).obj T)) r r'
    refine ⟨G.map (eta u T) g, ?_, ?_⟩
    · exact (ha.2.2.2.2.1 _ _ (eta u T) r g).symm.trans (congrArg (P.map (eta u T)) hg)
    · have h := he ((M u).obj T) r g
      exact (hb.2.2.2.2.1 _ _ (eta u T) (f.app _ r) g).symm.trans
        (congrArg (Q.map (eta u T)) (h.symm.trans (congrArg (f.app _) hg)))
  obtain ⟨g,⟨hg,hu⟩,uniq⟩ :=
    extend_map ha hb (cut u P) j hab (localMap u _ hR)
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · intro T
    ext p
    have h := hu ((F u).obj T) (P.map ((F u).map (delta u T)) p)
    change g.app _ (P.map (eta u _) (P.map ((F u).map (delta u T)) p)) =
      Q.map (eta u _) (f.app _ (P.map ((F u).map (delta u T)) p)) at h
    have e : f.app _ (P.map ((F u).map (delta u T)) p) =
        Q.map ((F u).map (delta u T)) (f.app _ p) := NatTrans.naturality_apply f _ p
    rw [e,← Functor.map_comp_apply, ← Functor.map_comp_apply, triangle] at h
    simpa using h
  · rintro g' ⟨he',h'⟩
    refine uniq g' ⟨he',fun T r => ?_⟩
    change g'.app T (P.map (eta u T) r) = Q.map (eta u T) (f.app ((M u).obj T) r)
    rw [NatTrans.naturality_apply,h']

end
end WRT
