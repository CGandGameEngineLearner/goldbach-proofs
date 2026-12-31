import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Elem

open CategoryTheory Opposite
namespace WRT
noncomputable section

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G H : Cᵒᵖ ⥤ GrpCat.{0}} {P : Cᵒᵖ ⥤ Type} {a : Act H P} {e : H ⟶ G}
    {T : C} {S : Sieve T}
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (hS : S ∈ J T)
    (q : ∀ (V : C) (f : V ⟶ T), S f → Elem a e (op V))
    (hq : ∀ (V W : C) (f : V ⟶ T) (g : W ⟶ V) (hf : S f),
      q W (g ≫ f) (S.downward_closed hf g) = res g.op (q V f hf))

private theorem qeq {V : C} {f g : V ⟶ T} {hf : S f} {hg : S g} (h : f = g) :
    q V f hf = q V g hg := by subst g; rfl

include hG hS hq in
private theorem localScalar (V : Cᵒᵖ) (f : op T ⟶ V) (s : P.obj V) :
    ∃ y : G.obj V, ∀ (W : C) (g : W ⟶ V.unop) (hg : S (g ≫ f.unop)),
      G.map g.op y = (q W _ hg).ev (op W) (𝟙 _) (P.map g.op s) := by
  let A := G ⋙ forget GrpCat.{0}
  let α : Presieve.FamilyOfElements A (S.pullback f.unop).arrows :=
    fun W g hg => (q W _ hg).ev (op W) (𝟙 _) (P.map g.op s)
  have hc : α.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible α).mpr
    intro W Z g h hg
    change (q Z ((h ≫ g) ≫ f.unop) _).ev _ (𝟙 _) (P.map (h ≫ g).op s) =
      G.map h.op ((q W _ hg).ev _ (𝟙 _) (P.map g.op s))
    erw [qeq q (Category.assoc h g f.unop) (hf := (S.pullback f.unop).downward_closed hg h) (hg := S.downward_closed hg h), hq W Z _ h hg,
      (q W _ hg).nat, op_comp,Functor.map_comp_apply,Category.id_comp]
    simp only [res,Category.comp_id]
  have H := (isSheaf_iff_isSheaf_of_type J A).mp hG _ (J.pullback_stable f.unop hS)
  exact ⟨H.amalgamate α hc, fun W g hg => H.valid_glue hc g hg⟩

include hG hS hq in
theorem elemGlue
    (hact : ∀ (U V : Cᵒᵖ) (g : U ⟶ V) s l,
      P.map g (a U s l) = a V (P.map g s) (H.map g l)) :
    ∃! z : Elem a e (op T), ∀ V (f : V ⟶ T) (hf : S f), res f.op z = q V f hf := by
  classical
  choose y hy using localScalar hG hS q hq
  have hsep := ((isSheaf_iff_isSheaf_of_type J (G ⋙ forget GrpCat.{0})).mp hG).isSeparated
  let z : Elem a e (op T) := {
    ev := y
    nat := by
      intro V W f g s
      apply (hsep _ (J.pullback_stable (f ≫ g).unop hS)).ext
      intro U h hh
      change G.map h.op (G.map g (y V f s)) = G.map h.op (y W (f ≫ g) (P.map g s))
      have hh' : S ((h ≫ g.unop) ≫ f.unop) := by rw [Category.assoc]; exact hh
      rw [← Functor.map_comp_apply,show g ≫ h.op = (h ≫ g.unop).op from rfl,
        hy V f s U _ hh',hy W _ _ _ h hh,
        qeq q (Category.assoc h g.unop f.unop) (hg := hh),op_comp,Functor.map_comp_apply]
      rfl
    tr := by
      intro V f s l
      apply (hsep _ (J.pullback_stable f.unop hS)).ext
      intro W g hg
      change G.map g.op (y V f (a V s l)) = G.map g.op ((e.app V l)⁻¹ * y V f s)
      rw [map_mul,map_inv,hy V f _ W g hg,hy V f s W g hg,← NatTrans.naturality_apply e]
      rw [hact, (q W _ hg).tr] }
  refine ⟨z,fun V f hf => ?_,fun w hw => ?_⟩
  · apply elem_ext
    intro W g s
    have hg : S (g.unop ≫ f) := S.downward_closed hf g.unop
    have hg' : S (𝟙 W.unop ≫ (f.op ≫ g).unop) := by rw [Category.id_comp]; exact hg
    have h := hy W (f.op ≫ g) s W.unop (𝟙 _) hg'
    erw [qeq q (Category.id_comp _) (hf := hg') (hg := hg),hq] at h
    simpa [res,z] using h
  · apply elem_ext
    intro V f s
    apply (hsep _ (J.pullback_stable f.unop hS)).ext
    intro W g hg
    change G.map g.op (w.ev V f s) = G.map g.op (y V f s)
    rw [w.nat,hy V f s W g hg,← hw W _ hg]
    simp [res]

end
end WRT

open CategoryTheory Opposite
namespace WRT
noncomputable section

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G H : Cᵒᵖ ⥤ GrpCat.{0}} {P : Cᵒᵖ ⥤ Type} {a : Act H P} {e : H ⟶ G}

private theorem sheafTransfer (ha : Tor J H P a)
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0}))
    (Q : Cᵒᵖ ⥤ Type) (E : ∀ T, Elem a e T ≃ Q.obj T)
    (hn : ∀ T W (f : T ⟶ W) q, (E W).symm (Q.map f q) = res f ((E T).symm q)) :
    Presheaf.IsSheaf J Q := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS α hα
  let q := fun V (f : V ⟶ T) (hf : S f) => (E _).symm (α f hf)
  have hq (V W) (f : V ⟶ T) (g : W ⟶ V) (hf : S f) :
      q W (g ≫ f) (S.downward_closed hf g) = res g.op (q V f hf) := by
    dsimp [q]
    rw [hα.to_sieveCompatible f g hf,hn]
  obtain ⟨z,hz,hu⟩ := elemGlue hG hS q hq ha.2.2.2.2.1
  refine ⟨E _ z,fun V f hf => ?_,fun y hy => ?_⟩
  · apply (E _).symm.injective
    rw [hn,Equiv.symm_apply_apply]
    exact hz V f hf
  · apply (E _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hu
    intro V f hf
    rw [← hn,hy f hf]

private theorem assocAux (ha : Tor J H P a)
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (e : H ⟶ G)
    (Q : Cᵒᵖ ⥤ Type) (E : ∀ T, Elem a e T ≃ Q.obj T)
    (hn : ∀ T W (f : T ⟶ W) q, (E W).symm (Q.map f q) = res f ((E T).symm q)) :
    ∃ (b : Act G Q) (i : P ⟶ Q), Tor J G Q b ∧
      ∀ T p h, i.app T (a T p h) = b T (i.app T p) (e.app T h) := by
  let b : Act G Q := fun T q g => E T (mulE ((E T).symm q) g)
  let i : P ⟶ Q := {
    app T := TypeCat.ofHom (fun p => E T (seed ha e T p))
    naturality T W f := by
      ext p
      change E W (seed ha e W (P.map f p)) = Q.map f (E T (seed ha e T p))
      apply (E W).symm.injective
      rw [hn,Equiv.symm_apply_apply,Equiv.symm_apply_apply,seed_nat] }
  refine ⟨b,i,⟨sheafTransfer ha hG Q E hn,?_,?_,?_,?_,?_⟩,?_⟩
  · intro T q
    apply (E T).symm.injective
    dsimp [b]
    rw [Equiv.symm_apply_apply]
    apply elem_ext
    simp [mulE]
  · intro T q g h
    dsimp [b]
    rw [Equiv.symm_apply_apply]
    apply congrArg (E T)
    apply elem_ext
    simp [mulE,mul_assoc]
  · intro T x y
    obtain ⟨g,hg,hu⟩ := elemTrans ha hG ((E T).symm x) ((E T).symm y)
    exact ⟨g,(E T).apply_eq_iff_eq_symm_apply.mpr hg,
      fun h hh => hu h ((E T).apply_eq_iff_eq_symm_apply.mp hh)⟩
  · intro T W f q g
    apply (E W).symm.injective
    dsimp [b]
    rw [hn,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hn]
    apply elem_ext
    intro Z l s
    simp [res,mulE,Functor.map_comp_apply]
  · intro T
    obtain ⟨S,hS,h⟩ := ha.2.2.2.2.2 T
    exact ⟨S,hS,fun V f hf => ⟨i.app (op V) (h V f hf).some⟩⟩
  · intro T p h
    change E T (seed ha e T (a T p h)) =
      E T (mulE ((E T).symm (E T (seed ha e T p))) (e.app T h))
    rw [Equiv.symm_apply_apply,seed_act]

theorem associated (ha : Tor J H P a)
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (e : H ⟶ G) :
    ∃ (Q : Cᵒᵖ ⥤ Type) (b : Act G Q) (i : P ⟶ Q), Tor J G Q b ∧
      ∀ T p h, i.app T (a T p h) = b T (i.app T p) (e.app T h) := by
  classical
  letI : ∀ T, Small.{0} (Elem a e T) := elemSmall ha hG e
  let E := fun T => equivShrink.{0} (Elem a e T)
  let Q : Cᵒᵖ ⥤ Type := {
    obj T := Shrink.{0} (Elem a e T)
    map {T W} f := TypeCat.ofHom (fun q => E W (res f ((E T).symm q)))
    map_id T := by
      apply ConcreteCategory.hom_ext
      intro q
      change E T (res (𝟙 T) ((E T).symm q)) = q
      rw [res_id,Equiv.apply_symm_apply]
    map_comp {T V W} f g := by
      apply ConcreteCategory.hom_ext
      intro q
      change E W (res (f ≫ g) ((E T).symm q)) =
        E W (res g ((E V).symm (E V (res f ((E T).symm q)))))
      rw [res_comp,Equiv.symm_apply_apply] }
  exact ⟨Q,assocAux ha hG e Q E (fun _ _ _ _ => Equiv.symm_apply_apply _ _)⟩

end
end WRT

open CategoryTheory Opposite AlgebraicGeometry
namespace WRT
noncomputable section

theorem equivIso {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {H : Cᵒᵖ ⥤ GrpCat.{0}} {P Q : Cᵒᵖ ⥤ Type} {a : Act H P} {b : Act H Q}
    (ha : Tor J H P a) (hb : Tor J H Q b)
    (i : P ⟶ Q) (hi : Eqt a b i) : IsIso i := by
  let P' : Sheaf J (Type 0) := ⟨P,ha.1⟩
  let Q' : Sheaf J (Type 0) := ⟨Q,hb.1⟩
  let f : P' ⟶ Q' := ⟨i⟩
  have inj (T : Cᵒᵖ) : Function.Injective (i.app T) := by
    intro x y h
    obtain ⟨g,e,_⟩ := ha.2.2.2.1 T x y
    have hg : g = 1 := (hb.2.2.2.1 T (i.app T x) (i.app T x)).unique
      (by rw [← hi,e,h]) (hb.2.1 _ _)
    rwa [hg,ha.2.1] at e
  have sur : Sheaf.IsLocallySurjective f := by
    constructor
    intro T s
    obtain ⟨S,hS,hs⟩ := ha.2.2.2.2.2 T
    refine J.superset_covering ?_ hS
    intro V g hg
    let x := (hs V g hg).some
    obtain ⟨h,hh,_⟩ := hb.2.2.2.1 (op V) (i.app _ x) (Q.map g.op s)
    exact ⟨a _ x h, (hi _ x h).trans hh⟩
  have hf : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).mp
    ⟨(Sheaf.isLocallyInjective_iff_injective f).mpr inj, sur⟩
  exact (sheafToPresheaf J (Type 0)).map_isIso f

variable {X Y : Scheme.{0}} (u : Y ⟶ X) {G : Gr Y}

def cutGroup (G : Gr Y) : M u ⋙ F u ⋙ G ⟶ G where
  app T := G.map (eta u T)
  naturality T W f := by
    change G.map ((F u).map ((M u).map f)) ≫ G.map (eta u W) = G.map (eta u T) ≫ G.map f
    rw [← Functor.map_comp,← Functor.map_comp,eta_nat]

theorem delta_nat (T W : Site X) (f : T ⟶ W) :
    f ≫ delta u W = delta u T ≫ (M u).map ((F u).map f) :=
  congrArg Quiver.Hom.op ((Over.mapPullbackAdj u).counit.naturality f.unop).symm

abbrev up {P : Ps X} (a : Act (F u ⋙ G) P) :
    Act (M u ⋙ F u ⋙ G) (M u ⋙ P) := fun T => a ((M u).obj T)

theorem liftTor {P : Ps X} {a : Act (F u ⋙ G) P} (ha : Tor (J X) (F u ⋙ G) P a) :
    Tor (J Y) (M u ⋙ F u ⋙ G) (M u ⋙ P) (up u a) := by
  exact ⟨(Over.map u).op_comp_isSheaf_of_isSheaf (J Y) (J X) _ ha.1,
    fun T => ha.2.1 _, fun T => ha.2.2.1 _, fun T => ha.2.2.2.1 _,
    fun T W f => ha.2.2.2.2.1 _ _ ((M u).map f),localMap u P ha.2.2.2.2.2⟩

def liftMapToRestricted {P : Ps X} {Q : Ps Y} (i : M u ⋙ P ⟶ Q) : P ⟶ F u ⋙ Q where
  app T := P.map (delta u T) ≫ i.app ((F u).obj T)
  naturality T W f := by
    change P.map f ≫ _ ≫ _ = (_ ≫ _) ≫ Q.map ((F u).map f)
    rw [Category.assoc,← i.naturality]
    change _ = P.map (delta u T) ≫ P.map ((M u).map ((F u).map f)) ≫ _
    rw [← Category.assoc,← Category.assoc,← Functor.map_comp,← Functor.map_comp,delta_nat]

theorem essential (hG : Presheaf.IsSheaf (J Y) (G ⋙ forget GrpCat.{0}))
    (P : Ps X) (a : Act (F u ⋙ G) P) (ha : Tor (J X) (F u ⋙ G) P a) :
    ∃ (Q : Ps Y) (b : Act G Q) (e : P ≅ F u ⋙ Q),
      Tor (J Y) G Q b ∧ Eqt a (down u b) e.hom := by
  obtain ⟨Q,b,i,hb,hi⟩ := associated (liftTor u ha) hG (cutGroup u G)
  let j := liftMapToRestricted u i
  have he : Eqt a (down u b) j := by
    intro T p h
    change i.app _ (P.map (delta u T) (a T p h)) =
      b ((F u).obj T) (i.app _ (P.map (delta u T) p)) h
    rw [ha.2.2.2.2.1]
    refine (hi _ _ _).trans ?_
    change b _ _ (G.map (eta u _) (G.map ((F u).map (delta u T)) h)) = _
    rw [← Functor.map_comp_apply,triangle,Functor.map_id_apply]
  have hl : Local (J X) (F u ⋙ Q) := by
    intro T
    obtain ⟨S,hS,h⟩ := ha.2.2.2.2.2 T
    exact ⟨S,hS,fun W f hf => ⟨j.app _ (h W f hf).some⟩⟩
  have hj : IsIso j := equivIso ha (pushTor u hb hl) j he
  exact ⟨Q,b,asIso j,hb,he⟩

end
end WRT

open CategoryTheory Opposite AlgebraicGeometry
namespace WRT
noncomputable section
variable {X Y : Scheme.{0}} (u : Y ⟶ X) (G : Gr Y)

theorem shapiro (hG : Presheaf.IsSheaf (J Y) (G ⋙ forget GrpCat.{0}))
    (hl : ∀ (P : Ps Y) (a : Act G P), Tor (J Y) G P a → Local (J X) (F u ⋙ P)) :
    Presheaf.IsSheaf (J X) ((F u ⋙ G) ⋙ forget GrpCat.{0}) ∧
    (∀ (P : Ps Y) (a : Act G P), Tor (J Y) G P a →
      Tor (J X) (F u ⋙ G) (F u ⋙ P) (down u a)) ∧
    (∀ (P Q : Ps Y) (a : Act G P) (b : Act G Q), Tor (J Y) G P a → Tor (J Y) G Q b →
      ∀ f : F u ⋙ P ⟶ F u ⋙ Q, Eqt (down u a) (down u b) f →
        ∃! g : P ⟶ Q, Eqt a b g ∧ ∀ T, g.app ((F u).obj T) = f.app T) ∧
    ∀ (P : Ps X) (a : Act (F u ⋙ G) P), Tor (J X) (F u ⋙ G) P a →
      ∃ (Q : Ps Y) (b : Act G Q) (e : P ≅ F u ⋙ Q),
        Tor (J Y) G Q b ∧ Eqt a (down u b) e.hom :=
  ⟨groupSheaf u G hG,fun P a ha => pushTor u ha (hl P a ha),
    fun P Q a b ha hb => full u ha hb (hl P a ha),essential u hG⟩

end
end WRT
