import Mathlib

namespace CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

theorem stk_mc {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (e : f ≫ g = h) (x : F.obj a) :
    (F.mapComp' f g h e).hom.toNatTrans.app x =
      (eqToHom (congrArg F.map e.symm)).toNatTrans.app x ≫ (F.mapComp f g).hom.toNatTrans.app x ∧
    (F.mapComp' f g h e).inv.toNatTrans.app x =
      (F.mapComp f g).inv.toNatTrans.app x ≫ (eqToHom (congrArg F.map e)).toNatTrans.app x := by
  subst e
  simp [mapComp'_eq_mapComp]

theorem stk_phMap {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {S X Y : C} (f : X ⟶ S) (g : Y ⟶ X) (q : Y ⟶ S)
    (h : g ≫ f = q) {M N : F.obj (.mk (Opposite.op S))} (s : M ⟶ N) :
    pullHom (F := F) ((F.map f.op.toLoc).toFunctor.map s) g q q h h =
      (F.map q.op.toLoc).toFunctor.map s := by
  exact F.mapComp'_naturality_2 _ _ _ _ s

theorem stk_ih {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (e : f ≫ g = h) (x : F.obj a) :
    (∀ {t} (r : _ ⟶ t), (F.mapComp' f g h e).inv.toNatTrans.app x ≫
      (F.mapComp' f g h e).hom.toNatTrans.app x ≫ r = r) ∧
    (∀ {t} (r : _ ⟶ t), (F.mapComp' f g h e).hom.toNatTrans.app x ≫
      (F.mapComp' f g h e).inv.toNatTrans.app x ≫ r = r) ∧
    (F.mapComp' f g h e).hom.toNatTrans.app x ≫ (F.mapComp' f g h e).inv.toNatTrans.app x = 𝟙 _ := by
  have h1 : (F.mapComp' f g h e).hom.toNatTrans.app x ≫
      (F.mapComp' f g h e).inv.toNatTrans.app x = 𝟙 _ := by simp [← Cat.Hom₂.comp_app]
  have h2 : (F.mapComp' f g h e).inv.toNatTrans.app x ≫
      (F.mapComp' f g h e).hom.toNatTrans.app x = 𝟙 _ := by simp [← Cat.Hom₂.comp_app]
  exact ⟨fun r => (Category.assoc _ _ _).symm.trans ((congrArg (fun u => u ≫ r) h2).trans (Category.id_comp r)),
    fun r => (Category.assoc _ _ _).symm.trans ((congrArg (fun u => u ≫ r) h1).trans (Category.id_comp r)), h1⟩

theorem stk_phComp {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {S X Y : C} (f : X ⟶ S) (g : Y ⟶ X) (q : Y ⟶ S)
    (h : g ≫ f = q) {M N P : F.obj (.mk (Opposite.op S))}
    (s : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N)
    (t : (F.map f.op.toLoc).toFunctor.obj N ⟶ (F.map f.op.toLoc).toFunctor.obj P) :
    pullHom (F := F) (s ≫ t) g q q h h = pullHom (F := F) s g q q h h ≫ pullHom (F := F) t g q q h h := by
  simp only [pullHom, Functor.map_comp, Category.assoc]
  rw [(stk_ih F _ _ _ _ _).1]

theorem stk_phId {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {S X Y : C} (f : X ⟶ S) (g : Y ⟶ X) (q : Y ⟶ S)
    (h : g ≫ f = q) (M : F.obj (.mk (Opposite.op S))) :
    pullHom (F := F) (𝟙 ((F.map f.op.toLoc).toFunctor.obj M)) g q q h h = 𝟙 _ := by
  simp [pullHom, ← Cat.Hom₂.comp_app]

theorem stk_phCongr {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {S X Y : C} (f : X ⟶ S) (g g' : Y ⟶ X)
    (q : Y ⟶ S) (h : g ≫ f = q) (h' : g' ≫ f = q) (e : g = g') {M N : F.obj (.mk (Opposite.op S))}
    (s : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N) :
    pullHom (F := F) s g q q h h = pullHom (F := F) s g' q q h' h' := by
  subst e; rfl

def stkFam {C : Type 1} (U V : C) : Bool → C
  | true => U
  | false => V

def stkArr {C : Type 1} [Category.{0} C] {X U V : C} (i : U ⟶ X) (j : V ⟶ X) :
    ∀ c, stkFam U V c ⟶ X
  | true => i
  | false => j

def stkObj {A : Type 1} (x z : A) : Bool → A
  | true => x
  | false => z

theorem stk_mono {C : Type 1} [Category.{0} C] {X U V : C} (i : U ⟶ X) (j : V ⟶ X)
    [Mono i] [Mono j] {Y : C} (c : Bool) (f g : Y ⟶ stkFam U V c)
    (h : f ≫ stkArr i j c = g ≫ stkArr i j c) : f = g := by
  cases c
  · exact (cancel_mono j).1 h
  · exact (cancel_mono i).1 h

/-- Uniqueness and existence of glued morphisms. -/
theorem stk_glueHom {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) [F.IsStack J]
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V) [Mono i] [Mono j]
    (hp : IsPullback a b i j) (hc : Sieve.ofArrows _ (stkArr i j) ∈ J X)
    (hq : b ≫ j = a ≫ i)
    (M N : F.obj (.mk (Opposite.op X)))
    (φ : (F.map i.op.toLoc).toFunctor.obj M ⟶ (F.map i.op.toLoc).toFunctor.obj N)
    (ψ : (F.map j.op.toLoc).toFunctor.obj M ⟶ (F.map j.op.toLoc).toFunctor.obj N)
    (h : pullHom (F := F) φ a (a ≫ i) (a ≫ i) rfl rfl = pullHom (F := F) ψ b (a ≫ i) (a ≫ i) hq hq) :
    ∃! s : M ⟶ N, (F.map i.op.toLoc).toFunctor.map s = φ ∧ (F.map j.op.toLoc).toFunctor.map s = ψ := by
  have hE := F.isEquivalence_toDescentData (stkArr i j) hc
  have key : ∀ {Y : C} (q : Y ⟶ X) (f₁ : Y ⟶ U) (f₂ : Y ⟶ V) (h₁ : f₁ ≫ i = q) (h₂ : f₂ ≫ j = q),
      pullHom (F := F) φ f₁ q q h₁ h₁ = pullHom (F := F) ψ f₂ q q h₂ h₂ := by
    intro Y q f₁ f₂ h₁ h₂
    have e₁ := hp.lift_fst f₁ f₂ (h₁.trans h₂.symm)
    have e₂ := hp.lift_snd f₁ f₂ (h₁.trans h₂.symm)
    have hl : hp.lift f₁ f₂ (h₁.trans h₂.symm) ≫ a ≫ i = q := by
      rw [← Category.assoc, e₁, h₁]
    have t₁ := pullHom_pullHom (F := F) φ a (a ≫ i) (a ≫ i) (hp.lift f₁ f₂ (h₁.trans h₂.symm)) q q
      rfl rfl hl hl
    have t₂ := pullHom_pullHom (F := F) ψ b (a ≫ i) (a ≫ i) (hp.lift f₁ f₂ (h₁.trans h₂.symm)) q q
      hq hq hl hl
    rw [stk_phCongr F i _ _ q h₁ (by rw [e₁, h₁]) e₁.symm, stk_phCongr F j _ _ q h₂ (by rw [e₂, h₂]) e₂.symm,
      ← t₁, ← t₂, h]
  let hh : ∀ c, (F.map (stkArr i j c).op.toLoc).toFunctor.obj M ⟶
      (F.map (stkArr i j c).op.toLoc).toFunctor.obj N := fun c => match c with
    | true => φ
    | false => ψ
  have hco : ∀ {Y : C} (q : Y ⟶ X) (c d : Bool) (f₁ : Y ⟶ stkFam U V c) (f₂ : Y ⟶ stkFam U V d)
      (h₁ : f₁ ≫ stkArr i j c = q) (h₂ : f₂ ≫ stkArr i j d = q),
      pullHom (F := F) (hh c) f₁ q q h₁ h₁ = pullHom (F := F) (hh d) f₂ q q h₂ h₂ := by
    intro Y q c d f₁ f₂ h₁ h₂
    rcases c with _ | _ <;> rcases d with _ | _
    · exact stk_phCongr F _ _ _ q h₁ h₂ (stk_mono i j false _ _ (h₁.trans h₂.symm)) _
    · exact (key q f₂ f₁ h₂ h₁).symm
    · exact key q f₁ f₂ h₁ h₂
    · exact stk_phCongr F _ _ _ q h₁ h₂ (stk_mono i j true _ _ (h₁.trans h₂.symm)) _
  let g : (F.toDescentData (stkArr i j)).obj M ⟶ (F.toDescentData (stkArr i j)).obj N :=
    { hom := hh
      comm := fun Y q c d f₁ f₂ h₁ h₂ => by
        change (F.map f₁.op.toLoc).toFunctor.map (hh c) ≫ _ ≫ _ =
          (_ ≫ _) ≫ (F.map f₂.op.toLoc).toFunctor.map (hh d)
        rw [map_eq_pullHom (F := F) (hh c) f₁ q q h₁ h₁, map_eq_pullHom (F := F) (hh d) f₂ q q h₂ h₂,
          hco q c d f₁ f₂ h₁ h₂]
        simp only [Category.assoc]
        rw [(stk_ih F _ _ _ _ _).2.1, (stk_ih F _ _ _ _ _).2.1] }
  refine ⟨(F.toDescentData (stkArr i j)).preimage g, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg (fun t => DescentData.Hom.hom t true) ((F.toDescentData (stkArr i j)).map_preimage g)
  · exact congrArg (fun t => DescentData.Hom.hom t false) ((F.toDescentData (stkArr i j)).map_preimage g)
  · rintro s ⟨h₁, h₂⟩
    apply (F.toDescentData (stkArr i j)).map_injective
    rw [(F.toDescentData (stkArr i j)).map_preimage g]
    apply DescentData.hom_ext
    intro c
    cases c
    · exact h₂
    · exact h₁

theorem stk_mc0 {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    (F.mapComp' f g (f ≫ g) rfl).hom.toNatTrans.app x = (F.mapComp f g).hom.toNatTrans.app x ∧
    (F.mapComp' f g (f ≫ g) rfl).inv.toNatTrans.app x = (F.mapComp f g).inv.toNatTrans.app x := by
  simp [mapComp'_eq_mapComp]

theorem stk_lift {C : Type 1} [Category.{0} C] {X U V W : C} {i : U ⟶ X} {j : V ⟶ X} {a : W ⟶ U}
    {b : W ⟶ V} (hp : IsPullback a b i j) {Y : C} (q : Y ⟶ X) (f₁ : Y ⟶ U) (f₂ : Y ⟶ V)
    (h₁ : f₁ ≫ i = q) (h₂ : f₂ ≫ j = q) : hp.lift f₁ f₂ (h₁.trans h₂.symm) ≫ a ≫ i = q := by
  rw [← Category.assoc, hp.lift_fst, h₁]

noncomputable def stk_mid {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} {i : U ⟶ X} {j : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V}
    (hp : IsPullback a b i j) {M N : F.obj (.mk (Opposite.op X))}
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj M ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj N)
    {Y : C} (q : Y ⟶ X) (f₁ : Y ⟶ U) (f₂ : Y ⟶ V) (h₁ : f₁ ≫ i = q) (h₂ : f₂ ≫ j = q) :
    (F.map q.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N :=
  pullHom (F := F) m (hp.lift f₁ f₂ (h₁.trans h₂.symm)) q q
    (stk_lift hp q f₁ f₂ h₁ h₂) (stk_lift hp q f₁ f₂ h₁ h₂)

theorem stk_mid_pull {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} {i : U ⟶ X} {j : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V}
    (hp : IsPullback a b i j) {M N : F.obj (.mk (Opposite.op X))}
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj M ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj N)
    {Y Y' : C} (g : Y' ⟶ Y) (q : Y ⟶ X) (q' : Y' ⟶ X) (hq : g ≫ q = q')
    (f₁ : Y ⟶ U) (f₂ : Y ⟶ V) (h₁ : f₁ ≫ i = q) (h₂ : f₂ ≫ j = q)
    (h₁' : (g ≫ f₁) ≫ i = q') (h₂' : (g ≫ f₂) ≫ j = q') :
    pullHom (F := F) (stk_mid F hp m q f₁ f₂ h₁ h₂) g q' q' hq hq =
      stk_mid F hp m q' (g ≫ f₁) (g ≫ f₂) h₁' h₂' := by
  have hl := stk_lift hp q f₁ f₂ h₁ h₂
  refine (pullHom_pullHom (F := F) m _ q q g q' q' hl hl hq hq).trans ?_
  refine stk_phCongr F _ _ _ q' _ _ (hp.hom_ext ?_ ?_) _
  · rw [Category.assoc, hp.lift_fst, hp.lift_fst]
  · rw [Category.assoc, hp.lift_snd, hp.lift_snd]

theorem stk_mid_comp {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} {i : U ⟶ X} {j : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V}
    (hp : IsPullback a b i j) {M N : F.obj (.mk (Opposite.op X))}
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj M ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj N)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj N ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj M)
    (hm : m ≫ m' = 𝟙 _)
    {Y : C} (q : Y ⟶ X) (f₁ : Y ⟶ U) (f₂ : Y ⟶ V) (h₁ : f₁ ≫ i = q) (h₂ : f₂ ≫ j = q) :
    stk_mid F hp m q f₁ f₂ h₁ h₂ ≫ stk_mid F hp m' q f₁ f₂ h₁ h₂ = 𝟙 _ := by
  refine (stk_phComp F _ _ q _ m m').symm.trans ?_
  rw [hm]
  exact stk_phId F _ _ _ _ _

noncomputable def stk_th {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V)
    (hp : IsPullback a b i j) (x z : F.obj (.mk (Opposite.op X)))
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj x ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj z)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj z ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj x)
    {Y : C} (q : Y ⟶ X) : ∀ (c d : Bool) (f₁ : Y ⟶ stkFam U V c) (f₂ : Y ⟶ stkFam U V d)
      (_ : f₁ ≫ stkArr i j c = q) (_ : f₂ ≫ stkArr i j d = q),
      (F.map q.op.toLoc).toFunctor.obj (stkObj x z c) ⟶ (F.map q.op.toLoc).toFunctor.obj (stkObj x z d)
  | true, true, _, _, _, _ => 𝟙 _
  | false, false, _, _, _, _ => 𝟙 _
  | true, false, f₁, f₂, h₁, h₂ => stk_mid F hp m q f₁ f₂ h₁ h₂
  | false, true, f₁, f₂, h₁, h₂ => stk_mid F hp m' q f₂ f₁ h₂ h₁

theorem stk_th_pull {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V)
    (hp : IsPullback a b i j) (x z : F.obj (.mk (Opposite.op X)))
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj x ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj z)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj z ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj x)
    {Y Y' : C} (g : Y' ⟶ Y) (q : Y ⟶ X) (q' : Y' ⟶ X) (hq : g ≫ q = q')
    (c d : Bool) (f₁ : Y ⟶ stkFam U V c) (f₂ : Y ⟶ stkFam U V d)
    (h₁ : f₁ ≫ stkArr i j c = q) (h₂ : f₂ ≫ stkArr i j d = q)
    (g₁ : Y' ⟶ stkFam U V c) (g₂ : Y' ⟶ stkFam U V d) (e₁ : g ≫ f₁ = g₁) (e₂ : g ≫ f₂ = g₂)
    (h₁' : g₁ ≫ stkArr i j c = q') (h₂' : g₂ ≫ stkArr i j d = q') :
    pullHom (F := F) (stk_th F i j a b hp x z m m' q c d f₁ f₂ h₁ h₂) g q' q' hq hq =
      stk_th F i j a b hp x z m m' q' c d g₁ g₂ h₁' h₂' := by
  subst e₁ e₂
  rcases c with _ | _ <;> rcases d with _ | _
  · exact stk_phId F _ _ _ hq _
  · exact stk_mid_pull F hp m' g q q' hq f₂ f₁ h₂ h₁ h₂' h₁'
  · exact stk_mid_pull F hp m g q q' hq f₁ f₂ h₁ h₂ h₁' h₂'
  · exact stk_phId F _ _ _ hq _

theorem stk_th_comp {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V) [Mono i] [Mono j]
    (hp : IsPullback a b i j) (x z : F.obj (.mk (Opposite.op X)))
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj x ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj z)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj z ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj x)
    (hm : m ≫ m' = 𝟙 _) (hm' : m' ≫ m = 𝟙 _)
    {Y : C} (q : Y ⟶ X)
    (c d e : Bool) (f₁ : Y ⟶ stkFam U V c) (f₂ : Y ⟶ stkFam U V d) (f₃ : Y ⟶ stkFam U V e)
    (h₁ : f₁ ≫ stkArr i j c = q) (h₂ : f₂ ≫ stkArr i j d = q) (h₃ : f₃ ≫ stkArr i j e = q) :
    stk_th F i j a b hp x z m m' q c d f₁ f₂ h₁ h₂ ≫ stk_th F i j a b hp x z m m' q d e f₂ f₃ h₂ h₃ =
      stk_th F i j a b hp x z m m' q c e f₁ f₃ h₁ h₃ := by
  rcases c with _ | _ <;> rcases d with _ | _ <;> rcases e with _ | _
  · exact Category.id_comp _
  · obtain rfl := stk_mono i j false f₁ f₂ (h₁.trans h₂.symm)
    exact Category.id_comp _
  · obtain rfl := stk_mono i j false f₁ f₃ (h₁.trans h₃.symm)
    exact stk_mid_comp F hp m' m hm' q f₂ f₁ h₂ h₁
  · obtain rfl := stk_mono i j true f₂ f₃ (h₂.trans h₃.symm)
    exact Category.comp_id _
  · obtain rfl := stk_mono i j false f₂ f₃ (h₂.trans h₃.symm)
    exact Category.comp_id _
  · obtain rfl := stk_mono i j true f₁ f₃ (h₁.trans h₃.symm)
    exact stk_mid_comp F hp m m' hm q f₁ f₂ h₁ h₂
  · obtain rfl := stk_mono i j true f₁ f₂ (h₁.trans h₂.symm)
    exact Category.id_comp _
  · exact Category.id_comp _

theorem stk_th_self {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V)
    (hp : IsPullback a b i j) (x z : F.obj (.mk (Opposite.op X))) (m m')
    {Y : C} (q : Y ⟶ X) (c : Bool) (f₁ f₂ : Y ⟶ stkFam U V c) (h₁) (h₂) :
    stk_th F i j a b hp x z m m' q c c f₁ f₂ h₁ h₂ = 𝟙 _ := by
  cases c <;> rfl

noncomputable def stk_D {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1})
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V) [Mono i] [Mono j]
    (hp : IsPullback a b i j) (x z : F.obj (.mk (Opposite.op X)))
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj x ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj z)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj z ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj x)
    (hm : m ≫ m' = 𝟙 _) (hm' : m' ≫ m = 𝟙 _) : F.DescentData (stkArr i j) where
  obj c := (F.map (stkArr i j c).op.toLoc).toFunctor.obj (stkObj x z c)
  hom Y q c d f₁ f₂ h₁ h₂ :=
    (F.mapComp' (stkArr i j c).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app _ ≫
      stk_th F i j a b hp x z m m' q c d f₁ f₂ h₁ h₂ ≫
      (F.mapComp' (stkArr i j d).op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app _
  pullHom_hom Y' Y g q q' hq c d f₁ f₂ h₁ h₂ g₁ g₂ e₁ e₂ := by
    rw [← stk_th_pull F i j a b hp x z m m' g q q' hq c d f₁ f₂ h₁ h₂ g₁ g₂ e₁ e₂
      (by rw [← e₁, Category.assoc, h₁, hq]) (by rw [← e₂, Category.assoc, h₂, hq])]
    simp only [pullHom, Functor.map_comp, Category.assoc,
      F.mapComp'₀₁₃_inv_app (stkArr i j c).op.toLoc f₁.op.toLoc g.op.toLoc q.op.toLoc
        g₁.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind),
      F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app (stkArr i j d).op.toLoc f₂.op.toLoc g.op.toLoc
        q.op.toLoc g₂.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind)]
    rw [(stk_ih F _ _ _ _ _).1]
  hom_self Y q c g h := by
    rw [stk_th_self, Category.id_comp]
    simp [← Cat.Hom₂.comp_app]
  hom_comp Y q c d e f₁ f₂ f₃ h₁ h₂ h₃ := by
    rw [← stk_th_comp F i j a b hp x z m m' hm hm' q c d e f₁ f₂ f₃ h₁ h₂ h₃]
    simp only [Category.assoc]
    rw [(stk_ih F _ _ _ _ _).2.1]

theorem stk_glueObj {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1}) [F.IsStack J]
    {X U V W : C} (i : U ⟶ X) (j : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V) [Mono i] [Mono j]
    (hp : IsPullback a b i j) (hc : Sieve.ofArrows _ (stkArr i j) ∈ J X)
    (hq : b ≫ j = a ≫ i) (x z : F.obj (.mk (Opposite.op X)))
    (m : (F.map (a ≫ i).op.toLoc).toFunctor.obj x ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj z)
    (m' : (F.map (a ≫ i).op.toLoc).toFunctor.obj z ⟶ (F.map (a ≫ i).op.toLoc).toFunctor.obj x)
    (hm : m ≫ m' = 𝟙 _) (hm' : m' ≫ m = 𝟙 _) :
    ∃ (y : F.obj (.mk (Opposite.op X)))
      (p : (F.map i.op.toLoc).toFunctor.obj x ⟶ (F.map i.op.toLoc).toFunctor.obj y)
      (r : (F.map j.op.toLoc).toFunctor.obj y ⟶ (F.map j.op.toLoc).toFunctor.obj z),
      pullHom (F := F) p a (a ≫ i) (a ≫ i) rfl rfl ≫ pullHom (F := F) r b (a ≫ i) (a ≫ i) hq hq = m := by
  have hE := F.isEquivalence_toDescentData (stkArr i j) hc
  let D := stk_D F i j a b hp x z m m' hm hm'
  let y := (F.toDescentData (stkArr i j)).objPreimage D
  let e : (F.toDescentData (stkArr i j)).obj y ≅ D := (F.toDescentData (stkArr i j)).objObjPreimageIso D
  let p : (F.map i.op.toLoc).toFunctor.obj x ⟶ (F.map i.op.toLoc).toFunctor.obj y := e.inv.hom true
  let p' : (F.map i.op.toLoc).toFunctor.obj y ⟶ (F.map i.op.toLoc).toFunctor.obj x := e.hom.hom true
  let r : (F.map j.op.toLoc).toFunctor.obj y ⟶ (F.map j.op.toLoc).toFunctor.obj z := e.hom.hom false
  have hpp : p ≫ p' = 𝟙 _ := congrArg (fun t => DescentData.Hom.hom t true) e.inv_hom_id
  refine ⟨y, p, r, ?_⟩
  have h : (F.map a.op.toLoc).toFunctor.map p' ≫
      (F.mapComp' i.op.toLoc a.op.toLoc (a ≫ i).op.toLoc (by grind)).inv.toNatTrans.app x ≫
      pullHom (F := F) m (hp.lift a b hq.symm) (a ≫ i) (a ≫ i)
        (by rw [← Category.assoc, hp.lift_fst]) (by rw [← Category.assoc, hp.lift_fst]) ≫
      (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ i).op.toLoc (by grind)).hom.toNatTrans.app z =
      ((F.mapComp' i.op.toLoc a.op.toLoc (a ≫ i).op.toLoc (by grind)).inv.toNatTrans.app y ≫
      (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ i).op.toLoc (by grind)).hom.toNatTrans.app y) ≫
      (F.map b.op.toLoc).toFunctor.map r :=
    e.hom.comm (a ≫ i) (i₁ := true) (i₂ := false) a b rfl hq
  have hl : pullHom (F := F) m (hp.lift a b hq.symm) (a ≫ i) (a ≫ i)
      (by rw [← Category.assoc, hp.lift_fst]) (by rw [← Category.assoc, hp.lift_fst]) = m := by
    refine (stk_phCongr F _ _ (𝟙 W) _ _ (by simp) (hp.hom_ext (by simp) (by simp)) m).trans ?_
    exact pullHom_id (F := F) m
  rw [hl, map_eq_pullHom (F := F) p' a (a ≫ i) (a ≫ i) rfl rfl,
    map_eq_pullHom (F := F) r b (a ≫ i) (a ≫ i) hq hq] at h
  have h2 : pullHom (F := F) p' a (a ≫ i) (a ≫ i) rfl rfl ≫ m =
      pullHom (F := F) r b (a ≫ i) (a ≫ i) hq hq := by
    have h3 := congrArg (fun t => (F.mapComp' i.op.toLoc a.op.toLoc (a ≫ i).op.toLoc (by grind)).hom.toNatTrans.app y ≫ t ≫
      (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ i).op.toLoc (by grind)).inv.toNatTrans.app z) h
    simp only [Category.assoc] at h3
    rw [(stk_ih F _ _ _ _ _).2.1, (stk_ih F _ _ _ _ _).2.1, (stk_ih F _ _ _ _ _).2.1,
      (stk_ih F _ _ _ _ _).2.1, (stk_ih F _ _ _ _ _).2.2,
      Category.comp_id, Category.comp_id] at h3
    exact h3
  rw [← h2, ← Category.assoc, ← stk_phComp, hpp, stk_phId, Category.id_comp]

theorem stk_main : (by
  classical
  exact
    ∀ (C : Type 1) [CategoryTheory.Category.{0} C] (J : CategoryTheory.GrothendieckTopology C)
      (B : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (Opposite C))
        CategoryTheory.Cat.{1,1}), B.IsStack J →
    let ob := fun X : C => B.obj (CategoryTheory.LocallyDiscrete.mk (Opposite.op X))
    (∀ X (x y : ob X) (g : Quiver.Hom x y), CategoryTheory.IsIso g) →
    ∀ (X U V W : C) (i : Quiver.Hom U X) (j : Quiver.Hom V X)
      (a : Quiver.Hom W U) (b : Quiver.Hom W V),
    CategoryTheory.Mono i → CategoryTheory.Mono j →
    CategoryTheory.IsPullback a b i j →
    (∀ R : CategoryTheory.Sieve X, R i → R j → R ∈ J X) →
    let I := (B.map i.op.toLoc).toFunctor
    let K := (B.map j.op.toLoc).toFunctor
    let P := (B.map a.op.toLoc).toFunctor
    let Q := (B.map b.op.toLoc).toFunctor
    let L := (B.map (CategoryTheory.CategoryStruct.comp a i).op.toLoc).toFunctor
    ∃ h : CategoryTheory.CategoryStruct.comp i.op.toLoc a.op.toLoc =
           CategoryTheory.CategoryStruct.comp j.op.toLoc b.op.toLoc,
    let A := (B.mapComp i.op.toLoc a.op.toLoc).hom.toNatTrans
    let A' := (B.mapComp i.op.toLoc a.op.toLoc).inv.toNatTrans
    let D := (CategoryTheory.eqToHom (congrArg B.map h)).toNatTrans
    let D' := (CategoryTheory.eqToHom (congrArg B.map h.symm)).toNatTrans
    let E := (B.mapComp j.op.toLoc b.op.toLoc).hom.toNatTrans
    let E' := (B.mapComp j.op.toLoc b.op.toLoc).inv.toNatTrans
    let first := fun (x y : ob X) (p : Quiver.Hom (I.obj x) (I.obj y)) =>
      CategoryTheory.CategoryStruct.comp (A.app x)
        (CategoryTheory.CategoryStruct.comp (P.map p) (A'.app y))
    let last := fun (y z : ob X) (q : Quiver.Hom (K.obj y) (K.obj z)) =>
      CategoryTheory.CategoryStruct.comp (D.app y)
        (CategoryTheory.CategoryStruct.comp (E.app y)
          (CategoryTheory.CategoryStruct.comp (Q.map q)
            (CategoryTheory.CategoryStruct.comp (E'.app z) (D'.app z))))
    let chain := fun (x y z : ob X) (p : Quiver.Hom (I.obj x) (I.obj y))
      (q : Quiver.Hom (K.obj y) (K.obj z)) =>
        CategoryTheory.CategoryStruct.comp (first x y p) (last y z q)
    (∀ (x z : ob X) (m : Quiver.Hom (L.obj x) (L.obj z)),
      ∃ (y : ob X) (p : Quiver.Hom (I.obj x) (I.obj y)) (q : Quiver.Hom (K.obj y) (K.obj z)),
        chain x y z p q = m) ∧
    ∀ (x y z x' y' z' : ob X)
      (p : Quiver.Hom (I.obj x) (I.obj y)) (q : Quiver.Hom (K.obj y) (K.obj z))
      (p' : Quiver.Hom (I.obj x') (I.obj y')) (q' : Quiver.Hom (K.obj y') (K.obj z'))
      (r : Quiver.Hom x x') (t : Quiver.Hom z z'),
      CategoryTheory.CategoryStruct.comp (chain x y z p q) (L.map t) =
        CategoryTheory.CategoryStruct.comp (L.map r) (chain x' y' z' p' q') →
      ∃! s : Quiver.Hom y y',
        CategoryTheory.CategoryStruct.comp p (I.map s) = CategoryTheory.CategoryStruct.comp (I.map r) p' ∧
        CategoryTheory.CategoryStruct.comp q (K.map t) = CategoryTheory.CategoryStruct.comp (K.map s) q') := by
  intro C _ J B hB ob hiso X U V W i j a b hi hj hp hR I K P Q L
  have hq : b ≫ j = a ≫ i := hp.w.symm
  have h : i.op.toLoc ≫ a.op.toLoc = j.op.toLoc ≫ b.op.toLoc :=
    congrArg (fun t : W ⟶ X => t.op.toLoc) hp.w
  refine ⟨h, ?_⟩
  intro A A' D D' E E' first last chain
  have hc : CategoryTheory.Sieve.ofArrows _
      (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stkArr i j) ∈ J X :=
    hR _ (CategoryTheory.Sieve.ofArrows_mk _ _ true) (CategoryTheory.Sieve.ofArrows_mk _ _ false)
  have hf : ∀ (x y : ob X) (p : I.obj x ⟶ I.obj y), first x y p =
      CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := B) p a (a ≫ i) (a ≫ i) rfl rfl := by
    intro x y p
    have h1 := (stk_mc0 B i.op.toLoc a.op.toLoc x).1
    have h2 := (stk_mc0 B i.op.toLoc a.op.toLoc y).2
    exact (congrArg₂ (fun u v => u ≫ P.map p ≫ v) h1 h2).symm
  have hl : ∀ (y z : ob X) (q : K.obj y ⟶ K.obj z), last y z q =
      CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := B) q b (a ≫ i) (a ≫ i) hq hq := by
    intro y z q
    have h1 := (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_mc B j.op.toLoc b.op.toLoc
      (a ≫ i).op.toLoc h.symm y).1
    have h2 := (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_mc B j.op.toLoc b.op.toLoc
      (a ≫ i).op.toLoc h.symm z).2
    unfold CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    rw [h1, h2]
    simp only [CategoryTheory.Category.assoc]
    rfl
  constructor
  · intro x z m
    have := hiso W (L.obj x) (L.obj z) m
    obtain ⟨y, p, r, hpr⟩ := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_glueObj J B i j a b
      hp hc hq x z m (CategoryTheory.inv m) (CategoryTheory.IsIso.hom_inv_id m)
      (CategoryTheory.IsIso.inv_hom_id m)
    refine ⟨y, p, r, ?_⟩
    change first x y p ≫ last y z r = m
    rw [hf, hl]
    exact hpr
  · intro x y z x' y' z' p q p' q' r t hcomm
    have ip := hiso U _ _ p
    have iq := hiso V _ _ q'
    change (first x y p ≫ last y z q) ≫ L.map t = L.map r ≫ first x' y' p' ≫ last y' z' q' at hcomm
    rw [hf, hf, hl, hl] at hcomm
    obtain ⟨s, ⟨hs1, hs2⟩, hsu⟩ := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_glueHom J B i j
      a b hp hc hq y y' (CategoryTheory.inv p ≫ I.map r ≫ p') (q ≫ K.map t ≫ CategoryTheory.inv q') (by
        have e1 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phComp B i a (a ≫ i) rfl
          p (CategoryTheory.inv p ≫ I.map r ≫ p')
        have e2 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phComp B j b (a ≫ i) hq
          (q ≫ K.map t ≫ CategoryTheory.inv q') q'
        have e3 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phComp B i a (a ≫ i) rfl
          (I.map r) p'
        have e4 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phComp B j b (a ≫ i) hq
          q (K.map t)
        have e5 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phMap B i a (a ≫ i) rfl r
        have e6 := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_phMap B j b (a ≫ i) hq t
        rw [CategoryTheory.IsIso.hom_inv_id_assoc] at e1
        rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
          CategoryTheory.IsIso.inv_hom_id, CategoryTheory.Category.comp_id] at e2
        have j1 := hiso W _ _ (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := B) p a
          (a ≫ i) (a ≫ i) rfl rfl)
        have j2 := hiso W _ _ (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := B) q' b
          (a ≫ i) (a ≫ i) hq hq)
        refine (CategoryTheory.cancel_epi (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := B) p a (a ≫ i) (a ≫ i) rfl rfl)).1 ?_
        refine (CategoryTheory.cancel_mono (CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := B) q' b (a ≫ i) (a ≫ i) hq hq)).1 ?_
        rw [← e1, CategoryTheory.Category.assoc, ← e2]
        refine (congrArg (fun u => u ≫ _) (e3.trans (congrArg (fun u => u ≫ _) e5))).trans ?_
        refine Eq.trans ?_ (congrArg (fun u => _ ≫ u) (e4.trans (congrArg (fun u => _ ≫ u) e6))).symm
        rw [CategoryTheory.Category.assoc]
        refine hcomm.symm.trans ?_
        exact CategoryTheory.Category.assoc _ _ _)
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change p ≫ I.map s = I.map r ≫ p'
      rw [show I.map s = _ from hs1, CategoryTheory.IsIso.hom_inv_id_assoc]
    · change q ≫ K.map t = K.map s ≫ q'
      rw [show K.map s = _ from hs2]
      simp
    · rintro s' ⟨h1, h2⟩
      refine hsu s' ⟨?_, ?_⟩
      · change I.map s' = _
        rw [← show p ≫ I.map s' = I.map r ≫ p' from h1, CategoryTheory.IsIso.inv_hom_id_assoc]
      · change K.map s' = _
        have h3 : q ≫ K.map t = K.map s' ≫ q' := h2
        rw [← CategoryTheory.Category.assoc, h3]
        simp

end CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat


theorem Conjectures.LanglandsBridges.BridgeDisjointHeckeFactorization : (by
  classical
  exact
    ∀ (C : Type 1) [CategoryTheory.Category.{0} C] (J : CategoryTheory.GrothendieckTopology C)
      (B : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (Opposite C))
        CategoryTheory.Cat.{1,1}), B.IsStack J →
    let ob := fun X : C => B.obj (CategoryTheory.LocallyDiscrete.mk (Opposite.op X))
    (∀ X (x y : ob X) (g : Quiver.Hom x y), CategoryTheory.IsIso g) →
    ∀ (X U V W : C) (i : Quiver.Hom U X) (j : Quiver.Hom V X)
      (a : Quiver.Hom W U) (b : Quiver.Hom W V),
    CategoryTheory.Mono i → CategoryTheory.Mono j →
    CategoryTheory.IsPullback a b i j →
    (∀ R : CategoryTheory.Sieve X, R i → R j → R ∈ J X) →
    let I := (B.map i.op.toLoc).toFunctor
    let K := (B.map j.op.toLoc).toFunctor
    let P := (B.map a.op.toLoc).toFunctor
    let Q := (B.map b.op.toLoc).toFunctor
    let L := (B.map (CategoryTheory.CategoryStruct.comp a i).op.toLoc).toFunctor
    ∃ h : CategoryTheory.CategoryStruct.comp i.op.toLoc a.op.toLoc =
           CategoryTheory.CategoryStruct.comp j.op.toLoc b.op.toLoc,
    let A := (B.mapComp i.op.toLoc a.op.toLoc).hom.toNatTrans
    let A' := (B.mapComp i.op.toLoc a.op.toLoc).inv.toNatTrans
    let D := (CategoryTheory.eqToHom (congrArg B.map h)).toNatTrans
    let D' := (CategoryTheory.eqToHom (congrArg B.map h.symm)).toNatTrans
    let E := (B.mapComp j.op.toLoc b.op.toLoc).hom.toNatTrans
    let E' := (B.mapComp j.op.toLoc b.op.toLoc).inv.toNatTrans
    let first := fun (x y : ob X) (p : Quiver.Hom (I.obj x) (I.obj y)) =>
      CategoryTheory.CategoryStruct.comp (A.app x)
        (CategoryTheory.CategoryStruct.comp (P.map p) (A'.app y))
    let last := fun (y z : ob X) (q : Quiver.Hom (K.obj y) (K.obj z)) =>
      CategoryTheory.CategoryStruct.comp (D.app y)
        (CategoryTheory.CategoryStruct.comp (E.app y)
          (CategoryTheory.CategoryStruct.comp (Q.map q)
            (CategoryTheory.CategoryStruct.comp (E'.app z) (D'.app z))))
    let chain := fun (x y z : ob X) (p : Quiver.Hom (I.obj x) (I.obj y))
      (q : Quiver.Hom (K.obj y) (K.obj z)) =>
        CategoryTheory.CategoryStruct.comp (first x y p) (last y z q)
    (∀ (x z : ob X) (m : Quiver.Hom (L.obj x) (L.obj z)),
      ∃ (y : ob X) (p : Quiver.Hom (I.obj x) (I.obj y)) (q : Quiver.Hom (K.obj y) (K.obj z)),
        chain x y z p q = m) ∧
    ∀ (x y z x' y' z' : ob X)
      (p : Quiver.Hom (I.obj x) (I.obj y)) (q : Quiver.Hom (K.obj y) (K.obj z))
      (p' : Quiver.Hom (I.obj x') (I.obj y')) (q' : Quiver.Hom (K.obj y') (K.obj z'))
      (r : Quiver.Hom x x') (t : Quiver.Hom z z'),
      CategoryTheory.CategoryStruct.comp (chain x y z p q) (L.map t) =
        CategoryTheory.CategoryStruct.comp (L.map r) (chain x' y' z' p' q') →
      ∃! s : Quiver.Hom y y',
        CategoryTheory.CategoryStruct.comp p (I.map s) = CategoryTheory.CategoryStruct.comp (I.map r) p' ∧
        CategoryTheory.CategoryStruct.comp q (K.map t) = CategoryTheory.CategoryStruct.comp (K.map s) q') := by
  exact CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.stk_main
