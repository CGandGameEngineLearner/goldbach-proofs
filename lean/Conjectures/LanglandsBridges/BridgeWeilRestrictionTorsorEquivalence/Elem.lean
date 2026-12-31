import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Glue

open CategoryTheory Opposite
namespace WRT
noncomputable section

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G H : Cᵒᵖ ⥤ GrpCat.{0}} {P : Cᵒᵖ ⥤ Type} {a : Act H P}

def divi (ha : Tor J H P a) (T : Cᵒᵖ) (s p : P.obj T) : H.obj T :=
  (ha.2.2.2.1 T s p).exists.choose

theorem act_div (ha : Tor J H P a) (T : Cᵒᵖ) (s p : P.obj T) :
    a T s (divi ha T s p) = p :=
  (ha.2.2.2.1 T s p).exists.choose_spec

theorem div_eq (ha : Tor J H P a) (T : Cᵒᵖ) (s p : P.obj T)
    (h : H.obj T) (he : a T s h = p) : divi ha T s p = h :=
  (ha.2.2.2.1 T s p).unique (act_div ha T s p) he

theorem div_map (ha : Tor J H P a) (T W : Cᵒᵖ) (f : T ⟶ W) (s p : P.obj T) :
    H.map f (divi ha T s p) = divi ha W (P.map f s) (P.map f p) := by
  symm
  apply div_eq
  rw [← ha.2.2.2.2.1, act_div ha]

structure Elem (a : Act H P) (e : H ⟶ G) (T : Cᵒᵖ) where
  ev : ∀ (V : Cᵒᵖ), (T ⟶ V) → P.obj V → G.obj V
  nat : ∀ V W (f : T ⟶ V) (g : V ⟶ W) s, G.map g (ev V f s) = ev W (f ≫ g) (P.map g s)
  tr : ∀ V (f : T ⟶ V) s h, ev V f (a V s h) = (e.app V h)⁻¹ * ev V f s

variable {e : H ⟶ G} {T V W : Cᵒᵖ}

theorem elem_ext {q q' : Elem a e T} (h : ∀ V f s, q.ev V f s = q'.ev V f s) : q = q' := by
  cases q
  cases q'
  congr
  exact funext fun V => funext fun f => funext fun s => h V f s

def res (f : T ⟶ V) (q : Elem a e T) : Elem a e V where
  ev W g s := q.ev W (f ≫ g) s
  nat W Z g k s := by rw [q.nat, Category.assoc]
  tr W g s h := q.tr _ _ _ _

theorem res_id (q : Elem a e T) : res (𝟙 T) q = q := by
  apply elem_ext
  simp [res]

theorem res_comp (f : T ⟶ V) (g : V ⟶ W) (q : Elem a e T) :
    res (f ≫ g) q = res g (res f q) := by
  apply elem_ext
  simp [res]

def mulE (q : Elem a e T) (g : G.obj T) : Elem a e T where
  ev V f s := q.ev V f s * G.map f g
  nat V W f h s := by rw [map_mul,q.nat,Functor.map_comp_apply]
  tr V f s h := by rw [q.tr,mul_assoc]

def seed (ha : Tor J H P a) (e : H ⟶ G) (T : Cᵒᵖ) (p : P.obj T) : Elem a e T where
  ev V f s := e.app V (divi ha V s (P.map f p))
  nat V W f h s := by
    rw [← NatTrans.naturality_apply e,div_map,Functor.map_comp_apply]
  tr V f s h := by
    have H : divi ha V (a V s h) (P.map f p) =
        h⁻¹ * divi ha V s (P.map f p) := by
      apply div_eq
      rw [ha.2.2.1,mul_inv_cancel_left, act_div ha]
    rw [H,map_mul,map_inv]

theorem seed_nat (ha : Tor J H P a) (e : H ⟶ G) (f : T ⟶ V) (p : P.obj T) :
    res f (seed ha e T p) = seed ha e V (P.map f p) := by
  apply elem_ext
  intro W g s
  simp only [res,seed,Functor.map_comp_apply]

theorem seed_act (ha : Tor J H P a) (e : H ⟶ G) (T : Cᵒᵖ) (p : P.obj T) (h : H.obj T) :
    seed ha e T (a T p h) = mulE (seed ha e T p) (e.app T h) := by
  apply elem_ext
  intro V f s
  have he : divi ha V s (P.map f (a T p h)) = divi ha V s (P.map f p) * H.map f h := by
    apply div_eq
    rw [← ha.2.2.1, act_div ha,ha.2.2.2.2.1]
  simp only [seed,mulE,he,map_mul,NatTrans.naturality_apply]

end
end WRT

open CategoryTheory Opposite
namespace WRT
noncomputable section

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G H : Cᵒᵖ ⥤ GrpCat.{0}} {P : Cᵒᵖ ⥤ Type} {a : Act H P}
    {e : H ⟶ G} {T : Cᵒᵖ}

theorem scalarGlue (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0})) (hP : Local J P)
    (φ : ∀ V, (T ⟶ V) → P.obj V → G.obj V)
    (hi : ∀ V f r r', φ V f r = φ V f r')
    (hn : ∀ V W (f : T ⟶ V) (g : V ⟶ W) r, G.map g (φ V f r) = φ W (f ≫ g) (P.map g r)) :
    ∃! y : G.obj T, ∀ V f r, G.map f y = φ V f r := by
  classical
  obtain ⟨S,hS,hs⟩ := hP T.unop
  let A := G ⋙ forget GrpCat.{0}
  let α : Presieve.FamilyOfElements A S.arrows :=
    fun W f hf => φ (op W) f.op (hs W f hf).some
  have hc : α.Compatible := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
    change G.map g₁.op (φ _ f₁.op _) = G.map g₂.op (φ _ f₂.op _)
    rw [hn,hn,← op_comp,← op_comp,h]
    exact hi _ _ _ _
  have hsheaf := (isSheaf_iff_isSheaf_of_type J A).mp hG
  have hs' := hsheaf S hS
  let y := hs'.amalgamate α hc
  have hy : ∀ V (f : T ⟶ V) r, G.map f y = φ V f r := by
    intro W f r
    apply (hsheaf.isSeparated _ (J.pullback_stable f.unop hS)).ext
    intro V g hg
    change G.map g.op (G.map f y) = G.map g.op (φ W f r)
    have hw : G.map (g ≫ f.unop).op y = φ _ (g ≫ f.unop).op (hs _ _ hg).some :=
      hs'.valid_glue hc _ hg
    rw [← Functor.map_comp_apply,show f ≫ g.op = (g ≫ f.unop).op from rfl,hw,hn]
    exact hi _ _ _ _
  refine ⟨y,hy,fun w hw => ?_⟩
  apply (hsheaf.isSeparated S hS).ext
  intro V g hg
  exact (hw _ g.op (hs _ _ hg).some).trans (hy _ _ _).symm

theorem elemTrans (ha : Tor J H P a) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0}))
    (q q' : Elem a e T) : ∃! g : G.obj T, mulE q g = q' := by
  let φ := fun (V : Cᵒᵖ) (f : T ⟶ V) (s : P.obj V) => (q.ev V f s)⁻¹ * q'.ev V f s
  have hi (V) (f) (s s') : φ V f s = φ V f s' := by
    obtain ⟨h,rfl,_⟩ := ha.2.2.2.1 V s s'
    dsimp [φ]
    rw [q.tr,q'.tr,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have hn (V W) (f : T ⟶ V) (g : V ⟶ W) (s) :
      G.map g (φ V f s) = φ W (f ≫ g) (P.map g s) := by
    dsimp [φ]
    rw [map_mul,map_inv,q.nat,q'.nat]
  obtain ⟨g,hg,hu⟩ := scalarGlue hG ha.2.2.2.2.2 φ hi hn
  refine ⟨g,elem_ext (fun V f s => ?_),fun h hh => hu h (fun V f s => ?_)⟩
  · exact (eq_inv_mul_iff_mul_eq.mp (hg V f s))
  · apply eq_inv_mul_iff_mul_eq.mpr
    exact congrArg (fun z => z.ev V f s) hh

theorem elemSmall (ha : Tor J H P a) (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{0}))
    (e : H ⟶ G) (T : Cᵒᵖ) : Small.{0} (Elem a e T) := by
  cases isEmpty_or_nonempty (Elem a e T) with
  | inl h => exact small_of_injective (f := fun _ : Elem a e T => ()) (by intro x; exact isEmptyElim x)
  | inr h =>
    obtain ⟨q⟩ := h
    exact small_of_surjective (f := mulE q) (fun q' => (elemTrans ha hG q q').exists)

end
end WRT
