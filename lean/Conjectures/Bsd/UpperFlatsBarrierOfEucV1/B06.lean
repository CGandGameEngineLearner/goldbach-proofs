import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPriceMask
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorLayout
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05

/-!
Coarse module `B06` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.Transcendence.TensorRate.Coordinates
  OAI.NumberTheory.Transcendence.TensorRate.Support
  OAI.NumberTheory.Transcendence.TensorRate.Blocks
  OAI.NumberTheory.Transcendence.TensorRate.DirectSum
  OAI.NumberTheory.Transcendence.TensorRate.Spectrum
  OAI.NumberTheory.Transcendence.TensorRate.Placement
  OAI.NumberTheory.Transcendence.TensorRate.Wiring
  OAI.NumberTheory.Transcendence.TensorRate.Restriction
  OAI.NumberTheory.Transcendence.TensorRate.Singleton
  OAI.NumberTheory.Transcendence.TensorRate.Rank
  OAI.NumberTheory.Transcendence.TensorRate.Powers
  OAI.NumberTheory.Transcendence.TensorRate.Compactness
  OAI.NumberTheory.Transcendence.TensorRate.Comparison
  OAI.NumberTheory.Transcendence.TensorRate.CompactApprox
  OAI.NumberTheory.Transcendence.TensorRate.LogApprox
  OAI.NumberTheory.Transcendence.TensorRate.FullWidth
  OAI.NumberTheory.Transcendence.TensorRate.PriceImage
  OAI.NumberTheory.Transcendence.TensorRate.Normalization
  OAI.NumberTheory.Transcendence.TensorRate.BaseChange
-/


/-! ### OAI.NumberTheory.Transcendence.TensorRate.Coordinates -/
/-!
# Layout dictionary checked

We use the leg, support, locality and restriction calculus of the
tensor library throughout.
-/

public section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor Function

variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}

theorem Frame.make (hs : Surjective e)
    (hr : ∀ s x x', L.rel s x x' ↔ e x s = e x' s) : Frame L e :=
  ⟨⟨fun _ _ h => L.separate fun s => (hr s ..).mpr (congrFun h s),hs⟩,hr⟩

namespace Frame

theorem cartesian (A : S → Type) : Frame (cart A) id := by
  refine make surjective_id (fun s x y => ⟨fun h => h s rfl,?_⟩)
  rintro h _ rfl
  exact h

theorem available [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e := by
  cases isEmpty_or_nonempty X
  · refine ⟨fun _ => X, fun x _ => x, fun _ => inferInstance, make ?_ ?_⟩
    · exact fun g => isEmptyElim (g (Classical.arbitrary _))
    · exact fun _ x => isEmptyElim x
  · exact ⟨_, L.legEquiv, fun _ => inferInstance, L.legEquiv.bijective,
      fun s x y => (L.coord_eq_iff s x y).symm⟩

theorem product (he : Frame L e) (hf : Frame M f) :
    Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s)) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => (g s).1
    obtain ⟨y,hy⟩ := hf.1.2 fun s => (g s).2
    exact ⟨(x,y), funext fun s => Prod.ext (congrFun hx s) (congrFun hy s)⟩
  · simp [he.2,hf.2]

theorem pi {I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s) := by
  apply make
  · intro g
    choose x hx using fun i => (he i).1.2 fun s => g s i
    exact ⟨x, funext fun s => funext fun i => congrFun (hx i) s⟩
  · intro s x y
    simp only [Layout.rel_pi, (he _).2, funext_iff]

theorem group (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => g (f s) ⟨s,rfl⟩
    refine ⟨x, funext fun t => funext ?_⟩
    rintro ⟨s,rfl⟩
    exact congrFun hx s
  · simp [he.2, funext_iff]

theorem from_leg (he : Frame L e) (s : S) (v : A s → K) :
    L.At s (fun x => v (e x s)) :=
  fun _ _ h => congrArg _ ((he.2 s ..).mp h)

theorem onto [Nonempty X] (he : Frame L e) (s : S) :
    Surjective (fun x => e x s) := by
  classical
  intro i
  obtain ⟨x,h⟩ := he.1.2 (update (e (Classical.arbitrary X)) s i)
  exact ⟨x, by simp [h]⟩

theorem entry (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z) (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s) := by
  constructor
  · rintro ⟨hu,hp⟩
    cases isEmpty_or_nonempty X
    · exact ⟨fun _ => z, fun _ => hz, fun x => isEmptyElim x⟩
    · choose lift hl using he.onto s
      exact ⟨u ∘ lift, fun _ => hp _, fun x =>
        hu _ _ ((he.2 s ..).mpr (hl _).symm)⟩
  · rintro ⟨v,hp,hv⟩
    rw [funext hv]
    exact ⟨he.from_leg s v, fun _ => hp _⟩

theorem supp [Nonempty X] (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s) := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [he.2] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := he.onto s a
    obtain ⟨y,rfl⟩ := he.onto s b
    exact ⟨x,y, fun h' => h ((he.2 s x y).mp h')⟩

theorem relabel [Nonempty X] (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s := by
  constructor
  · intro hg s
    have : Nonempty Y := ⟨g (Classical.arbitrary X)⟩
    obtain ⟨h,-,hh⟩ := (he.entry (f (Classical.arbitrary Y) s) s (fun _ => True) trivial
      (fun x => f (g x) s)).mp ⟨(hf.from_leg s id).pull hg, fun _ => trivial⟩
    refine ⟨Equiv.ofBijective h ⟨?_,?_⟩, fun x => (hh x).symm⟩
    · intro a b
      obtain ⟨x,rfl⟩ := he.onto s a
      obtain ⟨y,rfl⟩ := he.onto s b
      change h (e x s) = h (e y s) → e x s = e y s
      rw [← hh,← hh,← hf.2,← he.2,hg.rel_iff g.injective]
      exact id
    · intro a
      obtain ⟨y,rfl⟩ := hf.onto s a
      obtain ⟨x,rfl⟩ := g.surjective y
      exact ⟨_,(hh x).symm⟩
  · intro H s x y hxy
    obtain ⟨h,hh⟩ := H s
    rw [hf.2,← hh,← hh,(he.2 s ..).mp hxy]

end Frame

theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)

theorem LegMaps.res [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) : L.Res t M (send f t) :=
  Layout.res_kernel t f.pure

theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure

theorem res_legMaps [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := (L.res_iff M ..).mp h
    obtain ⟨f,rfl⟩ := (pure_factors _ k).mp hk
    exact ⟨f,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.res t

theorem layout_on (L : Layout S X) (D : Set S) (hd : D.Nonempty) (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val := by
  classical
  let g : S → D := fun s => if hs : s ∈ D then ⟨s,hs⟩ else ⟨hd.choose, hd.choose_spec⟩
  refine ⟨L.map g,?_⟩
  rw [← Layout.map_comp, L.map_congr (g := id), L.map_id]
  intro s hs
  simp [g, h hs]

/-- Array dictionary, unconditional. -/
theorem arrayLaws : ArrayLaws where
  cartesian := Frame.cartesian
  available := Frame.available
  product := Frame.product
  pi := Frame.pi
  group := Frame.group
  relabel := Frame.relabel
  entry := Frame.entry
  from_leg := Frame.from_leg
  pure := pure_factors
  res := res_legMaps
  supp := Frame.supp
  finite L := L.finite_supp
  onSet := layout_on
  pure_map hf L t := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
  res_map hf L M t u := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Support -/
/-!
# Support calculus for TensorPrice objects

We use the TensorPrice library and its layout support calculus.
-/

public section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice

variable {S T K X : Type} [Field K]

theorem obj_inj {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Obj.map (K := K) f) := by
  rintro x y h
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [Raw.obj_eq]
  rw [← Raw.map_obj, ← Raw.map_obj, Raw.obj_eq] at h
  rcases h with ⟨e,he,h⟩|h
  · refine .inl ⟨e, fun i x y hxy => ?_, h⟩
    rw [← s.lay.rel_map_of_injective f hf]
    exact he _ ((r.lay.rel_map_of_injective f hf i x y).mpr hxy)
  · exact .inr h

theorem obj_range (f : S → T) (x : Obj K T) :
    x ∈ Set.range (Obj.map f) ↔ x.supp ⊆ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Obj.supp_map]
    exact Set.image_subset_range ..
  intro h
  cases isEmpty_or_nonempty S
  · by_cases hx : x = 0
    · exact ⟨0,(map_zero _).trans hx.symm⟩
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [Obj.supp_obj hx] at h
    have : Subsingleton r.X :=
      Layout.subsingleton_of_supp (L := r.lay)
        (Set.eq_empty_of_forall_notMem fun i hi => isEmptyElim (h hi).choose)
    refine ⟨(Raw.of (.subsingle S r.X) r.val).obj, ?_⟩
    rw [← Raw.map_obj, Raw.obj_eq]
    refine .inl ⟨Equiv.refl _, ?_, fun _ => rfl⟩
    intro i a b _
    rw [Subsingleton.elim (α := r.X) b a]
    exact r.lay.refl _ _
  · refine ⟨Obj.map (Function.invFun f) x, ?_⟩
    rw [Obj.map_map, Obj.map_congr (g := id), Obj.map_id]
    intro y hy
    exact Function.invFun_eq (h hy)

/-- Literal Cartesian representatives including the empty site set. -/
theorem obj_cart [Finite S] (x : Obj K S) :
    ∃ (A : S → Type) (_ : ∀ s, Finite (A s)) (t : (∀ s, A s) → K),
      x = (Raw.of (cart A) t).obj := by
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit, fun _ => inferInstance, 0, hx.trans (Raw.obj_zero.mpr rfl).symm⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (Raw.exists_ne hx).nonempty
  refine ⟨_,fun _ => inferInstance,r.val ∘ r.lay.legEquiv.symm, ?_⟩
  rw [Raw.obj_eq]
  exact .inl ⟨_,r.lay.local_legEquiv, fun i =>
    congrArg r.val (r.lay.legEquiv.symm_apply_apply i).symm⟩

theorem obj_finite (x : Obj K S) :
    ∃ (s : Finset S) (y : Obj K s), Obj.map (Subtype.val : s → S) y = x := by
  refine ⟨x.finite_supp.toFinset,(obj_range _ _).mpr ?_⟩
  simp

/-- Compatible values glue (cf. `GlueValues`). -/
theorem glue_obj {V : Type*} (p : (s : Finset S) → Obj K s → V) :
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → V, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x) := by
  classical
  constructor
  · intro h
    have well (s t : Finset S) (x : Obj K s) (y : Obj K t)
        (he : Obj.map (Subtype.val : s → S) x = Obj.map (Subtype.val : t → S) y) :
        p s x = p t y := by
      rw [← h s (s ∪ t) Finset.subset_union_left, ← h t (s ∪ t) Finset.subset_union_right]
      apply congrArg
      apply obj_inj Subtype.val_injective
      rw [Obj.map_map, Obj.map_map]
      exact he
    choose s y hy using fun x : Obj K S => obj_finite x
    refine ⟨fun x => p _ (y x), fun t z => well _ _ _ _ (hy _), ?_⟩
    intro q hq
    exact funext fun x => (congrArg q (hy x).symm).trans (hq _ _)
  · rintro ⟨_,h,-⟩ s t hst x
    rw [← h,← h,Obj.map_map]
    rfl

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Blocks -/
/-!
# Separation into blocks

Continuing the multiplexing and padding techniques of
Tensor.Flat.Profile (`Block.extract` etc.), Tensor.Flat.Laws.
Also compare the tensor semiring in OAI/LinearAlgebra/SpectralBooks
(a different formalism).
-/

public section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice

variable {K S J X Y : Type} [Field K] {L : Layout S X} {M : Layout S Y}

lemma tensorClass_onto : Function.Surjective (tensorClass : Obj K S → _) := Quotient.mk_surjective

lemma tensorClass_eq {x y : Obj K S} : tensorClass x = tensorClass y ↔ x.Res y ∧ y.Res x :=
  ⟨Quotient.exact, @Quotient.sound _ (mutualSetoid K S) _ _⟩

/-- Zero padding. Adapted from `pad_price` in Tensor.Flat.Laws. -/
lemma tensorClass_embed [Finite X] [Finite Y] {e : X → Y} (he : L.Local M e)
    (hi : Function.Injective e)
    {t : X → K} {u : Y → K} (hp : ∀ x, u (e x) = t x)
    (hz : ∀ y ∉ Set.range e, u y = 0) :
    tensorClass (Raw.of L t).obj = tensorClass (Raw.of M u).obj := by
  classical
  let := Fintype.ofFinite X
  refine tensorClass_eq.mpr ⟨Obj.res_obj.mpr ?_, Obj.res_obj.mpr ?_⟩
  · change L.Res t M u
    rw [Layout.res_iff]
    refine ⟨_,Layout.pure_eq (he.comp (L.local_fst M)) (L.local_snd M), fun y => ?_⟩
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy
      simp [hp,hi.eq_iff]
    · rw [hz y hy]
      have hn (x : X) : e x ≠ y := fun h => hy ⟨x,h⟩
      simp [hn]
  · change M.Res u L t
    rw [← funext hp]
    exact Layout.res_pull _ he

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_inj : Function.Injective (embedBlock A j) := by
  intro x y h
  funext s
  simpa [embedBlock] using congrFun h s

lemma embedBlock_local : (cart _).Local (cart _) (embedBlock A j) := by
  intro s x y h i he
  simp [embedBlock,h i he]

lemma block_embed (t : (∀ s, A j s) → K) (x) :
    block A j t (embedBlock A j x) = t x :=
  (embedBlock_inj A j).extend_apply ..

lemma block_zero (t : (∀ s, A j s) → K) (y) (hy : y ∉ Set.range (embedBlock A j)) :
    block A j t y = 0 := Function.extend_apply' _ _ _ hy

lemma tensorClass_block [Finite J] [Finite S] [∀ j s, Finite (A j s)] (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj :=
  (tensorClass_embed (embedBlock_local A j) (embedBlock_inj A j) (block_embed A j t)
    (block_zero A j t)).symm

lemma block_site (t : (∀ s, A j s) → K) {x} (h : block A j t x ≠ 0) (s : S) :
    (x s).fst = j := by
  by_cases hx : x ∈ Set.range (embedBlock A j)
  · obtain ⟨_,rfl⟩ := hx
    rfl
  exact (h (block_zero A j t x hx)).elim

lemma reads_block (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s := by
  intro i j x y hx hy e
  exact (block_site A i _ hx s).symm.trans
    ((congrArg Sigma.fst (e s rfl)).trans (block_site A j _ hy s))

end Disjoint

lemma readingRules (K S : Type) [Field K] [Finite S] : ReadingRules K S where
  embed _ _ _ := ⟨block_embed _ _ _,block_zero _ _ _⟩
  pad A _ j t := tensorClass_block A j t
  reads := reads_block
  exists_rep x := by
    choose z hz using fun j => tensorClass_onto (x j)
    choose A hfin u hu using fun j => obj_cart (z j)
    refine ⟨_,inferInstance,cart _,_,reads_block A u, fun j => ?_⟩
    rw [tensorClass_block,← hu,hz]

/-! ## Multiplexing -/

lemma Reads.decode [Nonempty J] {t : J → X → K} {s : S} (h : Reads L t s) :
    ∃ d : X → J, L.At s d ∧ ∀ j x, t j x ≠ 0 → d x = j := by
  classical
  have (i : L.Leg s) : ∃ j : J, ∀ k x, t k x ≠ 0 → L.coord s x = i → j = k := by
    by_cases hi : ∃ k x, t k x ≠ 0 ∧ L.coord s x = i
    · obtain ⟨j,y,hj,rfl⟩ := hi
      exact ⟨j,fun k x hx e => h j k y x hj hx ((L.coord_eq_iff ..).mp e.symm)⟩
    exact ⟨Classical.arbitrary _,fun k x hx e => (hi ⟨k,x,hx,e⟩).elim⟩
  choose d hd using this
  exact ⟨_,(L.at_coord s).then_apply d, fun j x hx => hd _ j x hx rfl⟩

section
variable [Fintype S] [Fintype X] [Fintype J]

lemma send_sum (f : LegMaps K L M) (t : J → X → K) :
    send f (∑ j, t j) = ∑ j, send f (t j) := by
  funext y
  simp only [send, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma send_congr {f g : LegMaps K L M} (t : X → K)
    (h : ∀ s x y, t x ≠ 0 → f.entry s (x,y) = g.entry s (x,y)) :
    send f t = send g t := by
  funext y
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : t x = 0
  · simp [hx]
  exact congrArg _ (Finset.prod_congr rfl (fun s _ => h s x y hx))

lemma multiplex [Nonempty J] (t : J → X → K) (h : ∀ s, Reads L t s)
    (f : J → LegMaps K L M) :
    ∃ g : LegMaps K L M,
      (∀ s z, ∃ j, g.entry s z = (f j).entry s z) ∧
      send g (∑ j, t j) = ∑ j, send (f j) (t j) := by
  choose d hd hr using fun s => (h s).decode
  let g : LegMaps K L M := {
    entry := fun s z => (f (d s z.1)).entry s z
    at_leg := by
      intro s z w e
      dsimp only
      rw [hd s _ _ e.1]
      exact (f _).at_leg _ _ _ e
  }
  refine ⟨g, fun _ _ => ⟨_,rfl⟩,?_⟩
  rw [send_sum]
  refine Finset.sum_congr rfl fun j _ => send_congr _ fun s x y hx => ?_
  simp [g,hr s j x hx]

end

lemma reads_res [Finite S] [Nonempty S] [Finite X] [Fintype J]
    (t : J → X → K) (h : ∀ s, Reads L t s) (u : Y → K) :
    L.Res (∑ j, t j) M u ↔
      ∃ v : J → Y → K, (∀ j, L.Res (t j) M (v j)) ∧ ∑ j, v j = u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite S
  simp only [res_legMaps]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_, fun _ => ⟨f,rfl⟩,(send_sum f t).symm⟩
  · rintro ⟨v,hv,rfl⟩
    cases isEmpty_or_nonempty J
    · let g : LegMaps K L M := ⟨fun _ _ => 0,fun _ _ _ _ => rfl⟩
      exact ⟨g, by rw [send_sum]; simp⟩
    choose f hf using hv
    obtain ⟨g,_,hg⟩ := multiplex t h f
    exact ⟨g, by simp [hg,hf]⟩

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.DirectSum -/
/-!
# Direct sum law and the tensor semiring

The set of all restrictions to a test layout sends direct sums to
Minkowski sums. It detects equality in the semiring. With multiplexing
(`Separation`), we'll implement the direct sums this way.

Compare OAI/LinearAlgebra/SpectralBooks (`TensorSemiring`,
`SiteTensor` etc.); we don't load that development.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Pointwise

variable {K S J X Y : Type} [Field K]

namespace TensorClass

instance : LE (TensorClass K S) where
  le := Quotient.lift₂ (fun a b : Obj K S => b.Res a)
    (fun _ _ _ _ h g => propext ⟨fun f => g.2.trans (f.trans h.1),fun f => g.1.trans (f.trans h.2)⟩)

lemma tensorClass_le {x y : Obj K S} : tensorClass x ≤ tensorClass y ↔ y.Res x := Iff.rfl

instance : PartialOrder (TensorClass K S) where
  le_refl x := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    exact tensorClass_le.mpr (.refl _)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    simp only [tensorClass_le]
    exact fun f g => g.trans f
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact fun f g => tensorClass_eq.mpr ⟨tensorClass_le.mp g,tensorClass_le.mp f⟩

scoped instance : Zero (TensorClass K S) := ⟨tensorClass 0⟩
scoped instance : One (TensorClass K S) := ⟨tensorClass 1⟩
scoped instance : Mul (TensorClass K S) where
  mul := Quotient.lift₂ (fun a b : Obj K S => tensorClass (a*b))
    (fun _ _ _ _ f g => tensorClass_eq.mpr ⟨f.1.mul g.1,f.2.mul g.2⟩)

lemma tensorClass_zero : tensorClass 0 = (0 : TensorClass K S) := rfl
lemma tensorClass_one : tensorClass 1 = (1 : TensorClass K S) := rfl
lemma tensorClass_mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y := rfl

scoped instance : CommMonoidWithZero (TensorClass K S) where
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    exact congrArg tensorClass (mul_assoc x y z)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact congrArg tensorClass (mul_comm x y)
  one_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (one_mul x)
  mul_one x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_one x)
  zero_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (zero_mul x)
  mul_zero x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_zero x)

def mapTensorClass : Obj K S →*₀ TensorClass K S where
  toFun := tensorClass
  map_zero' := tensorClass_zero
  map_one' := tensorClass_one
  map_mul' := tensorClass_mul

lemma tensorClass_pow (x : Obj K S) (n : ℕ) : tensorClass (x^n) = tensorClass x ^ n :=
  map_pow mapTensorClass x n

lemma tensorClass_eq_zero {x : Obj K S} : tensorClass x = 0 ↔ x = 0 :=
  ⟨fun e => by
    by_contra hx
    exact ((tensorClass_eq.mp (show tensorClass x = tensorClass 0 from e)).2.ne hx) rfl, fun e => e ▸ rfl⟩

lemma nonneg (x : TensorClass K S) : 0 ≤ x := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  exact tensorClass_le.mpr (.zero _)

/-- All restrictions to layout M. -/
def down [Finite Y] (M : Layout S Y) (x : TensorClass K S) : Set (Y → K) :=
  {u | tensorClass (Raw.of M u).obj ≤ x}

lemma le_iff_down {x y : TensorClass K S} :
    x ≤ y ↔ ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M x ⊆ down M y := by
  constructor
  · intro h _ _ M u hu
    exact le_trans (show tensorClass (Raw.of M u).obj ≤ x from hu) h
  · intro h
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact h r.lay (show r.val ∈ down r.lay (tensorClass r.obj) from le_refl (tensorClass r.obj))

lemma ext_down {x y : TensorClass K S} (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y),
    down M x = down M y) : x = y :=
  le_antisymm (le_iff_down.mpr fun M => (h M).subset) (le_iff_down.mpr fun M => (h M).symm.subset)

lemma down_zero [Finite Y] (M : Layout S Y) : down M 0 = (0 : Set (Y → K)) := by
  ext u
  change tensorClass (Raw.of M u).obj ≤ 0 ↔ u = 0
  have z (x : TensorClass K S) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h (nonneg _),le_of_eq⟩
  rw [z,tensorClass_eq_zero,Raw.obj_zero]

variable [Finite S] [Nonempty S]

lemma down_reads [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) [Finite Y] (M : Layout S Y) :
    down M (tensorClass (Raw.of L (∑ j, t j)).obj) =
      ∑ j, down M (tensorClass (Raw.of L (t j)).obj) := by
  ext u
  rw [Set.mem_fintype_sum]
  simp only [down, Set.mem_ofPred_eq, tensorClass_le, Obj.res_obj, exists_prop]
  exact reads_res t h _

lemma exists_add (x y : TensorClass K S) :
    ∃ z, ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M z = down M x + down M y := by
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep (cond · x y)
  exact ⟨tensorClass (Raw.of L (∑ j, t j)).obj, fun M => by
    rw [down_reads L t h M,Fintype.sum_bool,ht,ht]; rfl⟩

scoped instance : Add (TensorClass K S) := ⟨fun x y => (exists_add x y).choose⟩

lemma down_add [Finite Y] (M : Layout S Y) (x y : TensorClass K S) :
    down M (x+y) = down M x + down M y := (exists_add x y).choose_spec _

scoped instance : AddCommMonoid (TensorClass K S) :=
  { add_assoc := fun _ _ _ => ext_down fun _ => by simp [down_add, add_assoc], add_comm := fun _ _ => ext_down fun _ => by simp [down_add, add_comm], add_zero := fun _ => ext_down fun _ => by simp [down_add, down_zero], zero_add := fun _ => ext_down fun _ => by simp [down_add, down_zero], nsmul := nsmulRec }

scoped instance : IsOrderedAddMonoid (TensorClass K S) :=
  { add_le_add_left := fun x y h z => le_iff_down.mpr fun M => by
      rw [down_add,down_add]
      exact Set.add_subset_add (le_iff_down.mp h M) Set.Subset.rfl }

lemma down_sum [Finite Y] (M : Layout S Y) [Fintype J] (f : J → TensorClass K S) :
    down M (∑ j, f j) = ∑ j, down M (f j) :=
  map_sum (⟨⟨down M,down_zero M⟩,down_add M⟩ : TensorClass K S →+ _) ..

lemma direct [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj :=
  ext_down fun _ => by rw [down_sum, down_reads L t h]

private lemma distribute (x : TensorClass K S) [Fintype J] (f : J → TensorClass K S) :
    x * (∑ j, f j) = ∑ j, x * f j := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep f
  simp only [← ht, ← tensorClass_mul]
  rw [← direct L t h,← tensorClass_mul]
  change tensorClass (Raw.of (r.lay.prod L) (tmul r.val (∑ j, t j))).obj =
    ∑ j, tensorClass (Raw.of (r.lay.prod L) (tmul r.val (t j))).obj
  rw [show tmul r.val (∑ j, t j) = ∑ j, tmul r.val (t j) by funext; simp [Finset.mul_sum]]
  apply direct
  intro s i j x y hx hy e
  exact h s i j x.2 y.2 (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) e.2

lemma distrib (x y z : TensorClass K S) :
    x * (y+z) = x*y + x*z := by
  simpa using distribute x (cond · y z)

scoped instance : CommSemiring (TensorClass K S) where
  left_distrib := distrib
  right_distrib x y z := by rw [mul_comm, distrib, mul_comm z x, mul_comm z y]

end TensorClass

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Spectrum -/
/-!
# Spectral points and the semiring
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice

variable {K S I X : Type} [Field K]

/-- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

namespace TensorClass

lemma pure_iff [Finite X] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ tensorClass (Raw.of L t).obj ≤ 1 := by
  rw [← tensorClass_one, tensorClass_le,← Raw.one_obj]
  exact ⟨Obj.Res.pure (r := Raw.of L t) one_ne_zero, fun h =>
    Layout.Pure.res (Layout.pure_const _ _) (Obj.res_obj.mp h)⟩

lemma one_le {x : Obj K S} (h : x ≠ 0) : 1 ≤ tensorClass x :=
  tensorClass_le.mpr (.one h)

lemma pure_tensorClass [Finite X] (L : Layout S X) (t : X → K) (ht : L.Pure t) (hne : t ≠ 0) :
    tensorClass (Raw.of L t).obj = 1 :=
  le_antisymm ((pure_iff ..).mp ht) (one_le (Raw.obj_ne.mpr hne))

variable [Finite S] [Nonempty S]

/-- Shared on all sites = direct sum of units.
Compare Tensor.Flat.Profile's block price. -/
lemma diag (K S X : Type) [Field K] [Finite S] [Nonempty S] [Fintype X] :
    tensorClass (Raw.label K id X).obj = (Fintype.card X : TensorClass K S) := by
  classical
  let t (x : X) (y : S → X) : K := if y = fun _ => x then 1 else 0
  have hr (s : S) : Reads (cart _) t s := by
    intro i j x y hx hy e
    simp [t] at hx hy
    subst x; subst y
    exact e s rfl
  have ht (x) : tensorClass (Raw.of (cart _) (t x)).obj = (1 : TensorClass K S) := by
    apply pure_tensorClass
    · exact Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ _)
    · intro e
      simpa [t] using congrFun e (fun _ => x)
  change tensorClass (Raw.of (cart _) (shared S X K)).obj = _
  rw [show shared S X K = ∑ x, t x from shared_expansion ..,direct _ _ hr]
  simp [ht]

lemma diag_fin (n : ℕ) :
    tensorClass (Raw.label K id (Fin n)).obj = (n : TensorClass K S) := by
  rw [diag,Fintype.card_fin]

theorem ops : TensorClassOps K S where
  zero := tensorClass_zero
  one := tensorClass_one
  mul := tensorClass_mul
  direct := direct
  diag X _ := diag K S X
  copies x n := by rw [tensorClass_mul,diag_fin,nsmul_eq_mul]

end TensorClass

open scoped NNReal

theorem point_iff [Finite S] [Nonempty S] [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
    (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x) := by
  constructor
  · intro h
    let v : TensorClass K S → ℝ≥0 := Quotient.lift (fun x => ⟨f x,h.nonneg _⟩)
      fun _ _ e => Subtype.ext (le_antisymm (h.res e.2) (h.res e.1))
    let g : TensorClass K S →+* ℝ≥0 := {
      toFun := v
      map_zero' := by rw [← ops.zero]; exact Subtype.ext h.zero
      map_one' := by rw [← ops.one]; exact Subtype.ext h.one
      map_mul' := by
        intro x y
        obtain ⟨x,rfl⟩ := tensorClass_onto x
        obtain ⟨y,rfl⟩ := tensorClass_onto y
        rw [← ops.mul]
        exact Subtype.ext (h.mul x y)
      map_add' := by
        intro x y
        obtain ⟨X,_,L,t,hr,ht⟩ := (readingRules K S).exists_rep (cond · x y)
        change v (cond true x y + cond false x y) =
          v (cond true x y) + v (cond false x y)
        rw [← ht,← ht,← show tensorClass (Raw.of L (∑ j, t j)).obj = _ from
          (ops.direct L t hr).trans (Fintype.sum_bool _)]
        exact Subtype.ext ((h.direct L t hr).trans (Fintype.sum_bool _))
    }
    exact ⟨g,fun _ => rfl,fun _ _ e => h.res e⟩
  · rintro ⟨g,hg,hm⟩
    exact {
      nonneg := fun x => by rw [hg]; exact (g _).prop
      zero := by simp [hg,ops.zero]
      one := by simp [hg,ops.one]
      mul := fun _ _ => by simp [hg,ops.mul]
      res := by intro x y e; rw [hg,hg]; exact hm _ _ e
      direct := by
        intro J X _ _ L t h
        simp [hg,ops.direct L t h]
    }

theorem SemiringSpectrum.of_prerequisites : SemiringSpectrum where
  reading K S _ _ _ := readingRules K S
  exists_semiring _ _ _ _ _ := ⟨_,TensorClass.ops⟩
  spectrum := point_iff

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Placement -/
/-!
# Sites and distances

Ordinary spectral functionals and estimates for transport and width.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

def Rates.ρ (p : Rates K S) (x : Obj K S) : ℝ :=
  if x = 0 then 0 else 2 ^ p x

/-- Tensor with a list of leg positions, in coordinates. -/
abbrev deployed [Finite I]
    (A : I → Type) [∀ i, Finite (A i)] (t : (∀ i, A i) → K)
    (f : I → S) : Obj K S :=
  (Raw.of (Layout.pi (fun i => Layout.atom (f i) (A i))) t).obj

/-- Edges (a j,b j) meet every cut separating two vertices of f. -/
def Spans (f : I → S) (a b : J → S) : Prop :=
  ∀ c : Set S, (∀ j, a j ∈ c ↔ b j ∈ c) → ∀ i i', (f i ∈ c ↔ f i' ∈ c)

/-- Restriction content; besides the cost estimates. -/
structure Wiring (K S : Type) [Field K] : Prop where
  tree {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b)
    (X : Type) [Finite X] [Nonempty X] :
    (∏ j, (Raw.edge K (a j) (b j) X).obj).Res (Raw.label K f X).obj

  pair {I : Type} [Finite I] (f : I → S) (i j : I)
    (X : Type) [Finite X] [Nonempty X] :
    (Raw.label K f X).obj.Res (Raw.edge K (f i) (f j) X).obj

  join (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj

  moveIndex {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
    (x a * (Raw.edge K a b Y).obj).Res (x b)

/-- Cost laws. -/
structure PlacementRules (p : Rates K S) : Prop where
  d_self (a) : p.d a a = 0
  d_comm (a b) : p.d a b = p.d b a
  d_nonneg (a b) : 0 ≤ p.d a b
  triangle (a b c) : p.d a c ≤ p.d a b + p.d b c
  width_mono {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g
  label {I : Type} [Finite I] (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K f X).obj = p.width f * bits X
  wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  width_pair (a b : S) : p.width (cond · a b) = p.d a b
  width_ge {I : Type} [Finite I] (f : I → S) (i j : I) :
    p.d (f i) (f j) ≤ p.width f
  width_le {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j)

  move {I : Type} [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
    (t : (∀ i, A i) → K) (f g : I → S) :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i)

  sum {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f) (t : J → X → K)
    (h : ∑ j, t j ≠ 0) :
    ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width f * bits J

  direct {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f)
    (t : J → X → K) (read : ∀ i, Reads L t (f i)) :
    SoftEq (p.width f) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

class Placements : Prop where
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p
  wiring (K S : Type) [Field K] : Wiring K S
  collapsed {K S : Type} [Field K] [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0
  rules {K S : Type} [Field K] (p : Rates K S) : PlacementRules p
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (f : S → T) (q : Rates K T),
      q.d = dist ∧ Function.Surjective f ∧
      (∀ a b, p.d a b = dist (f a) (f b)) ∧
      (∀ x, q (Obj.map f x) = p x)

/-- Gluing the object descriptions of prices. Compatible values
on all finite subsets are one well-defined price on placed tensors.
Auxiliary, before any cost axioms. -/
def GlueValues : Prop :=
  ∀ {K S : Type} [Field K] (p : (s : Finset S) → Obj K s → ℝ),
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → ℝ, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Wiring -/
/-!
# Explicit wiring

Spell out the restrictions via equating labels, not just existence.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

/-- Restriction with specified tensor of matrix entries. -/
def Wiring.Couples (x y : Raw K S) (k : x.X × y.X → K) : Prop :=
  (x.lay.prod y.lay).Pure k ∧ ∀ o, y.val o = ∑ᶠ i, x.val i * k (i,o)

/-- In a component meeting f. -/
def Wiring.Linked (f : I → S) (a b : J → S) (s : S) : Prop :=
  ∀ c : Set S, (∀ i, f i ∈ c) → (∀ j, a j ∈ c ↔ b j ∈ c) → s ∈ c

/-- Equate incident labels. For disconnected graphs set unused
components to a fixed symbol. -/
def Wiring.Vertex (f : I → S) (a b : J → S) (d : X)
    (p : (J → X × X) × (I → X)) (s : S) : Prop :=
  ∃ x : X, (¬ Wiring.Linked f a b s → x = d) ∧
    (∀ i, f i = s → p.2 i = x) ∧
    (∀ j, a j = s → (p.1 j).1 = x) ∧
    (∀ j, b j = s → (p.1 j).2 = x)

class ExplicitWiring : Prop where
  tree {K S I J X : Type} [Field K] [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Wiring.Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X))
      (Raw.label K f X)
      (fun p => if ∀ s, Wiring.Vertex f a b d p s then 1 else 0)
  contract {K S X Y : Type} [Field K] [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := Raw.of (L.prod (Layout.atom s Y)) t
    Wiring.Couples ((x a).prod (Raw.edge K a b Y)) (x b)
      (fun p =>
        let i : X × Y := p.1.1
        let w : Y × Y := p.1.2
        let o : X × Y := p.2
        if (i.1, i.2, w.2) = (o.1, w.1, o.2) then 1 else 0)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Restriction -/
/-!
# Restrictions by wiring

Compare WireGeometry.Crossing, TensorPrice.relay,
OAI/LinearAlgebra/SpectralBooks/RawPriceTransport. Here we prove
also the explicit statements about the local maps equating labels,
and producing diagonals this way from a tree (even allowing non-trees).
-/

public section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

namespace Wiring

lemma Couples.res {x y : Raw K S} {k : x.X × y.X → K}
    (h : Couples x y k) : x.obj.Res y.obj := by
  rw [Obj.res_obj]
  exact ⟨k,h⟩

private lemma pure_all [Finite X] (L : Layout S X) (p : X → S → Prop)
    (h : ∀ s x y, L.rel s x y → p x s → p y s) :
    L.Pure (fun x => if ∀ s, p x s then (1:K) else 0) := by
  let D := {x // ¬ (∀ s, p x s)}
  let := Fintype.ofFinite D
  choose f hf using fun i : D => not_forall.mp i.property
  have hp : L.Pure (fun x => ∏ i : D, if p x (f i) then (1:K) else 0) :=
    Layout.pure_prod fun i _ => Layout.At.pure (s := f i)
      (fun x y e => if_congr ⟨h _ _ _ e, h _ _ _ (L.symm e)⟩ rfl rfl)

  refine hp.congr ?_
  intro x
  rw [Finset.prod_boole]
  split_ifs with g u u
  · rfl
  · exact (hf ⟨x,u⟩ (g _ (Finset.mem_univ _))).elim
  · exact (g (fun _ _ => u _)).elim
  · rfl

private lemma couple_tree [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X)) (Raw.label K f X)
      (fun p => if ∀ s, Vertex f a b d p s then 1 else 0) := by
  refine ⟨pure_all _ _ ?_, ?_⟩
  · rintro s p q e ⟨x,l,w,u,v⟩
    exact ⟨x,l,fun i hi => by subst s; exact (e.2 i rfl).symm.trans (w i rfl),
      fun j hj => by subst s; exact ((e.1 j).1 rfl).symm.trans (u j rfl),
      fun j hj => by subst s; exact ((e.1 j).2 rfl).symm.trans (v j rfl)⟩
  intro (o : I → X)
  change (shared I X K) o =
    ∑ᶠ e : J → X × X, (∏ j, wire X K (e j)) *
      if ∀ s, Vertex f a b d (e,o) s then 1 else 0

  obtain ⟨r,hr⟩ : ∃ r : X, (∀ i j, o i = o j) → ∀ i, o i = r := by
    cases isEmpty_or_nonempty I
    · exact ⟨d,fun _ i => isEmptyElim i⟩
    · exact ⟨o Classical.ofNonempty, fun g i => g _ _⟩
  let v s := if Linked f a b s then r else d
  let g (j : J) := (v (a j), v (b j))
  have iff (e : J → X × X) :
      ((∀ j, (e j).1 = (e j).2) ∧ (∀ s, Vertex f a b d (e,o) s)) ↔
      (∀ i j, o i = o j) ∧ e = g := by
    constructor
    · rintro ⟨E,V⟩
      choose u L o' a' b' using V
      have A (j) : (e j).1 = u (a j) := a' _ _ rfl
      have B (j) : (e j).2 = u (b j) := b' _ _ rfl
      have O (i) : o i = u (f i) := o' _ _ rfl
      have eq (j) : u (a j) = u (b j) := by rw [← A,← B,E]
      have iso (x : X) (j) :
          a j ∈ {s | u s = x} ↔ b j ∈ {s | u s = x} := by simp only [Set.mem_ofPred_eq,eq]
      have R (i j) : o i = o j := (O i).trans ((h _ (iso (o j)) i j).mpr (O j).symm)

      have uq (s) : u s = v s := by
        unfold v
        split_ifs with l
        · exact l _ (fun i => (O i).symm.trans (hr R i)) (iso r)
        exact L s l
      exact ⟨R,funext fun j => Prod.ext ((A j).trans (uq _)) ((B j).trans (uq _))⟩
    · rintro ⟨R,rfl⟩
      refine ⟨fun j => if_congr ?_ rfl rfl, fun s =>
        ⟨v s,fun h => ite_eq_right h,?_,fun _ h => congrArg v h,fun _ h => congrArg v h⟩⟩
      · exact ⟨fun ha c i k => (k j).mp (ha c i k),fun hb c i k => (k j).mpr (hb c i k)⟩
      · rintro i rfl
        exact (hr R i).trans (ite_eq_left (show Linked f a b (f i) from fun _ hf _ => hf i)).symm
  let := Fintype.ofFinite X
  simp only [finsum_eq_sum_of_fintype, wire, Finset.prod_boole, Finset.mem_univ,
    forall_const, ite_mul, one_mul, zero_mul, ← ite_and, iff]
  simp [shared, and_comm (a := ∀ i j, o i = o j), ite_and]

end Wiring

theorem ExplicitWiring.of_prerequisites : ExplicitWiring where
  tree := Wiring.couple_tree
  contract {K S X Y} _ _ _ L t a b := by
    refine ⟨Layout.pure_eq (M := L.prod (.wire a b Y)) ?_ ?_, ?_⟩
    · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
    · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩

    rintro ⟨x,y⟩
    change t (x,y) = ∑ᶠ p : (X × Y) × (Y × Y),
      t p.1 * wire Y K p.2 *
        if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
    rw [finsum_eq_single _ ((x,y),(y,y))]
    · simp [wire]
    · rintro ⟨⟨_,_⟩,u,v⟩ h
      simp only [Prod.mk.injEq, wire]
      split_ifs with e g
      · obtain ⟨rfl,rfl,rfl⟩ := g
        subst_vars; contradiction
      all_goals simp

lemma wiring : Wiring K S := by
  let := ExplicitWiring.of_prerequisites
  have move {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X × Y → K) (a b : S) :
      let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
      (x a * (Raw.edge K a b Y).obj).Res (x b) := by
    simpa only [Raw.prod_obj] using (ExplicitWiring.contract L t a b).res
  refine ⟨?_,?_,fun a b c X _ _ => move (.atom a X) (wire X K) b c,@move⟩
  · intros I J _ _ f a b h X _ _
    rw [← Raw.pi_obj]
    exact (ExplicitWiring.tree f a b h (Classical.ofNonempty : X)).res
  · intros I _ f i j X _ _
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨b,rfl⟩
    cases b
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Singleton -/
/-!
# Singleton convention

Adapted from Schanuel.TensorPrice.Labels, colocation and empty sites.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

lemma res_lone {K S : Type} [Field K] [Subsingleton S]
    {x : Obj K S} (hx : x ≠ 0) (y : Obj K S) :
    x.Res y := by
  obtain ⟨r,rfl⟩ := y.exists_rep
  rcases isEmpty_or_nonempty S with _ | ⟨⟨a⟩⟩
  · by_cases hz : r.obj = 0
    · rw [hz]; exact .zero x
    obtain ⟨i,_⟩ := r.exists_ne hz
    exact .pure hx ((r.lay.pure_const (r.val i)).congr (fun _ =>
      congrArg r.val (r.lay.separate (by simp))))
  · have h : r.lay.At a r.val :=
      fun _ _ e => congrArg r.val (r.lay.separate (fun b => Subsingleton.elim a b ▸ e))
    exact .pure hx h.pure

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Rank -/
/-!
# Bounding by rank

Uses `Raw.format` of TensorPrice's shared-label calculus.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice

variable {K S J X : Type} [Field K]

open TensorClass

namespace Point

variable (φ : Point K S)

lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h

def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one

lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y

lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n

lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x

lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)

lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)

variable [Finite S] [Nonempty S]

lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩

def value : TensorClass K S →+* ℝ := φ.exists_value.choose

lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _

lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res

lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]

lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num

end Point

variable [Finite S] [Nonempty S]

lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl

lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))

lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)

lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩

lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)

theorem RankBounds.of_prerequisites : RankBounds := by
  intro K S _ _ _
  exact {
    zero := Nat.eq_zero_of_le_zero ((rank_iff ..).mpr (by rw [tensorClass_zero,Nat.cast_zero]))
    res := fun x n => by rw [rank_iff,← tensorClass_le,diag_fin]
    decomp := by
      intro X _ L t n
      simpa only [rank_iff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_one, pure_iff] using tensorClass_le_sum L t (fun _ : Fin n => 1)
    bounds := fun φ x => ⟨φ.one_le,φ.le_rank x⟩
    pure := by
      intro φ X _ L t ht hne
      rw [← Point.value_tensorClass, pure_tensorClass L t ht hne,map_one]
  }

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Powers -/
/-!
# Unbounded precision receipts

Away from number fields, the transaction argument gives
ordinary asymptotic comparison; indeed can descend this through
any field extension.

We keep the unbounded precision all the way through
Schanuel.TensorPrice.Mask's descent argument. Adapted from that file.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

open TensorClass Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)

namespace PowerComparison

-- Also compare duality argument in Tensor.Dual.Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Finite S] [Nonempty S] (σ : K →+* F) (nf : ¬ NumberField F)
include nf

lemma ticket {B : Set (Obj F S)}
    {c b : ℝ} {x y : Obj K S}
    (t : DualBound B c b (Obj.base σ x))
    (g : B ⊆ Obj.base σ '' {z | y.Res z}) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ b ∧ tensorClass x ≤ m * tensorClass y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W,n,m,h⟩ := t _ r.lay (fun i => σ (r.val i)) rfl
  have lift (w : W) : ∃ u : r.X → K, y.Res (Raw.of r.lay u).obj ∧ ∀ i, σ (u i) = w.val i := by
    obtain ⟨z,hz,e⟩ := g (m _ w.2)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ _ _ z e.symm
    exact ⟨_,hz,k⟩
  choose u hu e using lift
  obtain ⟨d,hd⟩ := span u r.val (by
    intro f k
    apply σ.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    refine h (fun i => σ (f i)) (fun _ g => (nf g).elim) (fun w hw => ?_)
    simpa [map_sum,e] using congrArg σ (k ⟨w,hw⟩))
  refine ⟨W.card,n,?_⟩
  have hx : tensorClass r.obj ≤ ∑ _w : W, tensorClass y :=
    (tensorClass_le_sum r.lay r.val _).mpr ⟨_,hd.symm,fun w =>
      tensorClass_le.mpr ((hu w).trans (res_scalar _ _ _))⟩
  simpa [nsmul_eq_mul] using hx

lemma powers {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y})
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (2 ^ ε) ^ n ∧ (tensorClass x)^n ≤ m * (tensorClass y)^n := by
  rw [← show (Obj.base σ) '' {y} = _ from Set.image_singleton] at h
  obtain ⟨D,_,g,t⟩ := (h.buy (Set.mem_singleton _)).mask
    ((Live.singleton hy).base σ) (receives_base σ) 1 one_pos ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add,← map_pow] at tn
  rw [← tensorClass_pow,← tensorClass_pow,← Real.rpow_mul_natCast (by positivity)]
  apply ticket σ nf tn
  refine (words_base σ g _).trans (Set.image_mono ?_)
  intro z hz
  obtain ⟨w,hw,hz⟩ := goods_of_word hz
  rw [Set.singleton_pow,Set.mem_singleton_iff] at hw
  exact hw ▸ hz

lemma compare (φ : Point K S) {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y}) :
    φ x ≤ φ y := by
  have le (ε : ℝ) (he : 0 < ε) : φ x ≤ 2 ^ ε * φ y := by
    obtain ⟨n,hn,m,hm,g⟩ := ((eventually_gt_atTop 0).and (powers σ nf hy h ε he)).exists
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) (φ.nonneg _))
    rw [mul_pow]
    have k := φ.monotone g
    rw [map_pow,map_mul,map_natCast,map_pow,Point.value_tensorClass,Point.value_tensorClass] at k
    exact k.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (φ.nonneg _) _))
  have cont : Continuous (fun ε : ℝ => (2:ℝ) ^ ε * φ y) := by fun_prop (disch := norm_num)
  simpa using ge_of_tendsto (cont.tendsto' (0:ℝ) _ rfl |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall le)

end PowerComparison

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Compactness -/
/-!
# Topology

Adapted from pointwise topology on TensorPrice prices in
Schanuel.TensorPrice.Basic.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

namespace Point

open Topology

variable {K S : Type} [Field K]

lemma continuous_eval (x) : Continuous (fun p : Point K S => p x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Point K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f := by
  exact continuous_induced_rng.mpr (continuous_pi h)

instance : T2Space (Point K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPoint p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPoint p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux (E : Set _) (hc : IsClosed E) (hs : {p | IsPoint p} ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (e _) continuous_const) (fun _ g => g.zero)
    one := aux {p | p 1 = 1} (isClosed_eq (e _) continuous_const) (fun _ g => g.one)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (e _)) (fun _ g => g.nonneg _)
    mul := fun x y =>
      aux {p | p (x*y) = p x * p y}
        (isClosed_eq (e _) ((e x).mul (e y))) (fun _ g => g.mul _ _)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x} (isClosed_le (e y) (e x)) (fun _ g => g.res hxy)
    direct := fun L t hr =>
      aux {p | p (Raw.of L (∑ j, t j)).obj = ∑ j, p (Raw.of L (t j)).obj}
        (isClosed_eq (e _) (continuous_finsetSum _ (fun _ _ => e _)))
        (fun _ g => g.direct L t hr)
  }

lemma compact [Finite S] [Nonempty S] : IsCompact {p : Obj K S → ℝ | IsPoint p} :=
  (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := tensorRank x))
    |>.of_isClosed_subset closed fun p hp _ _ =>
      ⟨hp.nonneg _,(show Point K S from ⟨p,hp⟩).le_rank _⟩

instance [Finite S] [Nonempty S] : CompactSpace (Point K S) := isCompact_iff_compactSpace.mp compact

end Point

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Comparison -/
/-!
# Spectral comparison and uniform approximation
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Proposition 3.1: compactness, strict comparison, and equality
of all possible joint evaluations after scalar extension. -/
class Spectral : Prop where
  compact (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    CompactSpace (Point K S)

  strict {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n)

  extension {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x

class PointApprox : Prop where
  approx {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (f : Point K S → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
      ∀ φ : Point K S, |(Real.logb 2 (φ x) - Real.logb 2 (φ y)) / m - f φ| ≤ ε

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.CompactApprox -/
/-!
# Logarithmic approximation on compact subsets of the spectrum
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Uniform density on any compact subset. -/
def CompactApprox : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (s : Set (Point K S)), IsCompact s →
    ∀ (f : s → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
        ∀ φ : s, |(Real.log (φ.val x) - Real.log (φ.val y)) / m - f φ| ≤ ε

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.LogApprox -/
/-!
# Log approximation

Instead of
sublattice, work directly with the algebra spanned by
the evaluations. (Even no denominator needed, using
log near 1.)
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

open TensorClass

namespace LogApprox

variable {K S : Type} [Field K] {A : Type*} (v : A → Point K S)

def Approximable (f : A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
    ∀ a, |Real.log (v a x) - Real.log (v a y) - f a| ≤ ε

lemma add {f g : A → ℝ} (hf : Approximable v f) (hg : Approximable v g) : Approximable v (f+g) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ (half_pos he)
  obtain ⟨x',y',hx',hy',h'⟩ := hg _ (half_pos he)
  refine ⟨_,_,mul_ne_zero hx hx',mul_ne_zero hy hy', fun a => ?_⟩
  rw [Point.mul,Point.mul,Real.log_mul ((v a).pos hx).ne' ((v a).pos hx').ne',
    Real.log_mul ((v a).pos hy).ne' ((v a).pos hy').ne',Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h a),abs_le.mp (h' a)]

lemma neg {f : A → ℝ} (hf : Approximable v f) : Approximable v (-f) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ he
  exact ⟨y,x,hy,hx,fun a => by rw [Pi.neg_apply,← abs_neg]; convert h a using 2; ring⟩

private lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]

variable [Finite S] [Nonempty S]

lemma basic_nn (x : Obj K S) (c : ℝ) (hc : 0 ≤ c) : Approximable v (fun a => c * v a x) := by
  intro ε he
  obtain ⟨n,m,hn,h⟩ := error (tensorRank x) c hc ε he
  have : NeZero n := ⟨hn.ne'⟩
  let y : Obj K S := (Raw.label K id (Fin n)).obj
  have hy : y ≠ 0 := Raw.label_ne _ _ _
  obtain ⟨z,hz⟩ := tensorClass_onto (tensorClass y + tensorClass x)
  have hz' : z ≠ 0 :=
    (tensorClass_le.mp (show tensorClass y ≤ tensorClass z by rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _))).ne hy
  refine ⟨_,_,pow_ne_zero m hz',pow_ne_zero m hy, fun a => ?_⟩
  have vy : (v a) y = n := by rw [← Point.value_tensorClass,diag_fin,map_natCast]
  rw [Point.pow,Point.pow,vy,← Point.value_tensorClass,hz,map_add,Point.value_tensorClass,vy,Point.value_tensorClass,
    Real.log_pow,Real.log_pow]
  exact h _ ((v a).nonneg _) ((v a).le_rank _)

lemma basic (x : Obj K S) (c : ℝ) : Approximable v (fun a => c * v a x) := by
  rcases le_total 0 c with h | h
  · exact basic_nn _ _ _ h
  · convert neg v (basic_nn v x _ (neg_nonneg.mpr h)) using 1
    ext; simp

lemma zero : Approximable v 0 := by
  convert basic v 1 0 using 1
  ext; simp

theorem all [TopologicalSpace A] [CompactSpace A]
    (hv : Continuous v) (hi : Function.Injective v)
    (f : A → ℝ) (hf : Continuous f) : Approximable v f := by
  let eval : Obj K S →* C(A,ℝ) := {
    toFun := fun x => ⟨fun a => v a x,(Point.continuous_eval x).comp hv⟩
    map_one' := ContinuousMap.ext fun a => (v a).2.one
    map_mul' := fun x y => ContinuousMap.ext fun a => (v a).mul x y
  }
  let B := Algebra.adjoin ℝ (MonoidHom.mrange eval : Set C(A,ℝ))
  have sep : B.SeparatesPoints := by
    intro a b hab
    obtain ⟨x,hx⟩ : ∃ x, v a x ≠ v b x := by
      by_contra! he
      exact hab (hi (Subtype.ext (funext he)))
    exact ⟨_,⟨eval x,Algebra.subset_adjoin ⟨x,rfl⟩,rfl⟩,hx⟩
  have ok (g) (hg : g ∈ B.toSubmodule) : ∀ c : ℝ, Approximable v (⇑(c • g)) := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact basic v x
    | zero => intro c; rw [smul_zero]; exact zero v
    | add x y _ _ ix iy => intro c; rw [smul_add]; exact add v (ix c) (iy c)
    | smul r x _ ix => intro c; rw [smul_smul]; exact ix _
  intro ε he
  obtain ⟨⟨g,hg⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      B sep f hf _ (half_pos he)
  obtain ⟨x,y,hx,hy,hxy⟩ := (show Approximable v g from one_smul ℝ g ▸ ok g hg 1) _ (half_pos he)
  refine ⟨x,y,hx,hy,fun a => ?_⟩
  have : |g a - f a| < ε/2 := h a
  exact (abs_sub_le _ (g a) _).trans
    ((add_le_add (hxy a) this.le).trans (add_halves _).le)

/-- A closed subset is detected just by two-object comparisons.
This gives separation by logarithmic prices. -/
theorem detect (φ : Point K S) (s : Set (Point K S)) (hs : IsClosed s)
    (h : ∀ (x y : Obj K S), x ≠ 0 → y ≠ 0 →
      (∀ ψ ∈ s, (ψ : Point K S) x ≤ ψ y) → φ x ≤ φ y) :
    φ ∈ s := by
  by_contra hφ
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr hφ)
  obtain ⟨x,y,hx,hy,k⟩ := all id continuous_id Function.injective_id
    (fun ψ => f ψ - 1/2) (f.continuous.sub continuous_const) (1/4) (by norm_num)
  simp only [id_eq,abs_le] at k
  have e := h x y hx hy (fun ψ hψ =>
    (Real.log_le_log_iff (ψ.pos hx) (ψ.pos hy)).mp
      (by linarith only [k ψ, show f ψ = 0 from h₀ hψ]))
  linarith only [k φ, show f φ = 1 from h₁ rfl, Real.log_le_log (φ.pos hx) e]

end LogApprox

theorem CompactApprox.of_prerequisites : CompactApprox := by
  intro K S _ _ _ s hs f hf ε he
  let := isCompact_iff_compactSpace.mp hs
  obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all _ continuous_subtype_val Subtype.val_injective f hf ε he
  exact ⟨x,y,1,hx,hy,Nat.one_pos,fun a => by simpa using h a⟩

theorem PointApprox.of_prerequisites : PointApprox where
  approx f hf ε he := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all id continuous_id Function.injective_id
      _ (hf.mul (continuous_const (y := Real.log 2))) _ (mul_pos he hl)
    refine ⟨x,y,1,hx,hy,Nat.one_pos, fun a => ?_⟩
    rw [Nat.cast_one,div_one,Real.logb,Real.logb,← sub_div,div_sub' hl.ne',
      abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm (Real.log _)]
    exact h a

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.FullWidth -/
/-!
# Full-width prices

The weak-to-strong upgrade (Tensor.Flat.Profile first establishes
it at the plane using word types; also compare Schanuel.ThermalPrice.DirectSum
in a related context), done here in the token semiring.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S X I J : Type} [Field K]

namespace Full

open TensorClass Filter

variable (p : Price K S)

def value : TensorClass K S →*₀ ℝ where
  toFun := Quotient.lift p.ρ fun _ _ h => le_antisymm (p.ρ_res h.2) (p.ρ_res h.1)
  map_one' := p.ρ_one
  map_zero' := p.ρ_zero
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact p.ρ_mul x y

lemma value_tensorClass (x) : value p (tensorClass x) = p.ρ x := rfl

lemma mono : Monotone (value p) := by
  intro x y h
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  exact p.ρ_res (tensorClass_le.mp h)

lemma nn (x) : 0 ≤ value p x := (map_zero (value p)).symm.le.trans (mono p (TensorClass.nonneg x))

lemma remove_linear {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1) * b^n) : a ≤ b := by
  by_contra! ba
  have ha := hb.trans_lt ba
  have h₁ := div_nonneg hb ha.le
  have h₂ := (div_lt_one ha).mpr ba
  obtain ⟨n, hn⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1))).exists
  rw [pow_one, ← add_one_mul, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha n)] at hn
  exact hn.not_ge (h n)

variable [Finite S] [Nonempty S]

lemma sandwich (hp : p.width id = 1) [Fintype J] [Nonempty J] (x : J → TensorClass K S) :
    value p (∑ j, x j) ≤ Fintype.card J * ∑ j, value p (x j) ∧
    ∑ j, value p (x j) ≤ Fintype.card J * value p (∑ j, x j) := by
  constructor
  · obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep x
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [hp,one_mul,rpow_bits,mul_comm,← value_tensorClass,← value_tensorClass,direct L t h] at hj
    simp only [ht] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => nn p _) (Finset.mem_univ j)) (by positivity))
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun _ hj =>
      mono p (Finset.single_le_sum (fun _ _ => TensorClass.nonneg _) hj))

lemma nat (hp : p.width id = 1) (n : ℕ) : value p n = n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← diag_fin,value_tensorClass,p.ρ_of (Raw.label_ne _ _ _),p.label,hp,one_mul,
      rpow_bits,Fintype.card_fin]

lemma add (hp : p.width id = 1) (x y : TensorClass K S) :
    value p (x+y) = value p x + value p y := by
  have pair (n : ℕ) :
      value p (x+y)^n ≤ (n+1) * (value p x + value p y)^n ∧
      (value p x + value p y)^n ≤ (n+1) * value p (x+y)^n := by
    rw [← map_pow,add_pow,add_pow,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [map_mul,map_pow,nat p hp,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      sandwich p hp (fun i : Fin (n+1) => x^i.val * y^(n-i.val) * (n.choose i.val : TensorClass K S))
  exact le_antisymm
    (remove_linear (add_nonneg (nn p _) (nn p _)) fun n => (pair n).1)
    (remove_linear (nn p _) fun n => (pair n).2)

lemma isPoint (hp : p.width id = 1) : IsPoint p.ρ where
  zero := p.ρ_zero
  one := p.ρ_one
  nonneg := p.nonneg_ρ
  mul := p.ρ_mul
  res := p.ρ_res
  direct L t h := by
    simp only [← value_tensorClass,direct L t h]
    exact map_sum (⟨⟨value p,map_zero _⟩,add p hp⟩ : TensorClass K S →+ ℝ) ..

end Full

namespace Full

variable (p : Price K S)

lemma log (x) : Real.logb 2 (p.ρ x) = p x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [p.ρ_of hx,Real.logb_rpow (by norm_num) (by norm_num)]

lemma scale (r : ℝ) (hr : 0 < r) (x) :
    (p.scale r hr.le).ρ x = p.ρ x ^ r := by
  by_cases hx : x = 0
  · simp [hx,Real.zero_rpow hr.ne']
  rw [Price.ρ_of _ hx,p.ρ_of hx, Price.scale_apply,mul_comm,
    Real.rpow_mul (by positivity)]

lemma pull {I : Type} (f : I → S) (x : Obj K I) :
    (p.pull f).ρ x = p.ρ (Obj.map f x) := by
  simp [Price.ρ,Obj.map_eq_zero]

section

variable [Finite S]

lemma collapsed (hw : p.width id = 0) (x) : p x = 0 := by
  obtain ⟨n,hn⟩ := (coin_large x).exists
  refine le_antisymm ((p.res hn).trans ?_) (p.nonneg x)
  rw [Price.pow,show p (coin K S) = 0 from hw,mul_zero]

def normalized (hw : 0 < p.width id) :=
  p.scale _ (inv_pos.mpr hw).le

lemma norm_width (hw) : (normalized p hw).width id = 1 :=
  inv_mul_cancel₀ hw.ne'

lemma norm_un (hw) (x) :
    p.width id * normalized p hw x = p x :=
  mul_inv_cancel_left₀ hw.ne' _

lemma scaled : Scaled (p : Obj K S → ℝ) := by
  cases isEmpty_or_nonempty S
  · exact Or.inl p.empty_sites
  rcases (p.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (collapsed p hw.symm)
  · refine Or.inr ⟨⟨_,isPoint _ (norm_width p hw)⟩,_,hw, fun x => ?_⟩
    rw [show Real.logb 2 _ = normalized p hw x from log _ x, norm_un]

open TensorClass in
lemma soft [Nonempty S] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (read : ∀ s, Reads L t s) :
    SoftEq (p.width id) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  unfold SoftEq
  split
  next hw =>
    simpa only [normalized,scale p _ (inv_pos.mpr hw)] using
      (isPoint _ (norm_width p hw)).direct L t read
  next h =>
    have z := le_antisymm (not_lt.mp h) (p.width_nonneg id)
    intro b
    constructor
    · exact fun e => ⟨(p.nonneg_ρ _).trans e,
        fun j => le_trans (p.ρ_res (tensorClass_le.mp (by
          rw [direct L t read]
          exact Finset.single_le_sum (fun i _ =>
            TensorClass.nonneg (tensorClass (Raw.of L (t i)).obj)) (Finset.mem_univ j)))) e⟩
    rintro ⟨hb,hb'⟩
    cases isEmpty_or_nonempty J
    · have hz : (Raw.of L (∑ j, t j)).obj = 0 :=
        Raw.obj_zero.mpr (show ∑ j, t j = 0 by simp)
      rwa [hz,p.ρ_zero]
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [z,zero_mul,Real.rpow_zero,mul_one] at hj
    exact hj.trans (hb' j)

end

lemma rates : IsRates (p : Obj K S → ℝ) :=
  fun _ => scaled (p.pull _)

lemma direct [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g) (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  let ι : Set.range g → S := Subtype.val
  let f := Function.invFun ι
  have hf : Function.LeftInverse f ι := Function.leftInverse_invFun Subtype.val_injective
  have hl : (L.map f).map ι = L := by
    rw [← Layout.map_comp]
    refine (L.map_congr ?_).trans L.map_id
    exact fun x hx => congrArg ι (hf ⟨x,supp hx⟩)
  have hr (a) : Reads (L.map f) t a := by
    have ha : Reads L t (ι a) := by
      obtain ⟨i,hi⟩ := a.2
      rw [show ι a = g i from hi.symm]
      exact read i
    exact fun j k x y hx hy e => ha j k x y hx hy (e _ (hf a))
  have e (u) : (p.pull ι).ρ (Raw.of (L.map f) u).obj = p.ρ (Raw.of L u).obj := by
    rw [pull]
    change p.ρ (Raw.of ((L.map f).map ι) u).obj = _
    rw [hl]
  have w : p.width ι = p.width g :=
    le_antisymm (p.width_mono (by simp [ι]; exact Set.Subset.rfl)) (p.width_mono (by simp [ι]; exact Set.Subset.rfl))
  simpa only [e,Price.width_pull,Function.comp_id,w] using soft (p.pull ι) _ _ hr

end Full

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.PriceImage -/
/-!
# Extending ordinary points by compact price slices

The two-object separation criterion for the compact slice of prices
of width one.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K F E S : Type} [Field K] [Field F] [Field E]

lemma base_id (x : Obj K S) : Obj.base (RingHom.id K) x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_base (σ : K →+* F) (τ : F →+* E) (x : Obj K S) :
    Obj.base τ (Obj.base σ x) = Obj.base (τ.comp σ) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_ne (σ : K →+* F) {x : Obj K S} (hx : x ≠ 0) : Obj.base σ x ≠ 0 :=
  mt (Obj.base_eq_zero σ x).mp hx

def Point.base (σ : K →+* F) (φ : Point F S) : Point K S :=
  ⟨fun x => φ (Obj.base σ x), {
    zero := by rw [map_zero,φ.2.zero]
    one := by rw [map_one,φ.2.one]
    nonneg := fun _ => φ.nonneg _
    res := fun h => φ.res (h.base σ)
    mul := fun _ _ => by rw [map_mul,Point.mul]
    direct := fun L t h => by
      change φ (Raw.of L (fun i => σ ((∑ j, t j) i))).obj = _
      rw [show (fun i => σ ((∑ j, t j) i)) = ∑ j, σ ∘ t j by ext; simp]
      exact φ.2.direct L _ (fun s j k x y hx hy => h s j k x y
        (by simpa using hx) (by simpa using hy))
  }⟩

-- As in TensorRate.Copy.UniformBounds (cf. PeriodRelations.P7.PBLineBase).
lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable

/-- An infinite field which is not a number field. -/
lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩

namespace Full

variable [Finite S]

/-- For nonzero x,y, width-one prices suffice. -/
lemma exchange {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : Price K S, p.width id = 1 → p.ρ x ≤ p.ρ y) :
    AsymptoticOrder {x} {y} := by
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton x) (.singleton hx) (Set.finite_singleton y)
    (.singleton hy)
  intro p z' e
  obtain rfl : z' = x := e
  refine ⟨_,Set.mem_singleton _,?_⟩
  rcases (p.width_nonneg id).eq_or_lt with z | hw
  · rw [collapsed p z.symm,collapsed p z.symm]
  · have t := h _ (norm_width p hw)
    rw [Price.ρ_of _ hx,Price.ρ_of _ hy,
      Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at t
    rw [← norm_un p hw,← norm_un p hw y]
    exact mul_le_mul_of_nonneg_left t hw.le

lemma compact_prices : IsCompact {p : Price K S | p.width id = 1} := by
  refine (Price.compact (fun _ _ => 1)).of_isClosed_subset
    (isClosed_eq (Price.continuous_eval _) continuous_const) ?_
  exact fun p h a b => (p.d_width id a b).trans (le_of_eq h)

variable [Nonempty S]

lemma priced (σ : K →+* F) (φ : Point K S)
    (h : ∀ x y : Obj K S, x ≠ 0 → y ≠ 0 →
      AsymptoticOrder {Obj.base σ x} {Obj.base σ y} → φ x ≤ φ y) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x := by
  let s := {p : Price F S | p.width id = 1}
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_prices
  let f (p : s) : Point K S := Point.base σ ⟨_, isPoint p.val p.prop⟩
  have cf : Continuous f := by
    apply Point.continuous_of
    intro x
    change Continuous (fun p : s => p.val.ρ (Obj.base σ x))
    by_cases z : Obj.base σ x = 0
    · simp [z]
      exact continuous_const
    simp_rw [Price.ρ_of _ z]
    exact continuous_const.rpow ((Price.continuous_eval _).comp continuous_subtype_val)
      fun _ => .inl (by norm_num)
  have hit : φ ∈ Set.range f := by
    refine LogApprox.detect φ _ (isCompact_range cf).isClosed ?_
    intro x y hx hy g
    exact h x y hx hy (exchange (base_ne σ hx) (base_ne σ hy)
      (fun p hp => g _ (Set.mem_range_self (⟨p,hp⟩ : s))))
  obtain ⟨p,rfl⟩ := hit
  exact ⟨_,p.prop,fun _ => rfl⟩

lemma priced_nf (σ : K →+* F) (nf : ¬ NumberField F) (φ : Point K S) :
    ∃ p : Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x :=
  priced σ φ (fun _ _ _ hy => PowerComparison.compare σ nf φ hy)

lemma extension (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x := by
  constructor
  · intro h
    obtain ⟨E,_,τ,nf,_⟩ := exists_big F
    obtain ⟨p,hp,hp'⟩ := priced_nf (τ.comp σ) nf (⟨f,h⟩ : Point K S)
    refine ⟨Point.base τ ⟨_, isPoint p hp⟩, fun x => ?_⟩
    change p.ρ (Obj.base τ _) = _
    rw [base_base]
    exact hp' x
  · rintro ⟨φ,hφ⟩
    rw [← funext hφ]
    exact (Point.base σ φ).prop

end Full

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Normalization -/
/-!
# Normalization

The pointwise price topology at fixed positive width is exactly the
spectrum topology.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

def Point.atWidth {K S : Type} [Field K] (φ : Point K S) (w : ℝ)
    (x : Obj K S) : ℝ :=
  w * Real.logb 2 (φ x)

class WidthScale : Prop where
  of_point {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) ∧
      φ.atWidth w (Raw.label K id (Fin 2)).obj = w

  collapsed {K S : Type} [Field K] [Finite S]
    (p : Rates K S) (h : p.width id ≤ 0) :
    ∀ x, p x = 0

  homeo (K S : Type) [Field K] [Finite S] [Nontrivial S]
    {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x

  rho {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (p : Price K S) :
    IsPoint p.ρ ↔ p.width id = 1

  ordinary {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (h : ¬ NumberField K)
    (φ : Point K S) :
    ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  notNF (K : Type) [RCLike K] : ¬ NumberField K

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.BaseChange -/
/-!
# From finite prices to all placements

In particular, for ordinary prices, we can work directly in the
TensorPrice API by first extending the field beyond number fields.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K F S T : Type} [Field K] [Field F]

/-- A lift through a field extension. -/
def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x

lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl

lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl

/-- Finite to global (adapted from `TensorPrice.extend_field`). -/
lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩

lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [Price.scale_apply,hp,← hq,Full.log]

lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec

lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.2.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.2.one,Real.logb_one,mul_zero]

lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩

lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq

lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)

lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.2.lift σ nf⟩

lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ

lemma PriceLift.rates {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) : IsRates p := by
  rw [← funext h]
  exact (Full.rates q).base σ

lemma PriceLift.pull {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) (f : T → S) :
    PriceLift σ (fun x => p (Obj.map f x)) (q.pull f) := by
  intro x; rw [Price.pull_apply,Obj.map_base,h]

lemma Rates.is_pull (p : Rates K S) (f : T → S) :
    IsRates (fun x => p (Obj.map f x)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := p.big
  exact (g.pull f).rates

lemma finite_rates [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p := by
  obtain ⟨E,_,σ,nf,_⟩ := exists_big K
  constructor
  · intro h
    obtain ⟨_,hq⟩ := h.lift σ nf
    exact hq.rates
  · intro h
    obtain ⟨q,hq⟩ := h.lift σ nf
    rw [← funext hq]
    exact (Full.scaled q).base σ

theorem PriceCorrespondence.of_prerequisites : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.2.lift _ h)
  lift σ h p := p.2.lift σ h
  base σ p := p.2.base σ
  pull := Rates.is_pull
  direct p L t g := Full.direct p L t g

instance : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})

variable [Finite S]

lemma Point.atWidth_rates (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) := by
  apply (finite_rates _).mp
  rcases hw.eq_or_lt with rfl|hw
  · exact Or.inl (fun _ => zero_mul _)
  exact Or.inr ⟨φ,w,hw,fun _ => rfl⟩

lemma Rates.collapsed (p : Rates K S) (h : p.width id ≤ 0) (x) : p x = 0 := by
  obtain ⟨_,_,_,_,_,q,g⟩ := p.big
  have le : q.width id ≤ 0 := (g.width id).le.trans h
  rw [← g]
  exact Full.collapsed q (le_antisymm le (q.width_nonneg id)) _

variable [Nonempty S]

lemma Point.bit_width (φ : Point K S) (w : ℝ) : φ.atWidth w (coin K S) = w := by
  rw [atWidth,φ.bit]; norm_num

open Topology in
lemma width_homeo {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x := by
  let f (φ : Point K S) : {p : Rates K S // p.width id = w} :=
    ⟨⟨_,φ.atWidth_rates hw.le⟩,φ.bit_width w⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    by_cases z : x = 0
    · simp [z,Point.atWidth,show ∀ φ : Point K S, φ 0 = 0 from fun φ => φ.2.zero]
      exact continuous_const
    exact continuous_const.mul (((Point.continuous_eval x).log
      (fun φ => (φ.pos z).ne')).div_const _)
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ e
      apply Subtype.ext
      funext x
      by_cases z : x = 0
      · rw [z,φ.2.zero,ψ.2.zero]
      have h : φ.atWidth w x = ψ.atWidth w x :=
        congrArg (fun p => p.val x) e
      have logeq := (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp
        (mul_left_cancel₀ hw.ne' h)
      exact Real.log_injOn_pos (φ.pos z) (ψ.pos z) logeq
    · rintro ⟨p,hp⟩
      change p (coin K S) = w at hp
      rcases (finite_rates _).mpr p.prop with h|⟨φ,a,_,g⟩
      · exact (hw.ne' (hp.symm.trans (h _))).elim
      · have ea : w = a := hp.symm.trans ((g _).trans (φ.bit_width a))
        refine ⟨φ,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
        change φ.atWidth w x = p x
        rw [ea]; exact (g x).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) cf,fun _ _ => rfl⟩

theorem WidthScale.of_prerequisites : WidthScale where
  of_point φ _ hw := ⟨φ.atWidth_rates hw,φ.bit_width _⟩
  collapsed := Rates.collapsed
  homeo _ _ _ _ _ _ hw := width_homeo hw
  rho {K S} _ _ _ p := by
    refine ⟨fun h => ?_, Full.isPoint p⟩
    change p (coin K S) = 1
    have b : p.ρ (coin K S) = 2 := Point.bit ⟨_,h⟩
    rw [← Full.log,b]; norm_num
  ordinary h φ := by simpa only [base_id] using Full.priced_nf (RingHom.id _) h φ
  notNF K _ := not_nf_real_card _ (algebraMap ℝ K).injective

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
