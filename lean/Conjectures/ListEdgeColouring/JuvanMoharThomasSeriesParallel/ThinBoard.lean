import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinShape

/-!
The edge-indexed model. We keep all hypotheses local to the active set,
so the ambient type of edges never has to change during induction.
-/

open Finset
namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

structure Edge (D : E → Sym2 V) (S : Finset E) (x y : V) (e : E) : Prop where
  mem : e ∈ S
  eq : D e = s(x,y)

def Link (D : E → Sym2 V) (S : Finset E) (x y : V) := ∃ e, Edge D S x y e

theorem Edge.link (h : Edge D S x y e) : Link D S x y := ⟨e,h⟩

theorem Edge.flip (h : Edge D S x y e) : Edge D S y x e :=
  ⟨h.mem,h.eq.trans Sym2.eq_swap⟩

theorem Edge.left (h : Edge D S x y e) : x ∈ D e :=
  Sym2.mem_iff_exists.mpr ⟨y,h.eq⟩

theorem Edge.right (h : Edge D S x y e) : y ∈ D e := h.flip.left

theorem Edge.diff (h : Edge D S x y e) (h' : Edge D S x z f) (ne : y ≠ z) : e ≠ f := by
  rintro rfl
  rcases Sym2.eq_iff.mp (h.eq.symm.trans h'.eq) with d | d
  · exact ne d.2
  exact ne (d.2.trans d.1)

theorem Link.rev (h : Link D S x y) : Link D S y x := by
  obtain ⟨e,he⟩ := h
  exact he.flip.link

theorem Link.up (h : Link D S x y) (h' : S ⊆ T) : Link D T x y := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,h' he.mem,he.eq⟩

def Proper (D : E → Sym2 V) (S : Finset E) (c : E → ℕ) :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f ∧ (∃ x, x ∈ D e ∧ x ∈ D f) → c e ≠ c f

structure Paint (D : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop where
  proper : Proper D S c
  fits : ∀ e ∈ S, c e ∈ L e

def Sol (D : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) :=
  ∃ c, Paint D S L c

def Supply (S : Finset E) (L : E → Finset ℕ) (k : ℕ) :=
  ∀ e ∈ S, k ≤ #(L e)

theorem Supply.sub (h : Supply S L k) (u : T ⊆ S) : Supply T L k :=
  fun e he => h e (u he)

theorem Paint.sub (p : Paint D S L c) (u : T ⊆ S) : Paint D T L c :=
  ⟨fun e he f hf => p.proper e (u he) f (u hf),fun e he => p.fits e (u he)⟩

variable [DecidableEq V]

def live (D : E → Sym2 V) (S : Finset E) := S.biUnion fun e => (D e).toFinset

def star (D : E → Sym2 V) (S : Finset E) (x : V) := S.filter fun e => x ∈ D e

theorem in_star : e ∈ star D S x ↔ e ∈ S ∧ x ∈ D e := mem_filter

theorem Edge.here (h : Edge D S x y e) : e ∈ star D S x := in_star.mpr ⟨h.mem,h.left⟩

theorem star_sub (h : T ⊆ S) (D : E → Sym2 V) (x : V) :
    star D T x ⊆ star D S x := fun _ he =>
  in_star.mpr ⟨h (in_star.mp he).1,(in_star.mp he).2⟩

theorem in_live : x ∈ live D S ↔ ∃ e ∈ S, x ∈ D e := by
  simp only [live,mem_biUnion,Sym2.mem_toFinset]

theorem Link.live_left (h : Link D S x y) : x ∈ live D S := by
  obtain ⟨e,he⟩ := h
  exact in_live.mpr ⟨e,he.mem,he.left⟩

theorem pick_other (h : e ∈ star D S x) : ∃ y, Edge D S x y e := by
  obtain ⟨me,mx⟩ := in_star.mp h
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp mx
  exact ⟨y,me,eq⟩

structure Board (D : E → Sym2 V) (S : Finset E) (k : ℕ) : Prop where
  loop : ∀ e ∈ S, ¬ (D e).IsDiag
  inj : Set.InjOn D ↑S
  safe : Safe (Link D S)
  bound : ∀ x, #(star D S x) ≤ k

theorem Board.graph (h : Board D S k) : Graph (Link D S) (live D S) := by
  refine ⟨fun _ _ r => r.rev,?_,fun _ _ r => r.live_left,?_⟩
  · rintro x ⟨e,he⟩
    exact h.loop e he.mem (by rw [he.eq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  intro x mx
  obtain ⟨e,me,ex⟩ := in_live.mp mx
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp ex
  exact ⟨y,e,me,eq⟩

theorem Board.sub (h : Board D S k) (u : T ⊆ S) : Board D T k :=
  ⟨fun e he => h.loop e (u he),fun _ he _ hf => h.inj (u he) (u hf),
    h.safe.mono (fun _ _ r => r.up u),
    fun x => (card_le_card (star_sub u D x)).trans (h.bound x)⟩

theorem Board.eq (h : Board D S k) (he : Edge D S x y e) (hf : Edge D S x y f) :
    e = f := h.inj he.mem hf.mem (he.eq.trans hf.eq.symm)

theorem Proper.bound (p : Proper D S c) (hc : #(S.image c) ≤ k) (x : V) :
    Finset.card (star D S x) ≤ k := by
  have hi : Set.InjOn c ↑(star D S x) := by
    intro e me f mf ef
    obtain ⟨ae,be⟩ := in_star.mp me
    obtain ⟨af,bf⟩ := in_star.mp mf
    exact Classical.byContradiction fun ne => p e ae f af ⟨ne,x,be,bf⟩ ef
  rw [← card_image_of_injOn hi]
  exact (card_le_card (image_subset_image (filter_subset _ _))).trans hc

theorem Board.low (h : Board D S k) (lo : ¬ Wide (Link D S) (live D S) x) :
    Finset.card (star D S x) ≤ 2 := by
  by_contra! hi
  obtain ⟨a,ma,b,mb,t,mt,ab,at',bt⟩ := two_lt_card.mp hi
  obtain ⟨y,ey⟩ := pick_other ma
  obtain ⟨z,ez⟩ := pick_other mb
  obtain ⟨w,ew⟩ := pick_other mt
  refine lo (wide_three ey.link.rev.live_left ez.link.rev.live_left ew.link.rev.live_left
    ey.link ez.link ew.link (fun e => ab ?_) (fun e => at' ?_) (fun e => bt ?_))
  · subst z
    exact h.eq ey ez
  · subst w
    exact h.eq ey ew
  subst w
  exact h.eq ez ew

theorem Board.cover {A : Finset V} (h : Board D S k) (ho : Only (Link D S) x A)
    (ok : ∀ y ∈ A, ∃ e ∈ F, Edge D S x y e) : star D S x ⊆ F := by
  intro e me
  obtain ⟨y,ey⟩ := pick_other me
  obtain ⟨f,mf,fy⟩ := ok y ((ho y).mp ey.link)
  exact (h.eq ey fy).symm ▸ mf

theorem Board.one (h : Board D S k) (ho : Only (Link D S) x {y}) (he : Edge D S x y e) :
    Finset.card (star D S x) ≤ 1 := by
  have sub : star D S x ⊆ {e} := h.cover ho (by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨e,mem_singleton_self _,he⟩)
  exact (card_le_card sub).trans (card_singleton _).le

variable [DecidableEq E]

theorem Board.two (h : Board D S k) (ho : Two (Link D S) x y z)
    (he : Edge D S x y e) (hf : Edge D S x z f) :
    star D S x ⊆ {e,f} := by
  apply h.cover ho.only
  simp only [mem_insert,mem_singleton]
  rintro _ (rfl|rfl)
  · exact ⟨e,Or.inl rfl,he⟩
  exact ⟨f,Or.inr rfl,hf⟩

theorem Board.triple (h : Board D S 3) (he : Edge D S x y e) (hf : Edge D S x z f)
    (hg : Edge D S x w g) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    star D S x = {e,f,g} := by
  symm
  apply eq_of_subset_of_card_le
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro he.here ⟨hf.here,hg.here⟩
  exact (h.bound x).trans (card_eq_three.mpr
    ⟨e,f,g,he.diff hf yz,he.diff hg yw,hf.diff hg zw,rfl⟩).ge

theorem Board.three (h : Board D S k) (ho : Only (Link D S) x {y,z,w}) :
    Finset.card (star D S x) ≤ 3 := by
  obtain ⟨e,he⟩ := (ho y).mpr (by simp)
  obtain ⟨f,hf⟩ := (ho z).mpr (by simp)
  obtain ⟨g,hg⟩ := (ho w).mpr (by simp)
  have sub : star D S x ⊆ {e,f,g} := by
    apply h.cover ho
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨e,by simp,he⟩
    · exact ⟨f,by simp,hf⟩
    exact ⟨g,by simp,hg⟩
  exact (card_le_card sub).trans card_le_three

end ThinGraph

namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

variable [DecidableEq V] {A B U : Finset V} {R : V → V → Prop}

theorem Chunk.spread (h : Chunk R A) (P : V → Prop)
    (step : ∀ x ∈ A, ∀ y ∈ A, R x y → (P x ↔ P y)) :
    ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y := by
  induction h with
  | atom x => simp
  | @join a b _ _ e ia ib =>
    obtain ⟨x,hx,y,hy,r⟩ := e
    have ax := ia (fun _ mu _ mv => step _ (mem_union_left b mu) _ (mem_union_left b mv)) x hx
    have by' := ib (fun _ mu _ mv => step _ (mem_union_right a mu) _ (mem_union_right a mv)) y hy
    have xy := step x (mem_union_left b hx) y (mem_union_right a hy) r
    have reach (u) (hu : u ∈ a ∪ b) : P x ↔ P u := by
      rcases mem_union.mp hu with m | m
      · exact ax u m
      exact xy.trans (by' u m)
    exact fun a ma b mb => (reach a ma).symm.trans (reach b mb)

def Bridge (D : E → Sym2 V) (S : Finset E) (A B : Finset V) :=
  ∃ e ∈ S, (∃ x ∈ A, x ∈ D e) ∧ (∃ y ∈ B, y ∈ D e)

omit [DecidableEq V] in
theorem Across.bridge (h : Across (Link D S) A B) : Bridge D S A B := by
  obtain ⟨x,hx,y,hy,e,he⟩ := h
  exact ⟨e,he.mem,⟨x,hx,he.left⟩,y,hy,he.right⟩

theorem Chunk.cut (h : Chunk (Link D S) A) (su : U ⊆ A) (nu : U.Nonempty) (ne : U ≠ A) :
    Bridge D S U (A \ U) := by
  by_contra bad
  have step (x) (mx : x ∈ A) (y) (my : y ∈ A) (r : Link D S x y) : x ∈ U ↔ y ∈ U := by
    constructor
    · intro hx
      by_contra hy
      exact bad (Across.bridge ⟨x,hx,y,mem_sdiff.mpr ⟨my,hy⟩,r⟩)
    intro hy
    by_contra hx
    exact bad (Across.bridge ⟨y,hy,x,mem_sdiff.mpr ⟨mx,hx⟩,r.rev⟩)
  obtain ⟨x,hx⟩ := nu
  exact ne (Subset.antisymm su (fun y hy =>
    (h.spread (· ∈ U) step x (su hx) y hy).mp hx))

def Model (D : E → Sym2 V) (S : Finset E) :=
  ∃ B : Fin 4 → Finset V,
    (∀ i, B i ⊆ live D S ∧ (B i).Nonempty ∧ ∀ W ⊆ B i, W.Nonempty → W ≠ B i →
      Bridge D S W (B i \ W)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Bridge D S (B i) (B j))

theorem safe_of_no_model (h : ¬ Model D S) : Safe (Link D S) := by
  intro t p q
  by_contra! high
  obtain ⟨u,sub,c4⟩ := exists_subset_card_eq (s := t) (n := 4) high
  let g := (u.equivFinOfCardEq c4).symm
  let B := fun i => (g i).val
  have mem (i) : B i ∈ t := sub (g i).property
  have inj : Function.Injective B :=
    fun _ _ eq => g.injective (Subtype.ext eq)
  have ac (i j) (ne : i ≠ j) := q _ (mem i) _ (mem j) (inj.ne ne)
  refine h ⟨B,?_,fun i j ne => p.sep _ (mem i) _ (mem j) (inj.ne ne),
    fun i j ne => (ac i j ne).bridge⟩
  intro i
  have ha := p.ok _ (mem i)
  refine ⟨?_,ha.nonempty,fun _ => ha.cut⟩
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨x,hx,_,_,r⟩ := ac i j ne.symm
  have step : ∀ a ∈ B i, ∀ b ∈ B i, Link D S a b → (a ∈ live D S ↔ b ∈ live D S) :=
    fun _ _ _ _ e => ⟨fun _ => e.rev.live_left,fun _ => e.live_left⟩
  exact fun y hy => (ha.spread (· ∈ live D S) step x hx y hy).mp r.live_left

theorem inj_of_simple (hs : ∀ e ∈ S, #(S.filter (fun f => D f = D e)) = 1) :
    Set.InjOn D ↑S := by
  intro e he f hf ef
  exact card_le_one.mp (hs f hf).le e (mem_filter.mpr ⟨he,ef⟩) f (mem_filter.mpr ⟨hf,rfl⟩)

end ThinGraph
