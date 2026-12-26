import Conjectures.AntimagicGraphs.RegularGraphsComplete
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-! Interpret a bipartite simple graph as a finite incidence board. -/
namespace BAM

open Finset

def Strong {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
    ∀ u v : V, G.degree u < G.degree v →
      (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e)

def Lower : Prop :=
  ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    [Nonempty X] [Nonempty Y] [Nonempty E] {s t : ℕ} (B : Board X Y E s t),
    2 ≤ s → s < t → B.Solved

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Sides (s t : ℕ) where
  X : Finset V
  Y : Finset V
  sep : Disjoint X Y
  cover : X ∪ Y = univ
  degX : ∀ x ∈ X, G.degree x = s
  degY : ∀ y ∈ Y, G.degree y = t
  noX : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  noY : ∀ x ∈ Y, ∀ y ∈ Y, ¬G.Adj x y

namespace Sides

variable {G} {s t : ℕ} (C : Sides G s t)

lemma partition (v : V) : v ∈ C.X ∨ v ∈ C.Y :=
  mem_union.mp (C.cover.symm ▸ mem_univ v)

lemma vertex (v : V) : (∃ x : C.X, (x : V) = v) ∨ ∃ y : C.Y, (y : V) = v := by
  rcases C.partition v with h|h
  · exact Or.inl ⟨⟨v,h⟩,rfl⟩
  · exact Or.inr ⟨⟨v,h⟩,rfl⟩

lemma cross (x : C.X) (y : C.Y) : (x : V) ≠ (y : V) := by
  intro he
  exact disjoint_left.mp C.sep x.property (he.symm ▸ y.property)

lemma endpoints (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ x : C.X, ∃ y : C.Y, e = s((x : V),(y : V)) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := G.mem_edgeSet.mp he
    rcases C.partition x with hx|hx <;> rcases C.partition y with hy|hy
    · exact (C.noX x hx y hy h).elim
    · exact ⟨⟨x,hx⟩,⟨y,hy⟩,rfl⟩
    · exact ⟨⟨y,hy⟩,⟨x,hx⟩,Sym2.eq_swap⟩
    · exact (C.noY x hx y hy h).elim

noncomputable def left (e : G.edgeFinset) : C.X :=
  (C.endpoints _ (SimpleGraph.mem_edgeFinset.mp e.property)).choose

noncomputable def right (e : G.edgeFinset) : C.Y :=
  (C.endpoints _ (SimpleGraph.mem_edgeFinset.mp e.property)).choose_spec.choose

lemma edge_eq (e : G.edgeFinset) : (e : Sym2 V) = s((C.left e : V),(C.right e : V)) :=
  (C.endpoints _ (SimpleGraph.mem_edgeFinset.mp e.property)).choose_spec.choose_spec

lemma left_iff (x : C.X) (e : G.edgeFinset) : C.left e = x ↔ (x : V) ∈ (e : Sym2 V) := by
  rw [C.edge_eq e, Sym2.mem_iff, or_iff_left (C.cross x _)]
  exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩

lemma right_iff (y : C.Y) (e : G.edgeFinset) : C.right e = y ↔ (y : V) ∈ (e : Sym2 V) := by
  rw [C.edge_eq e, Sym2.mem_iff, or_iff_right (C.cross _ y).symm]
  exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩

lemma inc_image (v : V) (p : G.edgeFinset → Prop) [DecidablePred p]
    (hp : ∀ e, p e ↔ v ∈ (e : Sym2 V)) :
    (univ.filter p).image Subtype.val = G.incidenceFinset v := by
  ext e
  rw [SimpleGraph.mem_incidenceFinset, mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨SimpleGraph.mem_edgeFinset.mp i.property, (hp i).mp (mem_filter.mp hi).2⟩
  · intro h
    let i : G.edgeFinset := ⟨e,SimpleGraph.mem_edgeFinset.mpr h.1⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(hp i).mpr h.2⟩,rfl⟩

lemma inc_card (v : V) (p : G.edgeFinset → Prop) [DecidablePred p]
    (hp : ∀ e, p e ↔ v ∈ (e : Sym2 V)) : (univ.filter p).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v, ← inc_image v p hp,
    card_image_of_injective _ Subtype.val_injective]

noncomputable def board : Board C.X C.Y G.edgeFinset s t where
  L := C.left
  R := C.right
  inj := by
    intro e i hl hr
    apply Subtype.ext
    rw [C.edge_eq e, C.edge_eq i, hl, hr]
  left_deg x := (inc_card _ _ (C.left_iff x)).trans (C.degX x x.property)
  right_deg y := (inc_card _ _ (C.right_iff y)).trans (C.degY y y.property)

end Sides
end BAM

namespace BAM.Sides

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : ℕ} (C : Sides G s t)

lemma regular_case (h : G.IsRegularOfDegree s) (hs : 2 ≤ s) : Strong G := by
  obtain ⟨f,hf,hi⟩ := Conjectures.AntimagicGraphs.RegularGraphsComplete V G s hs h
  refine ⟨f,hf,hi,?_⟩
  intro u v huv
  rw [h u, h v] at huv
  exact (lt_irrefl _ huv).elim

lemma lift_labels (f : G.edgeFinset → ℕ)
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card ↥G.edgeFinset))) :
    ∃ l : Sym2 V → ℕ, Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      ∀ e : G.edgeFinset, l e = f e := by
  rw [Fintype.card_coe] at hf
  let l := fun e : Sym2 V => if h : e ∈ G.edgeFinset then f ⟨e,h⟩ else 0
  have he (e : G.edgeFinset) : l e = f e := by unfold l; rw [dite_eq_left e.property]
  refine ⟨l,⟨?_,?_,?_⟩,he⟩
  · intro e h
    let i : G.edgeFinset := ⟨e,SimpleGraph.mem_edgeFinset.mpr h⟩
    change l i ∈ _
    rw [he]
    exact hf.1 (Set.mem_univ _)
  · intro e h e' h' hh
    let i : G.edgeFinset := ⟨e,SimpleGraph.mem_edgeFinset.mpr h⟩
    let i' : G.edgeFinset := ⟨e',SimpleGraph.mem_edgeFinset.mpr h'⟩
    change l i = l i' at hh
    rw [he,he] at hh
    exact congrArg Subtype.val (hf.2.1 (Set.mem_univ _) (Set.mem_univ _) hh)
  · intro n hn
    obtain ⟨e,_,hh⟩ := hf.2.2 hn
    exact ⟨e,SimpleGraph.mem_edgeFinset.mp e.property,(he e).trans hh⟩

lemma strong_of_board (hlt : s < t) (h : C.board.Solved) : Strong G := by
  obtain ⟨f,hf,hL,hR,hw⟩ := h
  obtain ⟨l,hl,he⟩ := lift_labels f hf
  let S := fun v : V => ∑ e ∈ G.incidenceFinset v, l e
  have hx (x : C.X) : S x = ∑ e with C.board.L e = x, f e := by
    unfold S
    rw [← inc_image _ _ (C.left_iff x), sum_image Subtype.val_injective.injOn]
    exact sum_congr rfl fun i _ => he i
  have hy (y : C.Y) : S y = ∑ e with C.board.R e = y, f e := by
    unfold S
    rw [← inc_image _ _ (C.right_iff y), sum_image Subtype.val_injective.injOn]
    exact sum_congr rfl fun i _ => he i
  have hxy (x : C.X) (y : C.Y) : S x < S y := by rw [hx, hy]; exact hw x y
  refine ⟨l, hl, ?_, ?_⟩
  · intro u v hu
    change S u = S v at hu
    rcases C.vertex u with ⟨x,rfl⟩|⟨y,rfl⟩ <;> rcases C.vertex v with ⟨x',rfl⟩|⟨y',rfl⟩
    · rw [hx,hx] at hu
      exact congrArg Subtype.val (hL hu)
    · exact ((hxy _ _).ne hu).elim
    · exact ((hxy _ _).ne hu.symm).elim
    · rw [hy,hy] at hu
      exact congrArg Subtype.val (hR hu)
  · intro u v hu
    rcases C.vertex u with ⟨x,rfl⟩|⟨y,rfl⟩ <;> rcases C.vertex v with ⟨x',rfl⟩|⟨y',rfl⟩
    · rw [C.degX _ x.property, C.degX _ x'.property] at hu
      omega
    · exact hxy x y'
    · rw [C.degY _ y.property, C.degX _ x'.property] at hu
      omega
    · rw [C.degY _ y.property, C.degY _ y'.property] at hu
      omega

include C in
lemma strong (lower : Lower) (hs : 2 ≤ s) (ht : s ≤ t) : Strong G := by
  rcases ht.eq_or_lt with he|hlt
  · apply regular_case (s := s) _ hs
    intro v
    exact (C.partition v).elim (C.degX v) (fun h => (C.degY v h).trans he.symm)
  by_cases hem : IsEmpty V
  · exact regular_case (fun v => (hem.false v).elim) hs
  have hv : Nonempty V := not_isEmpty_iff.mp hem
  obtain ⟨v⟩ := hv
  have hd : 0 < G.degree v := by
    rcases C.partition v with h|h
    · rw [C.degX v h]; omega
    · rw [C.degY v h]; omega
  rw [← G.card_incidenceFinset_eq_degree] at hd
  obtain ⟨e,he⟩ := card_pos.mp hd
  let i : G.edgeFinset := ⟨e,SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp he).1⟩
  let : Nonempty ↥G.edgeFinset := ⟨i⟩
  let : Nonempty ↥C.X := ⟨C.left i⟩
  let : Nonempty ↥C.Y := ⟨C.right i⟩
  exact C.strong_of_board hlt (lower C.board hs hlt)

end BAM.Sides

/-! Identify the two classes and the degrees of a once-subdivided regular
simple graph, including transport along an arbitrary graph isomorphism. -/
namespace BAM.Divided

open Finset

variable {m : ℕ} (H : SimpleGraph (Fin m))

abbrev Edge := {p : Fin m × Fin m // H.Adj p.1 p.2 ∧ p.1 < p.2}
abbrev Extra := Edge H × Fin 1
abbrev Vertex := Fin m ⊕ Extra H

def graph : SimpleGraph (Vertex H) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl u, .inr (p, i) => (p.1.1 = u ∧ i.val = 0) ∨ (p.1.2 = u ∧ i.val = 0)
    | _, _ => False

lemma across (u : Fin m) (p : Extra H) :
    (graph H).Adj (.inl u) (.inr p) ↔ p.1.1.1 = u ∨ p.1.1.2 = u := by
  simp [graph, SimpleGraph.fromRel_adj]

lemma no_left (u v : Fin m) : ¬(graph H).Adj (.inl u) (.inl v) := by
  simp [graph, SimpleGraph.fromRel_adj]

lemma no_right (p q : Extra H) : ¬(graph H).Adj (.inr p) (.inr q) := by
  simp [graph, SimpleGraph.fromRel_adj]

def other (u : Fin m) : Vertex H → Fin m
  | .inl _ => u
  | .inr p => if p.1.1.1 = u then p.1.1.2 else p.1.1.1

lemma adjacent (u : Fin m) (w : Vertex H) (hw : (graph H).Adj (.inl u) w) :
    H.Adj u (other H u w) := by
  cases w with
  | inl v => exact (no_left H _ _ hw).elim
  | inr p =>
    have ha := p.1.property.1
    have hh := (across H _ _).mp hw
    rw [other]
    split
    · rename_i he
      rwa [← he]
    · rename_i he
      rw [← hh.resolve_left he]
      exact ha.symm

lemma right_unique (u : Fin m) (p q : Extra H)
    (hp : (graph H).Adj (.inl u) (.inr p)) (hq : (graph H).Adj (.inl u) (.inr q))
    (he : other H u (.inr p) = other H u (.inr q)) : p = q := by
  have ha := (across H _ _).mp hp
  have hb := (across H _ _).mp hq
  have hl := p.1.property.2
  have hr := q.1.property.2
  apply Prod.ext _ (Subsingleton.elim _ _)
  apply Subtype.ext
  simp only [other] at he
  apply Prod.ext <;> split_ifs at he <;> omega

lemma all_adjacent (u v : Fin m) (h : H.Adj u v) :
    ∃ w : Vertex H, (graph H).Adj (.inl u) w ∧ other H u w = v := by
  rcases lt_or_gt_of_ne h.ne with h₁|h₂
  · let p : Extra H := (⟨(u,v),h,h₁⟩,0)
    exact ⟨.inr p, (across H _ _).mpr (.inl rfl), by simp [other,p]⟩
  · let p : Extra H := (⟨(v,u),h.symm,h₂⟩,0)
    exact ⟨.inr p, (across H _ _).mpr (.inr rfl), by simp [other,p,h₂.ne]⟩

variable [DecidableRel H.Adj] [DecidableRel (graph H).Adj]

lemma degree_left (u : Fin m) : (graph H).degree (.inl u) = H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_bij (fun w _ => other H u w)
  · intro w hw
    exact (H.mem_neighborFinset _ _).mpr
      (adjacent H u w (((graph H).mem_neighborFinset _ _).mp hw))
  · intro w hw z hz he
    have ha := ((graph H).mem_neighborFinset _ _).mp hw
    have hb := ((graph H).mem_neighborFinset _ _).mp hz
    cases w with
    | inl v => exact (no_left H _ _ ha).elim
    | inr p =>
      cases z with
      | inl v => exact (no_left H _ _ hb).elim
      | inr q => exact congrArg Sum.inr (right_unique H _ _ _ ha hb he)
  · intro v hv
    obtain ⟨w, hw, he⟩ := all_adjacent H u v ((H.mem_neighborFinset _ _).mp hv)
    exact ⟨w, ((graph H).mem_neighborFinset _ _).mpr hw, he⟩

lemma degree_right (p : Extra H) : (graph H).degree (.inr p) = 2 := by
  have he : (graph H).neighborFinset (.inr p) = {.inl p.1.1.1, .inl p.1.1.2} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    cases w with
    | inl u =>
      rw [SimpleGraph.adj_comm, across]
      simp [eq_comm]
    | inr q => simp [no_right H p q]
  have hn : (Sum.inl p.1.1.1 : Vertex H) ≠ .inl p.1.1.2 :=
    fun h => p.1.property.2.ne (Sum.inl.inj h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  simp [hn]

lemma sides {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : H.IsRegularOfDegree d) (e : G ≃g graph H) : Nonempty (Sides G 2 d) := by
  classical
  let X := univ.filter fun x => ∃ p, e x = Sum.inr p
  let Y := univ.filter fun y => ∃ u, e y = Sum.inl u
  refine ⟨⟨X,Y,?_,?_,?_,?_,?_,?_⟩⟩
  · apply disjoint_left.mpr
    intro v hx hy
    obtain ⟨p,hp⟩ := (mem_filter.mp hx).2
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    exact Sum.inr_ne_inl (hp.symm.trans hu)
  · apply eq_univ_of_forall
    intro v
    cases he : e v with
    | inl u => exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,u,he⟩))
    | inr p => exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,p,he⟩))
  · intro v hx
    obtain ⟨p,hp⟩ := (mem_filter.mp hx).2
    rw [← e.degree_eq v, hp, degree_right]
  · intro v hy
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    rw [← e.degree_eq v, hu, degree_left, h u]
  · intro v hv w hw hadj
    obtain ⟨p,hp⟩ := (mem_filter.mp hv).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hw).2
    exact no_right H p q (by rw [←hp,←hq]; exact e.map_adj_iff.mpr hadj)
  · intro v hv w hw hadj
    obtain ⟨u,hu⟩ := (mem_filter.mp hv).2
    obtain ⟨t,ht⟩ := (mem_filter.mp hw).2
    exact no_left H u t (by rw [←hu,←ht]; exact e.map_adj_iff.mpr hadj)

end BAM.Divided

namespace BAM

theorem finish (lower : ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty X] [Nonempty Y] [Nonempty E]
    {s t : ℕ} (B : Board X Y E s t), 2 ≤ s → s < t → B.Solved) : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsStronglyAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
        ∀ u v : V, G.degree u < G.degree v →
          (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e)
  let IsBiregularBipartite : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (s t : ℕ) (X Y : Finset V),
        2 ≤ s ∧ s ≤ t ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        (∀ x ∈ X, G.degree x = s) ∧ (∀ y ∈ Y, G.degree y = t) ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
  let subdivOne {W : Type} (R : W → W → Prop) : SimpleGraph (W ⊕ ({ p : W × W // R p.1 p.2 } × Fin 1)) :=
    SimpleGraph.fromRel fun a b => match a, b with
      | .inl u, .inr (p, i) => (p.1.1 = u ∧ i.val = 0) ∨ (p.1.2 = u ∧ i.val = 0)
      | _, _ => False
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsStronglyAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ (m d : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        2 ≤ d ∧ H.IsRegularOfDegree d ∧
        Nonempty (G ≃g subdivOne (fun u v : Fin m => H.Adj u v ∧ u < v))) →
      IsStronglyAntimagic G)) := by
  constructor
  · rintro V _ _ G _ ⟨s,t,X,Y,hs,ht,hsep,hcov,hX,hY,hxx,hyy⟩
    let D : Sides G s t := ⟨X,Y,hsep,hcov,hX,hY,hxx,hyy⟩
    exact D.strong lower hs ht
  constructor
  · rintro V _ _ G _ ⟨s,t,X,Y,hs,ht,hsep,hcov,hX,hY,hxx,hyy⟩
    let D : Sides G s t := ⟨X,Y,hsep,hcov,hX,hY,hxx,hyy⟩
    obtain ⟨f,hf,hi,_⟩ := D.strong lower hs ht
    exact ⟨f,hf,hi⟩
  · rintro V _ _ G _ ⟨m,d,H,hH,hd,hr,⟨e⟩⟩
    classical
    have iso : G ≃g Divided.graph H := by
      convert e using 1
      ext x y
      cases x <;> cases y <;> rfl
    obtain ⟨D⟩ := Divided.sides H hr iso
    exact D.strong lower le_rfl hd

end BAM
