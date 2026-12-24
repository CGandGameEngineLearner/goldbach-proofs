import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinMerge
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinFigures

/-!
Completing the triangle reduction and the strong induction.
The edge-indexed theorem works for arbitrary ambient edge types, finite
active graphs, and lists with at least k colors.
-/

open Finset
namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}
variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem Edge.ready {a : ℕ} (he : Edge D S x y e) (ma : a ∈ L e)
    (freeX : ∀ f ∈ star D T x, a ≠ c f)
    (freeY : ∀ f ∈ star D T y, a ≠ c f) :
    a ∈ pool D T L c e := by
  refine in_pool.mpr ⟨ma,?_⟩
  rintro f mf ⟨u,ue,uf⟩
  rw [he.eq,Sym2.mem_iff] at ue
  rcases ue with rfl | rfl
  · exact freeX f (in_star.mpr ⟨mf,uf⟩)
  exact freeY f (in_star.mpr ⟨mf,uf⟩)

omit [DecidableEq E] [DecidableEq V] in
theorem free_one {a : ℕ} (hs : S ⊆ {e}) (ne : a ≠ c e) :
    ∀ f ∈ S, a ≠ c f := by
  intro f mf
  rwa [mem_singleton.mp (hs mf)]

theorem Board.ear_finish {r : V} (h : Board D S 3) (ih : Smaller V S 3)
    (hl : Supply S L 3) (tv : Two (Link D S) v w u)
    (a1 : Edge D S w v i) (a2 : Edge D S u v j) (a3 : Edge D S w u g)
    (p : Stubs D (S \ {i,j,g}) w u z r e f) : Sol D S L := by
  have su := remove_strict (F := {i,j,g}) a1.mem (mem_insert_self ..)
  have clear : star D (S \ {i,j,g}) v = ∅ :=
    star_clear ((h.two tv a1.flip a2.flip).trans (by simp [insert_subset_iff]))
  obtain ⟨c,q,b,mb,t,mt,a,ma,be,tf,ae,af,bt,ba,ta⟩ :=
    p.boundary h ih su a3.link (by decide) (hl.sub su.1) _ _ _
      (hl _ a1.mem) (hl _ a2.mem) (hl _ a3.mem)
  have bi := a1.ready mb (free_one p.singleL be) (by simp [clear])
  have tj := a2.ready mt (free_one p.singleR tf) (by simp [clear])
  have ag := a3.ready ma (free_one p.singleL ae) (free_one p.singleR af)
  refine q.finish [(i,b),(j,t),(g,a)] ?_ ?_ ?_
  · simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨b,by simp⟩
    · exact ⟨t,by simp⟩
    exact ⟨a,by simp⟩
  · simp [bi,tj,ag]
  simp [List.pairwise_cons,or_imp,forall_and]
  exact ⟨⟨.inl bt,.inl ba⟩,.inl ta⟩

theorem Board.ear_three {r : V} (h : Board D S 3) (ih : Smaller V S 3)
    (hl : Supply S L 3) (tv : Two (Link D S) v w u) (wu : Link D S w u)
    (wz : Link D S w z) (ur : Link D S u r)
    (zv : z ≠ v) (zu : z ≠ u) (rv : r ≠ v) (rw' : r ≠ w) : Sol D S L := by
  obtain ⟨i,a1⟩ := tv.left.rev
  obtain ⟨j,a2⟩ := tv.right.rev
  obtain ⟨g,a3⟩ := wu
  obtain ⟨e,he⟩ := wz
  obtain ⟨f,hf⟩ := ur
  have vw := h.graph.ne tv.left
  have vu := h.graph.ne tv.right
  have w3 := h.triple a1 a3 he vu zv.symm zu.symm
  have u3 := h.triple a2 a3.flip hf vw rv.symm rw'.symm
  have ej : e ≠ j := by
    rintro rfl
    have m := he.left
    rw [a2.eq,Sym2.mem_iff] at m
    exact m.elim tv.ne vw.symm
  have fi : f ≠ i := by
    rintro rfl
    have m := hf.left
    rw [a1.eq,Sym2.mem_iff] at m
    exact m.elim tv.ne.symm vu.symm
  apply h.ear_finish (r := r) (z := z) (e := e) (f := f) ih hl tv a1 a2 a3
  refine ⟨⟨mem_sdiff.mpr ⟨he.mem,?_⟩,he.eq⟩,⟨mem_sdiff.mpr ⟨hf.mem,?_⟩,hf.eq⟩,
    ?_,?_,rw'.symm,zu.symm,tv.ne⟩
  · simp [he.diff a1 zv,ej,he.diff a3 zu]
  · simp [fi,hf.diff a2 rv,hf.diff a3.flip rw']
  · rw [star_trim,w3]
    intro l ml
    simp only [mem_sdiff,mem_insert,mem_singleton] at ml ⊢
    tauto
  rw [star_trim,u3]
  intro l ml
  simp only [mem_sdiff,mem_insert,mem_singleton] at ml ⊢
  tauto

theorem Board.ear (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (hk : 3 ≤ k) (tv : Two (Link D S) v w u) (wu : Link D S w u)
    (zv : z ≠ v) (zu : z ≠ u) (ho : Only (Link D S) w {v,u,z}) : Sol D S L := by
  have dv := h.low (tv.low _)
  rcases hk.eq_or_lt with eq | big
  · subst k
    by_cases wide : Wide (Link D S) (live D S) u
    · obtain ⟨r,_,ur,rv,rw'⟩ := wide v w
      exact h.ear_three ih hl tv wu ((ho _).mpr (by simp)) ur zv zu rv rw'
    exact h.greedy ih hl tv.right (by have := h.low wide; omega)
  exact h.greedy ih hl tv.left (by have := h.three ho; omega)

theorem Board.step (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (hk : 3 ≤ k) : Sol D S L := by
  rcases S.eq_empty_or_nonempty with nil | ⟨e,me⟩
  · subst S
    exact ⟨fun _ => 0,by constructor <;> simp [Proper]⟩
  obtain ⟨x,y,ex⟩ := pair_ends (D e)
  have ne : (live D S).Nonempty := ⟨x,(Edge.mk me ex).link.live_left⟩
  cases h.graph.shape h.safe ne with
  | leaf x y ho =>
    obtain ⟨f,hf⟩ := (ho y).mpr (mem_singleton_self _)
    exact h.greedy ih hl hf.link (by have := h.one ho hf; have := h.bound y; omega)
  | bond x y r lo lo' =>
    exact h.greedy ih hl r (by have := h.low lo; have := h.low lo'; omega)
  | twins _ _ _ _ ne t t' => exact h.square ih hl ne t t'
  | ear _ _ _ _ t wu zv zu ho => exact h.ear ih hl hk t wu zv zu ho
  | bow _ _ _ _ _ tv tb wu wa ua ub va vb ho =>
    exact h.bow ih hl tv tb wu wa ua ub va vb ho

/-- List edge coloring with at least max{3, Δ} available colors. -/
theorem Board.solve (h : Board D S k) (hl : Supply S L k) (hk : 3 ≤ k) :
    Sol D S L := by
  induction S using Finset.strongInductionOn generalizing D L with
  | _ S ih =>
    apply h.step _ hl hk
    intro T su G J ht hj
    exact ih _ su ht hj

end ThinGraph
