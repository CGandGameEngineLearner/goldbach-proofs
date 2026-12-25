import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Aperture
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Surrounding frames and bottlenecks

The graph argument uses two different separation conditions. A low frame
must separate the pivot from one entire source. A high frame can instead
meet a source, in which case we start a new arm there. This includes a
maximizing path whose endpoint is the pivot.
-/

noncomputable section
open Set SimpleGraph

namespace Peres.Frame

variable {V : Type*} {G : SimpleGraph V} {A B F : Set V} {u v w x : V}

/-- A walk constrained to the allowed vertices. -/
def Linked (G : SimpleGraph V) (Q : V → Prop) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ z ∈ p.support, Q z

namespace Linked

variable {Q R : V → Prop}

theorem refl (hu : Q u) : Linked G Q u u :=
  ⟨.nil, by simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using hu⟩

theorem symm (h : Linked G Q u v) : Linked G Q v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz => hp z (by simpa only [Walk.support_reverse,
    List.mem_reverse] using hz)⟩

theorem trans (h : Linked G Q u v) (k : Linked G Q v w) : Linked G Q u w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨p.append q, fun z hz => ((p.mem_support_append_iff q).mp hz).elim (hp z) (hq z)⟩

theorem mono (h : Linked G Q u v) (hQR : ∀ y, Q y → R y) : Linked G R u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun y hy => hQR y (hp y hy)⟩

theorem of_adj (h : G.Adj u v) (hu : Q u) (hv : Q v) : Linked G Q u v := by
  refine ⟨h.toWalk, ?_⟩
  simp [hu, hv]

theorem simple (h : Linked G Q u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, Q z := by
  classical
  obtain ⟨p, hp⟩ := h
  exact ⟨p.bypass, p.bypass_isPath, fun z hz => hp z (p.support_bypass_subset_support hz)⟩

end Linked

/-- Internal connectedness of the discrete frame. -/
def Chain (G : SimpleGraph V) (F : Set V) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, Linked G (· ∈ F) u v

/-- Every walk from this source to the given point visits the frame. -/
def Cut (G : SimpleGraph V) (F A : Set V) (x : V) : Prop :=
  ∀ a ∈ A, ∀ p : G.Walk a x, ∃ z ∈ p.support, z ∈ F

/-- The source meets the frame or is separated from the point by it. -/
def Contacts (G : SimpleGraph V) (F A : Set V) (x : V) : Prop :=
  (A ∩ F).Nonempty ∨ Cut G F A x

/-- A cut catches every walk *through* the given point from either side. -/
theorem hit_of_cut (hcut : Cut G F A x ∨ Cut G F B x)
    (hu : u ∈ A) (hv : v ∈ B) (p : G.Walk u v) (hx : x ∈ p.support) :
    ∃ z ∈ p.support, z ∈ F := by
  obtain ⟨q, r, rfl⟩ := p.mem_support_iff_exists_append.mp hx
  rcases hcut with ha | hb
  · obtain ⟨z, hz, hf⟩ := ha u hu q
    exact ⟨z, q.support_subset_support_append_left r hz, hf⟩
  · obtain ⟨z, hz, hf⟩ := hb v hv r.reverse
    exact ⟨z, q.support_subset_support_append_right r
      (by simpa only [Walk.support_reverse, List.mem_reverse] using hz), hf⟩

/-- If only the last vertex of a simple arm can be bad, truncate it at
a frame hit. The other case allows a new starting vertex in the source. -/
theorem attach_arm {Q : V → Prop} (hF : ∀ y ∈ F, Q y) (hx : ¬Q x)
    (hA : Contacts G F A x) (hu : u ∈ A)
    {p : G.Walk u x} (hp : p.IsPath) (hq : ∀ z ∈ p.support, z ≠ x → Q z) :
    ∃ a ∈ A, ∃ y ∈ F, Linked G Q a y := by
  classical
  rcases hA with ⟨y, hy, hyF⟩ | hcut
  · exact ⟨y, hy, y, hyF, Linked.refl (hF y hyF)⟩
  · obtain ⟨y, hy, hyF⟩ := hcut u hu p
    have hxy : x ≠ y := fun e => hx (e.symm ▸ hF y hyF)
    refine ⟨u, hu, y, hyF, p.takeUntil y hy, fun z hz =>
      hq z (p.support_takeUntil_subset_support hy hz) ?_⟩
    rintro rfl
    exact Walk.endpoint_notMem_support_takeUntil hp hy hxy hz

/-- Join the truncated arms through the connected frame, then erase
loops. The result is an admissible simple path and every vertex is good. -/
theorem bypass {Q : V → Prop} (hchain : Chain G F) (hF : ∀ y ∈ F, Q y)
    (hx : ¬Q x) (hA : Contacts G F A x) (hB : Contacts G F B x)
    (hu : u ∈ A) (hv : v ∈ B) {p : G.Walk u v} (hp : p.IsPath) (hxp : x ∈ p.support)
    (hq : ∀ z ∈ p.support, z ≠ x → Q z) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ s : G.Walk a b, s.IsPath ∧ ∀ z ∈ s.support, Q z := by
  obtain ⟨q, r, hq', hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hxp
  obtain ⟨a, ha, y, hy, h₁⟩ := attach_arm hF hx hA hu hq' (fun z hz =>
    hq z (q.support_subset_support_append_left r hz))
  obtain ⟨b, hb, t, ht, h₂⟩ := attach_arm hF hx hB hv hr.reverse (fun z hz =>
    hq z (q.support_subset_support_append_right r
      (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)))
  have hmid := (hchain y hy t ht).mono hF
  exact ⟨a, ha, b, hb, ((h₁.trans hmid).trans h₂.symm).simple⟩

/-! ## The actual finite family of simple paths -/

/-- The sources can be joined, allowing coincident endpoints. -/
def Joins (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, Nonempty (G.Walk u v)

def vertexSet (p : G.Walk u v) : {s : Finset V // s.Nonempty} := by
  classical
  exact ⟨p.support.toFinset, u, List.mem_toFinset.mpr p.start_mem_support⟩

@[simp] theorem mem_vertexSet {p : G.Walk u v} :
    w ∈ (vertexSet p).val ↔ w ∈ p.support := by
  classical
  exact List.mem_toFinset

def supports (G : SimpleGraph V) (A B : Set V) : Set {s : Finset V // s.Nonempty} :=
  {s | ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.IsPath ∧ vertexSet p = s}

section Finite

variable [Finite V]

/-- Instantiate the max-min problem from the aperture calculation with all
simple paths between the two sources. Equal supports have equal minima. -/
def family (h : Joins G A B) : PathFamily V where
  paths := (supports G A B).toFinite.toFinset
  nonempty := by
    classical
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := h
    exact ⟨vertexSet p.bypass, ((supports G A B).toFinite.mem_toFinset).mpr
      ⟨a, ha, b, hb, p.bypass, p.bypass_isPath, rfl⟩⟩

theorem mem_family (h : Joins G A B) {s : {s : Finset V // s.Nonempty}} :
    s ∈ (family h).paths ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ vertexSet p = s :=
  (supports G A B).toFinite.mem_toFinset

/-- The chosen pivot lies on a maximizing simple path. Ties are allowed. -/
theorem path_at_level (h : Joins G A B) (f : V → ℝ) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧
      (family h).pivot f ∈ p.support ∧ ∀ z ∈ p.support, (family h).level f ≤ f z := by
  obtain ⟨s, hs, he⟩ := ((family h).pivot_spec f).2
  obtain ⟨a, ha, b, hb, p, hp, hps⟩ := (mem_family h).mp s.property
  rw [← hps] at hs he
  exact ⟨a, ha, b, hb, p, hp, mem_vertexSet.mp hs,
    fun z hz => he.le.trans (PathFamily.floorValue_le f (mem_vertexSet.mpr hz))⟩

/-- A crossing walk certifies a lower bound for the max-min score. -/
theorem level_lower (h : Joins G A B) {f : V → ℝ} {k : ℝ}
    (hu : u ∈ A) (hv : v ∈ B) (hpath : Linked G (fun z => k ≤ f z) u v) :
    k ≤ (family h).level f := by
  obtain ⟨p, hp, hgood⟩ := hpath.simple
  have hm := (mem_family h (s := vertexSet p)).mpr ⟨u, hu, v, hv, p, hp, rfl⟩
  exact (Finset.le_inf' (vertexSet p).property f (fun z hz =>
    hgood z (mem_vertexSet.mp hz))).trans ((family h).floorValue_le_level f hm)

/-- A low cut between the sources certifies an upper bound. -/
theorem level_upper (h : Joins G A B) {f : V → ℝ} {k : ℝ}
    (hcut : ∀ v ∈ B, Cut G F A v) (hlow : ∀ z ∈ F, f z ≤ k) :
    (family h).level f ≤ k := by
  obtain ⟨a, ha, b, hb, p, _, _, hgood⟩ := path_at_level h f
  obtain ⟨z, hz, hzF⟩ := hcut b hb a ha p
  exact (hgood z hz).trans (hlow z hzF)

/-- A frame separating the pivot from a source must reach the pivot level.
This is the obstruction argument and requires no uniqueness assumption. -/
theorem obstruction (h : Joins G A B) (f : V → ℝ)
    (hcut : Cut G F A ((family h).pivot f) ∨ Cut G F B ((family h).pivot f)) :
    ∃ z ∈ F, (family h).level f ≤ f z := by
  obtain ⟨a, ha, b, hb, p, _, hx, hgood⟩ := path_at_level h f
  obtain ⟨z, hz, hzF⟩ := hit_of_cut hcut ha hb p hx
  exact ⟨z, hzF, hgood z hz⟩

/-- A connected frame accessible from both arms must dip to the pivot level.
Otherwise the bypass gives a strictly better admissible simple path. -/
theorem no_high_frame (h : Joins G A B) (f : V → ℝ) (hf : Function.Injective f)
    (hchain : Chain G F) (hA : Contacts G F A ((family h).pivot f))
    (hB : Contacts G F B ((family h).pivot f)) :
    ∃ z ∈ F, f z ≤ (family h).level f := by
  by_contra! hhigh
  obtain ⟨a, ha, b, hb, p, hp, hx, hgood⟩ := path_at_level h f
  have he := (family h).level_eq_pivot f
  have hstrict : ∀ z ∈ p.support, z ≠ (family h).pivot f → (family h).level f < f z :=
    fun z hz hne => lt_of_le_of_ne (hgood z hz) (fun e => hne (hf (e.symm.trans he)))
  obtain ⟨a', ha', b', hb', q, hq, hq'⟩ := bypass
    (Q := fun z => (family h).level f < f z) hchain hhigh (not_lt.mpr he.ge) hA hB ha hb hp hx hstrict
  have hm := (mem_family h (s := vertexSet q)).mpr ⟨a', ha', b', hb', q, hq, rfl⟩
  exact (not_lt.mpr ((family h).floorValue_le_level f hm))
    ((Finset.lt_inf'_iff (vertexSet q).property).mpr fun z hz => hq' z (mem_vertexSet.mp hz))

/-- Deterministic localization used before passage to a weak limit.
The first cut bounds the level. A second, lower cut excludes pivots
outside the region. -/
theorem localize (h : Joins G A B) {f : V → ℝ} {k K : ℝ} {I O R : Set V}
    (hu : u ∈ A) (hv : v ∈ B) (hpath : Linked G (fun z => k ≤ f z) u v)
    (hinner : ∀ b ∈ B, Cut G I A b) (hI : ∀ z ∈ I, f z ≤ K)
    (houter : ∀ y ∉ R, Cut G O A y ∨ Cut G O B y) (hO : ∀ z ∈ O, f z < k) :
    k ≤ (family h).level f ∧ (family h).level f ≤ K ∧ (family h).pivot f ∈ R := by
  have hl := level_lower h hu hv hpath
  refine ⟨hl, level_upper h hinner hI, ?_⟩
  by_contra hout
  obtain ⟨z, hz, hge⟩ := obstruction h f (houter _ hout)
  exact (hO z hz).not_ge (hl.trans hge)

/-- The three deterministic path bounds at the two endpoints of the
aperture interval. This form feeds the product-law calculation. -/
theorem frameBounds_of_cuts (hj : Joins G A B) {h g : V → ℝ} {L : ℝ} {I O R : Set V}
    (hu : u ∈ A) (hv : v ∈ B)
    (hpath : Linked G (fun z => -L - 1 ≤ apertureScore h g (1/2) z) u v)
    (hinner : ∀ b ∈ B, Cut G I A b)
    (hI : ∀ z ∈ I, apertureScore h g (1/4) z ≤ L + 1)
    (houter : ∀ y ∉ R, Cut G O A y ∨ Cut G O B y)
    (hO : ∀ z ∈ O, apertureScore h g (1/4) z ≤ -2*L - 9) :
    (family hj).frameBounds h g R L := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hgood⟩ := hpath.simple
    exact ⟨vertexSet p, (mem_family hj).mpr ⟨u, hu, v, hv, p, hp, rfl⟩,
      fun z hz => hgood z (mem_vertexSet.mp hz)⟩
  · intro s hs
    obtain ⟨a, ha, b, hb, p, _, rfl⟩ := (mem_family hj).mp hs
    obtain ⟨z, hz, hzI⟩ := hinner b hb a ha p
    exact ⟨z, mem_vertexSet.mpr hz, hI z hzI⟩
  · rintro s hs ⟨x, hx, hR⟩
    obtain ⟨a, ha, b, hb, p, _, rfl⟩ := (mem_family hj).mp hs
    obtain ⟨z, hz, hzO⟩ := hit_of_cut (houter x hR) ha hb p (mem_vertexSet.mp hx)
    exact ⟨z, mem_vertexSet.mpr hz, hO z hzO⟩

end Finite

/-! ## Discretizing continua

The intersection graph of closed centered squares is the eight-neighbor
graph. Using the union of pixels along an arm avoids any need to choose a
parametrized path on the separating continuum.
-/

variable {Y : Type*} [TopologicalSpace Y]

/-- Separation of two regions by a set, tested on connected subsets. -/
def Separates (C I O : Set Y) : Prop :=
  ∀ U : Set Y, IsPreconnected U → (U ∩ I).Nonempty → (U ∩ O).Nonempty → (U ∩ C).Nonempty

theorem Separates.symm {C I O : Set Y} (h : Separates C I O) : Separates C O I :=
  fun U hu ho hi => h U hu hi ho

/-- Closed connected pixels with designated centers. They need cover only
the continuum being discretized. -/
structure Pixels (V Y : Type*) [TopologicalSpace Y] where
  center : V → Y
  cell : V → Set Y
  mem : ∀ v, center v ∈ cell v
  closed : ∀ v, IsClosed (cell v)
  connected : ∀ v, IsPreconnected (cell v)

namespace Pixels

variable (P : Pixels V Y) {C I O : Set Y}

def graph : SimpleGraph V where
  Adj a b := a ≠ b ∧ (P.cell a ∩ P.cell b).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def hits (C : Set Y) : Set V := {v | (P.cell v ∩ C).Nonempty}

def Covers (C : Set Y) : Prop := ∀ y ∈ C, ∃ v, y ∈ P.cell v

/-- Pixels meeting a connected set form a connected graph. If reachability
split them into two classes, their closed unions would meet on that set,
providing an edge across the split. -/
theorem chain [Finite V] (hc : IsPreconnected C) (hcov : P.Covers C) :
    Chain P.graph (P.hits C) := by
  intro a ha b hb
  let S : Set V := {v | Linked P.graph (· ∈ P.hits C) a v}
  have haS : a ∈ S := Linked.refl ha
  by_contra hnot
  have hbS : b ∈ Sᶜ := hnot
  have hcover : C ⊆ (⋃ i ∈ S, P.cell i) ∪ (⋃ i ∈ Sᶜ, P.cell i) := by
    intro y hy
    obtain ⟨v, hv⟩ := hcov y hy
    by_cases hvS : v ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨v, hvS, hv⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, hvS, hv⟩)
  obtain ⟨s, hs, hsc⟩ := ha
  obtain ⟨t, ht, htc⟩ := hb
  obtain ⟨y, hy, hleft, hright⟩ := isPreconnected_closed_iff.mp hc _ _
    (S.toFinite.isClosed_biUnion fun i _ => P.closed i)
    ((Sᶜ).toFinite.isClosed_biUnion fun i _ => P.closed i) hcover
    ⟨s, hsc, mem_iUnion₂.mpr ⟨a, haS, hs⟩⟩ ⟨t, htc, mem_iUnion₂.mpr ⟨b, hbS, ht⟩⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hleft
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hright
  have hadj : P.graph.Adj i j := ⟨fun e => hj (e ▸ hi), y, hyi, hyj⟩
  have hlink : Linked P.graph (· ∈ P.hits C) a i := hi
  exact hj (hlink.trans (Linked.of_adj hadj ⟨y, hyi, hy⟩ ⟨y, hyj, hy⟩))

/-- Thickening a walk by its pixels gives a connected witness containing
both endpoint pixels and using no other pixels. -/
theorem region (p : P.graph.Walk u v) :
    ∃ U : Set Y, IsPreconnected U ∧ P.cell u ⊆ U ∧ P.cell v ⊆ U ∧
      ∀ y ∈ U, ∃ z ∈ p.support, y ∈ P.cell z := by
  induction p with
  | @nil a =>
    exact ⟨P.cell a, P.connected a, Subset.rfl, Subset.rfl,
      fun y hy => ⟨a, Walk.start_mem_support _, hy⟩⟩
  | @cons a b c hab p ih =>
    obtain ⟨U, hc, hb, hc', hU⟩ := ih
    obtain ⟨t, hta, htb⟩ := hab.2
    refine ⟨P.cell a ∪ U, IsPreconnected.union t hta (hb htb) (P.connected a) hc,
      subset_union_left, hc'.trans subset_union_right, ?_⟩
    rintro y (hy | hy)
    · exact ⟨a, Walk.start_mem_support _, hy⟩
    · obtain ⟨z, hz, hyz⟩ := hU y hy
      exact ⟨z, p.support_subset_support_cons hab hz, hyz⟩

/-- A continuum separating the pivot's region from a whole source gives
a discrete cut. -/
theorem cut (hsep : Separates C I O) (hx : P.center x ∈ I) (ha : A ⊆ P.center ⁻¹' O) :
    Cut P.graph (P.hits C) A x := by
  intro a hA p
  obtain ⟨U, hc, hua, hux, hU⟩ := P.region p
  obtain ⟨y, hy, hyC⟩ := hsep U hc ⟨_, hux (P.mem x), hx⟩ ⟨_, hua (P.mem a), ha hA⟩
  obtain ⟨z, hz, hyz⟩ := hU y hy
  exact ⟨z, hz, y, hyz, hyC⟩

/-- Transfer pointwise bounds from a continuum to all the pixels meeting
it. The oscillation bound is local to the continuum. -/
theorem transfer {f : V → ℝ} {g : Y → ℝ} {e : ℝ}
    (hosc : ∀ v, ∀ y ∈ P.cell v, y ∈ C → |f v - g y| ≤ e)
    {v : V} (hv : v ∈ P.hits C) :
    ∃ y ∈ C, g y - e ≤ f v ∧ f v ≤ g y + e := by
  obtain ⟨y, hy, hyC⟩ := hv
  obtain ⟨hl, hu⟩ := abs_le.mp (hosc v y hy hyC)
  exact ⟨y, hyC, by linarith, by linarith⟩

end Pixels

/-! ## A source may straddle a frame -/

section Sources

open Metric Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C D I O U : Set E}

/-- Extend a connected arm from a point of a convex source to a distant
interior point. If the arm missed the frame, the extension meets it in
the interior of the source, even if the endpoint was on its boundary. -/
theorem source_dichotomy (hsep : Separates C I O)
    (hD : Convex ℝ D) (hfar : (interior D ∩ O).Nonempty)
    (hu : IsPreconnected U) (hi : (U ∩ I).Nonempty) (ha : (U ∩ D).Nonempty) :
    (U ∩ C).Nonempty ∨ (C ∩ interior D).Nonempty := by
  obtain ⟨a, hau, had⟩ := ha
  obtain ⟨b, hbd, hbo⟩ := hfar
  have hconn := IsPreconnected.union a hau (left_mem_segment ℝ a b) hu
    (convex_segment a b).isPreconnected
  obtain ⟨y, hy, hyC⟩ := hsep _ hconn (hi.mono (inter_subset_inter_left _ subset_union_left))
    ⟨b, Or.inr (right_mem_segment ℝ a b), hbo⟩
  rcases hy with hy | hy
  · exact Or.inl ⟨y, hy, hyC⟩
  · rw [← insert_endpoints_openSegment] at hy
    rcases hy with rfl | rfl | hy
    · exact Or.inl ⟨_, hau, hyC⟩
    · exact Or.inr ⟨_, hyC, hbd⟩
    · exact Or.inr ⟨y, hyC,
        hD.openSegment_closure_interior_subset_interior (subset_closure had) hbd hy⟩

namespace Pixels

variable (P : Pixels V E)

/-- Each point of a pixel lies within the indicated distance of its center. -/
def Fine (δ : ℝ) : Prop := ∀ v, ∀ y ∈ P.cell v, dist (P.center v) y < δ

/-- A fixed interior contact is seen by some source vertex. -/
def Resolves (C D : Set E) : Prop :=
  (C ∩ interior D).Nonempty → ((P.center ⁻¹' D) ∩ P.hits C).Nonempty

omit [NormedSpace ℝ E] in
/-- This conclusion holds eventually for a fixed frame and source.
The witness in the open source is chosen before the mesh is refined. -/
theorem eventually_resolves {ι : Type*} {W : ι → Type*} {l : Filter ι}
    (P : ∀ i, Pixels (W i) E) (C D : Set E)
    (hc : ∀ᶠ i in l, (P i).Covers C) (hf : ∀ δ > 0, ∀ᶠ i in l, (P i).Fine δ) :
    ∀ᶠ i in l, (P i).Resolves C D := by
  by_cases h : (C ∩ interior D).Nonempty
  · obtain ⟨y, hyC, hyD⟩ := h
    obtain ⟨δ, hδ, hy⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyD)
    filter_upwards [hc, hf δ hδ] with i hcov hfine
    obtain ⟨v, hv⟩ := hcov y hyC
    exact fun _ => ⟨v, hy (Metric.mem_ball.mpr (hfine v y hv)), y, hv, hyC⟩
  · exact Eventually.of_forall (fun _ h' => (h h').elim)

/-- The precise alternative needed to attach either arm, including a
zero-length arm. -/
theorem contacts (hsep : Separates C I O)
    (hD : Convex ℝ D) (hfar : (interior D ∩ O).Nonempty)
    (hr : P.Resolves C D) (hx : P.center x ∈ I) :
    Contacts P.graph (P.hits C) (P.center ⁻¹' D) x := by
  by_cases h : (C ∩ interior D).Nonempty
  · exact Or.inl (hr h)
  right
  intro a ha p
  obtain ⟨U, hu, hua, hux, hU⟩ := P.region p
  obtain ⟨y, hy, hyC⟩ := (source_dichotomy hsep hD hfar hu ⟨_, hux (P.mem x), hx⟩
    ⟨_, hua (P.mem a), ha⟩).resolve_right h
  obtain ⟨z, hz, hyz⟩ := hU y hy
  exact ⟨z, hz, y, hyz, hyC⟩

end Pixels

/-- A sufficiently small band cannot enclose all of a source disk.
Only a distant interior point is needed, uniformly in the band center. -/
theorem disk_far [Nontrivial E] (c z : E) {r d : ℝ} (hr : 0 ≤ r) (hd : 2*r < d) :
    (interior (closedBall c d) ∩ (closedBall z r)ᶜ).Nonempty := by
  have hd' : 0 < d := by linarith
  rw [interior_closedBall c hd'.ne']
  by_cases hc : c ∈ closedBall z r
  · obtain ⟨w, hw⟩ := exists_norm_eq E (show 0 ≤ (2*r + d)/2 by linarith)
    have he : dist (w + c) c = (2*r + d)/2 := by
      rw [dist_eq_norm, add_sub_cancel_right, hw]
    refine ⟨w + c, Metric.mem_ball.mpr (by linarith), fun h => ?_⟩
    have hzc : dist z c ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hc
    linarith [dist_triangle (w + c) z c, mem_closedBall.mp h]
  · exact ⟨c, mem_ball_self hd', hc⟩

omit [NormedSpace ℝ E] in
/-- At least one source disk lies entirely beyond a sufficiently small band. -/
theorem one_disk_outside (a b z : E) {r d : ℝ} (hgap : 2*d + 2*r < dist a b) :
    closedBall a d ⊆ (closedBall z r)ᶜ ∨ closedBall b d ⊆ (closedBall z r)ᶜ := by
  by_cases ha : closedBall a d ⊆ (closedBall z r)ᶜ
  · exact Or.inl ha
  right
  obtain ⟨u, hua, huz⟩ := Set.not_subset.mp ha
  have hu : dist u z ≤ r := mem_closedBall.mp (not_not.mp huz)
  have hau : dist a u ≤ d := by rw [dist_comm]; exact mem_closedBall.mp hua
  intro v hvb hvz
  have hzv : dist z v ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hvz
  linarith [dist_triangle a u b, dist_triangle u z b, dist_triangle z v b, mem_closedBall.mp hvb]

end Sources

/-! ## The coarse constraint at one scale -/

section Algebra

variable {b h g H G B L : ℝ}

/-- The absolute value in the score costs at most the absolute error
in the transverse coordinate. -/
theorem transverse_error (hb : b ∈ Icc (0 : ℝ) 1) (g G : ℝ) :
    abs (b * |g| - b * |G|) ≤ |g - G| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (abs_abs_sub_abs_le_abs_sub g G)

/-- Moving either from the harmonic part to the center average or from
the center average to the marked point costs at most twice the error. -/
theorem score_error (hb : b ∈ Icc (0 : ℝ) 1) (hh : |h - H| ≤ B) (hg : |g - G| ≤ B) :
    |(h - b * |g|) - (H - b * |G|)| ≤ 2 * B := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [transverse_error hb g G])

/-- Local score comparison for a positive frame. The local fields are
the subtracted terms, so the harmonic errors can be read off directly. -/
theorem positive_score {u v : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hh : |h - u - H| ≤ B) (hg : |g - v - G| ≤ B)
    (hl : |v| - L ≤ u) :
    H - b * |G| - 2 * B - L ≤ h - b * |g| := by
  have ht := transverse_error hb g (g - v)
  rw [sub_sub_cancel] at ht
  linarith [(abs_le.mp (score_error hb hh hg)).1, (abs_le.mp ht).2]

/-- The negative frame uses the opposite side of the same absolute-value
estimate, so cancellation in the transverse field is also covered. -/
theorem negative_score {u v : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hh : |h - u - H| ≤ B) (hg : |g - v - G| ≤ B)
    (hl : |v| - L ≤ -u) :
    h - b * |g| ≤ H - b * |G| + 2 * B + L := by
  have ht := transverse_error hb g (g - v)
  rw [sub_sub_cancel] at ht
  linarith [(abs_le.mp (score_error hb hh hg)).2, (abs_le.mp ht).1]

end Algebra

/-- Pointwise (G) on the two fixed frames, and comparison of the two
harmonic remainders with the two coarse averages. -/
structure Control {E : Type*} (Cpos Cneg : Set E) (h g u v : E → ℝ) (H G B L : ℝ) : Prop where
  pos : ∀ y ∈ Cpos, |v y| - L ≤ u y
  neg : ∀ y ∈ Cneg, |v y| - L ≤ -u y
  first : ∀ y ∈ Cpos ∪ Cneg, |h y - u y - H| ≤ B
  second : ∀ y ∈ Cpos ∪ Cneg, |g y - v y - G| ≤ B

namespace Pixels

variable {E : Type*} [TopologicalSpace E] {Cpos Cneg : Set E}
  {h g u v : E → ℝ} {b H G B L K e : ℝ} {P : Pixels V E}

/-- Oscillation only across pixels meeting the indicated set. -/
def Oscillation (P : Pixels V E) (C : Set E) (f : E → ℝ) (e : ℝ) : Prop :=
  ∀ z, ∀ y ∈ P.cell z, y ∈ C → |f (P.center z) - f y| ≤ e

theorem oscillation_score {C : Set E} (hb : b ∈ Icc (0 : ℝ) 1)
    (hh : P.Oscillation C h e) (hg : P.Oscillation C g e) :
    P.Oscillation C (apertureScore h g b) (2*e) :=
  fun z y hy hyC => score_error hb (hh z y hy hyC) (hg z y hy hyC)

/-- The two frames trap the coarse score near the crossing threshold.
The mesh oscillation allowance is arbitrary. This inequality is stronger
than separate exclusions above and below a fixed threshold window. -/
theorem coarse_vs_level [Finite V] {S T : Set V} (hj : Joins P.graph S T)
    (hf : Function.Injective (apertureScore h g b ∘ P.center))
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : Control Cpos Cneg h g u v H G B L)
    (hosc : P.Oscillation (Cpos ∪ Cneg) (apertureScore h g b) e)
    (hconn : IsPreconnected Cpos) (hcov : P.Covers Cpos)
    (hS : Contacts P.graph (P.hits Cpos) S ((family hj).pivot (apertureScore h g b ∘ P.center)))
    (hT : Contacts P.graph (P.hits Cpos) T ((family hj).pivot (apertureScore h g b ∘ P.center)))
    (hcut : Cut P.graph (P.hits Cneg) S ((family hj).pivot (apertureScore h g b ∘ P.center)) ∨
      Cut P.graph (P.hits Cneg) T ((family hj).pivot (apertureScore h g b ∘ P.center))) :
    |(H - b * |G|) - (family hj).level (apertureScore h g b ∘ P.center)| ≤ L + 2*B + e := by
  let f := apertureScore h g b
  apply abs_le.mpr
  constructor
  · obtain ⟨z, hz, hlev⟩ := obstruction hj (f ∘ P.center) hcut
    obtain ⟨y, hy, _, hzy⟩ := P.transfer (f := f ∘ P.center) (g := f)
      (fun z y hy h => hosc z y hy (Or.inr h)) hz
    have hy' : y ∈ Cpos ∪ Cneg := Or.inr hy
    have hneg := negative_score hb (hc.first y hy') (hc.second y hy') (hc.neg y hy)
    change f y ≤ _ at hneg
    linarith
  · obtain ⟨z, hz, hlev⟩ := no_high_frame hj (f ∘ P.center) hf (P.chain hconn hcov) hS hT
    obtain ⟨y, hy, hyz, _⟩ := P.transfer (f := f ∘ P.center) (g := f)
      (fun z y hy h => hosc z y hy (Or.inl h)) hz
    have hy' : y ∈ Cpos ∪ Cneg := Or.inl hy
    have hpos := positive_score hb (hc.first y hy') (hc.second y hy') (hc.pos y hy)
    change _ ≤ f y at hpos
    linarith

end Pixels

section Disks

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {Cpos Cneg I : Set E} {a c z : E}
  {h g u v : E → ℝ} {b H G B L K e r d : ℝ} {P : Pixels V E}

/-- The two source disks and a sufficiently small annulus. All the
combinatorial conditions in the score estimate follow from separation
of the inner region from the exterior of the outer ball. -/
theorem disk_score [Finite V]
    (hj : Joins P.graph (P.center ⁻¹' closedBall a d) (P.center ⁻¹' closedBall c d))
    (hr : 0 ≤ r) (hd : 2*r < d) (hgap : 2*d + 2*r < dist a c)
    (hpos : Separates Cpos I (closedBall z r)ᶜ) (hneg : Separates Cneg I (closedBall z r)ᶜ)
    (hconn : IsPreconnected Cpos) (hcov : P.Covers Cpos)
    (ha : P.Resolves Cpos (closedBall a d)) (hc : P.Resolves Cpos (closedBall c d))
    (hf : Function.Injective (apertureScore h g b ∘ P.center))
    (hb : b ∈ Icc (0 : ℝ) 1) (hctl : Control Cpos Cneg h g u v H G B L)
    (hosc : P.Oscillation (Cpos ∪ Cneg) (apertureScore h g b) e)
    (hx : P.center ((family hj).pivot (apertureScore h g b ∘ P.center)) ∈ I) :
    |(H - b * |G|) - (family hj).level (apertureScore h g b ∘ P.center)| ≤ L + 2*B + e := by
  refine Pixels.coarse_vs_level hj hf hb hctl hosc hconn hcov
    (P.contacts hpos (convex_closedBall a d) (disk_far a z hr hd) ha hx)
    (P.contacts hpos (convex_closedBall c d) (disk_far c z hr hd) hc hx) ?_
  rcases one_disk_outside a c z hgap with h | h
  · exact Or.inl (P.cut hneg hx (preimage_mono h))
  · exact Or.inr (P.cut hneg hx (preimage_mono h))

end Disks

/-- Passing from the center to a nearby marked point costs two more
oscillation allowances. -/
theorem marked_score {b H G h g T K B L e : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hT : |T| ≤ K) (hs : |(H - b * |G|) - T| ≤ L + 2*B + e)
    (hh : |h - H| ≤ B) (hg : |g - G| ≤ B) :
    abs (h - b * |g|) ≤ K + L + 4*B + e := by
  rw [abs_le] at hT hs ⊢
  obtain ⟨hl, hu⟩ := abs_le.mp (score_error hb hh hg)
  constructor <;> linarith

/-! ## The square grid in the paper -/

namespace Grid

open Metric Filter
open scoped Topology

/-- The full window is the square with half-width four. -/
def square (c : ℂ) (r : ℝ) : Set ℂ :=
  (Complex.re ⁻¹' closedBall c.re r) ∩ (Complex.im ⁻¹' closedBall c.im r)

theorem mem_square {c z : ℂ} {r : ℝ} :
    z ∈ square c r ↔ |z.re - c.re| ≤ r ∧ |z.im - c.im| ≤ r := Iff.rfl

theorem square_convex (c : ℂ) (r : ℝ) : Convex ℝ (square c r) :=
  ((convex_closedBall c.re r).linear_preimage Complex.reLm).inter
    ((convex_closedBall c.im r).linear_preimage Complex.imLm)

theorem square_closed (c : ℂ) (r : ℝ) : IsClosed (square c r) :=
  (isClosed_closedBall.preimage Complex.continuous_re).inter
    (isClosed_closedBall.preimage Complex.continuous_im)

theorem disk_subset_square (c : ℂ) (r : ℝ) : closedBall c r ⊆ square c r := by
  intro z hz
  have h : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, Complex.dist_eq] using hz
  exact ⟨(Complex.abs_re_le_norm (z - c)).trans h, (Complex.abs_im_le_norm (z - c)).trans h⟩

/-- One index per grid line, including both ends. -/
abbrev Axis (N : ℕ) := Fin (8*N + 1)
abbrev Vertex (N : ℕ) := Axis N × Axis N

def step (N : ℕ) : ℝ := 1 / N

def axis (N : ℕ) (i : Axis N) : ℝ := (i.val : ℝ) / N - 4

def point (N : ℕ) (v : Vertex N) : ℂ := ⟨axis N v.1, axis N v.2⟩

/-- A vertex owns its closed centered pixel, including corners. -/
def grid (N : ℕ) : Pixels (Vertex N) ℂ where
  center := point N
  cell v := square (point N v) (step N / 2)
  mem v := by
    have h : 0 ≤ step N / 2 := by unfold step; positivity
    simp [mem_square, h]
  closed _ := square_closed _ _
  connected _ := (square_convex _ _).isPreconnected

variable {N : ℕ}

theorem axis_injective (hN : 0 < N) : Function.Injective (axis N) := by
  intro i j hij
  have h : (N : ℝ) ≠ 0 := by positivity
  unfold axis at hij
  have he : (i.val : ℝ) = j.val := (div_left_inj₀ h).mp (sub_left_inj.mp hij)
  exact Fin.val_injective (Nat.cast_injective he)

theorem injective (hN : 0 < N) : Function.Injective (grid N).center := by
  intro v w he
  exact Prod.ext (axis_injective hN (congrArg Complex.re he))
    (axis_injective hN (congrArg Complex.im he))

theorem axis_bound (hN : 0 < N) (i : Axis N) : |axis N i| ≤ 4 := by
  have hN' : 0 < (N : ℝ) := by positivity
  have hi : (i.val : ℝ) ≤ 8 * N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [axis, abs_le]
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hN'.le]
  · linarith [(div_le_iff₀ hN').mpr hi]

theorem in_window (hN : 0 < N) (v : Vertex N) : (grid N).center v ∈ square 0 4 := by
  simp only [mem_square, Complex.zero_re, Complex.zero_im, sub_zero]
  exact ⟨axis_bound hN v.1, axis_bound hN v.2⟩

/-- Round each coordinate to the nearest lattice point. -/
theorem round_axis (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 4) :
    ∃ i : Axis N, |x - axis N i| ≤ step N / 2 := by
  have hN' : 0 < (N : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  let q := (x+4) * N + 1/2
  have hq : 0 ≤ q := by
    exact add_nonneg (mul_nonneg (by linarith) hN'.le) (by norm_num)
  have hi : ⌊q⌋₊ < 8*N + 1 := by
    rw [Nat.floor_lt hq]
    push_cast
    unfold q
    linarith [mul_le_mul_of_nonneg_right hu hN'.le]
  let i : Axis N := ⟨⌊q⌋₊, hi⟩
  refine ⟨i, ?_⟩
  have hm : (x - axis N i) * N = (x+4) * N - (⌊q⌋₊ : ℝ) := by
    dsimp [axis, i]
    field_simp
    ring
  have hr : |(x - axis N i) * N| ≤ 1/2 := by
    rw [hm, abs_le]
    have h₁ := Nat.floor_le hq
    have h₂ := Nat.lt_floor_add_one q
    unfold q at *
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hN'] at hr
  rw [show step N / 2 = (1/2 : ℝ) / N by unfold step; ring, le_div_iff₀ hN']
  exact hr

theorem covers (hN : 0 < N) {C : Set ℂ} (hc : C ⊆ square 0 4) : (grid N).Covers C := by
  intro z hz
  have h : |z.re| ≤ 4 ∧ |z.im| ≤ 4 := by simpa [mem_square] using hc hz
  obtain ⟨i, hi⟩ := round_axis hN h.1
  obtain ⟨j, hj⟩ := round_axis hN h.2
  exact ⟨(i,j), hi, hj⟩

/-- Euclidean displacement across a half-pixel in each coordinate is
at most one mesh step. -/
theorem dist_le_step (v : Vertex N) {z : ℂ} (hz : z ∈ (grid N).cell v) :
    dist (point N v) z ≤ step N := by
  have h := mem_square.mp (show z ∈ square (point N v) (step N / 2) from hz)
  rw [dist_comm, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith [h.1, h.2]

/-- Two indices coincide or differ by one. -/
def Near (i j : Axis N) : Prop := i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

private theorem near_axis (hN : 0 < N) (i j : Axis N) :
    |axis N i - axis N j| ≤ step N ↔ Near i j := by
  have hN' : 0 < (N : ℝ) := by positivity
  have he : axis N i - axis N j = ((i.val : ℝ) - j.val) / N := by
    unfold axis
    ring
  rw [he, abs_div, abs_of_pos hN', step, div_le_div_iff_of_pos_right hN', abs_le]
  have h : Near i j ↔
      (i.val : ℝ) ≤ j.val + 1 ∧ (j.val : ℝ) ≤ i.val + 1 := by
    unfold Near
    norm_cast
  rw [h]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

private theorem square_meet (c d : ℂ) (t : ℝ) :
    (square c (t/2) ∩ square d (t/2)).Nonempty ↔
      |c.re - d.re| ≤ t ∧ |c.im - d.im| ≤ t := by
  constructor
  · rintro ⟨z, hzc, hzd⟩
    rw [mem_square, abs_le, abs_le] at hzc hzd
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rintro ⟨hr, hi⟩
    rw [abs_le] at hr hi
    refine ⟨⟨(c.re+d.re)/2, (c.im+d.im)/2⟩, ?_, ?_⟩ <;>
      simp only [mem_square, abs_le] <;> constructor <;> constructor <;> linarith

/-- The pixel graph has exactly the eight-neighbor adjacency, with
the expected truncation at the boundary of the window. -/
theorem adj_iff (hN : 0 < N) (v w : Vertex N) :
    (grid N).graph.Adj v w ↔ v ≠ w ∧ Near v.1 w.1 ∧ Near v.2 w.2 := by
  change (v ≠ w ∧ (square (point N v) (step N/2) ∩ square (point N w) (step N/2)).Nonempty) ↔ _
  rw [square_meet, ← near_axis hN, ← near_axis hN]
  rfl

def leftDisk := closedBall (-1 : ℂ) (1/4)
def rightDisk := closedBall (1 : ℂ) (1/4)

def leftVertex (N : ℕ) : Vertex N := (⟨3*N, by omega⟩, ⟨4*N, by omega⟩)
def rightVertex (N : ℕ) : Vertex N := (⟨5*N, by omega⟩, ⟨4*N, by omega⟩)

theorem left_center (hN : 0 < N) : (grid N).center (leftVertex N) = -1 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  change point N (leftVertex N) = -1
  apply Complex.ext <;> simp [point, leftVertex, axis] <;> field_simp <;> ring

theorem right_center (hN : 0 < N) : (grid N).center (rightVertex N) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  change point N (rightVertex N) = 1
  apply Complex.ext <;> simp [point, rightVertex, axis] <;> field_simp <;> ring

/-- Even the coarsest positive grid contains both source centers. -/
theorem joins (hN : 0 < N) :
    Joins (grid N).graph ((grid N).center ⁻¹' leftDisk) ((grid N).center ⁻¹' rightDisk) := by
  have hl : (grid N).center (leftVertex N) ∈ square 0 4 := by
    rw [left_center hN]
    norm_num [mem_square]
  have hr : (grid N).center (rightVertex N) ∈ square 0 4 := by
    rw [right_center hN]
    norm_num [mem_square]
  obtain ⟨p, _⟩ := (grid N).chain (square_convex 0 4).isPreconnected (covers hN Subset.rfl)
    (leftVertex N) ⟨_, (grid N).mem _, hl⟩ (rightVertex N) ⟨_, (grid N).mem _, hr⟩
  refine ⟨leftVertex N, ?_, rightVertex N, ?_, ⟨p⟩⟩
  · rw [mem_preimage, left_center hN]
    exact mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1/4)
  · rw [mem_preimage, right_center hN]
    exact mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1/4)

/-- The reciprocal mesh size at approximation n. -/
def resolution (n : ℕ) : ℕ := 2 ^ (12*n)

theorem resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity

theorem step_tendsto : Tendsto (fun n => step (resolution n)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2^12 : ℝ)⁻¹ by positivity) (by norm_num)
  simpa only [step, resolution, Nat.cast_pow, Nat.cast_ofNat, pow_mul, one_div, inv_pow] using ht

theorem fine (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, (grid (resolution n)).Fine δ := by
  filter_upwards [step_tendsto.eventually_lt_const hδ] with n hn
  exact fun v _ hz => (dist_le_step v hz).trans_lt hn

/-- The derivative growth rate from the H⁻² smoothing estimate. -/
def GradientBound (f : ℕ → ℂ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ z ∈ square 0 4,
    DifferentiableAt ℝ (f n) z ∧ ‖fderiv ℝ (f n) z‖ ≤ A * 2^(9*n)

theorem gradient_decay (A : ℝ) :
    Tendsto (fun n => A * 2^(9*n) * step (resolution n)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2^9 : ℝ)/2^12 by positivity) (by norm_num)
  simpa only [step, resolution, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow,
    div_eq_mul_inv, mul_pow, inv_pow, one_mul, mul_zero, mul_assoc] using ht.const_mul A

/-- The mean value theorem converts the derivative estimate to vanishing
oscillation on every pixel meeting a fixed subset of the window. -/
theorem GradientBound.oscillation {f : ℕ → ℂ → ℝ} {C : Set ℂ}
    (hf : GradientBound f) (hc : C ⊆ square 0 4) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, (grid (resolution n)).Oscillation C (f n) e := by
  obtain ⟨A, hA, ha⟩ := hf
  filter_upwards [ha, (gradient_decay A).eventually_lt_const he] with n hn hn'
  intro v y hyv hy
  have h := (square_convex 0 4).norm_image_sub_le_of_norm_fderiv_le
    (f := f n) (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2)
    (hc hy) (in_window (resolution_pos n) v)
  rw [Real.norm_eq_abs, ← Complex.dist_eq] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (dist_le_step v hyv) (by positivity)).trans hn'.le)

/-- The exact finite max-min problem at approximation n. -/
def paths (n : ℕ) : PathFamily (Vertex (resolution n)) := family (joins (resolution_pos n))

def level (n : ℕ) (f : ℂ → ℝ) : ℝ := (paths n).level (f ∘ (grid (resolution n)).center)

def location (n : ℕ) (f : ℂ → ℝ) : ℂ :=
  (grid (resolution n)).center ((paths n).pivot (f ∘ (grid (resolution n)).center))

theorem center_distance : dist (-1 : ℂ) 1 = 2 := by
  rw [Complex.dist_eq, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg, Complex.norm_ofNat]

section Annulus

variable {Cpos Cneg : Set ℂ} {z : ℂ} {r H G b B L K e : ℝ}
  {h g u v : ℕ → ℂ → ℝ}

/-- A fixed pair of continuum frames implies the discrete comparison
for all sufficiently fine grids at this center. No common threshold
in the center, the scale, or the frames is asserted. -/
theorem eventually_trapped
    (hr : 0 < r) (hd : 6*r < 1/4) (hwin : Cpos ⊆ square 0 4)
    (hconn : IsPreconnected Cpos)
    (hpos : Separates Cpos (ball z (r/4)) (closedBall z (3*r))ᶜ)
    (hneg : Separates Cneg (ball z (r/4)) (closedBall z (3*r))ᶜ)
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hctl : ∀ᶠ n in atTop, Control Cpos Cneg (h n) (g n) (u n) (v n) H G B L)
    (hosc : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (Cpos ∪ Cneg)
      (apertureScore (h n) (g n) b) e)
    (hf : ∀ᶠ n in atTop, Function.Injective
      (apertureScore (h n) (g n) b ∘ (grid (resolution n)).center)) :
    ∀ᶠ n in atTop, location n (apertureScore (h n) (g n) b) ∈ ball z (r/4) →
      |(H - b * |G|) - level n (apertureScore (h n) (g n) b)| ≤ L + 2*B + e := by
  have hcov : ∀ᶠ n in atTop, (grid (resolution n)).Covers Cpos :=
    Eventually.of_forall (fun n => covers (resolution_pos n) hwin)
  have ht := Pixels.eventually_resolves (fun n => grid (resolution n)) Cpos leftDisk hcov fine
  have hs := Pixels.eventually_resolves (fun n => grid (resolution n)) Cpos rightDisk hcov fine
  have hgap : 2*(1/4 : ℝ) + 2*(3*r) < dist (-1 : ℂ) 1 := by rw [center_distance]; linarith
  filter_upwards [hctl, hosc, hf, hcov, ht, hs] with n hn hosc' hf' hcov' ht' hs'
  intro hx
  exact disk_score (P := grid (resolution n)) (a := -1) (c := 1) (d := 1/4)
    (joins (resolution_pos n)) (by positivity : 0 ≤ 3*r) (by linarith) hgap
    hpos hneg hconn hcov' ht' hs' hf' hb hn hosc' hx

/-- Fixed-center exclusion in the symbols of the paper. Choosing
e = 3 recovers the displayed positive and negative thresholds. -/
theorem eventually_excluded
    (hr : 0 < r) (hd : 6*r < 1/4) (hwin : Cpos ⊆ square 0 4)
    (hconn : IsPreconnected Cpos)
    (hpos : Separates Cpos (ball z (r/4)) (closedBall z (3*r))ᶜ)
    (hneg : Separates Cneg (ball z (r/4)) (closedBall z (3*r))ᶜ)
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hctl : ∀ᶠ n in atTop, Control Cpos Cneg (h n) (g n) (u n) (v n) H G B L)
    (hosc : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (Cpos ∪ Cneg)
      (apertureScore (h n) (g n) b) e)
    (hf : ∀ᶠ n in atTop, Function.Injective
      (apertureScore (h n) (g n) b ∘ (grid (resolution n)).center)) :
    ∀ᶠ n in atTop, |level n (apertureScore (h n) (g n) b)| ≤ K →
      K + L + 2*B + e < abs (H - b * |G|) →
      location n (apertureScore (h n) (g n) b) ∉ ball z (r/4) := by
  filter_upwards [eventually_trapped hr hd hwin hconn hpos hneg hb hctl hosc hf] with n hn
  intro hK he hx
  have htrap := hn hx
  rw [abs_le] at htrap hK
  exact he.not_ge (abs_le.mpr (by constructor <;> linarith))

end Annulus

/-! ## Localization at the three large-scale patterns -/

def core := closedBall (0 : ℂ) (16/5)

def coreVertices (n : ℕ) := (grid (resolution n)).center ⁻¹' core

/-- The horizontal rectangle and the two separating frames. Compactness
of the three continua is unnecessary for the discrete argument. -/
structure Layout (C I O : Set ℂ) : Prop where
  conn : IsPreconnected C
  rect : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1/8
  left : ∃ z ∈ C, z.re = -1
  right : ∃ z ∈ C, z.re = 1
  inner : Separates I (ball (-1) (1/2)) (closedBall (-1) (3/4))ᶜ
  outer : Separates O (ball 0 (5/2)) (closedBall 0 3)ᶜ

/-- The sign estimates, with the stronger negative inequality on
the outer frame after the deterministic Cameron–Martin shift. -/
structure Signs (C I O : Set ℂ) (h g : ℂ → ℝ) (L : ℝ) : Prop where
  crossing : ∀ y ∈ C, |g y| - L ≤ h y
  inner : ∀ y ∈ I, |g y| - L ≤ -h y
  outer : ∀ y ∈ O, |g y| - L + (3*L + 10) ≤ -h y

section Localization

variable {C I O : Set ℂ} {h g : ℂ → ℝ} {L : ℝ}

theorem Layout.in_window (hl : Layout C I O) : C ⊆ square 0 4 := by
  intro z hz
  obtain ⟨hr, hi⟩ := hl.rect z hz
  simp only [mem_square, Complex.zero_re, Complex.zero_im, sub_zero]
  constructor <;> linarith

private theorem endpoint_interior (a z : ℂ) (ha : a.im = 0)
    (hr : z.re = a.re) (hi : |z.im| ≤ 1/8) : z ∈ interior (closedBall a (1/4)) := by
  rw [interior_closedBall a (by norm_num : (1/4 : ℝ) ≠ 0), mem_ball, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im, ha, hr, sub_self, abs_zero, sub_zero]
  linarith

theorem Layout.left_contact (hl : Layout C I O) : (C ∩ interior leftDisk).Nonempty := by
  obtain ⟨z, hz, hr⟩ := hl.left
  exact ⟨z, hz, endpoint_interior (-1) z (by simp) (by simpa using hr) (hl.rect z hz).2⟩

theorem Layout.right_contact (hl : Layout C I O) : (C ∩ interior rightDisk).Nonempty := by
  obtain ⟨z, hz, hr⟩ := hl.right
  exact ⟨z, hz, endpoint_interior 1 z (by simp) (by simpa using hr) (hl.rect z hz).2⟩

theorem left_inside_inner : leftDisk ⊆ ball (-1) (1/2) :=
  fun _ hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by norm_num))

theorem right_beyond_inner : rightDisk ⊆ (closedBall (-1) (3/4))ᶜ := by
  intro z hz h
  have h₁ : dist z 1 ≤ 1/4 := mem_closedBall.mp hz
  have h₂ : dist (-1) z ≤ 3/4 := by rw [dist_comm]; exact mem_closedBall.mp h
  linarith [center_distance, dist_triangle (-1) z 1]

theorem left_inside_outer : leftDisk ⊆ ball 0 (5/2) := by
  intro z hz
  have h₁ : dist z (-1) ≤ 1/4 := mem_closedBall.mp hz
  have h₂ : dist (-1 : ℂ) 0 = 1 := by simp
  exact mem_ball.mpr ((dist_triangle z (-1) 0).trans_lt (by linarith))

theorem beyond_core {y : ℂ} (hy : y ∉ core) : y ∈ (closedBall 0 3)ᶜ :=
  fun h => hy (closedBall_subset_closedBall (by norm_num : (3:ℝ) ≤ 16/5) h)

/-- The three large-scale continua give all the finite path inequalities
at once, with the constants used for the aperture integral. -/
theorem frameBounds_of_layout {n : ℕ} (hl : Layout C I O) (hs : Signs C I O h g L)
    (ha : (grid (resolution n)).Resolves C leftDisk)
    (hb : (grid (resolution n)).Resolves C rightDisk)
    (hh : (grid (resolution n)).Oscillation (C ∪ I ∪ O) h (1/2))
    (hg : (grid (resolution n)).Oscillation (C ∪ I ∪ O) g (1/2)) :
    (paths n).frameBounds (h ∘ (grid (resolution n)).center)
      (g ∘ (grid (resolution n)).center) (coreVertices n) L := by
  let P := grid (resolution n)
  obtain ⟨a, hA, hCa⟩ := ha hl.left_contact
  obtain ⟨b, hB, hCb⟩ := hb hl.right_contact
  have hosc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      P.Oscillation (C ∪ I ∪ O) (apertureScore h g t) 1 := by
    simpa only [show 2*(1/2:ℝ) = 1 by norm_num] using Pixels.oscillation_score ht hh hg
  have hpos := hosc (1/2) (by constructor <;> norm_num)
  have hneg := hosc (1/4) (by constructor <;> norm_num)
  refine frameBounds_of_cuts (joins (resolution_pos n)) (I := P.hits I) (O := P.hits O)
    hA hB ?_ ?_ ?_ ?_ ?_
  · refine (P.chain hl.conn (covers (resolution_pos n) hl.in_window) a hCa b hCb).mono ?_
    intro z hz
    let f := apertureScore h g (1/2)
    obtain ⟨y, hy, hyz, _⟩ := P.transfer (f := f ∘ P.center) (g := f)
      (fun i y hiy h => hpos i y hiy (Or.inl (Or.inl h))) hz
    change -L - 1 ≤ f (P.center z)
    dsimp [f, apertureScore] at hyz ⊢
    linarith [hs.crossing y hy, abs_nonneg (g y)]
  · exact fun v hv => P.cut hl.inner.symm (right_beyond_inner hv) (preimage_mono left_inside_inner)
  · intro z hz
    let f := apertureScore h g (1/4)
    obtain ⟨y, hy, _, hzy⟩ := P.transfer (f := f ∘ P.center) (g := f)
      (fun i y hiy h => hneg i y hiy (Or.inl (Or.inr h))) hz
    change f (P.center z) ≤ L + 1
    dsimp [f, apertureScore] at hzy ⊢
    linarith [hs.inner y hy, abs_nonneg (g y)]
  · exact fun y hy => Or.inl (P.cut hl.outer.symm (beyond_core hy) (preimage_mono left_inside_outer))
  · intro z hz
    let f := apertureScore h g (1/4)
    obtain ⟨y, hy, _, hzy⟩ := P.transfer (f := f ∘ P.center) (g := f)
      (fun i y hiy h => hneg i y hiy (Or.inr h)) hz
    change f (P.center z) ≤ -2*L - 9
    dsimp [f, apertureScore] at hzy ⊢
    linarith [hs.outer y hy, abs_nonneg (g y)]

/-- A single triple of continuum witnesses works at every sufficiently
fine mesh. The statement allows the approximating fields to vary. -/
theorem eventually_frameBounds {h g : ℕ → ℂ → ℝ} (hl : Layout C I O)
    (hs : ∀ᶠ n in atTop, Signs C I O (h n) (g n) L)
    (hh : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (C ∪ I ∪ O) (h n) (1/2))
    (hg : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (C ∪ I ∪ O) (g n) (1/2)) :
    ∀ᶠ n in atTop, (paths n).frameBounds (h n ∘ (grid (resolution n)).center)
      (g n ∘ (grid (resolution n)).center) (coreVertices n) L := by
  have hcov : ∀ᶠ n in atTop, (grid (resolution n)).Covers C :=
    Eventually.of_forall (fun n => covers (resolution_pos n) hl.in_window)
  have ha := Pixels.eventually_resolves (fun n => grid (resolution n)) C leftDisk hcov fine
  have hb := Pixels.eventually_resolves (fun n => grid (resolution n)) C rightDisk hcov fine
  filter_upwards [hs, hh, hg, ha, hb] with n hs' hh' hg' ha' hb'
  exact frameBounds_of_layout hl hs' ha' hb' hh' hg'

end Localization

section Laws

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Restrict a random field to the actual finite lattice, at each mesh. -/
def sample (h : ℕ → Ω → ℂ → ℝ) (n : ℕ) (ω : Ω) : Vertex (resolution n) → ℝ :=
  h n ω ∘ (grid (resolution n)).center

theorem measurable_sample {h : ℕ → Ω → ℂ → ℝ}
    (hh : ∀ n z, Measurable (fun ω => h n ω z)) (n : ℕ) : Measurable (sample h n) :=
  Measurable.of_eval fun i => hh n ((grid (resolution n)).center i)

/-- This event only requires continuum field bounds and oscillation.
The witnesses may depend on the field sample and must work eventually
at all finer meshes. -/
def goodSamples (h g : ℕ → Ω → ℂ → ℝ) (L : ℝ) : Set Ω :=
  {ω | ∃ C I O : Set ℂ, Layout C I O ∧
    (∀ᶠ n in atTop, Signs C I O (h n ω) (g n ω) L) ∧
    (∀ᶠ n in atTop, (grid (resolution n)).Oscillation (C ∪ I ∪ O) (h n ω) (1/2)) ∧
    (∀ᶠ n in atTop, (grid (resolution n)).Oscillation (C ∪ I ∪ O) (g n ω) (1/2))}

omit [MeasurableSpace Ω] in
theorem frameBounds_of_good {h g : ℕ → Ω → ℂ → ℝ} {L : ℝ} {ω : Ω}
    (hω : ω ∈ goodSamples h g L) :
    ∀ᶠ n in atTop, (paths n).frameBounds (sample h n ω) (sample g n ω) (coreVertices n) L := by
  obtain ⟨C, I, O, hl, hs, hh, hg⟩ := hω
  exact eventually_frameBounds (h := fun n => h n ω) (g := fun n => g n ω) hl hs hh hg

/-- The law lemma for the concrete grid, conditional on positive mass
of the continuum pattern with the indicated field inequalities.
The aperture is sampled independently with the law on [1/4, 1/2]. -/
theorem critical_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h g : ℕ → Ω → ℂ → ℝ} {L : ℝ}
    (hh : ∀ n z, Measurable (fun ω => h n ω z))
    (hg : ∀ n z, Measurable (fun ω => g n ω z))
    (hL : 0 ≤ L) (hpos : 0 < μ (goodSamples h g L)) :
    0 < liminf (fun n => μ.prod apertureLaw
      ((paths n).localizedEvent (sample h n) (sample g n) (coreVertices n) (L + 2))) atTop ∧
    (∀ n, Integrable (fun z : Ω × ℝ =>
      (paths n).retainedMoment (sample h n z.1) (sample g n z.1) (L + 2) z.2)
      (μ.prod apertureLaw)) ∧
    (⨆ n, ∫ z : Ω × ℝ,
      (paths n).retainedMoment (sample h n z.1) (sample g n z.1) (L + 2) z.2
      ∂μ.prod apertureLaw) ≤ 21 / 2 * (L + 2) := by
  exact aperture_critical_law μ paths (measurable_sample hh) (measurable_sample hg) hL hpos
    (Eventually.of_forall (fun _ => frameBounds_of_good))

end Laws

end Grid

end Peres.Frame
end
