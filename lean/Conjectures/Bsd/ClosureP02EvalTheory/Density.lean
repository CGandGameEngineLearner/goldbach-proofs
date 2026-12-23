import Mathlib
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureP02EvalTheory.Envelope
 
/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/Density.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core

class Layers {W : Coh} (v : W.Place) : Prop extends Filtration v where
  reduction (s) (X) : SES (tail v s X) X (v.red s X)
  kTail {s t : ℝ} {X : W.C.Ob} : 0 ≤ s → 0 ≤ t → v.Killed (t+s) X → v.Killed t (tail v s X)
  kMono {s t : ℝ} {X : W.C.Ob} : v.Killed s X → s ≤ t → v.Killed t X
  kZero {X : W.C.Ob} : v.Killed 0 X ↔ X = 0
  kRed {s : ℝ} : 0 ≤ s → ∀ X, v.Killed s (v.red s X)
  tailZero (s : ℝ) : tail v s 0 = 0
  sum {X Y : W.C.Ob} : v.Local X → v.Local Y → v.Local (HasPlus.plus X Y)
  add {L : W.C.Ob → ℝ} {X Y : W.C.Ob} : Semilength v L → v.Local X → v.Local Y →
    L (HasPlus.plus X Y) = L X + L Y
  ltMul {L : W.C.Ob → ℝ} {X Y : W.C.Ob} : Ray v L → v.Local (X*Y) →
    ∀ s, L (X * tail v s Y) ≤ L (X*Y)
  redMul {L : W.C.Ob → ℝ} {X Y : W.C.Ob} : Ray v L → v.Local (X*Y) →
    ∀ s, L (v.red s X * Y) ≤ L (X*Y)

variable {W : Coh} {v : W.Place} [Layers v]
  {s t : ℝ} {X Y : W.C.Ob} {L : W.C.Ob → ℝ}

theorem local_tail (hx : v.Local X) (s) : v.Local (tail v s X) :=
  (Layers.reduction s X).left hx

theorem local_zero (v : W.Place) [Layers v] : v.Local 0 :=
  ⟨0,Layers.kZero.mpr rfl⟩

namespace IsState
variable (h : IsState v L)
include h

theorem zero : L 0 = 0 := by
  have a := h.add (Filtration.idSeq (v := v) 0) (local_zero v)
  linarith

theorem slice (hx : v.Local X) (s) : L (tail v s X) + L (v.red s X) = L X :=
  h.add (Layers.reduction s X) hx

theorem red_tail_le (hs : 0 ≤ s) (Y : W.C.Ob) :
    L (v.red s (tail v s Y)) ≤ L (v.red s Y) :=
  Layers.ltMul h.toRay (Basics.mulR (local_tape v hs) Y) s

theorem tail_mul_le (hx : v.Local X) (Y : W.C.Ob) (s : ℝ) :
    L (tail v s X * Y) ≤ L (X * Y) := by
  rw [Basics.swap h.toSemilength (Basics.mulR (local_tail hx s) Y),
    Basics.swap h.toSemilength (Basics.mulR hx Y)]
  exact Layers.ltMul h.toRay (Basics.mulL hx Y) s

end IsState
private theorem by_tail (hs : 0 < s) {P : W.C.Ob → Prop}
    (zero : P 0)
    (step : ∀ X, v.Local X → P (tail v s X) → P X)
    (hx : v.Local X) : P X := by
  suffices ∀ (n : ℕ) (A), v.Killed (n*s) A → P A by
    obtain ⟨t,k⟩ := hx
    obtain ⟨n,h⟩ := exists_nat_gt (t/s)
    exact this n X (Layers.kMono k ((div_lt_iff₀ hs).mp h).le)
  intro n
  induction n with
  | zero =>
    intro A ha
    rw [Nat.cast_zero,zero_mul,Layers.kZero] at ha
    exact ha.symm ▸ zero
  | succ n ih =>
    intro A ha
    rw [Nat.cast_succ, add_mul, one_mul] at ha
    exact step _ (killedLocal ha) (ih _ (Layers.kTail hs.le (by positivity) ha))

private def Pairing (v : W.Place) (s : ℝ) (X Y : W.C.Ob) : Prop :=
  ∃ Z, v.Local Z ∧ ∀ ⦃L⦄, IsState v L → v.Crosses L →
    L X * L (tail v s (tail v s Y)) ≤ s * L Z ∧
    s * L Z ≤ L X * L Y ∧
    (L (X*Y) = 0 → L Z = 0)

private theorem pair_layer (hs : 0 < s) (hx : v.Killed s X) (hy : v.Local Y) :
    Pairing v s X Y := by
  refine by_tail (P := Pairing v s X) hs ?_ ?_ hy
  · have tz : tail v s 0 = 0 :=
      Layers.tailZero s
    exact ⟨0, local_zero v, fun _ h _ => by simp [tz, h.zero]⟩

  intro A ha ih
  obtain ⟨Z,hz,p⟩ := ih
  have ht := local_tail ha s
  have hm := Basics.mulL ht X
  refine ⟨HasPlus.plus Z (X*tail v s A), Layers.sum hz hm, fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := p h c
  rw [Layers.add h.toSemilength hz hm, mul_add]
  refine ⟨?_,?_,?_⟩
  · rw [← h.slice (local_tail ht s) s, mul_add]
    exact add_le_add lo (c hs hx ht).2
  · rw [← h.slice ha s, mul_add]
    exact add_le_add up (c hs hx ha).1
  · intro z
    have e : L (X*tail v s A) = 0 :=
      le_antisymm ((Layers.ltMul h.toRay (Basics.mulL ha X) s).trans z.le) (h.nonneg _)
    rw [eq e, e, zero_add]

private theorem pairing (hs : 0 < s) (hx : v.Local X) (hy : v.Local Y) :
    Pairing v s X Y := by
  refine by_tail (P := fun A => Pairing v s A Y) hs ?_ ?_ hx
  · exact ⟨0, local_zero v, fun _ h _ => by simp [h.zero]⟩
  intro A ha ih
  obtain ⟨Z,hz,p⟩ := ih
  obtain ⟨T,ht,q⟩ := pair_layer hs (Layers.kRed (v := v) hs.le A) hy
  refine ⟨HasPlus.plus Z T, Layers.sum hz ht, fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := p h c
  obtain ⟨lo',up',eq'⟩ := q h c
  rw [Layers.add h.toSemilength hz ht, mul_add, ← h.slice ha s, add_mul, add_mul]
  refine ⟨add_le_add lo lo', add_le_add up up', fun z => ?_⟩
  have l := Basics.mulR ha Y
  rw [eq (le_antisymm ((h.tail_mul_le ha Y s).trans z.le) (h.nonneg _)),
    eq' (le_antisymm ((Layers.redMul h.toRay l s).trans z.le) (h.nonneg _)), zero_add]

theorem approx_pair (hx : v.Local X) (hy : v.Local Y) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : ℝ) (Z : W.C.Ob), v.Local Z ∧ ∀ ⦃L⦄, IsState v L → v.Crosses L →
      |L X * L Y - s * L Z| ≤ ε ∧
      (L (X * Y) = 0 → L Z = 0) := by
  obtain ⟨M,m⟩ := states_bounded v X
  have mn := ((ordinary_state v).nonneg _).trans (m (ordinary_state v))
  obtain ⟨p,t,b,e⟩ := W.exists_cover Y
  let r := W.r p.src
  have rn : 0 ≤ r := rank_nn W _
  have pos : 0 < M * (2 * r) + 1 := by positivity
  let s := ε / (M * (2 * r) + 1)
  have hs : 0 < s := div_pos he pos
  obtain ⟨Z,hz,pair⟩ := pairing hs hx hy
  refine ⟨s,Z,hz,fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := pair h c
  refine ⟨?_,eq⟩
  rw [abs_of_nonneg (sub_nonneg.mpr up)]

  have ry : L (v.red s Y) ≤ r * s := h.red_bound hs.le b ⟨rfl,t⟩ e
  calc
    _ ≤ L X * (L Y - L (tail v s (tail v s Y))) := by rw [mul_sub]; gcongr
    _ ≤ L X * (2*r*s) := by
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
      linarith [h.slice hy s, h.slice (local_tail hy s) s, h.red_tail_le hs.le Y]
    _ ≤ M * (2*r*s) := mul_le_mul_of_nonneg_right (m h) (by positivity)
    _ ≤ ε := by
      have eqs : s * (M * (2 * r) + 1) = ε := div_mul_cancel₀ ε pos.ne'
      linarith

theorem IsState.mul_pos (h : IsState v L) (c : v.Crosses L)
    (hx : v.Local X) (hy : v.Local Y) (px : 0 < L X) (py : 0 < L Y) :
    0 < L (X * Y) := by
  by_contra! le
  have pos : 0 < L X * L Y := by positivity
  obtain ⟨_,_,_,q⟩ := approx_pair hx hy (half_pos pos)
  obtain ⟨a,eq⟩ := q h c
  rw [eq (le.antisymm (h.nonneg _)), mul_zero, sub_zero, abs_of_pos pos] at a
  linarith

/-- Crossing-state space, with the Borel measurable structure (not
necessarily that induced by product measurable structure). -/
structure Space (v : W.Place) where
  val : W.C.Ob → ℝ
  state : IsState v val
  cross : v.Crosses val

namespace Space
open Topology

omit [Layers v] in
theorem ext {a b : Space v} (e : a.val = b.val) : a = b := by
  cases a
  cases b
  cases e
  rfl

instance : TopologicalSpace (Space v) := .induced val inferInstance
instance : MeasurableSpace (Space v) := borel _
instance : BorelSpace (Space v) := ⟨rfl⟩

omit [Layers v] in
theorem embedding : IsEmbedding (val (v := v)) :=
  ⟨⟨rfl⟩, fun _ _ => Space.ext⟩

omit [Layers v] in
theorem range_val (v : W.Place) : Set.range (val (v := v)) = crossing v := by
  ext L
  exact ⟨by rintro ⟨ω,rfl⟩; exact ⟨ω.state,ω.cross⟩,
    fun h => ⟨⟨L,h.1,h.2⟩,rfl⟩⟩

instance : T2Space (Space v) := embedding.t2Space

instance : CompactSpace (Space v) := by
  constructor
  rw [embedding.isCompact_iff, Set.image_univ, range_val]
  exact compact_crossing v

omit [Layers v] in
theorem continuous_coord (v : W.Place) (X) : Continuous fun ω : Space v => ω.val X :=
  (continuous_apply X).comp embedding.continuous

def coord (v : W.Place) (X : W.C.Ob) : C(Space v,ℝ) :=
  ⟨_,continuous_coord v X⟩

omit [Layers v] in
@[simp] theorem coord_apply (ω : Space v) (X) : coord v X ω = ω.val X := rfl

omit [Layers v] in
theorem ext_local {ω₁ ω₂ : Space v}
    (h : ∀ X, v.Local X → ω₁.val X = ω₂.val X) : ω₁ = ω₂ := by
  apply Space.ext
  funext X
  by_cases hx : v.Local X
  · exact h X hx
  · rw [ω₁.state.off hx, ω₂.state.off hx]

def span (v : W.Place) : Submodule ℝ C(Space v,ℝ) :=
  (Submodule.span ℝ (coord v '' {X | v.Local X})).topologicalClosure

theorem span_closed : IsClosed (span v : Set C(Space v,ℝ)) :=
  Submodule.isClosed_topologicalClosure _

theorem coord_mem (hx : v.Local X) : coord v X ∈ span v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,hx,rfl⟩)

variable {f g : C(Space v,ℝ)}

theorem span_induct (P : C(Space v,ℝ) → Prop)
    (coord : ∀ X, v.Local X → P (coord v X))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (c : ℝ) f, P f → P (c • f))
    (closed : IsClosed {f | P f}) (hf : f ∈ span v) : P f := by
  refine closure_minimal (t := {f | P f}) ?_ closed hf
  intro g hg
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨X,hX,rfl⟩; exact coord X hX)
    zero (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hg

theorem coord_mul_mem (hx : v.Local X) (hy : v.Local Y) :
    coord v X * coord v Y ∈ span v := by
  change _ ∈ (span v : Set C(Space v,ℝ))
  rw [← span_closed.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,Z,hz,p⟩ := approx_pair hx hy (half_pos he)
  refine ⟨s • coord v Z, (span v).smul_mem _ (coord_mem hz),
    lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [ContinuousMap.dist_le (half_pos he).le]
  intro ω
  rw [Real.dist_eq]
  exact (p ω.state ω.cross).1

theorem mul_mem_left (h : ∀ X, v.Local X → f * coord v X ∈ span v)
    (hg : g ∈ span v) : f*g ∈ span v := by
  refine span_induct (fun g => f*g ∈ span v) h ?_ ?_ ?_ ?_ hg
  · simp
  · intro a b ha hb
    rw [mul_add]
    exact (span v).add_mem ha hb
  · intro c a ha
    rw [mul_smul_comm]
    exact (span v).smul_mem _ ha
  · exact span_closed.preimage (continuous_const.mul continuous_id)

theorem mul_mem (hf : f ∈ span v) (hg : g ∈ span v) : f*g ∈ span v := by
  refine mul_mem_left (fun X hx => ?_) hg
  rw [mul_comm]
  exact mul_mem_left (fun _ hy => coord_mul_mem hx hy) hf

theorem one_mem : 1 ∈ span v := by
  have e : coord v (v.tape 1) = 1 := by
    ext ω
    exact ω.state.norm
  rw [← e]
  exact coord_mem (local_tape v zero_le_one)

theorem mem_span (f : C(Space v,ℝ)) : f ∈ span v := by
  let A := (span v).toSubalgebra one_mem (fun _ _ => mul_mem)
  have sep : A.SeparatesPoints := by
    intro ω₁ ω₂ ne
    have : ∃ X, v.Local X ∧ ω₁.val X ≠ ω₂.val X := by
      by_contra! h
      exact ne (ext_local h)
    obtain ⟨X,hx,d⟩ := this
    exact ⟨_, ⟨coord v X,coord_mem hx,rfl⟩, d⟩
  have : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    exact trivial
  change f ∈ closure (span v : Set C(Space v,ℝ)) at this
  rwa [span_closed.closure_eq] at this

theorem continuousMap_induct (P : C(Space v,ℝ) → Prop)
    (coord : ∀ X, v.Local X → P (coord v X))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (c : ℝ) f, P f → P (c • f))
    (closed : IsClosed {f | P f}) (f) : P f :=
  span_induct P coord zero add smul closed (mem_span f)

end Space

end EvalReduction.Core
