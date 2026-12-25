import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureC08PhasePriceTheory
import Conjectures.Bsd.ClosureC07KdTheory.Evaluation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM, in particular Cat/ArrCont,
   C03/SpecArrow/{Basic,Topology}, C06/Label/{Defs,Sheet,Basic},
   ST/Sigma and C07/E/{Bin,FrequencyTail,Frequency,FrequencyCross,
   SpecIntertwine,KDProof}.lean.

   We construct Borel projections from rays by nested differences and
   monotone limits. Double induction gives the intersection formula and
   uniqueness. Specialization is handled with charge bounds on graphs.
   We use the slot estimates and specialization calculus from the
   verified ClosureStCosetService library by hengbote. -/

noncomputable section
namespace Conjectures.Bsd.DegreeRigidity
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open Filter Set MeasureTheory Topology
open RadcomMegaC07C08 (rr)
open scoped Classical ENNReal

section

class RankedRing (R : Type*) [Ring R] [MetricSpace R] : Prop where
  rr_sub_eq_dist (x y : R) : rr (x - y) = dist x y
  rr_mul_le_left (x y : R) : rr (x * y) ≤ rr x
  rr_mul_le_right (x y : R) : rr (x * y) ≤ rr y
  rr_add_of_orthogonal {x y : R} : IsIdempotentElem x → IsIdempotentElem y →
    x * y = 0 → y * x = 0 → rr (x + y) = rr x + rr y

section
variable {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob}

lemma hom_dist (p q : X.Hom Y) : dist p q = len (p - q).arr := by
  change dist p.arr q.arr = _
  refine (Arr.dist_eq_graph (p.on.par q.on)).trans ?_
  rw [Arr.dist_graph (p.on.par q.on), Ob.Hom.arr_sub]
  ring

lemma rr_eq (p : X.End) : rr p = len p.arr := by
  unfold rr
  rw [hom_dist, sub_zero]

lemma rr_one (X : C.Ob) : rr (1 : X.End) = X.rk := by
  rw [rr_eq, Ob.Hom.arr_one, Ob.len_id]

lemma im_le_image {p q : X.End} (h : q * p = p) : p.arr.im ≤ q.arr.im := by
  have he : (q.arr.comp p.arr).im = p.arr.im := congrArg (fun f : X.End => f.arr.im) h
  rw [← he, Arr.im_comp]
  exact q.arr.map_le_im _

instance endRanked : RankedRing (X.Hom X) where
  rr_sub_eq_dist p q := (rr_eq _).trans (hom_dist p q).symm
  rr_mul_le_left p q := by rw [rr_eq, rr_eq]; apply Arr.len_comp_le_left
  rr_mul_le_right p q := by rw [rr_eq, rr_eq]; apply Arr.len_comp_le_right
  rr_add_of_orthogonal {p q} hp hq ho ho' := by
    have disj : p.arr.im ⊓ q.arr.im = ⊥ := by
      apply le_bot_iff.mp
      intro z hz
      apply Cut.mem_bot.mpr
      obtain ⟨x, _, hx⟩ := Arr.mem_im.mp hz.1
      obtain ⟨y, _, hy⟩ := Arr.mem_im.mp hz.2
      have a : p.arr (p.arr x) = p.arr x := congrArg (fun f : X.End => f.arr x) hp
      have b : p.arr (q.arr y) = 0 := congrArg (fun f : X.End => f.arr y) ho
      rw [hx] at a
      rw [hy] at b
      exact a.symm.trans b
    have add : (p+q).arr.im = p.arr.im ⊔ q.arr.im := by
      refine le_antisymm (Arr.im_add_le ..) (sup_le (im_le_image ?_) (im_le_image ?_))
      · rw [add_mul, hp.eq, ho', add_zero]
      · rw [add_mul, ho, hq.eq, zero_add]
    have h := len_val p.arr.im q.arr.im
    rw [disj, ← add] at h
    rw [rr_eq, rr_eq, rr_eq]
    simpa using h

lemma closed_graph (X Y : C.Ob) : IsClosed {U | X.IsGraph Y U} := by
  have h := (isClosed_le continuous_id (continuous_const (y := (HasPlus.plus X Y).full))).inter
    ((isClosed_eq (X.fst Y).continuous_map (continuous_const (y := X.full))).inter
      (isClosed_eq (X.inr Y).continuous_comap (continuous_const (y := ⊥))))
  convert h using 1
  ext U
  exact ⟨fun h => ⟨h.le_full, h.total, h.single⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end

section
variable {C : Sheet} [C.Length] [C.Complete] {X Y : C.Ob}

theorem complete_hom (X Y : C.Ob) : CompleteSpace (X.Hom Y) where
  complete {l} hl := by
    let F : X.Hom Y → C.Cut := fun p => p.arr.graph
    have h : IsComplete {U | X.IsGraph Y U} :=
      Cut.isComplete ⟨_, fun _ h => Ob.IsGraph.le_full h⟩ (closed_graph X Y)
    have hc : Cauchy (l.map F) := hl.map
      (Arr.lipschitz_graph.uniformContinuous.comp Ob.Hom.isometry_arr.uniformContinuous)
    obtain ⟨U,hU,lim⟩ := h _ hc (le_principal_iff.mpr
      (show ∀ᶠ p in l, X.IsGraph Y (F p) from .of_forall fun p => p.on.isGraph))
    obtain ⟨f,hf,rfl⟩ := Ob.isGraph_iff.mp hU
    let g : X.Hom Y := ⟨f,hf⟩
    refine ⟨g, tendsto_id'.mp ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have he : (fun p : X.Hom Y => dist p g) = fun p => dist (F p) f.graph / 2 := by
      funext p
      exact Arr.dist_eq_graph (p.on.par hf)
    change Tendsto (fun p : X.Hom Y => dist p g) l _
    rw [he]
    have H : Tendsto F l (𝓝 f.graph) := lim
    simpa using (tendsto_iff_dist_tendsto_zero.mp H).div_const (2 : ℝ)

end
end

section

open RankedRing
variable {R : Type*} [Ring R] [MetricSpace R] [RankedRing R]

theorem contMul : ContinuousMul R where
  continuous_mul := by
    apply LipschitzWith.continuous (K := 1 + 1)
    refine LipschitzWith.uncurry (f := (· * ·)) ?_ ?_
    · exact fun z => .of_dist_le_mul fun x y => by
        rw [← rr_sub_eq_dist, ← rr_sub_eq_dist x, ← sub_mul]
        simpa using rr_mul_le_left (x-y) z
    · exact fun z => .of_dist_le_mul fun x y => by
        rw [← rr_sub_eq_dist, ← rr_sub_eq_dist x, ← mul_sub]
        simpa using rr_mul_le_right z (x-y)

structure TailData (R : Type*) [Ring R] [MetricSpace R] where
  p : ℝ → R
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  top : rr (1 : R) = μ.real univ
  rank (t : ℝ) : rr (p t) = μ.real (Ioi t)
  mul (s t : ℝ) : p s * p t = p (max s t)

namespace TailData
variable (D : TailData R)

/-- Close the family of rays under nested differences and increasing limits. -/
inductive Event : Set ℝ → R → Prop
  | top : Event univ 1
  | ray (t : ℝ) : Event (Ioi t) (D.p t)
  | diff {s t x y} (a : Event s x) (b : Event t y) (h : t ⊆ s)
      (l : x * y = y) (r : y * x = y) : Event (s \ t) (x - y)
  | lim {s : ℕ → Set ℝ} {x : ℕ → R} {z : R}
      (a : ∀ n, Event (s n) (x n)) (h : Monotone s)
      (l : Tendsto x atTop (𝓝 z)) : Event (⋃ n, s n) z

variable {D} {s t : Set ℝ} {x y : R}

lemma Event.valid (a : D.Event s x) :
    MeasurableSet s ∧ x * x = x ∧ rr x = D.μ.real s := by
  letI := D.finite
  letI : ContinuousMul R := contMul
  induction a with
  | top => exact ⟨.univ, one_mul _, D.top⟩
  | ray t => exact ⟨measurableSet_Ioi, by rw [D.mul, max_self], D.rank t⟩
  | @diff s t x y a b h l r u v =>
    have e : (x-y)*(x-y) = x-y := by
      rw [sub_mul, mul_sub, mul_sub, u.2.1, l, r, v.2.1, sub_self, sub_zero]
    refine ⟨u.1.diff v.1, e, ?_⟩
    have ha := rr_add_of_orthogonal (x := x-y) (y := y) e v.2.1
      (by rw [sub_mul, l, v.2.1, sub_self]) (by rw [mul_sub, r, v.2.1, sub_self])
    rw [sub_add_cancel, u.2.2, v.2.2] at ha
    rw [measureReal_sdiff h v.1, ha, add_sub_cancel_right]
  | @lim s x z a h l ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, ?_, ?_⟩
    · exact tendsto_nhds_unique (l.mul l)
        (l.congr fun n => (ih n).2.1.symm)
    · have ht : Tendsto (fun n => D.μ.real (s n)) atTop (𝓝 (D.μ.real (⋃ n, s n))) :=
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)
      exact tendsto_nhds_unique (l.dist (tendsto_const_nhds (x := 0)))
        (ht.congr fun n => (ih n).2.2.symm)

end TailData

end

section

open RankedRing
namespace TailData
variable {R : Type*} [Ring R] [MetricSpace R] [RankedRing R]
  {D : TailData R} {s t : Set ℝ} {x y : R}

lemma Event.mix (a : D.Event s x)
    (base : ∀ r, x * D.p r = D.p r * x ∧ D.Event (s ∩ Ioi r) (x * D.p r))
    (b : D.Event t y) : x * y = y * x ∧ D.Event (s ∩ t) (x * y) := by
  letI : ContinuousMul R := contMul
  have xx := a.valid.2.1
  induction b with
  | top => simpa using And.intro (rfl : x = x) a
  | ray t => exact base t
  | @diff t u y z c d h l r v w =>
    rw [mul_sub, sub_mul]
    refine ⟨congrArg₂ (· - ·) v.1 w.1, ?_⟩
    have he : s ∩ (t \ u) = (s ∩ t) \ (s ∩ u) := by ext; simp; tauto
    rw [he]
    apply Event.diff v.2 w.2 (inter_subset_inter_right _ h)
    · calc
        x*y*(x*z) = x*(y*x)*z := by simp only [mul_assoc]
        _ = x*z := by rw [← v.1, ← mul_assoc, xx, mul_assoc, l]
    · calc
        x*z*(x*y) = x*(z*x)*y := by simp only [mul_assoc]
        _ = x*z := by rw [← w.1, ← mul_assoc, xx, mul_assoc, r]
  | @lim t y z c h l ih =>
    constructor
    · exact tendsto_nhds_unique (tendsto_const_nhds.mul l)
        ((l.mul tendsto_const_nhds).congr fun n => (ih n).1.symm)
    · rw [inter_iUnion]
      exact Event.lim (fun n => (ih n).2)
        (fun _ _ e => inter_subset_inter_right _ (h e)) (tendsto_const_nhds.mul l)

lemma Event.meet (a : D.Event s x) (b : D.Event t y) :
    x * y = y * x ∧ D.Event (s ∩ t) (x * y) := by
  apply a.mix _ b
  intro r
  have step (t : ℝ) :
      D.p r * D.p t = D.p t * D.p r ∧ D.Event (Ioi r ∩ Ioi t) (D.p r * D.p t) := by
    rw [D.mul, D.mul, max_comm t, Ioi_inter_Ioi]
    exact ⟨rfl, .ray _⟩
  have v := (Event.ray (D := D) r).mix step a
  exact ⟨v.1.symm, by rw [inter_comm, ← v.1]; exact v.2⟩

lemma Event.nested (a : D.Event s x) (b : D.Event t y) (h : t ⊆ s) :
    x * y = y ∧ y * x = y := by
  obtain ⟨eq, e⟩ := a.meet b
  rw [inter_eq_right.mpr h] at e
  have sub := Event.diff b e (Subset.rfl)
    (by rw [← mul_assoc, ← eq, mul_assoc, b.valid.2.1])
    (by rw [mul_assoc, b.valid.2.1])
  have z := sub.valid.2.2
  rw [sdiff_self, measureReal_empty] at z
  have zero : y - x*y = 0 := dist_eq_zero.mp z
  exact ⟨(sub_eq_zero.mp zero).symm, eq.symm.trans (sub_eq_zero.mp zero).symm⟩

lemma Event.unique (a : D.Event s x) (b : D.Event s y) : x = y :=
  (b.nested a Subset.rfl).2.symm.trans (a.nested b Subset.rfl).1

lemma Event.sdiff (a : D.Event s x) (b : D.Event t y) (h : t ⊆ s) :
    D.Event (s \ t) (x-y) := by
  exact .diff a b h (a.nested b h).1 (a.nested b h).2

lemma Event.compl (a : D.Event s x) : D.Event sᶜ (1-x) := by
  simpa only [compl_eq_univ_sdiff] using Event.sdiff .top a (subset_univ s)

end TailData

end

section

open RankedRing
namespace TailData
variable {R : Type*} [Ring R] [MetricSpace R] [RankedRing R]
  {D : TailData R} {s t : Set ℝ} {x y : R}

lemma Event.join (a : D.Event s x) (b : D.Event t y) :
    D.Event (s ∪ t) (1 - (1 - x) * (1 - y)) := by
  simpa only [compl_inter, compl_compl] using (a.compl.meet b.compl).2.compl

lemma Event.mono_dist (a : D.Event s x) (b : D.Event t y) (h : t ⊆ s) :
    dist x y = D.μ.real s - D.μ.real t := by
  letI := D.finite
  rw [← rr_sub_eq_dist, (a.sdiff b h).valid.2.2, measureReal_sdiff h b.valid.1]

lemma cauchy_mono {s : ℕ → Set ℝ} {x : ℕ → R}
    (a : ∀ n, D.Event (s n) (x n)) (h : Monotone s) : CauchySeq x := by
  letI := D.finite
  have ht : Tendsto (fun n => D.μ.real (s n)) atTop (𝓝 (D.μ.real (⋃ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)
  refine cauchySeq_of_le_tendsto_0' (fun n => D.μ.real (⋃ k, s k) - D.μ.real (s n)) ?_ ?_
  · intro i j hij
    rw [dist_comm, (a j).mono_dist (a i) (h hij)]
    exact sub_le_sub (measureReal_mono (subset_iUnion s j)) le_rfl
  · simpa using (tendsto_const_nhds (x := D.μ.real (⋃ n, s n))).sub ht

variable [CompleteSpace R] (D)

theorem exists_event (s : Set ℝ) (hs : MeasurableSet s) : ∃ x, D.Event s x := by
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => ∃ v, D.Event t v)
    ((borel_eq_generateFrom_Ioi ℝ)) isPiSystem_Ioi ?_ ?_ ?_ ?_ s hs
  · simpa using (show ∃ v, D.Event univᶜ v from ⟨_, (Event.top (D := D)).compl⟩)
  · rintro _ ⟨u,rfl⟩
    exact ⟨_, .ray u⟩
  · rintro t _ ⟨v,hv⟩
    exact ⟨_, hv.compl⟩
  · intro f _ _ hf
    have a (n : ℕ) : ∃ v, D.Event (accumulate f n) v := by
      induction n with
      | zero => simpa [accumulate] using hf 0
      | succ n ih =>
        rw [accumulate_succ]
        obtain ⟨x,hx⟩ := ih
        obtain ⟨y,hy⟩ := hf (n+1)
        exact ⟨_, hx.join hy⟩
    choose x hx using a
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy_mono hx monotone_accumulate)
    rw [← iUnion_accumulate]
    exact ⟨z, Event.lim hx monotone_accumulate hz⟩

def event (s : Set ℝ) : R :=
  if hs : MeasurableSet s then (D.exists_event s hs).choose else 0

lemma spec (hs : MeasurableSet s) : D.Event s (D.event s) := by
  rw [event, dif_pos hs]
  exact (D.exists_event s hs).choose_spec

lemma top_eq : D.event univ = 1 := (D.spec .univ).unique .top

lemma ray_eq (t : ℝ) : D.event (Ioi t) = D.p t :=
  (D.spec measurableSet_Ioi).unique (.ray t)

lemma compl_eq (hs : MeasurableSet s) : D.event sᶜ = 1 - D.event s :=
  (D.spec hs.compl).unique (D.spec hs).compl

lemma inter_eq (hs : MeasurableSet s) (ht : MeasurableSet t) :
    D.event (s ∩ t) = D.event s * D.event t :=
  (D.spec (hs.inter ht)).unique ((D.spec hs).meet (D.spec ht)).2

lemma rank_eq (hs : MeasurableSet s) : rr (D.event s) = D.μ.real s :=
  (D.spec hs).valid.2.2

lemma converge {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n)) (h : Monotone s) :
    Tendsto (fun n => D.event (s n)) atTop (𝓝 (D.event (⋃ n, s n))) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy_mono (fun n => D.spec (hs n)) h)
  rw [(D.spec (MeasurableSet.iUnion hs)).unique (Event.lim (fun n => D.spec (hs n)) h hz)]
  exact hz

end TailData

end

section

open RankedRing
namespace TailData
variable {R : Type*} [Ring R] [MetricSpace R] [RankedRing R]
  {D : TailData R} {s t : Set ℝ} {x y : R}

variable [CompleteSpace R] (D)

lemma sdiff_eq (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    D.event (s \ t) = D.event s - D.event t :=
  (D.spec (hs.diff ht)).unique ((D.spec hs).sdiff (D.spec ht) h)

/- Verify a mask law on rays, nested differences, and increasing limits. -/
include D in
lemma induction {Q : Set ℝ → Prop} (hu : Q univ)
    (hr : ∀ t, Q (Ioi t))
    (hd : ∀ s t, MeasurableSet s → MeasurableSet t → t ⊆ s → Q s → Q t → Q (s \ t))
    (hl : ∀ s : ℕ → Set ℝ, (∀ n, MeasurableSet (s n)) → Monotone s →
        (∀ n, Q (s n)) → Q (⋃ n, s n)) (hs : MeasurableSet s) : Q s := by
  have aux {t : Set ℝ} {y : R} (hit : D.Event t y) : Q t := by
    induction hit with
    | top => exact hu
    | ray u => exact hr u
    | diff a b h _ _ i j => exact hd _ _ a.valid.1 b.valid.1 h i j
    | lim a h _ i => exact hl _ (fun n => (a n).valid.1) h i
  exact aux (D.spec hs)

end TailData

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux

theorem onInv {C : Sheet} {X Y : C.Ob} {f : C.Arr} (h : f.On X Y) :
    f.inv.On Y X := ⟨(src_inv f).trans h.tgt, (tgt_inv f).trans h.src⟩

theorem spec_inverse {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A B : W.C.Ob}
    {q : W.C.Arr} (e : v.Extended) (hd : 0 ≤ d) (ha : W.Bundle A) (hb : W.Bundle B)
    (hq : q.On A B) (i : (W.η.arr q).Iso) (j : (v.redArr d q).Iso) :
    v.Specializes d B A (W.η.arr q).inv (v.redArr d q).inv := by
  have s := specializes_arr e hd ha hb hq
  have r := onInv s.on
  have r' := onInv s.on'
  refine specializes_of_le e hd hb ha r r' ?_
  let U := v.red d B
  let V := v.red d A
  have le : v.spec d (B.plus A) (W.η.arr q).inv.graph ≤ (U.plus V).full := by
    unfold U V
    rw [← red_plus v hd hb ha]
    exact e.spec_le hd (dom_graph hb ha r)
  intro z hz
  have hz' := le hz
  let x := U.fst V z
  let y := U.snd V z
  have hx : x ∈ U.full := (fst_on U V).apply_mem _
  have hy : y ∈ V.full := (snd_on U V).apply_mem _
  have hzip : ClosureStCosetService.LocalAux.zip U V x y ∈
      v.spec d (B.plus A) (W.η.arr q).inv.graph := by
    rw [ClosureStCosetService.LocalAux.unzip _ _ hz']
    exact hz
  have sq : (W.η.arr q).comp (W.η.arr q).inv =
      (W.η.ob B).id.comp (W.η.arr B.id) := by
    rw [i.comp_inv, s.on.tgt, W.η.arr_idT, Arr.id_comp (Ob.tgt_id _)]
  have eq := spec_equation (specializes_id e hd hb) e hb ha r (id_on B) hq sq hzip
  rw [redArr_id, Ob.id_apply hx, Ob.id_apply hx] at eq
  have hg : (v.redArr d q).inv x = y := by
    rw [eq]
    exact j.inv_apply_apply (by rw [s.on'.src]; exact hy)
  have key := (Arr.zip_mem_graph (f := (v.redArr d q).inv)
    (show y ∈ (v.redArr d q).inv.tgt.full by rw [r'.tgt]; exact hy)).mpr hg
  rw [r'.src, r'.tgt] at key
  rw [← ClosureStCosetService.LocalAux.unzip _ _ hz']
  exact key

lemma spec_zero {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A : W.C.Ob}
    (e : v.Extended) (hd : 0 ≤ d) (ha : W.Bundle A) :
    v.Specializes d A A ((W.η.ob A).zero (W.η.ob A)) ((v.red d A).zero (v.red d A)) := by
  have s := specializes_id e hd ha
  have k := spec_sub s s e
  have zero {C : Sheet} (X : C.Ob) : X.id - X.id = X.zero X := by
    simpa only [Hom.arr_sub, Hom.arr_one, Hom.arr_zero] using
      congrArg Hom.arr (sub_self (1 : X.End))
  rw [zero, zero] at k
  exact k

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux

lemma split_through (B : Box) (t : ℝ) :
    B.hi ≤ t ∨ t ≤ B.lo ∨ ∃ L R, BoxBin B L R ∧ L.hi = t := by
  rcases le_or_gt B.hi t with h|h
  · exact .inl h
  rcases le_or_gt t B.lo with k|k
  · exact .inr (.inl k)
  exact .inr (.inr
    ⟨B.withBand ⟨B.lo,t,k,(sub_le_sub_right h.le _).trans B.small⟩,
     B.withBand ⟨t,B.hi,h,(sub_le_sub_left k.le _).trans B.small⟩,
     ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩, rfl⟩)

lemma left_hi {A B L R : Box} (s : BoxBin B L R) (ha : A ≤ B)
    (h : A.hi ≤ L.hi) : A ≤ L :=
  ⟨⟨s.band.lo.le.trans ha.1.1, h⟩, ha.2.trans s.h_left.ge⟩

lemma right_lo {A B L R : Box} (s : BoxBin B L R) (ha : A ≤ B)
    (h : R.lo ≤ A.lo) : A ≤ R :=
  ⟨⟨h, ha.1.2.trans s.band.hi.ge⟩, ha.2.trans s.h_right.ge⟩

theorem cut_ext {C : Sheet} (B : Box) (X : C.Ob) (r : Box → C.Arr)
    (src : ∀ A, (r A).src = X) (self : r B = X.id)
    (split : ∀ {L R}, BoxBin B L R → ((r L).pair (r R)).Mono)
    (t : ℝ) {f g : C.Arr} (hf : f.tgt = X) (hg : g.tgt = X)
    (left : ∀ A : Box, A ≤ B → A.hi ≤ t → (r A).comp f = (r A).comp g)
    (right : ∀ A : Box, A ≤ B → t ≤ A.lo → (r A).comp f = (r A).comp g) :
    f = g := by
  rcases split_through B t with h|h|⟨L,R,s,rfl⟩
  · simpa only [self, id_comp hf, id_comp hg] using left B le_rfl h
  · simpa only [self, id_comp hf, id_comp hg] using right B le_rfl h
  · refine (split s).cancel (by rw [Arr.src_pair, src, hf]) (by rw [Arr.src_pair, src, hg]) ?_
    have e := (src L).trans (src R).symm
    rw [Arr.pair_comp e, Arr.pair_comp e, left _ s.left le_rfl, right _ s.right s.band.mid.le]

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

abbrev GS (F : W.C.RF) (B : Box) (w : ℝ) := W.η.ob (F.S B w)
abbrev GR (F : W.C.RF) (B A : Box) (w : ℝ) := W.η.arr (F.res B A w)

theorem GRon (h : F.PeriodRF P) (B A : Box) (w : ℝ) : (GR F B A w).On (GS F B w) (GS F A w) :=
  W.η.arr_on (h.valid.res ..)

theorem GRcomp (h : F.PeriodRF P) {B A D : Box} (ha : A ≤ B) (hd : D ≤ A) (w : ℝ) :
    (GR F A D w).comp (GR F B A w) = GR F B D w := by
  unfold GR
  rw [← W.η.arr_compT ((h.valid.res B A w).tgt.trans (h.valid.res A D w).src.symm),
    h.res_comp ha hd]

theorem iso_pair {B L R : Box} (h : F.PeriodRF P) (s : BoxBin B L R) (w : ℝ) :
    (W.η.arr ((F.res B L w).pair (F.res B R w))).Iso := by
  obtain ⟨_, hp⟩ := P.exists_mem
  exact localIso_generic (periodRF_localIso_res_pair h hp s w)
    (pair_on (h.valid.res ..) (h.valid.res ..)) (h.bundle_S B w)
    (bundle_plus (h.bundle_S L w) (h.bundle_S R w))

theorem iso_generic_pair {B L R : Box} (h : F.PeriodRF P) (s : BoxBin B L R) (w : ℝ) :
    ((GR F B L w).pair (GR F B R w)).Iso := by
  have e := iso_pair h s w
  rw [W.η.arr_pairT ((h.valid.res B L w).src.trans (h.valid.res B R w).src.symm)] at e
  exact e

theorem cut_unique (h : F.PeriodRF P) (B : Box) (w t : ℝ) {f g : W.G.Arr}
    (hf : f.tgt = GS F B w) (hg : g.tgt = GS F B w)
    (left : ∀ A : Box, A ≤ B → A.hi ≤ t → (GR F B A w).comp f = (GR F B A w).comp g)
    (right : ∀ A : Box, A ≤ B → t ≤ A.lo → (GR F B A w).comp f = (GR F B A w).comp g) :
    f = g :=
  cut_ext B (GS F B w) (fun A => GR F B A w) (fun A => (GRon h B A w).src)
    (by unfold GR; rw [h.res_self, W.η.arr_idT]) (fun s => (iso_generic_pair h s w).mono)
    t hf hg left right

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

structure Ray (F : W.C.RF) (B : Box) (w t : ℝ) (f : W.G.Arr) : Prop where
  on : f.On (GS F B w) (GS F B w)
  left {A : Box} : A ≤ B → A.hi ≤ t →
    (GR F B A w).comp f = (GS F B w).zero (GS F A w)
  right {A : Box} : A ≤ B → t ≤ A.lo →
    (GR F B A w).comp f = GR F B A w
  rank : len f = F.ρ * B.h * max (B.hi - max B.lo t) 0
  spec {P : GoodSet} : F.PeriodRF P → ∀ {p}, p ∈ P → ∀ {d}, 0 ≤ d →
    (W.place (some p)).Specializable d (F.S B w) (F.S B w) f

def ray (F : W.C.RF) (B : Box) (w t : ℝ) : (GS F B w).End :=
  @Classical.epsilon _ ⟨0⟩ (fun f => Ray F B w t f.arr)

lemma ray_left (h : F.PeriodRF P) {B : Box} {w t : ℝ} (ht : B.hi ≤ t) :
    Ray F B w t ((GS F B w).zero (GS F B w)) where
  on := ⟨rfl,rfl⟩
  left {A} _ _ := by rw [comp_zero, (GRon h B A w).tgt]
  right {A} ha h' := ((ha.1.2.trans (ht.trans h')).not_gt A.lo_lt_hi).elim
  rank := by
    rw [Ob.len_zero, max_eq_right (sub_nonpos.mpr (ht.trans (le_max_right ..))), mul_zero]
  spec _ p _ _ hd := ⟨_, spec_zero (W.extended (some p)) hd (h.bundle_S ..)⟩

lemma ray_right (h : F.PeriodRF P) {B : Box} {w t : ℝ} (ht : t ≤ B.lo) :
    Ray F B w t (GS F B w).id where
  on := ⟨rfl,rfl⟩
  left {A} ha h' := ((h'.trans (ht.trans ha.1.1)).not_gt A.lo_lt_hi).elim
  right {A} _ _ := Arr.comp_id (GRon h B A w).src
  rank := by
    rw [Ob.len_id, show (GS F B w).rk = W.r (F.S B w) from rfl, h.rank_S, Box.mass,
      Band.ell, max_eq_left ht, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le), mul_assoc]
  spec _ p _ _ hd := ⟨_, specializes_id (W.extended (some p)) hd (h.bundle_S ..)⟩

lemma ray_inner {B L R : Box} (h : F.PeriodRF P) (s : BoxBin B L R) (w : ℝ) :
    ∃ f, Ray F B w L.hi f := by
  let e := (F.res B L w).pair (F.res B R w)
  let i := ((F.S L w).inr (F.S R w)).comp (F.res B R w)
  have he : e.On (F.S B w) ((F.S L w).plus (F.S R w)) :=
    pair_on (h.valid.res ..) (h.valid.res ..)
  have hi : i.On (F.S B w) ((F.S L w).plus (F.S R w)) :=
    (inr_on _ _).comp (h.valid.res ..)
  have iso : (W.η.arr e).Iso := iso_pair h s w
  let f := (W.η.arr e).inv.comp (W.η.arr i)
  have hf : f.On (GS F B w) (GS F B w) :=
    (onInv (W.η.arr_on he)).comp (W.η.arr_on hi)
  have l := GRon h B L w
  have r := GRon h B R w
  have square :
      ((GR F B L w).pair (GR F B R w)).comp f =
        ((GS F L w).inr (GS F R w)).comp (GR F B R w) := by
    have heq : W.η.arr e = (GR F B L w).pair (GR F B R w) :=
      W.η.arr_pairT ((h.valid.res B L w).src.trans (h.valid.res B R w).src.symm)
    rw [← heq]
    unfold f
    rw [← Arr.comp_assoc, iso.comp_inv,
      Arr.id_comp ((W.η.arr_on hi).tgt.trans (W.η.arr_on he).tgt.symm)]
    unfold i
    rw [W.η.arr_compT ((h.valid.res B R w).tgt.trans (Ob.src_inr _ _).symm), W.η.arr_inrT]
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro A ha ht
    have a := congrArg (fun k => ((GS F L w).fst (GS F R w)).comp k) square
    clear_value f
    have pr := Arr.fst_comp_pair (GR F B L w) (GR F B R w)
    rw [l.tgt, r.tgt] at pr
    rw [← Arr.comp_assoc, pr, ← Arr.comp_assoc, Ob.fst_inr, Arr.zero_comp, r.src] at a
    rw [← GRcomp h s.left (left_hi s ha ht), Arr.comp_assoc, a, Arr.comp_zero, (GRon h L A w).tgt]
  · intro A ha ht
    have a := congrArg (fun k => ((GS F L w).snd (GS F R w)).comp k) square
    clear_value f
    rw [← Arr.comp_assoc, Arr.snd_comp_pair l.tgt r.tgt (l.src.trans r.src.symm),
      ← Arr.comp_assoc, Ob.snd_inr, Arr.id_comp r.tgt] at a
    rw [← GRcomp h s.right (right_lo s ha (s.band.mid.ge.trans ht)), Arr.comp_assoc, a]
  · have e := iso_generic_pair h s w
    have er := (Ob.epi_snd (X := GS F L w) (Y := GS F R w)).comp e.epi
      ((pair_on l r).tgt.trans (Ob.src_snd _ _).symm)
    rw [Arr.snd_comp_pair l.tgt r.tgt (l.src.trans r.src.symm)] at er
    rw [← e.mono.len_comp (f := f) (hf.tgt.trans (pair_on l r).src.symm), square,
      Ob.mono_inr.len_comp (r.tgt.trans (Ob.src_inr _ _).symm), er.len_eq, r.tgt,
      show (GS F R w).rk = W.r (F.S R w) from rfl, h.rank_S, Box.mass,
      max_eq_right (s.band.lo.ge.trans L.lo_lt_hi.le), Band.ell, ← s.band.hi, s.band.mid,
      max_eq_left (sub_nonneg.mpr R.lo_lt_hi.le), s.h_right, mul_assoc]
  · intro _ h' p hp d hd
    have both := bundle_plus (h.bundle_S L w) (h.bundle_S R w)
    have si := specializes_arr (W.extended (some p)) hd (h.bundle_S B w) both hi
    have se := spec_inverse (W.extended (some p)) hd (h.bundle_S B w) both he iso
      (periodRF_localIso_res_pair h' hp s w d hd)
    exact ⟨_, spec_comp se si (W.extended _)⟩

lemma ray_spec (h : F.PeriodRF P) (B : Box) (w t : ℝ) : Ray F B w t (ray F B w t).arr := by
  have : ∃ f, Ray F B w t f := by
    rcases split_through B t with a|a|⟨L,R,s,rfl⟩
    · exact ⟨_, ray_left h a⟩
    · exact ⟨_, ray_right h a⟩
    · exact ray_inner h s w
  obtain ⟨f, hf⟩ := this
  exact Classical.epsilon_spec (p := fun k : (GS F B w).End => Ray F B w t k.arr) ⟨⟨f,hf.on⟩,hf⟩

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

theorem ray_res (h : F.PeriodRF P) (B A : Box) (w t : ℝ) :
    (ray F A w t).arr.comp (GR F B A w) = (GR F B A w).comp (ray F B w t).arr := by
  have g := GRon h B A w
  by_cases ha : A ≤ B
  · apply cut_unique h A w t (by rw [tgt_comp, Hom.tgt_arr]) (by rw [tgt_comp, g.tgt])
    · intro D hd ht
      rw [← comp_assoc, (ray_spec h ..).left hd ht, zero_comp, ← comp_assoc,
        GRcomp h ha hd, (ray_spec h ..).left (hd.trans ha) ht, g.src]
    · intro D hd ht
      rw [← comp_assoc, (ray_spec h ..).right hd ht, ← comp_assoc, GRcomp h ha hd,
        (ray_spec h ..).right (hd.trans ha) ht]
  · unfold GR
    rw [h.res_zero ha, W.η.arr_zeroT, comp_zero, zero_comp, Hom.src_arr, Hom.tgt_arr]

abbrev GA (F : W.C.RF) (B : Box) (p : Nat.Primes) (u v : ℝ) :=
  W.η.arr ((F.slot B).rad p u v)

theorem GAon (h : F.PeriodRF P) (B : Box) (p : Nat.Primes) (u v : ℝ) :
    (GA F B p u v).On (GS F B u) (GS F B v) :=
  W.η.arr_on ((h.valid.slot B).rad p u v)

theorem ray_rad (h : F.PeriodRF P) (B : Box) (p : Nat.Primes) (u v t : ℝ) :
    (ray F B v t).arr.comp (GA F B p u v) = (GA F B p u v).comp (ray F B u t).arr := by
  have sq (A) : (GR F B A v).comp (GA F B p u v) = (GA F A p u v).comp (GR F B A u) := by
    have a := (h.valid.slot B).rad p u v
    have b := (h.valid.slot A).rad p u v
    have au : ((F.slot B).rad p u v).tgt = (F.res B A v).src :=
      a.tgt.trans (h.valid.res B A v).src.symm
    have bu : (F.res B A u).tgt = ((F.slot A).rad p u v).src :=
      (h.valid.res B A u).tgt.trans b.src.symm
    unfold GR GA
    rw [← W.η.arr_compT au, ← W.η.arr_compT bu, (h.res_hom B A).rad]
  have g := GAon h B p u v
  apply cut_unique h B v t (by rw [tgt_comp, Hom.tgt_arr]) (by rw [tgt_comp, g.tgt])
  · intro A ha ht
    rw [← comp_assoc, (ray_spec h ..).left ha ht, zero_comp, ← comp_assoc, sq,
      comp_assoc, (ray_spec h ..).left ha ht, comp_zero, g.src, (GAon h A p u v).tgt]
  · intro A ha ht
    rw [← comp_assoc, (ray_spec h ..).right ha ht, ← comp_assoc, sq, comp_assoc,
      (ray_spec h ..).right ha ht]

theorem ray_mul (h : F.PeriodRF P) (B : Box) (w s t : ℝ) :
    ray F B w s * ray F B w t = ray F B w (max s t) := by
  apply Hom.ext
  rw [Hom.arr_mul]
  apply cut_unique h B w (max s t) (by rw [tgt_comp, Hom.tgt_arr]) (Hom.tgt_arr _)
  · intro A ha ht
    rw [(ray_spec h ..).left ha ht]
    rcases le_max_iff.mp ht with hs|ht'
    · rw [← comp_assoc, (ray_spec h ..).left ha hs, zero_comp, Hom.src_arr]
    rw [← comp_assoc, ← ray_res h, comp_assoc, (ray_spec h ..).left ha ht',
      comp_zero, Hom.tgt_arr]
  · intro A ha ht
    rw [(ray_spec h ..).right ha ht, ← comp_assoc, (ray_spec h ..).right ha
      ((le_max_left ..).trans ht), (ray_spec h ..).right ha ((le_max_right ..).trans ht)]

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

def spectral (h : F.PeriodRF P) (B : Box) (w : ℝ) : TailData (GS F B w).End where
  p := ray F B w
  μ := Real.toNNReal (F.ρ * B.h) • volume.restrict B.carrier
  finite := by
    have : IsFiniteMeasure (volume.restrict B.carrier) :=
      isFiniteMeasure_restrict.mpr (by rw [Band.carrier, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    infer_instance
  top := by
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg (rf_ρ_nonneg F) B.h_nonneg),
      measureReal_restrict_apply .univ, univ_inter, Band.carrier, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le), rr_one, show (GS F B w).rk = W.r (F.S B w) from rfl,
      h.rank_S, Box.mass, Band.ell, mul_assoc]
  rank t := by
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg (rf_ρ_nonneg F) B.h_nonneg),
      measureReal_restrict_apply measurableSet_Ioi, Band.carrier, Ioi_inter_Ioo, Real.volume_real_Ioo,
      rr_eq, (ray_spec h B w t).rank, max_comm t B.lo]
  mul := ray_mul h B w

def projH (h : F.PeriodRF P) (B : Box) (w : ℝ) (s : Set ℝ) : (GS F B w).End := by
  letI := complete_hom (GS F B w) (GS F B w)
  exact (spectral h B w).event s

abbrev projA (h : F.PeriodRF P) (B : Box) (w : ℝ) (s : Set ℝ) :=
  (projH h B w s).arr

lemma projHit (h : F.PeriodRF P) (B : Box) (w : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (spectral h B w).Event s (projH h B w s) := by
  letI := complete_hom (GS F B w) (GS F B w)
  exact (spectral h B w).spec hs

lemma proj_univ (h : F.PeriodRF P) (B : Box) (w : ℝ) :
    projA h B w univ = (GS F B w).id :=
  congrArg Hom.arr ((projHit h B w .univ).unique .top)

lemma proj_ray (h : F.PeriodRF P) (B : Box) (w t : ℝ) :
    projA h B w (Ioi t) = (ray F B w t).arr :=
  congrArg Hom.arr ((projHit h B w measurableSet_Ioi).unique (.ray _))

lemma proj_diff (h : F.PeriodRF P) (B : Box) (w : ℝ) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (l : t ⊆ s) :
    projA h B w (s \ t) = projA h B w s - projA h B w t :=
  congrArg Hom.arr ((projHit h B w (hs.diff ht)).unique
    ((projHit h B w hs).sdiff (projHit h B w ht) l))

lemma proj_lim (h : F.PeriodRF P) (B : Box) (w : ℝ) {s : ℕ → Set ℝ}
    (hs : ∀ n, MeasurableSet (s n)) (l : Monotone s) :
    Tendsto (fun n => projA h B w (s n)) atTop (𝓝 (projA h B w (⋃ n, s n))) := by
  letI := complete_hom (GS F B w) (GS F B w)
  exact (Hom.isometry_arr.continuous.tendsto _).comp ((spectral h B w).converge hs l)

lemma mask_induct (h : F.PeriodRF P) (B : Box) (w : ℝ) {s : Set ℝ} {Q : Set ℝ → Prop}
    (hu : Q univ) (hr : ∀ t, Q (Ioi t))
    (hd : ∀ s t, MeasurableSet s → MeasurableSet t → t ⊆ s → Q s → Q t → Q (s \ t))
    (hl : ∀ s : ℕ → Set ℝ, (∀ n, MeasurableSet (s n)) → Monotone s →
        (∀ n, Q (s n)) → Q (⋃ n, s n)) (hs : MeasurableSet s) : Q s := by
  letI := complete_hom (GS F B w) (GS F B w)
  exact (spectral h B w).induction hu hr hd hl hs

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux

section
variable {C : Sheet} {f g : C.Arr}

lemma sub_after (p : f.Par g) (a : C.Arr) :
    (f-g).comp a = f.comp a - g.comp a := by
  refine Arr.ext rfl rfl fun x => ?_
  have q : (f.comp a).Par (g.comp a) := ⟨rfl,p.2⟩
  rw [Arr.sub_apply q, comp_apply, Arr.sub_apply p, comp_apply, comp_apply]

lemma before_sub (a : C.Arr) (p : f.Par g) :
    a.comp (f-g) = a.comp f - a.comp g := by
  refine Arr.ext rfl rfl fun x => ?_
  have q : (a.comp f).Par (a.comp g) := ⟨p.1,rfl⟩
  rw [Arr.sub_apply q, comp_apply, Arr.sub_apply p, map_sub, comp_apply, comp_apply]

variable [C.Length] [C.Ranked]

lemma arr_distance (p : f.Par g) : dist f g = len (f-g) := by
  refine (Arr.dist_eq_graph p).trans ?_
  rw [Arr.dist_graph p]
  ring

lemma after_lim (a : C.Arr) {f : ℕ → C.Arr}
    (hp : ∀ n, (f n).Par g) (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => (f n).comp a) atTop (𝓝 (g.comp a)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp h)
  intro n
  have q : ((f n).comp a).Par (g.comp a) := ⟨rfl,(hp n).2⟩
  rw [arr_distance q, arr_distance (hp n), ← sub_after (hp n)]
  exact len_comp_le_left ..

lemma before_lim (a : C.Arr) {f : ℕ → C.Arr}
    (hp : ∀ n, (f n).Par g) (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => a.comp (f n)) atTop (𝓝 (a.comp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp h)
  intro n
  have q : (a.comp (f n)).Par (a.comp g) := ⟨(hp n).1,rfl⟩
  rw [arr_distance q, arr_distance (hp n), ← before_sub a (hp n)]
  exact len_comp_le_right ..

end

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

theorem proj_comm (h : F.PeriodRF P) {B A : Box} {u v : ℝ} {a : W.G.Arr}
    (ha : a.On (GS F B u) (GS F A v))
    (base : ∀ t, (ray F A v t).arr.comp a = a.comp (ray F B u t).arr)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (projA h A v s).comp a = a.comp (projA h B u s) := by
  have par (D w s t) : (projA h D w s).Par (projA h D w t) :=
    (projH h D w s).on.par (projH h D w t).on
  refine mask_induct h B u (Q := fun z => (projA h A v z).comp a = a.comp (projA h B u z))
    ?_ ?_ ?_ ?_ hs
  · rw [proj_univ, proj_univ, Arr.id_comp ha.tgt, Arr.comp_id ha.src]
  · intro t
    rw [proj_ray h A v t, proj_ray h B u t]
    exact base t
  · intro s t sm tm st i j
    rw [proj_diff h A v sm tm st, proj_diff h B u sm tm st,
      sub_after (par ..), before_sub _ (par ..), i, j]
  · intro f fm mono ih
    have L := after_lim a (fun n => par A v (f n) _) (proj_lim h A v fm mono)
    have R := before_lim a (fun n => par B u (f n) _) (proj_lim h B u fm mono)
    exact tendsto_nhds_unique (L.congr ih) R

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A B : W.C.Ob}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

lemma sp_mono {X Y : W.G.Cut} (e : v.Extended) (hd : 0 ≤ d) (x : W.Host A X)
    (y : W.Host A Y) (le : X ≤ Y) : v.spec d A X ≤ v.spec d A Y := by
  have := e.map_spec hd x y (id_on A)
    (by rw [W.η.arr_idT, Ob.map_id, inf_eq_left.mpr x.le]; exact le)
  rwa [redArr_id, Ob.map_id, inf_eq_left.mpr (e.spec_le hd x)] at this

lemma gap_graph_bound (e : v.Extended) (p : 0 ≤ d) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f.On (W.η.ob A) (W.η.ob B)) (hg : g.On (W.η.ob A) (W.η.ob B)) :
    W.charge.gap (v.spec d (A.plus B) f.graph) (v.spec d (A.plus B) g.graph)
      ≤ v.weight * d * dist f g := by
  have x := dom_graph a b hf
  have y := dom_graph a b hg
  have z : W.Host (A.plus B) (f.graph ⊓ g.graph) := ⟨x.bundle,inf_le_left.trans x.le⟩
  have m := charge_strict_mono_le (tor_strict (tor_red v p (A.plus B)))
    (inf_le_left.trans (e.spec_le p x))
    (le_inf (sp_mono e p z x inf_le_left) (sp_mono e p z y inf_le_right))
  rw [e.charge_spec p z] at m
  rw [Charge.gap, e.charge_spec p x, arr_distance (hf.par hg), ← Arr.gap_graph (hf.par hg),
      HeckeWeil.AR.gap, mul_sub, sub_le_sub_iff_left]
  exact m

lemma graph_total (e : v.Extended) (p : 0 ≤ d) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f.On (W.η.ob A) (W.η.ob B))
    (total : ((v.red d A).fst (v.red d B)).map (v.spec d (A.plus B) f.graph) =
      (v.red d A).full) :
    v.Specializable d A B f := by
  suffices k : (v.red d A).IsGraph (v.red d B) (v.spec d (A.plus B) f.graph) by
    obtain ⟨g,hg,r⟩ := k.exists_arr
    exact ⟨g,p,a,b,hf,hg,r.symm⟩
  have l := e.spec_le p (dom_graph a b hf)
  rw [red_plus v p a b] at l
  refine ⟨l,total,Eq.symm ?_⟩
  apply eq_of_charge_red (A := B) v p (Arr.comap_le_full _ _) bot_le
  rw [W.charge.zero, W.charge.comap_mono_arr (mono_inr), im_inr, ← ker_fst, inf_comm]
  have c := W.charge.map ((v.red d A).fst (v.red d B)) l
  rw [total, W.charge.full, charge_spec_graph e p a b hf] at c
  exact le_of_eq (add_left_cancel (c.trans (add_zero _).symm))

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A B : W.C.Ob}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

lemma sp_deficit (e : v.Extended) (s : v.Specializes d A B g g')
    (hf : f.On (W.η.ob A) (W.η.ob B)) :
    W.charge.gap (v.red d A).full
      (((v.red d A).fst (v.red d B)).map (v.spec d (A.plus B) f.graph))
      ≤ v.weight * d * dist g f := by
  have ga := e.spec_le s.nonneg (dom_graph s.left s.right s.on)
  have fa := e.spec_le s.nonneg (dom_graph s.left s.right hf)
  have st := tor_strict (tor_red v s.nonneg (A.plus B))
  rw [red_plus v s.nonneg s.left s.right] at ga fa st
  have ht := s.on'.isGraph.total
  rw [← s.graph] at ht
  rw [← ht, W.charge.gap_map _ ga]
  refine le_trans ?_ (gap_graph_bound e s.nonneg s.left s.right s.on hf)
  rw [Charge.gap, Charge.gap]
  apply sub_le_sub le_rfl
  exact charge_strict_mono_le st (inf_le_left.trans ga)
    (inf_le_inf le_rfl ((map_le_iff_le_comap fa).mp le_rfl))

lemma sp_lim (e : v.Extended) (hf : f.On (W.η.ob A) (W.η.ob B))
    {u : ℕ → W.G.Arr} (hu : Tendsto u atTop (𝓝 f))
    (su : ∀ n, v.Specializable d A B (u n)) : v.Specializable d A B f := by
  have s := specializable_spec (su 0)
  apply graph_total e s.nonneg s.left s.right hf
  have t : Tendsto (fun n => v.weight * d * dist (u n) f) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hu).const_mul (v.weight*d)
  have le := ge_of_tendsto' t fun n => sp_deficit e (specializable_spec (su n)) hf
  have m : ((v.red d A).fst (v.red d B)).map (v.spec d (A.plus B) f.graph)
      ≤ (v.red d A).full := Arr.map_le_full _ _
  rw [Charge.gap, inf_of_le_right m, sub_nonpos] at le
  exact eq_of_charge_red v s.nonneg le_rfl m le

lemma shadow_bound (s : v.Specializes d A B f f') (t : v.Specializes d A B g g')
    (e : v.Extended) : W.charge.arr (f' - g') ≤ v.weight * d * dist f g := by
  rw [← W.charge.gap_graph (s.on'.par t.on'), ← s.graph, ← t.graph]
  exact gap_graph_bound e s.nonneg s.left s.right s.on t.on

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux

section
variable {C : Sheet} {X Y : C.Ob} {q : C.Charge}
lemma normal_sub {a b : C.Arr} (ha : a.On X Y) : (a-b).On X Y :=
  ⟨(src_sub ..).trans ha.src,(tgt_sub ..).trans ha.tgt⟩

lemma positive_sub {U : C.Cut} (hq : q.Strict Y.full) (h : U ≤ Y.full) : 0 ≤ q U := by
  rw [← q.zero]
  exact charge_strict_mono_le hq h bot_le

lemma chain_bound {a b c : C.Arr} (hq : q.Strict Y.full)
    (ha : a.On X Y) (hb : b.On X Y) (hc : c.On X Y) :
    q.arr (a-c) ≤ q.arr (a-b) + q.arr (b-c) := by
  have e : a-c = (a-b)+(b-c) := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply ((normal_sub (b := b) ha).par (normal_sub (b := c) hb)),
        Arr.sub_apply (ha.par hb), Arr.sub_apply (hb.par hc), Arr.sub_apply (ha.par hc)]
    abel
  have h : (a-b).im ⊔ (b-c).im ≤ Y.full :=
    sup_le ((normal_sub ha).tgt ▸ (a-b).im_le_full) ((normal_sub hb).tgt ▸ (b-c).im_le_full)
  rw [e]
  refine (charge_strict_mono_le hq h (im_add_le ..)).trans ?_
  have hp := positive_sub hq (inf_le_left.trans (le_sup_left.trans h) :
    (a-b).im ⊓ (b-c).im ≤ Y.full)
  exact (le_add_of_nonneg_left hp).trans_eq (q.val _ _)

lemma via_map {a k : C.Arr} (hq : q.Strict X.full) (ha : a.tgt = X) (hk : k.src = X) :
    q.arr (k.comp a) ≤ q.arr a := by
  have le : a.im ≤ X.full := ha ▸ a.im_le_full
  have t := q.map k (show a.im ≤ k.src.full by rw [hk]; exact le)
  rw [Charge.arr, Arr.im_comp]
  exact (le_add_of_nonneg_right (positive_sub hq (inf_le_left.trans le))).trans_eq t

lemma via_im {a : C.Arr} (hq : q.Strict Y.full) (ha : a.tgt = Y) (k : C.Arr) :
    q.arr (a.comp k) ≤ q.arr a := by
  rw [Charge.arr, Arr.im_comp]
  exact charge_strict_mono_le hq (ha ▸ a.im_le_full) (a.map_le_im k.im)
end

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A B : W.C.Ob}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

lemma inter_bound {a t b u : W.G.Arr} {k : W.C.Arr} (e : v.Extended)
    (hk : k.On (v.red d A) (v.red d B))
    {i j i' j' : W.C.Arr}
    (x : v.Specializes d A A a i) (y : v.Specializes d B B b j)
    (x' : v.Specializes d A A t i') (y' : v.Specializes d B B u j')
    (tie : j'.comp k = k.comp i') :
    W.charge.arr (j.comp k - k.comp i) ≤
      v.weight * d * dist b u + v.weight * d * dist t a := by
  have sl := tor_strict (tor_red v x.nonneg A)
  have sr := tor_strict (tor_red v y.nonneg B)
  refine (chain_bound sr (y.on'.comp hk) (y'.on'.comp hk) (hk.comp x.on')).trans ?_
  refine add_le_add ?_ ?_
  · rw [← sub_after (y.on'.par y'.on')]
    exact (via_im sr (normal_sub y.on').tgt k).trans (shadow_bound y y' e)
  · rw [tie, ← before_sub k (x'.on'.par x.on')]
    exact (via_map sl (normal_sub x'.on').tgt hk.src).trans (shadow_bound x' x e)

lemma inter_lim {k : W.C.Arr} (e : v.Extended) (hk : k.On (v.red d A) (v.red d B))
    (x : v.Specializes d A A f f') (y : v.Specializes d B B g g')
    {t u : ℕ → W.G.Arr} {i j : ℕ → W.C.Arr}
    (ht : Tendsto t atTop (𝓝 f)) (hu : Tendsto u atTop (𝓝 g))
    (sx : ∀ n, v.Specializes d A A (t n) (i n)) (sy : ∀ n, v.Specializes d B B (u n) (j n))
    (tie : ∀ n, (j n).comp k = k.comp (i n)) :
    g'.comp k = k.comp f' := by
  have l : Tendsto (fun n => v.weight * d * dist g (u n) + v.weight * d * dist (t n) f)
      atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := g)).dist hu).const_mul (v.weight*d)).add
        ((tendsto_iff_dist_tendsto_zero.mp ht).const_mul (v.weight*d))
  have r := ge_of_tendsto' l fun n => inter_bound e hk x y (sx n) (sy n) (tie n)
  have a := y.on'.comp hk
  have b := hk.comp x.on'
  have c : (g'.comp k - k.comp f').On (v.red d A) (v.red d B) := normal_sub a
  have z : g'.comp k - k.comp f' = (v.red d A).zero (v.red d B) := by
    rw [eq_zero_iff_im c]
    symm
    apply eq_of_charge_red v x.nonneg (c.tgt ▸ Arr.im_le_full _) bot_le
    rw [W.charge.zero]
    exact r
  refine Arr.ext (a.par b).1 (a.par b).2 fun u => sub_eq_zero.mp ?_
  rw [← Arr.sub_apply (a.par b), z]
  rfl

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}

abbrev RS (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) :=
  (W.place (some p)).red d (F.S B w)
abbrev RR (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) (w : ℝ) :=
  (W.place (some p)).redArr d (F.res B A w)
abbrev SH (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (f : W.G.Arr) :=
  (W.place (some p)).shadow d (F.S B w) (F.S B w) f
abbrev RP (h : F.PeriodRF P) (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (s : Set ℝ) :=
  SH F p d B w (projA h B w s)

lemma proj_sp (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (B : Box) (w : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (W.place (some p)).Specializes d (F.S B w) (F.S B w) (projA h B w s) (RP h p d B w s) := by
  apply specializable_spec
  have e := W.extended (some p)
  refine mask_induct h B w (Q := fun s => (W.place (some p)).Specializable d
      (F.S B w) (F.S B w) (projA h B w s)) ?_ ?_ ?_ ?_ hs
  · rw [proj_univ]
    exact ⟨_,specializes_id e hd (h.bundle_S ..)⟩
  · intro t
    rw [proj_ray]
    exact (ray_spec h ..).spec h hp hd
  · intro s t sm tm st i j
    rw [proj_diff h B w sm tm st]
    exact ⟨_,spec_sub (specializable_spec i) (specializable_spec j) e⟩
  · intro u mu mu' ih
    exact sp_lim e (projH h B w _).on (proj_lim h B w mu mu') ih

lemma rp_univ (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    RP h p d B w univ = (RS F p d B w).id := by
  have s := proj_sp h hp hd B w .univ
  rw [proj_univ] at s
  exact spec_unique s (specializes_id (W.extended _) hd (h.bundle_S ..))

lemma rp_diff (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (B : Box) (w : ℝ) {s t : Set ℝ} (sm : MeasurableSet s) (tm : MeasurableSet t)
    (st : t ⊆ s) : RP h p d B w (s \ t) = RP h p d B w s - RP h p d B w t := by
  have l := proj_sp h hp hd B w (sm.diff tm)
  rw [proj_diff h B w sm tm st] at l
  exact spec_unique l (spec_sub (proj_sp h hp hd B w sm) (proj_sp h hp hd B w tm) (W.extended _))

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}

lemma rr_spec (h : F.PeriodRF P) (p : Nat.Primes) (hd : 0 ≤ d)
    (B A : Box) (w : ℝ) :
    (W.place (some p)).Specializes d (F.S B w) (F.S A w) (GR F B A w) (RR F p d B A w) :=
  specializes_arr (W.extended _) hd (h.bundle_S ..) (h.bundle_S ..) (h.valid.res ..)

lemma rp_left (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (ha : A ≤ B) (w : ℝ) {t : ℝ} (ht : A.hi ≤ t) :
    (RR F p d B A w).comp (RP h p d B w (Ioi t)) = (RS F p d B w).zero (RS F p d A w) := by
  have s := rr_spec h p hd B A w
  have l := spec_comp s (proj_sp h hp hd B w (measurableSet_Ioi (a := t))) (W.extended _)
  rw [proj_ray, (ray_spec h ..).left ha ht] at l
  have r := spec_comp s (spec_zero (W.extended _) hd (h.bundle_S B w)) (W.extended _)
  rw [comp_zero, s.on.tgt, comp_zero, s.on'.tgt] at r
  exact spec_unique l r

lemma rp_right (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (ha : A ≤ B) (w : ℝ) {t : ℝ} (ht : t ≤ A.lo) :
    (RR F p d B A w).comp (RP h p d B w (Ioi t)) = RR F p d B A w := by
  have s := rr_spec h p hd B A w
  have l := spec_comp s (proj_sp h hp hd B w (measurableSet_Ioi (a := t))) (W.extended _)
  rw [proj_ray, (ray_spec h ..).right ha ht] at l
  exact spec_unique l s

lemma rr_iso {B L R : Box} (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (s : BoxBin B L R) (w : ℝ) : ((RR F p d B L w).pair (RR F p d B R w)).Iso := by
  have i := periodRF_localIso_res_pair h hp s w d hd
  have a := h.valid.res B L w
  have b := h.valid.res B R w
  rw [redArr_pair _ hd (a.tgt.symm ▸ h.bundle_S L w)
    (b.tgt.symm ▸ h.bundle_S R w) (a.src.trans b.src.symm)] at i
  exact i

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}

lemma single_translate {I J : Band} {n m : ℤ}
    (hn : I.translate (n * logPrime p) ≤ J) (hm : I.translate (m * logPrime p) ≤ J) :
    n = m := by
  have aux (n m : ℤ) (a : I.translate (n * logPrime p) ≤ J)
      (b : I.translate (m * logPrime p) ≤ J) : m ≤ n := by
    have h₁ : J.lo ≤ I.lo + n * logPrime p := a.1
    have h₂ : I.hi + m * logPrime p ≤ J.hi := b.2
    have h₃ : J.hi - J.lo < logPrime p := J.ell_lt_logPrime p
    have h : (m : ℝ) < n+1 :=
      lt_of_mul_lt_mul_right (by linarith [I.lo_lt_hi]) (SeedC04.logPrime_pos p).le
    exact Int.le_of_lt_add_one (by exact_mod_cast h)
  exact le_antisymm (aux _ _ hm hn) (aux _ _ hn hm)

lemma cross_small {B A : Box} {n : ℤ}
    (h : Box.Cross p d B A) (hn : A.translate (n * logPrime p) ≤ B) :
    Box.Cross p d (B.withBand (A.band.translate (n * logPrime p))) A := by
  obtain ⟨m,hm,hd⟩ := h
  obtain rfl := single_translate hn.1 hm.1
  exact ⟨_, ⟨le_rfl,hn.2⟩,hd⟩

theorem cross_ray (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
    (hn : A.translate (n * logPrime p) ≤ B) (w t : ℝ) :
    (RP h.toPeriodRF p d A w (Ioi t)).comp (F.cross p d B A w) =
      (F.cross p d B A w).comp (RP h.toPeriodRF p d B w (Ioi (t + n * logPrime p))) := by
  let C (D : Box) := B.withBand (D.band.translate (n * logPrime p))
  have hnd {D : Box} (ha : D ≤ A) := (box_translate_le_translate ha _).trans hn
  have cl {D : Box} (ha : D ≤ A) : C D ≤ B := ⟨(hnd ha).1,le_rfl⟩
  have sq {D : Box} (ha : D ≤ A) :
      (RR F p d A D w).comp (F.cross p d B A w) =
        (F.cross p d (C D) D w).comp (RR F p d B (C D) w) := by
    have cc : Box.Cross p d (C D) D := cross_small (box_cross_right hc ha) (hnd ha)
    have l := periodRF_cross_unique h.toPeriodRF hp hd
      (isCross_comp (rfLaws_isCross_res h.toRFLaws p d ha) (weakRF_isCross h hp hd hc))
    have r := periodRF_cross_unique h.toPeriodRF hp hd
      (isCross_comp (weakRF_isCross h hp hd cc) (rfLaws_isCross_res h.toRFLaws p d (cl ha)))
    exact congrFun (l.symm.trans r) w
  have a := (proj_sp h.toPeriodRF hp hd A w (measurableSet_Ioi (a := t))).on'
  have x := F.cross_on p d B A w
  refine cut_ext A (RS F p d A w) (fun D => RR F p d A D w)
    (fun D => (rr_spec h.toPeriodRF p hd A D w).on'.src)
    (by unfold RR; rw [h.res_self,redArr_id]) (fun s => (rr_iso h.toPeriodRF hp hd s w).mono)
    t (by rw [tgt_comp,a.tgt]) (by rw [tgt_comp,x.tgt]) ?_ ?_
  · intro D ha ht
    have ht' : (C D).hi ≤ t + n * logPrime p := add_le_add_left ht _
    rw [← comp_assoc, rp_left h.toPeriodRF hp hd ha w ht, zero_comp,
      ← comp_assoc, sq ha, comp_assoc, rp_left h.toPeriodRF hp hd (cl ha) w ht',
      comp_zero, x.src, (F.cross_on p d (C D) D w).tgt]
  · intro D ha ht
    have ht' : t + n * logPrime p ≤ (C D).lo := add_le_add_left ht _
    rw [← comp_assoc, rp_right h.toPeriodRF hp hd ha w ht,
      ← comp_assoc, sq ha, comp_assoc, rp_right h.toPeriodRF hp hd (cl ha) w ht']

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}

theorem cross_proj (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
    (hn : A.translate (n * logPrime p) ≤ B) (w : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (RP h.toPeriodRF p d A w s).comp (F.cross p d B A w) =
      (F.cross p d B A w).comp (RP h.toPeriodRF p d B w
        ((fun x : ℝ => x - n * logPrime p) ⁻¹' s)) := by
  let r := h.toPeriodRF
  let T := fun x : ℝ => x - n * logPrime p
  have mt : Measurable T := measurable_id.sub_const _
  have k := F.cross_on p d B A w
  have a (D s t) : (RP r p d D w s).Par (RP r p d D w t) :=
    (shadow_on (W.place (some p)) d (F.S D w) (F.S D w) _).par (shadow_on ..)
  refine mask_induct r B w (Q := fun s =>
    (RP r p d A w s).comp (F.cross p d B A w) =
      (F.cross p d B A w).comp (RP r p d B w (T ⁻¹' s))) ?_ ?_ ?_ ?_ hs
  · rw [preimage_univ, rp_univ r hp hd, rp_univ r hp hd, id_comp k.tgt, comp_id k.src]
  · intro t
    have tt : T ⁻¹' Ioi t = Ioi (t + n * logPrime p) :=
      Set.ext fun _ => by simp only [T, mem_preimage, mem_Ioi, lt_sub_iff_add_lt]
    rw [tt]
    exact cross_ray h hp hd hc hn w t
  · intro s t sm tm st i j
    rw [preimage_sdiff, rp_diff r hp hd A w sm tm st,
      rp_diff r hp hd B w (sm.preimage mt) (tm.preimage mt) (preimage_mono st),
      sub_after (a ..), before_sub _ (a ..), i, j]
  · intro u mu mono ih
    rw [preimage_iUnion]
    have mm : Monotone (fun i => T ⁻¹' u i) := fun _ _ l => preimage_mono (mono l)
    have mm' (i) := (mu i).preimage mt
    exact inter_lim (W.extended (some p)) k (proj_sp r hp hd B w (.iUnion mm'))
      (proj_sp r hp hd A w (.iUnion mu)) (proj_lim r B w mm' mm) (proj_lim r A w mu mono)
      (fun i => proj_sp r hp hd B w (mm' i)) (fun i => proj_sp r hp hd A w (mu i)) ih

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}
open ClosureStCosetService.CosetTopo
variable {G : QGroup} [Subsingleton G]

def phase (h : F.WeakRF P) (G : QGroup) : PhaseRF W P G where
  fam := F
  intensity := Intensity.haar G
  proj B w m := projA h.toPeriodRF B w (Z.tau ⁻¹' m)
  proj_on B w m := (projH h.toPeriodRF B w _).on

theorem phase_valid (h : F.WeakRF P) (pos : 0 < F.ρ) : (phase h G).Valid where
  ρ_pos := pos
  proj_univ B w := proj_univ h.toPeriodRF B w
  proj_compl B w m hm := by
    have a := projHit h.toPeriodRF B w (hm.preimage z_continuous_tau.measurable)
    exact congrArg Hom.arr ((projHit h.toPeriodRF B w a.valid.1.compl).unique a.compl)
  proj_inter B w m n hm hn := by
    have a := projHit h.toPeriodRF B w (hm.preimage z_continuous_tau.measurable)
    have b := projHit h.toPeriodRF B w (hn.preimage z_continuous_tau.measurable)
    exact congrArg Hom.arr ((projHit h.toPeriodRF B w (a.valid.1.inter b.valid.1)).unique (a.meet b).2)
  proj_res B A w _ hm := proj_comm h.toPeriodRF (GRon h.toPeriodRF B A w)
    (ray_res h.toPeriodRF B A w) (hm.preimage z_continuous_tau.measurable)
  proj_rad B p u v _ hm := proj_comm h.toPeriodRF (GAon h.toPeriodRF B p u v)
    (ray_rad h.toPeriodRF B p u v) (hm.preimage z_continuous_tau.measurable)
  rf := h
  specializable hp hd B w _ hm :=
    ⟨_,proj_sp h.toPeriodRF hp hd B w (hm.preimage z_continuous_tau.measurable)⟩
  len_proj B w m hm := by
    have ht := hm.preimage z_continuous_tau.measurable
    have hc : MeasurableSet B.carrier := measurableSet_Ioo
    have L := (projHit h.toPeriodRF B w ht).valid.2.2
    rw [rr_eq] at L
    dsimp only [phase, projA]
    rw [L, Intensity.m_haar]
    dsimp only [spectral]
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg pos.le B.h_nonneg),
      measureReal_restrict_apply ht,
      ← (kappa_time G).measureReal_preimage (ht.inter hc).nullMeasurableSet]
    have he : Z.t ⁻¹' (Z.tau ⁻¹' m) = m := Set.ext fun z => by
      rw [mem_preimage, mem_preimage, z_ext (show (Z.tau z.t : Z G).t = z.t from rfl)
        (Subsingleton.elim _ z.g)]
    rw [preimage_inter, he, ← Band.strip, Profile.mass]
    have hf : (B.profile (G := G)).toFun = B.strip.indicator (fun _ => B.h) :=
      funext B.profile_apply
    simp_rw [Profile.piece_apply _ hm, hf]
    rw [indicator_indicator, integral_indicator_const _ (hm.inter B.measurableSet_strip), smul_eq_mul]
    ring

end

section
open Arr Ob
open ClosureStCosetService.SlotAux ClosureStCosetService.LocalAux
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}
open ClosureStCosetService.CosetTopo
variable {G : QGroup} [Subsingleton G]

lemma self_zero {C : Sheet} (a : C.Arr) : a - a = a.src.zero a.tgt := by
  refine Arr.ext rfl rfl fun i => ?_
  rw [Arr.sub_apply (a.on_self.par a.on_self), sub_self]
  rfl

theorem phase_transport [EvalTheory] (h : F.WeakRF P)
    (R : Rotation (W.evalBase P) G) : (phase h G).Transport R where
  loc_cross := by
    intro p d hp hd ω B A hc n hn w m hm
    have pow (x : Z G) : (x ^ n).t = n * x.t := by
      let f : Z G →* Multiplicative ℝ := ⟨⟨fun y => .ofAdd y.t, rfl⟩,fun _ _ => rfl⟩
      rw [← zsmul_eq_mul]
      exact congrArg Multiplicative.toAdd (map_zpow f x n)
    have e (t : ℝ) :
        Z.tau (t - n * logPrime p) = Z.tau t * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹ := by
      refine z_ext ?_ (Subsingleton.elim ..)
      rw [z_t_mul, z_t_inv, pow, z_tau_t, z_tau_t, sub_eq_add_neg]
      rfl
    have em : (fun t : ℝ => t - n * logPrime p) ⁻¹' Z.tau ⁻¹' m =
        Z.tau ⁻¹' (· * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹) ⁻¹' m :=
      Set.ext fun _ => by simp only [mem_preimage,e]
    change ω.len.arr ((RP h.toPeriodRF p d A w (Z.tau ⁻¹' m)).comp (F.cross p d B A w) -
      (F.cross p d B A w).comp (RP h.toPeriodRF p d B w
        (Z.tau ⁻¹' (· * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹) ⁻¹' m))) = 0
    rw [cross_proj h hp hd hc hn w (hm.preimage z_continuous_tau.measurable),
      em, self_zero, LocLen.arr, Ob.im_zero, LocLen.zero]

open ClosureStCosetService.Sigma
theorem trivial_haar {B : EvalBase} (R : Rotation B G) : R.Haar := by
  apply ClosureStCosetService.PNT.vague_of_ultrafilter (μ := R.window) (ν := kappa G)
  intro U hU
  have hid : Z.tau ∘ Z.t = (id : Z G → Z G) :=
    funext fun z => z_ext rfl (Subsingleton.elim _ _)
  have back (μ : Measure (Z G)) (h : MeasurePreserving Z.t μ volume) :
      Measure.map Z.tau volume = μ := by
    rw [← h.map_eq, Measure.map_map z_continuous_tau.measurable Z.measurable_t, hid,
      Measure.map_id]
  rw [← back _ (kappa_time G), back _ (rotSigma_time R hU)]
  exact vague_rotSigma R hU

end

section
open Arr Ob
open ClosureStCosetService.SlotAux
open ClosureStCosetService.LocalAux (weakRF_bound_pos bundle_eq_zero bundle_deg_bot)
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}
open ClosureStCosetService.CosetTopo
variable {G : QGroup} [Subsingleton G]
open RadcomProviders2.PhaseRF (KernelTheory)
open RadcomMegaC04C06 (UpgradeService)
open RadcomC08Spine
open ClosureStCosetService.KernelBase

variable [KernelTheory] {M : PhaseRF W P G}

lemma uniform_bound (h : M.Valid) : ∃ C : ℝ, 0 < C ∧ ∀ B : Box,
    M.charge B 0 B.profile ≤ ↑(C * B.nuLo * B.h^2 : ℝ) := by
  obtain ⟨K,hK,b⟩ := weakRF_bound_pos h.rf
  refine ⟨2*K, by positivity, fun B => ?_⟩
  have pos := h.ρ_pos
  rw [(KernelTheory.law h).charge_box, EReal.coe_le_coe_iff, div_le_iff₀ h.ρ_pos]
  apply (b B 0).trans
  rw [zero_add]
  have hhi := B.h_nonneg
  have nu := B.nuLo_pos
  calc
    _ ≤ M.fam.ρ * (2 * B.nuLo * B.mass) * (K * B.allowance) := by
      have := B.allowance_nonneg
      gcongr
      exact box_vol_le_two_mul B
    _ = 2 * K * B.nuLo * B.h * M.fam.ρ * (B.ell * B.allowance) := by
      unfold Box.mass
      ring
    _ ≤ 2 * K * B.nuLo * B.h * M.fam.ρ * B.h := by
      gcongr
      exact B.ell_mul_allowance_le
    _ = _ := by ring

lemma single_separates (h : M.Valid) : M.Separates := by
  intro E U _ _ e
  obtain ⟨C,hC,b⟩ := uniform_bound h
  refine .of_forall fun _ => ⟨C,hC, fun B _ => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · obtain rfl := subset_empty_iff.mp e
    have emp : B.sector (∅ : Set G) = 0 := by
      apply Profile.ext
      intro z
      rw [B.sector_apply MeasurableSet.empty, Profile.zero_apply]
      simp
    rw [emp]
    refine ⟨0, lowerSemicontinuous_const, le_rfl, le_rfl, ?_⟩
    dsimp only
    rw [(KernelTheory.law h).charge_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have := B.nuLo_pos
    positivity
  · obtain rfl : U = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [box_sector_univ]
    exact ⟨_, box_lsc_profile B, B.sector_le_profile _, le_rfl, b B⟩

end

section
open Arr Ob
open ClosureStCosetService.SlotAux
open ClosureStCosetService.LocalAux (weakRF_bound_pos bundle_eq_zero bundle_deg_bot rf_ρ_nonneg)
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
variable {p : Nat.Primes} {d : ℝ}
open ClosureStCosetService.CosetTopo
variable {G : QGroup} [Subsingleton G]
open RadcomProviders2.PhaseRF (KernelTheory)
open RadcomMegaC04C06 (UpgradeService)
open RadcomC08Spine
open ClosureStCosetService.KernelBase

lemma rank_zero (h : F.WeakRF P) (hz : F.ρ = 0) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) = 0 := by
  have t : W.η.ob (F.T w) = 0 := by
    rw [bundle_eq_zero (h.bundle_T w) (by rw [Coh.Tor, h.rank_T, hz, zero_mul]), Map.ob_zero]
  have le : F.evalKer B w ≤ (W.η.ob (F.T w)).full := by
    rw [← (h.valid.eval B w).src, ← Map.src_arr]
    exact Arr.ker_le_full _
  rw [t, Ob.full_zero] at le
  rw [le_bot_iff.mp le, bundle_deg_bot (h.bundle_T w)]

def onePhase : QGroup where
  carrier := {1}
  norm_eq_one' := by rintro _ rfl; simp
  isClosed' := isClosed_singleton
  one_mem' := rfl
  mul_mem' := by simp
  inv_mem' := by simp

instance : Subsingleton onePhase where
  allEq x y := Subtype.ext ((show x.val = 1 from x.property).trans
    (show y.val = 1 from y.property).symm)

variable [EvalTheory] [KernelTheory] [UpgradeService] [PhasePriceTheory]

lemma formula [W.Scaled] [W.TorComplete] (h : F.WeakRF P)
    (R : Rotation (W.evalBase P) onePhase) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) =
      - ((price (rotor R)).cost w B.profile).toReal * F.ρ := by
  rcases (rf_ρ_nonneg F).eq_or_lt with hz | pos
  · rw [rank_zero h hz.symm, ← hz, mul_zero]
  have v : (phase h onePhase).Valid := phase_valid h pos
  have s : (phase h onePhase).Seeded R :=
    ⟨v, phase_transport h R, single_separates v⟩
  have t := UpgradeService.prefull s (trivial_haar R)
  have k := KernelTheory.law v
  rw [← (PhasePriceTheory.bridge t).2.1 w (box_lsc_profile B),
    k.h_eq (k.reg_ker (k.regular_box B) w), EReal.toReal_coe,
    k.ker_box, neg_mul]
  change _ = - (- W.deg (F.T w) (F.evalKer B w) / F.ρ * F.ρ)
  rw [div_mul_cancel₀ _ pos.ne', neg_neg]

theorem kd_result : RadcomC06Faithful.KDTheory where
  kd W _ _ _ P := by
    let R : Rotation (W.evalBase P) onePhase := ⟨fun _ _ => 1, fun _ => measurable_const⟩
    constructor
    intro F G f g B w
    rw [formula f R, formula g R, mul_right_comm]

end

end Conjectures.Bsd.DegreeRigidity
end

open Conjectures.Bsd

theorem Conjectures.Bsd.ClosureC07KdTheory : (Conjectures.Bsd.RadcomC06Faithful.KDTheory) := by
  letI : SeedC04.EvalTheory := DegreeRigidity.evaluation
  letI : RadcomMegaC04C06.SlotTheory := ClosureC04SlotTheory
  letI : RadcomProviders2.PhaseRF.KernelTheory := ClosureC07KernelTheory
  letI : RadcomProviders2.PhaseRF.PrSlotTheory := ClosureC07PrslotTheory
  letI : RadcomMegaC04C06.CheapService := ClosureStCheapService
  letI : RadcomMegaC04C06.UpgradeService := ClosureStUpgradeService
  letI : RadcomC08Spine.PhasePriceTheory := ClosureC08PhasePriceTheory
  exact DegreeRigidity.kd_result
