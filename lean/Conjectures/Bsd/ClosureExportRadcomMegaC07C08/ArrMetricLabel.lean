import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Arrow metric, ranked rings, measurable projector labels, cocycles, and
splitting predicates for `Split.Spine`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/ArrMetric.lean, C06/Label/{Defs,SheetDefs}.lean, C06/Split/Defs.lean,
C08/Split/Defs.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter MeasureTheory Set Topology
open scoped ENNReal Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Arrow metric (`Cat/ArrMetric.lean`) -/

def arrDist {C : Sheet} [C.Length] (f g : C.Arr) : ℝ :=
  dist f.graph g.graph / 2 + if f.Par g then 0 else 1

instance instPseudoMetricSpaceArr {C : Sheet} [C.Length] : PseudoMetricSpace C.Arr where
  dist := arrDist
  dist_self f := by
    have hpar : f.Par f := ⟨rfl, rfl⟩
    simp [arrDist, hpar]
  dist_comm f g := by
    unfold arrDist
    rw [dist_comm]
    congr 1
    by_cases h : f.Par g
    · have h' : g.Par f := h.symm
      simp [h, h']
    · have h' : ¬ g.Par f := fun k => h k.symm
      simp [h, h']
  dist_triangle f g h := by
    unfold arrDist
    rw [add_add_add_comm]
    apply add_le_add
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by norm_num)
    · by_cases a : f.Par g <;> by_cases b : g.Par h
      · have c : f.Par h := a.trans b
        simp [a, b, c]
      · simp [a, b]
        split_ifs <;> norm_num
      · simp [a, b]
        split_ifs <;> norm_num
      · simp [a, b]
        split_ifs <;> norm_num

theorem arr_par_of_dist_lt {C : Sheet} [C.Length] {f g : C.Arr} (h : dist f g < 1) : f.Par g := by
  by_contra hn
  change dist f.graph g.graph / 2 + (if f.Par g then 0 else 1) < 1 at h
  rw [ite_eq_right hn] at h
  exact h.not_ge (le_add_of_nonneg_left (by positivity))

private lemma arr_add_apply {C : Sheet} {f g : C.Arr} (hp : f.Par g) (x : C.El) :
    (f + g) x = f x + g x := by
  have h1 : C.pr f.src x = C.pr g.src x := by rw [hp.src]
  have h2 : g.run (C.pr f.src x) = g.run x := by rw [h1, C.src_rule g.good x]
  have h3 : C.pr f.tgt (g.run (C.pr f.src x)) = g.run x := by
    rw [h2, hp.tgt, C.pr_self g.tgt (C.tgt_rule g.good x)]
  change f.run x + C.pr f.tgt (g.run (C.pr f.src x)) = f.run x + g.run x
  rw [h3]

private lemma arr_pair_apply {C : Sheet} (f g : C.Arr) (hsrc : f.src = g.src) (x : C.El) :
    (Arr.pair f g) x = C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (g x) := by
  have hp : (Arr.comp (f.tgt.inl g.tgt) f).Par (Arr.comp (f.tgt.inr g.tgt) g) :=
    ⟨hsrc, rfl⟩
  exact arr_add_apply hp x

lemma arr_mem_graph_iff {C : Sheet} {f : C.Arr} {z : C.El} :
    z ∈ f.graph ↔ z ∈ (HasPlus.plus f.src f.tgt).full ∧
      f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, (Arr.pair f.src.id f) x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    have hpa : (Arr.pair f.src.id f) x =
        C.inl f.src f.tgt (C.pr f.src x) + C.inr f.src f.tgt (f.run x) :=
      arr_pair_apply f.src.id f rfl x
    refine ⟨C.tgt_rule (Arr.pair f.src.id f).good x, ?_⟩
    rw [hpa]
    change f.run (C.fst f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) + C.inr f.src f.tgt (f.run x))) =
      C.snd f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) + C.inr f.src f.tgt (f.run x))
    rw [C.fst_pair, C.snd_pair, C.src_rule f.good, C.src_rule f.good, C.pr_self f.tgt (C.tgt_rule f.good x)]
  · rintro ⟨hz, he⟩
    refine ⟨C.fst f.src f.tgt z, C.tgt_rule (C.fst_rule f.src f.tgt) z, ?_⟩
    rw [arr_pair_apply f.src.id f rfl]
    change C.inl f.src f.tgt (C.pr f.src (C.fst f.src f.tgt z)) +
      C.inr f.src f.tgt (f (f.src.fst f.tgt z)) = z
    rw [C.pr_self f.src (C.tgt_rule (C.fst_rule f.src f.tgt) z), he]
    exact (C.pair_fst_snd f.src f.tgt z).trans (C.pr_self (C.plus f.src f.tgt) hz)

theorem arr_graph_inj {C : Sheet} {f g : C.Arr} (h : f.Par g) : f.graph = g.graph → f = g := by
  intro he
  cases f with | mk fs ft fr fg =>
  cases g with | mk gs gt gr gg =>
  have hsrc : fs = gs := h.src
  have htgt : ft = gt := h.tgt
  subst hsrc htgt
  congr 1
  ext x
  have hmem : (Arr.pair (Ob.id fs) ⟨fs, ft, fr, fg⟩) (C.pr fs x) ∈
      (⟨fs, ft, gr, gg⟩ : C.Arr).graph := by
    rw [← he]
    exact ⟨C.pr fs x, C.pr_mem fs x, rfl⟩
  rw [arr_mem_graph_iff, arr_pair_apply (Ob.id fs) ⟨fs, ft, fr, fg⟩ rfl] at hmem
  have hg := hmem.2
  change gr (C.fst fs ft (C.inl fs ft (C.pr fs (C.pr fs x)) + C.inr fs ft (fr (C.pr fs x)))) =
    C.snd fs ft (C.inl fs ft (C.pr fs (C.pr fs x)) + C.inr fs ft (fr (C.pr fs x))) at hg
  rw [C.fst_pair, C.snd_pair, C.src_rule gg, C.src_rule gg, C.src_rule fg,
    C.pr_self ft (C.tgt_rule fg x)] at hg
  have hpr : gr (C.pr fs x) = gr x := C.src_rule gg x
  exact (hg.symm.trans hpr)

instance instMetricSpaceArr {C : Sheet} [C.Length] [C.Ranked] : MetricSpace C.Arr where
  eq_of_dist_eq_zero {f g} h := by
    have p := arr_par_of_dist_lt (h.trans_lt zero_lt_one)
    change dist f.graph g.graph / 2 + (if f.Par g then 0 else 1) = 0 at h
    rw [ite_eq_left p, add_zero] at h
    exact arr_graph_inj p (dist_eq_zero.mp (by linarith))

instance instPseudoMetricSpaceHom {C : Sheet} [C.Length] {X Y : C.Ob} :
    PseudoMetricSpace (X.Hom Y) :=
  PseudoMetricSpace.induced Ob.Hom.arr inferInstance

instance instMetricSpaceHom {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob} :
    MetricSpace (X.Hom Y) where
  eq_of_dist_eq_zero h := Ob.Hom.ext (dist_eq_zero.mp h)

/-! ## 2. Ranked rings & measurable projector labels (`C06/Label/Defs.lean`) -/

def rr {R : Type*} [MetricSpace R] [Zero R] (x : R) : ℝ := dist x 0

lemma rr_nonneg {R : Type*} [MetricSpace R] [Zero R] (x : R) : 0 ≤ rr x := dist_nonneg

structure Label (R α : Type*) [Ring R] [MetricSpace R] [MeasurableSpace α] where
  event : Set α → R
  law : Measure α
  event_univ : event univ = 1
  event_compl {s : Set α} : MeasurableSet s → event sᶜ = 1 - event s
  event_inter {s t : Set α} : MeasurableSet s → MeasurableSet t →
    event (s ∩ t) = event s * event t
  event_nonmeas {s : Set α} : ¬MeasurableSet s → event s = 0
  law_apply {s : Set α} : MeasurableSet s → law s = ENNReal.ofReal (rr (event s))

namespace Label

variable {R : Type*} [Ring R] [MetricSpace R]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma ext {L M : Label R α}
    (h : ∀ s, MeasurableSet s → L.event s = M.event s) : L = M := by
  have h1 : L.event = M.event := by
    ext s
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [L.event_nonmeas hs, M.event_nonmeas hs]
  have h2 : L.law = M.law := by
    ext s hs
    rw [L.law_apply hs, M.law_apply hs, h1]
  cases L; cases M; cases h1; cases h2; rfl

@[simp] lemma event_empty (L : Label R α) : L.event ∅ = 0 := by
  have h := L.event_compl MeasurableSet.univ
  rw [compl_univ, L.event_univ, sub_self] at h
  exact h

def ofEvent (e : Set α → R) (μ : Measure α) (h1 : e univ = 1)
    (hc : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t)
    (hm : ∀ {s}, MeasurableSet s → μ s = ENNReal.ofReal (rr (e s))) : Label R α where
  event s := if MeasurableSet s then e s else 0
  law := μ
  event_univ := by rw [ite_eq_left .univ, h1]
  event_compl hs := by rw [ite_eq_left hs.compl, ite_eq_left hs, hc hs]
  event_inter hs ht := by rw [ite_eq_left (hs.inter ht), ite_eq_left hs, ite_eq_left ht, hi hs ht]
  event_nonmeas hs := ite_eq_right hs
  law_apply hs := by rw [ite_eq_left hs]; exact hm hs

def mapMeasurable (L : Label R α) (f : α → β) (hf : Measurable f) : Label R β :=
  ofEvent (fun s => L.event (f ⁻¹' s)) (L.law.map f) L.event_univ
    (fun hs => L.event_compl (hf hs)) (fun hs ht => L.event_inter (hf hs) (hf ht))
    (fun hs => (Measure.map_apply hf hs).trans (L.law_apply (hf hs)))

def map (L : Label R α) (f : α → β) : Label R β :=
  if h : Measurable f then L.mapMeasurable f h else
    L.mapMeasurable (fun _ => f (Classical.choice (by
      by_contra hn
      have : IsEmpty α := not_nonempty_iff.mp hn
      exact h .of_discrete))) measurable_const

def fst (J : Label R (α × β)) : Label R α := J.map Prod.fst
def snd (J : Label R (α × β)) : Label R β := J.map Prod.snd

def const (R : Type*) [Ring R] [MetricSpace R] (x : α) : Label R α :=
  ofEvent (fun s => if x ∈ s then 1 else 0)
    (ENNReal.ofReal (rr (1 : R)) • Measure.dirac x) (by simp)
    (fun {s} _ => by by_cases hx : x ∈ s <;> simp [hx])
    (fun {s t} _ _ => by by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy])
    (fun {s} hs => by
      rw [smul_apply, Measure.dirac_apply' _ hs]
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, rr])

instance [Nonempty α] : Nonempty (Label R α) := ⟨const R (Classical.arbitrary _)⟩

instance [Subsingleton R] : Nonempty (Label R α) :=
  ⟨{ event := fun _ => 0
     law := 0
     event_univ := Subsingleton.elim _ _
     event_compl := fun _ => Subsingleton.elim _ _
     event_inter := fun _ _ => Subsingleton.elim _ _
     event_nonmeas := fun _ => rfl
     law_apply := fun _ => by simp [rr] }⟩

def pick (p : Label R α → Prop) (ne : Nontrivial R → Nonempty α) : Label R α :=
  if h : ∃ x, p x then h.choose else Classical.choice (by
    rcases subsingleton_or_nontrivial R with h' | h'
    · infer_instance
    · have := ne h'; infer_instance)

def pair (L : Label R α) (M : Label R β) : Label R (α × β) :=
  pick (fun J => J.fst = L ∧ J.snd = M) (fun h => by
    have ha : Nonempty α := by
      by_contra hn
      have he : IsEmpty α := not_nonempty_iff.mp hn
      exact zero_ne_one' R (by rw [← L.event_univ, univ_eq_empty_iff.mpr he, event_empty])
    have hb : Nonempty β := by
      by_contra hn
      have he : IsEmpty β := not_nonempty_iff.mp hn
      exact zero_ne_one' R (by rw [← M.event_univ, univ_eq_empty_iff.mpr he, event_empty])
    exact ⟨(ha.some, hb.some)⟩)

/-! ## 3. Sheet labels, cocycles, and splitting (`C06/Label/SheetDefs`, `C06/Split/Defs`) -/

def proj {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob} (L : Label X.End α) (s : Set α) : C.Arr :=
  (L.event s).arr

structure Same {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob}
    (L : Label X.End α) (M : Label Y.End α) : Prop where
  obj : X = Y
  proj_eq (s : Set α) : proj L s = proj M s

structure Intertwines {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob}
    (L : Label X.End α) (M : Label Y.End α) (f : C.Arr) : Prop where
  on : Arr.On f X Y
  comm (s : Set α) : Arr.comp f (proj L s) = Arr.comp (proj M s) f

def rehost {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob} [Nonempty α]
    (L : Label X.End α) (Y : C.Ob) : Label Y.End α :=
  pick (fun J => Same L J) (fun _ => inferInstance)

def push {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob} [Nonempty α]
    (L : Label X.End α) (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J => Intertwines L J f) (fun _ => inferInstance)

def tensorRight {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} [Nonempty α]
    (L : Label X.End α) (Y : C.Ob) : Label (X * Y).End α :=
  pick (fun J => ∀ s, proj J s = proj L s * Y.id) (fun _ => inferInstance)

def tensorLeft {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} [Nonempty α]
    (L : Label X.End α) (Y : C.Ob) : Label (Y * X).End α :=
  pick (fun J => ∀ s, proj J s = Y.id * proj L s) (fun _ => inferInstance)

def IsProd {G : Type*} [Mul G] [MeasurableSpace G]
    (L M N : Label R G) : Prop :=
  ∃ J : Label R (G × G), J.fst = L ∧ J.snd = M ∧ J.map (fun x => x.1 * x.2) = N

def insertFactor {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Z : C.Ob}
    {G : Type*} [MeasurableSpace G] [Nonempty G]
    (N : Label (X * Z).End G) (Y : C.Ob) : Label (X * Y * Z).End G :=
  push (tensorRight N Y) (X * Y * Z) (X.id * Tensor.braid Z Y)

def Triangle {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob}
    {G : Type*} [Group G] [MeasurableSpace G]
    (L : Label (X * Y).End G) (M : Label (Y * Z).End G) (N : Label (X * Z).End G) : Prop :=
  IsProd (tensorRight L Z) (rehost (tensorLeft M X) (X * Y * Z)) (insertFactor N Y)

def IsCocycle {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob}
    {G : Type*} [Group G] [MeasurableSpace G]
    (L : Label (X * X).End G) : Prop :=
  Triangle L L L

def Splits {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob}
    {G : Type*} [Group G] [MeasurableSpace G]
    (L : Label (X * X).End G) (U : Label X.End G) : Prop :=
  IsProd (tensorRight U X) L (tensorLeft U X)

end Label

/-! ## 4. Representation splitting (`C08/Split/Defs.lean`) -/

class RepSplitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : G →* (V ≃ₗᵢ[ℝ] V)) (hc : ∀ v : V, Continuous fun g => ψ g v)
    (hinj : Function.Injective ψ)
    {X : C.Ob} (h : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U : Label X.End G, L.Splits U

end Conjectures.Bsd.RadcomMegaC07C08
