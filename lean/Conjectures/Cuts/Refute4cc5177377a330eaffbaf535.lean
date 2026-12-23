import Mathlib
import Conjectures.Cuts.Refute4cc5177377a330eaffbaf535.Rows
import Conjectures.Cuts.Refute4cc5177377a330eaffbaf535.Functions

/-
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Authors: Yoshito Ishiki
Upstream proofs written with Codex, GPT-6, under the direction of Yoshito Ishiki.
DRMacIver/topology-by-example at b0b1d7c59e0a3b35cf52c17fec2054b8d3daee02
lean/TopologyByExample/OpenProblems/Resolved/CompactOpenFunctions
Stratification, Fusion, FunctionSpaces, PerfectImages.
Adapted to version 4.36.0, selected and combined declarations, changed imports,
namespace and library names, and specialized the result to the finite cover definition.
The compact parameter argument draws on K. Tamano, Topology Proceedings 32 (2008), 277–290.
-/

noncomputable section
namespace ClosedImage357


section

open Set M1M3.OpenParameterTrace

private def escapes (A B : Set Param) (n : ℕ) (p : Param) : Prop :=
  ∀ s : Finset Param, ∃ a ∈ A, Monotone a ∧ (∀ i < n, a i = p i) ∧
    ∀ b ∈ s, b ∈ B → ¬ b ≤ a

private theorem longer {A B : Set Param}
    (hit : ∀ a ∈ A, ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0)
    {n : ℕ} {p : Param} (h : escapes A B n p) :
    ∃ r : Param, escapes A B (n + 1) r ∧ ∀ i < n, r i = p i := by
  classical
  obtain ⟨a, ha, _, pa, _⟩ := h ∅
  obtain ⟨b, hb, ba, k, bk⟩ := hit a ha
  let m := (Finset.range k).sup b
  let r (j : Fin m) : Param := fun i => if i = n then j.val else p i
  by_contra hn
  have fail (j : Fin m) : ¬escapes A B (n + 1) (r j) :=
    fun hr => hn ⟨r j, hr, fun i hi => ite_eq_right (ne_of_lt hi)⟩
  unfold escapes at fail
  push Not at fail
  choose s hs using fail
  obtain ⟨c, hc, mc, cp, miss⟩ := h (insert b (Finset.univ.biUnion s))
  have cn : c n < m := by
    by_contra! hm
    apply miss b (Finset.mem_insert_self ..) hb
    intro i
    by_cases hi : i < n
    · rw [cp i hi, ← pa i hi]
      exact ba i
    apply le_trans _ (mc (le_of_not_gt hi))
    apply le_trans _ hm
    by_cases hi' : i < k
    · exact Finset.le_sup (f := b) (Finset.mem_range.mpr hi')
    · rw [bk i (le_of_not_gt hi')]
      exact Nat.zero_le _
  let j : Fin m := ⟨c n, cn⟩
  have agree : ∀ i < n + 1, c i = r j i := by
    intro i hi
    by_cases e : i = n
    · subst i
      simp [r, j]
    · simpa [r, e] using cp i (by omega)
  obtain ⟨v, vs, vb, vc⟩ := hs j c hc mc agree
  exact miss v (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, vs⟩)) vb vc

theorem finite_monotone_tests (A B : Set Param) (closed : IsClosed A)
    (hit : ∀ a ∈ A, ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0) :
    ∃ s : Finset Param, ∀ a ∈ A, Monotone a → ∃ b ∈ s, b ∈ B ∧ b ≤ a := by
  classical
  by_contra! h
  have start : escapes A B 0 (fun _ => 0) := by
    intro s
    obtain ⟨a, ha, ma, miss⟩ := h s
    exact ⟨a, ha, ma, by simp, miss⟩
  let State (n : ℕ) := {p : Param // escapes A B n p}
  have step (n : ℕ) (x : State n) :
      ∃ y : State (n + 1), ∀ i < n, y.val i = x.val i := by
    obtain ⟨r, hr, e⟩ := longer hit x.property
    exact ⟨⟨r, hr⟩, e⟩
  choose nextP ag using step
  let seq : ∀ n, State n := Nat.rec ⟨_, start⟩ nextP
  let p : Param := fun i => (seq (i+1)).val i
  have stable (i n : ℕ) (hi : i < n) : (seq n).val i = p i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hi ih => exact (ag n (seq n) i hi).trans ih
  have pa : p ∈ A := by
    by_contra hn
    obtain ⟨n, hn'⟩ := cylinder_in_open closed.isOpen_compl hn
    obtain ⟨a, ha, _, e, _⟩ := (seq n).property ∅
    exact hn' (PiNat.mem_cylinder_iff.mpr (fun i hi => (e i hi).trans (stable i n hi))) ha
  obtain ⟨b, hb, bp, k, bk⟩ := hit p pa
  obtain ⟨a, _, _, e, miss⟩ := (seq k).property {b}
  apply miss b (Finset.mem_singleton_self _) hb
  intro i
  by_cases hi : i < k
  · rw [e i hi, stable i k hi]
    exact bp i
  · rw [bk i (le_of_not_gt hi)]
    exact Nat.zero_le _

end

section

open Set Filter Topology TopologicalSpace M1M3
open OpenParameterTrace PolishCompactResolution CompactOpenPairTests
open CountableTopologyNetworks CompactTestNetworks

variable {Y E : Type} [TopologicalSpace Y] [MetricSpace E]

private theorem guard_tests {Y : Type} [MetricSpace Y]
    (q : Param → NonemptyCompacts Y) (cq : Continuous q) (sq : Function.Surjective q)
    (f g : C(Y, E)) (r : ℝ) (rp : 0 < r) :
    let R := ofHyperspaceMap q cq sq
    ∃ W : Set C(Y, E), IsOpen W ∧ g ∈ W ∧ ∀ a : Param, Monotone a →
      g ∉ near f (R.K a) (3*r) → Disjoint W (near f (R.K a) r) := by
  classical
  let R := ofHyperspaceMap q cq sq
  let V := {y | 2*r < dist (g y) (f y)}
  let U := {y | dist (g y) (f y) < 3*r}
  have vo : IsOpen V := isOpen_lt continuous_const (g.continuous.dist f.continuous)
  have uo : IsOpen U := isOpen_lt (g.continuous.dist f.continuous) continuous_const
  let A := {a | R.K a ⊆ U}ᶜ
  let B := {b | ((q b : Set Y) ∩ V).Nonempty}
  have bo : IsOpen B := (Closeds.isOpen_inter_nonempty_of_isOpen vo).preimage
    (NonemptyCompacts.continuous_toCloseds.comp cq)
  have hit (a) (ha : a ∈ A) : ∃ b ∈ B, b ≤ a ∧ ∃ k : ℕ, ∀ i ≥ k, b i = 0 := by
    obtain ⟨y, hy, yn⟩ := not_subset.mp ha
    obtain ⟨_, ⟨t, ht, rfl⟩, yt⟩ := mem_iUnion₂.mp hy
    have tb : t ∈ B := by
      refine ⟨y, yt, ?_⟩
      change 2*r < dist (g y) (f y)
      change ¬dist (g y) (f y) < 3*r at yn
      linarith
    obtain ⟨k, hk⟩ := cylinder_in_open bo tb
    let b : Param := fun i => if i < k then t i else 0
    refine ⟨b, hk (PiNat.mem_cylinder_iff.mpr (fun i hi => ite_eq_left hi)), ?_, k,
      fun i hi => ite_eq_right (not_lt.mpr hi)⟩
    intro i
    dsimp [b]
    split
    · exact ht i
    · exact Nat.zero_le _
  obtain ⟨s, hs⟩ := finite_monotone_tests A B (R.upper U uo).isClosed_compl hit
  let K := ⋃ b ∈ s, (q b : Set Y)
  have ck : IsCompact K := s.finite_toSet.isCompact_biUnion fun b _ => (q b).isCompact
  refine ⟨near g K r, isOpen_near g ck _, fun y _ => by simpa using rp, ?_⟩
  intro a ma ga
  obtain ⟨b, bs, ⟨y, yb, yv⟩, ba⟩ := hs a ga ma
  apply disjoint_left.mpr
  intro z zw zn
  have hg := zw y (mem_iUnion₂.mpr ⟨b, bs, yb⟩)
  have hf := zn y (mem_iUnion₂.mpr ⟨q b, ⟨b, ba, rfl⟩, yb⟩)
  change 2*r < dist (g y) (f y) at yv
  linarith [dist_triangle (g y) (z y) (f y), dist_comm (z y) (g y)]

private theorem pairs [PolishSpace Y] [Nonempty Y] [SeparableSpace E] [Nonempty E] :
    HasSigmaCushionedPairBase C(Y, E) := by
  classical
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨q, cq, sq⟩ := exists_nat_nat_continuous_surjective_of_completeSpace (NonemptyCompacts Y)
  let R := ofHyperspaceMap q cq sq
  obtain ⟨N⟩ := compact_open_network (Y := Y) (E := E)
  let := separable N
  have : Nonempty C(Y, E) := ⟨ContinuousMap.const Y (Classical.arbitrary E)⟩
  let d := denseSeq C(Y, E)
  let r (i : ℕ × ℕ) := (1/2 : ℝ)^i.2 / 4
  let T := {a : Param // Monotone a}
  let L (i : ℕ × ℕ) (a : T) := near (d i.1) (R.K a.val) (r i)
  let U (i : ℕ × ℕ) (a : T) := near (d i.1) (R.K a.val) (3*r i)
  have rp (i) : 0 < r i := by unfold r; positivity
  apply IndexedCushionedPairBase.assemble L U
  · exact fun i a => isOpen_near _ (R.compact _) _
  · intro i a g hg y hy
    exact lt_trans (hg y hy) (by linarith [rp i])
  · intro i g
    obtain ⟨W, wo, gw, h⟩ := guard_tests q cq sq (d i.1) g (r i) (rp i)
    exact ⟨W, wo, gw, fun a => h a.val a.property⟩
  intro f O op fo
  obtain ⟨⟨K, n⟩, ⟨ck, _⟩, sub⟩ := (neighborhood_basis f).mem_iff.mp (op.mem_nhds fo)
  obtain ⟨b, bk⟩ := R.cofinal K ck
  let a : Param := fun i => (Finset.range (i+1)).sup b
  have ma : Monotone a := fun _ _ le => Finset.sup_mono (Finset.range_mono (by omega))
  have ka : K ⊆ R.K a := bk.trans (R.monotone
    (show b ≤ a from fun i => Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i))))
  have hf : f ∈ near f (R.K a) (r (0, n)) := fun y _ => by simpa using rp (0, n)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq C(Y, E)).exists_mem_open
    (isOpen_near f (R.compact a) _) ⟨f, hf⟩
  let i := (m, n)
  have hh (y) (hy : y ∈ R.K a) : dist (d m y) (f y) < r i := hm y hy
  refine ⟨i, ⟨a, ma⟩, fun y hy => ?_, ?_⟩
  · rw [dist_comm]
    exact hh y hy
  intro g hg
  apply sub
  intro y hy
  have h1 : dist (g y) (d m y) < 3 * r i := hg y (ka hy)
  have h2 := hh y (ka hy)
  change dist (g y) (f y) < (1/2 : ℝ)^n
  have eq : (1/2 : ℝ)^n = 4 * r i := by dsimp [r, i]; ring
  linarith [dist_triangle (g y) (d m y) (f y)]

theorem stratification [PolishSpace Y] [SeparableSpace E] :
    Nonempty (ClosedStratification (inferInstance : TopologicalSpace C(Y, E))) := by
  by_cases small : Subsingleton C(Y, E)
  · exact ⟨⟨fun _ F => F, fun _ _ _ => isOpen_discrete _, fun _ _ _ => Subset.rfl,
      fun _ _ _ _ _ h => h, fun _ _ _ => Subset.rfl,
      fun F cl => by simp only [cl.closure_eq, iInter_const]⟩⟩
  have : Nontrivial C(Y, E) := not_subsingleton_iff_nontrivial.mp small
  obtain ⟨a, b, ne⟩ := exists_pair_ne C(Y, E)
  have : Nonempty Y := by
    by_contra! h
    exact ne (ContinuousMap.ext fun y => isEmptyElim y)
  have : Nonempty E := ⟨a (Classical.arbitrary Y)⟩
  exact closedStratification_of_cushionedPairBase pairs

end

section

open Set Filter Topology TopologicalSpace M1M3
open CountableTopologyNetworks SequentialTamano RelativeTamanoWindows RelativeTamanoRows

variable {X : Type} [t : TopologicalSpace X]

def WeakApprox (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ¬ IsClosed A → ∃ B ⊆ A, ∃ p, closure B \ A = {p}

def good (D : Set X) : Set X := {x | PositiveAt (insert x D) x}

theorem good_mono {D E : Set X} (de : D ⊆ E) : good E ⊆ good D := by
  rintro x ⟨H, cp, h⟩
  refine ⟨H, cp, fun O => ⟨(h O).1, (h O).2.1, (h O).2.2.1, ?_⟩⟩
  exact (inter_subset_inter (insert_subset_insert de) Subset.rfl).trans (h O).2.2.2

variable [T1Space X]

theorem outside_good (G : ClosedStratification t) {D : Set X} (cl : IsClosed D) :
    Dᶜ ⊆ good D := by
  intro p hp
  obtain ⟨H, cp, h⟩ := closedCP_shrink_closedTargets G
    (closedQuasiBase_of_closedStratification G) {p} isClosed_singleton
    (fun O : OpenAt p => O.val ∩ Dᶜ) (fun O => O.property.1.inter cl.isOpen_compl)
    (fun O => singleton_subset_iff.mpr ⟨O.property.2, hp⟩)
  refine ⟨H, cp, fun O => ⟨(h O).1, interior_subset ((h O).2.1 (mem_singleton _)),
    (h O).2.2.trans inter_subset_left, ?_⟩⟩
  rintro x ⟨(rfl|xd), xh⟩
  · exact subset_closure ((h O).2.1 (mem_singleton _))
  · exact (((h O).2.2 xh).2 xd).elim

theorem good_closed (G : ClosedStratification t) (wap : WeakApprox X)
    {D : Set X} (cd : IsClosed D) : IsClosed (good D) := by
  classical
  by_contra bad
  obtain ⟨B, bg, p, eq⟩ := wap (good D) bad
  have pp : p ∈ closure B \ good D := eq.symm ▸ mem_singleton _
  have pd : p ∈ D := by
    by_contra hn
    exact pp.2 (outside_good G cd hn)
  obtain ⟨N, cpN, hN⟩ := closedCP_shrink_closedTargets G
    (closedQuasiBase_of_closedStratification G) {p} isClosed_singleton
    (fun O : OpenAt p => O.val) (fun O => O.property.1)
    (fun O => singleton_subset_iff.mpr O.property.2)
  let F (O : OpenAt p) := N O ∩ closure B
  have cf O : IsClosed (F O) := (hN O).1.inter isClosed_closure
  have cpf : IndexedCP F := by
    intro J
    have union_eq : (⋃ i ∈ J, F i) = (⋃ i ∈ J, N i) ∩ closure B := by
      simp only [F, iUnion_inter]
    have cc := (isClosed_subunion_of_indexedCP N (fun i => (hN i).1) cpN J).inter
      (isClosed_closure (s := B))
    simp only [(cf _).closure_eq]
    rw [union_eq, cc.closure_eq]
  obtain ⟨L, cp, h⟩ := repair_in_open G D (good D) (fun _ ha => ha) F
    (fun O => O.val) cf cpf (fun O => O.property.1)
    (fun O => inter_subset_right.trans (inter_subset_left.trans (hN O).2.2))
  apply pp.2
  change PositiveAt (insert p D) p
  rw [insert_eq_of_mem pd]
  have inn O : p ∈ interior (N O) := (hN O).2.1 (mem_singleton p)
  refine ⟨L, cp, fun O => ⟨(h O).1, (h O).2.1 ⟨interior_subset (inn O), pp.1⟩,
    (h O).2.2.1.trans (union_subset (inter_subset_left.trans (hN O).2.2) Subset.rfl), ?_⟩⟩
  rintro x ⟨xd, xl⟩
  by_contra hx
  obtain ⟨⟨xf, _⟩, miss⟩ := (h O).2.2.2 ⟨xd, xl, hx⟩
  by_cases xg : x ∈ good D
  · exact miss (subset_closure ⟨xg, xf⟩)
  have e : x = p := show x ∈ ({p} : Set X) from eq ▸ (show x ∈ closure B \ good D from ⟨xf.2, xg⟩)
  subst x
  apply miss
  apply mem_closure_iff.mpr
  intro V vo pv
  obtain ⟨y, ⟨yv, yn⟩, yb⟩ := mem_closure_iff.mp pp.1 _ (vo.inter isOpen_interior) ⟨pv, inn O⟩
  exact ⟨y, yv, bg yb, interior_subset yn, subset_closure yb⟩

omit [T1Space X] in
private theorem local_of_network [RegularSpace X] (N : Network X)
    (B : ℕ → Set X) (e : insert ∅ N.sets = range B) (p : X)
    (avoids : ∀ n, p ∉ frontier (closure (B n))) : p ∈ good univ := by
  classical
  let V (i : ℕ) := if p ∈ closure (B i) then closure (B i) else univ
  have cv i : IsClosed (V i) := by
    dsimp [V]
    split
    · exact isClosed_closure
    · exact isClosed_univ
  have inn i : p ∈ interior (V i) := by
    dsimp [V]
    split
    next h => exact of_not_not fun hm => avoids i ((mem_frontier_iff_notMem_interior h).mpr hm)
    next => simp
  let C (n : ℕ) := ⋂ i ∈ Finset.range (n + 1), V i
  have cc n : IsClosed (C n) := isClosed_biInter fun _ _ => cv _
  have pc n : p ∈ interior (C n) := by
    rw [mem_interior_iff_mem_nhds]
    exact (biInter_mem (Finset.range (n + 1)).finite_toSet).mpr
      (fun i _ => mem_interior_iff_mem_nhds.mp (inn i))
  have dec : Antitone C := fun _ _ le => iInter₂_mono' fun i hi =>
    ⟨i, Finset.range_mono (Nat.succ_le_succ le) hi, Subset.rfl⟩
  have base (O : OpenAt p) : ∃ n, C n ⊆ O.val := by
    obtain ⟨U, uo, pu, sub⟩ := isCompact_singleton.exists_isOpen_closure_subset
      (O.property.1.mem_nhdsSet.mpr (singleton_subset_iff.mpr O.property.2))
    obtain ⟨A, ha, pa, au⟩ := N.refine uo p (pu (mem_singleton _))
    obtain ⟨n, rfl⟩ := (show A ∈ range B from e ▸ (show A ∈ insert ∅ N.sets from Or.inr ha))
    refine ⟨n, Subset.trans (iInter₂_subset n (Finset.mem_range.mpr (Nat.lt_succ_self n))) ?_⟩
    simpa only [V, ite_eq_left (subset_closure pa)] using (closure_mono au).trans sub
  choose k hk using base
  refine ⟨fun O => closure (interior (C (k O))), indexedCP_reindex _
    (indexedCP_antitone_closed (fun n => closure (interior (C n)))
      (fun _ => isClosed_closure) (fun _ _ h => closure_mono (interior_mono (dec h)))) k,
    fun O => ⟨isClosed_closure, subset_closure (pc _),
      (closure_minimal interior_subset (cc _)).trans (hk O), ?_⟩⟩
  exact inter_subset_right.trans (closure_mono (interior_maximal subset_closure isOpen_interior))

theorem positive_layers (G : ClosedStratification t) (wap : WeakApprox X) (N : Network X) :
    ∃ D : ℕ → Set X, (∀ n, IsClosed (D n)) ∧ Monotone D ∧
      (∀ x, ∃ n, x ∈ D n) ∧ ∀ n x, x ∈ good (D n) := by
  classical
  let : T4Space X := { toNormalSpace := StratifiablePunctureBands.normalSpace G }
  obtain ⟨B, e⟩ := (N.countable.insert ∅).exists_eq_range (insert_nonempty _ _)
  let F (n : ℕ) := ⋃ i ∈ Finset.range n, frontier (closure (B i))
  have cf n : IsClosed (F n) := (Finset.finite_toSet _).isClosed_biUnion
    fun _ _ => isClosed_frontier
  have small n : IsNowhereDense (F n) := by
    apply IsNowhereDense.biUnion
    intro i _
    rw [IsNowhereDense, isClosed_frontier.closure_eq, interior_frontier isClosed_closure]
  let D n := good (univ : Set X) ∪ F n
  have cd n : IsClosed (D n) := (good_closed G wap isClosed_univ).union (cf n)
  refine ⟨D, cd, fun m n le => union_subset_union Subset.rfl
    (iUnion₂_mono' fun i hi => ⟨i, Finset.range_mono le hi, Subset.rfl⟩), ?_, ?_⟩
  · intro x
    by_cases h : ∀ i, x ∉ frontier (closure (B i))
    · exact ⟨0, Or.inl (local_of_network N B e x h)⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i+1, Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), hi⟩)⟩
  intro n x
  have sub : (F n)ᶜ ⊆ good (D n) := by
    intro y hy
    by_cases h : y ∈ good (univ : Set X)
    · exact good_mono (subset_univ _) h
    · exact outside_good G (cd n) (fun ha => ha.elim h hy)
  have inn : interior (F n) = ∅ := by
    simpa only [IsNowhereDense, (cf n).closure_eq] using small n
  exact closure_minimal sub (good_closed G wap (cd n)) (interior_eq_empty_iff_dense_compl.mp inn x)

end

section

open Set Topology M1M3
open SequentialTamano RelativeTamanoWindows RelativeTamanoRows RelativeTamanoBase
open CountableTopologyNetworks

variable {X : Type} [t : TopologicalSpace X]

private def side (G : ClosedStratification t) (A B : Set X) :=
  ⋃ n, G.neigh n A \ closure (G.neigh n B)

private theorem side_open (G : ClosedStratification t) {A B : Set X} (ha : IsClosed A) :
    IsOpen (side G A B) :=
  isOpen_iUnion fun n => (G.open_neigh n _ ha).sdiff isClosed_closure

private theorem side_in (G : ClosedStratification t) {A B : Set X} (ha : IsClosed A)
    (hb : IsClosed B) : A \ B ⊆ side G A B := by
  intro x hx
  by_contra h
  apply hx.2
  rw [← G.separates _ hb]
  exact mem_iInter.mpr fun n => Classical.byContradiction fun hn =>
    h (mem_iUnion.mpr ⟨n, G.contains n A ha hx.1, hn⟩)

private theorem side_away (G : ClosedStratification t) {A B C : Set X}
    (ha : IsClosed A) (hb : IsClosed B) (hc : IsClosed C) (ac : A ⊆ C) :
    Disjoint (side G B C) (side G A B) := by
  have anti (E : Set X) (ce : IsClosed E) : Antitone (G.neigh · E) :=
    antitone_nat_of_succ_le fun n => G.decreasing n E ce
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  rcases le_total n m with le | le
  · exact hn.2 (subset_closure (G.mono n _ _ ha hc ac (anti _ ha le hm.1)))
  · exact hm.2 (subset_closure (anti _ hb le hn.1))

private structure Row (G : ClosedStratification t) (p : X) (D : Set X) where
  F : OpenAt p → Set X
  V : OpenAt p → Set X
  cp : IndexedCP F
  closed : ∀ i, IsClosed (F i)
  center : ∀ i, p ∈ F i
  fits : ∀ i, F i ⊆ i.val
  regular : ∀ i, D ∩ F i ⊆ closure (interior (F i))
  op : ∀ i, IsOpen (V i)
  allowed : ∀ i, F i \ D ⊆ V i
  target : ∀ i, V i ⊆ i.val
  guard : ∀ i, V i ⊆ side G (F i) D

variable [T1Space X]

private def start (G : ClosedStratification t) (p : X) : Row G p ∅ where
  F := fun _ => {p}
  V := fun i => i.val ∩ side G {p} ∅
  cp := by
    apply (indexedCP_iff_certificate _).mpr
    intro x
    by_cases h : x = p
    · subst x
      exact ⟨univ, isOpen_univ, trivial, fun _ miss => (miss (subset_closure rfl)).elim⟩
    · exact ⟨{p}ᶜ, isClosed_singleton.isOpen_compl, h, fun _ _ => disjoint_compl_left⟩
  closed := fun _ => isClosed_singleton
  center := fun _ => rfl
  fits := fun i => singleton_subset_iff.mpr i.property.2
  regular := fun _ => inter_subset_left.trans (empty_subset _)
  op := fun i => i.property.1.inter (side_open G isClosed_singleton)
  allowed := fun i _ h => ⟨singleton_subset_iff.mpr i.property.2 h.1,
    side_in G isClosed_singleton isClosed_empty h⟩
  target := fun _ => inter_subset_left
  guard := fun _ => inter_subset_right

private theorem extend_row (G : ClosedStratification t) (p : X) {D E : Set X}
    (ce : IsClosed E) (de : D ⊆ E) (all : ∀ x, x ∈ good E) (r : Row G p D) :
    ∃ s : Row G p E, ∀ i, r.F i ⊆ s.F i ∧ s.F i ⊆ r.F i ∪ r.V i ∧ s.V i ⊆ r.V i := by
  obtain ⟨L, cp, h⟩ := repair_in_open G E Dᶜ (fun x _ => all x) r.F r.V
    r.closed r.cp r.op (fun i x hx => r.allowed i ⟨hx.2, hx.1⟩)
  have reg i : E ∩ L i ⊆ closure (interior (L i)) := by
    intro x hx
    by_contra hn
    obtain ⟨⟨xf, fail⟩, miss⟩ := (h i).2.2.2 ⟨hx.1, hx.2, hn⟩
    exact miss (subset_closure ⟨fun xd => fail (r.regular i ⟨xd, xf⟩), xf⟩)
  have allow i : L i \ E ⊆ r.V i ∩ side G (L i) E := by
    intro x hx
    refine ⟨?_, side_in G (h i).1 ce hx⟩
    exact ((h i).2.2.1 hx.1).elim (fun f => r.allowed i ⟨f, fun d => hx.2 (de d)⟩) id
  exact ⟨⟨L, fun i => r.V i ∩ side G (L i) E, cp, fun i => (h i).1,
    fun i => (h i).2.1 (r.center i),
    fun i => (h i).2.2.1.trans (union_subset (r.fits i) (r.target i)), reg,
    fun i => (r.op i).inter (side_open G (h i).1), allow,
    fun i => inter_subset_left.trans (r.target i), fun _ => inter_subset_right⟩,
    fun i => ⟨(h i).2.1, (h i).2.2.1, inter_subset_left⟩⟩

omit [T1Space X] in
private theorem fuse (G : ClosedStratification t) (p : X) (D : ℕ → Set X)
    (c : ∀ n, IsClosed (D n)) (mono : Monotone D) (cover : ∀ x, ∃ n, x ∈ D n)
    (r : ∀ n, Row G p (D n))
    (step : ∀ n i, (r n).F i ⊆ (r (n + 1)).F i ∧
      (r (n + 1)).F i ⊆ (r n).F i ∪ (r n).V i ∧ (r (n + 1)).V i ⊆ (r n).V i) :
    PositiveAt univ p := by
  classical
  let L i := ⋃ n, (r n).F i
  have sub n i : (r n).F i ⊆ L i := subset_iUnion (fun m => (r m).F i) n
  have inc i : Monotone (fun n => (r n).F i) :=
    monotone_nat_of_le_succ fun n => (step n i).1
  have dec i : Antitone (fun n => (r n).F i ∪ (r n).V i) :=
    antitone_nat_of_succ_le fun n =>
      union_subset (step n i).2.1 ((step n i).2.2.trans subset_union_right)
  have bound n i : L i ⊆ (r n).F i ∪ (r n).V i := by
    apply iUnion_subset
    intro m
    rcases le_total m n with h | h
    · exact (inc i h).trans subset_union_left
    · exact subset_union_left.trans (dec i h)
  have closed (J : Set (OpenAt p)) : IsClosed (⋃ i ∈ J, L i) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n, xd⟩ := cover x
    let C := ⋃ i ∈ J, (r n).F i
    have cc : IsClosed C := isClosed_subunion_of_indexedCP _ (r n).closed (r n).cp J
    have miss : x ∉ C := fun h => by
      obtain ⟨i, ij, hi⟩ := mem_iUnion₂.mp h
      exact hx (mem_iUnion₂.mpr ⟨i, ij, sub n i hi⟩)
    refine Filter.mem_of_superset ((cc.isOpen_compl.inter (side_open G (c n))).mem_nhds
      ⟨miss, side_in G (c n) cc ⟨xd, miss⟩⟩) ?_
    intro z hz h
    obtain ⟨i, ij, zi⟩ := mem_iUnion₂.mp h
    have ic : (r n).F i ⊆ C := fun _ f => mem_iUnion₂.mpr ⟨i, ij, f⟩
    rcases bound n i zi with f | v
    · exact hz.1 (ic f)
    · exact disjoint_left.mp (side_away G ((r n).closed i) (c n) cc ic) hz.2 ((r n).guard i v)
  have cl i : IsClosed (L i) := by simpa using closed {i}
  refine ⟨L, fun J => by simp only [(cl _).closure_eq, (closed J).closure_eq],
    fun i => ⟨cl i, sub 0 i ((r 0).center i), iUnion_subset fun n => (r n).fits i, ?_⟩⟩
  rintro x ⟨_, xl⟩
  obtain ⟨n, xn⟩ := mem_iUnion.mp xl
  obtain ⟨m, xm⟩ := cover x
  let k := max m n
  exact closure_mono (interior_mono (sub k i))
    ((r k).regular i ⟨mono (le_max_left m n) xm, inc i (le_max_right m n) xn⟩)

theorem sigmaCP_of_wap (G : ClosedStratification t) (wap : WeakApprox X) (N : Network X) :
    HasSigmaCPBase (X := X) := by
  classical
  obtain ⟨B, cb, mb, hb, all⟩ := positive_layers G wap N
  let D : ℕ → Set X := fun n => Nat.casesOn n ∅ B
  have c n : IsClosed (D n) := by
    cases n with
    | zero => exact isClosed_empty
    | succ n => exact cb n
  have mono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => exact empty_subset _
    | succ n => exact mb (Nat.le_succ n)
  have cover x : ∃ n, x ∈ D n := by
    obtain ⟨n, hn⟩ := hb x
    exact ⟨n + 1, hn⟩
  let : T4Space X := { toNormalSpace := StratifiablePunctureBands.normalSpace G }
  apply sigmaCPBase_of_tamanoAt G
  intro p
  rw [← positiveAt_univ_iff]
  choose nextRow spec using fun n (r : Row G p (D n)) =>
    extend_row G p (c (n + 1)) (mono (Nat.le_succ n)) (all n) r
  let r : ∀ n, Row G p (D n) := Nat.rec (start G p) nextRow
  exact fuse G p D c mono cover r (fun n => spec n (r n))

end

section

open Set Topology TopologicalSpace M1M3
open CompactOpenScattered CountableTopologyNetworks CompactTestNetworks

variable {X : Type} [t : TopologicalSpace X]

theorem whole_wap [PolishSpace X] {E : Type} [MetricSpace E] [SeparableSpace E] :
    WeakApprox C(X, E) := by
  let e := Homeomorph.Set.univ C(X, E)
  intro A ha
  have na : ¬IsClosed (e ⁻¹' A) := by
    intro h
    exact ha (by simpa only [image_preimage_eq _ e.surjective] using e.isClosedMap _ h)
  obtain ⟨B, bs, p, eq⟩ := hereditary_weak_approximation univ (e ⁻¹' A) na
  refine ⟨e '' B, image_subset_iff.mpr bs, e p, ?_⟩
  rw [e.isClosedMap.closure_image_eq_of_continuous e.continuous]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ny⟩
    have h : y ∈ closure B \ e ⁻¹' A := ⟨hy, ny⟩
    rw [eq] at h
    exact congrArg e (show y = p from h)
  · rintro rfl
    have h : p ∈ closure B \ e ⁻¹' A := eq.symm ▸ mem_singleton _
    exact ⟨mem_image_of_mem _ h.1, h.2⟩

end

section

open Set Topology TopologicalSpace M1M3
open EncirclingFunctionObstruction

variable {Z : Type} [t : TopologicalSpace Z]


end

open Set Topology TopologicalSpace M1M3
open M1M3.CountableTopologyNetworks M1M3.CompactTestNetworks
open M1M3.EncirclingFunctionObstruction M1M3.EncirclingNetworkBases
variable {Z : Type} [t : TopologicalSpace Z]

theorem row_criterion (A : Set (Set Z)) :
    IndexedCP (fun V : A => (V : Set Z)) ↔
    ∀ F ⊆ A, closure (⋃₀ F) = ⋃ U ∈ F, closure U := by
  constructor
  · intro indexed F sub
    let J : Set A := Subtype.val ⁻¹' F
    have eq : Subtype.val '' J = F := image_preimage_eq_of_subset
      (fun U hu => ⟨⟨U, sub hu⟩, rfl⟩)
    rw [← eq, sUnion_image, biUnion_image]
    exact indexed J
  · intro cp J
    have eq := cp (Subtype.val '' J) (by rintro _ ⟨V, _, rfl⟩; exact V.property)
    rw [sUnion_image, biUnion_image] at eq
    exact eq

/- For a closed map, a fibre need not be compact. Separate the whole closed
   fibre at once by using the disjoint refinement of a two-element cover.
   The images of closures of basis elements still have closed subunions. -/
def DimZero (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ 𝓤 : Set (Set Y), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = univ →
    ∃ 𝓥 : Set (Set Y), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : Y, {V ∈ 𝓥 | x ∈ V}.encard ≤ (0 + 1 : ℕ)

theorem separate (d : DimZero Z) {K U : Set Z} (kc : IsClosed K) (uo : IsOpen U)
    (ku : K ⊆ U) : ∃ V : Set Z, IsClopen V ∧ K ⊆ V ∧ V ⊆ U := by
  classical
  have op : ∀ W ∈ ({U, Kᶜ} : Set (Set Z)), IsOpen W := by
    simp [uo, kc.isOpen_compl]
  have cov : ⋃₀ ({U, Kᶜ} : Set (Set Z)) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z ∈ K
    · exact mem_sUnion.mpr ⟨U, by simp, ku h⟩
    · exact mem_sUnion.mpr ⟨Kᶜ, by simp, h⟩
  obtain ⟨A, _, ao, ac, ref, ord⟩ := d _ (by simp) op cov
  let V := ⋃₀ {W ∈ A | W ⊆ U}
  refine ⟨V, ⟨?_, isOpen_sUnion (fun W hw => ao W hw.1)⟩, ?_, ?_⟩
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    obtain ⟨W, hw, zw⟩ := mem_sUnion.mp (ac.ge (mem_univ z))
    refine ⟨W, ?_, ao W hw, zw⟩
    intro y yw yv
    obtain ⟨B, hb, yb⟩ := mem_sUnion.mp yv
    have l : {T ∈ A | y ∈ T}.encard ≤ 1 := by simpa using ord y
    have e : W = B := encard_le_one_iff.mp l W B ⟨hw, yw⟩ ⟨hb.1, yb⟩
    exact hz (mem_sUnion.mpr ⟨B, hb, e ▸ zw⟩)
  · intro z zk
    obtain ⟨W, hw, zw⟩ := mem_sUnion.mp (ac.ge (mem_univ z))
    refine mem_sUnion.mpr ⟨W, ⟨hw, ?_⟩, zw⟩
    obtain ⟨T, ht, wt⟩ := ref W hw
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact wt
    · exact False.elim (wt zw zk)
  · rintro z ⟨W, ⟨_, wu⟩, zw⟩
    exact wu zw

theorem closed_guard {X : Type} [TopologicalSpace X] [T1Space X]
    (N : Network X) (B : ℕ → Set (Set Z)) (base : IsTopologicalBasis (⋃ n, B n))
    (cp : ∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U)
    (dim : DimZero Z) (p : Z → X) (cont : Continuous p) (closed : IsClosedMap p)
    (onto : Function.Surjective p) : GuardedBase X := by
  classical
  let c := fun W : Set Z => p '' closure W
  let E := fun n => c '' B n
  apply guarded_of_encircling N E
  · intro n D sub
    let F := {W ∈ B n | c W ∈ D}
    have eq : ⋃₀ D = p '' closure (⋃₀ F) := by
      rw [cp n F (fun _ h => h.1)]
      ext x
      constructor
      · rintro ⟨S, sd, xs⟩
        obtain ⟨W, wb, rfl⟩ := sub sd
        obtain ⟨z, zw, rfl⟩ := xs
        exact ⟨z, mem_iUnion₂.mpr ⟨W, ⟨wb, sd⟩, zw⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨W, wf, zw⟩ := mem_iUnion₂.mp hz
        exact mem_sUnion.mpr ⟨c W, wf.2, z, zw, rfl⟩
    rw [eq]
    exact closed _ isClosed_closure
  · intro U ou x xu
    obtain ⟨V, cl, inside, fit⟩ := separate dim (isClosed_singleton.preimage cont)
      (ou.preimage cont) (preimage_mono (singleton_subset_iff.mpr xu))
    let A := fun n => c '' {W ∈ B n | W ⊆ Vᶜ}
    have eq : (⋃ n, ⋃₀ A n) = p '' Vᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨n, S, ⟨W, ⟨_, wv⟩, rfl⟩, z, zw, rfl⟩ := mem_iUnion.mp hy
        exact ⟨z, closure_minimal wv cl.isOpen.isClosed_compl zw, rfl⟩
      · rintro ⟨z, zv, rfl⟩
        obtain ⟨W, hw, zw, wv⟩ := base.exists_subset_of_mem_open zv cl.isClosed.isOpen_compl
        obtain ⟨n, nw⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨n, c W, ⟨W, ⟨nw, wv⟩, rfl⟩, z, subset_closure zw, rfl⟩
    refine ⟨A, fun n => image_mono (fun _ h => h.1), ?_⟩
    rw [eq]
    refine ⟨closed _ cl.isOpen.isClosed_compl, ?_, ?_⟩
    · rintro ⟨z, zv, zx⟩
      exact zv (inside zx)
    · intro y hy
      obtain ⟨z, rfl⟩ := onto y
      apply fit
      by_contra zv
      exact hy ⟨z, zv, rfl⟩

end ClosedImage357

open Set Topology TopologicalSpace ClosedImage357 ClosedImage357.M1M3
open ClosedImage357.M1M3.CompactTestNetworks ClosedImage357.M1M3.EncirclingFunctionObstruction

/-
Statement adapted from The Formal Conjectures Authors, Apache License 2.0,
OpenProblemsInTopologyII, Chapter 15, problem 357_closed, commit 3bc39c3ca064f803f3c959ece04039846e6b3b33.
-/
theorem Conjectures.Cuts.Refute4cc5177377a330eaffbaf535 : ¬ (by
  classical
  exact
    let dimLE := fun (X : Type) [TopologicalSpace X] (n : ℕ) => ∀ (𝓤 : Set (Set X)), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = Set.univ → ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = Set.univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝓥 | x ∈ V}.encard ≤ (n + 1 : ℕ)
    ∀ (X : Type) (_ : TopologicalSpace X), (T3Space X ∧ (∃ B : ℕ → Set (Set X), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, True)) →
          ∃ (Y : Type) (_ : TopologicalSpace Y), (T3Space Y ∧ (∃ B : ℕ → Set (Set Y), TopologicalSpace.IsTopologicalBasis (⋃ n, B n) ∧
        (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
        ∀ n, ∀ U ∈ B n, True)) ∧ dimLE Y 0 ∧
            ∃ f : Y → X, Continuous f ∧ IsClosedMap f ∧ f.Surjective) := by
  intro h
  obtain ⟨S⟩ := stratification (Y := ℕ → ℕ) (E := ℝ)
  obtain ⟨N⟩ := compact_open_network (Y := ℕ → ℕ) (E := ℝ)
  obtain ⟨B, cp, op, base⟩ := sigmaCP_of_wap S whole_wap N
  have hb : IsTopologicalBasis (⋃ n, B n) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro V hv
      obtain ⟨n, hn⟩ := mem_iUnion.mp hv
      exact op n V hn
    · intro x U xu ou
      obtain ⟨n, V, hv, xv, vu⟩ := base x U ou xu
      exact ⟨V, mem_iUnion.mpr ⟨n, hv⟩, xv, vu⟩
  obtain ⟨Y, tY, ⟨sep, A, basis, acp, _⟩, dim, f, cont, closed, onto⟩ :=
    h C(ℕ → ℕ, ℝ) inferInstance ⟨inferInstance, B, hb,
      fun n => (row_criterion _).mp (cp n), fun _ _ _ => trivial⟩
  exact M1M3.NagamiCompactTestObstruction.baire_not_sigma_compact (compact_open_guarded (closed_guard N A basis acp dim f cont closed onto))
