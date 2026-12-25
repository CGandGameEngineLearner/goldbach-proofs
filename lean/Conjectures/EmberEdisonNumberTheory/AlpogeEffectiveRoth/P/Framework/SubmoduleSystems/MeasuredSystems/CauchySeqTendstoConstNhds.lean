module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u

variable {R : Type} [CommRing R] {M : MeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relBound_4 (A B C : M.toSubmoduleSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (relBound_2 M A B C) (relBound_2 M C B A)

scoped instance instEMetricSpaceSub : PseudoEMetricSpace (M.toSubmoduleSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [relEqZero_2, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := relBound_4

theorem edistEqRel (A B : M.toSubmoduleSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem relLeEdist (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem relLeEdist_2 (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem filterIff {α : Type*} {l : Filter α} {A : α → M.toSubmoduleSystem.Sub ι} {B : M.toSubmoduleSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edistEqRel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem cauchySeqIffRel {A : ℕ → M.toSubmoduleSystem.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (relLeEdist _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ / 2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)

theorem bEqC_2 {N : CompleteMeasuredSubmoduleSystem.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toSubmoduleSystem.Sub ι}
    {B C : N.toSubmoduleSystem.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h : edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)

theorem continuousGtRel : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (relBound_2 M _ q.1 _).trans (add_le_add le_rfl (relBound_2 M _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((relLeEdist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((relLeEdist_2 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuousInProof_21 {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuousGt_6 {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleSystem.Sub ι} {S S' : M.toSubmoduleSystem.Sub ι} {B : α → M.toSubmoduleSystem.Sub κ}
  {T : M.toSubmoduleSystem.Sub κ}
theorem tendstoGtRel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuousGtRel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendstoGt_4 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuousInProof_21 (relBound_5 M t)).tendsto S).comp h
theorem tendstoGtComapSubmodule (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap t) l (𝓝 (T.comap t)) :=
  ((continuousInProof_21 (relBound_8 M t)).tendsto T).comp h
theorem tendstoGt_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((continuousGt_6 (relBound_15 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendstoGt_11 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((continuousGt_6 (relBound_9 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto

private theorem subLeRel_4 (hM : M.IsComplete) (u : ℕ → M.toSubmoduleSystem.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toSubmoduleSystem.Sub ι, ∀ n, (∀ k, M.rel (u (k + n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have run : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := fun n k => by
    induction k with
    | zero => simpa using relEqZero_2 M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (relBound_2 M _ (partialSups (fun j => u (j + n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, relIdentity, Nat.add_right_comm]
      exact relBound M _ (le_partialSups (fun j => u (j + n)) k)
  have hb : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) :=
    fun n k => (run n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j + n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (relBound_3 M (le_partialSups (fun j => u (j + n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (relBound_2 M _ _ _).trans (add_le_add le_rfl (hb n k))

private theorem existsTendstoAtTop (hM : M.IsComplete) (u : ℕ → M.toSubmoduleSystem.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => relLeEdist_2 _ _)
  obtain ⟨D, hD⟩ := subLeRel_4 hM u h'
  have hValuationEqOne : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E : ℕ → M.toSubmoduleSystem.Sub ι := fun n => (Finset.range (n + 1)).inf D
  have hE : Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hWittVectorGt : ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have algebraMapRatFunc_6 : ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.rel_eq_zero_of_le le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using relBound_15 M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n - k)
  have hbdImpl : ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (relBound_2 M _ (u 0) _).trans (add_le_add ((relBound_3 M (hWittVectorGt 0) _).trans (hD 0).2) ?_)
    refine (relBound_2 M _ (u n) _).trans ?_
    rw [algebraMapRatFunc_6, add_zero]
    exact (relLeEdist _ _).trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hbdImpl))
  refine ⟨F, filterIff.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hValuationEqOne) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [algebraMapRatFunc_6] using relBound_2 M (u n) (E n) F
  · simpa [hF] using (relBound_2 M F (E n) (u n)).trans (add_le_add le_rfl (relBound_3 M (hWittVectorGt n) _))

theorem instCompleteSpaceSub (hM : M.IsComplete) : CompleteSpace (M.toSubmoduleSystem.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => existsTendstoAtTop hM u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]

theorem existsLimSig (hM : M.IsComplete) {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : CauchySeq A) : ∃ B, Tendsto A atTop (𝓝 B) :=
  have := instCompleteSpaceSub (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem addBound_430 {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  obtain ⟨k, hk⟩ : ∃ k, ⨆ n, a n < a k + ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩

theorem cauchySeqInProof_6 {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : Monotone A) (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine cauchySeqIffRel.2 fun ε hε => (addBound_430 h hε).imp fun k hk m hm n hn => ?_
  refine (relBound M _ (hA hn)).trans ?_
  have fin : M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m

theorem cauchySeqInProof_4 {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : Antitone A) (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine cauchySeqIffRel.2 fun ε hε => (addBound_430 h hε).imp fun k hk m hm n hn => ?_
  refine (relBound_3 M (hA hm) _).trans ?_
  have fin : M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n

theorem cauchySeqTendstoConstNhds (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleSystem.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.IsComplete where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeqInProof_6 hA hb)
    refine ⟨B, fun n => ?_, by simpa [relEqZero_2] using tendstoGtRel (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtRel (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeqInProof_4 hA hb)
    refine ⟨B, fun n => ?_, by simpa [relEqZero_2] using tendstoGtRel hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtRel hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le (hA hm)

end ArithmeticProofFramework.RelAddEdistTheory
