module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace EMetricSpaceEqOfEdistEqZeroTheory
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relBound_4 (A B C : M.toSubmoduleSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.relBound_2 A B C) (M.relBound_2 C B A)

theorem aEqB_5 {A B : M.toSubmoduleSystem.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance instEMetricSpaceSub : EMetricSpace (M.toSubmoduleSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.relEqZero_2, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := relBound_4
  eq_of_edist_eq_zero := aEqB_5

theorem edistEqRel (A B : M.toSubmoduleSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem relLeEdist (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem relLeEdist_2 (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem filterIff {α : Type*} {l : Filter α} {A : α → M.toSubmoduleSystem.Sub ι} {B : M.toSubmoduleSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edistEqRel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuousGtRel : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.relBound_2 _ q.1 _).trans (add_le_add le_rfl (M.relBound_2 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((relLeEdist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((relLeEdist_2 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuousInProof_21 {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuousGt_6 {μ : Type} [Fintype μ] {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub κ → M.toSubmoduleSystem.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuousSubmoduleSystem (t : Matrix κ ι R) : Continuous (SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) t) :=
  continuousInProof_21 (M.relBound_5 t)
theorem continuousSubmoduleSystem_2 (t : Matrix κ ι R) : Continuous (SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) t) :=
  continuousInProof_21 (M.relBound_8 t)
theorem continuousGt_10 : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1 ⊓ p.2 :=
  continuousGt_6 M.relBound_15
theorem continuousGt_9 : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1 ⊔ p.2 :=
  continuousGt_6 M.relBound_9
theorem continuousGtDirectSumSubmodules : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => p.1.directSum p.2 :=
  continuousGt_6 fun A A' B B' => (M.relIdentity_13 A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleSystem.Sub ι} {S S' : M.toSubmoduleSystem.Sub ι} {B : α → M.toSubmoduleSystem.Sub κ}
  {T : M.toSubmoduleSystem.Sub κ}
theorem tendstoGtRel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuousGtRel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendstoGt_4 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuousSubmoduleSystem t).tendsto S).comp h
theorem tendstoGtComapSubmodule (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap t) l (𝓝 (T.comap t)) := ((continuousSubmoduleSystem_2 t).tendsto T).comp h
theorem tendstoGt_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuousGt_10.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendstoGtDirectSumSubmodules (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).directSum (B x)) l (𝓝 (S.directSum T)) := by
  simpa only [Function.comp_def] using (continuousGtDirectSumSubmodules.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem isClosedBound : IsClosed {p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [h]
  exact isClosed_eq continuousGtRel continuous_const

private def subInProof_176 (u : ℕ → M.toSubmoduleSystem.Sub ι) (n : ℕ) : ℕ → M.toSubmoduleSystem.Sub ι
  | 0 => u n
  | k + 1 => subInProof_176 u n k ⊔ u (k + 1 + n)

private theorem addBound_574 (u : ℕ → M.toSubmoduleSystem.Sub ι) (n k : ℕ) : u (k + n) ≤ subInProof_176 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem monotoneInProof_76 (u : ℕ → M.toSubmoduleSystem.Sub ι) (n : ℕ) : Monotone (subInProof_176 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem addBound_688 (u : ℕ → M.toSubmoduleSystem.Sub ι) (n k : ℕ) : subInProof_176 u (n + 1) k ≤ subInProof_176 u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [subInProof_176, add_comm])).trans (addBound_574 u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem relLeRange (u : ℕ → M.toSubmoduleSystem.Sub ι) (n k : ℕ) :
    M.rel (subInProof_176 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.relEqZero_2 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.relBound_2 _ (subInProof_176 u n k) _).trans (add_le_add ?_ ih)
    rw [subInProof_176, M.relIdentity_7, Nat.add_right_comm]
    exact M.relBound _ (addBound_574 u n k)

private theorem subLeRel_4 (u : ℕ → M.toSubmoduleSystem.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toSubmoduleSystem.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (subInProof_176 u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (relLeRange u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (subInProof_176 u n) (monotoneInProof_76 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (subInProof_176 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (subInProof_176 u n k) + c) ?_ fun k =>
      (M.relBound_2 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.relBound_3 (addBound_688 u n k) _).trans (hD n (k + 1)).le

theorem existsTendstoAtTop (u : ℕ → M.toSubmoduleSystem.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => relLeEdist_2 _ _)
  obtain ⟨D, hanti, hD⟩ := subLeRel_4 u h'
  have hValuationEqOne : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have hbdImpl : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.relBound_2 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.relBound _ (hD n).1).trans ((relLeEdist _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hbdImpl))
  refine ⟨E, filterIff.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hValuationEqOne) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.relBound_3 (hD n).1 _) (M.relBound_3 (M.strict (hE n)) _)

scoped instance instCompleteSpaceSub : CompleteSpace (M.toSubmoduleSystem.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => existsTendstoAtTop u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end EMetricSpaceEqOfEdistEqZeroTheory

end ArithmeticProofFramework
