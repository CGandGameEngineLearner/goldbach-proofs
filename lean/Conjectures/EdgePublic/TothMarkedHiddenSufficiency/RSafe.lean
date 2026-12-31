import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RMass

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

variable {σ : Perm (X d l)} {T : Fin k → X d l}
  {root : Fin r → X d l} {s : ℕ}

lemma r_port (hk : 1 ≤ k) (root : Fin r → X d l) (σ : Perm (X d l)) (hT : Function.Injective T) :
    ∃ c : Fin r → Fin k, ∀ i, Reached σ T (root i) → root i ∈ inArc σ T hT (c i) := by
  have h (i : Fin r) : ∃ j, Reached σ T (root i) → root i ∈ inArc σ T hT j := by
    by_cases he : Reached σ T (root i)
    · obtain ⟨j,hj⟩ := (mem_reached hT).mp he
      exact ⟨j,fun _ => hj⟩
    exact ⟨⟨0,hk⟩,fun hi => (he hi).elim⟩
  exact Classical.axiomOfChoice h

lemma fine_hit (hT : Function.Injective T) (h : Safe root s σ T)
    (π : Perm (Fin k)) (i : Fin r)
    (hi : s < gap root (σ * liftPerm T hT π) i)
    {j : Fin k} (hj : Reached σ T (root i) → root i ∈ inArc σ T hT j) :
    ∃ a, a < gap root (σ * liftPerm T hT π) i ∧
      Trace (σ * liftPerm T hT π) T (root i) (T j) a := by
  have hl : s < gap root σ i := by
    exact lt_of_not_ge fun hle => hi.not_ge ((safe_short hT h π i).mpr hle)
  obtain ⟨t,ht,ht'⟩ := h.2 i hl
  obtain ⟨a,ha⟩ := arc_trace (hj ((mem_reached hT).mpr (long_mem hT h hl)))
  have he : a < gap root σ i :=
    (le_of_not_gt fun h => ha.2 t h ht').trans_lt ht
  refine ⟨a,?_,ha.lift hT π⟩
  by_contra! hle
  obtain ⟨hp,_,⟨v,hv⟩,_⟩ := gap_spec root (σ * liftPerm T hT π) i
  refine (gap_spec root σ i).2.2.2 _ hp (hle.trans_lt he) v ?_
  rw [← lifted_until hT π (fun u hu => ha.2 u (hu.trans_le hle))]
  exact hv

lemma separation_fail_pair (hT : Function.Injective T) (h : Safe root s σ T)
    (ι : Fin p ↪ Fin k) (π : Perm (Fin k)) {c : Fin r → Fin k}
    (hc : ∀ i, Reached σ T (root i) → root i ∈ inArc σ T hT (c i))
    (hn : ¬Safe root s (σ * liftPerm T hT π) (T ∘ ι)) :
    ∃ i j, Pass (σ * liftPerm T hT π) (T ∘ ι) (T (c i)) (T (c j)) := by
  let α := σ * liftPerm T hT π
  have havoid (i : Fin r) (u : ℕ) (hu : u ≤ s) : d0 α (root i) u ∉ Set.range (T ∘ ι) := by
    dsimp only [α]
    rw [safe_d hT h π i u hu]
    exact fun ⟨j,hj⟩ => h.1 i _ hu ⟨ι j,hj⟩
  have hh : ¬∀ i, s < gap root α i →
      ∃ t, t < gap root α i ∧ d0 α (root i) t ∈ Set.range (T ∘ ι) :=
    fun hb => hn ⟨havoid,hb⟩
  push Not at hh
  obtain ⟨i,hi,hn⟩ := hh
  obtain ⟨a,ha,ht⟩ := fine_hit hT h π i hi (hc i)
  obtain ⟨j,hj⟩ := (gap_spec root α i).2.2.1
  have hreach : Reached α T (root j) := by
    refine ⟨c i,?_⟩
    have hz : root j ∈ cycleFinset α (root i) :=
      (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨_,hj⟩
    rw [SegmentSwapRanks.cycleFinset_eq_of_mem hz,mem_cycleFinset_iff_exists_iterate]
    exact ⟨a,ht.1⟩
  obtain ⟨b,hb⟩ := arc_trace (hc j ((lift_reached hT π).mp hreach))
  have tr : Trace α (T ∘ ι) (root i) (root j) (gap root α i) := ⟨hj,hn⟩
  exact ⟨i,j,(tr.cat ((hb.lift hT π).restrict ι)).portion ht.1
    (ha.trans_le (Nat.le_add_right _ _))⟩

lemma mean_separation_fail (hp : 1 ≤ p) (hT : Function.Injective T) (h : Safe root s σ T)
    (ι : Fin p ↪ Fin k) :
    unifK k (fun π => Sign (¬Safe root s (σ * liftPerm T hT π) (T ∘ ι))) ≤
      (r:ℝ)^2 / p := by
  have hk : 1 ≤ k := hp.trans (by simpa using Fintype.card_le_of_injective _ ι.injective)
  obtain ⟨c,hc⟩ := r_port hk root σ hT
  let C (π : Perm (Fin k)) (i j : Fin r) :=
    Sign (Pass (σ * liftPerm T hT π) (T ∘ ι) (T (c i)) (T (c j)))
  have hb (π : Perm (Fin k)) :
      Sign (¬Safe root s (σ * liftPerm T hT π) (T ∘ ι)) ≤ ∑ i, ∑ j, C π i j := by
    by_cases hn : ¬Safe root s (σ * liftPerm T hT π) (T ∘ ι)
    · rw [sign_yes hn]
      obtain ⟨i,j,he⟩ := separation_fail_pair hT h ι π hc hn
      have nn (a b : Fin r) : 0 ≤ C π a b := sign_nn _
      refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => nn a b) (mem_univ i))
      refine le_trans ?_ (single_le_sum (fun b _ => nn i b) (mem_univ j))
      exact (sign_yes he).symm.le
    rw [sign_no hn]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sign_nn _
  refine (unifK_mono hb).trans ?_
  simp_rw [unifK_sum]
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    pass_bound hp σ hT ι (c i) (T (c j))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Mask847
