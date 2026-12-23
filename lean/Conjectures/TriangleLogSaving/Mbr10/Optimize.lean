import Conjectures.TriangleLogSaving.Mbr10.Switches

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical Topology
noncomputable section
namespace MBR.Rounding

variable {ι d : Type} {U : Finset ι} {A : Form ι} {f : ι → Act → V d} {m : V d}

def penalty (U : Finset ι) := 20*(1+√(U.card:ℝ))

theorem penalty_pos (U : Finset ι) : 0 < penalty U := by unfold penalty; positivity

def score (U : Finset ι) (A : Form ι) (r : ℝ) (p : Plan ι) :=
  |value U A p-r| + penalty U * wtSq U p

def admissible (U : Finset ι) (f : ι → Act → V d) (m : V d) : Set (Plan ι) :=
  (Set.Icc 0 1 ∩ ⋂ i ∈ U, {p | ∑ o, p i o = 1}) ∩ {p | total U f p = m}

theorem admissible_iff {p : Plan ι} : p ∈ admissible U f m ↔
    p ∈ Set.Icc 0 1 ∧ Valid U p ∧ total U f p = m := by
  simp only [admissible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1,fun i hi => ⟨h.1.1.1 i,h.1.2 i hi⟩,h.2⟩,
    fun h => ⟨⟨h.1,fun i hi => (h.2.1 i hi).2⟩,h.2.2⟩⟩

theorem total_cont [Fintype d] (U : Finset ι) (f : ι → Act → V d) : Continuous (total U f) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro o _
  exact ((show Continuous (fun p : Plan ι => p i o) by fun_prop)).smul continuous_const

theorem admissible_compact [Fintype d] (U : Finset ι) (f : ι → Act → V d) (m : V d) :
    IsCompact (admissible U f m) := by
  have hc : IsClosed (⋂ i ∈ U, {p : Plan ι | ∑ o, p i o = 1}) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
      (continuous_finsetSum _ fun o _ => (show Continuous (fun p : Plan ι => p i o) by fun_prop))
      continuous_const
  exact (isCompact_Icc.inter_right hc).inter_right (isClosed_eq (total_cont U f) continuous_const)

theorem score_cont (U : Finset ι) (A : Form ι) (r : ℝ) : Continuous (score U A r) := by
  unfold score value value2 wtSq
  fun_prop

theorem restrict_score (A : Form ι) (r : ℝ) {p : Plan ι} (hp : Valid U p)
    (he : total U f p = m) :
    ∃ q ∈ admissible U f m, score U A r q = score U A r p := by
  let q : Plan ι := fun i => if i ∈ U then p i else 0
  have hq (i : ι) (hi : i ∈ U) : q i = p i := ite_eq_left hi
  refine ⟨q,admissible_iff.mpr ⟨?_,fun i hi => by rw [hq i hi];exact hp i hi,?_⟩,?_⟩
  · constructor
    · intro i o
      change 0 ≤ q i o
      by_cases hi : i ∈ U
      · rw [hq i hi]; exact (hp i hi).1 _
      · simp [q,hi]
    · intro i o
      change q i o ≤ 1
      by_cases hi : i ∈ U
      · rw [hq i hi]; exact (hp i hi).cap _
      · simp [q,hi]
  · rw [←he,total,total]
    exact sum_congr rfl fun i hi => by rw [hq i hi]
  · have hv : value U A q = value U A p := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun o _ =>
        sum_congr rfl fun j hj => ?_
      rw [hq i hi,hq j hj]
    have hw : wtSq U q = wtSq U p := sum_congr rfl fun i hi => by rw [hq i hi]
    rw [score,score,hv,hw]

theorem optimizer [Fintype d] (A : Form ι) (r : ℝ) {p : Plan ι} (hp : Valid U p)
    (he : total U f p = m) :
    ∃ q : Plan ι, Valid U q ∧ total U f q = m ∧
      ∀ w, Valid U w → total U f w = m → score U A r w ≤ score U A r q := by
  obtain ⟨p',hp',_⟩ := restrict_score A r hp he
  obtain ⟨q,hq,hmax⟩ := (admissible_compact U f m).exists_isMaxOn ⟨p',hp'⟩
    (score_cont U A r).continuousOn
  obtain ⟨_,hq₁,hq₂⟩ := admissible_iff.mp hq
  refine ⟨q,hq₁,hq₂,?_⟩
  intro w hw hw'
  obtain ⟨v,hv,hv'⟩ := restrict_score A r hw hw'
  rw [←hv']
  exact hmax hv

theorem valid_near {p v : Plan ι} (hp : Valid U p)
    (hz : ∀ i ∈ U, ∀ o, p i o = 0 → v i o = 0)
    (hs : ∀ i ∈ U, ∑ o, v i o = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Valid U (p+t • v) := by
  apply (eventually_all_finset U).mpr
  intro i hi
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ o, 0 ≤ p i o + t*v i o := by
    apply eventually_all.mpr
    intro o
    rcases (hp i hi).1 o |>.eq_or_lt with h|h
    · exact Eventually.of_forall fun _ => by rw [hz i hi o h.symm,mul_zero,add_zero,←h]
    · have hc : Continuous (fun t : ℝ => p i o + t*v i o) := by fun_prop
      exact hc.continuousAt.eventually (le_mem_nhds (show 0 < p i o + 0*v i o by simpa using h))
  filter_upwards [he] with t ht
  refine ⟨ht,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,hs i hi,
    (hp i hi).2,mul_zero,add_zero]

end MBR.Rounding
end
