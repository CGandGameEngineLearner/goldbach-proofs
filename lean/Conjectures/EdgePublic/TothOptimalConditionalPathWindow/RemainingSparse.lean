import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingAvoidance
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows

namespace TothOCW.GoodTraj

noncomputable section
open scoped Classical
open Finset

variable {d L N j M K : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
  {x y : Tor d L}

def RemSparse (γ : GoodTraj d L N j hL hd hN x y M K) (β q p b : ℝ) : Prop :=
  ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)), F.Nonempty → sparseT b F →
    γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s ω) ≤ p ^ F.card

lemma remTest_valid (γ : GoodTraj d L N j hL hd hN x y M K) (β q : ℝ)
    (s : Fin (numLayers d N)) (F : Finset (Tor d L))
    (h : 0 < γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s ω)) :
    Disjoint (testPins s F) γ.step1BasePins ∧ Disjoint F (γ.occAt s) := by
  have hex : ∃ ω, γ.isRemCfg ω ∧ F ⊆ γ.remBlockedEAt s ω := by
    by_contra! hnone
    have hz : γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s ω) = 0 := by
      unfold remProb
      apply Finset.sum_eq_zero
      intro ω _
      by_cases hc : γ.isRemCfg ω
      · simp [hnone ω hc]
      · simp [remMass,hc]
    exact h.ne' hz
  obtain ⟨ω,hω,hsub⟩ := hex
  refine ⟨Finset.disjoint_left.mpr ?_,Disjoint.mono_left hsub
    (γ.remBlockedAtLayer_disjoint_occAt (P := γ.step1BasePins) (Finset.subset_union_left) hω s)⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hz)).2).2 0

lemma remSparse_continuation (γ : GoodTraj d L N j hL hd hN x y M K)
    {β p q₀ b : ℝ} (hβ : 0 < β) (hp : 0 < p) (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1)
    (hstep : ∀ q, q₀ ≤ q → q < 1 → γ.RemSparse β q p b →
      ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)), F.Nonempty → sparseT b F →
        Disjoint (testPins s F) γ.step1BasePins → Disjoint F (γ.occAt s) →
        γ.remReturnRateStep1 β q s F ≤ p/2) :
    γ.RemSparse β q₀ p b := by
  let I := Set.Icc q₀ (1 : ℝ)
  let S : Set I := {q | γ.RemSparse β q.val p b}
  let J := {i : Fin (numLayers d N) × Finset (Tor d L) // i.2.Nonempty ∧ sparseT b i.2}
  let P := fun (i : J) (q : I) => γ.remProb β q.val (fun ω => i.val.2 ⊆ γ.remBlockedEAt i.val.1 ω)
  have hcont (i : J) : Continuous (P i) :=
    (γ.remProb_blocked_continuous β i.val.1 i.val.2).comp continuous_subtype_val
  have htop : γ.RemSparse β 1 p b := by
    intro s F hn _
    rw [γ.remProb_blocked_at_one β s hn]
    exact pow_nonneg hp.le _
  have hcl : IsClosed S := by
    have heq : S = {q | ∀ i : J, P i q ≤ p ^ i.val.2.card} := by
      ext q
      exact ⟨fun h i => h i.val.1 i.val.2 i.property.1 i.property.2,
        fun h s F hn hs => h ⟨(s,F),hn,hs⟩⟩
    rw [heq,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have hop : IsOpen S := by
    have heq : S = {q | ∀ i : J, P i q < p ^ i.val.2.card} := by
      ext q
      refine ⟨?_,fun h s F hn hs => (h ⟨(s,F),hn,hs⟩).le⟩
      intro hq i
      rcases i with ⟨⟨s,F⟩,hn,hs⟩
      change γ.remProb β q.val (fun ω => F ⊆ γ.remBlockedEAt s ω) < p ^ F.card
      rcases q.property.2.eq_or_lt with h | h
      · rw [h,γ.remProb_blocked_at_one β s hn]
        exact pow_pos hp _
      by_cases hv : 0 < γ.remProb β q.val (fun ω => F ⊆ γ.remBlockedEAt s ω)
      · obtain ⟨h₁,h₂⟩ := γ.remTest_valid β q.val s F hv
        have hpos := hq₀.le.trans q.property.1
        refine (γ.remProb_blocked_le_returnRateStep1_pow hβ hpos h.le s F hn).trans_lt ?_
        have hnn : 0 ≤ γ.remReturnRateStep1 β q.val s F :=
          div_nonneg (Finset.sum_nonneg fun _ _ => γ.remProb_nonneg hβ hpos h.le _) (Nat.cast_nonneg _)
        exact pow_lt_pow_left₀ ((hstep _ q.property.1 h hq s F hn hs h₁ h₂).trans_lt
          (half_lt_self hp)) hnn (Finset.card_pos.mpr hn).ne'
      · exact lt_of_le_of_lt (le_of_not_gt hv) (pow_pos hp _)
    rw [heq,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hcont i) continuous_const
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hs : S = Set.univ := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨⟨1,hq₁,le_rfl⟩,htop⟩
  change (⟨q₀,le_rfl,hq₁⟩ : I) ∈ S
  rw [hs]
  exact Set.mem_univ _

end
end TothOCW.GoodTraj
