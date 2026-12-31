import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCut
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutEstimates
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingPairing

namespace TothOCW.GoodTraj
noncomputable section
open Finset Matrix
open scoped Classical Matrix

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q : ℝ}
  (γ : GoodTraj d L N j hL hd hN x y M K)
private lemma cutLayer_inj {d N : ℕ} (s : Fin (numLayers d N)) {a b : ℕ}
    (ha : a < numLayers d N) (hb : b < numLayers d N) (h : cycLayer s a = cycLayer s b) : a = b := by
  have hval := congrArg Fin.val h
  simp only [cycLayer] at hval
  have hs := s.isLt
  have hma : (s.val + a) % numLayers d N =
      if s.val + a < numLayers d N then s.val + a else s.val + a - numLayers d N := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s.val + a = numLayers d N + (s.val + a - numLayers d N) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmb : (s.val + b) % numLayers d N =
      if s.val + b < numLayers d N then s.val + b else s.val + b - numLayers d N := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s.val + b = numLayers d N + (s.val + b - numLayers d N) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hma, hmb] at hval
  split_ifs at hval <;> omega

lemma cut_exit_forward (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (u : Tor d L) {A : ℝ} (hA : 0 ≤ A)
    (s : Fin (numLayers d N)) {k : ℕ} (hk : k ≤ numLayers d N) :
    γ.remExp β q (fun ω => ∑ v, (γ.cutMat β q P ω s k v u -
      γ.cutBox β q P ω (liftT 0 u) A s k v u)) ≤
      (2 : ℝ) ^ K * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K : ℝ) - A) :=
  γ.cut_exit_bound hβ hq0 hq1 P u hA (cycLayer s) hk
    (fun _ hi _ hj => cutLayer_inj s (hi.trans_le hk) (hj.trans_le hk)) _
    (fun ω v => (γ.cut_estimates hβ hq0 hq1 P ω (liftT 0 u) A s k v u).2.2.2.2)

lemma cut_exit_reverse (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (u : Tor d L) {A : ℝ} (hA : 0 ≤ A)
    (s : Fin (numLayers d N)) {k : ℕ} (hk : k ≤ numLayers d N) :
    γ.remExp β q (fun ω => ∑ v, (γ.cutMat β q P ω s k u v -
      γ.cutBox β q P ω (liftT 0 u) A s k u v)) ≤
      (2 : ℝ) ^ K * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K : ℝ) - A) := by
  refine γ.cut_exit_bound hβ hq0 hq1 P u hA (fun i => cycLayer s (k-1-i)) hk ?_ _ ?_
  · intro a ha b hb he
    have := cutLayer_inj s (a := k-1-a) (b := k-1-b) (by omega) (by omega) he
    omega
  intro ω v
  rw [γ.remSegMatSeq_rev_eq_transpose,γ.remSegBoxSeq_rev_eq_transpose]
  exact (γ.cut_estimates hβ hq0 hq1 P ω (liftT 0 u) A s k u v).2.2.2.2

lemma cut_free {s : Fin (numLayers d N)} {F : Finset (Tor d L)}
    (hF : Disjoint F (γ.occAt s)) (ω : SwCfg d L N hd) {u : Tor d L} (hu : u ∈ F) :
    u ∉ γ.cutObstacles (γ.remPinP true s F) ω s := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp hF hu h
  · have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2 0
    exact hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))

lemma cut_blocked_sub (s t : Fin (numLayers d N)) (F : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    remBlockedAtLayer hL hd hN (Equiv.swap x y) (γ.remPinP true s F) t ω ⊆ γ.remBlockedEAt t ω := by
  intro v hv
  have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i h => hw i (Finset.mem_union_left _ h)⟩⟩


lemma cut_direct (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {F : Finset (Tor d L)} {b : ℝ} (hs : sparseT b F)
    (s : Fin (numLayers d N)) {A : ℝ} (hA : 0 ≤ A)
    (G : SwCfg d L N hd → Tor d L → Prop) {bad c : ℝ} (hc : 0 ≤ c)
    (hbad : ∀ u ∈ F, γ.remProb β q (fun ω => ¬ G ω u) ≤ bad)
    (hpeak : ∀ ω, γ.isRemCfg ω → ∀ u ∈ F, G ω u → ∀ v,
      γ.cutBox β q (γ.remPinP true s F) ω (liftT 0 u) A s (numLayers d N) v u ≤ c) :
    γ.remExp β q (fun ω => ipT (γ.remU true β q s F ω *ᵥ etaT F) (etaT F)) ≤
      (F.card : ℝ) * ((2 : ℝ) ^ K * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K : ℝ) - A) +
        bad + b * (1 + A) ^ ((1 : ℝ) / 100) * c) := by
  let P := γ.remPinP true s F
  let C := fun ω => γ.cutMat β q P ω s (numLayers d N)
  let B := fun ω (u : Tor d L) => γ.cutBox β q P ω (liftT 0 u) A s (numLayers d N)
  let a := b * (1+A)^((1:ℝ)/100) * c
  have ha : 0 ≤ a := mul_nonneg ((Nat.cast_nonneg _).trans (hs 0 A hA)) hc
  have heq (ω : SwCfg d L N hd) :
      ipT (γ.remU true β q s F ω *ᵥ etaT F) (etaT F) = ∑ u ∈ F, ∑ v ∈ F, C ω v u := by
    rw [← γ.cutMat_full,Finset.sum_comm (s := F) (t := F)]
    simp [ipT, Matrix.mulVec, dotProduct, etaT, C,P, ← Finset.sum_filter]
  simp_rw [heq]
  have hsum : γ.remExp β q (fun ω => ∑ u ∈ F, ∑ v ∈ F, C ω v u) =
      ∑ u ∈ F, γ.remExp β q (fun ω => ∑ v ∈ F, C ω v u) := by
    unfold remExp
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u hu
  have hcut := γ.cut_exit_forward hβ hq0 hq1 P u hA s (le_refl (numLayers d N))
  have hprob := hbad u hu
  rw [← γ.remExp_indicator_eq_remProb] at hprob
  have hconst : γ.remExp β q (fun _ => a) = a := by
    unfold remExp
    rw [← Finset.sum_mul,γ.sum_remMass_eq_one,one_mul]
  refine le_trans (b := γ.remExp β q (fun ω =>
      (∑ v, (C ω v u - B ω u v u)) + (if ¬ G ω u then (1 : ℝ) else 0) + a)) ?_ ?_
  · apply γ.remExp_mono hβ hq0 hq1
    intro ω hω
    have hn := γ.cut_estimates hβ hq0 hq1 P ω (liftT 0 u) A s (numLayers d N)
    have hx : ∑ v ∈ F, (C ω v u - B ω u v u) ≤ ∑ v, (C ω v u - B ω u v u) :=
      Finset.sum_le_univ_sum_of_nonneg (fun v => sub_nonneg.mpr (hn v u).2.1)
    have hy : (∑ v ∈ F, B ω u v u) ≤ (if ¬ G ω u then (1 : ℝ) else 0) + a := by
      by_cases hG : G ω u
      · simp only [hG,not_true_eq_false,ite_false,zero_add]
        rw [← Finset.sum_subset (Finset.filter_subset (fun v => rhoT v u ≤ A) F) (by
          intro v hv hv'
          by_contra hne
          have hi := (γ.cutBox_inside (numLayers_pos hd hN) hne).1
          exact hv' (Finset.mem_filter.mpr ⟨hv, by simpa [boxT,redT_liftT] using hi⟩))]
        refine (Finset.sum_le_sum (fun v _ => hpeak ω hω u hu hG v)).trans ?_
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hs u A hA) hc
      · rw [if_pos hG]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun v => (hn v u).1)).trans
          (((γ.cutBox_substoch hβ hq0 hq1 P ω (liftT 0 u) A s (numLayers d N)).2.2 u).trans
            (by linarith))
    rw [Finset.sum_sub_distrib] at hx
    linarith only [hx,hy]
  · rw [γ.remExp_add,γ.remExp_add,hconst]
    gcongr
end
end TothOCW.GoodTraj
