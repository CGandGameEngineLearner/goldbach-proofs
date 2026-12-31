import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RKernel
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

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

variable {σ : Perm (X d l)} {T : Fin k → X d l} {s n : ℕ}
  {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I ε L η β : ℝ}

def residue (p m r : ℕ) (L : ℝ) :=
  L * ((2*(m:ℝ)+12) * Real.sqrt (2 / p) + 2*(1 / p)) + 2*((r:ℝ)^2 / p)

lemma residue_nn (p m r : ℕ) (hL : 0 ≤ L) : 0 ≤ residue p m r L := by
  unfold residue; positivity

def CoarseBound (root : Fin r → X d l) (s m : ℕ) (F : Perm (X d l) → ℝ)
    (ε L η : ℝ) : Prop :=
  ∀ {p : ℕ} (α : Perm (X d l)) {S : Fin p → X d l} (hS : Function.Injective S),
    |unifK p (fun ρ => F (α * liftPerm S hS ρ))| ≤
      loss m ε L η α S hS + 2 * Sign (¬Safe root s α S)

lemma coarse_exists (hR : REst m η f I) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (ha : Function.Injective a) (hb : Function.Injective b) (τ : Perm (Fin m))
    (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {d l r' : ℕ} {x : Fin r → X d l},
      Function.Injective x → CoarseBound x r' m (err x r' a b τ f I) ε L η := by
  obtain ⟨B,hB,h⟩ := hR ε he
  refine ⟨B,hB,?_⟩
  intro d l s x hx p α S hS
  have hl : 0 ≤ loss m ε B η α S hS := loss_nn he.le hB _ _ _
  by_cases hs : Safe x s α S
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (sign_nn _))
    by_cases hev : event x s a b α
    · exact h hx ha hb hS hs hev τ
    simp only [err,safe_event hS hs,hev,↓reduceIte,unifK_const,abs_zero]
    exact hl
  rw [sign_yes hs,mul_one]
  apply le_add_of_nonneg_of_le hl
  refine unif_le_two _ fun π => ?_
  simpa only [obs,one_mul] using obs_le (root:=x) (s:=s) (a:=a) (b:=b) (τ:=τ)
    (g:=fun _ => 1) hf hI (fun _ => by norm_num) (α * liftPerm S hS π)

lemma loss_mean (hp : 1 ≤ p) (hL : 0 ≤ L) (σ : Perm (X d l))
    (hT : Function.Injective T) (ι : Fin p ↪ Fin k) :
    unifK k (fun π => loss m ε L η (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective)) ≤
      loss m ε L η σ T hT + L * ((2*(m:ℝ)+12) * Real.sqrt (2 / p) + 2*(1 / p)) := by
  have hsize := mean_size hp σ hT ι
  have hl := mean_lost hp σ hT ι
  have hu := unifK_mono fun π => uncut_lost σ hT ι π
  have hm := unifK_mono fun π => mass_abs_le σ hT ι π η
  rw [unifK_add,unifK_const] at hu hm
  unfold loss
  simp only [unifK_add,unifK_const,unifK_smul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsize (by positivity))
      (hu.trans (add_le_add le_rfl hl))) (hm.trans (add_le_add le_rfl hl))) hL)).trans ?_
  exact le_of_eq (by ring)

lemma coarse_mean {F : Perm (X d l) → ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hB : CoarseBound root s m F ε L η)
    (hT : Function.Injective T) (h : Safe root s σ T) (ι : Fin p ↪ Fin k) :
    unifK k (fun π => |rpool ι (fun q => F (σ * liftPerm T hT q)) π|) ≤
      loss m ε L η σ T hT + residue p m r L := by
  simp_rw [rpool_lift]
  refine (unifK_mono (fun π => hB (σ * liftPerm T hT π) (hT.comp ι.injective))).trans ?_
  rw [unifK_add,unifK_smul]
  refine (add_le_add (loss_mean hp hL σ hT ι)
    (mul_le_mul_of_nonneg_left (mean_separation_fail hp hT h ι) (by norm_num))).trans ?_
  exact (add_assoc _ _ _).le

lemma r_cost_ok (hL : 0 ≤ L) (σ : Perm (X d l)) (hT : Function.Injective T) :
    loss m ε L η σ T hT ≤ cost root s n m ε L η β σ T hT := by
  unfold cost loss
  refine le_add_of_le_of_nonneg ?_ ?_
  · have hh := mul_le_mul_of_nonneg_left (abs_sub_le (cutMass σ T hT) (eta_L d l β) η) hL
    linarith only [hh]
  exact mul_nonneg (by norm_num) (add_nonneg (pin_nn _ _ _) (add_nonneg
    (med_nn _ _ _ _) (by unfold scale size maxUncut; positivity)))

lemma r_separation_fail {T : Fin (k_param d l) → X d l}
    (he : 0 ≤ ε) (hL : 0 ≤ L) (hs : s ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n)
    (hT : Function.Injective T) (h : ¬Safe root s σ T) :
    2 ≤ cost root s n m ε L η β σ T hT := by
  unfold cost
  apply le_add_of_nonneg_of_le (add_nonneg (loss_nn he hL _ _ _) (by positivity))
  apply le_mul_of_one_le_right (by norm_num)
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨i,t,ht,hit⟩ := h
    exact le_add_of_le_of_nonneg (pin_one i (ht.trans hs) hit) (add_nonneg
      (med_nn _ _ _ _) (by unfold scale size maxUncut; positivity))
  push Not at h
  obtain ⟨i,hi,hmiss⟩ := h
  exact le_add_of_nonneg_of_le (pin_nn _ _ _) (tail_large hT (scale_pos d l) hn i hi hmiss)

lemma r_point {F : Perm (X d l) → ℝ} {T : Fin (k_param d l) → X d l}
    (hp : 1 ≤ p) (hk : p ≤ k_param d l) (he : 0 ≤ ε) (hL : 0 ≤ L)
    (hB : CoarseBound root s m F ε L η) (hF : ∀ σ, |F σ| ≤ 2) (hs : s ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n)
    (σ : Perm (X d l)) (hT : Function.Injective T) :
    unifK (k_param d l) (fun π => H_m (k_param d l) p
      (fun q => F (σ * liftPerm T hT q)) π ^ 2) ≤
      2 * (cost root s n m ε L η β σ T hT + residue p m r L) := by
  refine H_square_le hk _ (fun _ => hF _) ?_
  intro ι
  by_cases h : Safe root s σ T
  · exact (coarse_mean hp hL hB hT h ι).trans (add_le_add (r_cost_ok hL σ hT) le_rfl)
  refine le_trans ?_ (le_add_of_le_of_nonneg (r_separation_fail he hL hs hn hT h)
    (residue_nn p m r hL))
  refine (unifK_mono (g:=fun _ => 2) ?_).trans (unifK_const _ _).le
  exact fun _ => unif_le_two _ (fun _ => hF _)

end
end Mask847
