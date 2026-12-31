import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkTesting
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r k m : ℕ} {β η ε L I : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def scale (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (k:ℝ))

lemma scale_pos (d l : ℕ) : 0 < scale (k_param d l) := by
  have hk := k_param_ge_16 d l
  unfold scale
  have hp : 0 < k_param d l := by omega
  positivity

def size (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :=
  Real.sqrt (∑ j, (segWeight σ T hT j)^2)

def loss (m : ℕ) (ε L η : ℝ) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) :=
  2*ε + L * ((2*(m:ℝ)+12) * size σ T hT + maxUncut σ T + |cutMass σ T hT - η|)

lemma loss_nn (he : 0 ≤ ε) (hL : 0 ≤ L) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) : 0 ≤ loss m ε L η σ T hT := by
  unfold loss size maxUncut
  positivity

def Recomb (d l : ℕ) (root : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r)
    (τ : Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I ε L η : ℝ) : Prop :=
  ∀ {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l} (hT : Function.Injective T),
    Safe root s σ T → event root s a b σ →
    |unifK (k_param d l) (fun π => err root s a b τ f I (σ * liftPerm T hT π))| ≤
      loss m ε L η σ T hT

lemma safe_obs {s : ℕ} (he : 0 ≤ ε) (hL : 0 ≤ L) (hg : ∀ j, |g j| ≤ 1)
    (H : Recomb d l root s a b τ f I ε L η)
    {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l} (hT : Function.Injective T)
    (h : Safe root s σ T) :
    |unifK (k_param d l) (fun π => obs root s a b τ f I g (σ * liftPerm T hT π))| ≤
      loss m ε L η σ T hT := by
  unfold obs
  simp only [safe_J hT h, unifK_smul, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans
  by_cases hh : event root s a b σ
  · exact H hT h hh
  · simp only [err, safe_event hT h, hh, ↓reduceIte, unifK_const, abs_zero]
    exact loss_nn he hL _ _ _

lemma tail_large {s n : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (hk : 0 < scale k)
    (hn : ⌊(V d l:ℝ) / scale k⌋₊ ≤ n) (i : Fin r) (hi : s < gap root σ i)
    (h : ∀ t : ℕ, t < gap root σ i → d0 σ (root i) t ∉ Set.range T) :
    1 ≤ med root s n σ + scale k * (maxUncut σ T + size σ T hT) := by
  by_cases ht : gap root σ i ≤ n
  · exact le_add_of_le_of_nonneg (med_one i hi ht) (by unfold maxUncut size; positivity)
  apply le_add_of_nonneg_of_le (med_nn _ _ _ _)
  have hh := Nat.lt_of_floor_lt (lt_of_le_of_lt hn (lt_of_not_ge ht))
  have hb : (V d l:ℝ) ≤ (gap root σ i:ℝ) * scale k := ((div_lt_iff₀ hk).mp hh).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_no_cut σ T hT i h) hk.le)
  rw [← mul_div_assoc, le_div_iff₀ (volP d l), one_mul, mul_comm]
  exact hb

def recon (β : ℝ) (F : Perm (X d l) → ℝ) : ℝ :=
  boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
    unifK (k_param d l) (fun π => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π))))

lemma recon_eq (β : ℝ) (F : Perm (X d l) → ℝ) :
    recon β F = boxCutAvg d l (r_param d l) (k_param d l) (fun z t => unifK (k_param d l) (fun π =>
      avg d l β (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)))) := by
  unfold recon unifK
  simp only [avg_mul_const, avg_sum]

lemma reconnect {M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (F : Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 2) :
    |avg d l β F| ≤ 6 / Real.sqrt (k_param d l:ℝ) + |recon β F| := by
  have ht : |recon β (fun σ => 2⁻¹ * F σ) - avg d l β (fun σ => 2⁻¹ * F σ)| ≤
      3 / Real.sqrt (k_param d l:ℝ) := by
    rw [recon_eq]
    exact sp.hQ25 (fun σ => 2⁻¹ * F σ) fun σ => by
      rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]; linarith [hF σ]
  have he : recon β (fun σ => 2⁻¹ * F σ) = 2⁻¹ * recon β F := by
    unfold recon
    simp only [unifK_smul, avg_mul_const, boxCutAvg_smul]
  rw [he, avg_mul_const, ← mul_sub, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
    div_eq_mul_inv] at ht
  have hh := abs_abs_sub_abs_le (recon β F) (avg d l β F)
  rw [div_eq_mul_inv]
  linarith only [ht, (abs_le.mp hh).1]

end
end Mark783
