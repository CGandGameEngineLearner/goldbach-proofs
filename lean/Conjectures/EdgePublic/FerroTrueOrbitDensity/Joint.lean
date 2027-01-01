import Conjectures.EdgePublic.FerroTrueOrbitDensity.DensityReduction
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinMoment

noncomputable section
namespace FTOD

open Finset Matrix NormedSpace Filter MeasureTheory
open scoped Classical Topology

abbrev Sample (l : ℕ) := Equiv.Perm (X l) × (X l → Bool)

variable {l : ℕ} {β m : ℝ}

def law (l : ℕ) (β : ℝ) (w : Sample l) :=
  if w.2 ∘ w.1 = w.2 then FSM.ww (tau l) (β/2) w.1 / part l β 0 else 0

def meanSpin (B : Finset (X l)) (w : Sample l) : ℝ :=
  (∑ x ∈ B, spinValue (w.2 x)) / B.card

def liveShare (B : Finset (X l)) (k : ℕ) (w : Sample l) : ℝ :=
  (∑ x ∈ B, if Alive w.1 x k then (1:ℝ) else 0) / B.card

def shortSpin (B : Finset (X l)) (k : ℕ) (w : Sample l) : ℝ :=
  (∑ x ∈ B, if Alive w.1 x k then 0 else spinValue (w.2 x)) / B.card

lemma law_nn (hb : 0 < β) (w : Sample l) : 0 ≤ law l β w := by
  unfold law
  split
  · exact div_nonneg (FSM.ww_nonneg _ (by positivity) _) (part_zero l hb).le
  · exact le_rfl

theorem sum_law (l : ℕ) (β : ℝ) (f : Sample l → ℝ) :
    ∑ w, law l β w * f w =
      total l β (fun σ => ∑ u : X l → Bool, if u ∘ σ = u then f (σ,u) else 0) /
        part l β 0 := by
  rw [Fintype.sum_prod_type, total, FSM.tot_eq, Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_mul, Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [law]
  split <;> ring

theorem law_sum (l : ℕ) (hb : 0 < β) : ∑ w, law l β w = 1 := by
  have he (σ : Equiv.Perm (X l)) :
      (∑ u : X l → Bool, if u ∘ σ = u then (1:ℝ) else 0) = weight 0 σ :=
    (weight_zero l σ).symm
  have hu := sum_law l β (fun _ => 1)
  simp only [mul_one, he] at hu
  exact hu.trans (div_self (part_zero l hb).ne')

lemma spinValue_abs (b : Bool) : |spinValue b| = 1/2 := by
  cases b <;> norm_num [spinValue]

lemma meanSpin_bound (B : Finset (X l)) (w : Sample l) : |meanSpin B w| ≤ 1/2 := by
  rcases B.eq_empty_or_nonempty with h|h
  · simp [meanSpin,h]
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast h.card_pos
  rw [meanSpin, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [spinValue_abs, sum_const, nsmul_eq_mul]
  ring

lemma liveShare_nn (B : Finset (X l)) (k : ℕ) (w : Sample l) : 0 ≤ liveShare B k w := by
  unfold liveShare
  exact div_nonneg (sum_nonneg fun x _ => by split <;> norm_num) (by positivity)

lemma spin_split (B : Finset (X l)) (k : ℕ) (w : Sample l) :
    |meanSpin B w| ≤ liveShare B k w / 2 + |shortSpin B k w| := by
  have h := abs_sub_le (meanSpin B w) (shortSpin B k w) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans (add_le_add ?_ le_rfl)
  unfold meanSpin shortSpin liveShare
  rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  rw [Finset.sum_div]
  exact sum_congr rfl fun i _ => by split <;> simp [spinValue_abs]

theorem second_spin (l : ℕ) (β : ℝ) (B : Finset (X l)) :
    3 * (∑ w, law l β w * meanSpin B w ^ 2) =
      trace (spinK B * exp (spinH l β)) / part l β 0 / (B.card : ℝ)^2 := by
  rw [trace_spinK_exp]
  have hs := sum_law l β (fun w => (∑ i ∈ B, spinValue (w.2 i))^2)
  simp only [meanSpin, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  simp only at hs
  rw [hs]
  ring

def BlockLimits (β m p : ℝ) (k q : ℕ) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ∀ j, Finset (X (n j))),
    Tendsto (fun j => ∑ w, law (n j) β w * shortSpin (B j) k w ^ 2) atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun j =>
      ∑ w, law (n j) β w * (if m+δ < |meanSpin (B j) w| then 1 else 0)) atTop (𝓝 0)) ∧
    Tendsto (fun j => ∑ w, law (n j) β w * meanSpin (B j) w ^ (2*q+2)) atTop
      (𝓝 (m^(2*q+2)/(2*(q:ℝ)+3))) ∧
    Tendsto (fun j => ∑ w, law (n j) β w *
      (liveShare (B j) k w * meanSpin (B j) w ^ (2*q))) atTop
      (𝓝 (p * m^(2*q)/(2*(q:ℝ)+1)))

theorem BlockLimits.approx {p : ℝ} {k q : ℕ} (h : BlockLimits β m p k q)
    (hb : 0 < β) : MomentApprox m p q := by
  obtain ⟨n,B,hs,ht,hm,hv⟩ := h
  exact ⟨fun j => Sample (n j), fun _ => inferInstance, fun j => law (n j) β,
    fun j => meanSpin (B j), fun j => liveShare (B j) k, fun j => shortSpin (B j) k,
    fun _ => law_nn hb, fun j => law_sum (n j) hb, fun j => meanSpin_bound (B j),
    fun j => liveShare_nn (B j) k, fun j => spin_split (B j) k, hs,ht,hm,hv⟩

theorem density_of_blocks {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    (build : 0 < m → ∀ k q : ℕ,
      BlockLimits β m (μ {ω | Alive (π ω) 0 k}).toReal k q) : Density μ π m :=
  density_of_moments μ π hb hg hm hc fun h k q => (build h k q).approx hb

end FTOD

end
