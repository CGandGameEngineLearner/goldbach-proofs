import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Mesh

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, EdgePublic.TothBrownianWindowIntensity
   at 3ce03507647e. We use a single bounded path mark in place of
   the sum over seams, and allow measurable tests via finite meshes. -/
namespace LoopMix

open Filter MeasureTheory LoopObs TothHeatBridge
open scoped Classical Real Topology
noncomputable section

variable {d k : ℕ} {D : Set (Y d)} {F : ℕ → Path d → ℝ}

def mean (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (P : ProbabilityMeasure (Path d)) (x : Y d) : ℝ :=
  ∫ p, obs D F k (ty x p) ∂(P : Measure _)

lemma bounded (D : Set (Y d)) (hf : ∀ p, |F k p| ≤ 1)
    (P : ProbabilityMeasure (Path d)) (x : Y d) : |mean D F k P x| ≤ 1 := by
  have h : ∀ᵐ p ∂(P : Measure _), ‖obs D F k (ty x p)‖ ≤ 1 :=
    Eventually.of_forall fun p => by simpa using abs_obs_le_one D F k hf (ty x p)
  simpa [mean] using norm_integral_le_of_norm_le_const h

lemma obs_at (hm : MeasurableSet D) (hf : Measurable (F k)) (x : Y d) :
    Measurable (fun p => obs D F k (ty x p)) := by
  have ht : Continuous (fun p : Path d => ty x p) := by
    exact continuous_pi fun q => continuous_const.add (continuous_apply q)
  have ho := (measurable_obs D F k hm hf).comp ht.measurable
  exact ho

def sample (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (b : ℝ) (P : ProbabilityMeasure (Path d)) : ℝ :=
  (Real.sqrt b)^(-(d:ℝ)) * ∑' z : HeatSpace.X d,
    if HeatSpace.shrink b z ∈ D then mean D F k P (HeatSpace.shrink b z) else 0

lemma sample_limit (hk : 0 < k) (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hc : Good (k:=k) (F k))
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {P : ProbabilityMeasure (Path d)} {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hP : Tendsto Pn atTop (𝓝 P)) (ht : Suited Pn) :
    Tendsto (fun n => sample D F k (b n) (Pn n))
      atTop (𝓝 (∫ x in D, mean D F k P x)) := by
  exact HeatSpace.integral_sample_limit hm hD hfr hb (fun n => bounded D hc.2.1 (Pn n))
    (ae_tendsto_obs D F k hk hm hfr hc P Pn hP ht)

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ} {b : ℝ}

def jumpAt (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ)
    (t : ℝ) (i : Fin d) : ℤ := z i + (N (i,true) t ξ:ℤ) - N (i,false) t ξ

omit [MeasurableSpace Ξ] in
lemma translate (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ) (t : ℝ) :
    jumpAt N z ξ t = z + disp N ξ t := by
  ext i
  simp only [jumpAt, Pi.add_apply, disp, add_sub_assoc]

omit [MeasurableSpace Ξ] in
lemma shift_path (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ) (b : ℝ) :
    (fun q : ℚ => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) =
      ty (HeatSpace.shrink b z) (path N b ξ) := by
  ext q i
  simp only [translate, HeatSpace.shrink, Pi.add_apply, ty, path, Int.cast_add, add_div]

def lattice (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (b : ℝ)
    (ν : Measure Ξ) (N : Dir d → ℝ → Ξ → ℕ) : ℝ :=
  ∑' z : HeatSpace.X d, if HeatSpace.shrink b z ∈ D then ∫ ξ,
    if jumpAt N z ξ (k*b) = z then obs D F k
      (fun q => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) else 0 ∂ν else 0

lemma row_identity (hm : MeasurableSet D) (hc : Good (k:=k) (F k))
    (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hlaw : JointLaw ν N) (z : HeatSpace.X d) :
    (∫ ξ, if jumpAt N z ξ (k*b) = z then obs D F k
      (fun q => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) else 0 ∂ν) =
      ν.real {ξ | disp N ξ (k*b) = 0} * mean D F k (law ν N b k) (HeatSpace.shrink b z) := by
  have hp : ν.real {ξ | disp N ξ (k*b) = 0} ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨return_ne_zero hk hb h0 hlaw, measure_ne_top _ _⟩
  have he (ξ : Ξ) : jumpAt N z ξ (k*b) = z ↔ disp N ξ (k*b) = 0 := by
    rw [translate, add_eq_left]
  rw [mean, law_integral hk hb hN h0 hlaw (obs_at hm hc.1 (HeatSpace.shrink b z)),
    mul_div_cancel₀ _ hp]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [he, shift_path]
  exact congrArg (fun y : ℝ => if disp N ξ (k*b) = 0 then y else 0)
    (obs_ty_clamped D F k hc.2.2.2 _ _).symm

lemma lattice_eq (hm : MeasurableSet D) (hc : Good (k:=k) (F k))
    (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hlaw : JointLaw ν N) :
    lattice D F k b ν N =
      ((Real.sqrt b)^d * TothHeatLine.q (k*b) 0 ^ d) *
        sample D F k b (law ν N b k) := by
  have he := return_prob hk hb hN h0 hmono hlaw
  rw [lattice, sample, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← mul_assoc, mul_right_comm _ (TothHeatLine.q (k*b) 0 ^ d),
    mul_inv_cancel₀ (by positivity), one_mul, ← he, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hx : HeatSpace.shrink b z ∈ D
  · rw [ite_eq_left hx, ite_eq_left hx, row_identity hm hc hk hb hN h0 hlaw]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
  {B : W → Paths d}

lemma mean_limit (hm : MeasurableSet D) (hc : Good (k:=k) (F k)) (_hk : 0 < k)
    (hB : ∀ q, Measurable (fun w => B w q)) (x : Y d) :
    mean D F k (limitLaw κ B k) x = ∫ w, obs D F k (ty x (B w)) ∂κ := by
  rw [mean, limitLaw_integral hB (obs_at hm hc.1 x)]
  exact integral_congr_ae (Eventually.of_forall fun w => obs_ty_clamped D F k hc.2.2.2 x (B w))

def window (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (κ : Measure W) (B : W → Paths d) : ℝ :=
  (∫ x in D, ∫ w, obs D F k (ty x (B w)) ∂κ)/(4*π*k)^((d:ℝ)/2)

variable {β : ℕ → ℝ} {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)]

lemma lattice_limit (hm : MeasurableSet D) (hk : 0 < k)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hc : Good (k:=k) (F k))
    (hB : ∀ q, Measurable (fun w => B w q))
    (hchar : ∀ (m : ℕ) (t : Fin m → ℚ) (u : Fin m → Y d),
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (B w) ∂κ) = (gaussian k t u:ℂ))
    (hb : Tendsto β atTop atTop)
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    (N : ∀ i, Dir d → ℝ → Z i → ℕ)
    (hN : ∀ i j t, Measurable (N i j t))
    (h0 : ∀ i j ξ, N i j 0 ξ = 0)
    (hmono : ∀ i j ξ, Monotone (fun s => N i j s ξ))
    (hlaw : ∀ i, JointLaw (ν i) (N i))
    (ht : ∀ m, 0 < m → Suited (fun i => law (ν i) (N i) (β i) m)) :
    Tendsto (fun i => lattice D F k (β i) (ν i) (N i)) atTop (𝓝 (window D F k κ B)) := by
  have hP := law_limit hk hB hchar hb ν N hN h0 hmono hlaw
  have h := ((prob_limit d hk).comp hb).mul (sample_limit hk hm hD hfr hc hb hP (ht _ hk))
  rw [show window D F k κ B =
      (1 / (4*π*k)^((d:ℝ)/2)) * ∫ x in D, mean D F k (limitLaw κ B k) x by
        simp only [window, mean_limit hm hc hk hB, div_eq_inv_mul, mul_one]]
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  exact (lattice_eq hm hc hk hi (hN i) (h0 i) (hmono i) (hlaw i)).symm

theorem window_limit (hd : 3 ≤ d) (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hF : ∀ k, Good (k:=k) (F k))
    (G : ℕ → W → Paths d) (hB : ∀ k q, Measurable (fun w => G k w q))
    (hchar : ∀ (k m : ℕ) (t : Fin m → ℚ) (u : Fin m → Y d), 0 < k →
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (G k w) ∂κ) = (gaussian k t u:ℂ))
    (hb : Tendsto β atTop atTop)
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    (N : ∀ i, Dir d → ℝ → Z i → ℕ)
    (hN : ∀ i j t, Measurable (N i j t))
    (h0 : ∀ i j ξ, N i j 0 ξ = 0)
    (hmono : ∀ i j ξ, Monotone (fun s => N i j s ξ))
    (hlaw : ∀ i, JointLaw (ν i) (N i))
    (ht : ∀ m, 0 < m → Suited (fun i => law (ν i) (N i) (β i) m)) :
    Tendsto (fun i => ∑' j : ℕ, lattice D F (j+1) (β i) (ν i) (N i)) atTop
      (𝓝 (∑' j : ℕ, window D F (j+1) κ (G (j+1)))) := by
  obtain ⟨C, hC, hsum⟩ := HeatSpace.integral_sample_bound hD
  have hS : Summable (fun j : ℕ => (((j+1:ℕ):ℝ)^(-(d:ℝ)/2)) * C) := by
    apply Summable.mul_right
    apply (summable_nat_add_iff 1 (f := fun k : ℕ => (k:ℝ)^(-(d:ℝ)/2))).mpr
    exact Real.summable_nat_rpow.mpr (by
      have : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  refine tendsto_tsum_of_dominated_convergence hS (fun j => ?_) ?_
  · exact lattice_limit hm (Nat.succ_pos _) hD hfr (hF _) (hB _)
      (fun m t u => hchar _ m t u (Nat.succ_pos _)) hb ν N hN h0 hmono hlaw ht
  · filter_upwards [hb.eventually (eventually_ge_atTop 1)] with i hi j
    have hk := Nat.succ_pos j
    have hi' : 0 < β i := lt_of_lt_of_le zero_lt_one hi
    rw [Real.norm_eq_abs, lattice_eq hm (hF _) hk hi' (hN i) (h0 i) (hmono i) (hlaw i),
      abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (pow_nonneg (TothHeatLine.q_nonneg (by positivity) _) _))]
    exact mul_le_mul (prob_bound d hk hi)
      (hsum _ hi _ (bounded D (hF _).2.1 _)) (abs_nonneg _) (by positivity)

end
end LoopMix
