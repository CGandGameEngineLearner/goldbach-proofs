import OAI.NumberTheory.DirichletL.Poisson.RadialFourier

namespace GoldbachPoissonFrequencyTail

open OAI OAI.EisensteinSchwartzPoisson OAI.ConcreteTraceCRT
open scoped SchwartzMap

/-- The actual Schwartz Fourier kernel gives uniform decay past the dual cap. -/
theorem lattice_tail_beyond_cap (W : 𝓢(ℝ, ℂ)) (A : ℕ) {a : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ Z L H : ℝ, 1 ≤ Z → Z ^ (-3 : ℝ) ≤ L →
      Z ^ a ≤ L * H →
      (∑' h : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2},
        ‖paperRadialFourier W (L * ‖eisEmbedding h.val‖ ^ 2)‖) ≤ C * Z ^ (6 - a * A) := by
  obtain ⟨s, C, hC, hTail⟩ := paperRadialFourier_lattice_tail A
  let B := C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro Z L H hZ hL hGap
  have hz := zero_lt_one.trans_le hZ
  have hLp : 0 < L := (Real.rpow_pos_of_pos hz _).trans_le hL
  let T := Z ^ a
  have hT : 0 ≤ T := by unfold T; positivity
  let f (h : O) := ‖paperRadialFourier W (L * ‖eisEmbedding h‖ ^ 2)‖
  have hs : Summable f := paperRadialFourier_lattice_summable_norm W L hLp
  let i : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2} → {h : O // T ≤ L * ‖eisEmbedding h‖ ^ 2} :=
    fun h => ⟨h.val, hGap.trans (mul_le_mul_of_nonneg_left h.property hLp.le)⟩
  have hi : Function.Injective i := by
    intro a b hab
    exact Subtype.ext (congrArg (fun h : {h : O // T ≤ L * ‖eisEmbedding h‖ ^ 2} => h.val) hab)
  have hSum : (∑' h : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2}, f h.val) ≤
      ∑' h : {h : O // T ≤ L * ‖eisEmbedding h‖ ^ 2}, f h.val :=
    (hs.subtype _).tsum_le_tsum_of_inj i hi (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (hs.subtype _)
  have hMin : Z ^ (-3 : ℝ) ≤ min 1 L :=
    le_min (by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hZ (by norm_num : (-3 : ℝ) ≤ 0)) hL
  have hPow : (Z ^ (-3 : ℝ)) ^ (2 : ℕ) * T ^ A = Z ^ (-6 + a * A) := by
    unfold T
    rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_mul_natCast hz.le, ← Real.rpow_add hz]
    congr 1
    norm_num
  have hDen : Z ^ (-6 + a * A) ≤ (min 1 L) ^ (2 : ℕ) * (1 + T) ^ A := by
    rw [← hPow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hMin _)
      (pow_le_pow_left₀ hT (by linarith) _) (by positivity) (by positivity)
  calc
    _ ≤ _ := hSum
    _ ≤ B / ((min 1 L) ^ (2 : ℕ) * (1 + T) ^ A) := hTail W L T hLp hT
    _ ≤ B / Z ^ (-6 + a * A) := div_le_div_of_nonneg_left hB (by positivity) hDen
    _ = B * Z ^ (6 - a * A) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hz.le]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- These are the radial argument bounds for the cutoff of the finite sums. -/
theorem argument_threshold {Z L k y : ℝ} (hZ : 1 ≤ Z) (hk : 0 ≤ k) (hy : y ≤ 1)
    (hL : Z ^ (k - 2 * y - 1 / 1000) ≤ L) :
    Z ^ (-3 : ℝ) ≤ L ∧ Z ^ (1 / 1000 : ℝ) ≤ L * Z ^ (2 * y - k + 1 / 500) := by
  have hz := zero_lt_one.trans_le hZ
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hk, hy])).trans hL, ?_⟩
  calc
    _ = Z ^ (k - 2 * y - 1 / 1000) * Z ^ (2 * y - k + 1 / 500) := by
      rw [← Real.rpow_add hz]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (by positivity)

/-- The actual reciprocal product of the two column norms, after a common
column factor and a row divisor, gives the required Fourier cutoff. -/
theorem factored_argument_threshold {Z k y g e w NE NA NB : ℝ}
    (hZ : 1 ≤ Z) (hk : e ≤ k) (hy : y - g ≤ 1) (hw : w ≤ 1 / 100000)
    (hE : 0 < NE) (hE' : NE ≤ Z ^ e)
    (hA : 0 < NA) (hA' : NA ≤ Z ^ (y - g + w))
    (hB : 0 < NB) (hB' : NB ≤ Z ^ (y - g + w)) :
    let L := (Z ^ k / NE) / (NA * NB)
    let H := Z ^ (2 * (y - g) - (k - e) + 1 / 500)
    Z ^ (-3 : ℝ) ≤ L ∧ Z ^ (1 / 1000 : ℝ) ≤ L * H := by
  have hz := zero_lt_one.trans_le hZ
  let p := y - g + w
  have hL : Z ^ (k - e - 2 * (y - g) - 1 / 1000) ≤ (Z ^ k / NE) / (NA * NB) := by
    calc
      _ ≤ Z ^ (k - e - (p + p)) := Real.rpow_le_rpow_of_exponent_le hZ (by dsimp only [p]; linarith only [hw])
      _ = (Z ^ k / Z ^ e) / (Z ^ p * Z ^ p) := by
        rw [← Real.rpow_sub hz, ← Real.rpow_add hz, ← Real.rpow_sub hz]
      _ ≤ (Z ^ k / NE) / (Z ^ p * Z ^ p) := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hE hE') (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hA hB)
        (mul_le_mul hA' hB' hB.le (by positivity))
  exact argument_threshold hZ (sub_nonneg.mpr hk) hy hL

#print axioms lattice_tail_beyond_cap
#print axioms argument_threshold
#print axioms factored_argument_threshold

end GoldbachPoissonFrequencyTail
