-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {J : Type*} {A : K.Sub ι} {Y Z : K.Mod ι} {s t : ℝ}

theorem intervalIntegrable_excess_lead (Y Z : K.Mod ι) (s t : ℝ) : IntervalIntegrable (fun u => exc (lead u Y) (lead u Z)) MeasureTheory.volume s t :=
  (rk_strictMono.monotone.comp ((monotone_lead Y).sup (monotone_lead Z))).intervalIntegrable.sub (intervalIntegrable_rk_lead Z s t)

theorem integral_excess_lead_le (Y Z : K.Mod ι) (h : s ≤ t) (w : Y ≲ Z := by within) : ∫ u in s..t, exc (lead u Y) (lead u Z) ≤ len Y Z := by
  have i (Y : K.Mod ι) := intervalIntegrable_rk_lead Y s t
  refine (intervalIntegral.integral_mono h (intervalIntegrable_excess_lead ..) ((i (Y ⊔ Z)).sub (i Z))
    fun u => sub_le_sub_right (rk_mono (lead_sup_le u Y Z)) _).trans ?_
  rw [intervalIntegral.integral_sub (i _) (i _), ← len_inf_ball_eq_integral _ h, ← len_inf_ball_eq_integral _ h]
  linarith [len_triangle ((Y ⊔ Z) ⊓ ball s) (Z ⊓ ball s) (ball t), len_inf_right (Y ⊔ Z) Z (ball s), len_sup Y Z]

theorem mul_excess_lead_le (Y Z : K.Mod ι) (h : s ≤ t) (w : Y ≲ Z := by within) : (t - s) * exc (lead s Y) (lead t Z) ≤ len Y Z := by
  simpa using (intervalIntegral.integral_mono_on h intervalIntegrable_const (intervalIntegrable_excess_lead ..)
    fun _ m => excess_mono₃ (monotone_lead Y m.1) (monotone_lead Z m.2)).trans (integral_excess_lead_le Y Z h)

theorem len_le_mul_excess (h : 0 ≤ t) (l : twist t Y ≤ Z) (a : Y ⊓ sub A ≤ Z) (w : Y ≲ ball 0 := by within) : len Y Z ≤ t * exc (span Y) A := by
  have e := len_eq_of_le_left (inf_le_left (a := Y) (b := sub A)) (twist t Y)
  have k := len_twist_self (Y ⊓ sub A) h
  simp only [Hom.map_inf, twist_sub, span_sub, len_inf_of_le (inf_le_right (a := Y) (b := sub A))] at k
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [len_mono_right Y (sup_le a l), len_twist_self Y h]

theorem tendsto_len_inf_ball (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : Tendsto (fun s => len (Y ⊓ ball s) Z) atTop (𝓝 0) := by
  obtain ⟨t, h, l⟩ := Within.exists_pos w
  refine squeeze_zero (by simp) (fun s => ?_) (by simpa using ((tendsto_lead_atTop Z).const_sub (rk (span Z))).const_mul t)
  obtain ⟨A, a, e⟩ := exists_lat_le_lead s Z
  have b : A ≤ span Z := by simpa using span.mono a
  rw [← e, red.rk_eq, ← excess_of_ge₂ b]
  rw [twist_lat] at a
  refine (len_le_mul_excess (Y := Y ⊓ ball s) (A := A) h.le (((twist t).mono inf_le_left).trans l) (by order)).trans ?_
  gcongr t * exc ?_ A; simpa using Within.span_le w

theorem tendsto_len_sup_ball (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : Tendsto (fun s => len Y (Z ⊔ ball s)) atTop (𝓝 (len Y Z)) := by
  have e s : len Y (Z ⊔ ball s) = len Y Z - len ((Y ⊔ Z) ⊓ ball s) Z := by
    rw [← len_sup Y Z, ← len_split (ball s) (le_sup_right (a := Y) (b := Z)), len_sup_of_le (le_sup_left (a := Z))]; ring
  simpa [e] using (tendsto_len_inf_ball (Y ⊔ Z) Z).const_sub (len Y Z)

theorem le_of_forall_le_sup_ball (h : ∀ s, Y ≤ Z ⊔ ball s) (w : Y ≲ ball 0 := by within) : Y ≤ Z :=
  nakayama (le_of_len (by within) <| le_of_tendsto' (tendsto_len_sup_ball Y (Z ⊔ twist 1 Y))
    fun s => (len_of_le ((h s).trans (sup_le_sup_right le_sup_left _))).le) one_pos w

theorem le_sup_ball_of_lead (l : Z ≤ Y) (h : ∀ u < t, lead u Y ≤ lead u Z) (w : Y ≲ ball 0 := by within) : Y ≤ Z ⊔ ball t := by
  obtain ⟨s, b⟩ := within_ball_iff.1 w
  refine le_of_len (by within) ?_
  rw [len_sup_ball_eq_integral l (b.trans (ball_le_ball (min_le_left s t))) (min_le_right s t), intervalIntegral.integral_of_le (min_le_right s t),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_nonpos measurableSet_Ioo fun u m => sub_nonpos.2 (rk_mono (h u m.2))

theorem eq_of_le_of_lead_le (l : Z ≤ Y) (h : ∀ t, lead t Y ≤ lead t Z) (w : Y ≲ ball 0 := by within) : Z = Y :=
  l.antisymm (le_of_forall_le_sup_ball fun _ => le_sup_ball_of_lead l fun u _ => h u)

end RankTwoForms.ValuedField
