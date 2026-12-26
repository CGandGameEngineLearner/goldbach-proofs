import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open MeasureTheory Filter

private def arcWeight (U s t : ℝ) : ℝ := 1 / (1 + ((t - s) / U)^2)

private lemma arcWeight_continuous (U s : ℝ) : Continuous (arcWeight U s) := by
  unfold arcWeight
  have h : Continuous (fun t : ℝ => 1 + ((t-s)/U)^2) := by fun_prop
  exact continuous_const.div h (fun x => show (1:ℝ) + ((x-s)/U)^2 ≠ 0 from
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')

private lemma arcWeight_integral {U : ℝ} (hU : 0 < U) (s l u : ℝ) :
    (∫ t in l..u, arcWeight U s t) ≤ Real.pi * U := by
  have hder : ∀ t ∈ Set.uIcc l u,
      HasDerivAt (fun x : ℝ => U * Real.arctan ((x - s) / U)) (arcWeight U s t) t := by
    intro t _
    have hd := ((((hasDerivAt_id' t).sub_const s).div_const U).arctan.const_mul U)
    convert hd using 1
    unfold arcWeight
    rw [mul_left_comm U, mul_one_div, div_self hU.ne', mul_one]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((arcWeight_continuous U s).intervalIntegrable l u)
  rw [heq, ← mul_sub, mul_comm Real.pi]
  apply mul_le_mul_of_nonneg_left _ hU.le
  linarith only [Real.arctan_lt_pi_div_two ((u - s)/U),
    Real.neg_pi_div_two_lt_arctan ((l - s)/U)]

private lemma arcWeight_near {U s t : ℝ} (hU : 0 < U) (h : |t-s| ≤ U) :
    1 / 2 ≤ arcWeight U s t := by
  have hs : |(t-s)/U| ≤ 1 := by
    rw [abs_div, abs_of_pos hU, div_le_iff₀ hU, one_mul]
    exact h
  have hsq : ((t-s)/U)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [arcWeight, le_div_iff₀ (by positivity)]
  linarith only [hsq]

private lemma arcWeight_far {U s t m C : ℝ} (hU : 0 < U) (h : U < |t-s|)
    (hm : 0 ≤ m) (hdec : |t-s| * m ≤ C) :
    m^2 ≤ 2*C^2/U^2 * arcWeight U s t := by
  have ht : (t-s)^2 * m^2 ≤ C^2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hdec 2
  have hu : U^2 * m^2 ≤ C^2 := by
    have h' := (mul_le_mul_of_nonneg_right h.le hm).trans hdec
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h' 2
  rw [arcWeight, mul_one_div, le_div_iff₀ (by positivity), div_pow]
  field_simp
  linarith only [ht, hu]

private lemma arcWeight_young {B : ℝ} (hB : 0 < B) (m f : ℝ) :
    m*f ≤ m^2 * B / 2 + f^2/B := by
  field_simp
  nlinarith only [sq_nonneg (B*m - f), sq_nonneg f]

private lemma arcWeight_bound {X B C m f s t : ℝ}
    (hX : 0 < X) (hB : 0 < B) (hm : 0 ≤ m) (hf : 0 ≤ f)
    (htriv : m ≤ 2*X) (hdec : |t-s| *m ≤ C)
    (hnear : |t-s| ≤ B^2 / X → f ≤ X / B^3) :
    m*f ≤ ((4 + C^2) * (X^2/B^3)) * arcWeight (B^2/X) s t + f^2/B := by
  have hw : 0 ≤ arcWeight (B^2/X) s t := by unfold arcWeight; positivity
  by_cases h : |t-s| ≤ B^2/X
  · have hk := arcWeight_near (U := B^2/X) (by positivity) h
    calc
      m*f ≤ (2*X) * (X/B^3) := mul_le_mul htriv (hnear h) hf (by positivity)
      _ = 4 * (X^2/B^3) * (1/2) := by ring
      _ ≤ ((4 + C^2) * (X^2/B^3)) * arcWeight (B^2/X) s t := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C))
          (by positivity)) hk (by norm_num) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hk := arcWeight_far (U := B^2/X) (by positivity) (lt_of_not_ge h) hm hdec
    calc
      m*f ≤ m^2 * B / 2 + f^2/B := arcWeight_young hB _ _
      _ ≤ (2*C^2/(B^2/X)^2 * arcWeight (B^2/X) s t) * B / 2 + f^2/B := by
        gcongr
      _ = C^2 * (X^2/B^3) * arcWeight (B^2/X) s t + f^2/B := by
        field_simp
      _ ≤ _ := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))
          hw) le_rfl

theorem arc_block_bound {X B C H l u s : ℝ} {m f τ : ℝ → ℝ}
    (hX : 0 < X) (hB : 0 < B) (hH : 0 ≤ H)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (hm : Continuous m) (hf : Continuous f) (ht : Continuous τ)
    (hm0 : ∀ x, 0 ≤ m x) (hf0 : ∀ x, 0 ≤ f x)
    (hmain : ∀ x ∈ Set.Icc l u, m x ≤ 2*X ∧ |x-s| *m x ≤ C)
    (hnear : ∀ x : ℝ, |x-s| ≤ B^2/X → f x ≤ X/B^3)
    (henergy : (∫ x in (0:ℝ)..1, (f x)^2) ≤ 200*X)
    (hτ : ∀ x : ℝ, τ x ≤ H) :
    (∫ x in l..u, m x * f x * τ x) ≤ ((4+C^2)*Real.pi+200) * H * X / B := by
  let U := B^2 / X
  let A := (4 + C^2) * (X^2 / B^3)
  have hu0 : 0 < U := by unfold U; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hm1 : Continuous (fun x => A * arcWeight U s x) :=
    continuous_const.mul (arcWeight_continuous U s)
  have hm2 : Continuous (fun x => (f x)^2 / B) := (hf.pow 2).div_const _
  have hlocal : (∫ x in l..u, (f x)^2) ≤ 200 * X :=
    (intervalIntegral.integral_mono_interval hl hlu hu
      (Eventually.of_forall (fun x => sq_nonneg (f x))) ((hf.pow 2).intervalIntegrable _ _)).trans
        henergy
  calc
    _ ≤ ∫ x in l..u, (A * arcWeight U s x + (f x)^2 / B) * H := by
      refine intervalIntegral.integral_mono_on hlu
        (((hm.mul hf).mul ht).intervalIntegrable _ _)
        (((hm1.add hm2).mul continuous_const).intervalIntegrable _ _) ?_
      intro x hx
      refine (mul_le_mul_of_nonneg_left (hτ x) (mul_nonneg (hm0 x) (hf0 x))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (arcWeight_bound hX hB (hm0 x) (hf0 x) (hmain x hx).1 (hmain x hx).2 (hnear x)) hH
    _ = (A * (∫ x in l..u, arcWeight U s x) + (∫ x in l..u, (f x)^2) / B) * H := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add (hm1.intervalIntegrable _ _) (hm2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    _ ≤ (A * (Real.pi * U) + 200 * X / B) * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      exact add_le_add (mul_le_mul_of_nonneg_left (arcWeight_integral hu0 s l u) hA)
        (div_le_div_of_nonneg_right hlocal hB.le)
    _ = _ := by
      unfold A U
      field_simp

end FB11
end

noncomputable section
namespace FB11
open Filter
open scoped Classical

private lemma main_mesh_interval {h i : ℕ} (hi : i ∈ Finset.range h) :
    0 ≤ mesh h i ∧ mesh h i ≤ mesh h (i+1) ∧ mesh h (i+1) ≤ 1 := by
  have hi' := Finset.mem_range.mp hi
  have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi')
  unfold mesh
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hh.le, ?_⟩
  · exact_mod_cast Nat.le_succ i
  · rw [div_le_iff₀ hh, one_mul]
    exact_mod_cast Nat.succ_le_of_lt hi'

private lemma main_arc_scale {X : ℕ} (hL : 1 ≤ L X) :
    ((L X)^20)^2 = (L X)^40 ∧
      (X:ℝ)/(L X)^100 ≤ (X:ℝ)/((L X)^20)^3 := by
  have h0 : 0 < L X := zero_lt_one.trans_le hL
  rw [← pow_mul, ← pow_mul]
  exact ⟨rfl, div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hL (by decide))⟩

private lemma main_arc_cont_M (W : ℝ → ℝ) (Y q : ℕ) (s : ℝ) :
    Continuous (fun t : ℝ => ‖M W Y q (t-s)‖) := by
  unfold M e
  fun_prop

private lemma main_arc_cont_F (Y : ℕ) (b : ℝ) : Continuous (fun t => ‖F Y b t‖) := by
  unfold F e
  fun_prop

private lemma main_arc_cont_T (h : ℕ) (c : ℕ → ℝ) : Continuous (fun t => ‖T h c t‖) := by
  unfold T e
  fun_prop

theorem model_block (W : ℝ → ℝ)
    (hdec : ∃ C : ℝ, 0 < C ∧ ∀ Y q : ℕ, 1 ≤ Y → 1 ≤ q → ∀ β : ℝ, |β| ≤ 1/2 →
      ‖M W Y q β‖ ≤ Y ∧ |β| * ‖M W Y q β‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ (b : ℝ) (q : ℕ) (a : ℤ) (c : ℕ → ℝ) (i : ℕ), 1 ≤ q → q ≤ K X →
    i ∈ Finset.range (H X) →
    (∀ t ∈ Set.Icc (mesh (H X) i) (mesh (H X) (i+1)),
      |t - (a:ℝ)/q| ≤ 1/2) →
    (∀ β : ℝ, |β| ≤ (L X)^40 / X → ‖F Y b ((a:ℝ)/(q:ℝ)+β)‖ ≤ X / (L X)^100) →
    (∫ t in (0:ℝ)..1, ‖F Y b t‖^2) ≤ 200 * (X:ℝ) →
    (∀ t : ℝ, ‖T (H X) c t‖ ≤ H X) →
    (∫ t in mesh (H X) i..mesh (H X) (i+1),
      ‖M W Y q (t-(a:ℝ)/q)‖ * ‖F Y b t‖ * ‖T (H X) c t‖) ≤ C * H X * X / (L X)^20 := by
  obtain ⟨C,_,hC⟩ := hdec
  refine ⟨(4+C^2)*Real.pi+200, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with X hX hL
  change 1 ≤ L X at hL
  intro Y hY b q a c i hq _ hi hδ hnear hF hT
  have hX0 : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hB : 0 < (L X)^20 := pow_pos (zero_lt_one.trans_le hL) _
  obtain ⟨hl,hlu,hu⟩ := main_mesh_interval hi
  refine arc_block_bound (C := C) (s := (a:ℝ)/q) hX0 hB (Nat.cast_nonneg _) hl hlu hu
    (main_arc_cont_M W Y q ((a:ℝ)/q)) (main_arc_cont_F Y b) (main_arc_cont_T _ c)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ?_ ?_ hF hT
  · intro t ht
    obtain ⟨hs,hd⟩ := hC Y q (hX.trans hY.1) hq _ (hδ t ht)
    have hy : Y ≤ 2*X := (Nat.le_add_right _ _).trans hY.2
    exact ⟨hs.trans (by exact_mod_cast hy), hd⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := main_arc_scale hL
    rw [h₁] at ht
    have h := hnear _ ht
    rw [add_comm ((a:ℝ)/q), sub_add_cancel] at h
    exact h.trans h₂

end FB11
end
