import Mathlib

theorem Conjectures.GeneralizedRamanujan.FiberGrowth : (by
  classical
  exact ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (d : ℕ) (u : (Fin d → ℕ) → Ω → ℝ), (∀ x, MeasureTheory.Integrable (fun y => (u x y)^2) μ) → (∀ x, (∫ y, (u x y)^2 ∂μ)=1) → ∀ᵐ y ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x y| ≤ C*(fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x) := by
  -- Apply the nonnegative series argument to a product of reciprocal square weights.
  have box : ∀ (d : ℕ) (a : Fin d → ℕ → ℝ), (∀ i n, 0 ≤ a i n) → (∀ i, Summable (a i)) → Summable (fun x : (Fin d → ℕ) => ∏ i, a i (x i)) := by
    intro d a ha hs
    classical
    refine summable_of_sum_le (c := ∏ i, ∑' j, a i j)
      (fun x => Finset.prod_nonneg (fun i _ => ha i (x i))) ?_
    intro s
    let t : Fin d → Finset ℕ := fun i => s.image (fun x => x i)
    have he : s ⊆ Fintype.piFinset t :=
      fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    calc
      _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, a i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg he (fun x _ _ => Finset.prod_nonneg (fun i _ => ha i (x i)))
      _ = ∏ i, ∑ j ∈ t i, a i j := (Finset.prod_univ_sum t a).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => ha i j)
        (fun i _ => (hs i).sum_le_tsum (t i) fun j _ => ha i j)
  have energy : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (I : Type) [Countable I] (f : I → Ω → ℝ), (∀ i y, 0 ≤ f i y) → (∀ i, MeasureTheory.Integrable (f i) μ) → Summable (fun i => ∫ y, f i y ∂μ) → ∀ᵐ y ∂μ, Summable (fun i => f i y) := by
    intro Ω _ μ I _ f h hi hs
    let g := fun i y => ENNReal.ofReal (f i y)
    have hmeas : ∀ i, AEMeasurable (g i) μ :=
      fun i => (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hh : ∀ i, (∫⁻ y, g i y ∂μ) = ENNReal.ofReal (∫ y, f i y ∂μ) := fun i =>
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hi i)
        (Filter.Eventually.of_forall (h i))).symm
    have hb : (∫⁻ y, ∑' i, g i y ∂μ) ≠ ⊤ := by
      rw [MeasureTheory.lintegral_tsum hmeas]
      simp_rw [hh]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => MeasureTheory.integral_nonneg (h i)) hs]
      exact ENNReal.ofReal_ne_top
    refine (MeasureTheory.ae_lt_top' (AEMeasurable.tsum hmeas) hb).mono ?_
    intro y hy
    exact (ENNReal.summable_toReal (f := fun i => g i y) hy.ne).congr
      (fun i => ENNReal.toReal_ofReal (h i y))
  intro Ω _ μ d u hi hu
  let a (j : ℕ) := 1 + (j:ℝ)
  have ha (j) : 0 < a j := by unfold a; positivity
  have hseries : Summable (fun n => 1/(a n)^2) := by
    apply summable_of_sum_range_le (c := 2) (fun n => by positivity)
    intro n
    suffices h : (∑ j ∈ Finset.range n, 1/(a j)^2) ≤ 2 - 2/a n by
      exact h.trans (sub_le_self _ (by have := ha n; positivity))
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [Finset.sum_range_succ, show a (n+1) = a n + 1 by simp [a, add_assoc]]
      have hh : 1/(a n)^2 ≤ 2/a n - 2/(a n+1) := by
        have hp := ha n
        have h1 : 1 ≤ a n := by unfold a; simp
        field_simp
        nlinarith
      linarith
  let P (x : Fin d → ℕ) := ∏ i, a (x i)
  have hp (x) : 0 < P x := Finset.prod_pos (fun i _ => ha _)
  have hsum : Summable (fun x => 1/(P x)^2) := by
    have hs := box d (fun _ n => 1/(a n)^2) (fun _ n => by positivity) (fun _ => hseries)
    simpa only [Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow,P] using hs
  let g := fun x y => (1/(P x)^2)*(u x y)^2
  have gn : ∀ x y, 0 ≤ g x y := fun x y => by unfold g; positivity
  have gi : ∀ x, MeasureTheory.Integrable (g x) μ := fun x => (hi x).const_mul _
  have eq (x) : (∫ y, g x y ∂μ) = 1/(P x)^2 := by
    unfold g
    rw [MeasureTheory.integral_const_mul,hu,mul_one]
  refine (energy Ω μ _ g gn gi (hsum.congr (fun x => (eq x).symm))).mono ?_
  intro y hy
  let M := ∑' x, g x y
  refine ⟨Real.sqrt M,Real.sqrt_nonneg _,?_⟩
  intro x
  have hm : g x y ≤ M := hy.le_tsum x (fun z _ => gn z y)
  have hq : (|u x y| / P x)^2 ≤ M := by
    rw [div_pow, sq_abs,div_eq_mul_inv,mul_comm]
    simpa only [g,one_div] using hm
  have hb := (div_le_iff₀ (hp x)).mp (Real.le_sqrt_of_sq_le hq)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  let N := ∑ i, x i
  change P x ≤ (1+(N:ℝ))^(d+1)
  calc
    P x ≤ ∏ _i : Fin d, (1+(N:ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ => (ha _).le) (fun i _ => ?_)
      exact add_le_add le_rfl (Nat.cast_le.mpr (Finset.single_le_sum
        (f := x) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)))
    _ = (1+(N:ℝ))^d := by simp
    _ ≤ _ := pow_le_pow_right₀ (by simp) (Nat.le_succ _)
