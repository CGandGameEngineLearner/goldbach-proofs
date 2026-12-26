import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
namespace FB08
open MeasureTheory

private theorem ratio_contP {X p : ℕ} (hx : (100:ℝ) ≤ X) (g : ℝ → ℂ) :
    contP ((X:ℝ)/8) (2*X) (fun x => g x * (ratio p x : ℂ)) =
      ∫ x in Set.Ioc ((X:ℝ)/8) (2*X), g x / (Real.log (x/p) : ℂ) := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x h
  have hx1 : 1 < x := by linarith only [h.1, hx]
  have hl : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hx1).ne'
  change g x * (ratio p x : ℂ) / (Real.log x : ℂ) = _
  rw [ratio, Complex.ofReal_div, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hl]

private theorem support_scale_zero {X p : ℕ} {R : ℝ}
    (hr : 0 < R) (hp : R < p) (h2p : (p:ℝ) ≤ 2*R) (g : ℝ → ℂ)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0) {y : ℝ}
    (hy : y ∉ Set.Ioc ((X:ℝ)/(16*R)) (2*X/R)) : g ((p:ℝ)*y) = 0 := by
  apply hz
  by_cases h : (X:ℝ)/(16*R) < y
  · right
    have h' : 2*X/R < y := lt_of_not_ge fun le => hy ⟨h, le⟩
    calc
      2*(X:ℝ) = R * (2*X/R) := (mul_div_cancel₀ _ hr.ne').symm
      _ ≤ p * y := mul_le_mul hp.le h'.le (by positivity) (by positivity)
  · left
    calc
      (p:ℝ) * y ≤ p * ((X:ℝ)/(16*R)) :=
        mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
      _ ≤ (2*R) * ((X:ℝ)/(16*R)) :=
        mul_le_mul_of_nonneg_right h2p (by positivity)
      _ = X/8 := by field_simp; ring

theorem mellin_change {X p : ℕ} {R : ℝ} (hx : (100:ℝ) ≤ X)
    (hr : 0 < R) (hp : R < p) (h2p : (p:ℝ) ≤ 2*R)
    (_hb : 2 ≤ (X:ℝ)/(16*R)) (g : ℝ → ℂ)
    (_hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)))
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0) :
    contP ((X:ℝ)/(16*R)) (2*X/R) (fun y => g ((p:ℝ)*y)) =
      contP ((X:ℝ)/8) (2*X) (fun x => g x * (ratio p x : ℂ)) / (p:ℂ) := by
  have hp0 : 0 < (p:ℝ) := hr.trans hp
  let Gp := fun x : ℝ => g x / (Real.log (x/p) : ℂ)
  have hG : ∫ x in Set.Ioc ((X:ℝ)/8) (2*X), Gp x = ∫ x, Gp x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x h
    have hg : g x = 0 := hz x (by
      rcases le_or_gt x ((X:ℝ)/8) with hl | hl
      · exact Or.inl hl
      · exact Or.inr (lt_of_not_ge fun hu => h ⟨hl, hu⟩).le)
    simp only [Gp, hg, zero_div]
  have hGy : contP ((X:ℝ)/(16*R)) (2*X/R) (fun y => g ((p:ℝ)*y)) =
      ∫ y : ℝ, Gp (p * y) := by
    calc
      _ = ∫ y : ℝ, g (p * y) / (Real.log y : ℂ) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        simp only [support_scale_zero hr hp h2p g hz hy, zero_div]
      _ = _ := by simp only [Gp, mul_div_cancel_left₀ _ hp0.ne']
  rw [hGy, ratio_contP hx, hG, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp0),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

theorem mellin_cont_bound {X p : ℕ} (hx : (100:ℝ) ≤ X) (hp : 1 ≤ p)
    (hb : 2 ≤ (X:ℝ)/(8*p)) (g : ℝ → ℂ)
    (_hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X))) (hg : ∀ x : ℝ, ‖g x‖ ≤ 1) :
    ‖contP ((X:ℝ)/8) (2*X) (fun x => g x * (ratio p x : ℂ))‖ ≤ 8*X := by
  rw [ratio_contP hx]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from hp)
  have hl : 2*(8*(p:ℝ)) ≤ X := (le_div_iff₀ (by positivity)).mp hb
  refine (norm_setIntegral_le_of_norm_le_const (C := 2) measure_Ioc_lt_top ?_).trans ?_
  · intro x h
    have hs : 2 ≤ x/p := (le_div_iff₀ hp0).mpr (by linarith only [hl, h.1])
    have hlog : 1/2 ≤ Real.log (x/p) := by
      linarith only [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hs]
    have hpos : 0 < Real.log (x/p) := by linarith only [hlog]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by linarith only [hg x, hlog])
  · rw [Real.volume_real_Ioc, max_eq_left (by linarith only [hx])]
    linarith only [hx]

end FB08
end

noncomputable section
namespace FB08
open MeasureTheory
open scoped Classical

private theorem integral_residual {q : ℕ} [NeZero q] {s : Finset ℕ} {K : ℝ}
    {a b : ℕ → ℂ} (heq : ∀ p ∈ s, b p = a p) (hk : 0 ≤ K)
    (hbound : ∀ p ∈ s, ‖a p‖ ≤ K)
    (hbad : (s.filter fun p => ¬ p.Coprime q).card ≤ 1) :
    ‖(∑ p ∈ s, a p) -
      (∑ p ∈ s, (1 : DirichletCharacter ℂ q) (p : ZMod q) * b p)‖ ≤ K := by
  let T := s.filter fun p => ¬ p.Coprime q
  have hd :
      (∑ p ∈ s, a p) -
        (∑ p ∈ s, (1 : DirichletCharacter ℂ q) (p : ZMod q) * b p) =
          ∑ p ∈ T, a p := by
    rw [← Finset.sum_sub_distrib]
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [heq p hp]
    by_cases h : p.Coprime q
    · have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr h
      rw [MulChar.one_apply hu, one_mul, sub_self, ite_eq_right (not_not.mpr h)]
    · have hn : ¬ IsUnit (p : ZMod q) := mt (ZMod.isUnit_iff_coprime p q).mp h
      rw [MulChar.map_nonunit _ hn, zero_mul, sub_zero, ite_eq_left h]
  rw [hd]
  have ht : (T.card : ℝ) ≤ 1 := by exact_mod_cast hbad
  calc
    _ ≤ ∑ _p ∈ T, K :=
      norm_sum_le_of_le T (n := fun _ => K)
        (fun p hp => hbound p (Finset.mem_filter.mp hp).1)
    _ = (T.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K := mul_le_of_le_one_left hk ht

theorem grh_integral_match {X q : ℕ} [NeZero q] {R u : ℝ}
    (hx : (100:ℝ) ≤ X) (hr : 0 < R) (hu : u ≤ 2*R)
    (hb : 2 ≤ (X:ℝ)/(16*R)) (g : ℝ → ℂ)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)))
    (hg : ∀ x : ℝ, ‖g x‖ ≤ 1)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0)
    (hbad : ((primesI R u).filter fun p => ¬ p.Coprime q).card ≤ 1) :
    ‖(∑ p ∈ primesI R u, contP ((X:ℝ)/8) (2*X)
          (fun x => g x * (ratio p x : ℂ)) / (p:ℂ)) -
       (∑ p ∈ primesI R u, (1 : DirichletCharacter ℂ q) (p : ZMod q) *
          contP ((X:ℝ)/(16*R)) (2*X/R) (fun y => g ((p:ℝ)*y)))‖ ≤
      8*(X:ℝ)/R := by
  have hmem (p : ℕ) (hp : p ∈ primesI R u) :
      R < p ∧ (p:ℝ) ≤ 2*R ∧ 1 ≤ p := by
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu'⟩ := Finset.mem_Ioc.mp h
    refine ⟨Nat.lt_of_floor_lt hl, ?_, hp'.one_lt.le⟩
    exact (Nat.le_floor_iff (by positivity)).mp (hu'.trans (Nat.floor_mono hu))
  refine integral_residual ?_ (by positivity) ?_ hbad
  · intro p hp
    obtain ⟨hl,hh,_⟩ := hmem p hp
    exact mellin_change hx hr hl hh hb g hc hz
  · intro p hp
    obtain ⟨hl,hh,hpos⟩ := hmem p hp
    have hp0 : 0 < (p:ℝ) := hr.trans hl
    have hB : 2 ≤ (X:ℝ)/(8*p) :=
      hb.trans <| div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hh])
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (mellin_cont_bound hx hpos hB g hc hg) hp0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hr hl.le)

end FB08
end
