import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-! ### Pure Topological Zero Theorem (Section 3.5, Proposition 3.7) -/

private lemma arg_conj_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    (starRingEnd ℂ z).arg = -z.arg := by
  have hne : z.arg ≠ Real.pi := by
    intro hpi
    have hlt : z.re < 0 := (Complex.arg_eq_pi_iff.mp hpi).1
    linarith
  rw [Complex.arg_conj]
  simp [hne]

private lemma prod_range_div_aux {m : ℕ} (g : ℕ → ℂ) (hg : ∀ j ≤ m, g j ≠ 0) :
    ∏ j ∈ Finset.range m, (g (j + 1) / g j) = g m / g 0 := by
  induction m with
  | zero =>
    simp [div_self (hg 0 le_rfl)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hg j (Nat.le_succ_of_le hj))]
    have hgn : g n ≠ 0 := hg n (Nat.le_succ n)
    have hg0 : g 0 ≠ 0 := hg 0 (Nat.zero_le _)
    field_simp [hgn, hg0]

private lemma continuousOn_int_const {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 2))
    (hint : ∀ s ∈ Set.Icc (0 : ℝ) 2, ∃ n : ℤ, g s = (n : ℝ)) :
    g 0 = g 2 := by
  obtain ⟨n₀, hn₀⟩ := hint 0 ⟨le_rfl, by norm_num⟩
  obtain ⟨n₂, hn₂⟩ := hint 2 ⟨by norm_num, le_rfl⟩
  by_contra hne
  have hn_ne : n₀ ≠ n₂ := by
    intro h
    apply hne
    rw [hn₀, hn₂, h]
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · have hle : (n₀ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    have hmem : (n₀ : ℝ) + 1 / 2 ∈ Set.Icc (g 0) (g 2) := by
      rw [hn₀, hn₂]
      constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hg hmem
    obtain ⟨n, hn⟩ := hint s hs
    have heq : ((2 * n : ℤ) : ℝ) = ((2 * n₀ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hint_eq : 2 * n = 2 * n₀ + 1 := Int.cast_injective heq
    omega
  · have hle : (n₂ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    have hmem : (n₂ : ℝ) + 1 / 2 ∈ Set.Icc (g 2) (g 0) := by
      rw [hn₀, hn₂]
      constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hg hmem
    obtain ⟨n, hn⟩ := hint s hs
    have heq : ((2 * n : ℤ) : ℝ) = ((2 * n₂ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hint_eq : 2 * n = 2 * n₂ + 1 := Int.cast_injective heq
    omega

theorem rectangle_zero (f : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f))
    (hf0 : ∀ s, f s 0 = 2)
    (hf1 : ∀ s, f s 1 = -2)
    (hfsym : ∀ s t, f (s + 2) t = starRingEnd ℂ (f s t)) :
    ∃ s ∈ Set.Icc (0 : ℝ) 2, ∃ t ∈ Set.Ioo (0 : ℝ) 1, f s t = 0 := by
  by_contra hno
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, f s t ≠ 0 := by
    intro s hs t ht hzero
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hf0 s] at hzero
      norm_num at hzero
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [hf1 s] at hzero
        norm_num at hzero
      · exact hno ⟨s, hs, t, ⟨ht0, ht1⟩, hzero⟩
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nonempty : S.Nonempty := ⟨(0, 0), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hnorm_cont : ContinuousOn (fun p : ℝ × ℝ => ‖Function.uncurry f p‖) S :=
    (continuous_norm.comp hf).continuousOn
  obtain ⟨p₀, hp₀S, hp₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hnorm_cont
  set δ : ℝ := ‖Function.uncurry f p₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne p₀.1 hp₀S.1 p₀.2 hp₀S.2)
  have hδ_le : ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖f s t‖ :=
    fun s hs t ht => isMinOn_iff.mp hp₀min (s, t) ⟨hs, ht⟩
  have huc : UniformContinuousOn (Function.uncurry f) S :=
    hS_compact.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (half_pos hδ_pos)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hη_pos
  set m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_inv_lt : (1 : ℝ) / (m : ℝ) < η := by
    simpa [m, Nat.cast_add, Nat.cast_one] using hm₀
  let tgrid : ℕ → ℝ := fun j => (j : ℝ) / (m : ℝ)
  have htgrid_mem : ∀ j ≤ m, tgrid j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    refine ⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hm_pos), ?_⟩
    rw [div_le_one hm_pos]
    exact_mod_cast hj
  let ratio : ℝ → ℕ → ℂ := fun s j => f s (tgrid (j + 1)) / f s (tgrid j)
  have hratio_close : ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ j < m, ‖ratio s j - 1‖ < 1 / 2 := by
    intro s hs j hj
    have hj_le : j ≤ m := Nat.le_of_lt hj
    have hj1_le : j + 1 ≤ m := hj
    have hp1 : (s, tgrid (j + 1)) ∈ S := ⟨hs, htgrid_mem (j + 1) hj1_le⟩
    have hp0 : (s, tgrid j) ∈ S := ⟨hs, htgrid_mem j hj_le⟩
    have hdist_t : dist (tgrid (j + 1)) (tgrid j) = 1 / (m : ℝ) := by
      rw [Real.dist_eq]
      have hsub : tgrid (j + 1) - tgrid j = 1 / (m : ℝ) := by
        simp only [tgrid, Nat.cast_add, Nat.cast_one]
        ring
      rw [hsub, abs_of_pos (div_pos one_pos hm_pos)]
    have hdist : dist ((s, tgrid (j + 1)) : ℝ × ℝ) (s, tgrid j) < η := by
      rw [Prod.dist_eq, dist_self, hdist_t, max_eq_right (le_of_lt (div_pos one_pos hm_pos))]
      exact hm_inv_lt
    have hdiff_lt : ‖f s (tgrid (j + 1)) - f s (tgrid j)‖ < δ / 2 := by
      simpa [Function.uncurry, dist_eq_norm] using hη (s, tgrid (j + 1)) hp1 (s, tgrid j) hp0 hdist
    have hdenom_ne : f s (tgrid j) ≠ 0 := hne s hs (tgrid j) (htgrid_mem j hj_le)
    have hdenom_ge : δ ≤ ‖f s (tgrid j)‖ := hδ_le s hs (tgrid j) (htgrid_mem j hj_le)
    have hdenom_pos : 0 < ‖f s (tgrid j)‖ := lt_of_lt_of_le hδ_pos hdenom_ge
    have hrew : ratio s j - 1 = (f s (tgrid (j + 1)) - f s (tgrid j)) / f s (tgrid j) := by
      simp only [ratio]
      field_simp [hdenom_ne]
    rw [hrew, norm_div, div_lt_iff₀ hdenom_pos]
    linarith
  have hratio_re_pos : ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ j < m, 0 < (ratio s j).re := by
    intro s hs j hj
    have hclose := hratio_close s hs j hj
    have hre : |(ratio s j - 1).re| ≤ ‖ratio s j - 1‖ := Complex.abs_re_le_norm _
    have hre_eq : (ratio s j - 1).re = (ratio s j).re - 1 := by simp
    rw [hre_eq] at hre
    have hre' : |(ratio s j).re - 1| < 1 / 2 := lt_of_le_of_lt hre hclose
    have hlt := (abs_lt.mp hre').1
    linarith
  let Θ : ℝ → ℝ := fun s => ∑ j ∈ Finset.range m, (ratio s j).arg
  have hΘ_cont : ContinuousOn Θ (Set.Icc (0 : ℝ) 2) := by
    have hsum_cont : ∀ n ≤ m,
        ContinuousOn (fun s => ∑ j ∈ Finset.range n, (ratio s j).arg) (Set.Icc (0 : ℝ) 2) := by
      intro n hn
      induction n with
      | zero => simpa using continuousOn_const
      | succ k ih =>
        have hk : k < m := hn
        have hnum_cont : Continuous (fun s : ℝ => f s (tgrid (k + 1))) :=
          hf.comp (continuous_id.prodMk continuous_const)
        have hden_cont : Continuous (fun s : ℝ => f s (tgrid k)) :=
          hf.comp (continuous_id.prodMk continuous_const)
        have hrat_cont : ContinuousOn (fun s : ℝ => ratio s k) (Set.Icc (0 : ℝ) 2) :=
          hnum_cont.continuousOn.div hden_cont.continuousOn
            (fun s hs => hne s hs (tgrid k) (htgrid_mem k (Nat.le_of_lt hk)))
        have harg_cont : ContinuousOn (fun s : ℝ => (ratio s k).arg) (Set.Icc (0 : ℝ) 2) := by
          intro s hs
          have hslit : ratio s k ∈ Complex.slitPlane := Or.inl (hratio_re_pos s hs k hk)
          exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt
            (f := fun x : ℝ => ratio x k) (hrat_cont s hs)
        have hsplit : (fun s => ∑ j ∈ Finset.range (k + 1), (ratio s j).arg) =
            fun s => (∑ j ∈ Finset.range k, (ratio s j).arg) + (ratio s k).arg := by
          funext s
          exact Finset.sum_range_succ (fun j => (ratio s j).arg) k
        rw [hsplit]
        exact (ih (Nat.le_of_lt hk)).add harg_cont
    exact hsum_cont m le_rfl
  have hΘ_odd_pi : ∀ s ∈ Set.Icc (0 : ℝ) 2,
      ∃ n : ℤ, (Θ s - Real.pi) / (2 * Real.pi) = (n : ℝ) := by
    intro s hs
    have hprod : ∏ j ∈ Finset.range m, ratio s j = -1 := by
      have htele := prod_range_div_aux (fun j => f s (tgrid j))
        (fun j hj => hne s hs (tgrid j) (htgrid_mem j hj))
      have hm1 : tgrid m = 1 := div_self (ne_of_gt hm_pos)
      have hm0 : tgrid 0 = 0 := by simp [tgrid]
      change ∏ j ∈ Finset.range m, (f s (tgrid (j + 1)) / f s (tgrid j)) = -1
      rw [htele, hm1, hm0, hf1 s, hf0 s]
      norm_num
    have hnorm_prod : ∏ j ∈ Finset.range m, ((‖ratio s j‖ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_prod, ← norm_prod, hprod, norm_neg, norm_one, Complex.ofReal_one]
    have hexp : Complex.exp ((Θ s : ℂ) * Complex.I) = -1 := by
      have h1 : ∏ j ∈ Finset.range m,
          ((‖ratio s j‖ : ℂ) * Complex.exp (((ratio s j).arg : ℂ) * Complex.I)) = -1 := by
        calc ∏ j ∈ Finset.range m,
              ((‖ratio s j‖ : ℂ) * Complex.exp (((ratio s j).arg : ℂ) * Complex.I))
            = ∏ j ∈ Finset.range m, ratio s j :=
              Finset.prod_congr rfl (fun j _ => Complex.norm_mul_exp_arg_mul_I (ratio s j))
          _ = -1 := hprod
      rw [Finset.prod_mul_distrib, hnorm_prod, one_mul, ← Complex.exp_sum] at h1
      have hsum : ∑ j ∈ Finset.range m, (((ratio s j).arg : ℂ) * Complex.I) =
          (Θ s : ℂ) * Complex.I := by
        simp [Θ, Complex.ofReal_sum, Finset.sum_mul]
      rw [hsum] at h1
      exact h1
    have hexp1 : Complex.exp ((((Θ s - Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hci : ((Θ s - Real.pi : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hn
    have hreal : Θ s - Real.pi = (n : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hci
    refine ⟨n, ?_⟩
    rw [hreal, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hg_cont : ContinuousOn (fun s => (Θ s - Real.pi) / (2 * Real.pi)) (Set.Icc (0 : ℝ) 2) :=
    (hΘ_cont.sub continuousOn_const).div_const (2 * Real.pi)
  have hg_eq : (Θ 0 - Real.pi) / (2 * Real.pi) = (Θ 2 - Real.pi) / (2 * Real.pi) :=
    continuousOn_int_const hg_cont hΘ_odd_pi
  have hΘ_eq : Θ 0 = Θ 2 := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsub : Θ 0 - Real.pi = Θ 2 - Real.pi := (div_left_inj₀ hpi).mp hg_eq
    linarith
  have hΘ_neg : Θ 2 = -Θ 0 := by
    simp only [Θ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < m := Finset.mem_range.mp hj
    have hrat2 : ratio 2 j = starRingEnd ℂ (ratio 0 j) := by
      simp only [ratio]
      have h2 : (2 : ℝ) = 0 + 2 := by ring
      rw [h2, hfsym 0 (tgrid (j + 1)), hfsym 0 (tgrid j), map_div₀]
    rw [hrat2]
    exact arg_conj_of_re_pos (hratio_re_pos 0 ⟨le_rfl, by norm_num⟩ j hj')
  have hΘ0 : Θ 0 = 0 := by linarith
  obtain ⟨n₀, hn₀⟩ := hΘ_odd_pi 0 ⟨le_rfl, by norm_num⟩
  rw [hΘ0, zero_sub] at hn₀
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmul : -Real.pi = (n₀ : ℝ) * (2 * Real.pi) := (div_eq_iff hpi_ne).mp hn₀
  have hreal0 : ((2 * n₀ + 1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    linarith
  have hzero : ((2 * n₀ + 1 : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hreal0).resolve_right Real.pi_ne_zero
  have hint0 : (2 * n₀ + 1 : ℤ) = 0 := by exact_mod_cast hzero
  omega

/-! ### 2x2 Matrix & Affine Homeomorphism Helpers -/

def matInv2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

def matH : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

lemma matInv2_mul_self (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matInv2 A * A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matInv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

lemma self_mul_matInv2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * matInv2 A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matInv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

lemma matInv2_det (A : Matrix (Fin 2) (Fin 2) ℝ) : (matInv2 A).det = A.det := by
  simp [matInv2, Matrix.det_fin_two]
  ring

lemma matInv2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) : matInv2 (-A) = -matInv2 A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matInv2]

lemma matH_det : matH.det = -1 := by
  simp [matH, Matrix.det_fin_two]

lemma matH_mul_self : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, Matrix.mul_apply, Fin.sum_univ_two]

lemma matJ_mul_neg_matJ : matJ * (-matJ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply, Fin.sum_univ_two]

lemma matH_mul_neg_matJ_mul_matH : matH * (-matJ) * matH = matJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, matJ, Matrix.mul_apply, Fin.sum_univ_two]

lemma matMulPt_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Pt) :
    matMulPt M (u - v) = matMulPt M u - matMulPt M v := by
  ext <;> simp [matMulPt] <;> ring

lemma matMulPt_neg_mat (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Pt) :
    matMulPt (-M) u = -matMulPt M u := by
  ext <;> simp [matMulPt] <;> ring

lemma matMulPt_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matMulPt M (0, 0) = (0, 0) := by
  ext <;> simp [matMulPt]

private lemma zero_pt_add (v : Pt) : ((0 : ℝ), (0 : ℝ)) + v = v := by
  ext <;> simp

private lemma continuous_matEntry (i j : Fin 2) :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) := by
  have h1 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i) := continuous_apply i
  have h2 : Continuous (fun v : Fin 2 → ℝ => v j) := continuous_apply j
  exact h2.comp h1

lemma continuous_matInv2 : Continuous matInv2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_matEntry 1 1
  · exact (continuous_matEntry 0 1).neg
  · exact (continuous_matEntry 1 0).neg
  · exact continuous_matEntry 0 0

private lemma continuous_matMulPt :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => matMulPt p.1 p.2) := by
  unfold matMulPt
  have h00 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.1 0 0) :=
    (continuous_matEntry 0 0).comp continuous_fst
  have h01 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.1 0 1) :=
    (continuous_matEntry 0 1).comp continuous_fst
  have h10 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.1 1 0) :=
    (continuous_matEntry 1 0).comp continuous_fst
  have h11 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.1 1 1) :=
    (continuous_matEntry 1 1).comp continuous_fst
  have hv1 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hv2 : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Pt => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact ((h00.mul hv1).add (h01.mul hv2)).prodMk ((h10.mul hv1).add (h11.mul hv2))

def affineHomeomorph (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (hM : |M.det| = 1) : Pt ≃ₜ Pt where
  toFun x := b + matMulPt M x
  invFun y := matMulPt (M.det • matInv2 M) (y - b)
  left_inv x := by
    have hsq : M.det * M.det = 1 := by
      have : M.det ^ 2 = 1 := by rw [← sq_abs, hM]; norm_num
      linarith
    have hinv : (M.det • matInv2 M) * M = 1 := by
      rw [Matrix.smul_mul, matInv2_mul_self, smul_smul, hsq, one_smul]
    calc matMulPt (M.det • matInv2 M) (b + matMulPt M x - b)
        = matMulPt (M.det • matInv2 M) (matMulPt M x) := by rw [add_sub_cancel_left]
      _ = matMulPt ((M.det • matInv2 M) * M) x := (matMulPt_mul _ _ _).symm
      _ = x := by rw [hinv, matMulPt_one]
  right_inv y := by
    have hsq : M.det * M.det = 1 := by
      have : M.det ^ 2 = 1 := by rw [← sq_abs, hM]; norm_num
      linarith
    have hinv : M * (M.det • matInv2 M) = 1 := by
      rw [Matrix.mul_smul, self_mul_matInv2, smul_smul, hsq, one_smul]
    calc b + matMulPt M (matMulPt (M.det • matInv2 M) (y - b))
        = b + matMulPt (M * (M.det • matInv2 M)) (y - b) := by rw [matMulPt_mul]
      _ = b + (y - b) := by rw [hinv, matMulPt_one]
      _ = y := by abel
  continuous_toFun :=
    continuous_const.add (continuous_matMulPt.comp (continuous_const.prodMk continuous_id))
  continuous_invFun :=
    continuous_matMulPt.comp (continuous_const.prodMk (continuous_id.sub continuous_const))

lemma mem_frontier_affine_image (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt)
    (hM : |M.det| = 1) {K : Set Pt} {x : Pt} (hx : x ∈ frontier K) :
    b + matMulPt M x ∈ frontier ((fun y => b + matMulPt M y) '' K) := by
  let e : Pt ≃ₜ Pt := affineHomeomorph M b hM
  have himg : e '' frontier K = frontier (e '' K) := by
    rw [frontier, frontier, Set.image_sdiff e.injective, e.image_closure, e.image_interior]
  have hmem : e x ∈ e '' frontier K := ⟨x, hx, rfl⟩
  rw [himg] at hmem
  exact hmem

/-! ### MovingFrame Symmetry & Transformation Constructors -/

lemma MovingFrame.periodic_c_two {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.c (s + 2) = F.c s := by
  have h1 : s + 2 = (s + 1) + 1 := by ring
  rw [h1, F.periodic_c, F.periodic_c]

lemma MovingFrame.periodic_c_sub_one {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.c (s - 1) = F.c s := by
  have h := F.periodic_c (s - 1)
  simpa [sub_add_cancel] using h.symm

lemma MovingFrame.shift_P_two {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.P (s + 2) = -F.P s := by
  have h1 : s + 2 = (s + 1) + 1 := by ring
  rw [h1, F.shift_P, F.shift_P, Matrix.mul_assoc, matJ_sq, Matrix.mul_neg, Matrix.mul_one]

lemma MovingFrame.shift_P_sub_one {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.P (s - 1) = F.P s * (-matJ) := by
  have h := F.shift_P (s - 1)
  rw [sub_add_cancel] at h
  calc F.P (s - 1)
      = F.P (s - 1) * (matJ * (-matJ)) := by rw [matJ_mul_neg_matJ, Matrix.mul_one]
    _ = (F.P (s - 1) * matJ) * (-matJ) := (Matrix.mul_assoc _ _ _).symm
    _ = F.P s * (-matJ) := by rw [h]

lemma MovingFrame.periodic_p_sub_four {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.p (s - 4) = F.p s := by
  have h := F.periodic_p (s - 4)
  simpa [sub_add_cancel] using h.symm

def MovingFrame.affineShift {K : Set Pt} (F : MovingFrame K) (s₀ : ℝ)
    (N : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (hN : N.det = 1)
    (hq_inv : qVal ((fun x => b + matMulPt N x) '' K) = qVal K) :
    MovingFrame ((fun x => b + matMulPt N x) '' K) where
  p t := b + matMulPt N (F.p (s₀ + t))
  c t := b + matMulPt N (F.c (s₀ + t))
  P t := N * F.P (s₀ + t)
  cont_p := continuous_const.add
    (continuous_matMulPt.comp (continuous_const.prodMk (F.cont_p.comp (continuous_const.add continuous_id))))
  cont_c := continuous_const.add
    (continuous_matMulPt.comp (continuous_const.prodMk (F.cont_c.comp (continuous_const.add continuous_id))))
  cont_P := continuous_const.mul (F.cont_P.comp (continuous_const.add continuous_id))
  mem_K t := ⟨F.p (s₀ + t), F.mem_K (s₀ + t), rfl⟩
  mem_frontier t :=
    mem_frontier_affine_image N b (by rw [hN, abs_one]) (F.mem_frontier (s₀ + t))
  periodic_p t := by
    have h : s₀ + (t + 4) = (s₀ + t) + 4 := by ring
    rw [h, F.periodic_p]
  periodic_c t := by
    have h : s₀ + (t + 1) = (s₀ + t) + 1 := by ring
    rw [h, F.periodic_c]
  shift_P t := by
    have h : s₀ + (t + 1) = (s₀ + t) + 1 := by ring
    rw [h, F.shift_P, Matrix.mul_assoc]
  det_P t := by
    rw [Matrix.det_mul, hN, one_mul, F.det_P, hq_inv]
  eq_frame t i := by
    have h : s₀ + (t + (i : ℕ)) = (s₀ + t) + (i : ℕ) := by ring
    rw [h, F.eq_frame (s₀ + t) i, matMulPt_add, matMulPt_mul]
    abel
  ccw t₀ t₁ t₂ h01 h12 h20 := by
    have hsub1 : (b + matMulPt N (F.p (s₀ + t₁))) - (b + matMulPt N (F.p (s₀ + t₀))) =
        matMulPt N (F.p (s₀ + t₁) - F.p (s₀ + t₀)) := by
      rw [add_sub_add_left_eq_sub, matMulPt_sub]
    have hsub2 : (b + matMulPt N (F.p (s₀ + t₂))) - (b + matMulPt N (F.p (s₀ + t₀))) =
        matMulPt N (F.p (s₀ + t₂) - F.p (s₀ + t₀)) := by
      rw [add_sub_add_left_eq_sub, matMulPt_sub]
    rw [hsub1, hsub2, det2_matMulPt, hN, one_mul]
    exact F.ccw (s₀ + t₀) (s₀ + t₁) (s₀ + t₂) (by linarith) (by linarith) (by linarith)

def MovingFrame.reflectReverse {K : Set Pt} (F : MovingFrame K)
    (K₂ : Set Pt) (hK₂ : K₂ = (fun x => matMulPt matH x) '' K)
    (hq_inv : qVal K₂ = qVal K) : MovingFrame K₂ where
  p t := matMulPt matH (F.p (-t))
  c t := matMulPt matH (F.c (-t))
  P t := matH * F.P (-t) * matH
  cont_p := continuous_matMulPt.comp (continuous_const.prodMk (F.cont_p.comp continuous_neg))
  cont_c := continuous_matMulPt.comp (continuous_const.prodMk (F.cont_c.comp continuous_neg))
  cont_P := (continuous_const.mul (F.cont_P.comp continuous_neg)).mul continuous_const
  mem_K t := by
    rw [hK₂]
    exact ⟨F.p (-t), F.mem_K (-t), rfl⟩
  mem_frontier t := by
    have hK₂' : K₂ = (fun x => ((0 : ℝ), (0 : ℝ)) + matMulPt matH x) '' K := by
      rw [hK₂]
      congr 1
      funext x
      exact (zero_pt_add _).symm
    rw [hK₂']
    have hH : |matH.det| = 1 := by rw [matH_det]; norm_num
    have hmem := mem_frontier_affine_image matH (0, 0) hH (F.mem_frontier (-t))
    rw [zero_pt_add] at hmem
    exact hmem
  periodic_p t := by
    have h : -(t + 4) = -t - 4 := by ring
    rw [h, F.periodic_p_sub_four]
  periodic_c t := by
    have h : -(t + 1) = -t - 1 := by ring
    rw [h, F.periodic_c_sub_one]
  shift_P t := by
    have h : -(t + 1) = -t - 1 := by ring
    rw [h, F.shift_P_sub_one]
    calc matH * (F.P (-t) * (-matJ)) * matH
        = matH * F.P (-t) * 1 * (-matJ) * matH := by simp [Matrix.mul_assoc]
      _ = matH * F.P (-t) * (matH * matH) * (-matJ) * matH := by rw [matH_mul_self]
      _ = (matH * F.P (-t) * matH) * (matH * (-matJ) * matH) := by simp [Matrix.mul_assoc]
      _ = (matH * F.P (-t) * matH) * matJ := by rw [matH_mul_neg_matJ_mul_matH]
  det_P t := by
    rw [Matrix.det_mul, Matrix.det_mul, matH_det, F.det_P, hq_inv]
    ring
  eq_frame t i := by
    fin_cases i
    · have h0 : -(t + ((0 : Fin 4) : ℕ)) = -t + ((0 : Fin 4) : ℕ) := by norm_num
      have hA0 : matMulPt matH (AVert 0) = AVert 0 := by ext <;> simp [matH, matMulPt, AVert]
      change matMulPt matH (F.p (-(t + ((0 : Fin 4) : ℕ)))) =
        matMulPt matH (F.c (-t)) + matMulPt (matH * F.P (-t) * matH) (AVert 0)
      rw [h0, F.eq_frame (-t) 0, matMulPt_add, matMulPt_mul, matMulPt_mul, hA0]
    · have h1 : -(t + ((1 : Fin 4) : ℕ)) = (-t + ((3 : Fin 4) : ℕ)) - 4 := by norm_num; ring
      have hA1 : matMulPt matH (AVert 1) = AVert 3 := by ext <;> simp [matH, matMulPt, AVert]
      change matMulPt matH (F.p (-(t + ((1 : Fin 4) : ℕ)))) =
        matMulPt matH (F.c (-t)) + matMulPt (matH * F.P (-t) * matH) (AVert 1)
      rw [h1, F.periodic_p_sub_four, F.eq_frame (-t) 3, matMulPt_add, matMulPt_mul, matMulPt_mul, hA1]
    · have h2 : -(t + ((2 : Fin 4) : ℕ)) = (-t + ((2 : Fin 4) : ℕ)) - 4 := by norm_num; ring
      have hA2 : matMulPt matH (AVert 2) = AVert 2 := by ext <;> simp [matH, matMulPt, AVert]
      change matMulPt matH (F.p (-(t + ((2 : Fin 4) : ℕ)))) =
        matMulPt matH (F.c (-t)) + matMulPt (matH * F.P (-t) * matH) (AVert 2)
      rw [h2, F.periodic_p_sub_four, F.eq_frame (-t) 2, matMulPt_add, matMulPt_mul, matMulPt_mul, hA2]
    · have h3 : -(t + ((3 : Fin 4) : ℕ)) = (-t + ((1 : Fin 4) : ℕ)) - 4 := by norm_num; ring
      have hA3 : matMulPt matH (AVert 3) = AVert 1 := by ext <;> simp [matH, matMulPt, AVert]
      change matMulPt matH (F.p (-(t + ((3 : Fin 4) : ℕ)))) =
        matMulPt matH (F.c (-t)) + matMulPt (matH * F.P (-t) * matH) (AVert 3)
      rw [h3, F.periodic_p_sub_four, F.eq_frame (-t) 1, matMulPt_add, matMulPt_mul, matMulPt_mul, hA3]
  ccw t₀ t₁ t₂ h01 h12 h20 := by
    rw [← matMulPt_sub, ← matMulPt_sub, det2_matMulPt, matH_det]
    have hccw := F.ccw (-t₂) (-t₁) (-t₀) (by linarith) (by linarith) (by linarith)
    have hid : (-1 : ℝ) * det2 (F.p (-t₁) - F.p (-t₀)) (F.p (-t₂) - F.p (-t₀)) =
        det2 (F.p (-t₁) - F.p (-t₂)) (F.p (-t₀) - F.p (-t₂)) := by
      simp [det2]
      ring
    rw [hid]
    exact hccw

/-! ### Eight-Point Shoelace Sum & Normalization Identities -/

def shoelace8 (p : ℝ → Pt) (s tau : ℝ) : ℝ :=
  ∑ i : Fin 4,
    (det2 (p (s + (i : ℕ))) (p (s + (i : ℕ) + tau)) +
     det2 (p (s + (i : ℕ) + tau)) (p (s + (i : ℕ) + 1)))

lemma shoelace8_affineShift (p : ℝ → Pt) (hp : ∀ t, p (t + 4) = p t)
    (s₀ tau : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) :
    shoelace8 (fun t => b + matMulPt N (p (s₀ + t))) 0 tau =
      N.det * shoelace8 p s₀ tau := by
  have hterm : ∀ u v w : Pt,
      det2 (b + matMulPt N u) (b + matMulPt N v) +
        det2 (b + matMulPt N v) (b + matMulPt N w) =
      (det2 b (matMulPt N w) - det2 b (matMulPt N u)) +
        N.det * (det2 u v + det2 v w) := by
    intro u v w
    simp only [det2_add_left, det2_add_right, det2_self, det2_matMulPt,
      det2_antisymm (matMulPt N u) b, det2_antisymm (matMulPt N v) b]
    ring
  unfold shoelace8
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add, add_zero]
  have hp4 : p (s₀ + (3 + 1)) = p s₀ := by
    have h : s₀ + (3 + 1 : ℝ) = s₀ + 4 := by ring
    rw [h, hp s₀]
  have h1 : s₀ + (1 + tau) = s₀ + 1 + tau := by ring
  have h2 : s₀ + (2 + tau) = s₀ + 2 + tau := by ring
  have h3 : s₀ + (3 + tau) = s₀ + 3 + tau := by ring
  have h11 : s₀ + (1 + 1 : ℝ) = s₀ + 2 := by ring
  have h21 : s₀ + (2 + 1 : ℝ) = s₀ + 3 := by ring
  have h31 : s₀ + (3 + 1 : ℝ) = s₀ + 4 := by ring
  rw [h1, h2, h3, h11, h21, h31, hp s₀]
  rw [hterm, hterm, hterm, hterm]
  have hs1 : s₀ + 1 + (1 : ℝ) = s₀ + 2 := by ring
  have hs2 : s₀ + 2 + (1 : ℝ) = s₀ + 3 := by ring
  have hs3 : s₀ + 3 + (1 : ℝ) = s₀ + 4 := by ring
  rw [hs1, hs2, hs3, hp s₀]
  ring

private lemma p_add_tau_of_normalized {K : Set Pt} (F : MovingFrame K)
    (tau u k e d : ℝ)
    (hcTau : F.c tau = (u, 0))
    (hPTau : F.P tau = !![k + e, -k + d; k + d, k - e]) (i : Fin 4) :
    F.p ((i : ℕ) + tau) = (u, 0) + matMulPt !![k + e, -k + d; k + d, k - e] (AVert i) := by
  rw [add_comm ((i : ℕ) : ℝ) tau, F.eq_frame tau i, hcTau, hPTau]

lemma shoelace8_normalized {K : Set Pt} (F : MovingFrame K)
    (tau u k e d : ℝ)
    (hA : ∀ i : Fin 4, F.p (i : ℕ) = AVert i)
    (hcTau : F.c tau = (u, 0))
    (hPTau : F.P tau = !![k + e, -k + d; k + d, k - e]) :
    shoelace8 F.p 0 tau = 8 * k := by
  have hp0 : F.p 0 = (1, 0) := by simpa [AVert] using hA 0
  have hp1 : F.p 1 = (0, 1) := by simpa [AVert] using hA 1
  have hp2 : F.p 2 = (-1, 0) := by simpa [AVert] using hA 2
  have hp3 : F.p 3 = (0, -1) := by simpa [AVert] using hA 3
  have hp4 : F.p (3 + 1) = (1, 0) := by
    have h : (3 + 1 : ℝ) = 0 + 4 := by ring
    rw [h, F.periodic_p 0, hp0]
  have hb0 : F.p tau = (u + k + e, k + d) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_add] at h
    rw [h]
    apply Prod.ext
    · simp [matMulPt, AVert]; ring
    · simp [matMulPt, AVert]
  have hb1 : F.p (1 + tau) = (u - k + d, k - e) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 1
    simp only [Fin.val_one, Nat.cast_one] at h
    rw [h]
    apply Prod.ext
    · simp [matMulPt, AVert]; ring
    · simp [matMulPt, AVert]
  have hb2 : F.p (2 + tau) = (u - k - e, -k - d) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 2
    simp only [Fin.val_two, Nat.cast_ofNat] at h
    rw [h]; ext <;> simp [matMulPt, AVert] <;> ring
  have hb3 : F.p (3 + tau) = (u + k - d, -k + e) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 3
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat] at h
    rw [h]; ext <;> simp [matMulPt, AVert] <;> ring
  unfold shoelace8
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add, add_zero]
  have h11 : (1 + 1 : ℝ) = 2 := by norm_num
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  rw [h11, h21, hp0, hp1, hp2, hp3, hp4, hb0, hb1, hb2, hb3]
  simp [det2]
  ring

lemma four_mul_k_pos_of_normalized {K : Set Pt} (F : MovingFrame K)
    (tau u k e d : ℝ)
    (htau0 : 0 < tau) (htau1 : tau < 1)
    (hA : ∀ i : Fin 4, F.p (i : ℕ) = AVert i)
    (hcTau : F.c tau = (u, 0))
    (hPTau : F.P tau = !![k + e, -k + d; k + d, k - e]) :
    0 < 4 * k := by
  have hp0 : F.p 0 = (1, 0) := by simpa [AVert] using hA 0
  have hp1 : F.p 1 = (0, 1) := by simpa [AVert] using hA 1
  have hp2 : F.p 2 = (-1, 0) := by simpa [AVert] using hA 2
  have hp3 : F.p 3 = (0, -1) := by simpa [AVert] using hA 3
  have hp4 : F.p 4 = (1, 0) := by
    have h : (4 : ℝ) = 0 + 4 := by ring
    rw [h, F.periodic_p 0, hp0]
  have hb0 : F.p tau = (u + k + e, k + d) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_add] at h
    rw [h]
    apply Prod.ext
    · simp [matMulPt, AVert]; ring
    · simp [matMulPt, AVert]
  have hb1 : F.p (1 + tau) = (u - k + d, k - e) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 1
    simp only [Fin.val_one, Nat.cast_one] at h
    rw [h]
    apply Prod.ext
    · simp [matMulPt, AVert]; ring
    · simp [matMulPt, AVert]
  have hb2 : F.p (2 + tau) = (u - k - e, -k - d) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 2
    simp only [Fin.val_two, Nat.cast_ofNat] at h
    rw [h]; ext <;> simp [matMulPt, AVert] <;> ring
  have hb3 : F.p (3 + tau) = (u + k - d, -k + e) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 3
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat] at h
    rw [h]; ext <;> simp [matMulPt, AVert] <;> ring
  have hT0 := F.ccw 0 tau 1 (by linarith) (by linarith) (by linarith)
  have hT1 := F.ccw 1 (1 + tau) 2 (by linarith) (by linarith) (by linarith)
  have hT2 := F.ccw 2 (2 + tau) 3 (by linarith) (by linarith) (by linarith)
  have hT3 := F.ccw 3 (3 + tau) 4 (by linarith) (by linarith) (by linarith)
  rw [hp0, hp1, hb0] at hT0
  rw [hp1, hp2, hb1] at hT1
  rw [hp2, hp3, hb2] at hT2
  rw [hp3, hp4, hb3] at hT3
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at hT0 hT1 hT2 hT3
  linarith

lemma u_add_E_le_of_normalized {K : Set Pt} (F : MovingFrame K)
    (tau u k e d : ℝ)
    (htau0 : 0 < tau) (htau1 : tau < 1)
    (hA : ∀ i : Fin 4, F.p (i : ℕ) = AVert i)
    (hcTau : F.c tau = (u, 0))
    (hPTau : F.P tau = !![k + e, -k + d; k + d, k - e]) :
    u + (e + d) ≤ 2 * k - 1 := by
  have hp1 : F.p 1 = (0, 1) := by simpa [AVert] using hA 1
  have hp2 : F.p 2 = (-1, 0) := by simpa [AVert] using hA 2
  have hb1 : F.p (1 + tau) = (u - k + d, k - e) := by
    have h := p_add_tau_of_normalized F tau u k e d hcTau hPTau 1
    simp only [Fin.val_one, Nat.cast_one] at h
    rw [h]
    apply Prod.ext
    · simp [matMulPt, AVert]; ring
    · simp [matMulPt, AVert]
  have hT1 := F.ccw 1 (1 + tau) 2 (by linarith) (by linarith) (by linarith)
  rw [hp1, hp2, hb1] at hT1
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at hT1
  linarith

theorem InterlacedData.two_k_sub_one_lt_half {K : Set Pt} (D : InterlacedData K) :
    2 * D.k - 1 < 1 / 2 := by
  have hsq : (2 * D.k) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have h1 := D.hdet
    have h2 := D.hEF
    linarith
  have hk_pos : 0 < 2 * D.k := by linarith [D.hk_pos]
  nlinarith

theorem InterlacedData.two_k_eq_sqrt {K : Set Pt} (D : InterlacedData K) :
    2 * D.k = Real.sqrt (2 + (D.e + D.d) ^ 2 + (D.e - D.d) ^ 2) := by
  rw [← D.hdet, Real.sqrt_sq (by linarith [D.hk_pos])]

/-! ### Proposition 3.7: Existence of Interlaced Data -/

theorem exists_interlaced_of_frame (K : Set Pt) (F : MovingFrame K)
    (hq : qVal K = 4) (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    (h_aff_inv : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt), |M.det| = 1 →
      area ((fun x => b + matMulPt M x) '' K) = area K ∧
      qVal ((fun x => b + matMulPt M x) '' K) = qVal K)
    (h_oct_area : ∀ s tau : ℝ, 0 < tau → tau < 1 →
      shoelace8 F.p s tau ≤ 2 * area K) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt), |M.det| = 1 ∧
      Nonempty (InterlacedData ((fun x => b + matMulPt M x) '' K)) := by
  have hdetP : ∀ s, (F.P s).det = 1 := fun s => by rw [F.det_P s, hq]; norm_num
  let Mfn : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s t => matInv2 (F.P s) * F.P (s + t)
  let zfn : ℝ → ℝ → Pt := fun s t => matMulPt (matInv2 (F.P s)) (F.c (s + t) - F.c s)
  let f : ℝ → ℝ → ℂ := fun s t =>
    (((Mfn s t 0 0 + Mfn s t 1 1) - (Mfn s t 1 0 - Mfn s t 0 1) : ℝ) : ℂ) +
      Complex.I * ((zfn s t).2 : ℂ)
  have hM_cont : Continuous (Function.uncurry Mfn) := by
    have h1 : Continuous (fun p : ℝ × ℝ => matInv2 (F.P p.1)) :=
      continuous_matInv2.comp (F.cont_P.comp continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ => F.P (p.1 + p.2)) :=
      F.cont_P.comp (continuous_fst.add continuous_snd)
    exact h1.mul h2
  have hz_cont : Continuous (Function.uncurry zfn) := by
    have h1 : Continuous (fun p : ℝ × ℝ => matInv2 (F.P p.1)) :=
      continuous_matInv2.comp (F.cont_P.comp continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ => F.c (p.1 + p.2) - F.c p.1) :=
      (F.cont_c.comp (continuous_fst.add continuous_snd)).sub (F.cont_c.comp continuous_fst)
    exact continuous_matMulPt.comp (h1.prodMk h2)
  have hf_cont : Continuous (Function.uncurry f) := by
    have hent : ∀ i j : Fin 2, Continuous (fun p : ℝ × ℝ => Function.uncurry Mfn p i j) :=
      fun i j => (continuous_matEntry i j).comp hM_cont
    have hre : Continuous (fun p : ℝ × ℝ =>
        (Function.uncurry Mfn p 0 0 + Function.uncurry Mfn p 1 1) -
          (Function.uncurry Mfn p 1 0 - Function.uncurry Mfn p 0 1)) :=
      ((hent 0 0).add (hent 1 1)).sub ((hent 1 0).sub (hent 0 1))
    have him : Continuous (fun p : ℝ × ℝ => (Function.uncurry zfn p).2) :=
      continuous_snd.comp hz_cont
    exact (Complex.continuous_ofReal.comp hre).add
      (continuous_const.mul (Complex.continuous_ofReal.comp him))
  have hf0 : ∀ s, f s 0 = 2 := by
    intro s
    have hM0 : Mfn s 0 = 1 := by
      simp only [Mfn, add_zero, matInv2_mul_self, hdetP s, one_smul]
    have hz0 : zfn s 0 = (0, 0) := by
      simp only [zfn, add_zero, sub_self]
      exact matMulPt_zero _
    simp only [f, hM0, hz0]
    norm_num
  have hf1 : ∀ s, f s 1 = -2 := by
    intro s
    have hM1 : Mfn s 1 = matJ := by
      simp only [Mfn, F.shift_P s, ← Matrix.mul_assoc, matInv2_mul_self, hdetP s, one_smul,
        Matrix.one_mul]
    have hz1 : zfn s 1 = (0, 0) := by
      simp only [zfn, F.periodic_c s, sub_self]
      exact matMulPt_zero _
    simp only [f, hM1, hz1, matJ]
    norm_num
  have hM_sym : ∀ s t, Mfn (s + 2) t = Mfn s t := by
    intro s t
    have hadd : (s + 2) + t = (s + t) + 2 := by ring
    simp only [Mfn, hadd, F.shift_P_two, matInv2_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hz_sym : ∀ s t, zfn (s + 2) t = -zfn s t := by
    intro s t
    have hadd : (s + 2) + t = (s + t) + 2 := by ring
    simp only [zfn, hadd, F.shift_P_two, F.periodic_c_two, matInv2_neg, matMulPt_neg_mat]
  have hfsym : ∀ s t, f (s + 2) t = starRingEnd ℂ (f s t) := by
    intro s t
    simp only [f, hM_sym s t, hz_sym s t, Prod.snd_neg, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    ring
  obtain ⟨s₀, _, tau, ⟨htau0, htau1⟩, hfzero⟩ := rectangle_zero f hf_cont hf0 hf1 hfsym
  have hfzero_re : (Mfn s₀ tau 0 0 + Mfn s₀ tau 1 1) - (Mfn s₀ tau 1 0 - Mfn s₀ tau 0 1) = 0 := by
    have h := congrArg Complex.re hfzero
    simpa [f] using h
  have hfzero_im : (zfn s₀ tau).2 = 0 := by
    have h := congrArg Complex.im hfzero
    simpa [f] using h
  have hs1_exists : ∃ s₁ : ℝ,
      Mfn s₁ tau 0 0 + Mfn s₁ tau 1 1 = Mfn s₁ tau 1 0 - Mfn s₁ tau 0 1 ∧
      (zfn s₁ tau).2 = 0 ∧ 0 ≤ (zfn s₁ tau).1 := by
    by_cases hu0 : 0 ≤ (zfn s₀ tau).1
    · exact ⟨s₀, by linarith, hfzero_im, hu0⟩
    · refine ⟨s₀ + 2, ?_, ?_, ?_⟩
      · rw [hM_sym]; linarith
      · rw [hz_sym, Prod.snd_neg, hfzero_im, neg_zero]
      · rw [hz_sym, Prod.fst_neg]; linarith
  obtain ⟨s₁, htrace, hz2, hu_nonneg⟩ := hs1_exists
  let N₁ : Matrix (Fin 2) (Fin 2) ℝ := matInv2 (F.P s₁)
  let b₁ : Pt := -matMulPt N₁ (F.c s₁)
  have hN₁_det : N₁.det = 1 := by rw [matInv2_det, hdetP s₁]
  have hN₁_abs : |N₁.det| = 1 := by rw [hN₁_det, abs_one]
  obtain ⟨harea1, hq1⟩ := h_aff_inv N₁ b₁ hN₁_abs
  let K₁ : Set Pt := (fun x => b₁ + matMulPt N₁ x) '' K
  let F₁ : MovingFrame K₁ := F.affineShift s₁ N₁ b₁ hN₁_det hq1
  have hF₁_c0 : F₁.c 0 = (0, 0) := by
    change b₁ + matMulPt N₁ (F.c (s₁ + 0)) = (0, 0)
    simp only [b₁, add_zero, neg_add_cancel]
    rfl
  have hF₁_P0 : F₁.P 0 = 1 := by
    change N₁ * F.P (s₁ + 0) = 1
    simp only [N₁, add_zero, matInv2_mul_self, hdetP s₁, one_smul]
  have hF₁_A : ∀ i : Fin 4, F₁.p (i : ℕ) = AVert i := by
    intro i
    have h := F₁.eq_frame 0 i
    rw [zero_add, hF₁_c0, hF₁_P0, matMulPt_one, zero_pt_add] at h
    exact h
  set u : ℝ := (zfn s₁ tau).1
  have hF₁_cTau : F₁.c tau = (u, 0) := by
    have hc : F₁.c tau = zfn s₁ tau := by
      change -matMulPt N₁ (F.c s₁) + matMulPt N₁ (F.c (s₁ + tau)) =
        matMulPt N₁ (F.c (s₁ + tau) - F.c s₁)
      rw [matMulPt_sub]
      abel
    rw [hc]
    ext
    · rfl
    · exact hz2
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := Mfn s₁ tau
  have hF₁_PTau_eq : F₁.P tau = M₁ := rfl
  set k : ℝ := (M₁ 0 0 + M₁ 1 1) / 2
  set e : ℝ := (M₁ 0 0 - M₁ 1 1) / 2
  set d : ℝ := (M₁ 1 0 + M₁ 0 1) / 2
  have hM₁_form : M₁ = !![k + e, -k + d; k + d, k - e] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k, e, d] <;> linarith
  have hF₁_PTau : F₁.P tau = !![k + e, -k + d; k + d, k - e] := by
    rw [hF₁_PTau_eq, hM₁_form]
  have hM₁_det : M₁.det = 1 := by
    simp only [M₁, Mfn, Matrix.det_mul, matInv2_det, hdetP, mul_one]
  have hdet_eq : (2 * k) ^ 2 = 2 + (e + d) ^ 2 + (e - d) ^ 2 := by
    have hd : (!![k + e, -k + d; k + d, k - e] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [← hM₁_form]
      exact hM₁_det
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd
    nlinarith
  have hk_pos : 0 < 4 * k :=
    four_mul_k_pos_of_normalized F₁ tau u k e d htau0 htau1 hF₁_A hF₁_cTau hF₁_PTau
  have hk_le_K : 4 * k ≤ area K := by
    have h8k : shoelace8 F₁.p 0 tau = 8 * k :=
      shoelace8_normalized F₁ tau u k e d hF₁_A hF₁_cTau hF₁_PTau
    have hshift : shoelace8 F₁.p 0 tau = N₁.det * shoelace8 F.p s₁ tau :=
      shoelace8_affineShift F.p F.periodic_p s₁ tau N₁ b₁
    have hoct : shoelace8 F.p s₁ tau ≤ 2 * area K := h_oct_area s₁ tau htau0 htau1
    rw [hN₁_det, one_mul] at hshift
    linarith
  have hEF_le : (e + d) ^ 2 + (e - d) ^ 2 ≤ 2 / 9 := by
    have h2k_le : 2 * k ≤ 2 * Real.sqrt 5 / 3 := by linarith
    have h2k_pos : 0 ≤ 2 * k := by linarith
    have hsq_le : (2 * k) ^ 2 ≤ (2 * Real.sqrt 5 / 3) ^ 2 := by
      nlinarith [sqrt5_pos]
    have h5 : (2 * Real.sqrt 5 / 3) ^ 2 = 20 / 9 := by
      have hs := sqrt5_sq
      nlinarith
    linarith
  by_cases hE_nonneg : 0 ≤ e + d
  · refine ⟨N₁, b₁, hN₁_abs, ⟨{
      frame := F₁
      tau := tau
      htau0 := htau0
      htau1 := htau1
      u := u
      k := k
      e := e
      d := d
      hA := hF₁_A
      hc0 := hF₁_c0
      hP0 := hF₁_P0
      hcTau := hF₁_cTau
      hPTau := hF₁_PTau
      hk_pos := hk_pos
      hk_le := by rw [harea1]; exact hk_le_K
      hdet := hdet_eq
      hEF := hEF_le
      hu := hu_nonneg
      hE := hE_nonneg
      huE := u_add_E_le_of_normalized F₁ tau u k e d htau0 htau1 hF₁_A hF₁_cTau hF₁_PTau
    }⟩⟩
  · let N₂ : Matrix (Fin 2) (Fin 2) ℝ := matH * N₁
    let b₂ : Pt := matMulPt matH b₁
    have hN₂_abs : |N₂.det| = 1 := by
      rw [Matrix.det_mul, matH_det, hN₁_det]
      norm_num
    obtain ⟨harea2, hq2⟩ := h_aff_inv N₂ b₂ hN₂_abs
    let K₂ : Set Pt := (fun x => b₂ + matMulPt N₂ x) '' K
    have hK₂_eq : K₂ = (fun x => matMulPt matH x) '' K₁ := by
      simp only [K₂, K₁, Set.image_image]
      congr 1
      ext x
      · simp [b₂, N₂, matMulPt_add, matMulPt_mul]
      · simp [b₂, N₂, matMulPt_add, matMulPt_mul]
    have hq21 : qVal K₂ = qVal K₁ := by rw [hq2, hq1]
    let F₂ : MovingFrame K₂ := F₁.reflectReverse K₂ hK₂_eq hq21
    set tau' : ℝ := 1 - tau
    have htau'0 : 0 < tau' := by linarith
    have htau'1 : tau' < 1 := by linarith
    have hF₂_c0 : F₂.c 0 = (0, 0) := by
      change matMulPt matH (F₁.c (-0)) = (0, 0)
      rw [neg_zero, hF₁_c0, matMulPt_zero]
    have hF₂_P0 : F₂.P 0 = 1 := by
      change matH * F₁.P (-0) * matH = 1
      rw [neg_zero, hF₁_P0, Matrix.mul_one, matH_mul_self]
    have hF₂_A : ∀ i : Fin 4, F₂.p (i : ℕ) = AVert i := by
      intro i
      have h := F₂.eq_frame 0 i
      rw [zero_add, hF₂_c0, hF₂_P0, matMulPt_one, zero_pt_add] at h
      exact h
    have hF₂_cTau' : F₂.c tau' = (u, 0) := by
      change matMulPt matH (F₁.c (-(1 - tau))) = (u, 0)
      have ht : -(1 - tau) = tau - 1 := by ring
      rw [ht, F₁.periodic_c_sub_one, hF₁_cTau]
      ext <;> simp [matH, matMulPt]
    set e' : ℝ := -d
    set d' : ℝ := -e
    have hF₂_PTau' : F₂.P tau' = !![k + e', -k + d'; k + d', k - e'] := by
      change matH * F₁.P (-(1 - tau)) * matH = !![k + e', -k + d'; k + d', k - e']
      have ht : -(1 - tau) = tau - 1 := by ring
      rw [ht, F₁.shift_P_sub_one, hF₁_PTau]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matH, matJ, Matrix.mul_apply, Fin.sum_univ_two, e', d'] <;> ring
    have hdet' : (2 * k) ^ 2 = 2 + (e' + d') ^ 2 + (e' - d') ^ 2 := by
      have : (e' + d') ^ 2 + (e' - d') ^ 2 = (e + d) ^ 2 + (e - d) ^ 2 := by
        simp only [e', d']; ring
      linarith
    have hEF' : (e' + d') ^ 2 + (e' - d') ^ 2 ≤ 2 / 9 := by
      have : (e' + d') ^ 2 + (e' - d') ^ 2 = (e + d) ^ 2 + (e - d) ^ 2 := by
        simp only [e', d']; ring
      linarith
    have hE' : 0 ≤ e' + d' := by
      simp only [e', d']; linarith
    refine ⟨N₂, b₂, hN₂_abs, ⟨{
      frame := F₂
      tau := tau'
      htau0 := htau'0
      htau1 := htau'1
      u := u
      k := k
      e := e'
      d := d'
      hA := hF₂_A
      hc0 := hF₂_c0
      hP0 := hF₂_P0
      hcTau := hF₂_cTau'
      hPTau := hF₂_PTau'
      hk_pos := hk_pos
      hk_le := by rw [harea2]; exact hk_le_K
      hdet := hdet'
      hEF := hEF'
      hu := hu_nonneg
      hE := hE'
      huE := u_add_E_le_of_normalized F₂ tau' u k e' d' htau'0 htau'1 hF₂_A hF₂_cTau' hF₂_PTau'
    }⟩⟩

end KuperbergArea
