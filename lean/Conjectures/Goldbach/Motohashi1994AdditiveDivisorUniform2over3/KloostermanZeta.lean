import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.DyadicSums
-- SPDX-License-Identifier: Apache-2.0

/-! Bounds for the Poincaré vectors and the continuation of the
Kloosterman zeta functions. Integrate the resulting estimates
against the log-scale weights. -/

/-! ## Poincare Norm -/

section
/-! A uniform fourth-root bound for a single normalized Poincaré vector. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set MeasureTheory DISoft.SR
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace

private theorem row_rescale {m y : ℝ} (hm : 0 < m) (hy : 0 < y)
    (σ η e D : ℝ) :
    m^(2*σ-1) * (y^(σ-2)*e) *
        (y^σ + D*m^η*(m/y)^(-(σ-3/4-η))*y^(1-σ)) =
      m * ((m*y)^(2*σ-2)*e) + D*m^(1/2+3*η)*m * ((m*y)^(σ-7/4-η)*e) := by
  have h1 : m^(2*σ-1) = m*m^(2*σ-2) := by
    rw [show 2*σ-1 = 1+(2*σ-2) by ring, Real.rpow_add hm 1,Real.rpow_one]
  have h2 : y^(σ-2)*y^σ = y^(2*σ-2) := by rw [←Real.rpow_add hy];congr 1;ring
  have h3 : m^(2*σ-1)*m^η*m^(-(σ-3/4-η)) = m^(1/2+3*η)*m*m^(σ-7/4-η) := by
    conv_rhs => lhs;rhs;rw [←Real.rpow_one m]
    rw [←Real.rpow_add hm,←Real.rpow_add hm,←Real.rpow_add hm,←Real.rpow_add hm]
    congr 1
    ring
  have h4 : y^(σ-2)*y^(σ-3/4-η)*y^(1-σ) = y^(σ-7/4-η) := by
    rw [←Real.rpow_add hy,←Real.rpow_add hy];congr 1;ring
  rw [Real.div_rpow hm.le hy.le,Real.rpow_neg hy.le (σ-3/4-η),div_inv_eq_mul,
    Real.mul_rpow hm.le hy.le, Real.mul_rpow hm.le hy.le,mul_add]
  apply congrArg₂ (·+·)
  · rw [h1,←h2];ring
  · rw [←h4, show D*m^(1/2+3*η)*m*(m^(σ-7/4-η)*(y^(σ-2)*y^(σ-3/4-η)*y^(1-σ))*e) =
      D*(m^(1/2+3*η)*m*m^(σ-7/4-η))*(y^(σ-2)*y^(σ-3/4-η)*y^(1-σ))*e by ring,←h3]
    ring

theorem row_dominate {m y σ η D : ℝ} (hm : 1 ≤ m) (hy : 0 < y)
    (hs : 3/2 ≤ σ) (hs' : σ ≤ 7/2) (he : 0 < η) (he' : η ≤ 1/4) (hD : 0 ≤ D) :
    m^(2*σ-1) * (y^(σ-2)*Real.exp (-2*Real.pi*m*y)) *
        (y^σ + D*m^η*(m/y)^(-(σ-3/4-η))*y^(1-σ)) ≤
      (1+D)*m^(1/2+3*η)*m*envelope (m*y) := by
  have hp := one_pos.trans_le hm
  rw [row_rescale hp hy, mul_assoc (-2*Real.pi)]
  have h1 := envelope_dom (t:=2*σ-2) (mul_pos hp hy) (by linarith) (by linarith)
  have h2 := envelope_dom (t:=σ-7/4-η) (mul_pos hp hy) (by linarith) (by linarith)
  have h3 := Real.one_le_rpow hm (by positivity : 0 ≤ 1/2+3*η)
  have h4 := envelope_nonneg (mul_nonneg hp.le hy.le)
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 hp.le)
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D*m^(1/2+3*η)*m))).trans
  nlinarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg hp.le h4)]

theorem poincare_sq {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℕ} {s : ℂ}, 1 ≤ m → 3/2 ≤ s.re → s.re ≤ 7/2 →
      (m:ℝ)^(2*s.re-1)*‖PL2 m s‖^2 ≤ D*(m:ℝ)^(1/2+3*η) := by
  obtain ⟨A,hA,H⟩ := diagonal_profile he he'
  let S := ∫ z in Ioi (0:ℝ),envelope z
  refine ⟨(1+A)*(1+|S|),by positivity,?_⟩
  intro m s hm hs hs'
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 < s.re := by linarith
  obtain ⟨B,hB⟩ := poinc_bdd hm (σ₀:=s.re) (σ₁:=s.re) hs1
  have eq := inner_PL2_toL2 hm hs1 (stronglyMeasurable_poinc hm hs1) (poinc_isModInv m s)
    (fun z => (hB s le_rfl le_rfl z).1)
  let F (y : ℝ) := (y:ℂ)^(s-2) * (Real.exp (-2*Real.pi*m*y):ℂ) * conj (fcoef m (poinc m s) y)
  change ⟪PL2 m s, PL2 m s⟫_ℂ = conj (∫ y in Ioi (0:ℝ), F y) at eq
  have hnorm : ‖PL2 m s‖^2 = ‖∫ y in Ioi (0:ℝ), F y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),inner_self_re_eq_norm,eq,RCLike.norm_conj]
  let P := (m:ℝ)^(2*s.re-1)
  have hp : 0 ≤ P := by unfold P; positivity
  have major (y : ℝ) (hy : 0 < y) :
      ‖(P:ℂ)*F y‖ ≤ (1+A)*(m:ℝ)^(1/2+3*η)*m*envelope (m*y) := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),RCLike.norm_conj,show (s-2).re = s.re-2 by simp]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (H hm hs hs' hy) (by positivity)).trans
      (row_dominate hm1 hy hs hs' he he' hA)
  have b := scale_envelope hmp major
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at b
  rw [hnorm]
  apply b.trans
  have hsS : S ≤ 1+|S| := by linarith [le_abs_self S]
  exact (mul_le_mul_of_nonneg_left hsS (by positivity : 0 ≤ (1+A)*(m:ℝ)^(1/2+3*η))).trans_eq (by ring)

/-- Uniform in the imaginary part on the full strip required by both continuations. -/
theorem poincare_norm {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℕ} {s : ℂ}, 1 ≤ m → 3/2 ≤ s.re → s.re ≤ 7/2 →
      (m:ℝ)^(s.re-1/2)*‖PL2 m s‖ ≤ D*(m:ℝ)^(1/4+2*η) := by
  obtain ⟨B,hB,H⟩ := poincare_sq he he'
  refine ⟨Real.sqrt B,by positivity,?_⟩
  intro m s hm hs hs'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 := one_pos.trans_le h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hB.le,←Real.rpow_mul_natCast h0.le,←Real.rpow_mul_natCast h0.le]
  push_cast
  rw [show (s.re-1/2)*2=2*s.re-1 by ring]
  exact (H hm hs hs').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hB.le)

end UniformDivisor.Spectral
end
end

/-! ## Kernel Bound -/

section
/-! A fourth-root majorant for the two remainders in the Kloosterman zeta functions. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real MeasureTheory DiAdditiveResearch.Signed DISoft DISoft.SR

theorem kernel_uniform {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℂ} {ξ : ℝ}, 1/2+η ≤ s.re → 0 ≤ ξ →
      ‖Kker s ξ‖ ≤ C ∧ ‖oppKernel s ξ‖ ≤ C := by
  let F (p : ℝ × ℝ) := p.1 * Real.exp (-2*Real.pi*p.1) * (1+p.2^2)^(-(1/2+η))
  have fi : Integrable F μK := integrable_majorant (by linarith)
  have fp : 0 ≤ ∫ p, F p ∂μK := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_pos_fst] with p hp
    change 0 ≤ F p
    unfold F
    positivity
  refine ⟨_,fp,?_⟩
  intro s ξ hs hξ
  have h (p : ℝ × ℝ) (hp : 0 < p.1) : ‖kint s ξ p.1 p.2‖ ≤ F p := by
    apply (norm_kint_le s hξ _ _ hp).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg p.2]) (neg_le_neg hs)) (by positivity)
  constructor
  · rw [Kker_eq_prod (by linarith) hξ]
    exact norm_integral_le_of_norm_le fi (ae_pos_fst.mono h)
  · apply norm_integral_le_of_norm_le fi
    filter_upwards [ae_pos_fst] with p hp
    simpa only [oppIntegrand,norm_mul,flipPhase_norm,one_mul] using h p hp

theorem kernel_quarter {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℂ} {ξ : ℝ}, 1/2+η ≤ s.re → 0 < ξ →
      ‖Dker s ξ‖ ≤ C*ξ^(1/4:ℝ) ∧ ‖oppKernel s ξ - A s‖ ≤ C*ξ^(1/4:ℝ) := by
  obtain ⟨B,hB,H⟩ := kernel_uniform he
  refine ⟨Real.pi+2*B,by positivity,?_⟩
  intro s ξ hs hp
  have hs' : 1/2 < s.re := by linarith
  rcases le_total ξ 1 with h|h
  · have hξ : ξ ≤ ξ^(1/4:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp h (by norm_num : (1/4:ℝ) ≤ 1)
    have u := mul_le_mul (by linarith : Real.pi ≤ Real.pi+2*B) hξ hp.le (by positivity)
    exact ⟨(norm_Dker_le hs' hp.le).trans u,(norm_oppKernel_sub_A hs' hp.le).trans u⟩
  · have ha : ‖A s‖ ≤ B := by rw [←Kker_zero hs']; exact (H hs le_rfl).1
    have u : B+B ≤ (Real.pi+2*B)*ξ^(1/4:ℝ) :=
      (by linarith [Real.pi_pos] : B+B ≤ Real.pi+2*B).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h (by norm_num)))
    exact ⟨(norm_sub_le_of_le (H hs hp.le).1 ha).trans u,(norm_sub_le_of_le (H hs hp.le).2 ha).trans u⟩

theorem rem_term_weight {η C x : ℝ} {q m : ℕ} {s z u : ℂ}
    (_hC : 0 ≤ C) (hx : 0 < x) (hq : 1 ≤ q) (hs : 1/2+η ≤ s.re)
    (hz : ‖z‖ ≤ weight m q * (q:ℝ)^(1/2:ℝ)) (hu : ‖u‖ ≤ C*(x/(q:ℝ)^2)^(1/4:ℝ)) :
    ‖z*(q:ℂ)^(-2*s)*u‖ ≤ C*x^(1/4:ℝ) * (weight m q * (q:ℝ)^(-1-2*η)) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 := one_pos.trans_le hq1
  have hw := weight_nonneg m q
  rw [norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos (by omega : 0 < q),
    show (-2*s).re = -2*s.re by simp]
  have e := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2*s.re ≤ -1-2*η)
  apply (mul_le_mul (mul_le_mul hz e (by positivity) (by positivity)) hu (norm_nonneg _) (by positivity)).trans_eq
  rw [Real.div_rpow hx.le (sq_nonneg _),← Real.rpow_natCast_mul hq0.le]
  push_cast
  rw [show (2:ℝ)*(1/4) = 1/2 by ring]
  field_simp

theorem remainders {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ} {s : ℂ}, 1 ≤ m → 1 ≤ n → 1/2+η ≤ s.re →
      ‖rKl m n s‖ ≤ C*((m:ℝ)*n)^(1/4+2*η) ∧
      ‖∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s‖ ≤ C*((m:ℝ)*n)^(1/4+2*η) := by
  obtain ⟨B,hB,K⟩ := kernel_quarter he
  obtain ⟨D,hD,S⟩ := weight_tsum he
  refine ⟨B*D,by positivity,?_⟩
  intro m n s hm hn hs
  let x := (m:ℝ)*n
  have mp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le mp np
  have xp := one_pos.trans_le x1
  have b {u : ℕ} (hu : (u:ℝ) ≤ x) :
      B*x^(1/4:ℝ) * (D*(u:ℝ)^η) ≤ B*D*x^(1/4+2*η) := by
    have h := (Real.rpow_le_rpow (Nat.cast_nonneg _) hu he.le).trans
      (Real.rpow_le_rpow_of_exponent_le x1 (by linarith : η ≤ 2*η))
    rw [Real.rpow_add xp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hD.le)
      (by positivity : 0 ≤ B*x^(1/4:ℝ))).trans_eq (by ring)
  have aux (c : ℕ) : 0 < x/((c+1:ℕ):ℝ)^2 := by positivity
  constructor
  · unfold rKl
    apply le_trans _ (b (u:=n) (le_mul_of_one_le_left (Nat.cast_nonneg _) mp))
    apply S hn (by positivity)
    intro c
    push_cast only [Nat.cast_mul]
    exact rem_term_weight hB.le xp (by omega) hs (weil_klT_weight (c+1) hn m) (K hs (aux c)).1
  · apply le_trans _ (b (u:=m) (le_mul_of_one_le_right (Nat.cast_nonneg _) np))
    apply S hm (by positivity)
    intro c
    exact rem_term_weight hB.le xp (by omega) hs (weil_signed_weight (c+1) hm (-(n:ℤ))) (K hs (aux c)).2

end UniformDivisor.Spectral
end
end

/-! ## Zeta Vectors -/

section
/-! Uniform bounds for the vectors occurring in both signed continuations. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real DISoft DISoft.SR DiAdditiveResearch.Signed
open scoped ComplexConjugate InnerProductSpace

theorem res_bound {η : ℝ} (he : 0 < η) {s : ℂ}
    (hs : 1/2+η ≤ s.re) (hs' : s.re ≤ 3/2) :
    ‖s‖*‖res Tc (lam s)‖ ≤ max (3/η^2) (3/(2*η)) := by
  have hr := norm_res_Tc_le (lam_mem_slit (s:=s) (by linarith))
  exact (mul_le_mul_of_nonneg_left hr (norm_nonneg s)).trans
    ((show ‖s‖*(1/slitDist (1/4) (s*(1-s))) = ‖s‖/slitDist (1/4) (s*(1-s)) by ring).le.trans
      (spectral_height_ratio he hs hs'))

theorem vector_bounds {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℕ} {s : ℂ}, 1 ≤ m → 1/2 ≤ s.re → s.re ≤ 3/2 →
      let V := D*(m:ℝ)^(1/4+2*η)
      ‖Uv m (singleCoeff m) s‖ ≤ V ∧ ‖Hp m (singleCoeff m) (conj s)‖ ≤ V ∧
      (m:ℝ)*‖PL2 m (s+1)‖ ≤ V ∧ (m:ℝ)^2*‖PL2 m (s+2)‖ ≤ V := by
  obtain ⟨D,hD,H⟩ := poincare_norm he he'
  refine ⟨D,hD,?_⟩
  intro m s hm hs hs'
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < m := hm
  have u := H (s:=s+1) hm (by simp;linarith) (by simp;linarith)
  have v := H (s:=conj s+2) hm (by simp;linarith) (by simp;linarith)
  have w := H (s:=s+2) hm (by simp;linarith) (by simp;linarith)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Uv_eq_sum _ _ (by linarith),Finset.sum_eq_single m]
    · simp only [singleCoeff,↓reduceIte,one_mul,norm_smul,Complex.norm_natCast_cpow_of_pos p]
      rw [show (s+1/2).re = (s+1).re-1/2 by simp;ring]
      exact u
    · intro j _ hj; simp [singleCoeff,hj]
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)).elim
  · rw [Hp_eq_sum _ _ (by rw [Complex.conj_re];linarith),Finset.sum_eq_single m]
    · simp only [singleCoeff,↓reduceIte,map_one,one_mul,norm_smul,Complex.norm_natCast_cpow_of_pos p]
      rw [show (conj s+3/2).re = (conj s+2).re-1/2 by simp;ring]
      exact v
    · intro j _ hj; simp [singleCoeff,hj]
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)).elim
  · apply le_trans _ u
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 (by simp;linarith))
  · apply le_trans _ w
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Real.rpow_two _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 (by simp;linarith))

theorem negative_pair {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m n : ℕ} {s : ℂ}, 1 ≤ m → 1 ≤ n → 1/2+η ≤ s.re → s.re ≤ 3/2 →
      ‖(n:ℂ)^2 * productPair (continuedVector m s) (PL2 n (s+2))‖ ≤
        D*((m:ℝ)*n)^(1/4+2*η) := by
  let B := max (3/η^2) (3/(2*η))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨C,hC,H⟩ := vector_bounds he he'
  refine ⟨4*Real.pi*B*‖productPair‖*C^2,by positivity,?_⟩
  intro m n s hm hn hs hs'
  have hms := (H hm (by linarith : 1/2 ≤ s.re) hs').2.2.1
  have hns := (H hn (by linarith : 1/2 ≤ s.re) hs').2.2.2
  have u : ‖continuedVector m s‖ ≤ 4*Real.pi*B*(C*(m:ℝ)^(1/4+2*η)) := by
    let T := res Tc (lam s)
    have hb : ‖s‖*‖T‖ ≤ B := res_bound he hs hs'
    calc
      _ = 4*Real.pi*m*‖s‖*‖T (PL2 m (s+1))‖ := by
        simp only [continuedVector,norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_natCast,T]
      _ ≤ 4*Real.pi*m*‖s‖*(‖T‖*‖PL2 m (s+1)‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)
      _ = 4*Real.pi*(‖s‖*‖T‖)*((m:ℝ)*‖PL2 m (s+1)‖) := by ring
      _ ≤ _ := by gcongr
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  let X := continuedVector m s
  let Y := PL2 n (s+2)
  have pair : ‖productPair X Y‖ ≤ ‖productPair‖*‖X‖*‖Y‖ :=
    ((productPair X).le_opNorm Y).trans (mul_le_mul_of_nonneg_right (productPair.le_opNorm X) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left pair (sq_nonneg (n:ℝ))).trans
  calc
    _ = ‖productPair‖*‖X‖*((n:ℝ)^2*‖Y‖) := by ring
    _ ≤ ‖productPair‖*(4*Real.pi*B*(C*(m:ℝ)^(1/4+2*η)))*(C*(n:ℝ)^(1/4+2*η)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left u (norm_nonneg productPair)) hns (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring

theorem positive_pair {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m n : ℕ} {s : ℂ}, 1 ≤ m → 1 ≤ n → 1/2+η ≤ s.re → s.re ≤ 3/2 →
      ‖4*(Real.pi:ℂ)*s * ⟪Hp n (singleCoeff n) (conj s), res Tc (lam s) (Uv m (singleCoeff m) s)⟫_ℂ -
        Diag m n (singleCoeff m) (singleCoeff n) s‖ ≤ D*((m:ℝ)*n)^(1/4+2*η) := by
  let B := max (3/η^2) (3/(2*η))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨C,hC,H⟩ := vector_bounds he he'
  refine ⟨4*Real.pi*B*C^2+24,by positivity,?_⟩
  intro m n s hm hn hs hs'
  have hms := (H hm (by linarith : 1/2 ≤ s.re) hs').1
  have hns := (H hn (by linarith : 1/2 ≤ s.re) hs').2.1
  have x1 : 1 ≤ (m:ℝ)*n := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hn)
  have b : (24:ℝ) ≤ 24*((m:ℝ)*n)^(1/4+2*η) :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow x1 (by positivity))
  have e := resolvent_pair_height s (res Tc (lam s)) _ _ hms hns (res_bound he hs hs')
  exact (norm_sub_le_of_le e ((single_diag_bound m n s (by linarith) hs').trans b)).trans_eq
    (by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];unfold B;ring)

end UniformDivisor.Spectral
end
end

/-! ## Zeta Strip -/

section
/-! A uniform continuation bound with fourth-root dependence on the indices. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set DISoft DISoft.SR DiAdditiveResearch.Signed
open scoped ComplexConjugate InnerProductSpace

private theorem cancelled_rem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℂ) :
    ((m*n:ℕ):ℂ)^(-(s-1/2)) * RemR m n (singleCoeff m) (singleCoeff n) rKl s =
      rKl m n s := by
  have hmn : ((m*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
  unfold RemR
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · simp only [singleCoeff,↓reduceIte,one_mul]
      rw [←mul_assoc,←Complex.cpow_add _ _ hmn,neg_add_cancel,Complex.cpow_zero,one_mul]
    · intro j _ hj; simp [singleCoeff,hj]
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)).elim
  · intro i _ hi; simp [singleCoeff,hi]
  · exact fun h => (h (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)).elim

private theorem scale_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖((m*n:ℕ):ℂ)^(-(s-1/2))‖ ≤ 1 := by
  have hmn : 1 ≤ m*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m*n)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hmn)
  simp
  linarith

set_option maxHeartbeats 1000000 in
theorem zeta_strip {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ w : ℂ, w.re ∈ Icc e 2 →
      let V := B*((m:ℝ)*n)^(1/4+e)*(1+|w.im|)^(1/2:ℝ)
      ‖hardKlContinuation m n w‖ ≤ V ∧ ‖continuedNegZeta m n ((1+w)/2)‖ ≤ V := by
  let η := e/2
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := by unfold η; linarith
  obtain ⟨A,hA,HA⟩ := positive_pair hη hη'
  obtain ⟨B,hB,HB⟩ := negative_pair hη hη'
  obtain ⟨C,hC,HC⟩ := remainders hη
  obtain ⟨G,hG,HG⟩ := A_inv_bound_sqrt
  refine ⟨G*(A+B+C),by positivity,?_⟩
  intro m n hm hn w hw
  let s := (1+w)/2
  have hs : 1/2+η ≤ s.re := by unfold s η;rw [DIHard.mapped_re];linarith [hw.1]
  have hs' : s.re ≤ 3/2 := by unfold s;rw [DIHard.mapped_re];linarith [hw.2]
  have hs0 : 1/2 ≤ s.re := by linarith
  have hG' : ‖(DISoft.A s)⁻¹‖ ≤ G*(1+|w.im|)^(1/2:ℝ) := by
    apply (HG s hs0 (by linarith)).trans
    apply mul_le_mul_of_nonneg_left _ hG
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    unfold s
    rw [DIHard.mapped_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg w.im]
  let W := ((m:ℝ)*n)^(1/4+2*η)
  have hW : 0 ≤ W := by unfold W; positivity
  have hW' : W = ((m:ℝ)*n)^(1/4+e) := by unfold W η; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have finish (z : ℂ) (hz : ‖z‖ ≤ (A+B+C)*W) :
      ‖(DISoft.A s)⁻¹*z‖ ≤ G*(A+B+C)*((m:ℝ)*n)^(1/4+e)*(1+|w.im|)^(1/2:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hG' hz (norm_nonneg _) (by positivity)).trans_eq (by rw [hW'];ring)
  obtain ⟨r,r'⟩ := HC hm hn hs
  constructor
  · change ‖((m*n:ℕ):ℂ)^(-(w/2)) * Fstar m n (singleCoeff m) (singleCoeff n) rKl s‖ ≤ _
    have id : w/2 = s-1/2 := by unfold s;ring
    rw [id,Fstar,mul_left_comm,mul_sub,cancelled_rem hm hn]
    apply finish
    have t := (mul_le_of_le_one_left (norm_nonneg _) (scale_one hm hn hs0)).trans
      (HA hm hn hs hs')
    rw [←norm_mul] at t
    exact (norm_sub_le_of_le t r).trans (by unfold W; linarith only [mul_nonneg hB hW])
  · unfold continuedNegZeta
    apply finish
    exact (norm_sub_le_of_le (HB hm hn hs hs') r').trans
      (by unfold W at *; linarith only [mul_nonneg hA hW])

end UniformDivisor.Spectral
end
end

/-! ## Log Perron -/

section
/-!
Logarithmic smoothing removes the power of the modulus cutoff.
The vertical majorant and sign conversion are adapted from
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 020–022,
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open DISoft DISoft.SR DiAdditiveResearch.Signed MeasureTheory Complex
open AnalyticNumberTheory.DirichletSeries KloostermanPerron
open scoped ComplexConjugate

def verticalMass (a : ℝ) : ℝ :=
  (1+1/a)^2 * ∫ t : ℝ, (1+|t|)^(-(3/2):ℝ)

theorem verticalMass_nonneg (a : ℝ) : 0 ≤ verticalMass a :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _)

theorem trace_bound {F : ℂ → ℂ} {a B x : ℝ} (ha : 0 < a) (hx : 0 < x) (hB : 0 ≤ B)
    (growth : ∀ t : ℝ, ‖F ((a:ℂ)+t*I)‖ ≤ B*(1+|t|)^(1/2:ℝ)) :
    ‖∫ t : ℝ, KloostermanPerron.trace F a x t‖ ≤ verticalMass a*B*x^a := by
  let K:=1+1/a
  let J:=Real.exp (a*Real.log x)*B*K^2
  have hi : Integrable (fun t:ℝ=>J*(1+|t|)^(-(3/2):ℝ)) :=
    (integrable_power_height (by norm_num : -(3/2:ℝ) < -1)).const_mul _
  have nz (t:ℝ) : (a:ℂ)+t*I≠0 := by
    intro h; have := congrArg Complex.re h; simp at this;linarith
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b := ∫ t : ℝ, J*(1+|t|)^(-(3/2):ℝ))
  swap
  · rw [integral_const_mul,Real.rpow_def_of_pos hx,mul_comm (Real.log x)]
    unfold J K verticalMass
    exact le_of_eq (by ring)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
  apply ae_of_all
  intro t
  let s:ℂ:=(a:ℂ)+t*I
  let v:=1+|t|
  have hv:0<v:=by dsimp [v];positivity
  have hsl: 0<‖s‖ := norm_pos_iff.mpr (nz t)
  have rs:s.re=a:=by simp [s]
  have is:s.im=t:=by simp [s]
  have ha' : a≤‖s‖:=rs ▸ Complex.re_le_norm s
  have hi' : |t|≤‖s‖:=is ▸ Complex.abs_im_le_norm s
  have va : 1≤ (1/a)*‖s‖ := by rw [one_div,←div_eq_inv_mul,le_div_iff₀ ha,one_mul];exact ha'
  have low : v≤K*‖s‖ := by dsimp [v,K];linarith
  have q:=pow_le_pow_left₀ hv.le low 2
  rw [mul_pow] at q
  have ep : ‖Complex.exp (s*(Real.log x:ℝ))‖=Real.exp (a*Real.log x) := by simp [Complex.norm_exp,s,Complex.mul_re]
  change ‖F s*(Complex.exp (s*(Real.log x:ℝ))/s^2)‖≤J*v^(-(3/2):ℝ)
  rw [norm_mul,norm_div,norm_pow,ep,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hsl)]
  have ve : v^(1/2:ℝ) = v^(-(3/2):ℝ)*v^2 := by
    rw [←Real.rpow_natCast v 2,←Real.rpow_add hv];norm_num
  have g:=growth t
  change ‖F s‖≤B*v^(1/2:ℝ) at g
  rw [ve] at g
  apply (mul_le_mul_of_nonneg_right g (Real.exp_pos _).le).trans
  dsimp only [J]
  linear_combination (B*v^(-(3/2):ℝ)*Real.exp (a*Real.log x))*q

theorem logarithmic_perron (v : ℕ → ℂ) (F : ℂ → ℂ)
    (absconv : LSeriesSummable v (2:ℂ))
    (holo : DifferentiableOn ℂ F {z:ℂ | 0<z.re ∧ z.re<3})
    (line : ∀t:ℝ,F ((2:ℂ)+t*I)=LSeries v ((2:ℂ)+t*I))
    {e B : ℝ} (he : 0 < e) (he1 : e ≤ 1/2) (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, z.re ∈ Set.Icc e 2 → ‖F z‖ ≤ B*(1+|z.im|)^(1/2:ℝ))
    {x : ℝ} (hx : 0 < x) :
    ‖logWeightedSum v x‖ ≤ verticalMass e*B*x^e := by
  have gf (t:ℝ):‖F ((e:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ):=by
    simpa using hg ((e:ℂ)+t*I) (by simp;linarith)
  have hf:DifferentiableOn ℂ F {z:ℂ | z.re∈Set.Icc e 2}:=
    holo.mono (fun z hz=>⟨he.trans_le hz.1,hz.2.trans_lt (by norm_num)⟩)
  have cont:Continuous (fun t:ℝ=>F ((e:ℂ)+t*I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun _=>by simp;linarith)
  have sd : logWeightedSum v x = (∫t:ℝ,KloostermanPerron.trace F e x t) / (2*Real.pi) := by
    apply logWeightedSum_eq_of_logPerronContinuation (a:=e) (b:=2) (C:=B) hx he (by linarith)
      absconv hf hB _ line (trace_integrable he hB cont gf x)
    intro z hz
    have z1:1≤1+|z.im|:=by linarith only [abs_nonneg z.im]
    have small : (1+|z.im|)^(1/2:ℝ)≤1+‖z‖ := by
      apply le_trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le z1 (by norm_num : (1/2:ℝ)≤1))
      linarith only [Complex.abs_im_le_norm z]
    exact (hg z hz).trans (mul_le_mul_of_nonneg_left small hB)
  have den:(1:ℝ)≤‖(2*Real.pi:ℂ)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];norm_num;linarith only [Real.pi_gt_three]
  rw [sd,norm_div]
  exact (div_le_self (norm_nonneg _) den).trans (trace_bound he hx hB gf)

theorem logarithmic_conj (v : ℕ → ℂ) (x : ℝ) :
    logWeightedSum (fun c => conj (v c)) x = conj (logWeightedSum v x) := by
  simp only [logWeightedSum,map_sum,map_mul,Complex.conj_ofReal]

theorem log_modulus {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ∀ x : ℝ, 0 < x →
      ‖logWeightedSum (klDensity p q) x‖ ≤ C*((p.natAbs:ℝ)*q.natAbs)^(1/4+e)*x^e := by
  obtain ⟨B,hB,strip⟩ := zeta_strip he he'
  refine ⟨verticalMass e*B,mul_nonneg (verticalMass_nonneg _) hB,?_⟩
  intro p q hp hq x hx
  have pa : 1 ≤ p.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hp)
  have qa : 1 ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq)
  let m := p.natAbs
  let n := q.natAbs
  let W := ((m:ℝ)*n)^(1/4+e)
  have pos : ‖logWeightedSum (klDensity m n) x‖ ≤ verticalMass e*B*W*x^e := by
    have grow (w : ℂ) (hw : w.re ∈ Set.Icc e 2) :
        ‖hardKlContinuation n m w‖ ≤ (B*W)*(1+|w.im|)^(1/2:ℝ) := by
      simpa only [W,m,n,mul_comm (q.natAbs:ℝ) (p.natAbs:ℝ)] using (strip qa pa w hw).1
    have b := logarithmic_perron (hardKlCoeffs n m) (hardKlContinuation n m)
      (hardKl_summable n m (by norm_num)) (hardKl_diff n m qa pa)
      (fun t => hardKl_agrees n m qa pa (by simp)) he he' (by unfold W;positivity) grow hx
    have id : klDensity m n = hardKlCoeffs n m := by
      funext c
      rw [signed_positive_coeff,klDensity_nat]
    rwa [id,mul_assoc (verticalMass e) B]
  have neg : ‖logWeightedSum (klDensity m (-(n:ℤ))) x‖ ≤ verticalMass e*B*W*x^e := by
    obtain ⟨ab,holo,line⟩ := opposite_perron_data pa qa
    have id : klDensity m (-(n:ℤ)) = fun c => modulusTerm m (-(n:ℤ)) c / (c:ℂ) := by
      funext c
      rw [klDensity_nat]
    rw [id,mul_assoc (verticalMass e) B]
    exact logarithmic_perron _ _ ab holo line he he' (by positivity)
      (fun w hw => (strip pa qa w hw).2) hx
  have negBoth (a b : ℤ) :
      ‖logWeightedSum (klDensity (-a) (-b)) x‖ = ‖logWeightedSum (klDensity a b) x‖ := by
    have id : klDensity (-a) (-b) = fun c => conj (klDensity a b c) := funext (klDensity_neg a b)
    rw [id,logarithmic_conj,RCLike.norm_conj]
  change ‖logWeightedSum (klDensity p q) x‖ ≤ verticalMass e*B*W*x^e
  have signs (r : ℤ) : r = (r.natAbs:ℤ) ∨ r = -(r.natAbs:ℤ) := by
    cases r with
    | ofNat n => exact Or.inl rfl
    | negSucc n => exact Or.inr rfl
  rcases signs p with h|h <;> rcases signs q with k|k
  · conv_lhs => rw [h,k]
    exact pos
  · conv_lhs => rw [h,k]
    exact neg
  · conv_lhs => rw [h,k,← neg_neg (q.natAbs:ℤ),negBoth]
    exact neg
  · conv_lhs => rw [h,k,negBoth]
    exact pos

end UniformDivisor.Spectral
end
end

/-! ## Log Window -/

section
/-!
A logarithmic Abel summation identity of order two. On the logarithmic
scale the second derivative of the positive part of a linear function
recovers evaluation at its corner.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set MeasureTheory AnalyticNumberTheory.DirichletSeries
open scoped Topology ContDiff

def ramp (y t : ℝ) : ℂ := ((max (t-y) 0 : ℝ):ℂ)

theorem ramp_continuous (y : ℝ) : Continuous (ramp y) := by unfold ramp;fun_prop

theorem ramp_identity {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hzero : ∀ x : ℝ, x ≤ -1 ∨ 1 ≤ x → w x = 0)
    (hleft : deriv w (-1) = 0) (hright : deriv w 1 = 0) (y : ℝ) :
    (∫ t in (-1:ℝ)..1, ramp y t * deriv (deriv w) t) = w y := by
  have hd := contDiff_infty_iff_deriv.mp hw
  have hdd := contDiff_infty_iff_deriv.mp hd.2
  have ci : Continuous (fun t => ramp y t * deriv (deriv w) t) :=
    (ramp_continuous y).mul hdd.2.continuous
  have zero (a b : ℝ) (hab : a ≤ b) (hby : b ≤ y) :
      (∫ t in a..b, ramp y t * deriv (deriv w) t) = 0 := by
    rw [←intervalIntegral.integral_zero (a:=a) (b:=b) (E:=ℂ) (μ:=volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp [ramp,max_eq_right (sub_nonpos.mpr (ht.2.trans hby))]
  have tail (a : ℝ) (ha : a ≤ 1) (hay : y ≤ a)
      (hvan : a = y ∨ deriv w a = 0) :
      (∫ t in a..1, ramp y t * deriv (deriv w) t) = w a := by
    have eq : (∫ t in a..1, ramp y t * deriv (deriv w) t) =
        ∫ t in a..1, ((t-y:ℝ):ℂ) * deriv (deriv w) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha] at ht
      simp only [ramp,max_eq_left (sub_nonneg.mpr (hay.trans ht.1))]
    have u (t : ℝ) : HasDerivAt (fun t => ((t-y:ℝ):ℂ)) (1:ℂ) t := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).sub_const y).ofReal_comp
    have part := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=a) (b:=1) (u':=fun _ => (1:ℂ)) (v':=deriv (deriv w))
      (fun t _ => u t) (fun t _ => (hdd.1 t).hasDerivAt)
      (continuous_const.intervalIntegrable ..) (hdd.2.continuous.intervalIntegrable ..)
    rw [eq,part,hright,mul_zero]
    have tip : ((a-y:ℝ):ℂ) * deriv w a = 0 := by
      rcases hvan with h|h
      · simp [h]
      · simp [h]
    simp only [tip,one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd.1 t).hasDerivAt)
      (hd.2.continuous.intervalIntegrable ..),hzero 1 (Or.inr le_rfl)]
    ring
  rcases le_total 1 y with h|h
  · rw [zero _ _ (by norm_num) h,hzero y (Or.inr h)]
  rcases le_total y (-1) with l|l
  · rw [tail _ (by norm_num) l (Or.inr hleft),hzero (-1) (Or.inl le_rfl),hzero y (Or.inl l)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci.intervalIntegrable (-1) y)
    (ci.intervalIntegrable y 1),zero _ _ l le_rfl,zero_add,tail y h le_rfl (Or.inl rfl)]

theorem ramp_sum (v : ℕ → ℂ) {A : ℝ} (ha : 0 < A) (t : ℝ)
    {X : ℕ} (hx : ⌊A * Real.exp t⌋₊ ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, v n * ramp (Real.log (n/A)) t =
      logWeightedSum v (A * Real.exp t) := by
  let N := ⌊A * Real.exp t⌋₊
  have h1 : Finset.Icc 1 N ⊆ Finset.Icc 1 X :=
    fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans hx⟩
  have hp : 0 < A * Real.exp t := by positivity
  have aux (n : ℕ) (hn : 1 ≤ n) :
      t - Real.log (n/A) = Real.log ((A * Real.exp t)/n) ∧
      (0 ≤ t - Real.log (n/A) ↔ n ≤ N) := by
    have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    constructor
    · rw [Real.log_div hn0.ne' ha.ne',Real.log_div hp.ne' hn0.ne',
        Real.log_mul ha.ne' (Real.exp_pos t).ne',Real.log_exp]
      ring
    · rw [sub_nonneg, Real.log_le_iff_le_exp (by positivity),div_le_iff₀ ha,mul_comm]
      exact (Nat.le_floor_iff hp.le).symm
  unfold logWeightedSum
  refine (Finset.sum_subset h1 ?_).symm.trans ?_
  · intro n hn hno
    have hn1 := (Finset.mem_Icc.mp hn).1
    have lt := lt_of_not_ge (mt (aux n hn1).2.mp (fun hl => hno (Finset.mem_Icc.mpr ⟨hn1,hl⟩)))
    simp [ramp,max_eq_right lt.le]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    obtain ⟨eq,h⟩ := aux n hn1
    rw [ramp,max_eq_left (h.mpr hn2),eq]

theorem smooth_sum_identity (v : ℕ → ℂ) {A : ℝ} (ha : 0 < A) (N : ℕ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hzero : ∀ x : ℝ, x ≤ -1 ∨ 1 ≤ x → w x = 0)
    (hleft : deriv w (-1) = 0) (hright : deriv w 1 = 0)
    (hsupp : ∀ n : ℕ, N < n → w (Real.log (n/A)) = 0) :
    ∑ n ∈ Finset.Icc 1 N, v n * w (Real.log (n/A)) =
      ∫ t in (-1:ℝ)..1, logWeightedSum v (A * Real.exp t) * deriv (deriv w) t := by
  let X := max N ⌊A * Real.exp 1⌋₊
  let J := Finset.Icc 1 X
  let H (n : ℕ) (t : ℝ) := v n * (ramp (Real.log (n/A)) t * deriv (deriv w) t)
  have hc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hw).2).2.continuous
  have hi (n : ℕ) (_hn : n ∈ J) : IntervalIntegrable (H n) volume (-1) 1 :=
    (continuous_const.mul ((ramp_continuous _).mul hc)).intervalIntegrable ..
  have he : Finset.Icc 1 N ⊆ J :=
    fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (le_max_left ..)⟩
  calc
    _ = ∑ n ∈ J, v n * w (Real.log (n/A)) := by
      apply Finset.sum_subset he
      intro n hn ho
      have lt : N < n := lt_of_not_ge fun l => ho (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,l⟩)
      rw [hsupp _ lt,mul_zero]
    _ = ∑ n ∈ J, ∫ t in (-1:ℝ)..1, H n t := by
      apply Finset.sum_congr rfl
      intro n _
      unfold H
      rw [intervalIntegral.integral_const_mul,ramp_identity hw hzero hleft hright]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum hi]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
      have hx : ⌊A * Real.exp t⌋₊ ≤ X := (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ht.2) ha.le)).trans (le_max_right ..)
      dsimp only
      rw [←ramp_sum v ha t hx,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm


open DiAdditiveResearch.Signed
open scoped ComplexConjugate

theorem smooth_modulus_estimate {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : ℤ) (A : ℝ) (N : ℕ) (w : ℝ → ℂ) (D : ℝ),
      p ≠ 0 → q ≠ 0 → 0 < A → ContDiff ℝ ∞ w →
      (∀ x : ℝ, x ≤ -1 ∨ 1 ≤ x → w x = 0) →
      deriv w (-1) = 0 → deriv w 1 = 0 →
      (∀ n : ℕ, N < n → w (Real.log (n/A)) = 0) →
      (∀ t ∈ Icc (-1:ℝ) 1, ‖deriv (deriv w) t‖ ≤ D) →
      ‖∑ n ∈ Finset.Icc 1 N, conj (klDensity p q n) * w (Real.log (n/A))‖ ≤
        C*((p.natAbs:ℝ)*q.natAbs)^(1/4+e)*A^e*D := by
  obtain ⟨C,hC,H⟩ := log_modulus he he'
  refine ⟨2*C*Real.exp 1 ^ e,by positivity,?_⟩
  intro p q A N w D hp hq ha hw hz hl hr hs hd
  let v := fun n => conj (klDensity p q n)
  let B := C*((p.natAbs:ℝ)*q.natAbs)^(1/4+e)*(A*Real.exp 1)^e
  have hb : 0 ≤ B := by unfold B;positivity
  have h (t : ℝ) (ht : t ∈ uIoc (-1:ℝ) 1) :
      ‖logWeightedSum v (A * Real.exp t) * deriv (deriv w) t‖ ≤ B*D := by
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    rw [norm_mul]
    apply mul_le_mul _ (hd t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) hb
    unfold v B
    rw [logarithmic_conj,RCLike.norm_conj]
    apply (H p q hp hq _ (by positivity)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) ha.le) he.le) (by positivity)
  rw [smooth_sum_identity v ha N hw hz hl hr hs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
  unfold B
  rw [Real.mul_rpow ha.le (Real.exp_pos _).le,abs_of_pos (by norm_num : 0 < (1:ℝ)- -1)]
  ring

end UniformDivisor.Spectral
end
end

/-! ## Log Profile -/

section
/-!
Logarithmic derivatives of the radial modulus weights, with a quadratic
bound in the reciprocal phase. The cutoff data come from
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 023 and 051,
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff ComplexConjugate

def amplitude (f : ℝ → ℝ) (L t : ℝ) := logWindow radialTest f L (Real.exp t)

theorem amplitude_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (amplitude f)) := by
  have h := logWindow_joint radialTest_smooth radialTest_support hf
  exact h.comp (f:=fun x : ℝ × ℝ => (x.1,Real.exp x.2))
    (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))

theorem amplitude_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ∈ Icc (-8:ℝ) 8, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖amplitude f L t‖ + ‖deriv (amplitude f L) t‖ +
        ‖deriv (deriv (amplitude f L)) t‖ ≤ C := by
  let K := Icc (-8:ℝ) 8 ×ˢ Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have p := amplitude_smooth hf
  have q := joint_y_deriv p
  have r := joint_y_deriv (F:=fun L => deriv (amplitude f L)) q
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn q.continuous.continuousOn
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn r.continuous.continuousOn
  refine ⟨max 0 (B+D+E),le_max_left ..,?_⟩
  intro L hL t ht
  have H : (L,t) ∈ K := ⟨hL,ht⟩
  exact (add_le_add (add_le_add (hB _ H) (hD _ H)) (hE _ H)).trans (le_max_right ..)

theorem amplitude_unif :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L : ℝ,
      ContDiff ℝ ∞ (amplitude f L) ∧ ∀ t ∈ Icc (-1:ℝ) 1,
        ‖amplitude f L t‖ + ‖deriv (amplitude f L) t‖ +
          ‖deriv (deriv (amplitude f L)) t‖ ≤ C := by
  have hD := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  obtain ⟨U,hU,HU⟩ := amplitude_budget w0_contDiff
  obtain ⟨V,hV,HV⟩ := amplitude_budget hD
  refine ⟨U+V,by positivity,?_⟩
  intro f hf L
  have smooth : ContDiff ℝ ∞ f := by
    rcases hf with h|h
    · exact h ▸ w0_contDiff
    · change f = deriv w0 at h
      exact h ▸ hD
  have hc : logWindow radialTest f L = logWindow radialTest f (clipShift L) := by
    rcases hf with he | he
    · subst f
      exact logWindow_clip radialTest_support (fun t ht => w0_eq_one_of_le (by linarith))
        (fun t ht => w0_eq_zero_of_ge ht) L
    · change f = deriv w0 at he
      subst f
      exact logWindow_clip radialTest_support
        (fun t ht => deriv_w0_off (by rw [abs_of_nonpos (by linarith)]; linarith))
        (fun t ht => deriv_w0_off (by rw [abs_of_nonneg (by linarith)]; linarith)) L
  refine ⟨(amplitude_smooth smooth).comp (f:=fun t:ℝ => (L,t))
    (contDiff_const.prodMk contDiff_id),?_⟩
  intro t ht
  have eq : amplitude f L = amplitude f (clipShift L) := by
    funext z
    unfold amplitude
    rw [hc]
  rw [eq]
  rcases hf with h|h
  · subst f
    exact (HU _ (clipShift_mem L) t ht).trans (le_add_of_nonneg_right hV)
  · change f = deriv w0 at h
    subst f
    exact (HV _ (clipShift_mem L) t ht).trans (le_add_of_nonneg_left hU)

def wave (v t : ℝ) := eC (v/Real.exp t)

def slope (v t : ℝ) : ℂ := -(2 * (Real.pi:ℂ) * (v/Real.exp t : ℝ) * I)

theorem reciprocal_log_deriv (v t : ℝ) :
    HasDerivAt (fun t => v/Real.exp t) (-(v/Real.exp t)) t := by
  have d := (hasDerivAt_const t v).div (Real.hasDerivAt_exp t) (Real.exp_pos _).ne'
  convert d using 1
  field_simp
  ring

theorem wave_deriv (v t : ℝ) :
    HasDerivAt (wave v) (slope v t * wave v t) t := by
  have d := ((((reciprocal_log_deriv v t).ofReal_comp.const_mul (2*(Real.pi:ℂ))).mul_const I).cexp)
  convert d using 1
  · rfl
  unfold wave eC slope
  push_cast
  ring

theorem slope_deriv (v t : ℝ) :
    HasDerivAt (slope v) (-slope v t) t := by
  have d := (((reciprocal_log_deriv v t).ofReal_comp.const_mul (2*(Real.pi:ℂ))).mul_const I).neg
  convert d using 1
  · rfl
  unfold slope
  push_cast
  ring

def modProfile (f : ℝ → ℝ) (L v t : ℝ) := amplitude f L t * wave v t

theorem modProfile_deriv {f : ℝ → ℝ} {L : ℝ} (ha : ContDiff ℝ ∞ (amplitude f L))
    (v : ℝ) :
    deriv (modProfile f L v) = fun t =>
      (deriv (amplitude f L) t + amplitude f L t * slope v t) * wave v t := by
  funext t
  have h := (contDiff_infty_iff_deriv.mp ha).1 t
  refine (h.hasDerivAt.mul (wave_deriv v t)).deriv.trans ?_
  ring

theorem modProfile_second {f : ℝ → ℝ} {L : ℝ} (ha : ContDiff ℝ ∞ (amplitude f L))
    (v t : ℝ) :
    deriv (deriv (modProfile f L v)) t =
      ((deriv (deriv (amplitude f L)) t + deriv (amplitude f L) t * slope v t +
        amplitude f L t * (-slope v t)) + (deriv (amplitude f L) t + amplitude f L t * slope v t)
        * slope v t) * wave v t := by
  rw [modProfile_deriv ha]
  obtain ⟨a,d⟩ := contDiff_infty_iff_deriv.mp ha
  have b := (contDiff_infty_iff_deriv.mp d).1
  have h := ((b t).hasDerivAt.add ((a t).hasDerivAt.mul (slope_deriv v t))).mul (wave_deriv v t)
  refine h.deriv.trans ?_
  simp only [Pi.add_apply,Pi.mul_apply]
  ring


theorem second_bound {a b c z : ℂ} {C T : ℝ} (ht : 1 ≤ T)
    (h : ‖a‖ + ‖b‖ + ‖c‖ ≤ C) (hz : ‖z‖ ≤ T) :
    ‖c + b*z + a*(-z) + (b+a*z)*z‖ ≤ 5*C*T^2 := by
  have ha : ‖a‖ ≤ C := by linarith [norm_nonneg b,norm_nonneg c]
  have hb : ‖b‖ ≤ C := by linarith [norm_nonneg a,norm_nonneg c]
  have hc : ‖c‖ ≤ C := by linarith [norm_nonneg a,norm_nonneg b]
  have hp := (norm_nonneg a).trans ha
  have tq : T ≤ T^2 := le_self_pow₀ ht (by decide)
  have a1 := (mul_le_mul ha hz (norm_nonneg _) hp).trans (mul_le_mul_of_nonneg_left tq hp)
  have b1 := (mul_le_mul hb hz (norm_nonneg _) hp).trans (mul_le_mul_of_nonneg_left tq hp)
  have a2 := mul_le_mul (mul_le_mul ha hz (norm_nonneg _) hp) hz (norm_nonneg _) (by positivity)
  have c0 := hc.trans (le_mul_of_one_le_right hp (ht.trans tq))
  rw [add_mul]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  simp only [norm_mul,norm_neg]
  linarith only [a1,b1,a2,c0]

theorem modProfile_budget :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L v : ℝ,
      ContDiff ℝ ∞ (modProfile f L v) ∧ ∀ t ∈ Icc (-1:ℝ) 1,
        ‖deriv (deriv (modProfile f L v)) t‖ ≤ D*(1+|v|)^2 := by
  obtain ⟨C,hC,H⟩ := amplitude_unif
  let B := 1 + 2*Real.pi*Real.exp 1
  have b1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have b0 := zero_le_one.trans b1
  refine ⟨5*C*B^2,by positivity,?_⟩
  intro f hf L v
  obtain ⟨ha,hb⟩ := H f hf L
  have hw : ContDiff ℝ ∞ (wave v) := by
    have e : ContDiff ℝ ∞ (fun t : ℝ => v / Real.exp t) :=
      contDiff_const.div Real.contDiff_exp (fun _ => (Real.exp_pos _).ne')
    have k : ContDiff ℝ ∞ (fun t : ℝ => ((v / Real.exp t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp e
    exact ((contDiff_const.mul k).mul contDiff_const).cexp
  refine ⟨ha.mul hw,fun t ht => ?_⟩
  have bound : ‖slope v t‖ ≤ B*(1+|v|) := by
    simp only [slope,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_div,abs_of_pos (Real.exp_pos _)]
    have e : |v|/Real.exp t ≤ |v| *Real.exp 1 := by
      rw [div_eq_mul_inv,←Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2*Real.pi)).trans ?_
    unfold B
    linarith only [abs_nonneg v,show 0 ≤ Real.pi*Real.exp 1 by positivity]
  have hT : 1 ≤ B*(1+|v|) := one_le_mul_of_one_le_of_one_le b1 (le_add_of_nonneg_right (abs_nonneg _))
  have hnorm : ‖wave v t‖ = 1 := norm_eC _
  rw [modProfile_second ha,norm_mul,hnorm,mul_one]
  exact (second_bound hT (hb t ht) bound).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Smooth Profile -/

section
/-!
The modulus cutoff is imposed by the weight. All omitted integer samples
are zero, which allows two integrations by parts without a boundary term.

The support calculation is adapted from part 051 of
DeshouillersIwaniec1982AdditiveDivisor2over3 by the Goldbach-Proofs
contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff ComplexConjugate

theorem profile_off (f : ℝ → ℝ) (L v : ℝ) {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    modProfile f L v x = 0 ∧ deriv (modProfile f L v) x = 0 := by
  have hx' : Real.exp x < 1/2 ∨ 3/2 < Real.exp x := by
    rcases hx with h|h
    · left
      apply (Real.exp_le_exp.mpr h).trans_lt
      rw [Real.exp_neg,inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    · right
      exact lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr h)
  have hopen : IsOpen {t : ℝ | Real.exp t < 1/2 ∨ 3/2 < Real.exp t} :=
    (isOpen_lt Real.continuous_exp (continuous_const (y:=(1/2:ℝ)))).union
      (isOpen_lt (continuous_const (y:=(3/2:ℝ))) Real.continuous_exp)
  have hz : modProfile f L v =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds hx'] with t ht
    have h : Real.exp t ∉ Ioo (1/2:ℝ) (3/2) := by
      intro h
      rcases ht with h'|h'
      · exact lt_asymm h' h.1
      · exact lt_asymm h' h.2
    simp [modProfile,amplitude,logWindow,radialTest,radialWindow_support _ h]
  exact ⟨hz.eq_of_nhds,hz.deriv_eq.trans (by simp)⟩

theorem modProfile_at (f : ℝ → ℝ) (L v : ℝ) {t : ℝ} (ht : 0 < t) :
    modProfile f L v (Real.log t) = modulusProfile f L v t := by
  unfold modProfile wave amplitude modulusProfile
  rw [Real.exp_log ht]

theorem profile_limit {M x : ℝ} (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M))
    (h g A a : ℕ) (hg : 0 < g) (hA : 0 < A) (ha : weilDivisorLimit M h g < a)
    (f : ℝ → ℝ) (hf : f ∈ ({w0,deriv w0} : Set (ℝ → ℝ))) (v : ℝ) :
    modProfile f (modulusShift g A h x) v (Real.log ((a:ℝ)/A)) = 0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hl : 2*Real.sqrt (4*M+h)/(g:ℝ) < a := (Nat.floor_lt' ha0.ne').mp ha
  have hsq := mul_self_lt_mul_self (show 0 ≤ 2*Real.sqrt (4*M+h) by positivity) ((div_lt_iff₀ hg').mp hl)
  have hY : 0 ≤ 4*M+h := by positivity
  have hy : 0 < x+(h:ℝ) := by positivity
  have harg : 2 ≤ ((g:ℝ)*a)^2/(x+h) := (le_div_iff₀ hy).mpr (by nlinarith [Real.sq_sqrt hY,hx.2,Nat.cast_nonneg (α:=ℝ) h])
  have ht : 1/2 ≤ Real.log (((g:ℝ)*a)^2/(x+h)) := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) harg,Real.log_two_gt_d9]
  have hd := deriv_w0_off (le_trans ht (le_abs_self _))
  rw [modProfile_at _ _ _ (by positivity),modulusProfile,logWindow,modulus_shift_identity g a A h hx0 hg ha0 hA]
  rcases hf with hf|hf
  · subst f
    simp only [w0_eq_zero_of_ge ht,Complex.ofReal_zero,mul_zero,zero_mul]
  · change f = deriv w0 at hf
    subst f
    simp only [hd,Complex.ofReal_zero,mul_zero,zero_mul]

set_option maxHeartbeats 320000 in
theorem smooth_profile_sieve {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : ℤ), p ≠ 0 → q ≠ 0 → ∀ (A N h g : ℕ) (M x : ℝ),
      1 ≤ A → N = weilDivisorLimit M h g → 0 < g → 0 < M → x ∈ Icc (M/2) (4*M) →
      ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ v : ℝ,
      ‖∑ a ∈ Finset.Icc 1 N, conj (klDensity p q a) *
        modulusProfile f (modulusShift g A h x) v ((a:ℝ)/A)‖ ≤
      C*((p.natAbs:ℝ)*q.natAbs)^(1/4+e)*(A:ℝ)^e*(1+|v|)^2 := by
  obtain ⟨C,hC,H⟩ := smooth_modulus_estimate he he'
  obtain ⟨D,hD,d⟩ := modProfile_budget
  refine ⟨C*D,by positivity,?_⟩
  intro p q hp hq A N h g M x hA hn hg hm hx f hf v
  let L := modulusShift g A h x
  have a := d f hf L v
  have hs (n : ℕ) (hn' : N < n) : modProfile f L v (Real.log ((n:ℝ)/A)) = 0 :=
    profile_limit hm hx h g A n hg hA (hn ▸ hn') f hf v
  have u := H p q (A:ℝ) N (modProfile f L v) (D*(1+|v|)^2) hp hq (Nat.cast_pos.mpr hA) a.1
    (fun t ht => (profile_off f L v ht).1) (profile_off f L v (Or.inl le_rfl)).2
    (profile_off f L v (Or.inr le_rfl)).2 hs a.2
  have eq : (∑ n ∈ Finset.Icc 1 N, conj (klDensity p q n) *
      modProfile f L v (Real.log ((n:ℝ)/A))) =
      ∑ n ∈ Finset.Icc 1 N, conj (klDensity p q n) * modulusProfile f L v ((n:ℝ)/A) := by
    refine Finset.sum_congr rfl fun n hn' => ?_
    have n0 : 0 < n := (Finset.mem_Icc.mp hn').1
    exact congrArg (fun z => conj (klDensity p q n) * z) (modProfile_at f L v (by positivity))
  rw [eq] at u
  exact u.trans_eq (by ring)
end UniformDivisor.Spectral
end
end

/-! ## Weak Sieve -/

section
/-!
The smooth fourth-root modulus bound after the boundary integration.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 026, 028 and 030–033
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 1300000 in
theorem smooth_boundary_modulus_sieve {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i N : ℕ) (k l : ℤ) (M R x r : ℝ),
      0 < g → N = weilDivisorLimit M h g → 0 < M → x ∈ Icc (M/2) (4*M) → 0 < r → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let v := weakPhase g (2^i) k l x r
      ‖∑ a ∈ Finset.Icc 1 N, conj (klDensity p l a) * ((radialWeight i a:ℂ) * radialBoundary W h g a R x r *
        eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))‖ ≤
      (‖sliceCoeff W g R x r‖+‖sliceCoeffDeriv W h g R x r‖)*
        (C*((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε*(1+|v|)^2) := by
  obtain ⟨C,hC,H⟩ := smooth_profile_sieve hε he
  refine ⟨C,hC,?_⟩
  intro W hW h g i N k l M R x r hg hN hM hxr hr hp hl
  have hx : 0 < x := by linarith [hxr.1]
  let p := k*((h/g:ℕ):ℤ)
  let F (f : ℝ → ℝ) (a : ℕ) := conj (klDensity p l a) *
    modulusProfile f (modulusShift g (2^i) h x) (weakPhase g (2^i) k l x r) ((a:ℝ)/((2^i:ℕ):ℝ))
  let U := sliceCoeff W g R x r
  let V := sliceCoeffDeriv W h g R x r
  have he (a : ℕ) (ha : a ∈ Finset.Icc 1 N) := boundary_modulus_weights W hW h g a i k l (R:=R) hg
    (Finset.mem_Icc.mp ha).1 hx hr
  have ident : (∑ a ∈ Finset.Icc 1 N, conj (klDensity p l a) * ((radialWeight i a:ℂ) * radialBoundary W h g a R x r *
        eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))) =
      U*(∑ a ∈ Finset.Icc 1 N, F w0 a) + V*(∑ a ∈ Finset.Icc 1 N, F (deriv w0) a) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    rw [he a ha]
    dsimp only [F,U,V,p]; ring
  dsimp only
  rw [ident,add_mul]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  have cast : (2:ℝ)^i = ((2^i:ℕ):ℝ) := by norm_cast
  rw [cast]
  exact add_le_add (mul_le_mul_of_nonneg_left (H p l hp hl (2^i) N h g M x (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i (by decide))) hN hg hM hxr w0 (by simp) _) (norm_nonneg U))
    (mul_le_mul_of_nonneg_left (H p l hp hl (2^i) N h g M x (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i (by decide))) hN hg hM hxr (deriv w0) (by simp) _) (norm_nonneg V))



set_option maxHeartbeats 1300000 in
theorem smooth_original_weak_modulus_block {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i N : ℕ) (k l : ℤ) (M R x : ℝ),
      0 < g → N = weilDivisorLimit M h g → 0 < M → 0 < R → x ∈ Icc (M/2) (4*M) → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let Z := boxOscillation M (2^i) R g k l
      ‖∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤
        C*((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε*R*(1+Z)^2*(‖deriv W x‖+‖W x‖/x) := by
  obtain ⟨B,hB,H⟩ := smooth_boundary_modulus_sieve hε he
  obtain ⟨D,hD,T⟩ := norm_slice_coeffs
  refine ⟨576*B*D,by positivity,?_⟩
  intro W hW h g i N k l M R x hg hN hM hR hx hp hl
  let p := k*((h/g:ℕ):ℤ)
  let Z := boxOscillation M (2^i) R g k l
  let U := ((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε
  let V := ‖deriv W x‖+‖W x‖/x
  have hx0 : 0 < x := by linarith [hx.1]
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hZ : 0 ≤ Z := (show 0 ≤ |(k:ℝ)| * M/((g:ℝ)*2^i*R) by positivity).trans (le_max_left ..)
  let F (a : ℕ) (r : ℝ) := conj (klDensity p l a) * ((radialWeight i a:ℂ)*radialBoundary W h g a R x r *
    eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))
  have hi (a : ℕ) (_ha : a ∈ Finset.Icc 1 N) : IntervalIntegrable (F a) volume (R/2) (4*R) := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    rw [uIcc_of_le (by linarith : R/2 ≤ 4*R)] at hr
    have hr0 : r ≠ 0 := ne_of_gt (by linarith [hr.1])
    have hb := (radialBoundary_smooth W h g a R x).continuous.continuousAt (x:=r)
    dsimp only [F,eC]
    fun_prop (disch := assumption)
  have eq (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
      (radialWeight i a:ℂ)*modeAt W h g a k l R x = ∫ r in R/2..4*R, F a r := by
    have ha' := (Finset.mem_Icc.mp ha).1
    let : NeZero a := ⟨by omega⟩
    simp only [modeAt,dite_eq_right (NeZero.ne a),dualMode]
    rw [← positive_density_formula,← mul_assoc,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro r _
    dsimp only [F,p];ring
  have hb (r : ℝ) (hr : r ∈ Icc (R/2) (4*R)) :
      ‖∑ a ∈ Finset.Icc 1 N, F a r‖ ≤ (D*V)*(B*U*((12*(1+Z))^2)) := by
    have hr0 : 0 < r := by linarith [hr.1]
    have raw := H W hW h g i N k l M R x r hg hN hM hx hr0 hp hl
    have phase := physical_small_box_phase (A:=((2^i:ℕ):ℝ)) hM.le (by positivity) hR hg (k:=k) (l:=l) hx hr
    simp only [Nat.cast_pow,Nat.cast_ofNat] at phase
    have hw : |weakPhase g (2^i) k l x r| ≤ 12*Z := by simpa only [weakPhase,Nat.cast_pow,Nat.cast_ofNat] using phase
    exact raw.trans (mul_le_mul (T W h g R x r hx0)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1+|weakPhase g (2^i) k l x r| ≤ 12*(1+Z) by linarith) 2) (by positivity : 0 ≤ B*((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε)).trans_eq (by dsimp only [U];ring))
      (by positivity) (mul_nonneg hD hV))
  rw [Finset.sum_congr rfl eq,← intervalIntegral.integral_finsetSum hi]
  have ans := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (C:=(D*V)*(B*U*((12*(1+Z))^2)))
    (f:=fun r => ∑ a ∈ Finset.Icc 1 N, F a r) (by intro r hr; rw [uIoc_of_le (by linarith)] at hr; exact hb r ⟨hr.1.le,hr.2⟩)
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at ans
  refine ans.trans ?_
  change _ ≤ 576*B*D*((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε*R*(1+Z)^2*V
  calc _ ≤ (D*V)*(B*U*((12*(1+Z))^2))*(4*R) := by gcongr; linarith
       _ = _ := by dsimp only [U];ring



set_option maxHeartbeats 1300000 in
theorem smooth_integrated_weak_modulus_block {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i N : ℕ) (k l : ℤ) (M R : ℝ),
      0 < g → N = weilDivisorLimit M h g → 0 < M → 0 < R → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let Z := boxOscillation M (2^i) R g k l
      ‖frequencyBlock W h g i N M R k l‖ ≤ C*((p.natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε*R*(1+Z)^2*
        ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,H⟩ := smooth_original_weak_modulus_block hε he
  refine ⟨C,hC,?_⟩
  intro W hW h g i N k l M R hg hN hM hR hp hl
  let B := C*(((k*((h/g:ℕ):ℤ)).natAbs:ℝ)*l.natAbs)^(1/4+ε)*((2:ℝ)^i)^ε*R*(1+boxOscillation M (2^i) R g k l)^2
  let V (x:ℝ) := ‖deriv W x‖ + ‖W x‖/x
  let F (x:ℝ) := ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x
  have hab : M/2 ≤ 4*M := by linarith
  have hV : IntervalIntegrable V volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)))).intervalIntegrable_of_Icc hab
  have hF : IntervalIntegrable F volume (M/2) (4*M) := by
    have hs := IntervalIntegrable.sum (Finset.Icc 1 N) (fun a ha =>
      (modeAt_integrable W hW h g a hg (Finset.mem_Icc.mp ha).1 hM hR k l).const_mul (radialWeight i a:ℂ))
    have equ : F = ∑ a ∈ Finset.Icc 1 N, (fun x => (radialWeight i a:ℂ)*modeAt W h g a k l R x) := by
      funext x; simp only [F,Finset.sum_apply]
    rw [equ]
    exact hs
  change ‖∫ x in (M/2)..(4*M), F x‖ ≤ B * ∫ x in (M/2)..(4*M), V x
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (intervalIntegral.integral_mono_on hab
    hF.norm (hV.const_mul B) (fun x hx => H W (hW.of_le (by norm_num)) h g i N k l M R x hg hN hM hR hx hp hl))

end UniformDivisor.Spectral
end
end

/-! ## Weak -/

section
/-!
Uniform estimates for the weak modes with nonzero transverse frequency.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 030–033
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem weak_block {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i j N : ℕ) (M H T : ℝ),
      0 < g → g ∣ h → 1 ≤ h → N = weilDivisorLimit M h g → 1 ≤ weilDivisorLimit M h g → 1 ≤ M → (h:ℝ) ≤ M → 1 ≤ T →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      ∀ (K : Finset ℤ) (L : ℤ → Finset ℤ), K ⊆ boxFrequencies H →
      (∀ k ∈ K, (L k).Nonempty) →
      (∀ k ∈ K, ∀ l ∈ L k, l ≠ 0 ∧ boxOscillation M (2^i) (2^j) g k l ≤ T) →
      ‖∑ k ∈ K, (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L k, frequencyBlock W h g i N M (2^j) k l‖ ≤
        C*(4*401^2*40000^3*2^8*(h:ℝ)^(1/4+ε))*T^14 * ((2:ℝ)^i)^ε*(2:ℝ)^j *
        ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,Hblock⟩ := smooth_integrated_weak_modulus_block hε (by linarith)
  refine ⟨C,hC,?_⟩
  intro W hW h g i j N M H T hg hd hh hN hn hM hhM hT hs K L hK hne hS
  let d := h/g
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hh hd) hg
  let P := 200*2*T
  let Q := 200*2*T^2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have axes := grid_area hM hhM hg hn hs
  have rr (k : ℤ) (hk : k ∈ K) (l : ℤ) (hl : l ∈ L k) :
      |(k:ℝ)| ≤ P ∧ |(l:ℝ)| ≤ Q := frequency_bounds (zero_lt_one.trans_le hM)
        (by positivity) (by positivity) hg (zero_le_one.trans hT) (Finset.mem_erase.mp (hK hk)).1
        axes.1 axes.2 (hS k hk l hl).2
  have cardK := frequency_set_count K hP (fun k hk => let ⟨l,hl⟩ := hne k hk; (rr k hk l hl).1)
  have cardL (k : ℤ) (hk : k ∈ K) := frequency_set_count (L k) hQ (fun l hl => (rr k hk l hl).2)
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  let E := C*((P*Q)^3*(h:ℝ)^(1/4+ε))*((2:ℝ)^i)^ε*(2:ℝ)^j*(1+T)^2*V
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have single (k : ℤ) (hk : k ∈ K) (l : ℤ) (hl : l ∈ L k) : ‖frequencyBlock W h g i N M (2^j) k l‖ ≤ E := by
    have kn := (Finset.mem_erase.mp (hK hk)).1
    have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero kn (by exact_mod_cast (show d ≠ 0 by omega))
    have hb := Hblock W hW h g i N k l M (2^j) hg hN (zero_lt_one.trans_le hM) (by positivity) kp (hS k hk l hl).1
    have eq (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
      cases n with
      | ofNat t => simp [abs_of_nonneg]
      | negSucc t =>
        simp only [Int.natAbs_negSucc,Nat.cast_succ,Int.cast_negSucc]
        rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) t; linarith)]
        ring
    simp only [Int.natAbs_mul,Nat.cast_mul,Int.natAbs_natCast,eq] at hb
    have rhs : (|(k:ℝ)| * ((h/g:ℕ):ℝ) * |(l:ℝ)|)^(1/4+ε) ≤ (P*Q)^3*(h:ℝ)^(1/4+ε) := by
      have pk : 1 ≤ P := by unfold P;linarith
      have qk : 1 ≤ Q := by unfold Q;linarith [one_le_pow₀ hT (n:=2)]
      have d_le : ((h/g:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.div_le_self h g
      calc
        _ ≤ (P*(h:ℝ)*Q)^(1/4+ε) := Real.rpow_le_rpow (by positivity)
          (mul_le_mul (mul_le_mul (rr k hk l hl).1 d_le (Nat.cast_nonneg _) hP)
            (rr k hk l hl).2 (abs_nonneg _) (by positivity)) (by positivity)
        _ = (P*Q)^(1/4+ε)*(h:ℝ)^(1/4+ε) := by
          rw [mul_right_comm P (h:ℝ),Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le pk qk)
            (by linarith : 1/4+ε ≤ 3)
    have osc : 0 ≤ boxOscillation M (2^i) (2^j) g k l := by unfold boxOscillation; positivity
    dsimp only [E]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left rhs hC) (by positivity)) (by positivity))
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (hS k hk l hl).2 _) 2) (by positivity) (by positivity)) hV
  have row (k : ℤ) (hk : k ∈ K) : ‖(2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L k, frequencyBlock W h g i N M (2^j) k l‖ ≤ (2*Q+1)*E := by
    rw [norm_mul]
    apply (mul_le_mul (freq_coefficient_norm (hK hk)) (norm_sum_le ..) (norm_nonneg _) zero_le_one).trans
    rw [one_mul]
    apply (Finset.sum_le_sum (fun l hl => single k hk l hl)).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (cardL k hk) hE
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun k hk => row k hk)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right cardK (by positivity : 0 ≤ (2*Q+1)*E)).trans
  have cost := weak_count_cost (by norm_num : (1:ℝ) ≤ 2) (le_refl 1) hT hP hQ (le_refl P) (le_refl Q)
  let Z := C*(h:ℝ)^(1/4+ε)*((2:ℝ)^i)^ε*2^j*V
  have hz : 0 ≤ Z := by unfold Z;positivity
  calc _ = (((2*P+1)*(2*Q+1)*(P*1*Q)^3*(1+T))*(1+T))*Z := by dsimp only [E,Z]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul cost (show 1+T ≤ 2*T by linarith)
         (by positivity) (by positivity)) hz).trans_eq (by dsimp only [Z,V];ring)

set_option maxHeartbeats 1300000 in
theorem weak_boxes {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/300) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g : ℕ) (M : ℝ),
      0 < g → g ∣ h → 1 ≤ h → 1 ≤ M → (h:ℝ) ≤ M →
      let N := weilDivisorLimit M h g
      let S := radialGrid N
      let T := M^ν
      ∀ (H : ℕ × ℕ → ℝ) (K : ℕ × ℕ → Finset ℤ) (L : ℕ × ℕ → ℤ → Finset ℤ),
        (∀ s ∈ S, K s ⊆ boxFrequencies (H s)) →
        (∀ s ∈ S, ∀ k ∈ K s, (L s k).Nonempty) →
        (∀ s ∈ S, ∀ k ∈ K s, ∀ l ∈ L s k, l ≠ 0 ∧ boxOscillation M (2^s.1) (2^s.2) g k l ≤ T) →
        ‖∑ s ∈ S, ∑ k ∈ K s, (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L s k, frequencyBlock W h g s.1 N M (2^s.2) k l‖ ≤
        D*(h:ℝ)^(1/4+ν)*M^(1/2+17*ν)*
          ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,Hblock⟩ := weak_block hν hν'
  obtain ⟨G,hG,Hgrid⟩ := radial_grid_log_budget hν
  let B := 4*(401:ℝ)^2*40000^3*2^8
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨225*G*C*B,by positivity,?_⟩
  intro W hW h g M hg hd hh hM hh' N S T H K L hK hne hS
  have hm0 := zero_lt_one.trans_le hM
  have ht : 1 ≤ T := Real.one_le_rpow hM hν.le
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  by_cases hn : 1 ≤ N
  · have hN2 : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hh' hg).1
    have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hN : (N:ℝ) ≤ 20*M := by nlinarith [sq_nonneg ((N:ℝ)-1)]
    have hc : (S.card:ℝ) ≤ G*T^2 := Hgrid N M hM hN
    let Y := C*(B*(h:ℝ)^(1/4+ν))*V
    have hY : 0 ≤ Y := by dsimp only [Y]; positivity
    let E := Y*(225*M^(1/2+17*ν))/T^2
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have bound (s : ℕ × ℕ) (hs : s ∈ S) :
        ‖∑ k ∈ K s, (2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L s k, frequencyBlock W h g s.1 N M (2^s.2) k l‖ ≤ E := by
      have hb := Hblock W hW h g s.1 s.2 N M (H s) T hg hd hh rfl hn hM hh' ht hs (K s) (L s) (hK s hs) (hne s hs) (hS s hs)
      have he := weak_exponent hM hν hν' (R:=(2:ℝ)^s.2) (X:=(2:ℝ)^s.1) (T:=T) (by positivity) (by positivity)
        (actual_box_scales hM hh' hg hs).2.1 (actual_box_scales hM hh' hg hs).1 rfl
      apply hb.trans
      apply (le_div_iff₀ (by positivity : 0 < T^2)).mpr
      exact (show _ = Y*((2:ℝ)^s.2*((2:ℝ)^s.1)^ν*T^16) by dsimp only [Y,B,V]; ring).le.trans
        (mul_le_mul_of_nonneg_left he hY)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum bound).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc hE).trans_eq ?_
    dsimp only [E,Y,V]
    field_simp [show T ≠ 0 by linarith]
  · have z : N = 0 := by omega
    have hz (i : ℕ) (k l : ℤ) (r : ℝ) : frequencyBlock W h g i N M r k l = 0 := by simp [frequencyBlock,z]
    simp only [hz,Finset.sum_const_zero,mul_zero,norm_zero]
    change 0 ≤ _*V
    positivity

set_option maxHeartbeats 1300000 in
theorem weak_portion {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℕ, 1 ≤ h → ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (M Δ η : ℝ),
      1 ≤ M → (h:ℝ) ≤ M →
      ‖modePortion W h M Δ η (weakMode M (M^ν))‖ ≤
        D*h.divisors.card*(h:ℝ)^(1/4+ν)*M^(1/2+17*ν)*(∫ x in (M/2)..(4*M), ‖deriv W x‖+‖W x‖/x) := by
  classical
  obtain ⟨C,hC,H⟩ := weak_boxes hn hn'
  refine ⟨4*C,by positivity,?_⟩
  intro h hh W hW M Δ η hM hhM
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖+‖W x‖/x
  let L (g : ℕ) (s : ℕ × ℕ) (k : ℤ) := (Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋)
      ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter (weakMode M (M^ν) g s k)
  let K (g : ℕ) (s : ℕ × ℕ) := (boxFrequencies (gridCutoff M Δ η g s)).filter (fun k => (L g s k).Nonempty)
  let term (g : ℕ) (s : ℕ × ℕ) (k : ℤ) := (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L g s k,
    frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have eq (g : ℕ) (s : ℕ × ℕ) : ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s), term g s k = ∑ k ∈ K g s, term g s k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro k hk he
    have hempty : L g s k = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hz => he (Finset.mem_filter.mpr ⟨hk,hz⟩))
    simp [term,hempty]
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s), term g s k‖ ≤ C*(h:ℝ)^(1/4+ν)*M^(1/2+17*ν)*V := by
    simp_rw [eq]
    apply H W hW h g M (Nat.pos_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hg) hh hM hhM (gridCutoff M Δ η g) (K g) (L g)
    · exact fun _ _ => Finset.filter_subset .. 
    · exact fun _ _ _ hk => (Finset.mem_filter.mp hk).2
    · exact fun _ _ _ _ _ hl => (Finset.mem_filter.mp hl).2
  change ‖(4:ℂ)*∑ g ∈ h.divisors, ∑ s ∈ _, ∑ k ∈ _, term g s k‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]
  dsimp only [V];ring

end UniformDivisor.Spectral
end
end
