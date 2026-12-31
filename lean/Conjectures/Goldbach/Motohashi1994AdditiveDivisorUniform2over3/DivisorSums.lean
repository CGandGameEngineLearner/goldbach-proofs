import Mathlib
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity
-- SPDX-License-Identifier: Apache-2.0

/-! The two sharp sums use the same residue term. Normalize the test
functions for the signed Kloosterman trace from the public
DeshouillersIwaniec1982AdditiveDivisor2over3 development. -/

/-! ## Basic -/

section
/-! Common normalization of the two binary additive divisor estimates. -/

noncomputable section
namespace UniformDivisor
open Real MeasureTheory HeathBrown1979

def shifted (M f : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * (n+f).divisors.card

def cosineSum (f q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) * (f : ℝ) / (q : ℝ))

def factor (γ : ℝ) (q : ℕ) (x : ℝ) : ℝ := Real.log x + 2*γ - 2*Real.log q

def mainTerm (γ : ℝ) (M f : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 M, (cosineSum f q / (q : ℝ)^2) *
    ∫ x in Set.Icc (1 : ℝ) (M : ℝ), factor γ q x * factor γ q (x + f)

def size (M f : ℝ) : ℝ := M^2 + M*f

def motRate (ε M f : ℝ) : ℝ :=
  size M f ^ (1/3 + ε) +
    f ^ (23/128 : ℝ) * size M f ^ (1/4 + ε) + f ^ (39/64 : ℝ) * M ^ ε

def meuRate (ε M f : ℝ) : ℝ :=
  size M f ^ (1/3 : ℝ) * M ^ ε +
    size M f ^ (1/4 : ℝ) * M ^ ε * min (M ^ (1/4 : ℝ)) (f ^ (23/128 : ℝ))

def UniformBound (range : ℝ → ℝ → ℝ) (rate : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M f : ℕ, 2 ≤ M → 1 ≤ f → (f : ℝ) ≤ range ε M →
      |shifted M f - mainTerm γ M f| ≤ C * rate ε M f

def Motohashi : Prop := UniformBound (fun _ M => M ^ (64/39 : ℝ)) motRate
def Meurman : Prop := UniformBound (fun ε M => M ^ (2 - ε)) meuRate

theorem gamma_pos : 0 < Real.eulerMascheroniConstant :=
  lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant

theorem gamma_lt : Real.eulerMascheroniConstant < 1 :=
  lt_trans Real.eulerMascheroniConstant_lt_two_thirds (by norm_num)

theorem tau_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ :=
  KuznetsovSharp.DivisorGrowth.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ

/-- The positive representative convention also gives the correct value for modulus one. -/
theorem cosine_eq (f : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    cosineSum f q = ramanujanSumReal q f := by
  have e := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (f : ℤ) hq
  have e' := congrArg Complex.re e
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Int.natAbs_natCast,
    Int.cast_natCast, Complex.mul_re, Complex.natCast_re, Complex.intCast_re,
    Complex.natCast_im, Complex.intCast_im, zero_mul, sub_zero] at e'
  unfold cosineSum ramanujanSumReal
  rw [ite_eq_right (by omega : q ≠ 0), e']
  by_cases h : q = 1
  · subst q
    simp [Finset.range_one, show 2 * Real.pi * (f : ℝ) = (f : ℝ) * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi]
  have heq : (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q) =
      (Finset.range q).filter (Nat.Coprime · q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hc : a.Coprime q
    · have ha : a ≠ 0 := by
        rintro rfl
        simp [Nat.coprime_zero_left] at hc
        exact h hc
      have ha' : a ≠ q := by
        rintro rfl
        exact h (by simpa [Nat.Coprime] using hc)
      omega
    · simp [hc]
  rw [heq]
  exact Finset.sum_congr rfl fun a _ => congrArg Real.cos (by ring)

def truncated (γ : ℝ) (M f : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 M, (ramanujanSumReal q f / (q : ℝ)^2) *
    (factor γ q x * factor γ q (x + f))

theorem factor_continuous {x : ℝ} (hx : 0 < x) (γ : ℝ) (q : ℕ) :
    ContinuousAt (factor γ q) x :=
  ((Real.continuousAt_log hx.ne').add continuousAt_const).sub continuousAt_const

theorem summand_continuous {x : ℝ} (hx : 0 < x) (γ : ℝ) (f q : ℕ) :
    ContinuousAt (fun t => (ramanujanSumReal q f / (q : ℝ)^2) *
      (factor γ q t * factor γ q (t+f))) x := by
  have hf : x + f ≠ 0 := by positivity
  have h := hx.ne'
  unfold factor
  fun_prop

theorem continuous_truncated {x : ℝ} (hx : 0 < x) (γ : ℝ) (M f : ℕ) :
    ContinuousAt (truncated γ M f) x := by
  unfold truncated
  have hf : x + f ≠ 0 := by positivity
  have h := hx.ne'
  unfold factor
  fun_prop

theorem main_eq (γ : ℝ) {M : ℕ} (hM : 1 ≤ M) (f : ℕ) :
    mainTerm γ M f = ∫ x in (1:ℝ)..(M:ℝ), truncated γ M f x := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hM
  unfold mainTerm truncated
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [cosine_eq f (Finset.mem_Icc.mp hq).1, intervalIntegral.integral_const_mul,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]
  · intro q _
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h]
    intro x hx
    have hp : 0 < x := lt_of_lt_of_le one_pos hx.1
    exact (summand_continuous hp γ f q).continuousWithinAt

end UniformDivisor
end
end

/-! ## Balanced Core -/

section
/-!
Compact parameters for the two real divisor weights at arbitrary shifts.
The second coordinate uses (x+h)/(M+h). Substituting t=x/M gives
1 + M/(M+h) (t-1), a convex combination of 1 and t.

The compactness and rescaling arguments adapt parts 009, 010 and 034
of DeshouillersIwaniec1982AdditiveDivisor2over3 by the Goldbach-Proofs
contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open BlueMod.Exc.LeafMellin DiAdditiveResearch.Arithmetic DiAdditiveResearch DiAdditiveResearch.Signed
open scoped ContDiff Topology

def balancedProfile (p : (ℝ × ℝ) × ℝ) (t : ℝ) : ℂ :=
  (w0 (p.1.1-Real.log (positiveCoordinate t)) *
    w0 (p.1.2-Real.log (positiveCoordinate (1+p.2*(t-1)))):ℝ)

theorem balancedProfile_smooth : ContDiff ℝ ∞ (Function.uncurry balancedProfile) := by
  have ht : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => 1+p.1.2*(p.2-1)) := by fun_prop
  have hlog := positiveCoordinate_smooth.log fun t => (positiveCoordinate_pos t).ne'
  exact Complex.ofRealCLM.contDiff.comp
    ((w0_contDiff.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub (hlog.comp contDiff_snd))).mul
     (w0_contDiff.comp ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).sub (hlog.comp ht))))

def balancedParameter (h g a : ℕ) (r M : ℝ) : (ℝ × ℝ) × ℝ :=
  ((clipShift (Real.log (((g:ℝ)*r)^2/M)),clipShift (Real.log (((g:ℝ)*a)^2/(M+h)))),M/(M+h))

lemma balancedParameter_mem {M : ℝ} (hm : 0 < M) (h g a : ℕ) (r : ℝ) :
    balancedParameter h g a r M ∈ coreParameterBox :=
  ⟨⟨clipShift_mem _,clipShift_mem _⟩,div_nonneg hm.le (by positivity),(div_le_one (by positivity : 0 < M+h)).mpr
    (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩

lemma balanced_log {C M x : ℝ} (hc : 0 < C) (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M)) :
    w0 (Real.log (C/x)) = w0 (clipShift (Real.log (C/M))-Real.log (positiveCoordinate (x/M))) := by
  have h0 : 0 < x := by linarith [hx.1]
  have hl : 1/2 ≤ x/M := (le_div_iff₀ hm).mpr (by linarith [hx.1])
  have hu : x/M ≤ 4 := (div_le_iff₀ hm).mpr hx.2
  have p := div_pos h0 hm
  have a := Real.log_le_sub_one_of_pos p
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at b
  have hi : (x/M)⁻¹ ≤ 2 := (inv_le_comm₀ p (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  rw [positiveCoordinate_eq (by linarith : 3/8 ≤ x/M),
    show C/x=C/M/(x/M) by field_simp, Real.log_div (div_pos hc hm).ne' p.ne']
  exact clipped_w0 _ _ (by linarith) (by linarith)

theorem balanced_identity {M r x : ℝ} (hm : 0 < M) (hr : 0 < r) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) (hx : x ∈ Icc (M/2) (4*M)) :
    ((w0 (Real.log (((g:ℝ)*r)^2/x)) * w0 (Real.log (((g:ℝ)*a)^2/(x+h))) : ℝ):ℂ) =
      balancedProfile (balancedParameter h g a r M) (x/M) := by
  have hm' : 0 < M+h := by positivity
  have hx' : x+h ∈ Icc ((M+h)/2) (4*(M+h)) := by
    constructor <;> linarith [hx.1,hx.2,Nat.cast_nonneg (α:=ℝ) h]
  rw [balanced_log (by positivity) hm hx,balanced_log (by positivity) hm' hx']
  rw [show (x+h)/(M+h) = 1+M/(M+h)*(x/M-1) by field_simp;ring]
  rfl

theorem balanced_radial_model {M r : ℝ} (hm : 0 < M) (hr : 0 < r) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) (W : ℝ → ℂ) (hs : ∀ x ∉ Icc (M/2) (4*M), W x=0) :
    continuousRadialCore W h g a r = fun x => W x*balancedProfile (balancedParameter h g a r M) (x/M) := by
  funext x
  by_cases hx : x ∈ Icc (M/2) (4*M)
  · dsimp only [continuousRadialCore,longitudinal]
    rw [← balanced_identity hm hr h g a hg ha hx,Complex.ofReal_mul]
    ring
  · simp [continuousRadialCore,longitudinal,hs x hx]

theorem continuousCore_smooth {M r : ℝ} (hm : 0 < M) (hr : 0 < r) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) (W : ℝ → ℂ) (hW : ContDiff ℝ ∞ W)
    (hs : ∀ x ∉ Icc (M/2) (4*M), W x=0) : ContDiff ℝ ∞ (continuousRadialCore W h g a r) := by
  rw [balanced_radial_model hm hr h g a hg ha W hs]
  exact hW.mul (balancedProfile_smooth.comp
    (f:=fun t : ℝ => (balancedParameter h g a r M,t/M)) (contDiff_const.prodMk (contDiff_id.div_const _)))

set_option maxHeartbeats 500000 in
theorem balanced_jet_budget (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ N, ∀ p ∈ coreParameterBox,
    ∀ t ∈ Icc (1/2:ℝ) 4, ‖iteratedDeriv i (balancedProfile p) t‖ ≤ C := by
  have hK : IsCompact (coreParameterBox ×ˢ Icc (1/2:ℝ) 4) := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have bound (i : ℕ) := hK.exists_bound_of_continuousOn (joint_y_iter balancedProfile_smooth i).continuous.continuousOn
  induction N with
  | zero =>
    obtain ⟨B,hB⟩ := bound 0
    refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right ..),?_⟩
    intro i hi p hp t ht; have he : i=0 := by omega
    subst i; exact (hB (p,t) ⟨hp,ht⟩).trans (le_max_left ..)
  | succ N ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB⟩ := bound (N+1)
    refine ⟨max A B,hA.trans_le (le_max_left ..),?_⟩
    intro i hi p hp t ht
    rcases Nat.eq_or_lt_of_le hi with h' | h'
    · subst i; exact (hB (p,t) ⟨hp,ht⟩).trans (le_max_right ..)
    · exact (h _ (by omega) _ hp _ ht).trans (le_max_left ..)

set_option maxHeartbeats 500000 in
theorem balanced_product_budget (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M Δ B : ℝ}, 0 < Δ → Δ ≤ M → 0 ≤ B →
    ∀ (p : (ℝ × ℝ) × ℝ), p ∈ coreParameterBox → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
    (∀ i ≤ N, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
    ∀ x ∈ Icc (M/2) (4*M),
     Δ^N*‖iteratedDeriv N (fun t => W t*balancedProfile p (t/M)) x‖ ≤ C*B := by
  obtain ⟨C,hC,h⟩ := balanced_jet_budget N
  refine ⟨2^N*C,by positivity,?_⟩
  intro M Δ B hΔ hM hB p hp W hW hD x hx
  have hm := hΔ.trans_le hM
  let Q (t : ℝ) := W t*balancedProfile p (t/M)
  let f (z : ℝ) := W (Δ*z)
  let g (z : ℝ) := balancedProfile p ((Δ/M)*z)
  let z := x/Δ
  have hz : Δ*z=x := by dsimp [z]; field_simp
  have hy : (Δ/M)*z=x/M := by dsimp [z]; field_simp
  have hBox : x/M ∈ Icc (1/2:ℝ) 4 :=
    ⟨(le_div_iff₀ hm).mpr (by linarith [hx.1]),(div_le_iff₀ hm).mpr hx.2⟩
  have hmap : ContDiff ℝ ∞ (fun t : ℝ => (p,t)) := contDiff_const.prodMk contDiff_id
  have hC' : ContDiff ℝ ∞ (balancedProfile p) := balancedProfile_smooth.comp (f:=fun t : ℝ => (p,t)) hmap
  have hf : ContDiff ℝ ∞ f := hW.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ g := hC'.comp (contDiff_const.mul contDiff_id)
  have hfB (i : ℕ) (hi : i ≤ N) : ‖iteratedDeriv i f z‖ ≤ B := by
    change ‖iteratedDeriv i (fun z => W (Δ*z)) z‖ ≤ B
    simp only [dilated_frequency_jet,hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔ]
    exact hD _ hi x hx
  have hgB (i : ℕ) (hi : i ≤ N) : ‖iteratedDeriv i g z‖ ≤ C := by
    change ‖iteratedDeriv i (fun z => balancedProfile p ((Δ/M)*z)) z‖ ≤ C
    simp only [dilated_frequency_jet,hy,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hΔ hm)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (div_nonneg hΔ.le hm.le) ((div_le_one hm).mpr hM)) (norm_nonneg _)).trans
      (by simpa using h i hi p hp _ hBox)
  have he : (fun z => f z*g z) = fun z => Q (Δ*z) := by
    funext t; dsimp [f,g,Q]; rw [show Δ/M*t = Δ*t/M by ring]
  have hfinal := norm_iteratedDeriv_mul_le' (f:=f) (g:=g) hf hg N z hfB hgB
  simp only [he,dilated_frequency_jet,hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔ] at hfinal
  exact hfinal.trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Hecke Move -/

section
/-!
Transfer the common factor of a sparse row to a singleton index.

Write the Kloosterman form as a sum over common divisors r. For the row
indexed by m, where d divides m, the integer d/gcd(d,r) divides m/r.
Möbius inversion then separates this fixed multiplier from the product
of the two remaining indices. No coprimality of d and the indices is needed.
-/
noncomputable section
namespace UniformDivisor.Spectral
open ArithmeticFunction

def SelbergRule (K : ℕ → ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    K m n = ∑ r ∈ (m.gcd n).divisors, K 1 ((m/r)*(n/r))

theorem pos_quotient {m n : ℕ} (hm : 0 < m) (hn : n ∣ m) : 0 < m/n :=
  Nat.div_pos (Nat.le_of_dvd hm hn) (Nat.pos_of_dvd_of_pos hn hm)

theorem inverse_selberg {K : ℕ → ℕ → ℂ} (hK : SelbergRule K)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    K 1 (a*b) = ∑ u ∈ (a.gcd b).divisors, (moebius u:ℂ) * K (a/u) (b/u) := by
  let g := a.gcd b
  let x := a/g
  let y := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hx : 0 < x := pos_quotient ha (Nat.gcd_dvd_left ..)
  have hy : 0 < y := pos_quotient hb (Nat.gcd_dvd_right ..)
  have cp : Nat.gcd x y = 1 := Nat.coprime_div_gcd_div_gcd hg
  let F (n : ℕ) := K 1 ((x*n)*(y*n))
  let G (n : ℕ) := K (x*n) (y*n)
  have zeta (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, F d = G n := by
    unfold G
    rw [hK _ _ (by positivity) (by positivity),Nat.gcd_mul_right,cp,one_mul,← Nat.sum_div_divisors n F]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hd),Nat.mul_div_assoc y (Nat.dvd_of_mem_divisors hd)]
  have inv := (sum_eq_iff_sum_mul_moebius_eq (f:=F) (g:=G)).mp zeta g hg
  rw [Nat.sum_divisorsAntidiagonal (fun u v => (moebius u:ℂ) * G v)] at inv
  have xa : x*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have yb : y*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have main : F g = K 1 (a*b) := by unfold F;rw [xa,yb]
  rw [← main,← inv]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := Nat.dvd_of_mem_divisors hu
  unfold G
  rw [← Nat.mul_div_assoc x h,← Nat.mul_div_assoc y h,xa,yb]

def rowIndex (d r : ℕ) := d/(d.gcd r)

def colIndex (d r m n : ℕ) := (m/r/rowIndex d r)*(n/r)

theorem rowIndex_dvd (d r : ℕ) : rowIndex d r ∣ d :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem rowIndex_pos {d : ℕ} (hd : 0 < d) (r : ℕ) : 0 < rowIndex d r :=
  pos_quotient hd (Nat.gcd_dvd_left ..)

theorem rowIndex_quotient {d r m : ℕ} (hd : 0 < d) (hdm : d ∣ m) (hrm : r ∣ m) :
    rowIndex d r ∣ m/r := by
  have hg := Nat.gcd_pos_of_pos_left r hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  have eq : (r/d.gcd r)*(m/r) = m/d.gcd r := by
    rw [mul_comm,←Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..),Nat.div_mul_cancel hrm]
  rw [eq]
  obtain ⟨a,rfl⟩ := hdm
  rw [mul_comm d, Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..)]
  exact dvd_mul_left _ _

theorem colIndex_pos {m n d r : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hdm : d ∣ m) (hrm : r ∣ m) (hrn : r ∣ n) : 0 < colIndex d r m n :=
  Nat.mul_pos (pos_quotient (pos_quotient hm hrm) (rowIndex_quotient hd hdm hrm))
    (pos_quotient hn hrn)

theorem colIndex_product {m n d r : ℕ} (hd : 0 < d) (hdm : d ∣ m) (hrm : r ∣ m) :
    rowIndex d r * colIndex d r m n = (m/r)*(n/r) := by
  rw [colIndex,← mul_assoc,Nat.mul_div_cancel' (rowIndex_quotient hd hdm hrm)]

theorem colIndex_le {m n d r : ℕ} (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m) (hrm : r ∣ m) :
    d * colIndex d r m n ≤ m*n := by
  have eq : d = d.gcd r * rowIndex d r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have h : d.gcd r ≤ r := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hrm hm) (Nat.gcd_dvd_right ..)
  calc
    _ = d.gcd r * (rowIndex d r * colIndex d r m n) := by rw [← mul_assoc,← eq]
    _ = d.gcd r * (m/r) * (n/r) := by rw [colIndex_product hd hdm hrm,mul_assoc]
    _ ≤ r * (m/r) * n := Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.div_le_self ..)
    _ = _ := by rw [Nat.mul_div_cancel' hrm]

theorem move_factor {K : ℕ → ℕ → ℂ} (hK : SelbergRule K)
    {m n d r : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hdm : d ∣ m) (hrm : r ∣ m) (hrn : r ∣ n) :
    K 1 ((m/r)*(n/r)) =
    ∑ u ∈ (rowIndex d r).divisors, (moebius u:ℂ) *
      if u ∣ colIndex d r m n then K (rowIndex d r/u) (colIndex d r m n/u) else 0 := by
  have hp := rowIndex_pos hd r
  have hb := colIndex_pos hm hn hd hdm hrm hrn
  have eq : ((rowIndex d r).gcd (colIndex d r m n)).divisors =
      (rowIndex d r).divisors.filter (fun u => u ∣ colIndex d r m n) := by
    ext u
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hp.ne',(Nat.gcd_pos_of_pos_left _ hp).ne']
  rw [← colIndex_product hd hdm hrm,inverse_selberg hK hp hb,eq,Finset.sum_filter]
  simp only [mul_ite,mul_zero]

end UniformDivisor.Spectral
end
end

/-! ## Physical Pair -/

section
/-!
Reindex the opposite-sign Fourier sum on positive natural moduli.
The truncation is exactly the physical cutoff. Scaling the modulus by
a common divisor carries one cutoff into the other.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set DiAdditiveResearch.Arithmetic DiAdditiveResearch.Signed
open BlueMod.CRK Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped ComplexConjugate

def argument (m n q : ℕ) := 4*Real.pi*Real.sqrt ((m:ℝ)*n) / q

def active (a : ℝ) (m n : ℕ) : Finset ℕ :=
  Finset.Icc 1 ⌊4*Real.pi*Real.sqrt ((m:ℝ)*n)/a⌋₊

def slot (Φ : ℝ → ℂ) (m n q : ℕ) :=
  conj (klDensity (-(m:ℤ)) n q) * Φ (argument m n q)

def pair (a : ℝ) (Φ : ℝ → ℂ) (m n : ℕ) : ℂ :=
  ∑ q ∈ active a m n, slot Φ m n q

def phaseWeight {a b : ℝ} (g : WinTest a b) (v t : ℝ) :=
  Complex.exp (Complex.I*v*t)*g.physical t

theorem active_mem {a : ℝ} (ha : 0 < a) (m n q : ℕ) :
    q ∈ active a m n ↔ 0 < q ∧ a ≤ argument m n q := by
  unfold active argument
  rw [Finset.mem_Icc,Nat.le_floor_iff (by positivity)]
  constructor
  · rintro ⟨hq,h⟩
    have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    exact ⟨hq,(le_div_iff₀ q0).mpr (by rw [mul_comm];exact (le_div_iff₀ ha).mp h)⟩
  · rintro ⟨hq,h⟩
    have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    exact ⟨hq,(le_div_iff₀ ha).mpr (by rw [mul_comm];exact (le_div_iff₀ q0).mp h)⟩

theorem argument_quotient {m n r : ℕ} (hr : 0 < r) (hrm : r ∣ m) (hrn : r ∣ n)
    (q : ℕ) : argument m n (r*q) = argument 1 ((m/r)*(n/r)) q := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have e : (m:ℝ)*n = (r:ℝ)^2 * ((m/r:ℕ):ℝ) * ((n/r:ℕ):ℝ) := by
    norm_cast
    calc m*n = (r*(m/r))*(r*(n/r)) := by rw [Nat.mul_div_cancel' hrm,Nat.mul_div_cancel' hrn]
         _ = _ := by ring
  unfold argument
  rw [e,mul_assoc ((r:ℝ)^2),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr0.le,
    Nat.cast_mul,Nat.cast_one,one_mul,Nat.cast_mul]
  rw [← div_div]
  congr 1
  field_simp

theorem multiples_sum {a : ℝ} (ha : 0 < a) {m n r : ℕ} (hr : 0 < r)
    (hrm : r ∣ m) (hrn : r ∣ n) (F : ℕ → ℂ) :
    (∑ q ∈ active a m n, if r ∣ q then F (q/r) else 0) =
    ∑ q ∈ active a 1 ((m/r)*(n/r)), F q := by
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij' (fun q _ => r*q) (fun q _ => q/r)
  · intro q hq
    obtain ⟨p,u⟩ := (active_mem ha _ _ _).mp hq
    exact Finset.mem_filter.mpr ⟨(active_mem ha _ _ _).mpr
      ⟨Nat.mul_pos hr p, by rwa [argument_quotient hr hrm hrn]⟩,dvd_mul_right _ _⟩
  · intro q hq
    obtain ⟨p,t⟩ := Finset.mem_filter.mp hq
    obtain ⟨u,w⟩ := (active_mem ha _ _ _).mp p
    exact (active_mem ha _ _ _).mpr ⟨pos_quotient u t, by
      rw [← argument_quotient hr hrm hrn,Nat.mul_div_cancel' t];exact w⟩
  · intro q _
    exact Nat.mul_div_cancel_left _ hr
  · intro q hq
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2
  · intro q _
    rw [Nat.mul_div_cancel_left _ hr]

theorem natural_argument (m n : ℕ) (q : Modulus 1) :
    ordinaryPhysicalArgument (n:ℤ) (-(m:ℤ)) q = argument m n q.val := by
  simp only [ordinaryPhysicalArgument,argument,Int.natAbs_neg,Int.natAbs_natCast,mul_comm (n:ℝ)]

theorem pair_eq {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    pair a (phaseWeight g v) m n =
    modulatedSignedSum ha g v n (-(m:ℤ)) (by positivity) (by omega) := by
  have hn0 : (n:ℤ) ≠ 0 := by omega
  have hm0 : -(m:ℤ) ≠ 0 := by omega
  unfold pair modulatedSignedSum
  symm
  apply Finset.sum_bij (fun q _ => q.val)
  · intro q hq
    have h := (mem_ordinaryPhysicalModuli_iff hn0 hm0 ha q).mp hq
    rw [natural_argument] at h
    exact (active_mem ha _ _ _).mpr ⟨q.property.1,h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro q hq
    obtain ⟨p,u⟩ := (active_mem ha _ _ _).mp hq
    let t : Modulus 1 := ⟨q,p,one_dvd q⟩
    exact ⟨t,(mem_ordinaryPhysicalModuli_iff hn0 hm0 ha t).mpr (by rw [natural_argument];exact u),rfl⟩
  · intro q _
    rw [natural_argument,slot,positive_density_formula,phaseWeight]
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div]
    ring

theorem pair_eq_int {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v : ℝ) {m n : ℤ}
    (hm : m < 0) (hn : 0 < n) :
    pair a (phaseWeight g v) m.natAbs n.natAbs =
    modulatedSignedSum ha g v n m hn.ne' hm.ne := by
  have h := pair_eq ha g v (Int.natAbs_pos.mpr hm.ne) (Int.natAbs_pos.mpr hn.ne')
  simpa only [Int.natAbs_of_nonneg hn.le,show -(m.natAbs:ℤ) = m by omega] using h

end UniformDivisor.Spectral
end
end
