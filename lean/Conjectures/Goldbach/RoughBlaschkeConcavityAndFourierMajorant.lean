import Mathlib
namespace BlaschkeAux
open Set Finset

private noncomputable def B (a u : ℝ) : ℝ := (u-a)/(1-a*u)
private noncomputable def D (a u : ℝ) : ℝ := 1/(u-a)+a/(1-a*u)
private noncomputable def E (a u : ℝ) : ℝ := -1/(u-a)^2+a^2/(1-a*u)^2

private lemma den_pos (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) : 0 < 1-a*t := by
  have hh : |a*t| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans_lt ha
  linarith [le_abs_self (a*t)]

private lemma sq_lt (a : ℝ) (ha : |a|<1) : a^2<1 := by
  obtain ⟨h1,h2⟩ := abs_lt.mp ha
  nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]

private lemma num_bound (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) : |t-a| ≤ 1-a*t := by
  obtain ⟨ha1,ha2⟩ := abs_lt.mp ha
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (show 0≤1+t by linarith) (show 0≤1-a by linarith)],
    by nlinarith [mul_nonneg (show 0≤1-t by linarith) (show 0≤1+a by linarith)]⟩

private lemma denom_deriv (a t : ℝ) : HasDerivAt (fun u : ℝ => 1-a*u) (-a) t := by
  convert HasDerivAt.const_sub 1 (HasDerivAt.const_mul a (hasDerivAt_id t)) using 1 <;> simp

private lemma B_deriv (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) :
    HasDerivAt (B a) ((1-a^2)/(1-a*t)^2) t := by
  have hden := (den_pos a t ha ht).ne'
  convert ((hasDerivAt_id t).sub_const a).div (denom_deriv a t) hden using 1
  · rfl
  · simp only [id_eq]; ring

theorem realBound (a t : ℝ) (ha : |a| < 1) (ht : |t| ≤ 1) :
    let b : ℝ → ℝ := fun u => (u-a)/(1-a*u)
    1-a*t≠0 ∧ HasDerivAt b ((1-a^2)/(1-a*t)^2) t ∧
      0 < (1-a^2)/(1-a*t)^2 ∧ |b t|≤1 := by
  intro b
  refine ⟨(den_pos a t ha ht).ne', B_deriv a t ha ht, ?_, ?_⟩
  · exact div_pos (by linarith [sq_lt a ha]) (pow_pos (den_pos a t ha ht) 2)
  · dsimp [b]
    rw [abs_div, abs_of_pos (den_pos a t ha ht)]
    exact (div_le_one (den_pos a t ha ht)).mpr (num_bound a t ha ht)

theorem complexBound (a : ℝ) (z : ℂ) (ha : |a| < 1) (hz : ‖z‖ = 1) :
    1-(a:ℂ)*z≠0 ∧ ‖(z-(a:ℂ))/(1-(a:ℂ)*z)‖=1 := by
  have hnon : (1:ℂ)-(a:ℂ)*z≠0 := by
    intro h
    have h' := congrArg norm (sub_eq_zero.mp h)
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz] at h'
    linarith
  refine ⟨hnon, ?_⟩
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hnon)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm]
  have hsq : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    norm_num
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  calc
    _ = (z.re*z.re+z.im*z.im)-2*a*z.re+a^2 := by ring
    _ = 1-2*a*z.re+a^2*(z.re*z.re+z.im*z.im) := by rw [hsq]; ring
    _ = _ := by ring

private lemma log_deriv (a t c : ℝ) (ha : |a|<1) (ht : |t|≤1) (hne : t≠a) (hc : c≠0) :
    HasDerivAt (fun u => Real.log |B a u / c|) (D a t) t := by
  simp_rw [Real.log_abs]
  have hden := (den_pos a t ha ht).ne'
  have hnum := sub_ne_zero.mpr hne
  have hb : B a t≠0 := div_ne_zero hnum hden
  have h := ((B_deriv a t ha ht).div_const c).log (div_ne_zero hb hc)
  convert h using 1
  unfold B D
  field_simp [hnum,hden,hc] <;> field_simp [hden] <;> ring

private lemma D_deriv (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) (hne : t≠a) :
    HasDerivAt (D a) (E a t) t := by
  have hden := (den_pos a t ha ht).ne'
  have hnum := sub_ne_zero.mpr hne
  have h1 := (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id t).sub_const a) hnum
  have h2 := (hasDerivAt_const t a).div (denom_deriv a t) hden
  convert h1.add h2 using 1
  · rfl
  · unfold E
    simp only [id_eq]
    ring

private lemma E_neg (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) (hne : t≠a) : E a t < 0 := by
  have hden := den_pos a t ha ht
  have hnum := sub_ne_zero.mpr hne
  have hsq : (t-a)^2 ≤ (1-a*t)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (num_bound a t ha ht) 2
  have hprod : a^2*(t-a)^2 < (1-a*t)^2 :=
    (mul_lt_mul_of_pos_right (sq_lt a ha) (sq_pos_of_ne_zero hnum)).trans_le (by simpa using hsq)
  have hdiv : a^2/(1-a*t)^2 < 1/(t-a)^2 := (div_lt_div_iff₀ (pow_pos hden 2) (sq_pos_of_ne_zero hnum)).mpr (by simpa using hprod)
  unfold E
  rw [neg_div, add_comm, ← sub_eq_add_neg]
  exact sub_neg.mpr hdiv

theorem logConcavity (a t : ℝ) (ha : |a|<1) (ht : |t|≤1) (hne : t≠a) :
      let f : ℝ → ℝ := fun u => Real.log |(u-a)/(1-a*u)|
      let f1 : ℝ → ℝ := fun u => 1/(u-a)+a/(1-a*u)
      let f2 : ℝ := -1/(t-a)^2+a^2/(1-a*t)^2
      HasDerivAt f (f1 t) t ∧ HasDerivAt f1 f2 t ∧ f2<0 := by
  intro f f1 f2
  refine ⟨?_, D_deriv a t ha ht hne, E_neg a t ha ht hne⟩
  simpa [f,f1,B,D] using log_deriv a t 1 ha ht hne one_ne_zero

theorem tangent (m : ℕ) (a w : Fin m → ℝ) (s t₀ t : ℝ)
    (hs : |s|<1) (ht₀ : |t₀|≤1) (ht : |t|≤1)
    (ha : ∀ i : Fin m, |a i|<1 ∧ 0<w i ∧ a i<s)
    (hn : ∀ i : Fin m, ∀ u ∈ Set.Icc (min t₀ t) (max t₀ t), u≠a i) :
      let g : ℝ → ℝ := fun u =>
        ∑ i : Fin m, w i * Real.log |((u-a i)/(1-a i*u))/((s-a i)/(1-a i*s))|
      g t≤g t₀+deriv g t₀*(t-t₀) := by
  intro g
  let J := Set.Icc (min t₀ t) (max t₀ t)
  let F : ℝ → ℝ := fun u => ∑ i : Fin m, w i*D (a i) u
  let F' : ℝ → ℝ := fun u => ∑ i : Fin m, w i*E (a i) u
  have hu (u : ℝ) (hum : u∈J) : |u|≤1 := by
    obtain ⟨hl,hh⟩ := hum
    have h0 := abs_le.mp ht₀
    have h1 := abs_le.mp ht
    exact abs_le.mpr ⟨(le_min h0.1 h1.1).trans hl,hh.trans (max_le h0.2 h1.2)⟩
  have hder (u : ℝ) (hum : u∈J) : HasDerivAt g (F u) u := by
    dsimp [g,F]
    apply HasDerivAt.fun_sum
    intro i _
    have hnon : B (a i) s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_of_gt (ha i).2.2)) (den_pos (a i) s (ha i).1 hs.le).ne'
    exact HasDerivAt.const_mul (w i) (log_deriv (a i) u (B (a i) s) (ha i).1 (hu u hum) (hn i u hum) hnon)
  have h2der (u : ℝ) (hum : u∈J) : HasDerivAt F (F' u) u := by
    dsimp [F,F']
    apply HasDerivAt.fun_sum
    intro i _
    exact HasDerivAt.const_mul (w i) (D_deriv (a i) u (ha i).1 (hu u hum) (hn i u hum))
  have h2neg (u : ℝ) (hum : u∈J) : F' u≤0 := by
    dsimp [F']
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (ha i).2.1.le (E_neg (a i) u (ha i).1 (hu u hum) (hn i u hum)).le
  have hanti : AntitoneOn F J := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u hu => (h2der u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (h2der u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(h2der u (interior_subset hu)).deriv]
      exact h2neg u (interior_subset hu)
  have htc : t₀∈J := ⟨min_le_left _ _,le_max_left _ _⟩
  have htt : t∈J := ⟨min_le_right _ _,le_max_right _ _⟩
  rw [(hder t₀ htc).deriv]
  rcases lt_trichotomy t₀ t with hlt|heq|hgt
  · have hJ : J=Icc t₀ t := by unfold J; rw [min_eq_left hlt.le,max_eq_right hlt.le]
    obtain ⟨u,hum,hslope⟩ := exists_hasDerivAt_eq_slope g F hlt
      (fun u hu => (hder u (hJ.symm ▸ hu)).continuousAt.continuousWithinAt)
      (fun u hu => hder u (hJ.symm ▸ Ioo_subset_Icc_self hu))
    have hmono := hanti htc (hJ.symm ▸ Ioo_subset_Icc_self hum) hum.1.le
    have hs' := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ hmono)
    linarith
  · subst t
    simp
  · have hJ : J=Icc t t₀ := by unfold J; rw [min_eq_right hgt.le,max_eq_left hgt.le]
    obtain ⟨u,hum,hslope⟩ := exists_hasDerivAt_eq_slope g F hgt
      (fun u hu => (hder u (hJ.symm ▸ hu)).continuousAt.continuousWithinAt)
      (fun u hu => hder u (hJ.symm ▸ Ioo_subset_Icc_self hu))
    have hmono := hanti (hJ.symm ▸ Ioo_subset_Icc_self hum) htc hum.2.le
    have hs' := (le_div_iff₀ (sub_pos.mpr hgt)).mp (hslope ▸ hmono)
    linarith

theorem majorant (R A : ℝ) :
      0 ≤ 4 * A ^ 2 ∧
      (1 ≤ R → |A - R| ≤ 1 / 2 → 1 ≤ 4 * A ^ 2) ∧
      4 * A ^ 2 ≤ 8 * R ^ 2 + 8 * (A - R) ^ 2 := by
  refine ⟨by positivity, ?_, by nlinarith [sq_nonneg (A-2*R)]⟩
  intro hR hA
  have h := (abs_le.mp hA).1
  have ha : (1:ℝ)/2≤A := by linarith
  nlinarith [mul_nonneg (show 0≤A-1/2 by linarith) (show 0≤A+1/2 by linarith)]

end BlaschkeAux

theorem Conjectures.Goldbach.RoughBlaschkeConcavityAndFourierMajorant : (by
  classical
  exact
    ((∀ a t : ℝ, |a| < 1 → |t| ≤ 1 →
        let b : ℝ → ℝ := fun u => (u - a) / (1 - a * u)
        1 - a * t ≠ 0 ∧
        HasDerivAt b ((1 - a ^ 2) / (1 - a * t) ^ 2) t ∧
        0 < (1 - a ^ 2) / (1 - a * t) ^ 2 ∧
        |b t| ≤ 1) ∧
      (∀ (a : ℝ) (z : ℂ), |a| < 1 → ‖z‖ = 1 →
        1 - (a : ℂ) * z ≠ 0 ∧ ‖(z - (a : ℂ)) / (1 - (a : ℂ) * z)‖ = 1)) ∧
    (∀ a t : ℝ, |a| < 1 → |t| ≤ 1 → t ≠ a →
      let f : ℝ → ℝ := fun u => Real.log |(u - a) / (1 - a * u)|
      let f1 : ℝ → ℝ := fun u => 1 / (u - a) + a / (1 - a * u)
      let f2 : ℝ := -1 / (t - a) ^ 2 + a ^ 2 / (1 - a * t) ^ 2
      HasDerivAt f (f1 t) t ∧ HasDerivAt f1 f2 t ∧ f2 < 0) ∧
    (∀ (m : ℕ) (a w : Fin m → ℝ) (s t₀ t : ℝ),
      |s| < 1 → |t₀| ≤ 1 → |t| ≤ 1 →
      (∀ i : Fin m, |a i| < 1 ∧ 0 < w i ∧ a i < s) →
      (∀ i : Fin m, ∀ u ∈ Set.Icc (min t₀ t) (max t₀ t), u ≠ a i) →
      let g : ℝ → ℝ := fun u =>
        ∑ i : Fin m, w i * Real.log |((u - a i) / (1 - a i * u)) / ((s - a i) / (1 - a i * s))|
      g t ≤ g t₀ + deriv g t₀ * (t - t₀)) ∧
    (∀ R A : ℝ,
      0 ≤ 4 * A ^ 2 ∧
      (1 ≤ R → |A - R| ≤ 1 / 2 → 1 ≤ 4 * A ^ 2) ∧
      4 * A ^ 2 ≤ 8 * R ^ 2 + 8 * (A - R) ^ 2)) := by
  exact ⟨⟨BlaschkeAux.realBound, BlaschkeAux.complexBound⟩, BlaschkeAux.logConcavity,
    BlaschkeAux.tangent, BlaschkeAux.majorant⟩
