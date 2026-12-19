import Conjectures.Goldbach.F8Direct.LogCorridor
import Conjectures.Goldbach.F8Direct.InheritedCritical

namespace F8Direct.SymmetricLogPath
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem right_boundary (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hconj : ∀ z, f (conj z) = conj (f z)) (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ), 0 < (f ((σ:ℂ)+T*I)).re)
    (hright : ∀ t ∈ uIcc (-T) T, 0 < (f ((5/4:ℂ)+t*I)).re) :
    ((∫ σ : ℝ in (1/2)..(5/4), logDeriv f ((σ:ℂ)-T*I)) +
      (∫ t : ℝ in (-T)..T, logDeriv f ((5/4:ℂ)+t*I)*I) -
      (∫ σ : ℝ in (1/2)..(5/4), logDeriv f ((σ:ℂ)+T*I))).im =
      2*(f ((1/2:ℂ)+T*I)).arg := by
  have hc (σ : ℝ) : f ((σ:ℂ)-T*I) = conj (f ((σ:ℂ)+T*I)) := by
    convert hconj ((σ:ℂ)+T*I) using 1 <;> simp [sub_eq_add_neg]
  have hbottom : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (f ((σ:ℂ)+(-T)*I)).re := by
    intro σ hσ
    simpa only [Complex.ofReal_neg,neg_mul,←sub_eq_add_neg,hc,Complex.conj_re] using htop σ hσ
  have hb := LogCorridor.horizontal f hf (1/2) (5/4) (-T) hbottom
  have ht := LogCorridor.horizontal f hf (1/2) (5/4) T htop
  have hv := LogCorridor.vertical f hf (-T) T (5/4)
    (by simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using hright)
  have hp := htop (1/2) left_mem_uIcc
  have hc0 := hc (1/2)
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] at hc0 hp
  have ha : (f ((1/2:ℂ)-T*I)).arg = -(f ((1/2:ℂ)+T*I)).arg := by
    rw [hc0,Complex.arg_conj,if_neg (Complex.slitPlane_arg_ne_pi
      (Complex.mem_slitPlane_iff.mpr (.inl hp)))]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_neg,
    neg_mul,←sub_eq_add_neg] at hb ht hv
  rw [Complex.sub_im,Complex.add_im,hb,hv,ht,ha]
  ring

end
end F8Direct.SymmetricLogPath

namespace F8Direct.CountWindow

theorem unique_integer (N : ℕ) (m a : ℝ)
    (hmlo : (164518 / 100 : ℝ) ≤ m) (hmhi : m ≤ 164519 / 100)
    (halo : (28 / 100 : ℝ) ≤ a) (hahi : a ≤ 29 / 100)
    (herr : |(N : ℝ) - (m + 2 * a)| ≤ 70 / 100) :
    N = 1646 := by
  have he := abs_le.mp herr
  have hlo : (1645 : ℝ) < N := by linarith [he.1]
  have hhi : (N : ℝ) < 1647 := by linarith [he.2]
  have hlo' : 1645 < N := by exact_mod_cast hlo
  have hhi' : N < 1647 := by exact_mod_cast hhi
  omega

theorem from_exact_identity (N : ℕ) (b g g₀ a : ℝ)
    (hid : (N : ℝ) = b + 2 * a + g)
    (hgamma : |g - g₀| ≤ 70 / 100)
    (hmlo : (164518 / 100 : ℝ) ≤ b + g₀)
    (hmhi : b + g₀ ≤ 164519 / 100)
    (halo : (28 / 100 : ℝ) ≤ a) (hahi : a ≤ 29 / 100) :
    N = 1646 := by
  apply unique_integer N (b + g₀) a hmlo hmhi halo hahi
  calc |(N : ℝ) - (b + g₀ + 2 * a)| = |g - g₀| := by rw [hid]; ring_nf
    _ ≤ 70 / 100 := hgamma

end F8Direct.CountWindow

namespace F8Direct.SymmetricLogPath
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem continuous_logDeriv_path (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z : ℝ → ℂ) (hz : Continuous z) (S : Set ℝ)
    (hp : ∀ t ∈ S, 0 < (f (z t)).re) :
    ContinuousOn (fun t => logDeriv f (z t)) S := by
  have ha : AnalyticOnNhd ℂ f univ := fun t _ => hf.analyticAt t
  have hd : Continuous (deriv f) := continuousOn_univ.mp ha.deriv.continuousOn
  intro t ht
  dsimp only [logDeriv_apply]
  apply ((hd.comp hz).continuousAt.continuousWithinAt).div
    (hf.continuous.comp hz).continuousAt.continuousWithinAt
  intro he
  change f (z t) = 0 at he
  have h := hp t ht
  rw [he] at h
  exact lt_irrefl 0 h

theorem real_integrals (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hconj : ∀ z, f (conj z) = conj (f z)) (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ), 0 < (f ((σ:ℂ)+T*I)).re)
    (hright : ∀ t ∈ uIcc (-T) T, 0 < (f ((5/4:ℂ)+t*I)).re) :
    (∫ t : ℝ in (-T)..T, (logDeriv f ((5/4:ℂ)+t*I)).re) -
      2*(∫ σ : ℝ in (1/2)..(5/4), (logDeriv f ((σ:ℂ)+T*I)).im) =
      2*(f ((1/2:ℂ)+T*I)).arg := by
  have ht := LogCorridor.horizontal f hf (1/2) (5/4) T htop
  have hv := LogCorridor.vertical f hf (-T) T (5/4)
    (by simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using hright)
  have hit := (continuous_logDeriv_path f hf
    (fun σ : ℝ => (σ:ℂ)+T*I) (by fun_prop) _ htop).intervalIntegrable (μ := volume)
  have hiv := ((continuous_logDeriv_path f hf
    (fun t : ℝ => (5/4:ℂ)+t*I) (by fun_prop) _ hright).mul_const I).intervalIntegrable (μ := volume)
  have ht' : (∫ σ : ℝ in (1/2)..(5/4), (logDeriv f ((σ:ℂ)+T*I)).im) =
      (f ((5/4:ℂ)+T*I)).arg-(f ((1/2:ℂ)+T*I)).arg := by
    have h := Complex.imCLM.intervalIntegral_comp_comm hit
    simp only [Complex.imCLM_apply] at h
    rw [h]
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using ht
  have hv' : (∫ t : ℝ in (-T)..T, (logDeriv f ((5/4:ℂ)+t*I)).re) =
      (f ((5/4:ℂ)+T*I)).arg-(f ((5/4:ℂ)-T*I)).arg := by
    have h := Complex.imCLM.intervalIntegral_comp_comm hiv
    simp only [Complex.imCLM_apply,Complex.mul_im,Complex.I_im,Complex.I_re,
      mul_one,mul_zero,add_zero] at h
    rw [h]
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg,
      neg_mul,←sub_eq_add_neg] using hv
  have hc : f ((5/4:ℂ)-T*I) = conj (f ((5/4:ℂ)+T*I)) := by
    convert hconj ((5/4:ℂ)+T*I) using 1 <;> simp [sub_eq_add_neg,map_ofNat]
  have hp := htop (5/4) right_mem_uIcc
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat] at hp
  have ha : (f ((5/4:ℂ)-T*I)).arg = -(f ((5/4:ℂ)+T*I)).arg := by
    rw [hc,Complex.arg_conj,ite_eq_right (Complex.slitPlane_arg_ne_pi
      (Complex.mem_slitPlane_iff.mpr (.inl hp)))]
  rw [ht',hv',ha]
  ring

end
end F8Direct.SymmetricLogPath


namespace F8Direct.RootTableSaturation
open Complex Finset
open scoped ComplexConjugate
noncomputable section

theorem saturation {α : Type*} [DecidableEq α] (S R : Finset α) (w : α → ℕ)
    (hsub : R ⊆ S) (hpos : ∀ x ∈ S, 1 ≤ w x)
    (hmass : ∑ x ∈ S, w x = R.card) :
    S = R ∧ ∀ x ∈ S, w x = 1 := by
  have hc : S.card ≤ ∑ x ∈ S, w x := by
    simpa using (Finset.sum_le_sum hpos)
  have heq : R = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨heq.symm, ?_⟩
  intro x hx
  by_contra hn
  have hgt : 1 < w x := by have := hpos x hx; omega
  have hstrict : S.card < ∑ y ∈ S, w y := by
    simpa using (Finset.sum_lt_sum hpos ⟨x, hx, hgt⟩)
  have hcard := congrArg Finset.card heq
  omega

theorem conjugate_pairs_card {α : Type*} [Fintype α] (r : α → ℂ)
    (hinj : Function.Injective r) (hpos : ∀ i, 0 < (r i).im) :
    ((univ.image r) ∪ (univ.image (fun i => conj (r i)))).card =
      2 * Fintype.card α := by
  classical
  have hdis : Disjoint (univ.image r) (univ.image (fun i => conj (r i))) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    have he := congrArg Complex.im (hi.trans hj.symm)
    simp only [Complex.conj_im] at he
    linarith [hpos i, hpos j]
  have hcinj : Function.Injective (fun i => conj (r i)) := by
    intro i j h
    apply hinj
    have := congrArg (fun z : ℂ => conj z) h
    simpa using this
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hcinj, Finset.card_univ]
  omega

theorem paired_saturation {α : Type*} [Fintype α] (r : α → ℂ)
    (hinj : Function.Injective r) (hpos : ∀ i, 0 < (r i).im)
    (S : Finset ℂ) (w : ℂ → ℕ)
    (hroot : ∀ i, r i ∈ S) (hconj : ∀ i, conj (r i) ∈ S)
    (hweight : ∀ z ∈ S, 1 ≤ w z)
    (hmass : ∑ z ∈ S, w z = 2 * Fintype.card α) :
    S = (univ.image r) ∪ (univ.image (fun i => conj (r i))) ∧
      ∀ z ∈ S, w z = 1 := by
  classical
  apply saturation S _ w ?_ hweight
    (hmass.trans (conjugate_pairs_card r hinj hpos).symm)
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hroot i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hconj i

end
end F8Direct.RootTableSaturation

namespace F8Direct.SymmetricQ3
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem reflect_zero (z : ℂ) (hre : 0 < z.re) (hz : Zero1.chi.LFunction z = 0) :
    Zero1.chi.LFunction (1-z) = 0 := by
  have hg : DirichletCharacter.gammaFactor Zero1.chi z ≠ 0 := by
    rw [Zero1.chi_odd.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re,Complex.one_re]
    linarith
  have hc : DirichletCharacter.completedLFunction Zero1.chi z = 0 := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor Zero1.chi z
      (Or.inr (by norm_num : (3:ℕ) ≠ 1))
    rw [hz] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hg
  have hfe := Zero1.chi_primitive.completedLFunction_one_sub z
  rw [Zero1.chi_inv_eq,hc,mul_zero] at hfe
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor Zero1.chi (1-z)
    (Or.inr (by norm_num : (3:ℕ) ≠ 1)),hfe,zero_div]

theorem right_top_nonzero (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re)
    (z : ℂ) (hlo : 1/2 ≤ z.re) (hhi : z.re ≤ 5/4) (him : z.im = T) :
    Zero1.chi.LFunction z ≠ 0 := by
  have hm : z.re ∈ uIcc (1/2:ℝ) (5/4:ℝ) := by
    rw [uIcc_of_le (by norm_num)]
    exact ⟨hlo,hhi⟩
  have hp := htop z.re hm
  have he : (z.re:ℂ)+T*I = z := by
    apply Complex.ext <;> simp [him]
  rw [he] at hp
  intro hz
  rw [hz] at hp
  exact lt_irrefl 0 hp

theorem top_nonzero (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re)
    (z : ℂ) (hlo : 0 < z.re) (hhi : z.re < 1) (him : z.im = T) :
    Zero1.chi.LFunction z ≠ 0 := by
  by_cases hhalf : 1/2 ≤ z.re
  · exact right_top_nonzero T htop z hhalf (by linarith) him
  · intro hz
    have hz' : Zero1.chi.LFunction (conj z) = 0 := by
      rw [Zero1.LFunction_conj,hz,map_zero]
    have hreflect := reflect_zero (conj z) (by simpa using hlo) hz'
    apply right_top_nonzero T htop (1-conj z) ?_ ?_ ?_ hreflect
    · simp only [Complex.sub_re,Complex.one_re,Complex.conj_re]
      linarith
    · simp only [Complex.sub_re,Complex.one_re,Complex.conj_re]
      linarith
    · simp [him]

theorem good_height_of_top (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re) :
    ∀ z : ℂ, 0 < z.re → z.re < 1 → |z.im| = T → Zero1.chi.LFunction z ≠ 0 := by
  intro z hlo hhi him
  by_cases hsign : 0 ≤ z.im
  · rw [abs_of_nonneg hsign] at him
    exact top_nonzero T htop z hlo hhi him
  · rw [abs_of_neg (lt_of_not_ge hsign)] at him
    intro hz
    have hz' : Zero1.chi.LFunction (conj z) = 0 := by
      rw [Zero1.LFunction_conj,hz,map_zero]
    exact top_nonzero T htop (conj z) (by simpa using hlo) (by simpa using hhi)
      (by simpa using him) hz'

theorem real_integrals (T : ℝ)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re)
    (hright : ∀ t ∈ uIcc (-T) T, 0 < (Zero1.chi.LFunction ((5/4:ℂ)+t*I)).re) :
    (∫ t : ℝ in (-T)..T, (logDeriv Zero1.chi.LFunction ((5/4:ℂ)+t*I)).re) -
      2*(∫ σ : ℝ in (1/2)..(5/4), (logDeriv Zero1.chi.LFunction ((σ:ℂ)+T*I)).im) =
      2*(Zero1.chi.LFunction ((1/2:ℂ)+T*I)).arg :=
  SymmetricLogPath.real_integrals Zero1.chi.LFunction Zero1.entire Zero1.LFunction_conj
    T htop hright

end
end F8Direct.SymmetricQ3
