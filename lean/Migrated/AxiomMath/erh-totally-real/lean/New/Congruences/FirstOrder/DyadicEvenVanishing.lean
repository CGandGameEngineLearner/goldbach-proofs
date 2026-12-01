import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import New.Congruences.BrumerStark.AbelianClassNumberMinus

/-!
# Unconditional `c`-even vanishing of dyadic smoothed Stickelberger coefficients

Discharges the `c`-even vanishing hypothesis `θ(p) + θ(p · c) = 0` (and hence the first factor
`2 ∣ θ(p) - θ(p · c)`) on every dyadic cyclotomic CM layer `H_b = layerField 2 E b / E⁺`
(see `erh-11` `#1823` 18:21Z §3–4), unconditionally and without needing the non-principal Hecke
functional equation:

1. **`totallyReal_entireQuotient_zero_eq_zero`:** for any two totally real number fields `K₁, K₂`
   with `[K₁ : ℚ] < [K₂ : ℚ]` and any function `L_quot` differentiable on `Re s > -1` with
   `ζ_{K₂}(s) = ζ_{K₁}(s) · L_quot(s)` on `Re s > 1`, proves `L_quot 0 = 0` from the Dedekind
   zeta functional equation (`exists_completedDedekindZeta_fe`) and `s · Γ_ℝ(s) → 2` as `s → 0`.
2. **`eq_zero_of_exists_odd_pow_sum_eq_zero`:** since `θ(g) ∈ ℤ` and `cyclotomic (2 ^ k) ℚ` is
   irreducible over `ℚ`, vanishing of `∑ g, qzToComplex ((ψ ^ a) g) · θ(g)` for any odd `a` forces
   vanishing for `ψ` itself.
3. **`sum_theta_eq_zero` & `sum_qzToComplex_mul_theta_eq_zero_of_even`:** combines (1)–(2) on
   `K_ψ / K_{ψ ^ 2} ⊆ maximalRealSubfield (layerField 2 E b)` with the `1 - 1 = 0` dyadic Euler
   factor for `ψ = 1` (`New.FinPlace.exists_natCast_mem F 2`) to show
   `∑ g : Q, qzToComplex (ψ g) · θ (layerPlusEmb 2 E b g) = 0` for every `c`-even `ψ`.
4. **`smoothed_add_conj_eq_zero`, `smoothed_conj_eq_neg`, `two_dvd_smoothed_sub_conj`:** Fourier
   inversion on `Q = Gal(Ω / E⁺) ⧸ layerPlusSubgroup 2 E b` yields
   `θ (layerPlusEmb 2 E b g) + θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b)) = 0` and
   `(2 : ℤ) ∣ θ (layerPlusEmb 2 E b g) - θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b))`
   unconditionally for every `g : Q`.
-/

noncomputable section

namespace New.OddPart.DyadicEvenVanishing

open Complex Filter Finset NumberField Polynomial New New.BrumerStark
open scoped Topology Classical

/-! ### 1. Vanishing at `s = 0` of the Dedekind zeta quotient of totally real fields -/

private lemma isOpen_and_isPreconnected_re_gt_diff_zero_one :
    IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1} ∧
      IsPreconnected {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1} := by
  set U : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1}
  have hU_eq_inter : U = {s : ℂ | (-1 : ℝ) < s.re} ∩ ({(0 : ℂ)}ᶜ ∩ {(1 : ℂ)}ᶜ) := by
    ext s; simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq_inter]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
  refine ⟨hU_open, ?_⟩
  set Upos : Set ℂ := {s : ℂ | (-1 : ℝ) < s.re ∧ (0 : ℝ) < s.im}
  set Uneg : Set ℂ := {s : ℂ | (-1 : ℝ) < s.re ∧ s.im < (0 : ℝ)}
  set Uright : Set ℂ := {s : ℂ | (1 : ℝ) < s.re}
  have hUpos_sub : Upos ⊆ U := fun s hs ↦
    ⟨hs.1, fun h0 ↦ by have := hs.2; rw [h0] at this; simp at this,
      fun h1 ↦ by have := hs.2; rw [h1] at this; simp at this⟩
  have hUneg_sub : Uneg ⊆ U := fun s hs ↦
    ⟨hs.1, fun h0 ↦ by have := hs.2; rw [h0] at this; simp at this,
      fun h1 ↦ by have := hs.2; rw [h1] at this; simp at this⟩
  have hUright_sub : Uright ⊆ U := fun s hs ↦ by
    have hs' : (1 : ℝ) < s.re := hs
    refine ⟨by linarith, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h0, Complex.zero_re] at hs'; linarith
    · rw [h1, Complex.one_re] at hs'; linarith
  have hUpos_conv : Convex ℝ Upos :=
    (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)
  have hUneg_conv : Convex ℝ Uneg :=
    (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)
  have hUright_conv : Convex ℝ Uright := convex_halfSpace_re_gt 1
  let V : Set ℂ := (Upos ∪ Uright) ∪ Uneg
  have h2I_pos : (2 + I : ℂ) ∈ Upos := ⟨by simp; norm_num, by simp⟩
  have h2I_right : (2 + I : ℂ) ∈ Uright := by simp [Uright]
  have h2I_mem : (2 + I : ℂ) ∈ V := Or.inl (Or.inl h2I_pos)
  have h2nI_right : (2 - I : ℂ) ∈ Uright := by simp [Uright]
  have h2nI_neg : (2 - I : ℂ) ∈ Uneg := ⟨by simp; norm_num, by simp⟩
  have hV_conn : IsPreconnected V :=
    (hUpos_conv.isPreconnected.union' ⟨2 + I, h2I_pos, h2I_right⟩
      hUright_conv.isPreconnected).union'
      ⟨2 - I, Or.inr h2nI_right, h2nI_neg⟩
      hUneg_conv.isPreconnected
  have h_join : ∀ z ∈ U, ∃ S : Set ℂ, S ⊆ U ∧ IsPreconnected S ∧ z ∈ S ∧ (S ∩ V).Nonempty := by
    intro z hz
    by_cases hzm : z ∈ V
    · exact ⟨V, Set.union_subset (Set.union_subset hUpos_sub hUright_sub) hUneg_sub,
        hV_conn, hzm, ⟨z, hzm, hzm⟩⟩
    · have him : z.im = 0 := by
        rcases lt_trichotomy z.im 0 with hlt | heq | hgt
        · exact absurd (Or.inr ⟨hz.1, hlt⟩) hzm
        · exact heq
        · exact absurd (Or.inl (Or.inl ⟨hz.1, hgt⟩)) hzm
      have hre0 : z.re ≠ 0 := fun h ↦ hz.2.1 (Complex.ext h him)
      have hre1 : z.re ≠ 1 := fun h ↦ hz.2.2 (Complex.ext h him)
      let S : Set ℂ := {w : ℂ | w.re = z.re ∧ 0 ≤ w.im}
      have hS_sub : S ⊆ U := fun w hw ↦
        ⟨hw.1.symm ▸ hz.1, fun h0 ↦ hre0 (by simpa [h0] using hw.1.symm),
          fun h1 ↦ hre1 (by simpa [h1] using hw.1.symm)⟩
      have hS_conv : Convex ℝ S := by
        intro a ha b hb x y hx hy hxy
        have ha1 : a.re = z.re := ha.1
        have hb1 : b.re = z.re := hb.1
        have ha2 : 0 ≤ a.im := ha.2
        have hb2 : 0 ≤ b.im := hb.2
        refine ⟨?_, ?_⟩
        · change (x • a + y • b).re = z.re
          simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, ha1, hb1]
          rw [← add_mul, hxy, one_mul]
        · change 0 ≤ (x • a + y • b).im
          simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
          nlinarith
      refine ⟨S, hS_sub, hS_conv.isPreconnected, ⟨rfl, le_of_eq him.symm⟩,
        ⟨z + I, ⟨by simp, by simp [him]⟩, Or.inl (Or.inl ⟨by simp [hz.1], by simp [him]⟩)⟩⟩
  have hU_eq : U = V ∪ ⋃ z : U, (h_join z.1 z.2).choose := by
    ext w
    constructor
    · intro hw; exact Or.inr (Set.mem_iUnion.2 ⟨⟨w, hw⟩, (h_join w hw).choose_spec.2.2.1⟩)
    · rintro (hw | hw)
      · exact Set.union_subset (Set.union_subset hUpos_sub hUright_sub) hUneg_sub hw
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hw
        exact (h_join z.1 z.2).choose_spec.1 hz
  rw [hU_eq]
  have h_all : ∀ z : U, IsPreconnected (V ∪ (h_join z.1 z.2).choose) := fun z ↦ by
    obtain ⟨w, hwS, hwV⟩ := (h_join z.1 z.2).choose_spec.2.2.2
    exact hV_conn.union' ⟨w, hwV, hwS⟩ (h_join z.1 z.2).choose_spec.2.1
  have h_cov : V ∪ ⋃ z : U, (h_join z.1 z.2).choose =
      ⋃ z : U, (V ∪ (h_join z.1 z.2).choose) := by
    ext w
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hw | ⟨z, hz⟩)
      · exact ⟨⟨2 + I, hUpos_sub h2I_pos⟩, Or.inl hw⟩
      · exact ⟨z, Or.inr hz⟩
    · rintro ⟨z, hw | hw⟩
      · exact Or.inl hw
      · exact Or.inr ⟨z, hw⟩
  rw [h_cov, ← Set.sUnion_range]
  exact isPreconnected_sUnion (2 + I) _
    (by rintro _ ⟨z, rfl⟩; exact Or.inl h2I_mem)
    (by rintro _ ⟨z, rfl⟩; exact h_all z)

private lemma dedekindZeta_real_ne_zero (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 < x) : NumberField.dedekindZeta K (x : ℂ) ≠ 0 := by
  have h_sum_r := New.hasSum_eulerProd (K := K) (s := x) 1 (fun _ ↦ by simp) hx
  have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K (s := (x : ℂ))
    (by simpa using hx)
  have h2 : HasSum (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-(x : ℂ)))
      (New.eulerProd (K := K) (fun _ ↦ 1) x) := by
    simpa using h_sum_r
  have h_zeta : NumberField.dedekindZeta K (x : ℂ) = New.eulerProd (K := K) (fun _ ↦ 1) x := by
    refine (h1.congr_fun fun I ↦ ?_).unique h2
    by_cases hI : I = ⊥
    · subst hI
      have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by linarith))
      simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
        Complex.zero_cpow hx0]
    · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI]
  rw [h_zeta, (New.eulerProd_eq_exp (fun _ ↦ by simp) hx).1]
  exact Complex.exp_ne_zero _

/-- **Dedekind zeta quotient of totally real fields vanishes at `s = 0`:**
if `K₁, K₂` are totally real number fields with `[K₁ : ℚ] < [K₂ : ℚ]` and `L_quot` is
differentiable on `Re s > -1` satisfying `ζ_{K₂}(s) = ζ_{K₁}(s) · L_quot(s)` on `Re s > 1`,
then `L_quot 0 = 0`. -/
theorem totallyReal_entireQuotient_zero_eq_zero
    (K₁ K₂ : Type) [Field K₁] [NumberField K₁] [IsTotallyReal K₁]
    [Field K₂] [NumberField K₂] [IsTotallyReal K₂]
    (hdeg : Module.finrank ℚ K₁ < Module.finrank ℚ K₂)
    {L_quot : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_quot {s : ℂ | -1 < s.re})
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K₂ s = NumberField.dedekindZeta K₁ s * L_quot s) :
    L_quot 0 = 0 := by
  set d₁ : ℕ := Module.finrank ℚ K₁
  set d₂ : ℕ := Module.finrank ℚ K₂
  set m : ℕ := d₂ - d₁
  have hm : 1 ≤ m := by omega
  have hd₂ : d₂ = d₁ + m := by omega
  have hcx₁ : InfinitePlace.nrComplexPlaces K₁ = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K₁
  have hcx₂ : InfinitePlace.nrComplexPlaces K₂ = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K₂
  have hreal₁ : InfinitePlace.nrRealPlaces K₁ = d₁ := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K₁
    change InfinitePlace.nrRealPlaces K₁ + 2 * InfinitePlace.nrComplexPlaces K₁ = d₁ at h
    rw [hcx₁, mul_zero, add_zero] at h; exact h
  have hreal₂ : InfinitePlace.nrRealPlaces K₂ = d₂ := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K₂
    change InfinitePlace.nrRealPlaces K₂ + 2 * InfinitePlace.nrComplexPlaces K₂ = d₂ at h
    rw [hcx₂, mul_zero, add_zero] at h; exact h
  obtain ⟨Λ₁, hΛ₁_diff, hΛ₁_fe, hΛ₁_right⟩ := exists_completedDedekindZeta_fe K₁
  obtain ⟨Λ₂, hΛ₂_diff, hΛ₂_fe, hΛ₂_right⟩ := exists_completedDedekindZeta_fe K₂
  have hD₁_pos : (0 : ℝ) < (|(discr K₁ : ℤ)| : ℝ) := by
    exact_mod_cast abs_pos.2 (discr_ne_zero K₁)
  have hD₂_pos : (0 : ℝ) < (|(discr K₂ : ℤ)| : ℝ) := by
    exact_mod_cast abs_pos.2 (discr_ne_zero K₂)
  set rD : ℝ := (|(discr K₂ : ℤ)| : ℝ) / (|(discr K₁ : ℤ)| : ℝ)
  have hrD_pos : 0 < rD := div_pos hD₂_pos hD₁_pos
  have hrD_ne : (rD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrD_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  let g (s : ℂ) : ℂ := (rD : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ m * L_quot s
  set U : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1}
  obtain ⟨hU_open, hU_conn⟩ := isOpen_and_isPreconnected_re_gt_diff_zero_one
  have hgr_eq : Complex.Gammaℝ = fun z ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext Complex.Gammaℝ_def
  have hg_diff : DifferentiableOn ℂ g U := by
    have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ (rD : ℂ) ^ (s / 2)) U :=
      ((differentiable_id.div_const 2).const_cpow (Or.inl hrD_ne)).differentiableOn
    have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gammaℝ s ^ m) U := by
      refine DifferentiableOn.pow (fun s hs ↦ DifferentiableAt.differentiableWithinAt ?_) m
      rw [hgr_eq]
      have hnot_neg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
        intro n hn
        cases n with
        | zero =>
          simp only [Nat.cast_zero, neg_zero] at hn
          have h2 := congrArg (· * 2) hn
          rw [div_mul_cancel₀ _ two_ne_zero, zero_mul] at h2
          exact hs.2.1 h2
        | succ n =>
          have hre := congrArg Complex.re hn
          simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re, Nat.cast_succ,
            Complex.add_re, Complex.one_re] at hre
          have : -1 < s.re := hs.1
          linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
        ((Complex.differentiableAt_Gamma _ hnot_neg).comp s (differentiableAt_id.div_const 2)))
    exact (h1.mul h2).mul (hL_diff.mono fun s hs ↦ hs.1)
  have hprod_eq_right (s : ℂ) (hs : 1 < s.re) : g s * Λ₁ s = Λ₂ s := by
    rw [hΛ₁_right s hs, hΛ₂_right s hs, hL_eq s hs, hreal₁, hreal₂, hcx₁, hcx₂, hd₂]
    simp only [pow_zero, mul_one, pow_add]
    have hdisc : ((|(discr K₂ : ℤ)| : ℤ) : ℂ) ^ (s / 2) =
        (rD : ℂ) ^ (s / 2) * ((|(discr K₁ : ℤ)| : ℤ) : ℂ) ^ (s / 2) := by
      have h1 : ((|(discr K₂ : ℤ)| : ℤ) : ℂ) = ((|(discr K₂ : ℤ)| : ℝ) : ℂ) := by norm_cast
      have h2 : ((|(discr K₁ : ℤ)| : ℤ) : ℂ) = ((|(discr K₁ : ℤ)| : ℝ) : ℂ) := by norm_cast
      rw [h1, h2, ← Complex.mul_cpow_ofReal_nonneg hrD_pos.le hD₁_pos.le]
      congr 1
      dsimp only [rD]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hD₁_pos.ne']
    dsimp only [g]
    rw [hdisc]
    ring
  have hprod_eq_U : ∀ s ∈ U, g s * Λ₁ s = Λ₂ s := by
    have h_ev : (fun s ↦ g s * Λ₁ s) =ᶠ[𝓝 (2 : ℂ)] Λ₂ := by
      have hopen1 : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen1.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} by norm_num)]
        with s hs
      exact hprod_eq_right s hs
    have h_an1 : AnalyticOnNhd ℂ (fun s ↦ g s * Λ₁ s) U :=
      (hg_diff.mul (hΛ₁_diff.mono fun s (hs : s ∈ U) ↦ hs.2)).analyticOnNhd hU_open
    have h_an2 : AnalyticOnNhd ℂ Λ₂ U :=
      (hΛ₂_diff.mono fun s (hs : s ∈ U) ↦ hs.2).analyticOnNhd hU_open
    exact h_an1.eqOn_of_preconnected_of_eventuallyEq h_an2 hU_conn
      ⟨by norm_num, by norm_num, by norm_num⟩ h_ev
  have hg_symm (x : ℝ) (hx1 : 1 < x) (hx2 : x < 2) : g (1 - (x : ℂ)) = g (x : ℂ) := by
    have hxU : (x : ℂ) ∈ U :=
      ⟨by simpa using (by linarith : (-1 : ℝ) < x),
        by exact_mod_cast (by linarith : x ≠ 0), by exact_mod_cast (ne_of_gt hx1)⟩
    have h1xU : (1 - (x : ℂ)) ∈ U := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
      · rw [sub_ne_zero]; exact (by exact_mod_cast (ne_of_lt hx1) : (1 : ℂ) ≠ (x : ℂ))
      · intro h
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
        linarith
    have hΛ₁_ne : Λ₁ (x : ℂ) ≠ 0 := by
      rw [hΛ₁_right (x : ℂ) (by simpa using hx1), hreal₁, hcx₁]
      simp only [pow_zero, mul_one]
      have hdisc_ne : ((|(discr K₁ : ℤ)| : ℤ) : ℂ) ^ ((x : ℂ) / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, -⟩
        have : (|(discr K₁ : ℤ)| : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have hgam_ne : Complex.Gammaℝ (x : ℂ) ≠ 0 := by
        rw [Complex.Gammaℝ_def]
        refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, -⟩
        exact hpi_ne h0
      exact mul_ne_zero (mul_ne_zero hdisc_ne (pow_ne_zero d₁ hgam_ne))
        (dedekindZeta_real_ne_zero K₁ hx1)
    have hmul : g (1 - (x : ℂ)) * Λ₁ (x : ℂ) = g (x : ℂ) * Λ₁ (x : ℂ) := by
      calc g (1 - (x : ℂ)) * Λ₁ (x : ℂ)
          = g (1 - (x : ℂ)) * Λ₁ (1 - (x : ℂ)) := by rw [hΛ₁_fe (x : ℂ) hxU.2.1 hxU.2.2]
        _ = Λ₂ (1 - (x : ℂ)) := hprod_eq_U _ h1xU
        _ = Λ₂ (x : ℂ) := (hΛ₂_fe (x : ℂ) hxU.2.1 hxU.2.2).symm
        _ = g (x : ℂ) * Λ₁ (x : ℂ) := (hprod_eq_U _ hxU).symm
    exact mul_right_cancel₀ hΛ₁_ne hmul
  have h1x_tendsto : Tendsto (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
      (Complex.continuous_ofReal.tendsto 1)).mono_left nhdsWithin_le_nhds
  have hg_cont1 : ContinuousAt g 1 := by
    have h1 : ContinuousAt (fun s : ℂ ↦ (rD : ℂ) ^ (s / 2)) 1 :=
      ((differentiable_id.div_const 2).const_cpow (Or.inl hrD_ne)).continuous.continuousAt
    have h2 : ContinuousAt (fun s : ℂ ↦ Complex.Gammaℝ s ^ m) 1 := by
      have hgam1 : DifferentiableAt ℂ Complex.Gammaℝ 1 := by
        rw [hgr_eq]
        have hnn : ∀ n : ℕ, (1 : ℂ) / 2 ≠ -(n : ℂ) := fun n hn ↦ by
          have := congrArg Complex.re hn
          simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
          ((Complex.differentiableAt_Gamma _ hnn).comp (1 : ℂ) (differentiableAt_id.div_const 2))
      exact (hgam1.pow m).continuousAt
    have h3 : ContinuousAt L_quot 1 :=
      (hL_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (-1 : ℝ) < (1 : ℂ).re))).continuousAt
    exact (h1.mul h2).mul h3
  have ht_rhs : Tendsto (fun x : ℝ ↦ ((1 : ℂ) - (x : ℂ)) ^ m * g (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hpow : Tendsto (fun x : ℝ ↦ ((1 : ℂ) - (x : ℂ)) ^ m) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa [zero_pow (by omega : m ≠ 0)] using h1x_tendsto.pow m
    have hg1 : Tendsto (fun x : ℝ ↦ g (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) :=
      hg_cont1.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
    simpa using hpow.mul hg1
  have hL_cont0 : ContinuousAt L_quot 0 :=
    (hL_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (-1 : ℝ) < (0 : ℂ).re))).continuousAt
  have hz_gam_eq (z : ℂ) (hz : z ≠ 0) :
      z * Complex.Gammaℝ z = 2 * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1) := by
    rw [Complex.Gammaℝ_def, Complex.Gamma_add_one (z / 2) (div_ne_zero hz two_ne_zero)]
    ring
  have ht_zgam : Tendsto (fun z : ℂ ↦ 2 * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1))
      (𝓝 (0 : ℂ)) (𝓝 (2 : ℂ)) := by
    have h1 : ContinuousAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) 0 :=
      ((differentiable_id.neg.div_const 2).const_cpow (Or.inl hpi_ne)).continuous.continuousAt
    have h2 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (z / 2 + 1)) 0 := by
      have hnn : ∀ n : ℕ, (0 : ℂ) / 2 + 1 ≠ -(n : ℂ) := fun n hn ↦ by
        have := congrArg Complex.re hn
        simp only [zero_div, zero_add, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((Complex.differentiableAt_Gamma _ hnn).comp (0 : ℂ)
        ((differentiableAt_id.div_const 2).add_const 1)).continuousAt
    have hcont : ContinuousAt (fun z : ℂ ↦ 2 * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1)) 0 :=
      (continuousAt_const.mul h1).mul h2
    have hval : (2 : ℂ) * (Real.pi : ℂ) ^ (-(0 : ℂ) / 2) * Complex.Gamma ((0 : ℂ) / 2 + 1) = 2 := by
      simp [Complex.Gamma_one]
    have ht := hcont.tendsto
    rwa [hval] at ht
  have ht_lhs_aux : Tendsto (fun x : ℝ ↦
      (rD : ℂ) ^ (((1 : ℂ) - (x : ℂ)) / 2) *
        (2 * (Real.pi : ℂ) ^ (-((1 : ℂ) - (x : ℂ)) / 2) *
          Complex.Gamma (((1 : ℂ) - (x : ℂ)) / 2 + 1)) ^ m *
        L_quot ((1 : ℂ) - (x : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 : ℂ) ^ m * L_quot 0)) := by
    have h1 : Tendsto (fun x : ℝ ↦ (rD : ℂ) ^ (((1 : ℂ) - (x : ℂ)) / 2))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      have hc : ContinuousAt (fun z : ℂ ↦ (rD : ℂ) ^ (z / 2)) 0 :=
        ((differentiable_id.div_const 2).const_cpow (Or.inl hrD_ne)).continuous.continuousAt
      have hval : (rD : ℂ) ^ ((0 : ℂ) / 2) = 1 := by simp
      have ht := hc.tendsto.comp h1x_tendsto
      rwa [hval] at ht
    have h2 : Tendsto (fun x : ℝ ↦
        (2 * (Real.pi : ℂ) ^ (-((1 : ℂ) - (x : ℂ)) / 2) *
          Complex.Gamma (((1 : ℂ) - (x : ℂ)) / 2 + 1)) ^ m)
        (𝓝[>] (1 : ℝ)) (𝓝 ((2 : ℂ) ^ m)) :=
      (ht_zgam.comp h1x_tendsto).pow m
    have h3 : Tendsto (fun x : ℝ ↦ L_quot ((1 : ℂ) - (x : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 (L_quot 0)) :=
      hL_cont0.tendsto.comp h1x_tendsto
    simpa using (h1.mul h2).mul h3
  have hev_lhs :
      (fun x : ℝ ↦ (rD : ℂ) ^ (((1 : ℂ) - (x : ℂ)) / 2) *
        (2 * (Real.pi : ℂ) ^ (-((1 : ℂ) - (x : ℂ)) / 2) *
          Complex.Gamma (((1 : ℂ) - (x : ℂ)) / 2 + 1)) ^ m *
        L_quot ((1 : ℂ) - (x : ℂ))) =ᶠ[𝓝[>] (1 : ℝ)]
      fun x : ℝ ↦ ((1 : ℂ) - (x : ℂ)) ^ m * g (x : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
    have hz : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact (by exact_mod_cast (ne_of_lt hx.1) : (1 : ℂ) ≠ (x : ℂ))
    rw [← hg_symm x hx.1 hx.2]
    dsimp only [g]
    rw [← hz_gam_eq _ hz, mul_pow]
    ring
  have h2m_zero : (2 : ℂ) ^ m * L_quot 0 = 0 :=
    tendsto_nhds_unique (ht_lhs_aux.congr' hev_lhs) ht_rhs
  exact (mul_eq_zero.mp h2m_zero).resolve_left (pow_ne_zero m two_ne_zero)

/-! ### 2. Cyclotomic Galois-conjugate vanishing for integer sums -/

/-- If `θ : G → ℤ`, `ψ : G →* Multiplicative QZ` has exact order `2 ^ k`, and
`∑ g, qzToComplex ((ψ ^ a) g) · θ g = 0` for some odd `a`, then `∑ g, qzToComplex (ψ g) · θ g = 0`. -/
theorem eq_zero_of_exists_odd_pow_sum_eq_zero {G : Type*} [Group G] [Fintype G]
    (θ : G → ℤ) (ψ : G →* Multiplicative QZ) {k : ℕ}
    (hord : orderOf ψ = 2 ^ k)
    {a : ℕ} (ha : Odd a)
    (hzero : ∑ g : G, (qzToComplex ((ψ ^ a) g) : ℂ) * (θ g : ℂ) = 0) :
    ∑ g : G, (qzToComplex (ψ g) : ℂ) * (θ g : ℂ) = 0 := by
  set n : ℕ := 2 ^ k
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hpow_g (g : G) : (qzToComplex (ψ g) : ℂ) ^ n = 1 := by
    have h1 : (ψ ^ n) g = 1 := by rw [← hord, pow_orderOf_eq_one]; rfl
    have h2 : (ψ g) ^ n = 1 := by simpa [MonoidHom.pow_apply] using h1
    have h3 : qzToComplex ((ψ g) ^ n) = 1 := by rw [h2, map_one]
    rw [map_pow] at h3
    have h4 : (qzToComplex (ψ g) ^ n : ℂˣ).val = (1 : ℂˣ).val := congrArg Units.val h3
    simpa [Units.val_pow_eq_pow_val] using h4
  have hex_m (g : G) : ∃ m : ℕ, ζ ^ m = (qzToComplex (ψ g) : ℂ) := by
    obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (hpow_g g)
    exact ⟨m, hm⟩
  choose m hm using hex_m
  let P : ℚ[X] := ∑ g : G, Polynomial.C (θ g : ℚ) * Polynomial.X ^ (m g)
  have haeval_pow (r : ℕ) :
      Polynomial.aeval (ζ ^ r) P = ∑ g : G, (qzToComplex ((ψ ^ r) g) : ℂ) * (θ g : ℂ) := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast,
      Rat.cast_intCast]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← pow_mul, mul_comm r (m g), pow_mul, hm g]
    have hψr : (qzToComplex ((ψ ^ r) g) : ℂ) = (qzToComplex (ψ g) : ℂ) ^ r := by
      have : (ψ ^ r) g = (ψ g) ^ r := MonoidHom.pow_apply ψ r g
      rw [this, map_pow, Units.val_pow_eq_pow_val]
    rw [hψr, mul_comm]
  have hPa : Polynomial.aeval (ζ ^ a) P = 0 := (haeval_pow a).trans hzero
  have hcop : Nat.Coprime a n := by
    have h2 : Nat.Coprime a 2 := by
      rcases ha with ⟨t, rfl⟩
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
    exact h2.pow_right k
  have hζa : IsPrimitiveRoot (ζ ^ a) n := hζ.pow_of_coprime a hcop
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hn_pos
  have hmin_ζ : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hmin_ζa : minpoly ℚ (ζ ^ a) = Polynomial.cyclotomic n ℚ :=
    (hζa.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hdvd : minpoly ℚ ζ ∣ P := by
    rw [hmin_ζ, ← hmin_ζa]
    exact minpoly.dvd ℚ (ζ ^ a) hPa
  have hP0 : Polynomial.aeval ζ P = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  have h1 := haeval_pow 1
  rw [pow_one, pow_one] at h1
  exact h1.symm.trans hP0

/-! ### 3. Vanishing on `Gal(H_b / E⁺)` for all `c`-even characters `ψ` -/

section DyadicLayer

private local instance instEvenVanishingPrimeTwo : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

private lemma isTotallyReal_of_ringHom {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] [IsTotallyReal K₂] (f : K₁ →+* K₂) :
    IsTotallyReal K₁ := by
  let _ : Algebra K₁ K₂ := f.toAlgebra
  have : Algebra.IsAlgebraic K₁ K₂ := Algebra.IsAlgebraic.of_finite K₁ K₂
  refine ⟨fun v ↦ ?_⟩
  let φ : K₁ →+* ℂ := v.embedding
  let _ : Algebra K₁ ℂ := φ.toAlgebra
  let ψ : K₂ →ₐ[K₁] ℂ := IsAlgClosed.lift (R := K₁) (S := K₂) (M := ℂ)
  have hreal_pl : (InfinitePlace.mk ψ.toRingHom).IsReal :=
    NumberField.IsTotallyReal.isReal (InfinitePlace.mk ψ.toRingHom)
  have hreal_emb : NumberField.ComplexEmbedding.IsReal ψ.toRingHom :=
    (InfinitePlace.isReal_mk_iff).1 hreal_pl
  rw [NumberField.ComplexEmbedding.isReal_iff] at hreal_emb
  have hφ_real : NumberField.ComplexEmbedding.IsReal φ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext x
    have hcomp : ψ.toRingHom (f x) = φ x := ψ.commutes x
    calc ((starRingEnd ℂ).comp φ) x
        = starRingEnd ℂ (ψ.toRingHom (f x)) := congrArg (starRingEnd ℂ) hcomp.symm
      _ = ψ.toRingHom (f x) := DFunLike.congr_fun hreal_emb (f x)
      _ = φ x := hcomp
  exact (InfinitePlace.isReal_iff).2 hφ_real

private lemma isCyclic_of_injective_complexUnits {G : Type*} [Group G] [Finite G]
    (f : G →* ℂˣ) (hf : Function.Injective f) : IsCyclic G := by
  let _ : Fintype G := Fintype.ofFinite G
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hsub : (Finset.univ.filter fun g : G ↦ g ^ n = 1).image (fun g ↦ (f g : ℂ)) ⊆
      (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).roots.toFinset := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter] at hg
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ)),
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, ← Units.val_pow_eq_pow_val, ← map_pow, hg.2, map_one, Units.val_one,
      sub_self]
  calc (Finset.univ.filter fun g : G ↦ g ^ n = 1).card
      = ((Finset.univ.filter fun g : G ↦ g ^ n = 1).image (fun g ↦ (f g : ℂ))).card :=
        (Finset.card_image_of_injective _ (Units.val_injective.comp hf)).symm
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).natDegree := Polynomial.card_roots' _
    _ = n := Polynomial.natDegree_X_pow_sub_C (1 : ℂ)

private lemma isPGroup_two_layerPlusQuot (b : ℕ) :
    IsPGroup 2 (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup) := by
  let U := layerPlusSubgroup 2 E b
  have : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
  rw [IsPGroup.iff_card]
  have hdvd : Nat.card (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) ∣
      Nat.card ((ZMod (2 ^ b))ˣ × ℤˣ) := by
    have hcard_range : Nat.card (layerPlusEmb 2 E b).range =
        Nat.card (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      Nat.card_congr (Equiv.ofBijective _ ⟨(layerPlusEmb_injective (ℓ := 2) (E := E) b).codRestrict _,
        MonoidHom.rangeRestrict_surjective _⟩).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card _
  have hcard_int_units : Fintype.card ℤˣ = 2 := by decide
  have hprod : Nat.card ((ZMod (2 ^ b))ˣ × ℤˣ) = 2 ^ (if b = 0 then 1 else b) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_int_units]
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [ite_eq_right hb, ZMod.card_units_eq_totient]
      have htot : Nat.totient (2 ^ b) = 2 ^ (b - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hb)]
        simp
      rw [htot, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]
  rw [hprod] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  exact ⟨m, hm⟩

/-- **Trivial-character vanishing `∑ g : Q, θ (layerPlusEmb 2 E b g) = 0`:**
from `IsDirichletValue.remove_primes` at `S_bad` (which contains at least one dyadic prime
`v ∣ 2`, giving the Euler factor `1 - 1 = 0`). -/
theorem sum_theta_eq_zero
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) :
    let U := layerPlusSubgroup 2 E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
      (θ (layerPlusEmb 2 E b g) : ℂ)) = 0 := by
  intro U hFinQ hFintypeQ
  let F := maximalRealSubfield E
  let Q := Gal(New.Ω / F) ⧸ U.toSubgroup
  have hsum_z : ∑ g : Q, z (layerPlusEmb 2 E b g) = 0 := by
    have hlhs_dv : New.IsDirichletValue
        (fun I ↦ ∑ g : Q, New.OddPart.classCoeff 2 η b (layerPlusEmb 2 E b g) I)
        0 (∑ g : Q, z (layerPlusEmb 2 E b g)) :=
      New.IsDirichletValue.sum Finset.univ fun g _ ↦ hz (layerPlusEmb 2 E b g)
    let χ₀ : DedekindZetaZeroFree.RayClassCharacter F ⊤ :=
      { toFun := fun I ↦ if I = ⊥ then 0 else 1
        map_mul' := fun I J ↦ by
          by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ]
        map_top' := by simp [top_ne_bot]
        eq_zero_iff' := fun I ↦ by by_cases hI : I = ⊥ <;> simp [hI]
        map_span' := fun α hα _ _ ↦ by simp [Ideal.span_singleton_eq_bot.not.2 hα] }
    have hχ₀_prin : χ₀.IsPrincipal := fun I hI _ ↦ by simp [χ₀, hI]
    obtain ⟨L₀, hL₀_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F
      (m := ⊤) top_ne_bot χ₀
    have hζ_dv : New.IsDirichletValue (fun _ : Ideal (𝓞 F) ↦ (1 : ℂ)) 0 (L₀ 0 / (0 - 1)) := by
      refine ⟨fun s ↦ L₀ s / (s - 1), ?_, fun s hs ↦ ?_, rfl⟩
      · intro s hs
        exact ((hL₀_ent.1.differentiableAt).div
          (differentiableAt_id.sub_const 1) (sub_ne_zero.2 hs)).differentiableWithinAt
      · have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (by intro h; rw [h] at hs; norm_num at hs)
        have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower F (s := s) hs
        have hL₀_eq := hL₀_ent.2 s hs
        rw [ite_eq_left hχ₀_prin] at hL₀_eq
        have hsum_val : L₀ s / (s - 1) = ∑' I : Ideal (𝓞 F), χ₀ I * (I.absNorm : ℂ) ^ (-s) := by
          rw [hL₀_eq, mul_div_cancel_left₀ _ hs1]
        have h_eq_fn : ∀ I : Ideal (𝓞 F),
            DedekindZetaZeroFree.Odlyzko.idealInverseNormPower F s I =
              χ₀ I * (I.absNorm : ℂ) ^ (-s) := by
          intro I
          by_cases hI : I = ⊥
          · subst hI
            simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, χ₀]
          · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, χ₀, hI]
        have h1' : HasSum (fun I : Ideal (𝓞 F) ↦ χ₀ I * (I.absNorm : ℂ) ^ (-s)) (L₀ s / (s - 1)) := by
          rw [hsum_val]
          exact (h1.congr_fun fun I ↦ (h_eq_fn I).symm).summable.hasSum
        refine h1'.congr_fun fun I ↦ ?_
        by_cases hI : I = ⊥
        · subst hI
          have hs0 : -s ≠ 0 := by
            intro h0
            have hre := congrArg Complex.re (neg_eq_zero.mp h0)
            simp only [Complex.zero_re] at hre
            linarith
          simp [χ₀, Ideal.absNorm_bot, Complex.zero_cpow hs0]
        · simp [χ₀, hI]
    let T_bad : Finset (Ideal (𝓞 F)) := S_bad.image IsDedekindDomain.HeightOneSpectrum.asIdeal
    have hT_bad : ∀ P ∈ T_bad, P.IsPrime ∧ P ≠ ⊥ := by
      intro P hP
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
      exact ⟨v.isPrime, v.ne_bot⟩
    have hrem := New.IsDirichletValue.remove_primes T_bad hT_bad (fun _ _ _ ↦ by ring) hζ_dv
    have hprod_zero :
        (∏ P ∈ T_bad, (1 - (1 : ℂ) * (Ideal.absNorm P : ℂ) ^ (-(0 : ℂ)))) = 0 := by
      obtain ⟨v₂, hv₂⟩ := New.FinPlace.exists_natCast_mem F 2
      have hv₂_mem : v₂.asIdeal ∈ T_bad :=
        Finset.mem_image.2 ⟨v₂, (hS_bad v₂).2 (hη.1 v₂ hv₂), rfl⟩
      refine Finset.prod_eq_zero hv₂_mem ?_
      simp
    rw [hprod_zero, zero_mul] at hrem
    have hcoeff_eq : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
        (∑ g : Q, New.OddPart.classCoeff 2 η b (layerPlusEmb 2 E b g) I) =
          if ∃ P ∈ T_bad, P ∣ I then 0 else (1 : ℂ) := by
      intro I hI
      by_cases hbad : ∃ P ∈ T_bad, P ∣ I
      · rw [ite_eq_left hbad]
        obtain ⟨P, hP_mem, hP_dvd⟩ := hbad
        obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.1 hP_mem
        obtain ⟨J, rfl⟩ := dvd_iff_exists_eq_mul_left.1 hP_dvd
        have hηI : η (J * v.asIdeal) = 0 := by
          rw [map_mul, (hS_bad v).1 hv_mem, mul_zero]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        unfold New.OddPart.classCoeff
        rw [ite_eq_right]
        rintro ⟨h1, -⟩
        rw [hηI] at h1
        exact Units.ne_zero (layerPlusEmb 2 E b g).2 (by exact_mod_cast h1.symm)
      · rw [ite_eq_right hbad]
        have hηI : η I ≠ 0 := by
          intro h0
          apply hbad
          have hind : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → η J = 0 → ∃ P ∈ T_bad, P ∣ J := by
            intro J
            induction J using UniqueFactorizationMonoid.induction_on_prime with
            | h₁ => intro h; exact absurd rfl h
            | h₂ K hK =>
              intro _ hK0
              obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
              rw [map_one] at hK0; norm_num at hK0
            | h₃ K P hK hP ih =>
              intro _ hPK0
              have hP_ne : P ≠ ⊥ := hP.ne_zero
              have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne).1 hP
              rw [map_mul, mul_eq_zero] at hPK0
              rcases hPK0 with hP0 | hK0
              · let v : New.FinPlace F := ⟨P, hP_prime, hP_ne⟩
                exact ⟨P, Finset.mem_image.2 ⟨v, (hS_bad v).2 hP0, rfl⟩, dvd_mul_right P K⟩
              · obtain ⟨P', hP'_mem, hP'_dvd⟩ := ih hK hK0
                exact ⟨P', hP'_mem, dvd_mul_of_dvd_right hP'_dvd P⟩
          exact hind I hI h0
        have hprod_I : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → η J ≠ 0 →
            ∃ gJ : Q,
              (((layerPlusEmb 2 E b gJ).1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) =
                (Ideal.absNorm J : ZMod (2 ^ b)) ∧
              (((layerPlusEmb 2 E b gJ).2 : ℤˣ) : ℤ) = η J := by
          intro J hJ hηJ
          induction J using UniqueFactorizationMonoid.induction_on_prime with
          | h₁ => exact absurd rfl hJ
          | h₂ K hK =>
            obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
            exact ⟨1, by simp, by rw [map_one, map_one]; rfl⟩
          | h₃ K P hK hP ih =>
            have hP_ne : P ≠ ⊥ := hP.ne_zero
            have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne).1 hP
            have hηP : η P ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, zero_mul])
            have hηK : η K ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, mul_zero])
            obtain ⟨gK, hgK1, hgK2⟩ := ih hK hηK
            let v : New.FinPlace F := ⟨P, hP_prime, hP_ne⟩
            obtain ⟨-, hfrob_eq⟩ := layerPlusHom_frob_eq_of_relSymbol hη b (v := v) hηP
            obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F)
            obtain ⟨hp1, hp2⟩ := hfrob_eq φ hφ
            refine ⟨QuotientGroup.mk φ * gK, ?_, ?_⟩
            · rw [map_mul, Prod.fst_mul, Units.val_mul, layerPlusEmb_mk, hp1, hgK1, map_mul,
                Nat.cast_mul]
            · rw [map_mul, Prod.snd_mul, Units.val_mul, layerPlusEmb_mk, hp2, hgK2, map_mul]
        obtain ⟨gI, hgI1, hgI2⟩ := hprod_I I hI hηI
        rw [Finset.sum_eq_single gI]
        · unfold New.OddPart.classCoeff
          rw [ite_eq_left ⟨hgI2.symm, hgI1.symm⟩]
        · intro g _ hne
          unfold New.OddPart.classCoeff
          rw [ite_eq_right]
          rintro ⟨h2, h1⟩
          apply hne
          apply layerPlusEmb_injective b
          exact Prod.ext (Units.ext (by rw [← h1, hgI1])) (Units.ext (by rw [← h2, hgI2]))
        · intro hm; exact absurd (Finset.mem_univ gI) hm
    exact (hlhs_dv.congr hcoeff_eq).unique (by norm_num) hrem
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  obtain ⟨-, hfrob_𝔮⟩ := layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮
  obtain ⟨φ, hφ⟩ := 𝔮.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F)
  obtain ⟨hp1, hp2⟩ := hfrob_𝔮 φ hφ
  let g₀ : Q := QuotientGroup.mk φ
  have hg₀_emb : layerPlusEmb 2 E b g₀ = q₀ :=
    Prod.ext (Units.ext (hp1.trans hq₁.symm)) (Units.ext (hp2.trans hq₂.symm))
  have hshift : ∑ g : Q, z (layerPlusEmb 2 E b g * q₀⁻¹) = ∑ g : Q, z (layerPlusEmb 2 E b g) := by
    have heq : ∀ g : Q, layerPlusEmb 2 E b g * q₀⁻¹ = layerPlusEmb 2 E b (g * g₀⁻¹) := fun g ↦ by
      rw [map_mul, map_inv, hg₀_emb]
    simp_rw [heq]
    exact Fintype.sum_equiv (Equiv.mulRight g₀⁻¹) _ _ fun _ ↦ rfl
  simp_rw [hθ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hshift, hsum_z, mul_zero, sub_self]

/-- **Every `c`-even character reading of `θ` vanishes on the dyadic layer:**
for every character `ψ : Q →* Multiplicative QZ` with `ψ (layerPlusConj 2 E b) = 1`,
`∑ g : Q, qzToComplex (ψ g) · θ (layerPlusEmb 2 E b g) = 0`. -/
theorem sum_qzToComplex_mul_theta_eq_zero_of_even
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup) →*
      Multiplicative New.QZ)
    (heven : ψ (layerPlusConj 2 E b) = 1) :
    let U := layerPlusSubgroup 2 E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
      (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) = 0 := by
  intro U hFinQ hFintypeQ
  let F := maximalRealSubfield E
  let Q := Gal(New.Ω / F) ⧸ U.toSubgroup
  by_cases hψ1 : ψ = 1
  · subst hψ1
    simpa using sum_theta_eq_zero hη b S_bad hS_bad hq₁ hq₂ hz hθ
  have hpQ : IsPGroup 2 Q := isPGroup_two_layerPlusQuot (E := E) b
  have hord_dvd : orderOf ψ ∣ Nat.card Q := by
    have hpow : ψ ^ Nat.card Q = 1 :=
      MonoidHom.ext fun g ↦ by
        rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, Nat.card_eq_fintype_card,
          pow_card_eq_one, map_one]
    exact orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨nQ, hnQ⟩ := (IsPGroup.iff_card.1 hpQ)
  rw [hnQ] at hord_dvd
  obtain ⟨k, -, hk_ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord_dvd
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, pow_zero] at hk_ord
    exact hψ1 (orderOf_eq_one_iff.1 hk_ord)
  let K : Subgroup Q := ψ.ker
  let K' : Subgroup Q := (ψ ^ 2).ker
  have hKK' : K ≤ K' := fun g hg ↦ by
    change (ψ ^ 2) g = 1
    rw [MonoidHom.pow_apply, show ψ g = 1 from hg, one_pow]
  let U₂ := abelianSubgroup U K
  let U₁ := abelianSubgroup U K'
  let K₂ := abelianQuotSubfield U K
  let K₁ := abelianQuotSubfield U K'
  let _ : NumberField K₂ := numberField_abelianQuotSubfield U K
  let _ : NumberField K₁ := numberField_abelianQuotSubfield U K'
  let _ : EmbeddedNumberField K₂ := embeddedNumberField_abelianQuotSubfield U K
  let _ : EmbeddedNumberField K₁ := embeddedNumberField_abelianQuotSubfield U K'
  have hK₂_real : IsTotallyReal K₂ := by
    let H := New.OddPart.layerField 2 E b
    let fH : K₂ →ₐ[F] H := abelianQuotSubfieldToH U K
    have hfix_c (x : K₂) : fH x ∈ maximalRealSubfield H := by
      rw [New.mem_maximalRealSubfield_iff_star_eq, ← New.OddPart.twistAutLayerField_star b]
      apply Subtype.ext
      have hc_mem : New.Selmer.conjPlus E ∈ U₂.toSubgroup := by
        change QuotientGroup.mk (New.Selmer.conjPlus E) ∈ ψ.ker
        exact heven
      have hfix : (New.Selmer.conjPlus E) • x.1 = x.1 := x.2 ⟨New.Selmer.conjPlus E, hc_mem⟩
      change New.OddPart.twistAutΩ (E := E) (1 : Gal(New.Ω / E)) true (fH x).1 = (fH x).1
      rw [New.OddPart.twistAutΩ_apply_true]
      have hval : (fH x : New.Ω) = x.1 := algebraMap_abelianQuotSubfieldToH U K x
      rw [hval]
      exact hfix
    let fR : K₂ →+* maximalRealSubfield H :=
      { toFun := fun x ↦ ⟨fH x, hfix_c x⟩
        map_one' := Subtype.ext (map_one fH)
        map_mul' := fun x y ↦ Subtype.ext (map_mul fH x y)
        map_zero' := Subtype.ext (map_zero fH)
        map_add' := fun x y ↦ Subtype.ext (map_add fH x y) }
    exact isTotallyReal_of_ringHom fR
  have hK₁_real : IsTotallyReal K₁ := by
    let f12 : K₁ →+* K₂ :=
      { toFun := fun x ↦ ⟨x.1, fun σ ↦ x.2 ⟨σ.1, hKK' σ.2⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact isTotallyReal_of_ringHom f12
  have hdeg_lt : Module.finrank ℚ K₁ < Module.finrank ℚ K₂ := by
    have hcard_K₂ : Module.finrank F K₂ = Nat.card (Gal(New.Ω / F) ⧸ U₂.toSubgroup) := by
      rw [← (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F)) (L := K₂)
        (V := U₂.toSubgroup)).2, Subgroup.index_eq_card]
    have hcard_K₁ : Module.finrank F K₁ = Nat.card (Gal(New.Ω / F) ⧸ U₁.toSubgroup) := by
      rw [← (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F)) (L := K₁)
        (V := U₁.toSubgroup)).2, Subgroup.index_eq_card]
    have hfin_lt_F : Module.finrank F K₁ < Module.finrank F K₂ := by
      rw [hcard_K₁, hcard_K₂]
      have heq₂ : Nat.card (Gal(New.Ω / F) ⧸ U₂.toSubgroup) = Nat.card (Q ⧸ K) :=
        Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective (abelianSubgroupQuotMap U K)
          (abelianSubgroupQuotMap_surjective U K)).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (abelianSubgroupQuotMap_ker U K))).toEquiv
      have heq₁ : Nat.card (Gal(New.Ω / F) ⧸ U₁.toSubgroup) = Nat.card (Q ⧸ K') :=
        Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective (abelianSubgroupQuotMap U K')
          (abelianSubgroupQuotMap_surjective U K')).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (abelianSubgroupQuotMap_ker U K'))).toEquiv
      rw [heq₁, heq₂]
      have hK_strict : K < K' := by
        refine lt_of_le_of_ne hKK' fun hEq ↦ ?_
        have hne : ψ ^ (2 ^ (k - 1)) ≠ 1 := by
          intro h1
          have hd := orderOf_dvd_of_pow_eq_one h1
          rw [hk_ord] at hd
          have hle := Nat.le_of_dvd (pow_pos (by norm_num) _) hd
          have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨g, hg⟩ : ∃ g : Q, (ψ ^ (2 ^ (k - 1))) g ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hne (MonoidHom.ext hall)
        have hg_pow : (ψ (g ^ (2 ^ (k - 1)))) ^ 2 = 1 := by
          rw [map_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos,
            ← MonoidHom.pow_apply, ← hk_ord, pow_orderOf_eq_one]
          rfl
        have hmemK' : g ^ (2 ^ (k - 1)) ∈ K' := by
          change (ψ ^ 2) (g ^ (2 ^ (k - 1))) = 1
          rw [MonoidHom.pow_apply]
          exact hg_pow
        have hmemK : g ^ (2 ^ (k - 1)) ∈ K := hEq ▸ hmemK'
        change ψ (g ^ (2 ^ (k - 1))) = 1 at hmemK
        rw [map_pow, ← MonoidHom.pow_apply] at hmemK
        exact hg hmemK
      have hcard_lt : Nat.card K < Nat.card K' := by
        have hle := Nat.card_mono (Set.toFinite _) (show (K : Set Q) ⊆ (K' : Set Q) from hKK')
        refine lt_of_le_of_ne hle fun hEq ↦ hK_strict.ne (SetLike.coe_injective ?_)
        have hsub : (K : Set Q) ⊆ (K' : Set Q) := hKK'
        exact Set.eq_of_subset_of_ncard_le hsub
          (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hEq.ge) (Set.toFinite _)
      have hlag₂ := Subgroup.card_mul_index K
      have hlag₁ := Subgroup.card_mul_index K'
      have hpos : 0 < Nat.card (Q ⧸ K') := Nat.card_pos
      have hpos₂ : 0 < Nat.card (Q ⧸ K) := Nat.card_pos
      nlinarith [Subgroup.index_eq_card K, Subgroup.index_eq_card K']
    rw [← Module.finrank_mul_finrank ℚ F K₁, ← Module.finrank_mul_finrank ℚ F K₂]
    exact Nat.mul_lt_mul_of_pos_left hfin_lt_F Module.finrank_pos
  let G₂ := Gal(New.Ω / F) ⧸ U₂.toSubgroup
  let G₁ := Gal(New.Ω / F) ⧸ U₁.toSubgroup
  have : Finite G₂ := U₂.toSubgroup.quotient_finite_of_isOpen U₂.isOpen'
  have : Finite G₁ := U₁.toSubgroup.quotient_finite_of_isOpen U₁.isOpen'
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype (G₂ →* Multiplicative QZ) := Fintype.ofFinite _
  let _ : Fintype (G₁ →* Multiplicative QZ) := Fintype.ofFinite _
  let q₂₁ : G₂ →* G₁ := QuotientGroup.map U₂.toSubgroup U₁.toSubgroup (MonoidHom.id _)
    (fun g hg ↦ hKK' hg)
  have hq₂₁_surj : Function.Surjective q₂₁ := fun y ↦ by
    induction y using QuotientGroup.induction_on with
    | H g => exact ⟨QuotientGroup.mk g, rfl⟩
  let pull₂₁ : (G₁ →* Multiplicative QZ) → (G₂ →* Multiplicative QZ) := fun χ ↦ χ.comp q₂₁
  have hpull₂₁_inj : Function.Injective pull₂₁ := fun χ₁ χ₂ h ↦
    MonoidHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hq₂₁_surj y
      exact DFunLike.congr_fun h x
  let S_comp : Finset (G₂ →* Multiplicative QZ) :=
    (Finset.univ.filter (fun χ : G₂ →* Multiplicative QZ ↦ χ ≠ 1)) \
      (Finset.univ.filter (fun χ : G₁ →* Multiplicative QZ ↦ χ ≠ 1)).image pull₂₁
  let L_quot : ℂ → ℂ := fun s ↦ ∏ χ ∈ S_comp, QZChar.artinHeckeL (pullbackQZChar U₂ χ) s
  have hL_diff : DifferentiableOn ℂ L_quot {s : ℂ | -1 < s.re} := by
    have hdiff_all : Differentiable ℂ L_quot := by
      dsimp only [L_quot]
      induction S_comp using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert a s ha ih =>
        have heq : (fun z ↦ ∏ χ ∈ insert a s, QZChar.artinHeckeL (pullbackQZChar U₂ χ) z) =
            fun z ↦ QZChar.artinHeckeL (pullbackQZChar U₂ a) z *
              ∏ χ ∈ s, QZChar.artinHeckeL (pullbackQZChar U₂ χ) z :=
          funext fun z ↦ Finset.prod_insert ha
        rw [heq]
        exact (QZChar.differentiable_artinHeckeL _).mul ih
    exact hdiff_all.differentiableOn
  have hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K₂ s = NumberField.dedekindZeta K₁ s * L_quot s := by
    intro s hs
    have hζ₂ := dedekindZeta_eq_mul_prod_artinHeckeL (F := F) (H := K₂) U₂ s hs
    have hζ₁ := dedekindZeta_eq_mul_prod_artinHeckeL (F := F) (H := K₁) U₁ s hs
    have hsub : (Finset.univ.filter (fun χ : G₁ →* Multiplicative QZ ↦ χ ≠ 1)).image pull₂₁ ⊆
        Finset.univ.filter (fun χ : G₂ →* Multiplicative QZ ↦ χ ≠ 1) := by
      intro χ hχ
      obtain ⟨χ₁, hχ₁, rfl⟩ := Finset.mem_image.1 hχ
      rw [Finset.mem_filter] at hχ₁ ⊢
      refine ⟨Finset.mem_univ _, fun h0 ↦ hχ₁.2 ?_⟩
      exact hpull₂₁_inj (h0.trans (MonoidHom.ext fun _ ↦ rfl))
    have hprod_split := Finset.prod_sdiff hsub
      (f := fun χ : G₂ →* Multiplicative QZ ↦ QZChar.artinHeckeL (pullbackQZChar U₂ χ) s)
    have hprod_img :
        ∏ χ ∈ (Finset.univ.filter (fun χ : G₁ →* Multiplicative QZ ↦ χ ≠ 1)).image pull₂₁,
          QZChar.artinHeckeL (pullbackQZChar U₂ χ) s =
        ∏ χ₁ ∈ Finset.univ.filter (fun χ : G₁ →* Multiplicative QZ ↦ χ ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U₁ χ₁) s := by
      rw [Finset.prod_image (fun a _ b _ hab ↦ hpull₂₁_inj hab)]
      refine Finset.prod_congr rfl fun χ₁ _ ↦ ?_
      have hpb : pullbackQZChar U₂ (pull₂₁ χ₁) = pullbackQZChar U₁ χ₁ := by
        apply Subtype.ext; ext g; rfl
      rw [hpb]
    rw [hζ₂, hζ₁, mul_assoc]
    congr 1
    dsimp only [L_quot, S_comp]
    rw [← hprod_img, mul_comm]
    exact hprod_split.symm
  have hL0 : L_quot 0 = 0 :=
    totallyReal_entireQuotient_zero_eq_zero K₁ K₂ hdeg_lt hL_diff hL_eq
  obtain ⟨χ₀, hχ₀_mem, hχ₀_zero⟩ := Finset.prod_eq_zero_iff.1 hL0
  let ψ_bar : G₂ →* Multiplicative QZ :=
    QuotientGroup.lift U₂.toSubgroup (ψ.comp (QuotientGroup.mk' U.toSubgroup)) (fun _ hg ↦ hg)
  have hψ_bar_inj : Function.Injective ψ_bar := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      exact hx
  have hG₂_cyc : IsCyclic G₂ :=
    isCyclic_of_injective_complexUnits (qzToComplex.comp ψ_bar)
      (qzToComplex_injective.comp hψ_bar_inj)
  have hgen_χ₀ : ∃ a : ℕ, χ₀ = ψ_bar ^ a := by
    let _ : CommGroup G₂ := { (inferInstance : Group G₂) with mul_comm := IsMulCommutative.is_comm.1 }
    have hcard_hom : Nat.card (G₂ →* Multiplicative QZ) = Nat.card G₂ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact card_hom_mulQZ G₂
    have hord_bar : orderOf ψ_bar = Nat.card G₂ := by
      obtain ⟨g₀, hg₀⟩ := hG₂_cyc.exists_generator
      have h1 : orderOf g₀ = Nat.card G₂ := orderOf_eq_card_of_forall_mem_zpowers hg₀
      have h2 : orderOf (ψ_bar g₀) = orderOf g₀ := orderOf_injective ψ_bar hψ_bar_inj g₀
      refine dvd_antisymm ?_ ?_
      · refine orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun x ↦ ?_)
        rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, Nat.card_eq_fintype_card,
          pow_card_eq_one, map_one]
      · rw [← h1, ← h2]
        refine orderOf_dvd_of_pow_eq_one ?_
        have hpow1 : (ψ_bar ^ orderOf ψ_bar) g₀ = 1 := by rw [pow_orderOf_eq_one]; rfl
        rwa [MonoidHom.pow_apply] at hpow1
    have hsurj_zpow : ∀ χ : G₂ →* Multiplicative QZ, χ ∈ Subgroup.zpowers ψ_bar := by
      have htop : Subgroup.zpowers ψ_bar = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hord_bar, hcard_hom])
      intro χ; rw [htop]; trivial
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hsurj_zpow χ₀)
    have hpos : 0 < orderOf ψ_bar := by rw [hord_bar]; exact Nat.card_pos
    refine ⟨(m % (orderOf ψ_bar : ℤ)).toNat, ?_⟩
    rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega)),
      zpow_mod_orderOf]
  obtain ⟨a, ha_eq⟩ := hgen_χ₀
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra hev
    have ha_even : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, rfl⟩ := ha_even
    have hker_sub : q₂₁.ker ≤ χ₀.ker := by
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H g =>
        have hg' : (ψ ^ 2) (QuotientGroup.mk g) = 1 := by
          have h1 : QuotientGroup.mk (s := U₁.toSubgroup) g = 1 := hx
          exact (QuotientGroup.eq_one_iff g).1 h1
        change χ₀ (QuotientGroup.mk g) = 1
        rw [ha_eq, pow_mul, MonoidHom.pow_apply, MonoidHom.pow_apply]
        have : ψ_bar (QuotientGroup.mk g) ^ 2 = 1 := hg'
        rw [this, one_pow]
    let χ₁ : G₁ →* Multiplicative QZ :=
      QuotientGroup.lift q₂₁.ker χ₀ hker_sub |>.comp
        (QuotientGroup.quotientKerEquivOfSurjective q₂₁ hq₂₁_surj).symm.toMonoidHom
    have hχ₁_pull : pull₂₁ χ₁ = χ₀ := by
      ext x
      change χ₁ (q₂₁ x) = χ₀ x
      dsimp only [χ₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hsym : (QuotientGroup.quotientKerEquivOfSurjective q₂₁ hq₂₁_surj).symm (q₂₁ x) =
          QuotientGroup.mk (s := q₂₁.ker) x := by
        have hq : (QuotientGroup.quotientKerEquivOfSurjective q₂₁ hq₂₁_surj)
            (QuotientGroup.mk (s := q₂₁.ker) x) = q₂₁ x := rfl
        rw [← hq]
        exact (QuotientGroup.quotientKerEquivOfSurjective q₂₁ hq₂₁_surj).symm_apply_apply _
      rw [hsym, QuotientGroup.lift_mk]
    have hχ₀_ne1 : χ₀ ≠ 1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hχ₀_mem).1).2
    have hχ₁_ne1 : χ₁ ≠ 1 := fun h1 ↦ hχ₀_ne1 (by rw [← hχ₁_pull, h1]; ext; rfl)
    exact (Finset.mem_sdiff.1 hχ₀_mem).2
      (Finset.mem_image.2 ⟨χ₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ₁_ne1⟩, hχ₁_pull⟩)
  have hpb_eq : pullbackQZChar U₂ χ₀ = pullbackQZChar U (ψ ^ a) := by
    apply Subtype.ext; ext g
    change Multiplicative.toAdd (χ₀ (QuotientGroup.mk g)) =
      Multiplicative.toAdd ((ψ ^ a) (QuotientGroup.mk g))
    rw [ha_eq, MonoidHom.pow_apply, MonoidHom.pow_apply]
    rfl
  have hψa_ne1 : ψ ^ a ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hk_ord] at hd
    have h2 : 2 ∣ a := (dvd_pow_self 2 (by omega : k ≠ 0)).trans hd
    rcases ha_odd with ⟨t, rfl⟩
    omega
  have hsum_a : ∑ g : Q, (qzToComplex ((ψ ^ a) g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ) = 0 := by
    rw [sum_qzToComplex_mul_theta_eq hη b S_bad hS_bad hq₁ hq₂ hz hθ (ψ ^ a) hψa_ne1,
      ← hpb_eq, hχ₀_zero, mul_zero]
  exact eq_zero_of_exists_odd_pow_sum_eq_zero
    (fun g : Q ↦ θ (layerPlusEmb 2 E b g)) ψ hk_ord ha_odd hsum_a

/-! ### 4. Fourier inversion: `θ(p) + θ(p · c) = 0` and `2 ∣ θ(p) - θ(p · c)` -/

/-- **Unconditional `c`-even vanishing of dyadic smoothed Stickelberger coefficients:**
for every dyadic layer `b`, `IsRelSymbol 2 E η`, smoothing `𝔮` (`q₀`), and every `g : Q`:
`θ (layerPlusEmb 2 E b g) + θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b)) = 0`. -/
theorem smoothed_add_conj_eq_zero
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (g : Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup) :
    θ (layerPlusEmb 2 E b g) + θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b)) = 0 := by
  let U := layerPlusSubgroup 2 E b
  let Q := Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup
  let c := layerPlusConj 2 E b
  have : Finite Q := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := IsMulCommutative.is_comm.1 }
  let _ : Fintype (Q →* Multiplicative QZ) := Fintype.ofFinite _
  have hc2 : c * c = 1 := layerPlusConj_mul_self (ℓ := 2) (E := E) b
  suffices hC : ((θ (layerPlusEmb 2 E b g) + θ (layerPlusEmb 2 E b (g * c)) : ℤ) : ℂ) = 0 by
    exact_mod_cast hC
  let f : Q → ℂ := fun h ↦ (θ (layerPlusEmb 2 E b h) : ℂ) + (θ (layerPlusEmb 2 E b (h * c)) : ℂ)
  have hhat (ψ : Q →* Multiplicative QZ) :
      ∑ h : Q, (qzToComplex (ψ h) : ℂ) * f h = 0 := by
    have hsplit : ∑ h : Q, (qzToComplex (ψ h) : ℂ) * f h =
        (1 + (qzToComplex (ψ c) : ℂ)) *
          ∑ h : Q, (qzToComplex (ψ h) : ℂ) * (θ (layerPlusEmb 2 E b h) : ℂ) := by
      simp only [f, mul_add, Finset.sum_add_distrib, add_mul, one_mul]
      congr 1
      have hshift : ∑ h : Q, (qzToComplex (ψ h) : ℂ) * (θ (layerPlusEmb 2 E b (h * c)) : ℂ) =
          ∑ h : Q, (qzToComplex (ψ (h * c)) : ℂ) * (θ (layerPlusEmb 2 E b h) : ℂ) := by
        refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun h ↦ ?_
        simp [mul_assoc, hc2]
      rw [hshift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_mul, map_mul, Units.val_mul]
      ring
    rw [hsplit]
    by_cases hev : ψ c = 1
    · rw [sum_qzToComplex_mul_theta_eq_zero_of_even hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hev,
        mul_zero]
    · have hsq : (qzToComplex (ψ c) : ℂ) ^ 2 = 1 := by
        have : (ψ c) ^ 2 = 1 := by rw [sq, ← map_mul, hc2, map_one]
        have h1 : qzToComplex ((ψ c) ^ 2) = 1 := by rw [this, map_one]
        rw [map_pow] at h1
        have h2 : (qzToComplex (ψ c) ^ 2 : ℂˣ).val = (1 : ℂˣ).val := congrArg Units.val h1
        simpa [Units.val_pow_eq_pow_val] using h2
      have hne1 : (qzToComplex (ψ c) : ℂ) ≠ 1 := fun h1 ↦
        hev (qzToComplex_injective (Units.ext (h1.trans (by simp))))
      have hneg1 : (qzToComplex (ψ c) : ℂ) = -1 := (sq_eq_one_iff.1 hsq).resolve_left hne1
      rw [hneg1, add_neg_cancel, zero_mul]
  have horth (x : Q) :
      ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ x) : ℂ) =
        if x = 1 then (Fintype.card Q : ℂ) else 0 := by
    by_cases hx : x = 1
    · subst hx
      simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ↓reduceIte]
      exact_mod_cast card_hom_mulQZ Q
    · rw [ite_eq_right hx]
      have hex : ∃ ψ₀ : Q →* Multiplicative QZ, ψ₀ x ≠ 1 := by
        let Hx : Subgroup Q := Subgroup.zpowers x
        let d : ℕ := orderOf x
        have hd_pos : 0 < d := orderOf_pos x
        have hd_gt : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.2
          ⟨hd_pos.ne', mt orderOf_eq_one_iff.1 hx⟩
        let φZ : Multiplicative ℤ →* Hx :=
          { toFun := fun n ↦ ⟨x ^ Multiplicative.toAdd n, Subgroup.mem_zpowers_iff.2 ⟨_, rfl⟩⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun m n ↦ Subtype.ext (by simp [zpow_add]) }
        have hφZ_surj : Function.Surjective φZ := fun y ↦ by
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 y.2
          exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
        let ψZ : Multiplicative ℤ →* Multiplicative QZ :=
          { toFun := fun n ↦ Multiplicative.ofAdd
              (QuotientAddGroup.mk (((Multiplicative.toAdd n : ℤ) : ℚ) / (d : ℚ)))
            map_one' := by
              change Multiplicative.ofAdd (QuotientAddGroup.mk (((0 : ℤ) : ℚ) / (d : ℚ))) =
                Multiplicative.ofAdd 0
              simp
            map_mul' := fun m n ↦ by
              change Multiplicative.ofAdd (QuotientAddGroup.mk
                ((((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℚ)) / (d : ℚ))) = _
              rw [Int.cast_add, add_div, QuotientAddGroup.mk_add]
              rfl }
        have hker : φZ.ker ≤ ψZ.ker := by
          intro n hn
          have hpow : x ^ Multiplicative.toAdd n = 1 := congrArg Subtype.val hn
          have hdvd : (d : ℤ) ∣ Multiplicative.toAdd n := orderOf_dvd_iff_zpow_eq_one.2 hpow
          obtain ⟨t, ht⟩ := hdvd
          change Multiplicative.ofAdd (QuotientAddGroup.mk
            (((Multiplicative.toAdd n : ℤ) : ℚ) / (d : ℚ))) = Multiplicative.ofAdd 0
          congr 1
          have hq : ((Multiplicative.toAdd n : ℤ) : ℚ) / (d : ℚ) = (t : ℚ) := by
            rw [ht, Int.cast_mul, Int.cast_natCast,
              mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hd_pos.ne')]
          rw [hq, QuotientAddGroup.eq_zero_iff]
          exact ⟨t, by simp [zsmul_eq_mul]⟩
        let χx : Hx →* Multiplicative QZ :=
          (QuotientGroup.lift φZ.ker ψZ hker).comp
            (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm.toMonoidHom
        have hχx_val : χx ⟨x, Subgroup.mem_zpowers x⟩ =
            Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / (d : ℚ))) := by
          have h1 : φZ (Multiplicative.ofAdd (1 : ℤ)) = ⟨x, Subgroup.mem_zpowers x⟩ :=
            Subtype.ext (by simp [φZ])
          rw [← h1]
          change (QuotientGroup.lift φZ.ker ψZ hker)
            ((QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm
              (φZ (Multiplicative.ofAdd (1 : ℤ)))) = _
          have hsym : (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm
              (φZ (Multiplicative.ofAdd (1 : ℤ))) =
              QuotientGroup.mk (s := φZ.ker) (Multiplicative.ofAdd (1 : ℤ)) := by
            have hq : (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj)
                (QuotientGroup.mk (s := φZ.ker) (Multiplicative.ofAdd (1 : ℤ))) =
                φZ (Multiplicative.ofAdd (1 : ℤ)) := rfl
            rw [← hq]
            exact (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm_apply_apply _
          rw [hsym, QuotientGroup.lift_mk]
          change Multiplicative.ofAdd (QuotientAddGroup.mk (((1 : ℤ) : ℚ) / (d : ℚ))) = _
          simp
        obtain ⟨ψ₀, hψ₀⟩ := restrict_hom_mulQZ_surjective Hx χx
        refine ⟨ψ₀, fun h1 ↦ ?_⟩
        have hres : χx ⟨x, Subgroup.mem_zpowers x⟩ = 1 := by
          have h := DFunLike.congr_fun hψ₀ ⟨x, Subgroup.mem_zpowers x⟩
          exact h.symm.trans h1
        rw [hχx_val] at hres
        have h0 : (QuotientAddGroup.mk ((1 : ℚ) / (d : ℚ)) : QZ) = 0 :=
          congrArg Multiplicative.toAdd hres
        rw [QuotientAddGroup.eq_zero_iff] at h0
        obtain ⟨t, ht⟩ := h0
        simp only [zsmul_eq_mul, mul_one] at ht
        have htd : (t : ℚ) * (d : ℚ) = 1 := by
          rw [ht, one_div_mul_cancel (Nat.cast_ne_zero.2 hd_pos.ne')]
        have htdZ : t * (d : ℤ) = 1 := by exact_mod_cast htd
        have hd1 : (d : ℤ) ∣ 1 := ⟨t, by linarith⟩
        have hd_eq1 : d = 1 := Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 hd1)
        omega
      obtain ⟨ψ₀, hψ₀⟩ := hex
      have hne1 : (qzToComplex (ψ₀ x) : ℂ) ≠ 1 := fun h1 ↦
        hψ₀ (qzToComplex_injective (Units.ext (h1.trans (by simp))))
      have hmul : (qzToComplex (ψ₀ x) : ℂ) * ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ x) : ℂ) =
          ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ x) : ℂ) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft ψ₀) _ _ fun ψ ↦ ?_
        simp [MonoidHom.mul_apply, map_mul]
      have h0 : ((qzToComplex (ψ₀ x) : ℂ) - 1) *
          ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ x) : ℂ) = 0 := by
        linear_combination hmul
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne1)
  have hinv : (Fintype.card Q : ℂ) * f g =
      ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ g⁻¹) : ℂ) *
        ∑ h : Q, (qzToComplex (ψ h) : ℂ) * f h := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (h : Q) :
        ∑ ψ : Q →* Multiplicative QZ, (qzToComplex (ψ g⁻¹) : ℂ) * ((qzToComplex (ψ h) : ℂ) * f h) =
          (if g⁻¹ * h = 1 then (Fintype.card Q : ℂ) else 0) * f h := by
      rw [← horth (g⁻¹ * h), Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [map_mul, map_mul, Units.val_mul, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hne
      have : g⁻¹ * h ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.1 h1).symm
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ g) hm
  have hcard_ne : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp_rw [hhat, mul_zero, Finset.sum_const_zero] at hinv
  have hfg : f g = 0 := (mul_eq_zero.1 hinv).resolve_left hcard_ne
  simpa [f] using hfg

/-- Equivalent sign form: `θ (layerPlusEmb 2 E b (g * c)) = -θ (layerPlusEmb 2 E b g)`. -/
theorem smoothed_conj_eq_neg
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (g : Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup) :
    θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b)) = -θ (layerPlusEmb 2 E b g) :=
  eq_neg_of_add_eq_zero_right (smoothed_add_conj_eq_zero hη b S_bad hS_bad hq₁ hq₂ hz hθ g)

/-- **Unconditional divisibility by `2` of the minus-part coefficient `θ(g) - θ(g · c)`:**
`θ(g) - θ(g · c) = 2 · θ(g)`, hence `(2 : ℤ) ∣ θ(g) - θ(g · c)` for every `g : Q`. -/
theorem two_dvd_smoothed_sub_conj
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (g : Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup) :
    (2 : ℤ) ∣ θ (layerPlusEmb 2 E b g) - θ (layerPlusEmb 2 E b (g * layerPlusConj 2 E b)) := by
  refine ⟨θ (layerPlusEmb 2 E b g), ?_⟩
  rw [smoothed_conj_eq_neg hη b S_bad hS_bad hq₁ hq₂ hz hθ g]
  ring

end DyadicLayer

end New.OddPart.DyadicEvenVanishing
