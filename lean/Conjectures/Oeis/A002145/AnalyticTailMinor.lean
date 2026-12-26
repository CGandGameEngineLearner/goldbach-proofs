import Mathlib
import Conjectures.Oeis.A002145.AnalyticTail

/- Main assembly of the mod-4 ternary Goldbach analytic circle method for all
   N >= 10^18 with N % 4 = 3: zeta Poisson error, paired primitive character
   inversion, mod-4 energy bound, minor-arc L^3 bound, major-arc main term,
   non-prime triple removal, and tail_mod4_from_1e18. Apache License 2.0. -/

noncomputable section
open Real Complex MeasureTheory Finset Filter ArithmeticFunction TernaryGoldbach GoldbachEnergy GoldbachSingular
open scoped ArithmeticFunction Topology Interval ArithmeticFunction.Moebius

namespace A002145Analytic

open A002145Poisson A002145PoissonData TernaryGoldbach.Explicit

private theorem norm_twistRate_eq (δ : ℝ) : ‖twistRate δ‖ = twistSz |δ| := by
  unfold twistSz
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp only [twistRate, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.sub_im, Complex.one_im,
    Complex.mul_im, zero_mul, add_zero, zero_sub, mul_neg, neg_mul, neg_neg]
  congr 1
  rw [mul_pow, mul_pow, sq_abs]; ring

private theorem gapAngle_pos' (δ : ℝ) : 0 < gapAngle (twistRate δ) :=
  (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (twist_norm_bounds δ).1)).trans_le (inverse_norm_le_gap δ)

private theorem analyticAt_zeta' {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ riemannZeta w :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (by filter_upwards [isOpen_ne.mem_nhds hw] with z hz using differentiableAt_riemannZeta hz)

private theorem zetaF_ord_ne_top (u : ℂ) : analyticOrderAt zetaF u ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF Set.univ)
    isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ u)
    (by rw [(differentiable_zetaF.analyticAt 2).analyticOrderAt_eq_zero.mpr (zetaF_ne_zero_right (by norm_num))]; simp)

/-! ### 1. Zeta Poisson-Fubini Error & Monotonicity of `extraBudget` -/

theorem zeta_poisson_error (rh : RiemannHypothesis)
    {N β angs angf angsh angfh C_s C_f B : ℝ} (hn : 1 ≤ N)
    (hCs0 : 0 < C_s) (hCf0 : 0 < C_f)
    (hCs : C_s ≤ poisCLo angsh) (hCf : C_f ≤ poisCLo angfh)
    (hs_eq : angs = slowAng |N * β|) (hf_eq : angf = fastAng |N * β|)
    (hsa : angs ≤ angsh) (hfa : angf ≤ angfh)
    (hB : (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * β|)) *
      ((((2 / angs) * (0.66 + (1 / 2) * Real.log ((1 / angs + 4) / (2 * π))) + π) / C_s +
        ((2 / angf) * (0.66 + (1 / 2) * Real.log ((1 / angf + 4) / (2 * π))) + π) / C_f) / 2) ≤ B) :
    ‖Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp N n : ℂ)) β - principalWave N 1 β‖ ≤
      Real.sqrt N * B + extraBudget 1 N (N * β) := by
  subst hs_eq; subst hf_eq
  let δ := N * β
  let z := twistRate δ
  have hzne : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z, twistRate] at this
  have harg_z : |z.arg| = Real.arctan (2 * π * |δ|) := by
    have hre : 0 < z.re := by simp [z, twistRate]
    have hlt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have htan : Real.tan z.arg = z.im / z.re := Complex.tan_arg z
    have harg_eq : z.arg = Real.arctan (z.im / z.re) := by
      rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
    rw [harg_eq]
    have him : z.im / z.re = -(2 * π * δ) := by simp [z, twistRate]
    rw [him, Real.arctan_neg, abs_neg]
    rcases le_or_gt 0 δ with hδ | hδ
    · rw [abs_of_nonneg hδ, abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
    · rw [abs_of_neg hδ, show 2 * π * -δ = -(2 * π * δ) by ring, Real.arctan_neg,
        abs_of_neg (Real.arctan_lt_zero.mpr (by nlinarith [Real.pi_pos]))]
  have hz_sz : ‖z‖ = twistSz |δ| := norm_twistRate_eq δ
  have hpair_sym : ∀ t : ℝ,
      Real.exp (-(π * |t| / 2) + z.arg * t) + Real.exp (-(π * |t| / 2) - z.arg * t) =
      Real.exp (-slowAng |δ| * |t|) + Real.exp (-fastAng |δ| * |t|) := by
    intro t
    have hprod : |z.arg * t| = |z.arg| * |t| := abs_mul _ _
    rcases le_or_gt 0 (z.arg * t) with h | h
    · rw [abs_of_nonneg h] at hprod
      rw [show -(π * |t| / 2) + z.arg * t = -slowAng |δ| * |t| by unfold slowAng; rw [← harg_z]; linarith,
          show -(π * |t| / 2) - z.arg * t = -fastAng |δ| * |t| by unfold fastAng; rw [← harg_z]; linarith]
    · rw [abs_of_neg h] at hprod
      rw [show -(π * |t| / 2) + z.arg * t = -fastAng |δ| * |t| by unfold fastAng; rw [← harg_z]; linarith,
          show -(π * |t| / 2) - z.arg * t = -slowAng |δ| * |t| by unfold slowAng; rw [← harg_z]; linarith, add_comm]
  have hsum_z : ∀ (S : Finset ℂ) (T : ℝ) (ang angHi C : ℝ),
      S ⊆ zerosRectD zetaF T → (∀ u ∈ S, u.re = 1 / 2) →
      0 < ang → ang ≤ angHi → 0 < C → C ≤ poisCLo angHi →
      ∑ u ∈ S, (multRectD zetaF T u : ℝ) * Real.exp (-ang * |u.im|) ≤
        ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C := by
    intro S T ang angHi C hS hre ha hle hC0 hC
    obtain ⟨a, _, _, hnc, hs, hsum⟩ := poisson_exp_sum_zeta rh ha hle hC0 hC
    have hmem_crit : ∀ u ∈ S, u ∈ LixiangAnalyticNumberTheory.RiemannZeta.CriticalStripZeros ∧
        multRectD zetaF T u = analyticOrderNatAt riemannZeta u := by
      intro u hu
      have hru := hre u hu
      have hne1 : u ≠ 1 := fun h => by rw [h] at hru; norm_num at hru
      have hzu : zetaF u = 0 := eq_zero_of_mem_zerosIn differentiable_zetaF (mem_filter.mp (hS hu)).1
      have hrz : riemannZeta u = 0 := by
        rw [zetaF_of_ne hne1] at hzu
        exact (mul_eq_zero.mp hzu).resolve_left (sub_ne_zero.mpr hne1)
      refine ⟨⟨hrz, by linarith, by linarith⟩, ?_⟩
      have hposRT : 0 < RT T := by
        by_contra hle; push_neg at hle
        have := (mem_zerosIn (mem_filter.mp (hS hu)).1).1; linarith [norm_nonneg (u - 2)]
      have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) :=
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [(mem_zerosIn (mem_filter.mp (hS hu)).1).1])
      have h1 : multRectD zetaF T u = analyticOrderNatAt zetaF u := by
        rw [multRectD, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF (Metric.closedBall 2 (RT T))) huB]
        cases hk : analyticOrderAt zetaF u <;> simp [analyticOrderNatAt, hk]
      rw [h1]
      have hev : zetaF =ᶠ[𝓝 u] fun w => (w - 1) * riemannZeta w := by
        filter_upwards [(isOpen_ne.mem_nhds hne1)] with w hw using zetaF_of_ne hw
      have hlin : AnalyticAt ℂ (fun w : ℂ => w - 1) u := analyticAt_id.sub analyticAt_const
      have hzan : AnalyticAt ℂ riemannZeta u := analyticAt_zeta' hne1
      have hord_eq : analyticOrderAt zetaF u = analyticOrderAt ((fun w : ℂ => w - 1) * riemannZeta) u :=
        analyticOrderAt_congr hev
      have hnat_eq : analyticOrderNatAt zetaF u = analyticOrderNatAt ((fun w : ℂ => w - 1) * riemannZeta) u := by
        unfold analyticOrderNatAt; rw [hord_eq]
      have hlin_nt : analyticOrderAt (fun w : ℂ => w - 1) u ≠ ⊤ := by
        rw [hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne1)]; simp
      have hzan_nt : analyticOrderAt riemannZeta u ≠ ⊤ := by
        have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
        have hanZ : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
          fun w hw => analyticAt_zeta' (by simpa using hw)
        have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
          (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
        exact hanZ.analyticOrderAt_ne_top_of_isPreconnected (x := (2 : ℂ)) (y := u) hconn
          (by rw [Set.mem_compl_iff, Set.mem_singleton_iff]; norm_num)
          (by simpa using hne1)
          (by rw [(analyticAt_zeta' (by norm_num : (2 : ℂ) ≠ 1)).analyticOrderAt_eq_zero.mpr h2]; simp)
      have hz_lin : analyticOrderNatAt (fun w : ℂ => w - 1) u = 0 := by
        unfold analyticOrderNatAt; rw [hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne1)]; simp
      rw [hnat_eq, analyticOrderNatAt_mul hlin hzan hlin_nt hzan_nt, hz_lin, zero_add]
    classical
    have hfin : ∀ u ∈ S, Set.Finite {n : ℕ | a n = u} := fun u hu =>
      Set.finite_of_ncard_pos (by
        rw [hnc u (hmem_crit u hu).1, ← (hmem_crit u hu).2]
        have hmem := mem_zerosIn (mem_filter.mp (hS hu)).1
        have hposRT : 0 < RT T := by
          by_contra hle; push_neg at hle; linarith [hmem.1, norm_nonneg (u - 2)]
        have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hmem.1])
        have hnn : 0 ≤ divB zetaF 2 (RT T) u := by
          rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
            (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF (Metric.closedBall 2 (RT T))) huB]
          cases hk : analyticOrderAt zetaF u <;> simp
        unfold multRectD; have hne := hmem.2; omega)
    let F : ℂ → Finset ℕ := fun u => if h : u ∈ S then (hfin u h).toFinset else ∅
    have hdisj : (S : Set ℂ).PairwiseDisjoint F := by
      intro u hu v hv huv; change Disjoint (F u) (F v); rw [Finset.disjoint_left]; intro n hnu hnv
      have h1 : a n = u := by
        rw [show F u = (hfin u hu).toFinset from dif_pos hu, Set.Finite.mem_toFinset] at hnu
        exact hnu
      have h2 : a n = v := by
        rw [show F v = (hfin v hv).toFinset from dif_pos hv, Set.Finite.mem_toFinset] at hnv
        exact hnv
      exact huv (h1.symm.trans h2)
    calc _ = ∑ u ∈ S, ∑ n ∈ F u, Real.exp (-ang * |(a n).im|) := sum_congr rfl fun u hu => by
          have hcard : (F u).card = multRectD zetaF T u := by
            simp only [F, hu, ↓reduceDIte]
            rw [← Set.ncard_eq_toFinset_card {n | a n = u} (hfin u hu), hnc u (hmem_crit u hu).1, ← (hmem_crit u hu).2]
          have hsum_eq : ∑ n ∈ F u, Real.exp (-ang * |(a n).im|) = ∑ _n ∈ F u, Real.exp (-ang * |u.im|) :=
            sum_congr rfl fun n hn => by
              have h1 : a n = u := by
                rw [show F u = (hfin u hu).toFinset from dif_pos hu, Set.Finite.mem_toFinset] at hn
                exact hn
              rw [h1]
          rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ n ∈ S.biUnion F, Real.exp (-ang * |(a n).im|) := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := (hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)).trans hsum
  obtain ⟨T, hTmem, hl⟩ := cancelled_zeta_formula hn β
  have hrect_bd : ∀ k : ℕ,
      ‖∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖ ≤
      Real.sqrt N * B +
      (Real.log (BP 1 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log z‖ +
      (3.0 * Real.log (max 1 (1 : ℕ) : ℝ) + 16.0) := by
    intro k
    let Z := zerosRectD zetaF (T k)
    let O := Z.filter fun u => u = 0
    let S := Z.filter fun u => u ≠ 0
    have hreS : ∀ u ∈ S, u.re = 1 / 2 := fun u hu =>
      (zeta_critical_or_zero rh (mem_filter.mp hu).1).resolve_left (mem_filter.mp hu).2
    have hO : ∑ u ∈ O, (multRectD zetaF (T k) u : ℝ) * ‖Complex.log (N : ℂ) - Complex.log z‖ ≤
        (Real.log (BP 1 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log z‖ := by
      have hc0 := zeta_count (T k) O (filter_subset _ _) 0 (r := 2) (by norm_num) (by norm_num)
        (fun s hs => by rw [(mem_filter.mp hs).2]; norm_num)
      rw [← sum_mul, show (5 : ℝ) = 10 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right hc0 (norm_nonneg _)
    have hs := hsum_z S (T k) (slowAng |δ|) angsh C_s (filter_subset _ _) hreS (slowAng_pos |δ|) hsa hCs0 hCs
    have hf := hsum_z S (T k) (fastAng |δ|) angfh C_f (filter_subset _ _) hreS (fastAng_pos (abs_nonneg δ)) hfa hCf0 hCf
    obtain ⟨ang0, hle0, hC0, hmaj0⟩ := major_pair_bound_zero (q := 1) (by decide)
    have hs1 := hsum_z S (T k) (π / 2) ang0 (163 / 250) (filter_subset _ _) hreS (by positivity) hle0 (by norm_num) hC0
    have hS_pair : ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u * z ^ (-u)‖ ≤ B := by
      have hGconj : ∀ u : ℂ, ‖Complex.Gamma u * z ^ (-u)‖ ≤
          (Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|)) *
          ((Real.exp (-slowAng |δ| * |u.im|) + Real.exp (-fastAng |δ| * |u.im|)) / 2) → True := fun _ _ => trivial
      have hpt : ∀ u ∈ S, ‖Complex.Gamma u * z ^ (-u)‖ ≤
          (Real.sqrt (2 * π) / Real.sqrt ‖z‖) * Real.exp (-slowAng |δ| * |u.im|) := by
        intro u hu
        have hu1 : u = critical u.im := by apply Complex.ext <;> simp [critical, hreS u hu]
        rw [hu1]
        have g1 := critical_gamma_signed u.im hzne
        have h1 : -(π * |u.im| / 2) + z.arg * u.im ≤ -slowAng |δ| * |(critical u.im).im| := by
          have him : (critical u.im).im = u.im := by simp [critical]
          rw [him]; unfold slowAng
          have := le_abs_self (z.arg * u.im); rw [abs_mul, harg_z] at this; linarith
        exact g1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity))
      -- Use exact symmetry `u ↦ conj u` on `zerosRectD zetaF (T k)` to get the `/ 2` average!
      have hconj_mem : ∀ u ∈ S, starRingEnd ℂ u ∈ S := by
        intro u hu
        have hu_mem := (mem_filter.mp (mem_filter.mp hu).1).1
        have hu_box := (mem_filter.mp (mem_filter.mp hu).1).2
        have hu_ne := (mem_filter.mp hu).2
        have hu_z := mem_zerosIn hu_mem
        have hfu := eq_zero_of_mem_zerosIn differentiable_zetaF hu_mem
        have hfc : zetaF (starRingEnd ℂ u) = 0 := by
          have hru : u ≠ 1 := fun h => by have := hreS u hu; rw [h] at this; norm_num at this
          rw [zetaF_of_ne hru] at hfu
          have hrz : riemannZeta u = 0 := (mul_eq_zero.mp hfu).resolve_left (sub_ne_zero.mpr hru)
          have hrc : starRingEnd ℂ u ≠ 1 := fun h => hru (by simpa using congrArg (starRingEnd ℂ) h)
          rw [zetaF_of_ne hrc, riemannZeta_conj, hrz, RingHom.map_zero, mul_zero]
        have hRTpos : 0 < RT (T k) := by unfold RT; linarith [(hTmem k).1]
        have hc_norm : ‖starRingEnd ℂ u - 2‖ = ‖u - 2‖ := by
          rw [show starRingEnd ℂ u - 2 = starRingEnd ℂ (u - 2) by rw [map_sub, map_ofNat], Complex.norm_conj]
        have hin_c : starRingEnd ℂ u ∈ zerosIn zetaF 2 (RT (T k)) (RT (T k) / 2) :=
          mem_zerosIn_of_zeroD ldatum_zeta (by linarith [hRTpos]) (by rw [hc_norm]; exact hu_z.1) hfc
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hin_c, ?_⟩, fun h0 => hu_ne (by simpa using congrArg (starRingEnd ℂ) h0)⟩
        simp [zT, wT] at hu_box ⊢
        exact ⟨hu_box.1, hu_box.2.1, by linarith [hu_box.2.2.2], by linarith [hu_box.2.2.1]⟩
      have hmult_c : ∀ u ∈ S, multRectD zetaF (T k) (starRingEnd ℂ u) = multRectD zetaF (T k) u := by
        intro u hu
        have hRTpos : 0 < RT (T k) := by unfold RT; linarith [(hTmem k).1]
        have huB : u ∈ Metric.closedBall (2 : ℂ) (RT (T k)) :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [(mem_zerosIn (mem_filter.mp (mem_filter.mp hu).1).1).1])
        have hcB : starRingEnd ℂ u ∈ Metric.closedBall (2 : ℂ) (RT (T k)) :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm, show starRingEnd ℂ u - 2 = starRingEnd ℂ (u - 2) by rw [map_sub, map_ofNat], Complex.norm_conj]; linarith [(mem_zerosIn (mem_filter.mp (mem_filter.mp hu).1).1).1])
        dsimp only [multRectD, divB]
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF _) hcB,
          MeromorphicOn.AnalyticOnNhd.divisor_apply (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF _) huB]
        have hconj_eq : zetaF = fun w => starRingEnd ℂ (zetaF (starRingEnd ℂ w)) := by
          ext w
          by_cases hw : w = 1
          · subst hw; simp [zetaF_one]
          · have hc : starRingEnd ℂ w ≠ 1 := fun h => hw (by simpa using congrArg (starRingEnd ℂ) h)
            rw [zetaF_of_ne hw, zetaF_of_ne hc, map_mul, map_sub, map_one, starRingEnd_self_apply, riemannZeta_conj, starRingEnd_self_apply]
        have hne1 : analyticOrderAt zetaF u ≠ ⊤ := zetaF_ord_ne_top _
        have hne2 : analyticOrderAt zetaF (starRingEnd ℂ u) ≠ ⊤ := zetaF_ord_ne_top _
        cases hk1 : analyticOrderAt zetaF u with
        | top => exact absurd hk1 hne1
        | coe n₁ =>
          cases hk2 : analyticOrderAt zetaF (starRingEnd ℂ u) with
          | top => exact absurd hk2 hne2
          | coe n₂ =>
            obtain ⟨g, hga, hg0, hev⟩ := (differentiable_zetaF.analyticAt u).analyticOrderAt_eq_natCast.mp hk1
            have hconj_ev : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' (starRingEnd ℂ u) ∧ g' (starRingEnd ℂ u) ≠ 0 ∧
                ∀ᶠ w in 𝓝 (starRingEnd ℂ u), zetaF w = (w - starRingEnd ℂ u) ^ n₁ * g' w := by
              refine ⟨fun w => starRingEnd ℂ (g (starRingEnd ℂ w)),
                Complex.analyticAt_iff_eventually_differentiableAt.mpr
                  (by filter_upwards [Complex.continuous_conj.continuousAt.tendsto.eventually
                        (by simpa [starRingEnd_self_apply] using hga.eventually_analyticAt)] with w hw
                      exact by simpa [Function.comp_def, starRingEnd_self_apply] using hw.differentiableAt.conj_conj), by simpa using hg0, ?_⟩
              filter_upwards [Complex.continuous_conj.continuousAt.tendsto.eventually (by simpa [starRingEnd_self_apply] using hev)] with w hw
              have h1 := congrArg (starRingEnd ℂ) hw
              have hzw := congrFun hconj_eq w
              simpa [map_mul, map_pow, map_sub] using hzw.trans h1
            have heq := (differentiable_zetaF.analyticAt (starRingEnd ℂ u)).analyticOrderAt_eq_natCast.mpr hconj_ev
            rw [hk2] at heq; simp only [hk1, hk2] at *; exact_mod_cast heq
      have hsum_sym : ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u * z ^ (-u)‖ =
          (∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) *
            (‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖)) / 2 := by
        have hbij : ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma (starRingEnd ℂ u) * z ^ (-(starRingEnd ℂ u))‖ =
            ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u * z ^ (-u)‖ := by
          refine Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ) hconj_mem hconj_mem
            (fun _ _ => starRingEnd_self_apply _) (fun _ _ => starRingEnd_self_apply _)
            (fun u hu => by rw [hmult_c u hu])
        simp_rw [mul_add, sum_add_distrib, hbij]; ring
      rw [hsum_sym]
      calc _ ≤ ((Real.sqrt (2 * π) / Real.sqrt ‖z‖) *
              ((∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * Real.exp (-slowAng |δ| * |u.im|)) +
               (∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * Real.exp (-fastAng |δ| * |u.im|)))) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            calc _ ≤ ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ((Real.sqrt (2 * π) / Real.sqrt ‖z‖) *
                    (Real.exp (-slowAng |δ| * |u.im|) + Real.exp (-fastAng |δ| * |u.im|))) :=
                  sum_le_sum fun u hu => by
                    have hu1 : u = critical u.im := by apply Complex.ext <;> simp [critical, hreS u hu]
                    have hu2 : starRingEnd ℂ u = critical (-u.im) := by apply Complex.ext <;> simp [critical, hreS u hu]
                    have g1 := critical_gamma_signed u.im hzne
                    have g2 := critical_gamma_signed (-u.im) hzne
                    rw [abs_neg, mul_neg] at g2
                    rw [hu2, hu1]
                    exact mul_le_mul_of_nonneg_left (by
                      have hci : (critical u.im).im = u.im := by simp [critical]
                      have hg1' := g1; have hg2' := g2
                      rw [hci]
                      have heq_p := hpair_sym u.im
                      have hadd := add_le_add g1 g2
                      rw [show -(π * |u.im| / 2) + -(z.arg * u.im) = -(π * |u.im| / 2) - z.arg * u.im by ring] at hadd
                      rw [← mul_add, heq_p] at hadd; exact hadd) (Nat.cast_nonneg _)
              _ = _ := by simp_rw [mul_add, sum_add_distrib, Finset.mul_sum]; congr 1 <;> refine sum_congr rfl fun u _ => by ring
        _ ≤ B := by rw [hz_sz]; linarith [mul_le_mul_of_nonneg_left (add_le_add hs hf) (by positivity : 0 ≤ Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|))]
    have hS_unit : ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u‖ ≤ 3.0 * Real.log (max 1 (1 : ℕ) : ℝ) + 16.0 := by
      have h1 : ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u‖ ≤
          Real.sqrt (2 * π) * ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * Real.exp (-(π / 2) * |u.im|) := by
        rw [Finset.mul_sum]; refine sum_le_sum fun u hu => ?_
        have hu1 : u = critical u.im := by apply Complex.ext <;> simp [critical, hreS u hu]
        have g1 := critical_gamma_signed u.im (z := 1) one_ne_zero
        simp only [norm_one, Real.sqrt_one, div_one, Complex.arg_one, zero_mul, add_zero, Complex.one_cpow, mul_one] at g1
        rw [← hu1] at g1
        have hstep := mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (multRectD zetaF (T k) u))
        exact hstep.trans_eq (by ring)
      simpa using h1.trans ((mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)).trans hmaj0))
    have hsumZ : ‖∑ u ∈ Z, (multRectD zetaF (T k) u : ℂ) * (mellin (cancelledWeight N δ) u * (N : ℂ) ^ u)‖ ≤
        ∑ u ∈ O, (multRectD zetaF (T k) u : ℝ) * ‖Complex.log (N : ℂ) - Complex.log z‖ +
        ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * (Real.sqrt N * ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma u‖) := by
      calc _ ≤ ∑ u ∈ Z, (multRectD zetaF (T k) u : ℝ) * ‖mellin (cancelledWeight N δ) u * (N : ℂ) ^ u‖ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun u _ => by rw [norm_mul, Complex.norm_natCast])
        _ = (∑ u ∈ O, _) + (∑ u ∈ S, _) := (sum_filter_add_sum_filter_not Z (fun u => u = 0) _).symm
        _ ≤ _ := add_le_add
            (le_of_eq (sum_congr rfl fun u hu => by
              rw [(mem_filter.mp hu).2]; simp [cancelled_mellin_zero hn]; exact Or.inl rfl))
            (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (critical_residue hn δ (hreS u hu)) (Nat.cast_nonneg _))
    rw [show (∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * (Real.sqrt N * ‖Complex.Gamma u * z ^ (-u)‖ + ‖Complex.Gamma u‖)) =
      Real.sqrt N * ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u * z ^ (-u)‖ +
      ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u‖ by
        rw [Finset.mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun u _ => by ring] at hsumZ
    have hmul : Real.sqrt N * ∑ u ∈ S, (multRectD zetaF (T k) u : ℝ) * ‖Complex.Gamma u * z ^ (-u)‖ ≤ Real.sqrt N * B :=
      mul_le_mul_of_nonneg_left hS_pair (Real.sqrt_nonneg N)
    linarith [hO, hS_unit]
  have hb := le_of_tendsto' ((continuous_norm.tendsto _).comp hl) hrect_bd
  let X := Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp N n : ℂ)) β
  let U := Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp 1 n : ℂ)) 0
  let P := principalWave N 1 β
  let I₀ := ∫ y : ℝ, hZeta (cancelledWeight N δ) N (((-1 / 2 : ℝ) : ℂ) + y * I)
  have hI := cancelled_zeta_left_integral hn δ
  have hA : ‖(1 / (2 * π) : ℂ) * I₀‖ ≤ contourBudget 3 N δ / (2 * π) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hI (by positivity)
  rw [Schar_sub_unit _ (by linarith : 0 < N) β] at hb
  change ‖P - 1 - (X - U) - (1 / (2 * π) : ℂ) * I₀‖ ≤ _ at hb
  rw [show P - 1 - (X - U) = -((X - P) - (U - 1)) by ring] at hb
  have hx : ‖X - P - (U - 1)‖ ≤
      (Real.sqrt N * B + Real.log (BP 1 0 / 0.355) / Real.log 5 * ‖Complex.log (N : ℂ) - Complex.log z‖ +
        (3.0 * Real.log (max 1 (1 : ℕ) : ℝ) + 16.0)) + contourBudget 3 N δ / (2 * π) := by
    calc ‖X - P - (U - 1)‖
        = ‖-(X - P - (U - 1)) - (1 / (2 * π) : ℂ) * I₀ + (1 / (2 * π) : ℂ) * I₀‖ := by
            rw [sub_add_cancel, norm_neg]
      _ ≤ ‖-(X - P - (U - 1)) - (1 / (2 * π) : ℂ) * I₀‖ + ‖(1 / (2 * π) : ℂ) * I₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hb hA
  have hu := unit_character_bound (1 : DirichletCharacter ℂ 1)
  have hU : ‖U - 1‖ ≤ 7 := by have h' := norm_sub_le U 1; rw [norm_one] at h'; linarith
  have ht := norm_add_le ((X - P) - (U - 1)) (U - 1)
  rw [sub_add_cancel] at ht
  have hcb_mono : contourBudget 3 N δ ≤ contourBudget (DN 1) N δ := by
    unfold contourBudget leftCoeff
    have hDN : (3 : ℝ) ≤ DN 1 := by
      unfold DN; push_cast
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor 3 3 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hgap : 0 < gapAngle (twistRate δ) := gapAngle_pos' _
    gcongr
  unfold extraBudget; dsimp only [z, δ] at hb
  have hcb_div := div_le_div_of_nonneg_right hcb_mono (by positivity : (0 : ℝ) ≤ 2 * π)
  rw [show (max 1 (1 : ℕ) : ℝ) = (max 1 ((1 : ℕ) : ℝ)) by rfl] at hb
  simp only [Nat.cast_one] at hb ⊢
  linarith [ht, hx, hU, hcb_div]

theorem DN_mono {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) : DN d₁ ≤ DN d₂ := by
  unfold DN; apply Real.log_le_log (by positivity)
  gcongr

theorem extraBudget_mono {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) (N δ : ℝ) (hn : 1 ≤ N) :
    extraBudget d₁ N δ ≤ extraBudget d₂ N δ := by
  haveI : NeZero d₁ := ⟨by omega⟩
  haveI : NeZero d₂ := ⟨by omega⟩
  unfold extraBudget
  have hBP : BP d₁ 0 ≤ BP d₂ 0 := by unfold BP; gcongr
  have hBP0 : 0 < BP d₁ 0 / 0.355 := by have := one_le_BP (N := d₁) 0; positivity
  have hDN := DN_mono h1 hle
  have hDN0 : 0 ≤ DN d₁ + 37 := by
    have : (3 : ℝ) ≤ DN 1 := by
      unfold DN; push_cast; rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor 3 3 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [DN_mono (by decide : 1 ≤ 1) h1]
  have hcb : contourBudget (DN d₁) N δ ≤ contourBudget (DN d₂) N δ := by
    unfold contourBudget leftCoeff
    have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfac : 0 ≤ (2 / Real.log 2 + 4.8) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 2 * (DN d₁ + 37) + 2.6 ≤ 2 * (DN d₂ + 37) + 2.6) hfac
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (2 * π))
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Real.sqrt ‖twistRate δ‖ + Real.sqrt N)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (-(1 / 2) : ℝ))
    exact mul_le_mul_of_nonneg_right h4 (div_nonneg (by norm_num) (gapAngle_pos' δ).le)
  have hm : (max 1 (d₁ : ℝ)) ≤ max 1 (d₂ : ℝ) := max_le_max le_rfl (by exact_mod_cast hle)
  have hm0 : 0 < max 1 (d₁ : ℝ) := by positivity
  have ht1 : (Real.log (BP d₁ 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log (twistRate δ)‖ ≤
      (Real.log (BP d₂ 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log (twistRate δ)‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.log_le_log hBP0 (div_le_div_of_nonneg_right hBP (by norm_num))) (Real.log_pos (by norm_num)).le) (norm_nonneg _)
  have ht2 := div_le_div_of_nonneg_right hcb (by positivity : (0 : ℝ) ≤ 2 * π)
  have ht3 := Real.log_le_log hm0 hm
  linarith

/-! ### 2. Single-Rational and Mod-4 Paired Character Inversion -/

private theorem lift_coprime_mod {d q n : ℕ} (hq : 0 < q) (hd : d ∣ q) (hcn : Nat.Coprime n d) :
    ∃ m : ℕ, m ≡ n [MOD d] ∧ Nat.Coprime m q := by
  let P := (q.primeFactors.filter fun p => ¬p ∣ n).prod id
  refine ⟨n + d * P, ?_, ?_⟩
  · rw [Nat.ModEq]; simp [Nat.add_mul_mod_self_left]
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ n + d * P := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
    by_cases hpn : p ∣ n
    · have hpdp : p ∣ d * P := (Nat.dvd_add_right hpn).mp hpm
      rcases hp.dvd_mul.mp hpdp with hpd | hpP
      · have := Nat.dvd_gcd hpn hpd; rw [hcn.gcd_eq_one] at this; exact hp.not_dvd_one this
      · have hdvd_mem : ∀ (s : Finset ℕ), p ∣ s.prod id → ∃ r ∈ s, p ∣ r := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; exact absurd h hp.not_dvd_one
          | insert x s hx ih =>
            rw [Finset.prod_insert hx]; intro h
            rcases hp.dvd_mul.mp h with hpx | hps
            · exact ⟨x, Finset.mem_insert_self x s, hpx⟩
            · obtain ⟨r, hr, hpr⟩ := ih hps; exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
        obtain ⟨r, hr, hpr⟩ := hdvd_mem _ hpP
        have hrm := Finset.mem_filter.mp hr
        have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hrm.1).1).mp hpr
        exact hrm.2 (hreq ▸ hpn)
    · have hpmem : p ∈ q.primeFactors.filter (fun p => ¬p ∣ n) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩, hpn⟩
      have hpP : p ∣ P := Finset.dvd_prod_of_mem id hpmem
      exact hpn ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpP d)).mp hpm)

private theorem primitiveCharacter_inv_eval {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ψ.primitiveCharacter (n : ZMod ψ.conductor) =
      (ψ⁻¹.primitiveCharacter)⁻¹ (n : ZMod ψ⁻¹.conductor) := by
  have hc_eq : ψ.conductor = ψ⁻¹.conductor := by
    have := DirichletCharacter.conductor_inv ψ⁻¹; simpa using this
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  let : NeZero ψ⁻¹.conductor := ⟨ψ⁻¹.conductor_ne_zero⟩
  by_cases hcn : Nat.Coprime n ψ.conductor
  · obtain ⟨m, hm, hmq⟩ := lift_coprime_mod (Nat.pos_of_ne_zero (NeZero.ne q)) ψ.conductor_dvd_level hcn
    have hm_eq1 : (m : ZMod ψ.conductor) = (n : ZMod ψ.conductor) := (ZMod.natCast_eq_natCast_iff m n _).mpr hm
    have hm_eq2 : (m : ZMod ψ⁻¹.conductor) = (n : ZMod ψ⁻¹.conductor) :=
      (ZMod.natCast_eq_natCast_iff m n _).mpr (hc_eq ▸ hm)
    rw [← hm_eq1, ← hm_eq2]
    have he1 := changeLevel_apply_natCast ψ.conductor_dvd_level ψ.primitiveCharacter m
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at he1
    have he2 := changeLevel_apply_natCast ψ⁻¹.conductor_dvd_level ψ⁻¹.primitiveCharacter m
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at he2
    have hunit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hmq
    have hunit2 : IsUnit (m : ZMod ψ⁻¹.conductor) := (ZMod.isUnit_iff_coprime m ψ⁻¹.conductor).mpr
      (hmq.coprime_dvd_right ψ⁻¹.conductor_dvd_level)
    rw [if_pos hmq] at he1 he2
    have hmul1 : ψ⁻¹ (m : ZMod q) * ψ (m : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hunit]
    have hmul2 : ψ⁻¹.primitiveCharacter (m : ZMod ψ⁻¹.conductor) * (ψ⁻¹.primitiveCharacter)⁻¹ (m : ZMod ψ⁻¹.conductor) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit2]
    rw [he1, he2] at hmul1
    have hne : ψ⁻¹.primitiveCharacter (m : ZMod ψ⁻¹.conductor) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul2; exact zero_ne_one hmul2
    exact (mul_left_cancel₀ hne (hmul1.trans hmul2.symm))
  · have hnu1 : ¬IsUnit (n : ZMod ψ.conductor) := by rwa [ZMod.isUnit_iff_coprime]
    have hnu2 : ¬IsUnit (n : ZMod ψ⁻¹.conductor) := by rw [ZMod.isUnit_iff_coprime, ← hc_eq]; exact hcn
    rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]

private theorem wave_error_of_pair {N : ℝ} (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (hn : 1 ≤ N) {q : ℕ} [NeZero q] (β : ℝ) {b : ZMod q} (hb : IsUnit b)
    {ash afh C_s C_f B : ℝ}
    (hCs0 : 0 < C_s) (hCf0 : 0 < C_f)
    (hCs : C_s ≤ poisCLo ash) (hCf : C_f ≤ poisCLo afh)
    (hsa : slowAng |N * β| ≤ ash) (hfa : fastAng |N * β| ≤ afh)
    (hB : (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * β|)) *
      ((max ((2 / (slowAng |N * β| * C_s)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |N * β| + 3) / (2 * π))))
            (((2 / slowAng |N * β|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |N * β| + 4) / (2 * π))) + π) / C_s) +
        max ((2 / (fastAng |N * β| * C_f)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |N * β| + 3) / (2 * π))))
            (((2 / fastAng |N * β|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |N * β| + 4) / (2 * π))) + π) / C_f)) / 2) ≤ B) :
    let D := (Real.log q / Real.log 2) * (1 + Real.log N)
    ‖wave N ((b.val : ℝ) / q + β) - principalWave N q β‖ ≤
      D + Real.sqrt q * (Real.sqrt N * B + extraBudget q N (N * β) + D) := by
  classical
  set D := (Real.log q / Real.log 2) * (1 + Real.log N)
  set E := Real.sqrt N * B + extraBudget q N (N * β)
  let c : ℕ → ℂ := fun n => (amp N n : ℂ)
  let a := coprimePart q c
  have hnn : ∀ n : ℕ, 0 ≤ amp N n := fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  have hc : Summable fun n => ‖c n‖ := by
    simpa [c, Real.norm_eq_abs, abs_of_nonneg (hnn _)] using amp_summable N (by linarith)
  have ha : Summable fun n => ‖a n‖ := hc.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coprimePart_le q c)
  have hca : Summable fun n => ‖c n - a n‖ :=
    (hc.add ha).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
  have hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn' => by
    by_contra h; exact hn' (by simp [a, coprimePart, h])
  have hd : ∀ n : ℕ, ‖c n - a n‖ = badLambda q n * Real.exp (-(n : ℝ) / N) := fun n => by
    by_cases h : n.Coprime q
    · rw [show a n = c n by simp [a, coprimePart, h], badLambda, ite_eq_left h, sub_self, norm_zero, zero_mul]
    · rw [show a n = 0 by simp [a, coprimePart, h], badLambda, ite_eq_right h, sub_zero]
      exact (Complex.norm_real _).trans ((Real.norm_eq_abs _).trans (abs_of_nonneg (hnn n)))
  have hD : ∑' n, ‖c n - a n‖ ≤ D := by
    simpa only [hd] using bad_mass q (Nat.pos_of_ne_zero (NeZero.ne q)) hn
  let M := principalWave N 1 β
  let C : DirichletCharacter ℂ q → ℂ := fun ψ => ψ b⁻¹ * gaussSum ψ ZMod.stdAddChar
  have hid := character_inversion ha hcop β hb
  have hu : IsUnit b⁻¹ := by rw [← hb.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
  have hmain : ∑ ψ : DirichletCharacter ℂ q, C ψ * (if ψ = 1 then M else 0) = (μ q : ℂ) * M := by
    simp [C, mul_ite, MulChar.one_apply hu, gaussSum_one_eq]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have herr : (q.totient : ℂ) * (expTsum a ((b.val : ℝ) / q + β) - ((μ q : ℂ) / q.totient) * M) =
      ∑ ψ : DirichletCharacter ℂ q, C ψ * (Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)) := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, hmain]
    simp only [C, mul_assoc]; rw [hid]; field_simp
  have hC : ∀ ψ : DirichletCharacter ℂ q, ‖C ψ‖ ≤ Real.sqrt q := fun ψ => by
    dsimp [C]; rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_gaussSum ψ]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (DirichletCharacter.conductor_dvd_level ψ)
    split_ifs <;> exact Real.sqrt_le_sqrt (by first | exact_mod_cast hle | positivity)
  have hpair_bd : ∀ ψ : DirichletCharacter ℂ q,
      (‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ +
       ‖Schar ψ.primitiveCharacter c β - (if ψ⁻¹ = 1 then M else 0)‖) / 2 ≤ E := by
    intro ψ
    by_cases h1 : ψ = 1
    · subst h1
      have hz := zeta_poisson_error rh hn hCs0 hCf0 hCs hCf rfl rfl hsa hfa (by
        refine le_trans ?_ hB
        gcongr
        · exact le_max_right _ _
        · exact le_max_right _ _)
      have hlev : ∀ (χ : DirichletCharacter ℂ (1 : DirichletCharacter ℂ q).conductor),
          Schar χ c β = Schar (1 : DirichletCharacter ℂ 1) c β := fun χ => by
        have hd1 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
        unfold Schar; congr 1; ext n
        have : ∀ (k : ℕ) (hk : k = 1) (ξ : DirichletCharacter ℂ k), ξ (n : ZMod k) = 1 := by
          intro k hk ξ; subst hk; rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
        rw [this _ hd1 χ, Subsingleton.elim (n : ZMod 1) 1, map_one]
      have h1inv : (1 : DirichletCharacter ℂ q)⁻¹ = 1 := inv_one
      have h1p : Schar (1 : DirichletCharacter ℂ q).primitiveCharacter c β = Schar (1 : DirichletCharacter ℂ 1) c β :=
        hlev _
      rw [ite_eq_left rfl, h1inv, ite_eq_left rfl, h1p]
      have hex := extraBudget_mono (by decide : 1 ≤ 1) (Nat.pos_of_ne_zero (NeZero.ne q)) N (N * β) hn
      linarith
    · have h1' : ψ⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
      simp only [h1, h1', ↓reduceIte, sub_zero]
      let ξ := ψ⁻¹
      let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
      have hp := ξ.primitiveCharacter_isPrimitive
      have hξne : ξ.primitiveCharacter ≠ 1 := by
        intro e
        have hd1 := (DirichletCharacter.isPrimitive_def _).mp hp ▸ (DirichletCharacter.eq_one_iff_conductor_eq_one.mp e)
        exact h1 (by simpa [ξ] using DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd1)
      have hd_le : ξ.conductor ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) ξ.conductor_dvd_level
      have hlog_mono : ∀ ang C : ℝ, 0 < ang → 0 < C →
          (2 / (ang * C)) * (0.66 + (1 / 2) * Real.log ((ξ.conductor : ℝ) * (1 / ang + 3) / (2 * π))) ≤
          (2 / (ang * C)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := fun ang C ha hC => by
        refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _) (by positivity)
        have hdpos : (0 : ℝ) < ξ.conductor := by exact_mod_cast Nat.pos_of_ne_zero ξ.conductor_ne_zero
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (by positivity)) (by positivity))
      have hBp : (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * β|)) *
          (((2 / (slowAng |N * β| * C_s)) * (0.66 + (1 / 2) * Real.log ((ξ.conductor : ℝ) * (1 / slowAng |N * β| + 3) / (2 * π))) +
            (2 / (fastAng |N * β| * C_f)) * (0.66 + (1 / 2) * Real.log ((ξ.conductor : ℝ) * (1 / fastAng |N * β| + 3) / (2 * π)))) / 2) ≤ B := by
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add
          ((hlog_mono _ _ (slowAng_pos _) hCs0).trans (le_max_left _ _))
          ((hlog_mono _ _ (fastAng_pos (abs_nonneg _)) hCf0).trans (le_max_left _ _)))
          (by norm_num)) (by positivity)).trans hB
      have hcp := char_pair_poisson_error hp hξne (grh _ _ hp) hn hCs0 hCf0 hCs hCf hsa hfa hBp
      have hex := extraBudget_mono (Nat.pos_of_ne_zero ξ.conductor_ne_zero) hd_le N (N * β) hn
      have heq_s : Schar ψ.primitiveCharacter c β = Schar ξ.primitiveCharacter⁻¹ c β := by
        unfold Schar; congr 1; ext n; rw [primitiveCharacter_inv_eval ψ n]
      rw [heq_s]; linarith
  have hsum_le : ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ ≤ (q.totient : ℝ) * E := by
    have hbij : ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ.primitiveCharacter c β - (if ψ⁻¹ = 1 then M else 0)‖ =
        ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ :=
      Finset.sum_nbij' (fun ψ => ψ⁻¹) (fun ψ => ψ⁻¹) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
        (fun ψ _ => congrArg (fun ξ : DirichletCharacter ℂ q => ‖Schar ξ.primitiveCharacter c β - (if ψ⁻¹ = 1 then M else 0)‖) (inv_inv ψ).symm)
    have hc_card : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have h2 : ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ =
        ∑ ψ : DirichletCharacter ℂ q,
          (‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ +
           ‖Schar ψ.primitiveCharacter c β - (if ψ⁻¹ = 1 then M else 0)‖) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hbij]
      rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [h2]
    calc _ ≤ ∑ _ : DirichletCharacter ℂ q, E := sum_le_sum fun ψ _ => hpair_bd ψ
      _ = (q.totient : ℝ) * E := by simp [hc_card, nsmul_eq_mul]
  have hsum_a : ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)‖ ≤ (q.totient : ℝ) * (E + D) := by
    have hpt : ∀ ψ : DirichletCharacter ℂ q,
        ‖Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)‖ ≤
        ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ + D := by
      intro ψ
      rw [show a = coprimePart q c from rfl, Schar_primitive, ← show a = coprimePart q c from rfl]
      let ξ := ψ⁻¹.primitiveCharacter
      have hs := Schar_sub ξ hc ha β
      rw [show Schar ξ a β - (if ψ = 1 then M else 0) =
        (Schar ξ c β - (if ψ = 1 then M else 0)) - Schar ξ (c - a) β by rw [hs]; ring]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_Schar_le ξ hca β).trans hD))
    have hc_card : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ q, (‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ + D) :=
          sum_le_sum fun ψ _ => hpt ψ
      _ = (∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖) + (q.totient : ℝ) * D := by
          rw [sum_add_distrib]; simp [hc_card, nsmul_eq_mul]
      _ ≤ (q.totient : ℝ) * (E + D) := by linarith
  have hexp_a : ‖expTsum a ((b.val : ℝ) / q + β) - ((μ q : ℂ) / q.totient) * M‖ ≤ Real.sqrt q * (E + D) := by
    apply (mul_le_mul_iff_right₀ hφ).mp
    have hn' := congrArg norm herr
    rw [norm_mul, Complex.norm_natCast] at hn'
    rw [hn']
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖C ψ‖ * ‖Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)‖ :=
          (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, Real.sqrt q * ‖Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)‖ :=
          sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_right (hC ψ) (norm_nonneg _)
      _ = Real.sqrt q * ∑ ψ, ‖Schar ψ⁻¹ a β - (if ψ = 1 then M else 0)‖ := (mul_sum _ _ _).symm
      _ ≤ Real.sqrt q * ((q.totient : ℝ) * (E + D)) := mul_le_mul_of_nonneg_left hsum_a (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hsplit : wave N ((b.val : ℝ) / q + β) =
      expTsum a ((b.val : ℝ) / q + β) + expTsum (c - a) ((b.val : ℝ) / q + β) := by
    unfold wave expTsum
    have s1 : Summable fun n : ℕ => a n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (ha.congr fun n => by rw [norm_mul_e])
    have s2 : Summable fun n : ℕ => (c - a) n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (hca.congr fun n => by rw [norm_mul_e]; rfl)
    rw [← s1.tsum_add s2]; congr 1; ext n; simp only [c, Pi.sub_apply]; ring
  have hrest : ‖expTsum (c - a) ((b.val : ℝ) / q + β)‖ ≤ D := by
    refine (norm_tsum_le_tsum_norm (hca.congr fun n => by rw [norm_mul_e]; rfl)).trans ?_
    exact (le_of_eq (by congr 1; ext n; rw [norm_mul_e]; rfl)).trans hD
  have hm : ((μ q : ℂ) / q.totient) * M = principalWave N q β := by
    unfold M principalWave; push_cast; simp; ring
  rw [hsplit, add_sub_right_comm, ← hm]
  exact (norm_add_le _ _).trans ((add_le_add hexp_a hrest).trans_eq (add_comm _ _))

theorem wave_at_rat_pair {N : ℝ} (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (hn : 1 ≤ N) (r : ℚ) (α : ℝ)
    {ash afh C_s C_f B₁ B₄ : ℝ}
    (hCs0 : 0 < C_s) (hCf0 : 0 < C_f)
    (hCs : C_s ≤ poisCLo ash) (hCf : C_f ≤ poisCLo afh)
    (hsa : slowAng |N * (α - r)| ≤ ash) (hfa : fastAng |N * (α - r)| ≤ afh)
    (hB : ∀ q : ℕ, (q = r.den →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * (α - r)|)) *
        ((max ((2 / (slowAng |N * (α - r)| * C_s)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |N * (α - r)| + 3) / (2 * π))))
              (((2 / slowAng |N * (α - r)|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |N * (α - r)| + 4) / (2 * π))) + π) / C_s) +
          max ((2 / (fastAng |N * (α - r)| * C_f)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |N * (α - r)| + 3) / (2 * π))))
              (((2 / fastAng |N * (α - r)|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |N * (α - r)| + 4) / (2 * π))) + π) / C_f)) / 2) ≤ B₁) ∧
      (q = shiftDen r.den (r.num.emod r.den).toNat →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz |N * (α - r)|)) *
        ((max ((2 / (slowAng |N * (α - r)| * C_s)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |N * (α - r)| + 3) / (2 * π))))
              (((2 / slowAng |N * (α - r)|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |N * (α - r)| + 4) / (2 * π))) + π) / C_s) +
          max ((2 / (fastAng |N * (α - r)| * C_f)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |N * (α - r)| + 3) / (2 * π))))
              (((2 / fastAng |N * (α - r)|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |N * (α - r)| + 4) / (2 * π))) + π) / C_f)) / 2) ≤ B₄)) :
    let q₁ := r.den
    let b₁ := (r.num.emod q₁).toNat
    let q₂ := shiftDen q₁ b₁
    let D (q : ℕ) := (Real.log q / Real.log 2) * (1 + Real.log N)
    ‖wave1 N α - principalWave1 N q₁ b₁ (α - r)‖ ≤
      (Real.sqrt q₁ * (Real.sqrt N * B₁) + Real.sqrt q₂ * (Real.sqrt N * B₄)) / 2 +
      ((D q₁ + Real.sqrt q₁ * (extraBudget q₁ N (N * (α - r)) + D q₁)) +
       (D q₂ + Real.sqrt q₂ * (extraBudget q₂ N (N * (α - r)) + D q₂))) / 2 := by
  set q₁ := r.den
  set b₁ := (r.num.emod q₁).toNat
  set q₂ := shiftDen q₁ b₁
  set b₂ := shiftNum q₁ b₁
  set β := α - r
  have hq1 : 0 < q₁ := r.pos
  have hb1_eq : (b₁ : ℤ) = r.num % (q₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq1.ne'))
  have hcop1 : Nat.Coprime b₁ q₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd b₁ q₁ = Int.gcd (b₁ : ℤ) (q₁ : ℤ) := rfl
    rw [hb1_eq, Int.gcd_emod] at h1
    exact h1.trans (by simpa [Int.gcd] using r.reduced)
  have hb1_lt : b₁ < q₁ := by
    have : (b₁ : ℤ) < (q₁ : ℤ) := hb1_eq ▸ Int.emod_lt_of_pos _ (by exact_mod_cast hq1)
    exact_mod_cast this
  have hq2 : 0 < q₂ := shiftDen_pos hq1
  have hcop2 : Nat.Coprime b₂ q₂ := shift_coprime hq1
  -- Rewrite hw1/hw2 directly using Int.mul_ediv_add_emod and shift_rat_eq
  have hw1 : wave N α = wave N (((b₁ : ZMod q₁).val : ℝ) / q₁ + β) := by
    have hval : (b₁ : ZMod q₁).val = b₁ := ZMod.val_natCast_of_lt hb1_lt
    have hk : ∃ k : ℤ, α = (b₁ : ℝ) / q₁ + β + k := by
      refine ⟨r.num / (q₁ : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod r.num (q₁ : ℤ)
      rw [← hb1_eq] at hdiv
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (q₁ : ℝ) := Rat.cast_def r
      dsimp [β]; rw [hr_eq]
      have hq1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1.ne'
      have hdivr : (q₁ : ℝ) * ((r.num / (q₁ : ℤ) : ℤ) : ℝ) + (b₁ : ℝ) = (r.num : ℝ) := by exact_mod_cast hdiv
      field_simp [hq1r]; linarith
    obtain ⟨k, hk⟩ := hk
    rw [hval, hk, wave_add_int]
  set b₂' := b₂ % q₂
  have hb2'_lt : b₂' < q₂ := Nat.mod_lt _ hq2
  have hcop2' : Nat.Coprime b₂' q₂ := by
    change Nat.gcd (b₂ % q₂) q₂ = 1
    rw [← Nat.gcd_rec q₂ b₂, Nat.gcd_comm]
    exact hcop2
  have hw2 : wave N (α + 1 / 4) = wave N (((b₂' : ZMod q₂).val : ℝ) / q₂ + β) := by
    have hval : (b₂' : ZMod q₂).val = b₂' := ZMod.val_natCast_of_lt hb2'_lt
    have hqeq := shift_rat_eq (b := b₁) hq1
    have hdiv2 := Nat.div_add_mod b₂ q₂
    have hqeq' : (b₂' : ℝ) / q₂ + ((b₂ / q₂ : ℕ) : ℝ) = (b₁ : ℝ) / q₁ + 1 / 4 := by
      have hq2r : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq2.ne'
      have htr : (q₂ : ℝ) * ((b₂ / q₂ : ℕ) : ℝ) + (b₂' : ℝ) = (b₂ : ℝ) := by exact_mod_cast hdiv2
      have h1 : (b₂' : ℝ) / q₂ + ((b₂ / q₂ : ℕ) : ℝ) = (b₂ : ℝ) / q₂ := by field_simp [hq2r]; linarith
      rw [h1]; exact hqeq.symm
    have hk : ∃ k : ℤ, α + 1 / 4 = (b₂' : ℝ) / q₂ + β + k := by
      refine ⟨r.num / (q₁ : ℤ) + ((b₂ / q₂ : ℕ) : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod r.num (q₁ : ℤ)
      rw [← hb1_eq] at hdiv
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (q₁ : ℝ) := Rat.cast_def r
      have hq1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1.ne'
      have hdivr : (q₁ : ℝ) * ((r.num / (q₁ : ℤ) : ℤ) : ℝ) + (b₁ : ℝ) = (r.num : ℝ) := by exact_mod_cast hdiv
      have halpha : α = (b₁ : ℝ) / q₁ + β + ((r.num / (q₁ : ℤ) : ℤ) : ℝ) := by
        dsimp [β]; rw [hr_eq]; field_simp [hq1r]; linarith
      rw [halpha, show ((r.num / (q₁ : ℤ) + ((b₂ / q₂ : ℕ) : ℤ) : ℤ) : ℝ) =
        ((r.num / (q₁ : ℤ) : ℤ) : ℝ) + ((b₂ / q₂ : ℕ) : ℝ) by push_cast; rfl]
      linarith only [hqeq']
    obtain ⟨k, hk⟩ := hk
    rw [hval, hk, wave_add_int]
  letI : NeZero q₁ := ⟨hq1.ne'⟩
  letI : NeZero q₂ := ⟨hq2.ne'⟩
  have he1 := wave_error_of_pair rh grh hn (q := q₁) β (b := (b₁ : ZMod q₁))
    ((ZMod.isUnit_iff_coprime b₁ q₁).mpr hcop1) hCs0 hCf0 hCs hCf hsa hfa
    ((hB q₁).1 rfl)
  have he2 := wave_error_of_pair rh grh hn (q := q₂) β (b := (b₂' : ZMod q₂))
    ((ZMod.isUnit_iff_coprime b₂' q₂).mpr hcop2') hCs0 hCf0 hCs hCf hsa hfa
    ((hB q₂).2 rfl)
  rw [← hw1] at he1; rw [← hw2] at he2
  dsimp only
  rw [wave1, principalWave1_eq_pair (q := q₁) (b := b₁) β]
  have hsub : (wave N α - Complex.I * wave N (α + 1 / 4)) / 2 -
      (principalWave N q₁ β - Complex.I * principalWave N q₂ β) / 2 =
      ((wave N α - principalWave N q₁ β) - Complex.I * (wave N (α + 1 / 4) - principalWave N q₂ β)) / 2 := by ring
  rw [hsub, norm_div, Complex.norm_ofNat]
  have htri : ‖(wave N α - principalWave N q₁ β) - Complex.I * (wave N (α + 1 / 4) - principalWave N q₂ β)‖ ≤
      ‖wave N α - principalWave N q₁ β‖ + ‖wave N (α + 1 / 4) - principalWave N q₂ β‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
  dsimp only [q₁, b₁, q₂, β] at he1 he2 htri ⊢
  linarith only [he1, he2, htri]

/-! ### 3. Energy Bound `∫_0^1 ‖wave1 N α‖² dα ≤ 0.26 * N * log N` -/

def chi4Mod4 : DirichletCharacter ℂ 4 where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := by simp
  map_mul' a b := by
    let f : ℕ → ℂ := fun n => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
    have hfm : ∀ x y : ℕ, f ((x * y) % 4) = f (x % 4) * f (y % 4) := by
      intro x y
      have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hx with h1 | h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 | h2 <;> simp [f, h1, h2]
    have hfe : ∀ z : ZMod 4, (if z = 1 then (1 : ℂ) else if z = 3 then -1 else 0) = f z.val := by
      intro z; fin_cases z
      · change (if (0 : ZMod 4) = 1 then 1 else if (0 : ZMod 4) = 3 then -1 else 0) = f 0
        simp [f, show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]
      · change (if (1 : ZMod 4) = 1 then 1 else if (1 : ZMod 4) = 3 then -1 else 0) = f 1
        simp [f]
      · change (if (2 : ZMod 4) = 1 then 1 else if (2 : ZMod 4) = 3 then -1 else 0) = f 2
        simp [f, show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]
      · change (if (3 : ZMod 4) = 1 then 1 else if (3 : ZMod 4) = 3 then -1 else 0) = f 3
        simp [f, show (3 : ZMod 4) ≠ 1 by decide]
    rw [hfe (a * b), hfe a, hfe b, ZMod.val_mul]
    have := hfm a.val b.val
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at this
  map_nonunit' a ha := by
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    fin_cases a
    · exact show (if (0 : ZMod 4) = 1 then (1 : ℂ) else if (0 : ZMod 4) = 3 then -1 else 0) = 0 by simp [h01, h03]
    · exact absurd (by decide : IsUnit (1 : ZMod 4)) ha
    · exact show (if (2 : ZMod 4) = 1 then (1 : ℂ) else if (2 : ZMod 4) = 3 then -1 else 0) = 0 by simp [h21, h23]
    · exact absurd (by decide : IsUnit (3 : ZMod 4)) ha

theorem chi4Mod4_apply_nat (n : ℕ) :
    chi4Mod4 (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have h : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by rw [ZMod.natCast_mod]
  rw [h]
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · rw [h0]; change (if (0 : ZMod 4) = 1 then (1 : ℂ) else if (0 : ZMod 4) = 3 then -1 else 0) = _; simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]
  · rw [h1]; change (if (1 : ZMod 4) = 1 then (1 : ℂ) else if (1 : ZMod 4) = 3 then -1 else 0) = _; simp
  · rw [h2]; change (if (2 : ZMod 4) = 1 then (1 : ℂ) else if (2 : ZMod 4) = 3 then -1 else 0) = _; simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]
  · rw [h3]; change (if (3 : ZMod 4) = 1 then (1 : ℂ) else if (3 : ZMod 4) = 3 then -1 else 0) = _; simp [show (3 : ZMod 4) ≠ 1 by decide]

theorem chi4Mod4_ne_one : chi4Mod4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have h1 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  rw [h1, show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl, chi4Mod4_apply_nat] at h3
  norm_num at h3

theorem chi4Mod4_inv : chi4Mod4⁻¹ = chi4Mod4 := by
  apply MulChar.ext; intro x
  have hu : IsUnit (x : ZMod 4) := Units.isUnit x
  have hsq : chi4Mod4 (x : ZMod 4) * chi4Mod4 (x : ZMod 4) = 1 := by
    have hv : (x : ZMod 4).val = 1 ∨ (x : ZMod 4).val = 3 := by
      have hc := (ZMod.isUnit_iff_coprime (x : ZMod 4).val 4).mp (by simpa [ZMod.natCast_zmod_val] using hu)
      have hlt := ZMod.val_lt (x : ZMod 4)
      have hcases : (x : ZMod 4).val = 0 ∨ (x : ZMod 4).val = 1 ∨ (x : ZMod 4).val = 2 ∨ (x : ZMod 4).val = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [h0] at hc; norm_num at hc
      · exact Or.inl h1
      · rw [h2] at hc; norm_num at hc
      · exact Or.inr h3
    have hx : (x : ZMod 4) = ((x : ZMod 4).val : ZMod 4) := (ZMod.natCast_zmod_val (x : ZMod 4)).symm
    rw [hx, chi4Mod4_apply_nat]
    rcases hv with h1 | h3
    · simp [h1]
    · simp [h3]
  have hmul : chi4Mod4 (x : ZMod 4) * chi4Mod4⁻¹ (x : ZMod 4) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hne : chi4Mod4 (x : ZMod 4) ≠ 0 := by intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  exact mul_left_cancel₀ hne (hmul.trans hsq.symm)

theorem chi4Mod4_isPrimitive : chi4Mod4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hd : chi4Mod4.conductor ∣ 4 := chi4Mod4.conductor_dvd_level
  have hcases : chi4Mod4.conductor = 1 ∨ chi4Mod4.conductor = 2 ∨ chi4Mod4.conductor = 4 := by
    have hpos := Nat.pos_of_ne_zero chi4Mod4.conductor_ne_zero
    have hle := Nat.le_of_dvd (by decide) hd
    interval_cases h : chi4Mod4.conductor <;> simp_all
  rcases hcases with h1 | h2 | h4
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) chi4Mod4_ne_one
  · exfalso
    have h3 := changeLevel_apply_natCast hd chi4Mod4.primitiveCharacter 3
    have h1 := changeLevel_apply_natCast hd chi4Mod4.primitiveCharacter 1
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at h3 h1
    have hmod : ((3 : ℕ) : ZMod chi4Mod4.conductor) = ((1 : ℕ) : ZMod chi4Mod4.conductor) := by
      generalize chi4Mod4.conductor = d at h2 ⊢; subst h2; decide
    rw [hmod] at h3
    have : chi4Mod4 (3 : ZMod 4) = chi4Mod4 (1 : ZMod 4) := h3.trans h1.symm
    rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl, show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      chi4Mod4_apply_nat, chi4Mod4_apply_nat] at this
    norm_num at this
  · exact h4

theorem DN_le_10log {d : ℕ} (hd : 1 ≤ d) : DN d ≤ 10 * Real.log (d : ℝ) + 8 := by
  unfold DN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 512 * (d : ℝ) ^ 9 * ((d : ℝ) + 1) / 0.355 ≤ 2900 * (d : ℝ) ^ 10 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ d) 9]
  refine (Real.log_le_log (by positivity) h1).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2900 : Real.log (2900 : ℝ) ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 8 8 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast; linarith

private theorem extraBudget_zero_le {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) :
    extraBudget d M 0 ≤ 0.0001 * M := by
  have hM0 : 0 < M := by linarith
  have hL : 39 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    exact (exp_le_pow_taylor 39 39 0 (10 ^ 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hM
  refine (extraBudget_mono hd1 hd4 M 0 (by linarith)).trans ?_
  unfold extraBudget
  have hDN4 : DN 4 ≤ 22 := by
    have h1 := DN_le_10log (d := 4) (by decide)
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h1
    have hl4 : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 1.4 1 0.4 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hBP4 : Real.log (BP 4 0 / 0.355) / Real.log 5 ≤ 35 := by
    have hl5 : (1.6 : ℝ) ≤ Real.log 5 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor 1.6 1 0.6 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hb4 : BP 4 0 / 0.355 ≤ Real.exp 53 := by
      have h1 : BP 4 0 / 0.355 ≤ (10 : ℝ) ^ 23 := by
        unfold BP; rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have he26 : (322700000000 : ℝ) ≤ Real.exp (26.5 : ℝ) :=
        exp_ge_pow_taylor 26.5 26 0.5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have he53 : (10 : ℝ) ^ 23 ≤ Real.exp 53 := by
        have hsq := mul_le_mul he26 he26 (by norm_num) (Real.exp_pos _).le
        rw [← Real.exp_add, show (26.5 : ℝ) + 26.5 = 53 by norm_num] at hsq
        linarith [show (10 : ℝ) ^ 23 ≤ 322700000000 * 322700000000 by norm_num]
      exact h1.trans he53
    have hlb : Real.log (BP 4 0 / 0.355) ≤ 53 := (Real.log_le_log (by unfold BP; positivity) hb4).trans_eq (Real.log_exp _)
    linarith
  have hlogM : ‖Complex.log (M : ℂ) - Complex.log (twistRate 0)‖ ≤ Real.log M := by
    have ht0 : twistRate 0 = 1 := by simp [twistRate]
    rw [ht0, Complex.log_one, sub_zero, ← Complex.ofReal_log hM0.le, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hcb : contourBudget (DN 4) M 0 / (2 * π) ≤ 1000 := by
    unfold contourBudget leftCoeff
    have ht0 : twistRate 0 = 1 := by simp [twistRate]
    have hg0 : gapAngle (1 : ℂ) = π / 2 := by simp [gapAngle]
    rw [ht0, norm_one, Real.sqrt_one, hg0]
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor 0.69 0 0.69 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmul : (1 + Real.sqrt M) * M ^ (-(1 / 2) : ℝ) ≤ 2 := by
      rw [Real.rpow_neg hM0.le, ← Real.sqrt_eq_rpow, add_mul, one_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hM0).ne']
      have : (Real.sqrt M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) hM0.le]; linarith)
      linarith
    have hc1 : 2 / Real.log 2 + 4.8 ≤ 7.7 := by
      have : 2 / Real.log 2 ≤ 2 / 0.69 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2
      linarith
    have hsq : Real.sqrt (2 * π) ≤ 2.51 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_d6]⟩
    have hfac : (2 / Real.log 2 + 4.8) * (2 * (DN 4 + 37) + 2.6) ≤ 930 := by
      have h1 : 0 ≤ 2 / Real.log 2 + 4.8 := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have h2 : 0 ≤ 2 * (DN 4 + 37) + 2.6 := by
        have hDN_nn : 0 ≤ DN 4 := by unfold DN; apply Real.log_nonneg; norm_num
        linarith
      have := mul_le_mul hc1 (by linarith [hDN4] : 2 * (DN 4 + 37) + 2.6 ≤ 120.6) h2 (by norm_num)
      linarith
    have hden : 2 / (π / 2) / (2 * π) = 2 / π ^ 2 := by field_simp [Real.pi_ne_zero]
    have hpi2 : (9.85 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_d6]
    calc _ = ((2 / Real.log 2 + 4.8) * (2 * (DN 4 + 37) + 2.6)) * Real.sqrt (2 * π) *
            ((1 + Real.sqrt M) * M ^ (-(1 / 2) : ℝ)) * (2 / (π / 2) / (2 * π)) := by ring
      _ ≤ 930 * 2.51 * 2 * (2 / π ^ 2) := by
          rw [hden]
          have h1 : ((2 / Real.log 2 + 4.8) * (2 * (DN 4 + 37) + 2.6)) * Real.sqrt (2 * π) ≤ 930 * 2.51 :=
            mul_le_mul hfac hsq (Real.sqrt_nonneg _) (by norm_num)
          have h2 : ((2 / Real.log 2 + 4.8) * (2 * (DN 4 + 37) + 2.6)) * Real.sqrt (2 * π) *
              ((1 + Real.sqrt M) * M ^ (-(1 / 2) : ℝ)) ≤ 930 * 2.51 * 2 :=
            mul_le_mul h1 hmul (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 1000 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [hpi2]
  have hl4' : Real.log (max 1 (4 : ℝ)) ≤ 1.4 := by
    rw [show max 1 (4 : ℝ) = 4 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 1.4 1 0.4 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_le : Real.log M ≤ 2 * Real.sqrt M := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM0)
    rw [Real.log_sqrt hM0.le] at this; linarith
  have hsqM : Real.sqrt M ≤ M / 10 ^ 8 := by
    rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith]
  have htm : (Real.log (BP 4 0 / 0.355) / Real.log 5) * ‖Complex.log (M : ℂ) - Complex.log (twistRate 0)‖ ≤ 35 * Real.log M :=
    mul_le_mul hBP4 hlogM (norm_nonneg _) (by norm_num)
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
  linarith

private theorem weighted_mod1_sum_le (rh : RiemannHypothesis)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4Mod4.LFunction s = 0 → s.re = 1 / 2)
    {M : ℝ} (hM : (10 : ℝ) ^ 17 ≤ M) :
    ∑' n : ℕ, amp1 M n ≤ 0.501 * M := by
  have hM0 : 0 < M := by linarith
  obtain ⟨ang0, hle0, hC0, hmaj4⟩ := major_pair_bound_zero (q := 4) (by decide)
  obtain ⟨_, _, _, hmaj1⟩ := major_pair_bound_zero (q := 1) (by decide)
  have hB_eq : ∀ q : ℕ, 0 < q →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz |M * (0 : ℝ)|)) *
        (((2 / (slowAng |M * (0 : ℝ)| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |M * (0 : ℝ)| + 3) / (2 * π))) +
          (2 / (fastAng |M * (0 : ℝ)| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |M * (0 : ℝ)| + 3) / (2 * π)))) / 2) ≤
      3.0 * Real.log (q : ℝ) + 16.0 := by
    intro q hq
    have h0 : slowAng |M * (0 : ℝ)| = π / 2 ∧ fastAng |M * (0 : ℝ)| = π / 2 ∧ twistSz |M * (0 : ℝ)| = 1 := by
      simp [slowAng, fastAng, twistSz]
    rw [h0.1, h0.2.1, h0.2.2, Real.sqrt_one, div_one]
    have h := (major_pair_bound_zero hq).choose_spec.2.2
    have := le_max_left ((2 / ((π / 2) * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / (π / 2) + 3) / (2 * π))))
      (((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250))
    linarith [mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (2 * π))]
  have hchi4_bd : ‖Schar chi4Mod4 (fun n => (amp M n : ℂ)) 0‖ ≤ 0.001 * M := by
    have hcp := char_pair_poisson_error chi4Mod4_isPrimitive chi4Mod4_ne_one grh4 (by linarith : 1 ≤ M)
      (by norm_num) (by norm_num) hC0 hC0 (by simp [slowAng]; exact hle0) (by simp [fastAng]; exact hle0)
      (hB_eq 4 (by decide))
    rw [chi4Mod4_inv, mul_zero] at hcp
    have hex := extraBudget_zero_le (d := 4) (by decide) (by decide) hM
    have hsqM : Real.sqrt M ≤ M / 10 ^ 8 := by rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith]
    have hl4 : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 1.4 1 0.4 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (by linarith [hl4] : 3.0 * Real.log 4 + 16.0 ≤ 21) (Real.sqrt_nonneg M)
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hcp
    linarith [hcp, hex, hsqM, h1]
  have hzeta_bd : ‖Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp M n : ℂ)) 0 - (M : ℂ)‖ ≤ 0.001 * M := by
    have h0 : slowAng |M * (0 : ℝ)| = π / 2 ∧ fastAng |M * (0 : ℝ)| = π / 2 ∧ twistSz |M * (0 : ℝ)| = 1 := by
      simp [slowAng, fastAng, twistSz]
    have hz := zeta_poisson_error rh (by linarith : 1 ≤ M) (β := 0) (B := 3.0 * Real.log (1 : ℝ) + 16.0)
      (by norm_num) (by norm_num) hC0 hC0
      rfl rfl (by simpa [slowAng] using hle0) (by simpa [fastAng] using hle0) (by
        rw [h0.1, h0.2.1, h0.2.2, Real.sqrt_one, div_one]
        have hmr := le_max_right ((2 / ((π / 2) * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((1 : ℝ) * (1 / (π / 2) + 3) / (2 * π))))
          (((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250))
        have hm1 := hmaj1; rw [Nat.cast_one, Real.log_one] at hm1
        have hstep := mul_le_mul_of_nonneg_left hmr (Real.sqrt_nonneg (2 * π))
        have havg : (((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250) +
          ((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250)) / 2 =
          ((2 / (π / 2)) * (0.66 + (1 / 2) * Real.log ((1 / (π / 2) + 4) / (2 * π))) + π) / (163 / 250) := by ring
        rw [havg, Real.log_one]; linarith only [hm1, hstep])
    have hp1 : principalWave M 1 0 = (M : ℂ) := by
      unfold principalWave; simp [Nat.totient_one]
    rw [hp1, mul_zero] at hz
    have hex := extraBudget_zero_le (d := 1) (by decide) (by decide) hM
    have hsqM : Real.sqrt M ≤ M / 10 ^ 8 := by rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith]
    rw [Real.log_one] at hz
    linarith [hz, hex, hsqM]
  have hS1_eq : (Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp M n : ℂ)) 0).re = ∑' n : ℕ, amp M n := by
    unfold Schar
    have : ∀ n : ℕ, (amp M n : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * e (n * (0 : ℝ)) = (amp M n : ℂ) := by
      intro n
      have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      rw [h1, mul_one, mul_zero, e_zero, mul_one]
    simp_rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hS4_eq : (Schar chi4Mod4 (fun n => (amp M n : ℂ)) 0).re = ∑' n : ℕ, (chi4Mod4 (n : ZMod 4)).re * amp M n := by
    unfold Schar
    have ha_nn : ∀ n : ℕ, 0 ≤ amp M n := fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
    have hs : Summable fun n : ℕ => (amp M n : ℂ) * chi4Mod4 (n : ZMod 4) * e (n * (0 : ℝ)) :=
      Summable.of_norm_bounded (amp_summable M hM0) fun n => by
        rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn n)]
        exact mul_le_of_le_one_right (ha_nn n) (DirichletCharacter.norm_le_one _ _)
    rw [Complex.re_tsum hs]; refine tsum_congr fun n => ?_; simp [e_zero, mul_comm]
  have hs4 : Summable fun n : ℕ => (chi4Mod4 (n : ZMod 4)).re * amp M n :=
    (amp_summable M hM0).of_norm_bounded fun n => by
      have ha_nn : 0 ≤ amp M n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
      exact mul_le_of_le_one_left ha_nn ((Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one _ _))
  have hle_pt : ∀ n : ℕ, amp1 M n ≤ (amp M n + (chi4Mod4 (n : ZMod 4)).re * amp M n) / 2 := by
    intro n; unfold amp1; rw [chi4Mod4_apply_nat]
    have ha0 : 0 ≤ amp M n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
    split_ifs <;> norm_num <;> linarith
  have hsum_le : ∑' n : ℕ, amp1 M n ≤ ((∑' n : ℕ, amp M n) + (∑' n : ℕ, (chi4Mod4 (n : ZMod 4)).re * amp M n)) / 2 := by
    rw [← (amp_summable M hM0).tsum_add hs4, ← tsum_div_const]
    exact (amp1_summable M hM0).tsum_le_tsum hle_pt (((amp_summable M hM0).add hs4).div_const 2)
  have hre1 : ∑' n : ℕ, amp M n ≤ 1.001 * M := by
    have := (Complex.abs_re_le_norm (Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp M n : ℂ)) 0 - (M : ℂ))).trans hzeta_bd
    rw [Complex.sub_re, hS1_eq, Complex.ofReal_re] at this; linarith [(abs_le.mp this).2]
  have hre4 : ∑' n : ℕ, (chi4Mod4 (n : ZMod 4)).re * amp M n ≤ 0.001 * M := by
    have := (Complex.abs_re_le_norm (Schar chi4Mod4 (fun n => (amp M n : ℂ)) 0)).trans hchi4_bd
    rw [hS4_eq] at this; linarith [(abs_le.mp this).2]
  linarith

private theorem parseval_waveMod1_pw {N : ℝ} (hN0 : 0 < N) (α : ℝ) :
    ((‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ) =
      ∑' z : ℕ × ℕ, (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
        e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α) := by
  have hs1 := amp1_summable N hN0
  have ha : Summable fun n => ‖(amp1 N n : ℂ)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg N _)] using hs1
  have he_conj : ∀ x : ℝ, starRingEnd ℂ (e x) = e (-x) := fun x => by
    unfold e; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have h1 : Summable fun n => ‖(amp1 N n : ℂ) * e (n * α)‖ := by simpa [norm_mul, abs_e] using ha
  have h2 : Summable fun n => ‖starRingEnd ℂ ((amp1 N n : ℂ) * e (n * α))‖ := by simpa [norm_mul, abs_e] using ha
  have hnsq : ((‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ) = waveMod1 N α * starRingEnd ℂ (waveMod1 N α) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnsq, show waveMod1 N α = expTsum (fun n => (amp1 N n : ℂ)) α from rfl, expTsum, Complex.conj_tsum,
    tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_congr fun z => ?_
  simp only [map_mul, he_conj]
  rw [show (((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α = (z.1 : ℝ) * α + -(z.2 * α) by push_cast; ring, e_add]
  ring

private theorem parseval_diag_tsum {N : ℝ} (hab : Summable fun z : ℕ × ℕ => ‖(amp1 N z.1 : ℂ)‖ * ‖(amp1 N z.2 : ℂ)‖) :
    (∑' z : ℕ × ℕ, if z.1 = z.2 then (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) else 0) =
      ∑' n : ℕ, ((amp1 N n) ^ 2 : ℂ) := by
  have hdiag : ∀ z : ℕ × ℕ, (if z.1 = z.2 then (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) else 0) =
      if z.1 = z.2 then ((amp1 N z.1) ^ 2 : ℂ) else 0 := fun ⟨i, j⟩ => by
    by_cases h : i = j
    · subst h; simp [pow_two]
    · simp [h]
  rw [tsum_congr hdiag]
  have hprod_sum : Summable fun z : ℕ × ℕ => if z.1 = z.2 then ((amp1 N z.1) ^ 2 : ℂ) else 0 :=
    hab.of_norm_bounded fun z => by
      by_cases h : z.1 = z.2
      · rw [ite_eq_left h, norm_pow, h, pow_two]
      · rw [ite_eq_right h, norm_zero]; positivity
  rw [hprod_sum.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single n (fun m hm => by simp [Ne.symm hm])]
  simp

private theorem parseval_hab {N : ℝ} (hN0 : 0 < N) :
    Summable fun z : ℕ × ℕ => ‖(amp1 N z.1 : ℂ)‖ * ‖(amp1 N z.2 : ℂ)‖ := by
  have hs1 := amp1_summable N hN0
  have ha : Summable fun n => ‖(amp1 N n : ℂ)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg N _)] using hs1
  exact ha.mul_of_nonneg ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem parseval_term_int (c₁ c₂ : ℂ) (i j : ℕ) :
    ∫ α in Set.Ioc (0 : ℝ) 1, c₁ * starRingEnd ℂ c₂ * e ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * α) =
      if i = j then c₁ * starRingEnd ℂ c₂ else 0 := by
  rw [setIntegral_const_mul_e_int]
  simp only [sub_eq_zero, Int.ofNat_inj]

private theorem parseval_swap_int {N : ℝ} (hab : Summable fun z : ℕ × ℕ => ‖(amp1 N z.1 : ℂ)‖ * ‖(amp1 N z.2 : ℂ)‖) :
    (∫ α in Set.Ioc (0 : ℝ) 1,
        ∑' z : ℕ × ℕ, (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
          e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α)) =
      ∑' z : ℕ × ℕ,
        ∫ α in Set.Ioc (0 : ℝ) 1,
          (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
            e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α) := by
  have hFint : ∀ z : ℕ × ℕ,
      Integrable (fun α : ℝ => (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
        e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun _ => (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
  have hsum_norm : Summable fun z : ℕ × ℕ =>
      ∫ α in Set.Ioc (0 : ℝ) 1, ‖(amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
        e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α)‖ :=
    hab.congr fun z => by simp [abs_e]
  exact (integral_tsum_of_summable_integral_norm hFint hsum_norm).symm

private theorem parseval_waveMod1 {N : ℝ} (hN0 : 0 < N) :
    ∫ α in Set.Ioc (0 : ℝ) 1, ‖waveMod1 N α‖ ^ 2 = ∑' n : ℕ, (amp1 N n) ^ 2 := by
  have hab := parseval_hab hN0
  have hI : ∫ α in Set.Ioc (0 : ℝ) 1, ((‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ) = ∑' n : ℕ, ((amp1 N n) ^ 2 : ℂ) := by
    have hpw : (fun α : ℝ => ((‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ)) =
        fun α => ∑' z : ℕ × ℕ, (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
          e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α) :=
      funext (parseval_waveMod1_pw hN0)
    rw [hpw, parseval_swap_int hab]
    have hterm : (fun z : ℕ × ℕ =>
        ∫ α in Set.Ioc (0 : ℝ) 1, (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) *
          e ((((z.1 : ℤ) - (z.2 : ℤ) : ℤ) : ℝ) * α)) =
        fun z => if z.1 = z.2 then (amp1 N z.1 : ℂ) * starRingEnd ℂ (amp1 N z.2 : ℂ) else 0 :=
      funext fun z => parseval_term_int _ _ z.1 z.2
    rw [hterm]
    exact parseval_diag_tsum hab
  have hre := congrArg Complex.re hI
  have hrhs : (∑' n : ℕ, ((amp1 N n) ^ 2 : ℂ)).re = ∑' n : ℕ, (amp1 N n) ^ 2 := by
    have : (fun n : ℕ => ((amp1 N n) ^ 2 : ℂ)) = fun n : ℕ => (((amp1 N n) ^ 2 : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hrhs] at hre
  rw [show (∫ α in Set.Ioc (0 : ℝ) 1, ((‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ α in Set.Ioc (0 : ℝ) 1, ‖waveMod1 N α‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_re] at hre
  exact hre

theorem energy_mod1_le (rh : RiemannHypothesis)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4Mod4.LFunction s = 0 → s.re = 1 / 2)
    {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    ∫ α in Set.Ioc (0 : ℝ) 1, ‖wave1 N α‖ ^ 2 ≤ 0.26 * N * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hs1 := amp1_summable N hN0
  have hparseval := parseval_waveMod1 hN0
  have hsq_pt : ∀ n : ℕ, (amp1 N n) ^ 2 ≤
      Real.log N * amp1 (N / 2) n + (1 / (2 * Real.exp 1)) * amp1 N n := by
    intro n
    by_cases h1 : n % 4 = 1
    · by_cases hn0 : n = 0
      · subst hn0; norm_num at h1
      have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hlog : Λ n ≤ Real.log N + (n : ℝ) / (2 * N) := by
        have h1' := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have h2' := Real.log_le_sub_one_of_pos (div_pos hnp (by linarith : 0 < 2 * N))
        rw [Real.log_div hnp.ne' (by linarith), Real.log_mul (by norm_num) hN0.ne'] at h2'
        linarith [Real.log_two_lt_d9]
      have hxe : ((n : ℝ) / N) * Real.exp (-((n : ℝ) / N)) ≤ 1 / Real.exp 1 := by
        have := Real.add_one_le_exp ((n : ℝ) / N - 1)
        rw [Real.exp_sub, sub_add_cancel] at this
        rw [Real.exp_neg]; field_simp [hN0.ne', (Real.exp_pos _).ne']
        have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos 1).le
        rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hN0.le
        rw [← mul_assoc, mul_div_cancel₀ _ hN0.ne'] at h3
        linarith only [h3]
      have ha_eq : amp1 N n = Λ n * Real.exp (-((n : ℝ) / N)) := by simp [amp1, amp, h1, neg_div]
      have ha2_eq : amp1 (N / 2) n = Λ n * Real.exp (-(2 * (n : ℝ) / N)) := by
        simp [amp1, amp, h1]; left; congr 1; field_simp [hN0.ne']
      rw [ha_eq, ha2_eq]
      have hL0 := vonMangoldt_nonneg (n := n)
      calc (Λ n * Real.exp (-((n : ℝ) / N))) ^ 2
          = Λ n * Λ n * Real.exp (-(2 * (n : ℝ) / N)) := by
              have hsqe : Real.exp (-((n : ℝ) / N)) ^ 2 = Real.exp (-(2 * (n : ℝ) / N)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              rw [mul_pow, hsqe]; ring
        _ ≤ Λ n * (Real.log N + (n : ℝ) / (2 * N)) * Real.exp (-(2 * (n : ℝ) / N)) := by gcongr
        _ = Real.log N * (Λ n * Real.exp (-(2 * (n : ℝ) / N))) +
            (1 / 2) * (((n : ℝ) / N) * Real.exp (-((n : ℝ) / N))) * (Λ n * Real.exp (-((n : ℝ) / N))) := by
              have : Real.exp (-(2 * (n : ℝ) / N)) = Real.exp (-((n : ℝ) / N)) * Real.exp (-((n : ℝ) / N)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [this]; ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (by
                have h := mul_le_mul_of_nonneg_left hxe (by norm_num : (0 : ℝ) ≤ 1 / 2)
                rw [show (1 / 2 : ℝ) * (1 / Real.exp 1) = 1 / (2 * Real.exp 1) by ring] at h
                exact h)
              (mul_nonneg hL0 (Real.exp_pos _).le))
    · simp [amp1, h1]
  have hmod1_e : ∫ α in Set.Ioc (0 : ℝ) 1, ‖waveMod1 N α‖ ^ 2 ≤ 0.253 * N * Real.log N := by
    rw [hparseval]
    have hs_sq : Summable fun n : ℕ => (amp1 N n) ^ 2 :=
      ((amp1_summable (N / 2) (by linarith)).mul_left (Real.log N) |>.add
        ((amp1_summable N hN0).mul_left (1 / (2 * Real.exp 1)))).of_nonneg_of_le
        (fun _ => sq_nonneg _) hsq_pt
    have ht := hs_sq.tsum_le_tsum hsq_pt
      (((amp1_summable (N / 2) (by linarith)).mul_left (Real.log N)).add
        ((amp1_summable N hN0).mul_left (1 / (2 * Real.exp 1))))
    rw [Summable.tsum_add (((amp1_summable (N / 2) (by linarith)).mul_left _))
        ((amp1_summable N hN0).mul_left _), tsum_mul_left, tsum_mul_left] at ht
    have hsum1 := weighted_mod1_sum_le rh grh4 (M := N / 2) (by linarith)
    have hsum2 := weighted_mod1_sum_le rh grh4 (M := N) (by linarith)
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hterm1 : Real.log N * ∑' n : ℕ, amp1 (N / 2) n ≤ Real.log N * (0.501 * (N / 2)) :=
      mul_le_mul_of_nonneg_left hsum1 (by linarith)
    have hterm2 : 1 / (2 * Real.exp 1) * ∑' n : ℕ, amp1 N n ≤ 0.1 * N := by
      have h1 := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 1 / (2 * Real.exp 1))
      have h2 : 1 / (2 * Real.exp 1) ≤ 1 / 5.4 := by gcongr; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 0.501 * N)
      linarith only [h1, h3, hN0]
    have hterm2' : 0.1 * N ≤ 0.0025 * N * Real.log N := by
      have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 0.0025 * N)
      linarith only [this, hN0]
    linarith only [ht, hterm1, hterm2, hterm2']
  have hdiff_pt : ∀ α : ℝ, ‖wave1 N α‖ ^ 2 ≤ 1.01 * ‖waveMod1 N α‖ ^ 2 + 101 * (2 * Real.log N) ^ 2 := by
    intro α
    have hd := norm_waveMod1_sub_wave1 hn α
    have ht : ‖wave1 N α‖ ≤ ‖waveMod1 N α‖ + 2 * Real.log N := by
      have := norm_sub_le (waveMod1 N α) (waveMod1 N α - wave1 N α)
      rw [sub_sub_cancel] at this; linarith
    have hsq := sq_le_sq' (by linarith [norm_nonneg (wave1 N α), norm_nonneg (waveMod1 N α)]) ht
    nlinarith [sq_nonneg (0.1 * ‖waveMod1 N α‖ - 10 * (2 * Real.log N))]
  have hcm := continuous_waveMod1 N hN0
  have hc1 := continuous_wave1 N hN0
  have hint1 : IntegrableOn (fun α : ℝ => 1.01 * ‖waveMod1 N α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
    ((hcm.norm.pow 2).const_mul 1.01).integrableOn_Ioc
  have hint2 : IntegrableOn (fun _ : ℝ => 101 * (2 * Real.log N) ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
    continuous_const.integrableOn_Ioc
  have hint := setIntegral_mono_on
    ((hc1.norm.pow 2).integrableOn_Ioc (a := 0) (b := 1))
    (hint1.add hint2)
    measurableSet_Ioc (fun α _ => hdiff_pt α)
  change ∫ α in Set.Ioc (0 : ℝ) 1, ‖wave1 N α‖ ^ 2 ≤
    ∫ α in Set.Ioc (0 : ℝ) 1, (1.01 * ‖waveMod1 N α‖ ^ 2 + 101 * (2 * Real.log N) ^ 2) at hint
  rw [integral_add hint1 hint2, integral_const_mul, setIntegral_const, smul_eq_mul] at hint
  simp only [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_mul] at hint
  have hL_le : Real.log N ≤ 2 * Real.sqrt N := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN0)
    rw [Real.log_sqrt hN0.le] at this; linarith
  have hL2_le : 101 * (2 * Real.log N) ^ 2 ≤ 0.001 * N * Real.log N := by
    have h1 : Real.log N ≤ 2 * (N / 10 ^ 9) := by
      have hsqN : Real.sqrt N ≤ N / 10 ^ 9 := by rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith]
      linarith only [hL_le, hsqN]
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith only [hL] : 0 ≤ 404 * Real.log N)
    have hstep : 404 * (2 * (N / 10 ^ 9)) ≤ 0.001 * N := by linarith only [hN0]
    have hmul2 := mul_le_mul_of_nonneg_right hstep (by linarith only [hL] : 0 ≤ Real.log N)
    rw [show 101 * (2 * Real.log N) ^ 2 = Real.log N * (404 * Real.log N) by ring]
    linarith only [hmul, hmul2]
  have h101 := mul_le_mul_of_nonneg_left hmod1_e (by norm_num : (0 : ℝ) ≤ 1.01)
  have hprod_nn : 0 ≤ N * Real.log N := mul_nonneg hN0.le (by linarith only [hL])
  linarith only [hint, h101, hL2_le, hprod_nn]

/-! ### 4. Minor-Arc `extraBudget` and `L³` Integral Bounds -/

private theorem Kof_le_100 (N : ℝ) : Kof N ≤ 100 := by
  unfold Kof; split_ifs <;> norm_num

private theorem minor_sq_tau_le {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    Real.sqrt (minorOrder1 N) ≤ 0.01 * (N / minorOrder1 N) := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  set τ := minorOrder1 N
  have hτ_pos : 0 < τ := mul_pos (sq_pos_of_pos (Kof_pos N)) (pow_pos hL0 4)
  have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
    l3_exp_anti (by norm_num) hL
  have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
    exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1' : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he))
  have hp12 : (Real.log N) ^ 12 ≤ (41.44 ^ 3 / 996000000) ^ 4 * N ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) h1' 4
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h4
    have hN2 : Real.exp ((4 : ℕ) * (Real.log N / 2)) = N ^ 2 := by
      rw [show ((4 : ℕ) : ℝ) * (Real.log N / 2) = (2 : ℕ) * Real.log N by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hN0]
    rwa [hN2] at h4
  have hτ3 : τ ^ 3 ≤ 0.0001 * N ^ 2 := by
    have hτu : τ ≤ 100 ^ 2 * (Real.log N) ^ 4 := by
      dsimp [τ, minorOrder1]
      have hKsq : (Kof N) ^ 2 ≤ 100 ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self (Kof_pos N).le (Kof_le_100 N)
      exact mul_le_mul_of_nonneg_right hKsq (pow_nonneg hL0.le 4)
    have h3 := pow_le_pow_left₀ hτ_pos.le hτu 3
    rw [mul_pow, show ((Real.log N) ^ 4) ^ 3 = (Real.log N) ^ 12 by ring] at h3
    have hc : (100 ^ 2 : ℝ) ^ 3 * (41.44 ^ 3 / 996000000) ^ 4 ≤ 0.0001 := by norm_num
    have hstep := mul_le_mul_of_nonneg_left hp12 (by norm_num : (0 : ℝ) ≤ (100 ^ 2) ^ 3)
    have hstep2 := mul_le_mul_of_nonneg_right hc (sq_nonneg N)
    linarith only [h3, hstep, hstep2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hτ_pos)]
  have : τ * τ ^ 2 = τ ^ 3 := by ring
  linarith only [hτ3, this]

private theorem minor_tau_ratio_le {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    4000 * Real.sqrt (minorOrder1 N) * (Real.log N) ^ 3 ≤ 0.0005 * N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  set τ := minorOrder1 N
  have hN_half : N = Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := by
    rw [← Real.exp_add]; ring_nf; exact (Real.exp_log hN0).symm
  have hsqτ_le : Real.sqrt τ ≤ 100 * (Real.log N) ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    dsimp [τ, minorOrder1]
    have hKsq : (Kof N) ^ 2 ≤ 100 ^ 2 := by
      rw [pow_two, pow_two]; exact mul_self_le_mul_self (Kof_pos N).le (Kof_le_100 N)
    have hprod' := mul_le_mul_of_nonneg_right hKsq (pow_nonneg hL0.le 4)
    have hrhs : (100 * (Real.log N) ^ 2) ^ 2 = 100 ^ 2 * (Real.log N) ^ 4 := by ring
    linarith only [hprod', hrhs]
  have hL5 : (Real.log N) ^ 5 ≤ 10 ^ (-9 : ℤ) * N := by
    have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
      l3_exp_anti (by norm_num) hL
    have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
      exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1' : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) :=
      (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he))
    have h2' : (Real.log N) ^ 2 ≤ (41.44 ^ 2 / 996000000) * Real.exp (Real.log N / 2) := by
      have h41 : 41.44 * (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log N))
        rw [show Real.log N * Real.log N ^ 2 = Real.log N ^ 3 by ring] at this
        exact this
      linarith only [h41, h1']
    have hmul := mul_le_mul h1' h2' (sq_nonneg _) (by positivity)
    have hc : (41.44 ^ 3 / 996000000) * (41.44 ^ 2 / 996000000) ≤ (10 : ℝ) ^ (-9 : ℤ) := by norm_num
    have hstep := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos (Real.log N / 2)).le (Real.exp_pos (Real.log N / 2)).le)
    have hlhs : (Real.log N) ^ 3 * (Real.log N) ^ 2 = (Real.log N) ^ 5 := by ring
    have hrhs : (41.44 ^ 3 / 996000000 * Real.exp (Real.log N / 2)) * (41.44 ^ 2 / 996000000 * Real.exp (Real.log N / 2)) =
        (41.44 ^ 3 / 996000000 * (41.44 ^ 2 / 996000000)) * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := by ring
    calc (Real.log N) ^ 5 = (Real.log N) ^ 3 * (Real.log N) ^ 2 := by ring
      _ ≤ (41.44 ^ 3 / 996000000 * Real.exp (Real.log N / 2)) * (41.44 ^ 2 / 996000000 * Real.exp (Real.log N / 2)) := hmul
      _ = (41.44 ^ 3 / 996000000 * (41.44 ^ 2 / 996000000)) * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := by ring
      _ ≤ (10 : ℝ) ^ (-9 : ℤ) * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := hstep
      _ = (10 : ℝ) ^ (-9 : ℤ) * N := by rw [← hN_half]
  have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqτ_le (by norm_num : (0 : ℝ) ≤ 4000)) (pow_nonneg hL0.le 3)
  have hpow : 4000 * (100 * (Real.log N) ^ 2) * (Real.log N) ^ 3 = 400000 * (Real.log N) ^ 5 := by ring
  rw [show (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 by norm_num] at hL5
  linarith only [hstep, hpow, hL5, hN0]

private theorem minor_N_div_tau_ge {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    10 ^ 6 ≤ N / minorOrder1 N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  set τ := minorOrder1 N
  have hτ_pos : 0 < τ := by dsimp [τ, minorOrder1]; positivity [Kof_pos N]
  have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
    l3_exp_anti (by norm_num) hL
  have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
    exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNeq : N = Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := by
    rw [← Real.exp_add]; ring_nf; exact (Real.exp_log hN0).symm
  have hτN : 10 ^ 6 * τ ≤ N := by
    by_cases h53 : Real.log N < 53
    · have hK45 : Kof N ≤ 45 := by unfold Kof; split_ifs <;> norm_num at *; linarith
      have h1 : (Real.log N) ^ 3 ≤ 0.0001 * Real.exp (Real.log N / 2) := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he))
        nlinarith [Real.exp_pos (Real.log N / 2)]
      have h2 : 10 ^ 6 * 45 ^ 2 * 53 ≤ Real.exp (Real.log N / 2) * 10000 := by
        have : (996000000 : ℝ) ≤ Real.exp (Real.log N / 2) := he.trans (Real.exp_le_exp.mpr (by linarith))
        linarith
      have hKsq : (Kof N) ^ 2 ≤ 45 ^ 2 := by nlinarith [Kof_pos N]
      have : τ ≤ 45 ^ 2 * 53 * (Real.log N) ^ 3 := by
        dsimp [τ, minorOrder1]
        have ha := mul_le_mul_of_nonneg_right hKsq hL0.le
        have hb : (Kof N) ^ 2 * Real.log N ≤ 45 ^ 2 * 53 := by nlinarith
        have hc := mul_le_mul_of_nonneg_right hb (pow_nonneg hL0.le 3)
        linarith
      rw [hNeq]; nlinarith [Real.exp_pos (Real.log N / 2)]
    · have hL53 : 53 ≤ Real.log N := le_of_not_gt h53
      have hsc53 : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 53 ^ 3 / Real.exp (53 / 2) :=
        l3_exp_anti (by norm_num) hL53
      have he53 : (322700000000 : ℝ) ≤ Real.exp (53 / 2) :=
        exp_ge_pow_taylor _ 26 0.5 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h1 : (Real.log N) ^ 3 ≤ Real.exp (Real.log N / 2) / 2000000 := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc53.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he53))
        nlinarith [Real.exp_pos (Real.log N / 2)]
      have h2 : 10 ^ 6 * 100 ^ 2 * Real.log N ≤ 2000000 * Real.exp (Real.log N / 2) := by
        have hsub := Real.log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0 : ℝ) < 53))
        have heN : (322700000000 : ℝ) * (Real.log N / 53) ≤ Real.exp (Real.log N / 2) := by
          have hlin : Real.log (322700000000 * (Real.log N / 53)) ≤ Real.log N / 2 := by
            rw [Real.log_mul (by norm_num) (by positivity)]
            have hc : Real.log (322700000000 : ℝ) ≤ 53 / 2 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]; exact he53
            linarith
          have := Real.exp_le_exp.mpr hlin; rwa [Real.exp_log (by positivity)] at this
        nlinarith
      have hK_le : Kof N ≤ 100 := Kof_le_100 N
      have hτ_le : τ ≤ 100 ^ 2 * (Real.log N) ^ 4 := by
        dsimp [τ, minorOrder1]
        exact mul_le_mul (pow_le_pow_left₀ (Kof_pos N).le hK_le 2) le_rfl (by positivity) (by positivity)
      rw [hNeq]; nlinarith [Real.exp_pos (Real.log N / 2)]
  exact (le_div_iff₀ hτ_pos).mpr hτN

private theorem minor_log_4tau_bounds {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    let τ := minorOrder1 N
    Real.log (4 * τ) ≤ 22 + 4 * Real.log (Kof N / 15) + 4 * Real.log (Real.log N / 41.44) ∧
    Real.log (4 * τ) * Real.log N / τ ≤ 0.00000138 ∧
    Real.log N / τ ≤ 0.0000000625 := by
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hK15 : (15 : ℝ) ≤ Kof N := by unfold Kof; split_ifs <;> norm_num
  set τ := minorOrder1 N
  have hτ_pos : 0 < τ := by dsimp [τ, minorOrder1]; positivity [Kof_pos N]
  have hlog_4τ_le : Real.log (4 * τ) ≤ 22 + 4 * Real.log (Kof N / 15) + 4 * Real.log (Real.log N / 41.44) := by
    have hfac : 4 * τ = (4 * 15 ^ 2 * 41.44 ^ 4) * (Kof N / 15) ^ 2 * (Real.log N / 41.44) ^ 4 := by
      dsimp [τ, minorOrder1]; ring
    rw [hfac, Real.log_mul (by positivity [Kof_pos N]) (by positivity),
      Real.log_mul (by norm_num) (by positivity [Kof_pos N]),
      Real.log_pow, Real.log_pow]
    have hc : Real.log (4 * 15 ^ 2 * 41.44 ^ 4 : ℝ) ≤ 22 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 22 22 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hK0 : 0 ≤ Real.log (Kof N / 15) := Real.log_nonneg (by linarith)
    linarith
  refine ⟨hlog_4τ_le, ?_, ?_⟩
  · have hKL : 0 ≤ Real.log (Kof N / 15) := Real.log_nonneg (by linarith)
    have hLL : 0 ≤ Real.log (Real.log N / 41.44) := Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact hL)
    have h1 : Real.log (Kof N / 15) ≤ Kof N / 15 - 1 := Real.log_le_sub_one_of_pos (by linarith [Kof_pos N])
    have h2 : Real.log (Real.log N / 41.44) ≤ Real.log N / 41.44 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hK_bd : (1 : ℝ) ≤ Kof N / 15 := by linarith
    have hL_bd : (1 : ℝ) ≤ Real.log N / 41.44 := by rw [one_le_div (by norm_num)]; exact hL
    have hnum : Real.log (4 * τ) ≤ 22 * (Kof N / 15) * (Real.log N / 41.44) := by
      nlinarith [hlog_4τ_le, mul_nonneg (sub_nonneg.mpr hK_bd) (sub_nonneg.mpr hL_bd)]
    have hτ_eq : τ = (15 ^ 2 * 41.44 ^ 4) * (Kof N / 15) ^ 2 * (Real.log N / 41.44) ^ 4 := by
      dsimp [τ, minorOrder1]; ring
    calc Real.log (4 * τ) * Real.log N / τ
        = Real.log (4 * τ) * Real.log N / ((15 ^ 2 * 41.44 ^ 4) * (Kof N / 15) ^ 2 * (Real.log N / 41.44) ^ 4) := by rw [← hτ_eq]
      _ ≤ (22 * (Kof N / 15) * (Real.log N / 41.44)) * (41.44 * (Real.log N / 41.44)) /
          ((15 ^ 2 * 41.44 ^ 4) * (Kof N / 15) ^ 2 * (Real.log N / 41.44) ^ 4) := by
          gcongr; linarith [show 41.44 * (Real.log N / 41.44) = Real.log N by ring]
      _ = (22 / (15 ^ 2 * 41.44 ^ 3)) / ((Kof N / 15) * (Real.log N / 41.44) ^ 2) := by
          have : Kof N / 15 ≠ 0 := by linarith
          have : Real.log N / 41.44 ≠ 0 := by linarith
          field_simp
      _ ≤ (22 / (15 ^ 2 * 41.44 ^ 3)) / 1 := by
          gcongr; nlinarith
      _ ≤ 0.00000138 := by norm_num
  · have hτ_ge : 15 ^ 2 * 41.44 ^ 3 * Real.log N ≤ τ := by
      dsimp [τ, minorOrder1]
      have h1 : (41.44 : ℝ) ^ 3 ≤ (Real.log N) ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
      have h2 : (15 : ℝ) ^ 2 ≤ (Kof N) ^ 2 := pow_le_pow_left₀ (by norm_num) hK15 2
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 hL0.le
      linarith
    rw [div_le_iff₀ hτ_pos]; nlinarith

private theorem minor_extra_le {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    (hord : (q₁ : ℝ) ≤ minorOrder1 N) {β : ℝ} (hβ : |β| ≤ 1 / (minorOrder1 N * q₁)) :
    let D (q : ℕ) := (Real.log q / Real.log 2) * (1 + Real.log N)
    ((D q₁ + Real.sqrt q₁ * (extraBudget q₁ N (N * β) + D q₁)) +
     (D q₂ + Real.sqrt q₂ * (extraBudget q₂ N (N * β) + D q₂))) / 2 ≤ 0.0025 * N / Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hK15 : (15 : ℝ) ≤ Kof N := by unfold Kof; split_ifs <;> norm_num
  set τ := minorOrder1 N
  have hτ_pos : 0 < τ := by dsimp [τ, minorOrder1]; positivity [Kof_pos N]
  have hq2_le : (q₂ : ℝ) ≤ 4 * τ := by
    have := (by exact_mod_cast hrel : (q₂ : ℝ) ≤ 4 * (q₁ : ℝ)); linarith
  have hq1_le : (q₁ : ℝ) ≤ 4 * τ := by linarith
  have h4τ_ge : (1 : ℝ) ≤ 4 * τ := by dsimp [τ, minorOrder1]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41.44) hL 4]
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_pow_taylor 0.69 0 0.69 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl5 : (1.6 : ℝ) ≤ Real.log 5 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_pow_taylor 1.6 1 0.6 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD_le : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 4 * τ →
      (Real.log q / Real.log 2) * (1 + Real.log N) ≤ 2 * Real.log (4 * τ) * (1 + Real.log N) := by
    intro q hq hql
    have hlogq : Real.log (q : ℝ) ≤ Real.log (4 * τ) := Real.log_le_log (by exact_mod_cast hq) hql
    have : Real.log (q : ℝ) / Real.log 2 ≤ 2 * Real.log (4 * τ) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith [Real.log_nonneg h4τ_ge]
    exact mul_le_mul_of_nonneg_right this (by linarith)
  obtain ⟨hlog_4τ_le, hlog_ratio, hL_ratio⟩ := minor_log_4tau_bounds hn
  have hsz_bd : twistSz |N * β| ≤ 1 + 2 * π * N / (τ * q₁) := by
    have habs : |N * β| ≤ N / (τ * q₁) := by
      rw [abs_mul, abs_of_pos hN0]
      exact (mul_le_mul_of_nonneg_left hβ hN0.le).trans_eq (by ring)
    calc twistSz |N * β| = Real.sqrt (1 + (2 * π * |N * β|) ^ 2) := rfl
      _ ≤ 1 + 2 * π * |N * β| := by
          rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith [Real.pi_pos, abs_nonneg (N * β)] ]
      _ ≤ 1 + 2 * π * (N / (τ * q₁)) := by gcongr
      _ = _ := by ring
  have hN_tau : 10 ^ 6 ≤ N / τ := minor_N_div_tau_ge hn
  have hterm : ∀ (q : ℕ) (m : ℝ), 0 < q → (q = q₁ ∨ q = q₂) → 0 < m → Real.sqrt q ≤ m * Real.sqrt q₁ →
      (Real.log q / Real.log 2) * (1 + Real.log N) +
        Real.sqrt q * (extraBudget q N (N * β) + (Real.log q / Real.log 2) * (1 + Real.log N)) ≤
      (m * 0.00132 + 0.0005) * N / Real.log N := by
    intro q m hq hqcases hm0 hq_sq
    have hql : (q : ℝ) ≤ 4 * τ := by rcases hqcases with rfl | rfl <;> linarith
    have hq_sq_tau : Real.sqrt q ≤ 2 * Real.sqrt τ :=
      (Real.sqrt_le_sqrt hql).trans_eq (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
    have hDq := hD_le q hq hql
    have hlog_q : Real.log (q : ℝ) ≤ Real.log (4 * τ) := Real.log_le_log (by exact_mod_cast hq) hql
    have hDNq : DN q ≤ 10 * Real.log (4 * τ) + 8 := (DN_le_10log hq).trans (by linarith)
    have hBPq : Real.log (BP q 0 / 0.355) / Real.log 5 ≤ 7 * Real.log (4 * τ) + 25 := by
      have h1 : BP q 0 / 0.355 ≤ (10 : ℝ) ^ 17 * (q : ℝ) ^ 10 := by
        unfold BP
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hqp : (q : ℝ) ^ 9 * ((q : ℝ) + 1) ≤ 2 * (q : ℝ) ^ 10 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) 9]
        have hc : 1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355 * 2 ≤ (10 : ℝ) ^ 17 := by norm_num
        calc 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) * (|0| + 22) * (1.25 * (|0| + 11)) ^ (10 : ℕ) / 0.355
            = (1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355) * ((q : ℝ) ^ 9 * ((q : ℝ) + 1)) := by ring
          _ ≤ (1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355) * (2 * (q : ℝ) ^ 10) := by
              exact mul_le_mul_of_nonneg_left hqp (by norm_num)
          _ ≤ (10 : ℝ) ^ 17 * (q : ℝ) ^ 10 := by
              have := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith : (0 : ℝ) ≤ q) 10); linarith
      have hl1 := Real.log_le_log (by unfold BP; positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl1
      have h10 : Real.log (10 : ℝ) ≤ 2.35 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        exact exp_ge_pow_taylor 2.35 2 0.35 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hbl : Real.log (BP q 0 / 0.355) ≤ 40 + 10 * Real.log (4 * τ) := by
        have h17 : (17 : ℝ) * Real.log (10 : ℝ) ≤ 40 := by linarith only [h10]
        have h10q : (10 : ℝ) * Real.log (q : ℝ) ≤ 10 * Real.log (4 * τ) := by linarith only [hlog_q]
        push_cast at hl1
        linarith only [hl1, h17, h10q]
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have h1' := mul_le_mul_of_nonneg_left hl5 (by linarith only [Real.log_nonneg h4τ_ge] : 0 ≤ 7 * Real.log (4 * τ) + 25)
      linarith only [hbl, h1', Real.log_nonneg h4τ_ge]
    have hlog_tz : ‖Complex.log (N : ℂ) - Complex.log (twistRate (N * β))‖ ≤ 2 * Real.log N + 10 := by
      have h1 : ‖Complex.log (N : ℂ)‖ = Real.log N := by
        rw [← Complex.ofReal_log hN0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0.le]
      have h2 : ‖Complex.log (twistRate (N * β))‖ ≤ Real.log (twistSz |N * β|) + π := by
        have hre : (Complex.log (twistRate (N * β))).re = Real.log ‖twistRate (N * β)‖ := Complex.log_re _
        have him : |(Complex.log (twistRate (N * β))).im| ≤ π := by
          rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
        have hns := norm_twistRate_eq (N * β)
        have hnn : 0 ≤ Real.log ‖twistRate (N * β)‖ := Real.log_nonneg (twist_norm_bounds _).1
        have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (twistRate (N * β)))
        rw [hre, hns] at htri; rw [abs_of_nonneg (hns ▸ hnn)] at htri; linarith only [htri, him]
      have htz_N : twistSz |N * β| ≤ 7 * N := by
        have h1' : 1 ≤ τ * q₁ := by
          have : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
          have hτ_big : (15 : ℝ) ^ 2 * 41.44 ^ 4 ≤ τ := by
            dsimp [τ, minorOrder1]
            have ha := mul_le_mul (pow_le_pow_left₀ (by norm_num) hK15 2) (pow_le_pow_left₀ (by norm_num) hL 4) (by positivity) (by positivity)
            linarith only [ha]
          have hτ1 : 1 ≤ τ := by linarith only [hτ_big]
          exact one_le_mul_of_one_le_of_one_le hτ1 this
        have hdiv : N / (τ * q₁) ≤ N := div_le_self hN0.le h1'
        have hmul : 2 * π * N / (τ * q₁) = 2 * π * (N / (τ * q₁)) := mul_div_assoc _ _ _
        have h2p : 2 * π * (N / (τ * q₁)) ≤ 2 * π * N := mul_le_mul_of_nonneg_left hdiv (by positivity)
        have h6 : 2 * π * N ≤ 6.3 * N := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6]) hN0.le
        linarith only [hsz_bd, hmul, h2p, h6, hn]
      have hl_tz : Real.log (twistSz |N * β|) ≤ Real.log N + 2 := by
        refine (Real.log_le_log (lt_of_lt_of_le zero_lt_one (by rw [← norm_twistRate_eq]; exact (twist_norm_bounds _).1)) htz_N).trans ?_
        rw [Real.log_mul (by norm_num) hN0.ne']
        have : Real.log (7 : ℝ) ≤ 2 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          exact exp_ge_pow_taylor 2 2 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [this]
      exact (norm_sub_le _ _).trans (by linarith only [h1, h2, hl_tz, Real.pi_lt_d6])
    -- Left integral term!
    have hleft_bd : Real.sqrt q * (contourBudget (DN q) N (N * β) / (2 * π)) ≤ m * 0.00132 * N / Real.log N := by
      unfold contourBudget leftCoeff
      have hlc : 2 / Real.log 2 + 4.8 ≤ 7.7 := by
        have : 2 / Real.log 2 ≤ 2 / 0.69 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2
        linarith only [this]
      have hDN_nn : 0 ≤ DN q := by
        unfold DN; apply Real.log_nonneg
        have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
        rw [le_div_iff₀ (by norm_num)]
        have hp9 : (1 : ℝ) ≤ (q : ℝ) ^ 9 := one_le_pow₀ hq1r
        have hq2 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith only [hq1r]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp9 (by norm_num : (0 : ℝ) ≤ 512)) (by linarith only [hq1r] : (0 : ℝ) ≤ (q : ℝ) + 1)
        linarith only [this, mul_le_mul_of_nonneg_left hq2 (by norm_num : (0 : ℝ) ≤ 512)]
      have hfac1 : (2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) ≤ 7.7 * (20 * Real.log (4 * τ) + 93) :=
        mul_le_mul hlc (by linarith only [hDNq]) (by linarith only [hDN_nn]) (by norm_num)
      have htz_eq := norm_twistRate_eq (N * β)
      have hgap_inv : 1 / gapAngle (twistRate (N * β)) ≤ twistSz |N * β| := by
        rw [← htz_eq]
        exact (div_le_iff₀ (gapAngle_pos' _)).mpr (by
          have := inverse_norm_le_gap (N * β)
          have hpos : 0 < ‖twistRate (N * β)‖ := lt_of_lt_of_le zero_lt_one (twist_norm_bounds _).1
          rw [div_le_iff₀ hpos] at this; linarith)
      have hsz_q : Real.sqrt q * twistSz |N * β| ≤ m * (6.3 * N / τ) := by
        have h1 : Real.sqrt q * (1 + 2 * π * N / (τ * q₁)) ≤ m * Real.sqrt q₁ * (1 + 2 * π * N / (τ * q₁)) := by gcongr
        have h2 : Real.sqrt q₁ * (1 + 2 * π * N / (τ * q₁)) =
            Real.sqrt q₁ + 2 * π * (N / τ) / Real.sqrt q₁ := by
          have hsp : 0 < Real.sqrt q₁ := Real.sqrt_pos.mpr (by exact_mod_cast hq₁)
          have hqsq : Real.sqrt q₁ * Real.sqrt q₁ = (q₁ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hterm1 : Real.sqrt q₁ / (q₁ : ℝ) = 1 / Real.sqrt q₁ := by
            rw [div_eq_div_iff (by exact_mod_cast hq₁.ne') hsp.ne', one_mul, hqsq]
          calc Real.sqrt q₁ * (1 + 2 * π * N / (τ * q₁))
              = Real.sqrt q₁ + 2 * π * (N / τ) * (Real.sqrt q₁ / q₁) := by ring
            _ = Real.sqrt q₁ + 2 * π * (N / τ) * (1 / Real.sqrt q₁) := by rw [hterm1]
            _ = Real.sqrt q₁ + 2 * π * (N / τ) / Real.sqrt q₁ := by ring
        have hq1_ge : (1 : ℝ) ≤ Real.sqrt q₁ := by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hq₁
        have hq1_le' : Real.sqrt q₁ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hord
        have hsqτ : Real.sqrt τ ≤ 0.01 * (N / τ) := minor_sq_tau_le hn
        have hterm1 : Real.sqrt q₁ ≤ 0.01 * (N / τ) := by linarith only [hq1_le', hsqτ]
        have hterm2 : 2 * π * (N / τ) / Real.sqrt q₁ ≤ 2 * π * (N / τ) :=
          div_le_self (by positivity) hq1_ge
        have hpi' : 2 * π * (N / τ) ≤ 6.29 * (N / τ) :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6]) (by positivity)
        have hbase : Real.sqrt q₁ * (1 + 2 * π * N / (τ * q₁)) ≤ 6.3 * N / τ := by
          rw [h2, show 6.3 * N / τ = 6.3 * (N / τ) by ring]
          linarith only [hterm1, hterm2, hpi', div_pos hN0 hτ_pos]
        calc Real.sqrt q * twistSz |N * β| ≤ Real.sqrt q * (1 + 2 * π * N / (τ * q₁)) := by gcongr
          _ ≤ m * (Real.sqrt q₁ * (1 + 2 * π * N / (τ * q₁))) := by rw [← mul_assoc]; exact h1
          _ ≤ m * (6.3 * N / τ) := mul_le_mul_of_nonneg_left hbase hm0.le
      have hratio_sq : (Real.sqrt (twistSz |N * β|) + Real.sqrt N) * N ^ (-(1 / 2) : ℝ) ≤ 1.01 := by
        rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, add_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN0).ne']
        have htz_N : twistSz |N * β| ≤ 0.0001 * N := by
          have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
          have h2 : N / (τ * q₁) ≤ N / τ :=
            div_le_div_of_nonneg_left hN0.le hτ_pos (le_mul_of_one_le_right hτ_pos.le h1)
          have hτ_ge : (15 : ℝ) ^ 2 * 41.44 ^ 4 ≤ τ := by
            dsimp [τ, minorOrder1]
            exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hK15 2) (pow_le_pow_left₀ (by norm_num) hL 4) (by norm_num) (by positivity)
          have h4 : 2 * π + 1 ≤ 0.0001 * τ := by linarith only [hτ_ge, Real.pi_lt_d6]
          have hstep1 : 2 * π * N / (τ * q₁) ≤ 2 * π * (N / τ) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left h2 (by linarith only [Real.pi_pos])
          have hstep2 : 1 + 2 * π * (N / τ) ≤ (2 * π + 1) * (N / τ) := by linarith only [hN_tau]
          have hstep3 : (2 * π + 1) * (N / τ) ≤ 0.0001 * τ * (N / τ) :=
            mul_le_mul_of_nonneg_right h4 (div_pos hN0 hτ_pos).le
          have hstep4 : 0.0001 * τ * (N / τ) = 0.0001 * N := by field_simp [hτ_pos.ne']
          linarith only [hsz_bd, hstep1, hstep2, hstep3, hstep4]
        have : Real.sqrt (twistSz |N * β|) * (Real.sqrt N)⁻¹ ≤ 0.01 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hN0),
            ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.01), ← Real.sqrt_mul (by norm_num) N]
          exact Real.sqrt_le_sqrt (by rw [show (0.01 : ℝ) ^ 2 * N = 0.0001 * N by ring]; exact htz_N)
        linarith only [this]
      have hsq2p : Real.sqrt (2 * π) / (2 * π) * 2 = 2 / Real.sqrt (2 * π) := by
        have hsp : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by linarith only [Real.pi_pos])
        have hsq : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt (by linarith only [Real.pi_pos])
        rw [div_mul_eq_mul_div, div_eq_div_iff (by intro h; linarith only [Real.pi_pos, h]) hsp.ne']
        calc Real.sqrt (2 * π) * 2 * Real.sqrt (2 * π) = 2 * (Real.sqrt (2 * π) * Real.sqrt (2 * π)) := by ring
          _ = 2 * (2 * π) := by rw [hsq]
      have h2sq : 2 / Real.sqrt (2 * π) ≤ 0.8 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [Real.pi_pos]))]
        have : (2.5 : ℝ) ≤ Real.sqrt (2 * π) := by
          rw [Real.le_sqrt (by norm_num) (by linarith only [Real.pi_pos])]; linarith only [Real.pi_gt_d6]
        linarith only [this]
      calc Real.sqrt q * ((2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) * Real.sqrt (2 * π) *
            (Real.sqrt ‖twistRate (N * β)‖ + Real.sqrt N) * N ^ (-(1 / 2) : ℝ) * (2 / gapAngle (twistRate (N * β))) / (2 * π))
          = ((2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6)) *
            (Real.sqrt (2 * π) / (2 * π) * 2) *
            ((Real.sqrt (twistSz |N * β|) + Real.sqrt N) * N ^ (-(1 / 2) : ℝ)) *
            (Real.sqrt q * (1 / gapAngle (twistRate (N * β)))) := by rw [htz_eq]; ring
        _ ≤ (7.7 * (20 * Real.log (4 * τ) + 93)) * 0.8 * 1.01 * (m * (6.3 * N / τ)) := by
            rw [hsq2p]
            have hqgap : Real.sqrt q * (1 / gapAngle (twistRate (N * β))) ≤ m * (6.3 * N / τ) :=
              (mul_le_mul_of_nonneg_left hgap_inv (Real.sqrt_nonneg _)).trans hsz_q
            have h1nn : 0 ≤ (2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) := by
              have hl2p : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
              have : 0 ≤ 2 * (DN q + 37) + 2.6 := by linarith only [hDN_nn]
              exact mul_nonneg (by positivity) this
            have h12 : ((2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6)) * (2 / Real.sqrt (2 * π)) ≤
                (7.7 * (20 * Real.log (4 * τ) + 93)) * 0.8 :=
              mul_le_mul hfac1 h2sq (by positivity) (by linarith only [Real.log_nonneg h4τ_ge])
            have h123 : ((2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6)) * (2 / Real.sqrt (2 * π)) *
                ((Real.sqrt (twistSz |N * β|) + Real.sqrt N) * N ^ (-(1 / 2) : ℝ)) ≤
                (7.7 * (20 * Real.log (4 * τ) + 93)) * 0.8 * 1.01 :=
              mul_le_mul h12 hratio_sq (by positivity) (by linarith only [Real.log_nonneg h4τ_ge])
            exact mul_le_mul h123 hqgap (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg zero_le_one (gapAngle_pos' _).le))
              (by linarith only [Real.log_nonneg h4τ_ge])
        _ = m * (7.7 * 0.8 * 1.01 * 6.3 * ((20 * Real.log (4 * τ) + 93) * Real.log N / τ) * (N / Real.log N)) := by
            field_simp [hL0.ne', hτ_pos.ne']
        _ ≤ m * (0.00132 * (N / Real.log N)) := by
            refine mul_le_mul_of_nonneg_left ?_ hm0.le
            have hc' : (20 * Real.log (4 * τ) + 93) * Real.log N / τ ≤ 20 * 0.00000138 + 93 * 0.0000000625 := by
              rw [show (20 * Real.log (4 * τ) + 93) * Real.log N / τ =
                20 * (Real.log (4 * τ) * Real.log N / τ) + 93 * (Real.log N / τ) by ring]
              linarith only [hlog_ratio, hL_ratio]
            have hmul := mul_le_mul_of_nonneg_left hc' (by norm_num : (0 : ℝ) ≤ 7.7 * 0.8 * 1.01 * 6.3)
            have hmul2 := mul_le_mul_of_nonneg_right hmul (div_pos hN0 hL0).le
            have hnum : (7.7 * 0.8 * 1.01 * 6.3) * (20 * 0.00000138 + 93 * 0.0000000625) ≤ (0.00132 : ℝ) := by norm_num
            have hmul3 := mul_le_mul_of_nonneg_right hnum (div_pos hN0 hL0).le
            linarith only [hmul2, hmul3]
        _ = m * 0.00132 * N / Real.log N := by ring
    -- Non-left extra terms ≤ 0.0005 * N / log N!
    have hnonleft : (Real.log q / Real.log 2) * (1 + Real.log N) +
        Real.sqrt q * ((Real.log (BP q 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log (twistRate (N * β))‖ +
          7 + (3.0 * Real.log (max 1 (q : ℝ)) + 16.0) + (Real.log q / Real.log 2) * (1 + Real.log N)) ≤
        0.0005 * N / Real.log N := by
      have hmax : max 1 (q : ℝ) = (q : ℝ) := max_eq_right (by exact_mod_cast hq)
      rw [hmax]
      have hD_sum : (Real.log q / Real.log 2) * (1 + Real.log N) ≤ 4 * Real.log (4 * τ) * Real.log N := by
        have h1 : 1 + Real.log N ≤ 2 * Real.log N := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity [Real.log_nonneg h4τ_ge] : 0 ≤ 2 * Real.log (4 * τ))
        linarith [hDq]
      have hinner : (Real.log (BP q 0 / 0.355) / Real.log 5) * ‖Complex.log (N : ℂ) - Complex.log (twistRate (N * β))‖ +
          7 + (3.0 * Real.log (q : ℝ) + 16.0) + (Real.log q / Real.log 2) * (1 + Real.log N) ≤
          (20 * Real.log (4 * τ) + 80) * Real.log N := by
        have h1 := mul_le_mul hBPq hlog_tz (norm_nonneg _) (by linarith [Real.log_nonneg h4τ_ge])
        have h2 : (7 * Real.log (4 * τ) + 25) * (2 * Real.log N + 10) ≤ (16 * Real.log (4 * τ) + 60) * Real.log N := by
          have hL4_nn : 0 ≤ Real.log (4 * τ) := Real.log_nonneg h4τ_ge
          have hm1 : 70 * Real.log (4 * τ) ≤ 2 * Real.log (4 * τ) * Real.log N := by
            have := mul_le_mul_of_nonneg_left hL (by linarith only [hL4_nn] : 0 ≤ 2 * Real.log (4 * τ))
            linarith only [this, hL4_nn]
          linarith only [hm1, hL]
        linarith [h1, h2, hD_sum, hlog_q, Real.log_nonneg h4τ_ge]
      have hsq_ge : 1 ≤ Real.sqrt q := by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hq
      have hprod : (Real.log q / Real.log 2) * (1 + Real.log N) +
          Real.sqrt q * ((20 * Real.log (4 * τ) + 80) * Real.log N) ≤
          2 * Real.sqrt τ * ((24 * Real.log (4 * τ) + 80) * Real.log N) := by
        have ha : (Real.log q / Real.log 2) * (1 + Real.log N) ≤ Real.sqrt τ * (4 * Real.log (4 * τ) * Real.log N) := by
          have hτ1 : 1 ≤ τ := by
            have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hK15 2
            have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41.44) hL 4
            have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
            dsimp [τ, minorOrder1]; linarith only [h3]
          have : 1 ≤ Real.sqrt τ := by rw [Real.le_sqrt (by norm_num) hτ_pos.le]; linarith only [hτ1]
          exact hD_sum.trans (le_mul_of_one_le_left (by positivity [Real.log_nonneg h4τ_ge]) this)
        have hb : Real.sqrt q * ((20 * Real.log (4 * τ) + 80) * Real.log N) ≤
            2 * Real.sqrt τ * ((20 * Real.log (4 * τ) + 80) * Real.log N) :=
          mul_le_mul_of_nonneg_right hq_sq_tau (by positivity [Real.log_nonneg h4τ_ge])
        linarith [ha, hb, mul_nonneg (Real.sqrt_nonneg τ) (mul_nonneg (Real.log_nonneg h4τ_ge) hL0.le)]
      have hsmall : 2 * Real.sqrt τ * ((24 * Real.log (4 * τ) + 80) * Real.log N) * Real.log N ≤ 0.0005 * N := by
        have hlog_sq : 24 * Real.log (4 * τ) + 80 ≤ 2000 * Real.log N := by
          have := hlog_4τ_le
          have h1 : Real.log (Kof N / 15) ≤ 2 := by
            have hK : Kof N ≤ 100 := Kof_le_100 N
            have : Kof N / 15 ≤ Real.exp 2 := by
              have := exp_ge_pow_taylor 2 2 0 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              linarith only [hK, this]
            exact (Real.log_le_log (by linarith only [Kof_pos N]) this).trans_eq (Real.log_exp 2)
          have h2 : Real.log (Real.log N / 41.44) ≤ Real.log N :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [div_le_self hL0.le (by norm_num : (1 : ℝ) ≤ 41.44)])
          linarith only [this, h1, h2, hL]
        have htau_ratio : 4000 * Real.sqrt τ * (Real.log N) ^ 3 ≤ 0.0005 * N := minor_tau_ratio_le hn
        have hm1 : 2 * Real.sqrt τ * (24 * Real.log (4 * τ) + 80) * (Real.log N) ^ 2 ≤ 2 * Real.sqrt τ * (2000 * Real.log N) * (Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (by positivity)) (sq_nonneg _)
        have hlhs : 2 * Real.sqrt τ * ((24 * Real.log (4 * τ) + 80) * Real.log N) * Real.log N =
            2 * Real.sqrt τ * (24 * Real.log (4 * τ) + 80) * (Real.log N) ^ 2 := by ring
        have hrhs : 2 * Real.sqrt τ * (2000 * Real.log N) * (Real.log N) ^ 2 =
            4000 * Real.sqrt τ * (Real.log N) ^ 3 := by ring
        linarith only [hm1, htau_ratio, hlhs, hrhs]
      calc _ ≤ 2 * Real.sqrt τ * ((24 * Real.log (4 * τ) + 80) * Real.log N) :=
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg q))).trans hprod
        _ ≤ 0.0005 * N / Real.log N := (le_div_iff₀ hL0).mpr (by linarith [hsmall])
    unfold extraBudget
    rw [show (m * 0.00132 + 0.0005) * N / Real.log N = m * 0.00132 * N / Real.log N + 0.0005 * N / Real.log N by ring]
    linarith only [hleft_bd, hnonleft]
  have h1 := hterm q₁ 1 hq₁ (Or.inl rfl) (by norm_num) (by linarith only [Real.sqrt_nonneg q₁])
  have h2sq_rel : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hrel : (q₂ : ℝ) ≤ 4 * (q₁ : ℝ))).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num])
  have h2 := hterm q₂ 2 hq₂ (Or.inr rfl) (by norm_num) h2sq_rel
  dsimp only
  rw [show (1 * 0.00132 + 0.0005) * N / Real.log N = 0.00182 * (N / Real.log N) by ring] at h1
  rw [show (2 * 0.00132 + 0.0005) * N / Real.log N = 0.00314 * (N / Real.log N) by ring] at h2
  rw [show 0.0025 * N / Real.log N = 0.0025 * (N / Real.log N) by ring]
  linarith only [h1, h2, div_pos hN0 hL0]

theorem minor_integral_le (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4Mod4.LFunction s = 0 → s.re = 1 / 2)
    {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    ∫ α in minorArcs1 N, ‖wave1 N α‖ ^ 3 ≤ 0.0481 * N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hτ1 : 1 ≤ minorOrder1 N := by
    unfold minorOrder1; nlinarith [Kof_pos N, (by unfold Kof; split_ifs <;> norm_num : (15 : ℝ) ≤ Kof N),
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41.44) hL 4]
  have hpt : ∀ α ∈ minorArcs1 N, ‖wave1 N α‖ ≤ 0.185 * N / Real.log N := by
    intro α hα
    obtain ⟨r, hord, hβ⟩ := rational_cover (x := α) hτ1
    set q₁ := r.den
    set b₁ := (r.num.emod q₁).toNat
    set q₂ := shiftDen q₁ b₁
    have hq1 : 0 < q₁ := r.pos
    have hb1_eq : (b₁ : ℤ) = r.num % (q₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq1.ne'))
    have hcop1 : Nat.Coprime b₁ q₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd b₁ q₁ = Int.gcd (b₁ : ℤ) (q₁ : ℤ) := rfl
      rw [hb1_eq, Int.gcd_emod] at h1
      exact h1.trans (by simpa [Int.gcd] using r.reduced)
    have hq2 : 0 < q₂ := shiftDen_pos hq1
    have hrel : q₂ ≤ 4 * q₁ := (shiftDen_bounds hq1 hcop1).2
    have hd : |N * (α - r)| ≤ N / (minorOrder1 N * q₁) := by
      rw [abs_mul, abs_of_pos hN0]; exact (mul_le_mul_of_nonneg_left hβ hN0.le).trans_eq (by ring)
    obtain ⟨ash, afh, C_s, C_f, B₁, B₄, hCs0, hCf0, _, _, hCs, hCf, hsa, hfa, hpois, hB⟩ :=
      minor_poisson_bound hn hq1 hq2 hrel hord (abs_nonneg _) hd
    have hw := wave_at_rat_pair rh grh (by linarith) r α hCs0 hCf0 hCs hCf hsa hfa hB
    have hpois' : (Real.sqrt q₁ * (Real.sqrt N * B₁) + Real.sqrt q₂ * (Real.sqrt N * B₄)) / 2 ≤ 0.145 * N / Real.log N := by
      have := mul_le_mul_of_nonneg_right hpois (div_nonneg (Real.sqrt_nonneg N) hL0.le)
      have hmulN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
      have heqL : ((Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 * Real.log N / Real.sqrt N) * (Real.sqrt N / Real.log N) =
          (Real.sqrt q₁ * B₁ + Real.sqrt q₂ * B₄) / 2 := by field_simp [hL0.ne', (Real.sqrt_pos.mpr hN0).ne']
      rw [heqL] at this
      have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg N)
      rw [show Real.sqrt N * (0.145 * (Real.sqrt N / Real.log N)) = 0.145 * N / Real.log N by
        field_simp [hL0.ne']; linarith] at this
      linarith
    have hex := minor_extra_le hn hq1 hq2 hrel hord hβ
    have hp := principal1_on_minor hn hα r
    have htri := norm_add_le (wave1 N α - principalWave1 N q₁ b₁ (α - r)) (principalWave1 N q₁ b₁ (α - r))
    rw [sub_add_cancel] at htri
    dsimp only at hw hex hp
    have hsum_rhs : 0.145 * N / Real.log N + 0.0025 * N / Real.log N + 0.0375 * N / Real.log N = 0.185 * N / Real.log N := by ring
    linarith
  have hc1 := continuous_wave1 N hN0
  have hi2 : IntegrableOn (fun α : ℝ => ‖wave1 N α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume := (hc1.norm.pow 2).integrableOn_Ioc
  calc ∫ α in minorArcs1 N, ‖wave1 N α‖ ^ 3
      ≤ ∫ α in minorArcs1 N, (0.185 * N / Real.log N) * ‖wave1 N α‖ ^ 2 := by
        refine setIntegral_mono_on ((hc1.norm.pow 3).integrableOn_Ioc.mono_set Set.sdiff_subset)
          ((hi2.mono_set Set.sdiff_subset).const_mul _) (measurable_minorArcs1 N) fun α hα => ?_
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hpt α hα) (sq_nonneg _)
    _ = (0.185 * N / Real.log N) * ∫ α in minorArcs1 N, ‖wave1 N α‖ ^ 2 := integral_const_mul _ _
    _ ≤ (0.185 * N / Real.log N) * ∫ α in Set.Ioc (0 : ℝ) 1, ‖wave1 N α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hi2 (ae_of_all _ fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ h => Set.sdiff_subset h)) (by positivity)
    _ ≤ (0.185 * N / Real.log N) * (0.26 * N * Real.log N) := by gcongr; exact energy_mod1_le rh grh4 hn
    _ = 0.0481 * N ^ 2 := by field_simp [hL0.ne']; ring

/-! ### 5. Major-Arc Error, Truncation Tail, and Singular Series Main Term -/


end A002145Analytic
