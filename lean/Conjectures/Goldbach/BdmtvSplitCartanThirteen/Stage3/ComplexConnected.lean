import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Complex Analytic Connectedness of `Q_f(ℂ)`)

Proves that the smooth projective plane quartic `Q_f(ℂ)` is connected (in the exact form
needed by `Stage3/ComplexAbelJacobi.lean`: every `S¹`-invariant clopen subset of `qfSphere`
is either `∅` or `qfSphere`):
1. `entire_eq_polynomial_of_poly_growth`: every entire function `f : ℂ → ℂ` with polynomial
   growth `‖f z‖ ≤ C * (1 + ‖z‖)^N` is a polynomial (via Cauchy's derivative estimate
   `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`).
2. `extend_across_finset_eq_polynomial`: every function holomorphic on `ℂ \ S` (`S : Finset ℂ`)
   with global polynomial growth `‖f z‖ ≤ C * (1 + ‖z‖)^N` agrees on `ℂ \ S` with a polynomial
   (via `Complex.differentiableOn_update_limUnder_of_bddAbove`).
3. `isConnected_compl_finset_complex`: `ℂ \ S` is path-connected (hence connected) for every
   finite set `S : Finset ℂ`.
4. `qfSphere_clopen_invariant_eq_empty_or_univ`: projecting `Q_f(ℂ) → ℙ¹_Y(ℂ)` via the
   monic cubic `qfPolyY ℂ` (`X³ + (-Y² - 3)X² + (Y³ + 2Y + 1)X + (Y² - 3Y + 1)`), any
   nontrivial `S¹`-invariant clopen split of `qfSphere` produces elementary symmetric functions
   of a proper subset of the 3 roots `x_j(y)` that are holomorphic on `ℂ \ S` with polynomial
   growth, hence polynomials in `ℂ[Y]`, yielding a nontrivial factor of `qfPolyY_ratFunc ℂ`
   and contradicting `Stage2.qfPolyY_ratFunc_irreducible ℂ`!
-/

open Polynomial Set Filter Topology
open scoped Classical

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Polynomial Growth Entire Functions and Removable Singularities -/

private lemma exists_poly_of_iteratedDeriv_eq_zero :
    ∀ (n : ℕ) (f : ℂ → ℂ), Differentiable ℂ f → (∀ z : ℂ, iteratedDeriv n f z = 0) →
      ∃ p : ℂ[X], ∀ z : ℂ, f z = p.eval z := by
  intro n
  induction n with
  | zero =>
    intro f _ h0
    refine ⟨0, fun z => ?_⟩
    simpa [iteratedDeriv_zero] using h0 z
  | succ k ih =>
    intro f hf h0
    have hf' : Differentiable ℂ (deriv f) := hf.deriv
    have h0' : ∀ z : ℂ, iteratedDeriv k (deriv f) z = 0 := fun z => by
      rw [← iteratedDeriv_succ']
      exact h0 z
    obtain ⟨q, hq⟩ := ih (deriv f) hf' h0'
    -- Integrate polynomial q term by term: P(z) = f(0) + ∑_{j} q_j / (j+1) * z^{j+1}
    let P : ℂ[X] := Polynomial.C (f 0) +
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j / ((j + 1 : ℕ) : ℂ)) * Polynomial.X ^ (j + 1)
    have hP_deriv : ∀ z : ℂ, HasDerivAt (fun w => P.eval w) (q.eval z) z := by
      intro z
      have hsum : HasDerivAt
          (fun w => ∑ j ∈ Finset.range (q.natDegree + 1),
            (q.coeff j / ((j + 1 : ℕ) : ℂ)) * w ^ (j + 1))
          (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * z ^ j) z := by
        have hd := HasDerivAt.sum (u := Finset.range (q.natDegree + 1))
          (A := fun j (w : ℂ) => (q.coeff j / ((j + 1 : ℕ) : ℂ)) * w ^ (j + 1))
          (A' := fun j => q.coeff j * z ^ j) fun j _ => by
            have hpow := (hasDerivAt_pow (j + 1) z).const_mul (q.coeff j / ((j + 1 : ℕ) : ℂ))
            refine hpow.congr_deriv ?_
            rw [Nat.add_sub_cancel]
            have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            field_simp [hne]
        convert hd using 1
        ext w; simp
      have hadd := (hasDerivAt_const z (f 0)).add hsum
      have hP_eq : (fun w => P.eval w) = fun w =>
          f 0 + ∑ j ∈ Finset.range (q.natDegree + 1),
            (q.coeff j / ((j + 1 : ℕ) : ℂ)) * w ^ (j + 1) := by
        ext w
        dsimp only [P]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        have hev := map_sum (Polynomial.evalRingHom w)
          (fun j => Polynomial.C (q.coeff j / ((j + 1 : ℕ) : ℂ)) * Polynomial.X ^ (j + 1))
          (Finset.range (q.natDegree + 1))
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at hev
        rw [hev]
      have hq_eq : (0 : ℂ) + ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * z ^ j = q.eval z := by
        rw [zero_add, Polynomial.eval_eq_sum_range]
      rw [hP_eq]
      exact hadd.congr_deriv hq_eq
    have hdiff0 : ∀ z : ℂ, deriv (fun w => f w - P.eval w) z = 0 := by
      intro z
      have hd1 : HasDerivAt f (q.eval z) z := by
        rw [← hq z]; exact (hf z).hasDerivAt
      have hsub := hd1.sub (hP_deriv z)
      rw [sub_self] at hsub
      exact hsub.deriv
    have hdiff_entire : Differentiable ℂ (fun w => f w - P.eval w) :=
      hf.sub (fun w => (hP_deriv w).differentiableAt)
    have hconst : ∀ z : ℂ, f z - P.eval z = f 0 - P.eval 0 :=
      fun z => is_const_of_deriv_eq_zero hdiff_entire hdiff0 z 0
    have hP0 : P.eval 0 = f 0 := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_C]
      have hev := map_sum (Polynomial.evalRingHom (0 : ℂ))
        (fun j => Polynomial.C (q.coeff j / ((j + 1 : ℕ) : ℂ)) * Polynomial.X ^ (j + 1))
        (Finset.range (q.natDegree + 1))
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [hev]
      simp
    refine ⟨P, fun z => ?_⟩
    have hz := hconst z
    rw [hP0, sub_self] at hz
    exact sub_eq_zero.mp hz

/-- **Liouville Polynomial-Growth Theorem**: an entire function `f : ℂ → ℂ` satisfying
`‖f z‖ ≤ C * (1 + ‖z‖)^N` for all `z : ℂ` is a polynomial. -/
theorem entire_eq_polynomial_of_poly_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} {N : ℕ} (hbound : ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], ∀ z : ℂ, f z = p.eval z := by
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simp at h0
    exact le_trans (norm_nonneg (f 0)) h0
  refine exists_poly_of_iteratedDeriv_eq_zero (N + 1) f hf fun c => ?_
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  set K : ℝ := ((N + 1).factorial : ℝ) * C * (‖c‖ + 2) ^ N
  have hK0 : 0 ≤ K := by positivity
  set R : ℝ := max 1 (2 * K / ‖iteratedDeriv (N + 1) f c‖ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hcircle : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C * ((‖c‖ + 2) * R) ^ N := by
    intro z hz
    have hdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_le : ‖z‖ ≤ ‖c‖ + R := by
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (z - c) c
      linarith
    have h1z : 1 + ‖z‖ ≤ (‖c‖ + 2) * R := by nlinarith [norm_nonneg c]
    calc ‖f z‖ ≤ C * (1 + ‖z‖) ^ N := hbound z
      _ ≤ C * ((‖c‖ + 2) * R) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1z N) hC0
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (n := N + 1) hRpos hf.diffContOnCl hcircle
  have hrew : ((N + 1).factorial : ℝ) * (C * ((‖c‖ + 2) * R) ^ N) / R ^ (N + 1) = K / R := by
    dsimp [K]
    rw [mul_pow, pow_succ]
    have hRne : R ≠ 0 := hRpos.ne'
    have hRNne : R ^ N ≠ 0 := pow_ne_zero N hRne
    field_simp [hRne, hRNne]
  rw [hrew] at hest
  have hRbig : 2 * K / ‖iteratedDeriv (N + 1) f c‖ < R := by
    have hle : 2 * K / ‖iteratedDeriv (N + 1) f c‖ + 1 ≤ R := le_max_right _ _
    linarith
  have hmul := mul_le_mul_of_nonneg_right hest hRpos.le
  rw [div_mul_cancel₀ _ hRpos.ne'] at hmul
  have hlt2 : 2 * K < ‖iteratedDeriv (N + 1) f c‖ * R := by
    have h := (div_lt_iff₀ hpos).mp hRbig
    linarith
  linarith

/-- **Removable Singularity + Liouville Theorem**: if `f : ℂ → ℂ` is holomorphic on `(S : Set ℂ)ᶜ`
(`S : Finset ℂ`) and satisfies a global polynomial growth bound `‖f z‖ ≤ C * (1 + ‖z‖)^N` for all
`z ∉ S`, then `f` agrees on `(S : Set ℂ)ᶜ` with a polynomial `p : ℂ[X]`. -/
theorem extend_across_finset_eq_polynomial (S : Finset ℂ) {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f ((S : Set ℂ)ᶜ))
    {C : ℝ} {N : ℕ} (hbound : ∀ z : ℂ, z ∉ S → ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], ∀ z : ℂ, z ∉ S → f z = p.eval z := by
  -- Inductively fill in the finite set of singularities S
  suffices hfill : ∀ (T : Finset ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g ((T : Set ℂ)ᶜ) →
      (∀ z : ℂ, z ∉ T → ‖g z‖ ≤ C * (1 + ‖z‖) ^ N) →
      ∃ g_ext : ℂ → ℂ, Differentiable ℂ g_ext ∧
        (∀ z : ℂ, z ∉ T → g_ext z = g z) ∧
        (∀ z : ℂ, ‖g_ext z‖ ≤ C * (1 + ‖z‖) ^ N) by
    obtain ⟨g_ext, hgd, hgeq, hgb⟩ := hfill S f hdiff hbound
    obtain ⟨p, hp⟩ := entire_eq_polynomial_of_poly_growth hgd hgb
    exact ⟨p, fun z hz => by rw [← hgeq z hz, hp z]⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro g hg hgb
    refine ⟨g, ?_, fun _ _ => rfl, fun z => hgb z (by simp)⟩
    rw [← differentiableOn_univ]
    simpa using hg
  | @insert c T hcT ih =>
    intro g hg hgb
    -- Open neighborhood s = (T : Set ℂ)ᶜ of c, with s \ {c} = (insert c T : Set ℂ)ᶜ
    have hT_open : IsOpen ((T : Set ℂ)ᶜ) := T.finite_toSet.isClosed.isOpen_compl
    have hc_mem : c ∈ (T : Set ℂ)ᶜ := hcT
    have hdiff_eq : ((T : Set ℂ)ᶜ \ {c}) = ((insert c T : Finset ℂ) : Set ℂ)ᶜ := by
      ext z; simp [and_comm]
    -- Choose r > 0 so ball c r ⊆ (T : Set ℂ)ᶜ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hT_open c hc_mem
    have hball_sub : Metric.ball c r \ {c} ⊆ ((insert c T : Finset ℂ) : Set ℂ)ᶜ := by
      intro z hz
      rw [← hdiff_eq]
      exact ⟨hr_sub hz.1, hz.2⟩
    have hC0 : 0 ≤ C := by
      -- Since T is finite, pick a point outside insert c T (e.g. via norm)
      obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∉ insert c T := by
        let M : ℝ := ((insert c T).sup' (Finset.insert_nonempty c T) (fun w => ‖w‖)) + 1
        refine ⟨(M : ℂ), fun hm => ?_⟩
        have hle : ‖(M : ℂ)‖ ≤ (insert c T).sup' (Finset.insert_nonempty c T) (fun w => ‖w‖) :=
          Finset.le_sup' (f := fun w => ‖w‖) hm
        have hM_nonneg : 0 ≤ M := by
          have : 0 ≤ (insert c T).sup' (Finset.insert_nonempty c T) (fun w => ‖w‖) :=
            le_trans (norm_nonneg c) (Finset.le_sup' (f := fun w => ‖w‖) (Finset.mem_insert_self c T))
          linarith
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM_nonneg] at hle
        linarith
      have h0 := hgb z0 hz0
      have hpos : 0 < (1 + ‖z0‖) ^ N := by positivity
      have h0' : 0 ≤ C * (1 + ‖z0‖) ^ N := le_trans (norm_nonneg _) h0
      exact nonneg_of_mul_nonneg_left h0' hpos
    have hbdd : BddAbove ((norm ∘ g) '' (Metric.ball c r \ {c})) := by
      refine ⟨C * (1 + (‖c‖ + r)) ^ N, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_notin : z ∉ insert c T := hball_sub hz
      have hz_norm : ‖z‖ ≤ ‖c‖ + r := by
        have hd : ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
        have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (z - c) c
        linarith
      calc ‖g z‖ ≤ C * (1 + ‖z‖) ^ N := hgb z hz_notin
        _ ≤ C * (1 + (‖c‖ + r)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) hC0
    let g₁ : ℂ → ℂ := Function.update g c (limUnder (𝓝[≠] c) g)
    have hg₁_ball : DifferentiableOn ℂ g₁ (Metric.ball c r) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds c hr_pos)
        (hg.mono hball_sub) hbdd
    have hg₁_diff : DifferentiableOn ℂ g₁ ((T : Set ℂ)ᶜ) := by
      intro z hz
      by_cases hzc : z = c
      · subst hzc
        exact (hg₁_ball.differentiableAt (Metric.ball_mem_nhds z hr_pos)).differentiableWithinAt
      · have hz_ins : z ∈ ((insert c T : Finset ℂ) : Set ℂ)ᶜ := by
          simp [hzc, show z ∉ T from hz]
        have hopen_ins : IsOpen (((insert c T : Finset ℂ) : Set ℂ)ᶜ) :=
          (insert c T).finite_toSet.isClosed.isOpen_compl
        have hg_at : DifferentiableAt ℂ g z :=
          hg.differentiableAt (hopen_ins.mem_nhds hz_ins)
        have hev : g₁ =ᶠ[𝓝 z] g := by
          filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
          exact Function.update_of_ne hw _ g
        exact (hg_at.congr_of_eventuallyEq hev).differentiableWithinAt
    have hg₁_bound : ∀ z : ℂ, z ∉ T → ‖g₁ z‖ ≤ C * (1 + ‖z‖) ^ N := by
      intro z hz
      by_cases hzc : z = c
      · subst hzc
        have hg₁_cont : ContinuousAt g₁ z :=
          (hg₁_ball.differentiableAt (Metric.ball_mem_nhds z hr_pos)).continuousAt
        have htend_norm : Tendsto (fun w => ‖g₁ w‖) (𝓝[≠] z) (𝓝 ‖g₁ z‖) :=
          (hg₁_cont.norm).tendsto.mono_left nhdsWithin_le_nhds
        have htend_rhs : Tendsto (fun w => C * (1 + ‖w‖) ^ N) (𝓝[≠] z) (𝓝 (C * (1 + ‖z‖) ^ N)) :=
          ((continuous_const.mul ((continuous_const.add continuous_norm).pow N)).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        have hle_ev : ∀ᶠ w in 𝓝[≠] z, ‖g₁ w‖ ≤ C * (1 + ‖w‖) ^ N := by
          have hmem : Metric.ball z r \ {z} ∈ 𝓝[≠] z := by
            rw [Set.sdiff_eq, Set.inter_comm]
            exact inter_mem_nhdsWithin ({z}ᶜ) (Metric.ball_mem_nhds z hr_pos)
          filter_upwards [hmem] with w hw
          have hne : w ≠ z := hw.2
          have hnot : w ∉ insert z T := hball_sub hw
          rw [show g₁ w = g w from Function.update_of_ne hne _ g]
          exact hgb w hnot
        exact le_of_tendsto_of_tendsto htend_norm htend_rhs hle_ev
      · rw [show g₁ z = g z from Function.update_of_ne hzc _ g]
        exact hgb z (by simp [hzc, hz])
    obtain ⟨g_ext, hgd, hgeq, hgb_ext⟩ := ih g₁ hg₁_diff hg₁_bound
    refine ⟨g_ext, hgd, fun z hz => ?_, hgb_ext⟩
    have hzc : z ≠ c := fun h => hz (h ▸ Finset.mem_insert_self c T)
    have hzT : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
    rw [hgeq z hzT]
    exact Function.update_of_ne hzc _ g

/-! ## 2. Connectedness of `ℂ \ S` for Any Finite Set `S : Finset ℂ` -/

/-- For any finite set `S : Finset ℂ`, `ℂ \ S` is connected (in fact every two points can be
joined by a 2-segment polygonal path avoiding `S`). -/
theorem isConnected_compl_finset_complex (S : Finset ℂ) : IsConnected ((S : Set ℂ)ᶜ) := by
  have hne : ((S : Set ℂ)ᶜ).Nonempty := by
    by_cases hS : S.Nonempty
    · let M : ℝ := S.sup' hS (fun w => ‖w‖) + 1
      refine ⟨(M : ℂ), fun hm => ?_⟩
      have hle : ‖(M : ℂ)‖ ≤ S.sup' hS (fun w => ‖w‖) := Finset.le_sup' (f := fun w => ‖w‖) hm
      have hM0 : 0 ≤ M := by
        have ⟨w0, hw0⟩ := hS
        have : 0 ≤ S.sup' hS (fun w => ‖w‖) := le_trans (norm_nonneg w0) (Finset.le_sup' (f := fun w => ‖w‖) hw0)
        linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0] at hle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨0, by simp⟩
  refine ⟨hne, ?_⟩
  -- Prove IsPreconnected by showing any two points a, b ∈ (S : Set ℂ)ᶜ are joined by a path in (S : Set ℂ)ᶜ
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro U V hU hV hsub hdisj
  -- Show any two points a, b ∈ Sᶜ lie in the same clopen piece
  have hsame : ∀ a ∈ (S : Set ℂ)ᶜ, ∀ b ∈ (S : Set ℂ)ᶜ, a ∈ U → b ∈ U := by
    intro a ha b hb haU
    -- Pick a real number y₀ avoiding the imaginary parts of the finitely many points of S and a, b
    -- Even simpler: pick m = a + t * I + (b - a)/2 where the 2 segments [a, m] and [m, b] miss S!
    -- Wait: for fixed a ∈ Sᶜ, the ray {a + r * v | r ∈ [0, 1]} meets a point s ∈ S only if
    -- (s - a) is a positive real multiple of v. Since S is finite, there are finitely many bad
    -- directions for a → m and for b → m; pick any real y₀ whose horizontal line im = y₀ misses S,
    -- AND vertical lines re = a.re, re = b.re? No, a.re might be in S.re!
    -- Better: pick an angle θ ∈ ℝ so the line through a with direction e^{iθ} and the line through b
    -- with direction i*e^{iθ} BOTH miss S! Those two perpendicular lines ALWAYS intersect at a unique m!
    have hex_u : ∃ u : ℂ, ‖u‖ = 1 ∧
        (∀ s ∈ S, ∀ t : ℝ, a + (t : ℂ) * u ≠ s) ∧
        (∀ s ∈ S, ∀ t : ℝ, b + (t : ℂ) * (Complex.I * u) ≠ s) := by
      -- For each s ∈ S, s ≠ a (since a ∉ S), so s - a ≠ 0 has at most 2 unit directions ±(s-a)/‖s-a‖;
      -- similarly s ≠ b has at most 2 unit directions ±(s-b)/(I*‖s-b‖).
      -- The unit circle {exp(θ * I) | θ ∈ ℝ} is infinite!
      let badA : Finset ℂ := S.image (fun s => (s - a) / ‖s - a‖) ∪
        S.image (fun s => -((s - a) / ‖s - a‖))
      let badB : Finset ℂ := S.image (fun s => -Complex.I * ((s - b) / ‖s - b‖)) ∪
        S.image (fun s => Complex.I * ((s - b) / ‖s - b‖))
      let bad : Finset ℂ := badA ∪ badB
      have hinf : Set.Infinite { u : ℂ | ‖u‖ = 1 } := by
        refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Complex.exp (((n : ℝ) : ℂ) * Complex.I)) ?_ ?_
        · intro m n hmn
          have h1 : ∃ k : ℤ, ((m : ℝ) : ℂ) * Complex.I = ((n : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) :=
            Complex.exp_eq_exp_iff_exists_int.mp hmn
          rcases h1 with ⟨k, hk⟩
          have hre : (m : ℝ) = (n : ℝ) + (k : ℝ) * (2 * Real.pi) := by
            have := congrArg Complex.im hk
            simpa using this
          by_cases hk0 : k = 0
          · subst hk0; simp at hre; exact_mod_cast hre
          · exfalso
            have hpi_rat : Irrational Real.pi := irrational_pi
            have hq : ((((m : ℤ) - (n : ℤ)) / (2 * k) : ℚ) : ℝ) = Real.pi := by
              push_cast
              have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
              field_simp [hk']
              linarith
            exact hpi_rat ⟨((m : ℤ) - (n : ℤ)) / (2 * k), hq⟩
        · intro n
          exact Complex.norm_exp_ofReal_mul_I (n : ℝ)
      obtain ⟨u, hu_norm, hu_notbad⟩ := (hinf.sdiff bad.finite_toSet).nonempty
      refine ⟨u, hu_norm, ?_, ?_⟩
      · intro s hs t hst
        have hsa : s - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hs))
        have htu : (t : ℂ) * u = s - a := by linear_combination hst
        have ht_norm : |t| = ‖s - a‖ := by
          have := congrArg norm htu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one] at this
          exact this
        have ht_ne : t ≠ 0 := fun ht0 => hsa (by rw [ht0, Complex.ofReal_zero, zero_mul] at htu; exact htu.symm)
        apply hu_notbad
        apply Finset.mem_union_left
        rcases lt_or_gt_of_ne ht_ne with hlt | hgt
        · apply Finset.mem_union_right
          rw [Finset.mem_image]
          refine ⟨s, hs, ?_⟩
          have habs : -t = ‖s - a‖ := by rw [← ht_norm, abs_of_neg hlt]
          have hcast : (-t : ℂ) = (‖s - a‖ : ℂ) := by exact_mod_cast habs
          have hn_ne : (‖s - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsa)
          rw [← neg_div, div_eq_iff hn_ne, ← hcast]
          linear_combination htu
        · apply Finset.mem_union_left
          rw [Finset.mem_image]
          refine ⟨s, hs, ?_⟩
          have habs : t = ‖s - a‖ := by rw [← ht_norm, abs_of_pos hgt]
          have hcast : (t : ℂ) = (‖s - a‖ : ℂ) := by exact_mod_cast habs
          have hn_ne : (‖s - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsa)
          rw [div_eq_iff hn_ne, ← hcast]
          linear_combination -htu
      · intro s hs t hst
        have hsb : s - b ≠ 0 := sub_ne_zero.mpr (fun h => hb (h ▸ hs))
        have htu : (t : ℂ) * (Complex.I * u) = s - b := by linear_combination hst
        have ht_norm : |t| = ‖s - b‖ := by
          have := congrArg norm htu
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hu_norm,
            mul_one, mul_one] at this
          exact this
        have ht_ne : t ≠ 0 := fun ht0 => hsb (by rw [ht0, Complex.ofReal_zero, zero_mul] at htu; exact htu.symm)
        apply hu_notbad
        apply Finset.mem_union_right
        rcases lt_or_gt_of_ne ht_ne with hlt | hgt
        · apply Finset.mem_union_right
          rw [Finset.mem_image]
          refine ⟨s, hs, ?_⟩
          have habs : -t = ‖s - b‖ := by rw [← ht_norm, abs_of_neg hlt]
          have hcast : (-t : ℂ) = (‖s - b‖ : ℂ) := by exact_mod_cast habs
          have hn_ne : (‖s - b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsb)
          have hmul : Complex.I * (s - b) = u * (‖s - b‖ : ℂ) := by
            rw [← hcast, ← htu]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination (t : ℂ) * u * hI2
          rw [mul_div_assoc', div_eq_iff hn_ne]
          exact hmul
        · apply Finset.mem_union_left
          rw [Finset.mem_image]
          refine ⟨s, hs, ?_⟩
          have habs : t = ‖s - b‖ := by rw [← ht_norm, abs_of_pos hgt]
          have hcast : (t : ℂ) = (‖s - b‖ : ℂ) := by exact_mod_cast habs
          have hn_ne : (‖s - b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hsb)
          have hmul : -Complex.I * (s - b) = u * (‖s - b‖ : ℂ) := by
            rw [← hcast, ← htu]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination -(t : ℂ) * u * hI2
          rw [mul_div_assoc', div_eq_iff hn_ne]
          exact hmul
    obtain ⟨u, hu_norm, hlineA, hlineB⟩ := hex_u
    have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    -- Intersection m = a + t1 * u = b + t2 * (I * u) where (b - a) / u = t1 - t2 * I
    let z : ℂ := (b - a) / u
    let t1 : ℝ := z.re
    let t2 : ℝ := -z.im
    let m : ℂ := a + (t1 : ℂ) * u
    have hm_eq : m = b + (t2 : ℂ) * (Complex.I * u) := by
      have hz_eq : z = (t1 : ℂ) - (t2 : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [t1, t2]
      have hba : b - a = z * u := (div_eq_iff hu_ne).mp rfl
      rw [hz_eq] at hba
      dsimp [m]
      linear_combination -hba
    -- Connect a to m along the real line γ₁(t) = a + t * u (entirely inside (S : Set ℂ)ᶜ!)
    have hseg : ∀ (p dir : ℂ) (tEnd : ℝ), (∀ s ∈ S, ∀ t : ℝ, p + (t : ℂ) * dir ≠ s) →
        p ∈ U → p + (tEnd : ℂ) * dir ∈ U := by
      intro p dir tEnd hmiss hpU
      let γ : ℝ → ℂ := fun t => p + (t : ℂ) * dir
      have hγ_cont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hγ_sub : Set.range γ ⊆ (S : Set ℂ)ᶜ := by
        rintro _ ⟨t, rfl⟩ hs
        exact hmiss _ hs t rfl
      have hconn : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
      have hcl : (Set.univ : Set ℝ) ⊆ γ ⁻¹' U ∪ γ ⁻¹' V := fun t _ =>
        hsub (hγ_sub ⟨t, rfl⟩)
      have hdj : Set.univ ∩ (γ ⁻¹' U ∩ γ ⁻¹' V) = ∅ := by
        ext t; simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩
        have hmem : γ t ∈ (S : Set ℂ)ᶜ ∩ (U ∩ V) := ⟨hγ_sub ⟨t, rfl⟩, h1, h2⟩
        rw [hdisj] at hmem
        exact hmem
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) (γ ⁻¹' U) (γ ⁻¹' V)
        (hU.preimage hγ_cont) (hV.preimage hγ_cont) hcl hdj with hU_all | hV_all
      · exact hU_all (mem_univ tEnd)
      · exfalso
        have h0V : p ∈ V := by
          have := hV_all (mem_univ 0)
          simpa [γ] using this
        have hmem : p ∈ (S : Set ℂ)ᶜ ∩ (U ∩ V) := ⟨by
          have := hγ_sub ⟨0, rfl⟩; simpa [γ] using this, hpU, h0V⟩
        rw [hdisj] at hmem
        exact hmem
    have hmU : m ∈ U := hseg a u t1 hlineA haU
    have hbU : m + (-t2 : ℝ) * (Complex.I * u) ∈ U := by
      refine hseg m (Complex.I * u) (-t2) ?_ hmU
      intro s hs t hst
      apply hlineB s hs (t2 + t)
      rw [hm_eq] at hst
      push_cast
      linear_combination hst
    have hmb : m + ((-t2 : ℝ) : ℂ) * (Complex.I * u) = b := by
      rw [hm_eq]; push_cast; ring
    rwa [hmb] at hbU
  by_cases hU_ne : (((S : Set ℂ)ᶜ) ∩ U).Nonempty
  · left
    obtain ⟨a, ha, haU⟩ := hU_ne
    exact fun b hb => hsame a ha b hb haU
  · right
    intro b hb
    rcases hsub hb with hbU | hbV
    · exact absurd ⟨b, hb, hbU⟩ hU_ne
    · exact hbV

/-! ## 3. Connectedness of `Q_f(ℂ)` via `qfPolyY_ratFunc_irreducible` -/

/-- The monic cubic `q_y(X) = Q_f(X, y, 1) ∈ ℂ[X]` at a fixed `y : ℂ`. -/
private noncomputable def qfCubicAt (y : ℂ) : ℂ[X] :=
  X ^ 3 + C (-y ^ 2 - 3) * X ^ 2 + C (y ^ 3 + 2 * y + 1) * X + C (y ^ 2 - 3 * y + 1)

private lemma qfCubicAt_eval (x y : ℂ) : (qfCubicAt y).eval x = qfPoly x y 1 := by
  simp only [qfCubicAt, qfPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

private lemma qfCubicAt_deriv_eval (x y : ℂ) :
    (qfCubicAt y).derivative.eval x = qfDx x y 1 := by
  simp only [qfCubicAt, qfDx, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero, eval_one,
    zero_mul, zero_add]
  ring

private lemma qfCubicAt_monic (y : ℂ) : (qfCubicAt y).Monic := by
  have hdeg : (C (-y ^ 2 - 3) * X ^ 2 + C (y ^ 3 + 2 * y + 1) * X + C (y ^ 2 - 3 * y + 1) : ℂ[X]).degree <
      (X ^ 3 : ℂ[X]).degree := by
    rw [degree_X_pow]; compute_degree!
  have hrew : qfCubicAt y = X ^ 3 + (C (-y ^ 2 - 3) * X ^ 2 + C (y ^ 3 + 2 * y + 1) * X +
      C (y ^ 2 - 3 * y + 1)) := by unfold qfCubicAt; ring
  rw [hrew]
  exact (monic_X_pow 3).add_of_left hdeg

private lemma qfCubicAt_natDegree (y : ℂ) : (qfCubicAt y).natDegree = 3 := by
  have hdeg : (C (-y ^ 2 - 3) * X ^ 2 + C (y ^ 3 + 2 * y + 1) * X + C (y ^ 2 - 3 * y + 1) : ℂ[X]).degree <
      (X ^ 3 : ℂ[X]).degree := by
    rw [degree_X_pow]; compute_degree!
  have hrew : qfCubicAt y = X ^ 3 + (C (-y ^ 2 - 3) * X ^ 2 + C (y ^ 3 + 2 * y + 1) * X +
      C (y ^ 2 - 3 * y + 1)) := by unfold qfCubicAt; ring
  rw [hrew, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/-- Global polynomial bound on every root `x` of `qfPoly x y 1 = 0`: `‖x‖ ≤ 10 * (1 + ‖y‖)^3`. -/
private lemma norm_root_qfCubicAt_le {x y : ℂ} (h : qfPoly x y 1 = 0) :
    ‖x‖ ≤ 10 * (1 + ‖y‖) ^ 3 := by
  by_cases hx1 : ‖x‖ ≤ 1
  · have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg y])
    linarith
  · push Not at hx1
    have hcube : x ^ 3 = (y ^ 2 + 3) * x ^ 2 - (y ^ 3 + 2 * y + 1) * x - (y ^ 2 - 3 * y + 1) := by
      unfold qfPoly at h; linear_combination h
    have hdiv : ‖x‖ ^ 3 ≤ (‖y ^ 2 + 3‖ + ‖y ^ 3 + 2 * y + 1‖ + ‖y ^ 2 - 3 * y + 1‖) * ‖x‖ ^ 2 := by
      have h1 : ‖x‖ ^ 3 = ‖x ^ 3‖ := (norm_pow x 3).symm
      rw [h1, hcube]
      have hx2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      have hx_le : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      calc ‖(y ^ 2 + 3) * x ^ 2 - (y ^ 3 + 2 * y + 1) * x - (y ^ 2 - 3 * y + 1)‖
          ≤ ‖(y ^ 2 + 3) * x ^ 2 - (y ^ 3 + 2 * y + 1) * x‖ + ‖y ^ 2 - 3 * y + 1‖ := norm_sub_le _ _
        _ ≤ ‖(y ^ 2 + 3) * x ^ 2‖ + ‖(y ^ 3 + 2 * y + 1) * x‖ + ‖y ^ 2 - 3 * y + 1‖ := by
            linarith [norm_sub_le ((y ^ 2 + 3) * x ^ 2) ((y ^ 3 + 2 * y + 1) * x)]
        _ = ‖y ^ 2 + 3‖ * ‖x‖ ^ 2 + ‖y ^ 3 + 2 * y + 1‖ * ‖x‖ + ‖y ^ 2 - 3 * y + 1‖ * 1 := by
            simp [norm_pow]
        _ ≤ ‖y ^ 2 + 3‖ * ‖x‖ ^ 2 + ‖y ^ 3 + 2 * y + 1‖ * ‖x‖ ^ 2 + ‖y ^ 2 - 3 * y + 1‖ * ‖x‖ ^ 2 := by
            gcongr
        _ = (‖y ^ 2 + 3‖ + ‖y ^ 3 + 2 * y + 1‖ + ‖y ^ 2 - 3 * y + 1‖) * ‖x‖ ^ 2 := by ring
    have hnorm_le : ‖x‖ ≤ ‖y ^ 2 + 3‖ + ‖y ^ 3 + 2 * y + 1‖ + ‖y ^ 2 - 3 * y + 1‖ := by
      have hx2_pos : 0 < ‖x‖ ^ 2 := by nlinarith
      nlinarith
    have ha : ‖y ^ 2 + 3‖ ≤ ‖y‖ ^ 2 + 3 := by
      calc ‖y ^ 2 + 3‖ ≤ ‖y ^ 2‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
        _ = ‖y‖ ^ 2 + 3 := by simp [norm_pow]
    have hb : ‖y ^ 3 + 2 * y + 1‖ ≤ ‖y‖ ^ 3 + 2 * ‖y‖ + 1 := by
      calc ‖y ^ 3 + 2 * y + 1‖ ≤ ‖y ^ 3 + 2 * y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖y ^ 3‖ + ‖2 * y‖ + 1 := by linarith [norm_add_le (y ^ 3) (2 * y), norm_one (α := ℂ)]
        _ = ‖y‖ ^ 3 + 2 * ‖y‖ + 1 := by simp [norm_pow]
    have hc : ‖y ^ 2 - 3 * y + 1‖ ≤ ‖y‖ ^ 2 + 3 * ‖y‖ + 1 := by
      calc ‖y ^ 2 - 3 * y + 1‖ ≤ ‖y ^ 2 - 3 * y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖y ^ 2‖ + ‖3 * y‖ + 1 := by linarith [norm_sub_le (y ^ 2) (3 * y), norm_one (α := ℂ)]
        _ = ‖y‖ ^ 2 + 3 * ‖y‖ + 1 := by simp [norm_pow]
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith [sq_nonneg ‖y‖, pow_nonneg hy0 3]

private lemma qfPoly_homog (c x y z : ℂ) :
    qfPoly (c * x) (c * y) (c * z) = c ^ 4 * qfPoly x y z := by
  unfold qfPoly; ring

private lemma coeff_finset_sum' {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- Helper: normalize any nonzero triple `(x, y, z) : Fin 3 → ℂ` onto `qfSphere`. -/
private noncomputable def normalizeSphere (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ((Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2))⁻¹ : ℂ) • p

private lemma normalizeSphere_mem {p : Fin 3 → ℂ} (hp : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0)
    (hQ : qfPoly (p 0) (p 1) (p 2) = 0) : normalizeSphere p ∈ qfSphere := by
  set s : ℝ := ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2
  have hs_pos : 0 < s := by
    rcases hp with h | h | h
    · have : 0 < ‖p 0‖ := norm_pos_iff.mpr h
      dsimp [s]; nlinarith [sq_nonneg ‖p 1‖, sq_nonneg ‖p 2‖]
    · have : 0 < ‖p 1‖ := norm_pos_iff.mpr h
      dsimp [s]; nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 2‖]
    · have : 0 < ‖p 2‖ := norm_pos_iff.mpr h
      dsimp [s]; nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 1‖]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  constructor
  · have hs_eq : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 = s := rfl
    simp only [normalizeSphere, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, hs_eq, abs_of_pos (Real.sqrt_pos.mpr hs_pos)]
    rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs_pos.le]
    have : s⁻¹ * ‖p 0‖ ^ 2 + s⁻¹ * ‖p 1‖ ^ 2 + s⁻¹ * ‖p 2‖ ^ 2 = s⁻¹ * s := by dsimp [s]; ring
    rw [this, inv_mul_cancel₀ hs_pos.ne']
  · simp only [normalizeSphere, Pi.smul_apply, smul_eq_mul]
    rw [qfPoly_homog, hQ, mul_zero]

private lemma normalizeSphere_continuousAt {p : Fin 3 → ℂ} (hp : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0) :
    ContinuousAt normalizeSphere p := by
  have hs_pos : 0 < ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 := by
    rcases hp with h | h | h
    · have : 0 < ‖p 0‖ := norm_pos_iff.mpr h
      nlinarith [sq_nonneg ‖p 1‖, sq_nonneg ‖p 2‖]
    · have : 0 < ‖p 1‖ := norm_pos_iff.mpr h
      nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 2‖]
    · have : 0 < ‖p 2‖ := norm_pos_iff.mpr h
      nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 1‖]
  have hc_sqrt : ContinuousAt (fun q : Fin 3 → ℂ =>
      ((Real.sqrt (‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2) : ℝ) : ℂ)) p := by
    have h1 : Continuous (fun q : Fin 3 → ℂ => ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2) := by fun_prop
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h1)).continuousAt
  have hne : ((Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
  exact (hc_sqrt.inv₀ hne).smul continuousAt_id

/-- Existence of a finite branch set `S : Finset ℂ` outside which `qfCubicAt y` has 3 distinct
simple roots (`qfDx x y 1 ≠ 0` at every root `x`). -/
private lemma exists_branch_finset :
    ∃ S : Finset ℂ, ∀ y : ℂ, y ∉ S → ∀ x : ℂ, qfPoly x y 1 = 0 → qfDx x y 1 ≠ 0 := by
  have hirr : Irreducible (Stage2.qfPolyY_ratFunc ℂ) := Stage2.qfPolyY_ratFunc_irreducible ℂ
  have hsep : (Stage2.qfPolyY_ratFunc ℂ).Separable := hirr.separable
  obtain ⟨A, B, hAB⟩ := hsep
  -- Clear denominators of A, B ∈ (RatFunc ℂ)[X] to polynomials in ℂ[Y][X]
  let fR : (RatFunc ℂ)[X] := Stage2.qfPolyY_ratFunc ℂ
  let clearPoly (P : (RatFunc ℂ)[X]) : ∃ (d : ℂ[X]) (P' : (ℂ[X])[X]),
      d ≠ 0 ∧ P'.map (algebraMap ℂ[X] (RatFunc ℂ)) = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) d) * P := by
    let d : ℂ[X] := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).denom
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
    let P' : (ℂ[X])[X] := ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial i ((P.coeff i).num *
        ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, (P.coeff j).denom)
    refine ⟨d, P', hd_ne, ?_⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ Finset.range (P.natDegree + 1)
    · dsimp only [P']
      rw [coeff_finset_sum', map_sum]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial_same, map_mul, map_prod]
        have hprod : d = (P.coeff i).denom *
            ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, (P.coeff j).denom :=
          (Finset.mul_prod_erase (Finset.range (P.natDegree + 1)) (fun j => (P.coeff j).denom) hi).symm
        rw [hprod, map_mul, map_prod]
        have hnd : algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom * P.coeff i =
            algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).num := by
          have h1 : P.coeff i = algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).num /
              algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom := (RatFunc.num_div_denom (P.coeff i)).symm
          have hd0 : algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom ≠ 0 := fun h0 =>
            RatFunc.denom_ne_zero _ ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm))
          calc algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom * P.coeff i
              = algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom *
                  (algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).num /
                    algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom) :=
                congrArg (algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).denom * ·) h1
            _ = algebraMap ℂ[X] (RatFunc ℂ) (P.coeff i).num := mul_div_cancel₀ _ hd0
        linear_combination (∏ j ∈ (Finset.range (P.natDegree + 1)).erase i,
          algebraMap ℂ[X] (RatFunc ℂ) (P.coeff j).denom) * hnd.symm
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro h; exact absurd hi h
    · have hgt : P.natDegree < i := by simp only [Finset.mem_range, not_lt] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      dsimp only [P']
      rw [coeff_finset_sum', map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]
  obtain ⟨dA, A', hdA, hA'⟩ := clearPoly A
  obtain ⟨dB, B', hdB, hB'⟩ := clearPoly B
  let D : ℂ[X] := dA * dB
  have hD_ne : D ≠ 0 := mul_ne_zero hdA hdB
  have hbez_poly : Polynomial.C dB * A' * Stage2.qfPolyY ℂ +
      Polynomial.C dA * B' * (Stage2.qfPolyY ℂ).derivative = Polynomial.C D := by
    have hinj : Function.Injective (Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
      Polynomial.map_injective _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA', hB', D]
    have hq_map : (Stage2.qfPolyY ℂ).map (algebraMap ℂ[X] (RatFunc ℂ)) = Stage2.qfPolyY_ratFunc ℂ := rfl
    have hderiv_map : (Stage2.qfPolyY ℂ).derivative.map (algebraMap ℂ[X] (RatFunc ℂ)) =
        (Stage2.qfPolyY_ratFunc ℂ).derivative :=
      (Polynomial.derivative_map (Stage2.qfPolyY ℂ) (algebraMap ℂ[X] (RatFunc ℂ))).symm
    rw [hq_map, hderiv_map, map_mul, Polynomial.C_mul]
    linear_combination Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) dA) *
      Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) dB) * hAB
  refine ⟨D.roots.toFinset, fun y hy x hx => ?_⟩
  have hDy : D.eval y ≠ 0 := fun h0 => hy (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr h0))
  -- Evaluate hbez_poly at Y = y (via evalRingHom y) and then X = x
  let evY : ℂ[X] →+* ℂ := Polynomial.evalRingHom y
  have hev := congrArg (fun Q : (ℂ[X])[X] => (Q.map evY).eval x) hbez_poly
  have hQ_map : (Stage2.qfPolyY ℂ).map evY = qfCubicAt y := by
    simp [Stage2.qfPolyY, qfCubicAt, evY]
  have hQd_map : (Stage2.qfPolyY ℂ).derivative.map evY = (qfCubicAt y).derivative := by
    rw [← Polynomial.derivative_map, hQ_map]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, hQ_map, hQd_map, qfCubicAt_eval,
    qfCubicAt_deriv_eval, hx, mul_zero, zero_add] at hev
  intro hdx
  rw [hdx, mul_zero] at hev
  exact hDy hev.symm

private lemma hasFDerivAt_qf_z1_yx (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 q.1 1)
      (qfDy p.2 p.1 1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 p.1 1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDy qfDx
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((h2.pow 3).mul (hasFDerivAt_const (1 : ℂ) p)).sub
    ((h2.pow 2).mul (h1.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2)).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 2))).add
    (h2.mul (h1.pow 3))).add
    ((((hasFDerivAt_const (2 : ℂ) p).mul h2).mul h1).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 2))).add
    (h2.mul (hasFDerivAt_const (1 : ℂ) p |>.pow 3))).add
    ((h1.pow 2).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul h1).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 3))).add
    (hasFDerivAt_const (1 : ℂ) p |>.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma hasFDerivAt_qf_x1' (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2)
      (qfDy 1 p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDz 1 p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDy qfDz
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := ((((((((((hasFDerivAt_const (1 : ℂ) p).pow 3).mul h2).sub
    (((hasFDerivAt_const (1 : ℂ) p).pow 2).mul (h1.pow 2))).sub
    ((((hasFDerivAt_const (3 : ℂ) p).mul ((hasFDerivAt_const (1 : ℂ) p).pow 2))).mul (h2.pow 2))).add
    ((hasFDerivAt_const (1 : ℂ) p).mul (h1.pow 3))).add
    ((((hasFDerivAt_const (2 : ℂ) p).mul (hasFDerivAt_const (1 : ℂ) p)).mul h1).mul (h2.pow 2))).add
    ((hasFDerivAt_const (1 : ℂ) p).mul (h2.pow 3))).add
    ((h1.pow 2).mul (h2.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul h1).mul (h2.pow 3))).add
    (h2.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma hasFDerivAt_qf_y1' (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 1 q.1)
      (qfDz p.2 1 p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 1 p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDz qfDx
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((h2.pow 3).mul h1).sub
    ((h2.pow 2).mul ((hasFDerivAt_const (1 : ℂ) p).pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2)).mul (h1.pow 2))).add
    (h2.mul ((hasFDerivAt_const (1 : ℂ) p).pow 3))).add
    ((((hasFDerivAt_const (2 : ℂ) p).mul h2).mul (hasFDerivAt_const (1 : ℂ) p)).mul (h1.pow 2))).add
    (h2.mul (h1.pow 3))).add
    (((hasFDerivAt_const (1 : ℂ) p).pow 2).mul (h1.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (hasFDerivAt_const (1 : ℂ) p)).mul (h1.pow 3))).add
    (h1.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma qfCubicAt_separable {y : ℂ} (hsimple : ∀ x : ℂ, qfPoly x y 1 = 0 → qfDx x y 1 ≠ 0) :
    (qfCubicAt y).Separable := by
  rw [Polynomial.separable_def]
  by_contra hnot
  set g := EuclideanDomain.gcd (qfCubicAt y) (qfCubicAt y).derivative
  have hg_dvd1 : g ∣ qfCubicAt y := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd2 : g ∣ (qfCubicAt y).derivative := EuclideanDomain.gcd_dvd_right _ _
  have hg_ne : g ≠ 0 := fun h0 => (qfCubicAt_monic y).ne_zero (by rw [h0, zero_dvd_iff] at hg_dvd1; exact hg_dvd1)
  by_cases hdeg : 0 < g.natDegree
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg).ne'
    rcases hg_dvd1 with ⟨q1, hq1⟩
    rcases hg_dvd2 with ⟨q2, hq2⟩
    have hx1 : qfPoly x y 1 = 0 := by
      rw [← qfCubicAt_eval, hq1, eval_mul, hx, zero_mul]
    have hx2 : qfDx x y 1 = 0 := by
      rw [← qfCubicAt_deriv_eval, hq2, eval_mul, hx, zero_mul]
    exact hsimple x hx1 hx2
  · have hg0 : g.natDegree = 0 := by omega
    have hunit : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc; exact hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, hc, map_zero])
    exact hnot (EuclideanDomain.gcd_isUnit_iff.mp hunit)

set_option maxHeartbeats 600000 in
/-- **Main Connectedness Theorem for `Q_f(ℂ)`**:
Every `S¹`-invariant clopen subset `U` of `qfSphere` is either `∅` or `qfSphere`. -/
theorem qfSphere_clopen_invariant_eq_empty_or_univ {U : Set (Fin 3 → ℂ)}
    (hU_sub : U ⊆ qfSphere)
    (hU_open : ∃ O : Set (Fin 3 → ℂ), IsOpen O ∧ U = qfSphere ∩ O)
    (hU_closed : ∃ C : Set (Fin 3 → ℂ), IsClosed C ∧ U = qfSphere ∩ C)
    (hU_inv : ∀ p ∈ U, ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • p ∈ U) :
    U = ∅ ∨ U = qfSphere := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hU_ne, hU_ne_all⟩
  obtain ⟨O_U, hOU_open, hOU_eq⟩ := hU_open
  obtain ⟨C_U, hCU_closed, hCU_eq⟩ := hU_closed
  -- Complement V = qfSphere \ U is also S¹-invariant, nonempty, open and closed in qfSphere
  let V : Set (Fin 3 → ℂ) := qfSphere \ U
  let O_V : Set (Fin 3 → ℂ) := C_Uᶜ
  have hOV_open : IsOpen O_V := hCU_closed.isOpen_compl
  have hOV_eq : V = qfSphere ∩ O_V := by
    ext p; simp only [V, O_V, Set.mem_sdiff, mem_inter_iff, mem_compl_iff, hCU_eq]; tauto
  have hV_ne : V.Nonempty := by
    by_contra hVe
    apply hU_ne_all
    ext p
    refine ⟨fun hp => hU_sub hp, fun hp => ?_⟩
    by_contra hpU
    exact hVe ⟨p, hp, hpU⟩
  -- Invariance under ANY nonzero scalar c ∈ ℂˣ for the normalized point!
  have hnorm_in_U_iff : ∀ {p : Fin 3 → ℂ} {c : ℂ}, (p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0) →
      qfPoly (p 0) (p 1) (p 2) = 0 → c ≠ 0 →
      (normalizeSphere (c • p) ∈ U ↔ normalizeSphere p ∈ U) := by
    intro p c hp hQ hc
    set s : ℝ := ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2
    have hs_pos : 0 < s := by
      rcases hp with h | h | h
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖p 1‖, sq_nonneg ‖p 2‖]
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 2‖]
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 1‖]
    let ζ : ℂ := c / (‖c‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hc),
        div_self (norm_ne_zero_iff.mpr hc)]
    have hrel : normalizeSphere (c • p) = ζ • normalizeSphere p := by
      ext i
      have hs_eq : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 = s := rfl
      simp only [normalizeSphere, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hs_eq]
      have hfactor : ‖c‖ ^ 2 * ‖p 0‖ ^ 2 + ‖c‖ ^ 2 * ‖p 1‖ ^ 2 + ‖c‖ ^ 2 * ‖p 2‖ ^ 2 =
          ‖c‖ ^ 2 * s := by dsimp [s]; ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
      dsimp [ζ]
      push_cast
      have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      have hsn : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hcn, hsn]
    rw [hrel]
    constructor
    · intro h
      have hinv := hU_inv _ h ζ⁻¹ (by rw [norm_inv, hζ_norm, inv_one])
      have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
      simpa [smul_smul, inv_mul_cancel₀ hζ0] using hinv
    · exact fun h => hU_inv _ h ζ hζ_norm
  -- Obtain the finite branch set S : Finset ℂ
  obtain ⟨S, hS⟩ := exists_branch_finset
  -- Predicate for a root x of qfCubicAt y belonging to U
  let inU (y x : ℂ) : Prop := normalizeSphere ![x, y, 1] ∈ U
  -- Roots of qfCubicAt y as a Finset for y ∉ S (always cardinality 3!)
  let rootsOf (y : ℂ) : Finset ℂ := (qfCubicAt y).roots.toFinset
  have hroots_mem : ∀ y x : ℂ, x ∈ rootsOf y ↔ qfPoly x y 1 = 0 := by
    intro y x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (qfCubicAt_monic y).ne_zero, Polynomial.IsRoot,
      qfCubicAt_eval]
  have hroots_card : ∀ y : ℂ, y ∉ S → (rootsOf y).card = 3 := by
    intro y hy
    have hsep : (qfCubicAt y).Separable := qfCubicAt_separable (hS y hy)
    have hnodup : (qfCubicAt y).roots.Nodup := Polynomial.nodup_roots hsep
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), qfCubicAt_natDegree]
  -- Local holomorphic splitting of the 3 roots around any y₀ ∉ S!
  have hlocal_roots : ∀ y₀ : ℂ, y₀ ∉ S →
      ∃ (r : ℝ) (f0 f1 f2 : ℂ → ℂ), 0 < r ∧ Metric.ball y₀ r ⊆ (S : Set ℂ)ᶜ ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f0 (Metric.ball y₀ r) ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f1 (Metric.ball y₀ r) ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f2 (Metric.ball y₀ r) ∧
        (∀ y ∈ Metric.ball y₀ r, rootsOf y = {f0 y, f1 y, f2 y} ∧
          f0 y ≠ f1 y ∧ f0 y ≠ f2 y ∧ f1 y ≠ f2 y) ∧
        (∀ y ∈ Metric.ball y₀ r, (inU y (f0 y) ↔ inU y₀ (f0 y₀)) ∧
          (inU y (f1 y) ↔ inU y₀ (f1 y₀)) ∧ (inU y (f2 y) ↔ inU y₀ (f2 y₀))) := by
    intro y₀ hy₀
    have hcard3 := hroots_card y₀ hy₀
    obtain ⟨x0, x1, x2, h01, h02, h12, hset⟩ := Finset.card_eq_three.mp hcard3
    have hQ0 : qfPoly x0 y₀ 1 = 0 := (hroots_mem y₀ x0).mp (by rw [hset]; simp)
    have hQ1 : qfPoly x1 y₀ 1 = 0 := (hroots_mem y₀ x1).mp (by rw [hset]; simp)
    have hQ2 : qfPoly x2 y₀ 1 = 0 := (hroots_mem y₀ x2).mp (by rw [hset]; simp)
    have hG_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 q.1 1) := by
      unfold qfPoly; fun_prop
    obtain ⟨r0, δ0, f0, hr0, hδ0, hf0_0, hf0_p, _, hf0_sm, _⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x0 hG_sm hasFDerivAt_qf_z1_yx hQ0 (hS y₀ hy₀ x0 hQ0)
    obtain ⟨r1, δ1, f1, hr1, hδ1, hf1_0, hf1_p, _, hf1_sm, _⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x1 hG_sm hasFDerivAt_qf_z1_yx hQ1 (hS y₀ hy₀ x1 hQ1)
    obtain ⟨r2, δ2, f2, hr2, hδ2, hf2_0, hf2_p, _, hf2_sm, _⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x2 hG_sm hasFDerivAt_qf_z1_yx hQ2 (hS y₀ hy₀ x2 hQ2)
    have hf0_c : ContinuousAt f0 y₀ := hf0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hr0)
    have hf1_c : ContinuousAt f1 y₀ := hf1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hr1)
    have hf2_c : ContinuousAt f2 y₀ := hf2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hr2)
    -- Openness of f_i ≠ f_j, y ∉ S, and preservation of U / V membership
    have hS_open : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
    have hmem_pres : ∀ (fi : ℂ → ℂ), ContinuousAt fi y₀ → qfPoly (fi y₀) y₀ 1 = 0 →
        ∃ ri > 0, ∀ y ∈ Metric.ball y₀ ri, qfPoly (fi y) y 1 = 0 → (inU y (fi y) ↔ inU y₀ (fi y₀)) := by
      intro fi hfc hQi
      have hmap_c : ContinuousAt (fun y : ℂ => normalizeSphere ![fi y, y, 1]) y₀ := by
        have hvec : ContinuousAt (fun y : ℂ => (![fi y, y, 1] : Fin 3 → ℂ)) y₀ :=
          continuousAt_pi.mpr fun k => by fin_cases k; exact hfc; exact continuousAt_id; exact continuousAt_const
        have hnz : (![fi y₀, y₀, 1] : Fin 3 → ℂ) 0 ≠ 0 ∨ (![fi y₀, y₀, 1] : Fin 3 → ℂ) 1 ≠ 0 ∨
            (![fi y₀, y₀, 1] : Fin 3 → ℂ) 2 ≠ 0 := Or.inr (Or.inr one_ne_zero)
        exact ContinuousAt.comp (g := normalizeSphere) (f := fun y => ![fi y, y, 1])
          (normalizeSphere_continuousAt hnz) hvec
      by_cases h0U : inU y₀ (fi y₀)
      · have h0U' : normalizeSphere ![fi y₀, y₀, 1] ∈ O_U := by
          dsimp only [inU] at h0U
          rw [hOU_eq] at h0U
          exact h0U.2
        have hopen_pre : { y : ℂ | normalizeSphere ![fi y, y, 1] ∈ O_U } ∈ 𝓝 y₀ :=
          hmap_c.preimage_mem_nhds (hOU_open.mem_nhds h0U')
        obtain ⟨ri, hri, hsub⟩ := Metric.mem_nhds_iff.mp hopen_pre
        refine ⟨ri, hri, fun y hy hQy => ?_⟩
        have hmem_sph : normalizeSphere ![fi y, y, 1] ∈ qfSphere :=
          normalizeSphere_mem (Or.inr (Or.inr one_ne_zero)) hQy
        have hyU : inU y (fi y) := by dsimp only [inU]; rw [hOU_eq]; exact ⟨hmem_sph, hsub hy⟩
        exact ⟨fun _ => h0U, fun _ => hyU⟩
      · have h0V : normalizeSphere ![fi y₀, y₀, 1] ∈ O_V := by
          have hmem_sph : normalizeSphere ![fi y₀, y₀, 1] ∈ qfSphere :=
            normalizeSphere_mem (Or.inr (Or.inr one_ne_zero)) hQi
          have hv : normalizeSphere ![fi y₀, y₀, 1] ∈ V := ⟨hmem_sph, h0U⟩
          rw [hOV_eq] at hv; exact hv.2
        have hopen_pre : { y : ℂ | normalizeSphere ![fi y, y, 1] ∈ O_V } ∈ 𝓝 y₀ :=
          hmap_c.preimage_mem_nhds (hOV_open.mem_nhds h0V)
        obtain ⟨ri, hri, hsub⟩ := Metric.mem_nhds_iff.mp hopen_pre
        refine ⟨ri, hri, fun y hy hQy => ?_⟩
        have hmem_sph : normalizeSphere ![fi y, y, 1] ∈ qfSphere :=
          normalizeSphere_mem (Or.inr (Or.inr one_ne_zero)) hQy
        have hyV : normalizeSphere ![fi y, y, 1] ∈ V := by rw [hOV_eq]; exact ⟨hmem_sph, hsub hy⟩
        exact ⟨fun h => absurd h hyV.2, fun h => absurd h h0U⟩
    obtain ⟨rU0, hrU0, hU0⟩ := hmem_pres f0 hf0_c (by rwa [hf0_0])
    obtain ⟨rU1, hrU1, hU1⟩ := hmem_pres f1 hf1_c (by rwa [hf1_0])
    obtain ⟨rU2, hrU2, hU2⟩ := hmem_pres f2 hf2_c (by rwa [hf2_0])
    obtain ⟨rS, hrS, hS_sub⟩ := Metric.isOpen_iff.mp hS_open y₀ hy₀
    have hne01 : { y : ℂ | f0 y - f1 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf1_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf1_0]; exact h01)))
    have hne02 : { y : ℂ | f0 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf2_0]; exact h02)))
    have hne12 : { y : ℂ | f1 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf1_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf1_0, hf2_0]; exact h12)))
    obtain ⟨rn01, hrn01, hn01⟩ := Metric.mem_nhds_iff.mp hne01
    obtain ⟨rn02, hrn02, hn02⟩ := Metric.mem_nhds_iff.mp hne02
    obtain ⟨rn12, hrn12, hn12⟩ := Metric.mem_nhds_iff.mp hne12
    let r : ℝ := min (min (min r0 r1) (min r2 rS))
      (min (min (min rU0 rU1) rU2) (min (min rn01 rn02) rn12))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hle_r0 : r ≤ r0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hle_r1 : r ≤ r1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hle_r2 : r ≤ r2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle_rS : r ≤ rS := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hle_rU0 : r ≤ rU0 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hle_rU1 : r ≤ rU1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hle_rU2 : r ≤ rU2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hle_rn01 : r ≤ rn01 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hle_rn02 : r ≤ rn02 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hle_rn12 : r ≤ rn12 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨r, f0, f1, f2, hr_pos, (Metric.ball_subset_ball hle_rS).trans hS_sub,
      hf0_sm.mono (Metric.ball_subset_ball hle_r0),
      hf1_sm.mono (Metric.ball_subset_ball hle_r1),
      hf2_sm.mono (Metric.ball_subset_ball hle_r2), ?_, ?_⟩
    · intro y hy
      have h01' : f0 y ≠ f1 y := sub_ne_zero.mp (hn01 (Metric.ball_subset_ball hle_rn01 hy))
      have h02' : f0 y ≠ f2 y := sub_ne_zero.mp (hn02 (Metric.ball_subset_ball hle_rn02 hy))
      have h12' : f1 y ≠ f2 y := sub_ne_zero.mp (hn12 (Metric.ball_subset_ball hle_rn12 hy))
      have hsub3 : ({f0 y, f1 y, f2 y} : Finset ℂ) ⊆ rootsOf y := by
        intro x hx
        rw [hroots_mem]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hf0_p y (Metric.ball_subset_ball hle_r0 hy)).1
        · exact (hf1_p y (Metric.ball_subset_ball hle_r1 hy)).1
        · exact (hf2_p y (Metric.ball_subset_ball hle_r2 hy)).1
      have hcard_l : ({f0 y, f1 y, f2 y} : Finset ℂ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01', h02']),
          Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
      have hcard_r : (rootsOf y).card = 3 :=
        hroots_card y (hS_sub (Metric.ball_subset_ball hle_rS hy))
      exact ⟨(Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm, h01', h02', h12'⟩
    · intro y hy
      exact ⟨hU0 y (Metric.ball_subset_ball hle_rU0 hy) (hf0_p y (Metric.ball_subset_ball hle_r0 hy)).1,
        hU1 y (Metric.ball_subset_ball hle_rU1 hy) (hf1_p y (Metric.ball_subset_ball hle_r1 hy)).1,
        hU2 y (Metric.ball_subset_ball hle_rU2 hy) (hf2_p y (Metric.ball_subset_ball hle_r2 hy)).1⟩
  -- Count of roots in U over y ∉ S: k(y) = #{x ∈ rootsOf y | inU y x} is locally constant!
  let uRoots (y : ℂ) : Finset ℂ := (rootsOf y).filter (fun x => inU y x)
  let kCount (y : ℂ) : ℕ := (uRoots y).card
  have hk_loc_const : ∀ y₀ : ℂ, y₀ ∉ S →
      ∃ r > 0, ∀ y ∈ Metric.ball y₀ r, kCount y = kCount y₀ := by
    intro y₀ hy₀
    obtain ⟨r, f0, f1, f2, hr, _, _, _, _, hroots_eq, hpres⟩ := hlocal_roots y₀ hy₀
    refine ⟨r, hr, fun y hy => ?_⟩
    have hcard_eq : ∀ (a b c : ℂ) (P : ℂ → Prop) [DecidablePred P],
        a ≠ b → a ≠ c → b ≠ c →
        (({a, b, c} : Finset ℂ).filter P).card =
          (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
      intro a b c P _ hab hac hbc
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      split_ifs with hPa hPb hPc
      all_goals try simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    obtain ⟨hry, h01, h02, h12⟩ := hroots_eq y hy
    obtain ⟨hry0, h01_0, h02_0, h12_0⟩ := hroots_eq y₀ (Metric.mem_ball_self hr)
    obtain ⟨hp0, hp1, hp2⟩ := hpres y hy
    dsimp [kCount, uRoots]
    rw [hry, hry0, hcard_eq _ _ _ _ h01 h02 h12, hcard_eq _ _ _ _ h01_0 h02_0 h12_0]
    simp [hp0, hp1, hp2]
  -- Since (S : Set ℂ)ᶜ is connected, kCount is constant = k₀ on (S : Set ℂ)ᶜ!
  have hS_conn := isConnected_compl_finset_complex S
  obtain ⟨y_base, hy_base⟩ := hS_conn.nonempty
  set k₀ : ℕ := kCount y_base
  have hk_const : ∀ y : ℂ, y ∉ S → kCount y = k₀ := by
    let A : Set ℂ := { y | kCount y = k₀ }
    have hA_open : IsOpen ((S : Set ℂ)ᶜ ∩ A) := by
      rw [Metric.isOpen_iff]
      intro y hy
      obtain ⟨r, hr, hreq⟩ := hk_loc_const y hy.1
      obtain ⟨rS, hrS, hS_sub⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl y hy.1
      refine ⟨min r rS, lt_min hr hrS, fun w hw => ⟨hS_sub (Metric.ball_subset_ball (min_le_right _ _) hw), ?_⟩⟩
      exact (hreq w (Metric.ball_subset_ball (min_le_left _ _) hw)).trans hy.2
    have hB_open : IsOpen ((S : Set ℂ)ᶜ ∩ Aᶜ) := by
      rw [Metric.isOpen_iff]
      intro y hy
      obtain ⟨r, hr, hreq⟩ := hk_loc_const y hy.1
      obtain ⟨rS, hrS, hS_sub⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl y hy.1
      refine ⟨min r rS, lt_min hr hrS, fun w hw => ⟨hS_sub (Metric.ball_subset_ball (min_le_right _ _) hw), ?_⟩⟩
      intro hEq; exact hy.2 ((hreq w (Metric.ball_subset_ball (min_le_left _ _) hw)).symm.trans hEq)
    have hsub_compl : (S : Set ℂ)ᶜ ⊆ ((S : Set ℂ)ᶜ ∩ A) ∪ ((S : Set ℂ)ᶜ ∩ Aᶜ) := by
      intro y hy; by_cases h : y ∈ A <;> [left; right] <;> exact ⟨hy, h⟩
    by_cases hB : (((S : Set ℂ)ᶜ) ∩ ((S : Set ℂ)ᶜ ∩ Aᶜ)).Nonempty
    · exfalso
      have hA_ne : (((S : Set ℂ)ᶜ) ∩ ((S : Set ℂ)ᶜ ∩ A)).Nonempty := ⟨y_base, hy_base, hy_base, rfl⟩
      obtain ⟨w, _, ⟨_, hwA⟩, ⟨_, hwB⟩⟩ := hS_conn.isPreconnected _ _ hA_open hB_open hsub_compl hA_ne hB
      exact hwB hwA
    · intro y hy
      by_contra hyA
      exact hB ⟨y, hy, hy, hyA⟩
  -- Both U and V intersect {(x, y, 1) | y ∉ S}, so 1 ≤ k₀ ≤ 2!
  have hdense_hit : ∀ {W O : Set (Fin 3 → ℂ)}, W ⊆ qfSphere → IsOpen O → W = qfSphere ∩ O →
      W.Nonempty → (∀ p ∈ W, ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • p ∈ W) →
      ∃ y x : ℂ, y ∉ S ∧ qfPoly x y 1 = 0 ∧ normalizeSphere ![x, y, 1] ∈ W := by
    intro W O hW_sub hO_open hO_eq ⟨p, hpW⟩ hW_inv
    have hp_sph : p ∈ qfSphere := hW_sub hpW
    have hp_nz : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := hp_sph.1
      rw [hall.1, hall.2.1, hall.2.2] at h1; norm_num at h1
    have hsmooth := qf_smooth_complex hp_nz hp_sph.2
    -- Any open neighborhood of p on Q_f contains infinitely many distinct projective points,
    -- whereas {z = 0} ∪ {y/z ∈ S} has at most 3 + 3 * |S| projective points!
    have hinf_pts : ∃ (r : ℝ) (γ : ℂ → Fin 3 → ℂ), 0 < r ∧
        (∀ t ∈ Metric.ball 0 r, qfPoly (γ t 0) (γ t 1) (γ t 2) = 0 ∧
          (γ t 0 ≠ 0 ∨ γ t 1 ≠ 0 ∨ γ t 2 ≠ 0) ∧ normalizeSphere (γ t) ∈ W) ∧
        (∀ t₁ t₂, t₁ ∈ Metric.ball 0 r → t₂ ∈ Metric.ball 0 r →
          (∃ c : ℂ, c ≠ 0 ∧ γ t₁ = c • γ t₂) → t₁ = t₂) := by
      -- Pick a nonzero coordinate to fix = 1 and a nonzero coord derivative among the other two
      -- By Euler's identity x Qx + y Qy + z Qz = 4 Q = 0, if p_i ≠ 0 then some deriv in the OTHER two coords ≠ 0!
      have heuler : p 0 * qfDx (p 0) (p 1) (p 2) + p 1 * qfDy (p 0) (p 1) (p 2) +
          p 2 * qfDz (p 0) (p 1) (p 2) = 0 := by
        have h : p 0 * qfDx (p 0) (p 1) (p 2) + p 1 * qfDy (p 0) (p 1) (p 2) +
            p 2 * qfDz (p 0) (p 1) (p 2) = 4 * qfPoly (p 0) (p 1) (p 2) := by
          unfold qfPoly qfDx qfDy qfDz; ring
        rw [h, hp_sph.2, mul_zero]
      -- General chart helper for any coordinate permutation (α, β, γ) with p_α ≠ 0 and ∂Q/∂γ ≠ 0
      have hmk_branch : ∀ (G Gt Gw : ℂ × ℂ → ℂ) (embed : ℂ → ℂ → Fin 3 → ℂ) (t₀ w₀ : ℂ),
          ContDiff ℂ (⊤ : ℕ∞) G →
          (∀ q : ℂ × ℂ, HasFDerivAt G (Gt q • ContinuousLinearMap.fst ℂ ℂ ℂ + Gw q • ContinuousLinearMap.snd ℂ ℂ ℂ) q) →
          G (t₀, w₀) = 0 → Gw (t₀, w₀) ≠ 0 →
          (∀ t w, qfPoly (embed t w 0) (embed t w 1) (embed t w 2) = G (t, w)) →
          (∀ t w, embed t w 0 ≠ 0 ∨ embed t w 1 ≠ 0 ∨ embed t w 2 ≠ 0) →
          Continuous (fun q : ℂ × ℂ => embed q.1 q.2) →
          (∃ c : ℂ, c ≠ 0 ∧ embed t₀ w₀ = c • p) →
          (∀ (t₁ w₁ t₂ w₂ c : ℂ), c ≠ 0 → embed t₁ w₁ = c • embed t₂ w₂ → t₁ = t₂) →
          ∃ (r : ℝ) (γ : ℂ → Fin 3 → ℂ), 0 < r ∧
            (∀ t ∈ Metric.ball 0 r, qfPoly (γ t 0) (γ t 1) (γ t 2) = 0 ∧
              (γ t 0 ≠ 0 ∨ γ t 1 ≠ 0 ∨ γ t 2 ≠ 0) ∧ normalizeSphere (γ t) ∈ W) ∧
            (∀ t₁ t₂, t₁ ∈ Metric.ball 0 r → t₂ ∈ Metric.ball 0 r →
              (∃ c : ℂ, c ≠ 0 ∧ γ t₁ = c • γ t₂) → t₁ = t₂) := by
        intro G Gt Gw embed t₀ w₀ hGsm hGd hG0 hGw0 hGQ hGnz hGcont ⟨c0, hc0, hemb0⟩ hinj
        obtain ⟨rb, _, wb, hrb, _, hwb0, hwb_p, _, hwb_sm, _⟩ :=
          holo_implicit_branch G Gt Gw t₀ w₀ hGsm hGd hG0 hGw0
        let γ : ℂ → Fin 3 → ℂ := fun t => embed (t₀ + t) (wb (t₀ + t))
        have hγ0_W : normalizeSphere (γ 0) ∈ W := by
          have heq0 : γ 0 = c0 • p := by simp [γ, hwb0, hemb0]
          rw [heq0]
          -- normalizeSphere (c0 • p) = (c0/‖c0‖) • normalizeSphere p = (c0/‖c0‖) • p
          have hp_norm1 : normalizeSphere p = p := by
            ext i; simp [normalizeSphere, hp_sph.1]
          let ζ : ℂ := c0 / (‖c0‖ : ℂ)
          have hζ_n : ‖ζ‖ = 1 := by
            dsimp [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (norm_pos_iff.mpr hc0), div_self (norm_ne_zero_iff.mpr hc0)]
          have hns : normalizeSphere (c0 • p) = ζ • p := by
            ext i
            simp only [normalizeSphere, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
            have hf : ‖c0‖ ^ 2 * ‖p 0‖ ^ 2 + ‖c0‖ ^ 2 * ‖p 1‖ ^ 2 + ‖c0‖ ^ 2 * ‖p 2‖ ^ 2 =
                ‖c0‖ ^ 2 := by
              have := hp_sph.1; nlinarith
            rw [hf, Real.sqrt_sq (norm_nonneg c0)]
            dsimp [ζ]; ring
          rw [hns]
          exact hW_inv p hpW ζ hζ_n
        have hγ_cont : ContinuousAt γ 0 := by
          have hshift : ContinuousAt (fun t : ℂ => t₀ + t) 0 := continuousAt_const.add continuousAt_id
          have hwb_c : ContinuousAt wb t₀ := hwb_sm.continuousOn.continuousAt (Metric.ball_mem_nhds t₀ hrb)
          have hwb_s : ContinuousAt (fun t : ℂ => wb (t₀ + t)) 0 :=
            ContinuousAt.comp (g := wb) (f := fun t => t₀ + t) (by simpa using hwb_c) hshift
          exact hGcont.continuousAt.comp (hshift.prodMk hwb_s)
        have hns_c : ContinuousAt (fun t => normalizeSphere (γ t)) 0 :=
          ContinuousAt.comp (g := normalizeSphere) (f := γ)
            (normalizeSphere_continuousAt (hGnz _ _)) hγ_cont
        have hO_nhds : { t : ℂ | normalizeSphere (γ t) ∈ O } ∈ 𝓝 (0 : ℂ) :=
          hns_c.preimage_mem_nhds (hO_open.mem_nhds (by rw [hO_eq] at hγ0_W; exact hγ0_W.2))
        obtain ⟨rO, hrO, hO_sub⟩ := Metric.mem_nhds_iff.mp hO_nhds
        refine ⟨min rb rO, γ, lt_min hrb hrO, ?_, ?_⟩
        · intro t ht
          have ht_b : t₀ + t ∈ Metric.ball t₀ rb := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht) (min_le_left _ _)
          have hQt : qfPoly (γ t 0) (γ t 1) (γ t 2) = 0 := by
            rw [hGQ]; exact (hwb_p (t₀ + t) ht_b).1
          have hnz : γ t 0 ≠ 0 ∨ γ t 1 ≠ 0 ∨ γ t 2 ≠ 0 := hGnz _ _
          have hmemW : normalizeSphere (γ t) ∈ W := by
            rw [hO_eq]
            exact ⟨normalizeSphere_mem hnz hQt, hO_sub (Metric.ball_subset_ball (min_le_right _ _) ht)⟩
          exact ⟨hQt, hnz, hmemW⟩
        · intro t₁ t₂ _ _ ⟨c, hc, heq⟩
          have h1 := hinj _ _ _ _ c hc heq
          linear_combination h1
      -- Case split on which coordinate of p is nonzero, then use Euler identity to pick nonzero deriv
      have hsm_all : ∀ (G : ℂ × ℂ → ℂ), (∀ q, G q = qfPoly 1 q.1 q.2) ∨
          (∀ q, G q = qfPoly 1 q.2 q.1) ∨ (∀ q, G q = qfPoly q.2 1 q.1) ∨
          (∀ q, G q = qfPoly q.1 1 q.2) ∨ (∀ q, G q = qfPoly q.2 q.1 1) ∨
          (∀ q, G q = qfPoly q.1 q.2 1) → ContDiff ℂ (⊤ : ℕ∞) G := by
        intro G h
        rcases h with h | h | h | h | h | h <;>
          (have : G = _ := funext h; rw [this]; unfold qfPoly; fun_prop)
      -- Helper for swap of coordinates in HasFDerivAt
      have hswap : ∀ {F Ft Fw : ℂ × ℂ → ℂ},
          (∀ q, HasFDerivAt F (Ft q • ContinuousLinearMap.fst ℂ ℂ ℂ + Fw q • ContinuousLinearMap.snd ℂ ℂ ℂ) q) →
          ∀ q, HasFDerivAt (fun r : ℂ × ℂ => F (r.2, r.1))
            (Fw (q.2, q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ + Ft (q.2, q.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) q := by
        intro F Ft Fw hF q
        have hs : HasFDerivAt (fun r : ℂ × ℂ => (r.2, r.1))
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) q :=
          hasFDerivAt_snd.prodMk hasFDerivAt_fst
        have hc := (hF (q.2, q.1)).comp q hs
        have hlin_eq : (Ft (q.2, q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            Fw (q.2, q.1) • ContinuousLinearMap.snd ℂ ℂ ℂ).comp
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) =
            Fw (q.2, q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            Ft (q.2, q.1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
          apply ContinuousLinearMap.ext
          rintro ⟨a, b⟩
          simp [add_comm]
        exact hlin_eq ▸ hc
      by_cases hp2 : p 2 ≠ 0
      · -- Chart z = 1: either qfDx ≠ 0 or qfDy ≠ 0 (by Euler!)
        let x0 := p 0 / p 2; let y0 := p 1 / p 2
        have hsc : ![x0, y0, 1] = (p 2)⁻¹ • p := by
          ext i; fin_cases i <;> simp [x0, y0, div_eq_inv_mul, inv_mul_cancel₀ hp2]
        have hQ0 : qfPoly x0 y0 1 = 0 := by
          have : qfPoly ((p 2)⁻¹ * p 0) ((p 2)⁻¹ * p 1) ((p 2)⁻¹ * p 2) = 0 := by
            rw [qfPoly_homog, hp_sph.2, mul_zero]
          simpa [x0, y0, div_eq_inv_mul, inv_mul_cancel₀ hp2] using this
        have hpart : qfDx x0 y0 1 ≠ 0 ∨ qfDy x0 y0 1 ≠ 0 := by
          by_contra h0; push Not at h0
          have hdx : qfDx (p 0) (p 1) (p 2) = 0 := by
            have hhom : qfDx x0 y0 1 = (p 2)⁻¹ ^ 3 * qfDx (p 0) (p 1) (p 2) := by
              unfold qfDx; dsimp [x0, y0]; field_simp [hp2]
            rw [hhom] at h0
            exact (mul_eq_zero.mp h0.1).resolve_left (pow_ne_zero 3 (inv_ne_zero hp2))
          have hdy : qfDy (p 0) (p 1) (p 2) = 0 := by
            have hhom : qfDy x0 y0 1 = (p 2)⁻¹ ^ 3 * qfDy (p 0) (p 1) (p 2) := by
              unfold qfDy; dsimp [x0, y0]; field_simp [hp2]
            rw [hhom] at h0
            exact (mul_eq_zero.mp h0.2).resolve_left (pow_ne_zero 3 (inv_ne_zero hp2))
          rw [hdx, hdy, mul_zero, mul_zero, zero_add, zero_add] at heuler
          have hdz : qfDz (p 0) (p 1) (p 2) = 0 := (mul_eq_zero.mp heuler).resolve_left hp2
          rcases hsmooth with h | h | h <;> exact h (by assumption)
        rcases hpart with hdx | hdy
        · exact hmk_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1) (fun q => qfDx q.2 q.1 1)
            (fun t w => ![w, t, 1]) y0 x0 (hsm_all _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ => rfl))))))
            hasFDerivAt_qf_z1_yx hQ0 hdx (fun _ _ => rfl) (fun _ _ => Or.inr (Or.inr one_ne_zero))
            (continuous_pi fun i => by fin_cases i; exact continuous_snd; exact continuous_fst; exact continuous_const)
            ⟨(p 2)⁻¹, inv_ne_zero hp2, hsc⟩
            (fun t₁ w₁ t₂ w₂ c _ heq => by
              have h2 : (1 : ℂ) = c * 1 := congrFun heq 2
              have h1 : t₁ = c * t₂ := congrFun heq 1
              linear_combination h1 - h2 * t₂)
        · exact hmk_branch (fun q => qfPoly q.1 q.2 1) (fun q => qfDx q.1 q.2 1) (fun q => qfDy q.1 q.2 1)
            (fun t w => ![t, w, 1]) x0 y0 (hsm_all _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ => rfl))))))
            (hswap hasFDerivAt_qf_z1_yx) hQ0 hdy (fun _ _ => rfl) (fun _ _ => Or.inr (Or.inr one_ne_zero))
            (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd; exact continuous_const)
            ⟨(p 2)⁻¹, inv_ne_zero hp2, hsc⟩
            (fun t₁ w₁ t₂ w₂ c _ heq => by
              have h2 : (1 : ℂ) = c * 1 := congrFun heq 2
              have h0 : t₁ = c * t₂ := congrFun heq 0
              linear_combination h0 - h2 * t₂)
      · push Not at hp2
        by_cases hp0 : p 0 ≠ 0
        · let y0 := p 1 / p 0; let z0 := p 2 / p 0
          have hsc : ![1, y0, z0] = (p 0)⁻¹ • p := by
            ext i; fin_cases i <;> simp [y0, z0, div_eq_inv_mul, inv_mul_cancel₀ hp0]
          have hQ0 : qfPoly 1 y0 z0 = 0 := by
            have : qfPoly ((p 0)⁻¹ * p 0) ((p 0)⁻¹ * p 1) ((p 0)⁻¹ * p 2) = 0 := by
              rw [qfPoly_homog, hp_sph.2, mul_zero]
            simpa [y0, z0, div_eq_inv_mul, inv_mul_cancel₀ hp0] using this
          have hpart : qfDz 1 y0 z0 ≠ 0 ∨ qfDy 1 y0 z0 ≠ 0 := by
            by_contra h0; push Not at h0
            have hdz : qfDz (p 0) (p 1) (p 2) = 0 := by
              have hhom : qfDz 1 y0 z0 = (p 0)⁻¹ ^ 3 * qfDz (p 0) (p 1) (p 2) := by
                unfold qfDz; dsimp [y0, z0]; field_simp [hp0]
              rw [hhom] at h0
              exact (mul_eq_zero.mp h0.1).resolve_left (pow_ne_zero 3 (inv_ne_zero hp0))
            have hdy : qfDy (p 0) (p 1) (p 2) = 0 := by
              have hhom : qfDy 1 y0 z0 = (p 0)⁻¹ ^ 3 * qfDy (p 0) (p 1) (p 2) := by
                unfold qfDy; dsimp [y0, z0]; field_simp [hp0]
              rw [hhom] at h0
              exact (mul_eq_zero.mp h0.2).resolve_left (pow_ne_zero 3 (inv_ne_zero hp0))
            rw [hdy, hdz, mul_zero, mul_zero, add_zero, add_zero] at heuler
            have hdx : qfDx (p 0) (p 1) (p 2) = 0 := (mul_eq_zero.mp heuler).resolve_left hp0
            rcases hsmooth with h | h | h <;> exact h (by assumption)
          rcases hpart with hdz | hdy
          · exact hmk_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2) (fun q => qfDz 1 q.1 q.2)
              (fun t w => ![1, t, w]) y0 z0 (hsm_all _ (Or.inl fun _ => rfl))
              hasFDerivAt_qf_x1' hQ0 hdz (fun _ _ => rfl) (fun _ _ => Or.inl one_ne_zero)
              (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_fst; exact continuous_snd)
              ⟨(p 0)⁻¹, inv_ne_zero hp0, hsc⟩
              (fun t₁ w₁ t₂ w₂ c _ heq => by
                have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
                have h1 : t₁ = c * t₂ := congrFun heq 1
                linear_combination h1 - h0 * t₂)
          · exact hmk_branch (fun q => qfPoly 1 q.2 q.1) (fun q => qfDz 1 q.2 q.1) (fun q => qfDy 1 q.2 q.1)
              (fun t w => ![1, w, t]) z0 y0 (hsm_all _ (Or.inr (Or.inl fun _ => rfl)))
              (hswap hasFDerivAt_qf_x1') hQ0 hdy (fun _ _ => rfl) (fun _ _ => Or.inl one_ne_zero)
              (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_snd; exact continuous_fst)
              ⟨(p 0)⁻¹, inv_ne_zero hp0, hsc⟩
              (fun t₁ w₁ t₂ w₂ c _ heq => by
                have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
                have h2 : t₁ = c * t₂ := congrFun heq 2
                linear_combination h2 - h0 * t₂)
        · push Not at hp0
          have hp1 : p 1 ≠ 0 := (hp_nz.resolve_left (not_not.mpr hp0)).resolve_right (not_not.mpr hp2)
          let x0 := p 0 / p 1; let z0 := p 2 / p 1
          have hsc : ![x0, 1, z0] = (p 1)⁻¹ • p := by
            ext i; fin_cases i <;> simp [x0, z0, div_eq_inv_mul, inv_mul_cancel₀ hp1]
          have hQ0 : qfPoly x0 1 z0 = 0 := by
            have : qfPoly ((p 1)⁻¹ * p 0) ((p 1)⁻¹ * p 1) ((p 1)⁻¹ * p 2) = 0 := by
              rw [qfPoly_homog, hp_sph.2, mul_zero]
            simpa [x0, z0, div_eq_inv_mul, inv_mul_cancel₀ hp1] using this
          have hdx : qfDx x0 1 z0 = 1 := by
            simp [x0, z0, hp0, hp2, qfDx]
          exact hmk_branch (fun q => qfPoly q.2 1 q.1) (fun q => qfDz q.2 1 q.1) (fun q => qfDx q.2 1 q.1)
            (fun t w => ![w, 1, t]) z0 x0 (hsm_all _ (Or.inr (Or.inr (Or.inl fun _ => rfl))))
            hasFDerivAt_qf_y1' hQ0 (by rw [hdx]; exact one_ne_zero) (fun _ _ => rfl)
            (fun _ _ => Or.inr (Or.inl one_ne_zero))
            (continuous_pi fun i => by fin_cases i; exact continuous_snd; exact continuous_const; exact continuous_fst)
            ⟨(p 1)⁻¹, inv_ne_zero hp1, hsc⟩
            (fun t₁ w₁ t₂ w₂ c _ heq => by
              have h1 : (1 : ℂ) = c * 1 := congrFun heq 1
              have h2 : t₁ = c * t₂ := congrFun heq 2
              linear_combination h2 - h1 * t₂)
    obtain ⟨r, γ, hr, hγ_prop, hγ_inj⟩ := hinf_pts
    -- Bad parameter values t ∈ ball 0 r where γ t 2 = 0 or (γ t 1 / γ t 2) ∈ S are finite!
    have hbad_fin : Set.Finite { t ∈ Metric.ball (0 : ℂ) r |
        γ t 2 = 0 ∨ γ t 1 / γ t 2 ∈ S } := by
      -- Map each bad t injectively into Option (Fin 3 ⊕ (S × ℂ)) — actually every bad point has
      -- projective image in a finite set of size ≤ 3 + 3*|S|!
      let projOf (q : Fin 3 → ℂ) : Fin 3 → ℂ :=
        if q 2 ≠ 0 then (q 2)⁻¹ • q else if q 0 ≠ 0 then (q 0)⁻¹ • q else (q 1)⁻¹ • q
      have hproj_eq : ∀ {q₁ q₂ : Fin 3 → ℂ},
          (q₁ 0 ≠ 0 ∨ q₁ 1 ≠ 0 ∨ q₁ 2 ≠ 0) → (q₂ 0 ≠ 0 ∨ q₂ 1 ≠ 0 ∨ q₂ 2 ≠ 0) →
          projOf q₁ = projOf q₂ → ∃ c : ℂ, c ≠ 0 ∧ q₁ = c • q₂ := by
        intro q₁ q₂ h1 h2 heq
        have hsc : ∀ q : Fin 3 → ℂ, (q 0 ≠ 0 ∨ q 1 ≠ 0 ∨ q 2 ≠ 0) →
            ∃ a : ℂ, a ≠ 0 ∧ projOf q = a • q := by
          intro q hq
          dsimp only [projOf]
          by_cases h2' : q 2 ≠ 0
          · exact ⟨(q 2)⁻¹, inv_ne_zero h2', by simp [h2']⟩
          · by_cases h0' : q 0 ≠ 0
            · exact ⟨(q 0)⁻¹, inv_ne_zero h0', by simp [h2', h0']⟩
            · exact ⟨(q 1)⁻¹, inv_ne_zero ((hq.resolve_left h0').resolve_right h2'), by simp [h2', h0']⟩
        obtain ⟨a₁, ha₁, hq₁⟩ := hsc q₁ h1
        obtain ⟨a₂, ha₂, hq₂⟩ := hsc q₂ h2
        refine ⟨a₁⁻¹ * a₂, mul_ne_zero (inv_ne_zero ha₁) ha₂, ?_⟩
        rw [mul_smul, ← hq₂, ← heq, hq₁, inv_smul_smul₀ ha₁]
      let finTarget : Set (Fin 3 → ℂ) :=
        { ![1, 0, 0], ![0, 1, 0], ![1, 1, 0] } ∪
        ⋃ y ∈ (S : Set ℂ), (fun x => ![x, y, 1]) '' (rootsOf y : Set ℂ)
      have hft_fin : finTarget.Finite :=
        ((Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))).union
          (S.finite_toSet.biUnion fun y _ => (rootsOf y).finite_toSet.image _)
      refine Set.Finite.of_finite_image (f := fun t => projOf (γ t)) ?_ ?_
      · refine hft_fin.subset ?_
        rintro _ ⟨t, ⟨htb, hbad⟩, rfl⟩
        have hQt := (hγ_prop t htb).1
        have hnz := (hγ_prop t htb).2.1
        rcases hbad with hz0 | hyS
        · left
          have hxy : γ t 0 ≠ 0 ∨ γ t 1 ≠ 0 := by
            rcases hnz with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd hz0 h
          have hcl := (Stage2.qfPoly_z_eq_zero_iff hxy).mp (hz0 ▸ hQt)
          rcases hcl with ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩
          · left
            ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
          · right; left
            ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
          · right; right
            ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
        · by_cases hz0 : γ t 2 = 0
          · -- Already covered by the z = 0 case!
            left
            have hxy : γ t 0 ≠ 0 ∨ γ t 1 ≠ 0 := by
              rcases hnz with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd hz0 h
            have hcl := (Stage2.qfPoly_z_eq_zero_iff hxy).mp (hz0 ▸ hQt)
            rcases hcl with ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩
            · left
              ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
            · right; left
              ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
            · right; right
              ext i; fin_cases i <;> simp [projOf, hz0, hx, hy, hc]
          · right
            refine Set.mem_biUnion hyS ⟨γ t 0 / γ t 2, ?_, ?_⟩
            · rw [Finset.mem_coe, hroots_mem]
              have : qfPoly ((γ t 2)⁻¹ * γ t 0) ((γ t 2)⁻¹ * γ t 1) ((γ t 2)⁻¹ * γ t 2) = 0 := by
                rw [qfPoly_homog, hQt, mul_zero]
              simpa [div_eq_inv_mul, inv_mul_cancel₀ hz0] using this
            · ext i; fin_cases i <;> simp [projOf, hz0, div_eq_inv_mul]
      · intro t₁ ht₁ t₂ ht₂ heq
        exact hγ_inj t₁ t₂ ht₁.1 ht₂.1 (hproj_eq (hγ_prop t₁ ht₁.1).2.1 (hγ_prop t₂ ht₂.1).2.1 heq)
    have hball_inf : (Metric.ball (0 : ℂ) r).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (((r / ((n : ℝ) + 2)) : ℝ) : ℂ)) ?_ ?_
      · intro m n hmn
        have h1 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_injective hmn
        have hm : (m : ℝ) + 2 ≠ 0 := by positivity
        have hn : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm, hn, hr.ne'] at h1
        exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
      · intro n
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have hlt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    obtain ⟨t, ht_ball, ht_good⟩ := (hball_inf.sdiff hbad_fin).nonempty
    have hz_ne : γ t 2 ≠ 0 := fun h => ht_good ⟨ht_ball, Or.inl h⟩
    have hy_notS : γ t 1 / γ t 2 ∉ S := fun h => ht_good ⟨ht_ball, Or.inr h⟩
    let x := γ t 0 / γ t 2
    let y := γ t 1 / γ t 2
    have hQxy : qfPoly x y 1 = 0 := by
      have : qfPoly ((γ t 2)⁻¹ * γ t 0) ((γ t 2)⁻¹ * γ t 1) ((γ t 2)⁻¹ * γ t 2) = 0 := by
        rw [qfPoly_homog, (hγ_prop t ht_ball).1, mul_zero]
      simpa [x, y, div_eq_inv_mul, inv_mul_cancel₀ hz_ne] using this
    have hsc : ![x, y, 1] = (γ t 2)⁻¹ • γ t := by
      ext i; fin_cases i <;> simp [x, y, div_eq_inv_mul, inv_mul_cancel₀ hz_ne]
    refine ⟨y, x, hy_notS, hQxy, ?_⟩
    rw [hsc]
    -- Use S¹-invariance of W on normalizeSphere ((γ t 2)⁻¹ • γ t)
    set q := γ t
    have hqW : normalizeSphere q ∈ W := (hγ_prop t ht_ball).2.2
    have hq_nz := (hγ_prop t ht_ball).2.1
    set sq : ℝ := ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2
    have hsq_pos : 0 < sq := by
      have : 0 < ‖q 2‖ := norm_pos_iff.mpr hz_ne
      dsimp [sq]; nlinarith [sq_nonneg ‖q 0‖, sq_nonneg ‖q 1‖]
    let c := (q 2)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hz_ne
    let ζ : ℂ := c / (‖c‖ : ℂ)
    have hζ : ‖ζ‖ = 1 := by
      dsimp [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hc), div_self (norm_ne_zero_iff.mpr hc)]
    have hrel : normalizeSphere (c • q) = ζ • normalizeSphere q := by
      ext i
      have hsq_eq : ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 = sq := rfl
      simp only [normalizeSphere, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hsq_eq]
      have hf : ‖c‖ ^ 2 * ‖q 0‖ ^ 2 + ‖c‖ ^ 2 * ‖q 1‖ ^ 2 + ‖c‖ ^ 2 * ‖q 2‖ ^ 2 = ‖c‖ ^ 2 * sq := by
        dsimp [sq]; ring
      rw [hf, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
      dsimp [ζ]; push_cast
      have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      have hsn : (Real.sqrt sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq_pos).ne'
      field_simp [hcn, hsn]
    rw [hrel]
    exact hW_inv _ hqW ζ hζ
  obtain ⟨yU, xU, hyU_notS, hQU, hxU_in⟩ := hdense_hit hU_sub hOU_open hOU_eq hU_ne hU_inv
  have hV_inv : ∀ p ∈ V, ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • p ∈ V := by
    intro p hpV ζ hζ
    refine ⟨?_, fun hmemU => hpV.2 ?_⟩
    · constructor
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]; exact hpV.1.1
      · simp only [Pi.smul_apply, smul_eq_mul, qfPoly_homog, hpV.1.2, mul_zero]
    · have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
      simpa [smul_smul, inv_mul_cancel₀ hζ0] using hU_inv _ hmemU ζ⁻¹ (by rw [norm_inv, hζ, inv_one])
  obtain ⟨yV, xV, hyV_notS, hQV, hxV_in⟩ :=
    hdense_hit (W := V) (fun _ h => h.1) hOV_open hOV_eq hV_ne hV_inv
  have hk_ge1 : 1 ≤ k₀ := by
    rw [← hk_const yU hyU_notS]
    exact Finset.card_pos.mpr ⟨xU, Finset.mem_filter.mpr ⟨(hroots_mem yU xU).mpr hQU, hxU_in⟩⟩
  have hk_le2 : k₀ ≤ 2 := by
    rw [← hk_const yV hyV_notS]
    have hlt : (uRoots yV).card < (rootsOf yV).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hmem : xV ∈ uRoots yV := heq ▸ (hroots_mem yV xV).mpr hQV
        exact hxV_in.2 (Finset.mem_filter.mp hmem).2⟩)
    have hcard3 := hroots_card yV hyV_notS
    dsimp only [kCount]
    omega
  -- Define the monic polynomial factor P_y(X) = ∏_{x ∈ uRoots y} (X - C x) of degree k₀ ∈ {1, 2}!
  -- Its coefficients c_j(y) are elementary symmetric polynomials in uRoots y, holomorphic on Sᶜ
  -- with polynomial growth, hence polynomials p_j ∈ ℂ[Y]!
  let coeffFn (j : ℕ) (y : ℂ) : ℂ :=
    (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)).coeff j
  have hcoeff_diff : ∀ j : ℕ, DifferentiableOn ℂ (coeffFn j) ((S : Set ℂ)ᶜ) := by
    intro j y₀ hy₀
    obtain ⟨r, f0, f1, f2, hr, hrS, hf0_sm, hf1_sm, hf2_sm, hroots_eq, hpres⟩ := hlocal_roots y₀ hy₀
    -- Locally on ball y₀ r, ∏_{x ∈ uRoots y} (X - C x) is a FIXED subproduct of (X - f0 y)(X - f1 y)(X - f2 y)!
    let g0 (y : ℂ) : ℂ[X] := if inU y₀ (f0 y₀) then Polynomial.X - Polynomial.C (f0 y) else 1
    let g1 (y : ℂ) : ℂ[X] := if inU y₀ (f1 y₀) then Polynomial.X - Polynomial.C (f1 y) else 1
    let g2 (y : ℂ) : ℂ[X] := if inU y₀ (f2 y₀) then Polynomial.X - Polynomial.C (f2 y) else 1
    have hprod_eq : ∀ y ∈ Metric.ball y₀ r,
        (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)) = g0 y * g1 y * g2 y := by
      intro y hy
      obtain ⟨hry, h01, h02, h12⟩ := hroots_eq y hy
      obtain ⟨hp0, hp1, hp2⟩ := hpres y hy
      dsimp [uRoots, g0, g1, g2]
      rw [hry, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      simp only [hp0, hp1, hp2]
      split_ifs <;> simp [Finset.prod_insert, h01, h02, h12, mul_assoc]
    -- Each coefficient of g0 y * g1 y * g2 y is a polynomial in f0 y, f1 y, f2 y, hence holomorphic!
    have hcoeff_g_diff : ∀ (m : ℕ), DifferentiableOn ℂ (fun y => (g0 y * g1 y * g2 y).coeff m) (Metric.ball y₀ r) := by
      have hlin : ∀ (fi : ℂ → ℂ) (P : Prop) [Decidable P], DifferentiableOn ℂ fi (Metric.ball y₀ r) →
          ∀ m : ℕ, DifferentiableOn ℂ (fun y => (if P then Polynomial.X - Polynomial.C (fi y) else (1 : ℂ[X])).coeff m)
            (Metric.ball y₀ r) := by
        intro fi P _ hfi m
        split_ifs
        · rcases m with _ | _ | m
          · simpa using hfi.neg
          · simp
          · simp
        · exact differentiableOn_const _
      have hmul_diff : ∀ (A B : ℂ → ℂ[X]),
          (∀ m, DifferentiableOn ℂ (fun y => (A y).coeff m) (Metric.ball y₀ r)) →
          (∀ m, DifferentiableOn ℂ (fun y => (B y).coeff m) (Metric.ball y₀ r)) →
          ∀ m, DifferentiableOn ℂ (fun y => (A y * B y).coeff m) (Metric.ball y₀ r) := by
        intro A B hA hB m
        have heq := funext fun y => Polynomial.coeff_mul (A y) (B y) m
        rw [heq]
        exact DifferentiableOn.fun_sum fun (p : ℕ × ℕ) _ => (hA p.1).mul (hB p.2)
      exact hmul_diff (fun y => g0 y * g1 y) g2
        (hmul_diff g0 g1
          (hlin f0 _ (hf0_sm.differentiableOn (by simp)))
          (hlin f1 _ (hf1_sm.differentiableOn (by simp))))
        (hlin f2 _ (hf2_sm.differentiableOn (by simp)))
    have hloc := (hcoeff_g_diff j).differentiableAt (Metric.ball_mem_nhds y₀ hr)
    have hev : coeffFn j =ᶠ[𝓝 y₀] fun y => (g0 y * g1 y * g2 y).coeff j := by
      filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
      exact congrArg (fun Q : ℂ[X] => Q.coeff j) (hprod_eq y hy)
    exact (hloc.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Polynomial growth bound on every coeffFn j (using norm_root_qfCubicAt_le!)
  have hcoeff_bound : ∀ j : ℕ, ∃ C : ℝ, ∀ y : ℂ, y ∉ S →
      ‖coeffFn j y‖ ≤ C * (1 + ‖y‖) ^ 9 := by
    intro j
    -- By induction on Finset t ⊆ rootsOf y of size ≤ 3: ‖(∏_{x ∈ t} (X - C x)).coeff j‖ ≤ (1 + 10*(1+‖y‖)^3)^t.card
    have hprod_le : ∀ (y : ℂ) (t : Finset ℂ), t ⊆ rootsOf y → t.card ≤ 3 →
        ∀ m : ℕ, ‖(∏ x ∈ t, (Polynomial.X - Polynomial.C x)).coeff m‖ ≤
          (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card := by
      intro y t
      induction t using Finset.induction_on with
      | empty =>
        intro _ _ m
        simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
        rw [Polynomial.coeff_one]
        split_ifs <;> simp
      | @insert a t hat ih =>
        intro hsub hcard m
        rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ]
        have ha_root : qfPoly a y 1 = 0 := (hroots_mem y a).mp (hsub (Finset.mem_insert_self a t))
        have ha_le : ‖a‖ ≤ 10 * (1 + ‖y‖) ^ 3 := norm_root_qfCubicAt_le ha_root
        have ht_sub : t ⊆ rootsOf y := (Finset.subset_insert a t).trans hsub
        have ht_card : t.card ≤ 3 := by
          rw [Finset.card_insert_of_notMem hat] at hcard; omega
        set P := ∏ x ∈ t, (Polynomial.X - Polynomial.C x)
        have hrew : ((Polynomial.X - Polynomial.C a) * P).coeff m =
            (if m = 0 then 0 else P.coeff (m - 1)) - a * P.coeff m := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          cases m with
          | zero => simp
          | succ k => simp
        rw [hrew]
        have h1 : ‖if m = 0 then (0 : ℂ) else P.coeff (m - 1)‖ ≤ (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card := by
          split_ifs
          · rw [norm_zero]; positivity
          · exact ih ht_sub ht_card (m - 1)
        have h2 : ‖a * P.coeff m‖ ≤ 10 * (1 + ‖y‖) ^ 3 * (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card := by
          rw [norm_mul]
          exact mul_le_mul ha_le (ih ht_sub ht_card m) (norm_nonneg _) (by positivity)
        calc ‖(if m = 0 then (0 : ℂ) else P.coeff (m - 1)) - a * P.coeff m‖
            ≤ ‖if m = 0 then (0 : ℂ) else P.coeff (m - 1)‖ + ‖a * P.coeff m‖ := norm_sub_le _ _
          _ ≤ (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card +
                10 * (1 + ‖y‖) ^ 3 * (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card := add_le_add h1 h2
          _ = (1 + 10 * (1 + ‖y‖) ^ 3) ^ t.card * (1 + 10 * (1 + ‖y‖) ^ 3) := by ring
    refine ⟨11 ^ 3, fun y hy => ?_⟩
    have hcard_le : (uRoots y).card ≤ 3 := by
      have := hk_const y hy; dsimp [kCount] at this; omega
    have h1 := hprod_le y (uRoots y) (Finset.filter_subset _ _) hcard_le j
    have hbase : 1 + 10 * (1 + ‖y‖) ^ 3 ≤ 11 * (1 + ‖y‖) ^ 3 := by
      have : (1 : ℝ) ≤ (1 + ‖y‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg y])
      linarith
    have hge1 : (1 : ℝ) ≤ 1 + 10 * (1 + ‖y‖) ^ 3 := by
      have : 0 ≤ (1 + ‖y‖) ^ 3 := by positivity
      linarith
    calc ‖coeffFn j y‖ ≤ (1 + 10 * (1 + ‖y‖) ^ 3) ^ (uRoots y).card := h1
      _ ≤ (1 + 10 * (1 + ‖y‖) ^ 3) ^ 3 := pow_le_pow_right₀ hge1 hcard_le
      _ ≤ (11 * (1 + ‖y‖) ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
      _ = 11 ^ 3 * (1 + ‖y‖) ^ 9 := by ring
  -- Extend each coeffFn j to a polynomial p_j ∈ ℂ[Y]!
  have hex_poly : ∀ j : ℕ, ∃ p : ℂ[X], ∀ y : ℂ, y ∉ S → coeffFn j y = p.eval y := fun j => by
    obtain ⟨C, hC⟩ := hcoeff_bound j
    exact extend_across_finset_eq_polynomial S (hcoeff_diff j) hC
  choose pCoeff hpCoeff using hex_poly
  -- Assemble the monic factor F ∈ (ℂ[Y])[X] of degree k₀ ∈ {1, 2}!
  let F : (ℂ[X])[X] := ∑ j ∈ Finset.range (k₀ + 1), Polynomial.monomial j (pCoeff j)
  have hF_eval : ∀ y : ℂ, y ∉ S →
      F.map (Polynomial.evalRingHom y) = ∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x) := by
    intro y hy
    have hdeg_prod : (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)).natDegree = k₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact hk_const y hy
    ext j
    rw [Polynomial.coeff_map]
    dsimp only [F]
    rw [coeff_finset_sum', map_sum]
    by_cases hj : j < k₀ + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same, Polynomial.coe_evalRingHom]
        exact (hpCoeff j y hy).symm
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero fun i hi => by
        have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
        simp [Polynomial.coeff_monomial, hij]]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)).natDegree < j)]
  -- Show F has leading coefficient 1 (monic of degree k₀)
  have hp_lead : pCoeff k₀ = 1 := by
    have hinf_eq : ∀ y : ℂ, y ∉ S → (pCoeff k₀ - 1).eval y = 0 := by
      intro y hy
      rw [Polynomial.eval_sub, Polynomial.eval_one, ← hpCoeff k₀ y hy]
      have hmon : (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
      have hdeg : (∏ x ∈ uRoots y, (Polynomial.X - Polynomial.C x)).natDegree = k₀ := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
        exact hk_const y hy
      have hc : coeffFn k₀ y = 1 := by
        dsimp [coeffFn]; rw [← hdeg]; exact hmon.coeff_natDegree
      rw [hc, sub_self]
    by_contra hne
    have hsub_ne : pCoeff k₀ - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hsub_inf : ((S : Set ℂ)ᶜ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff S.finite_toSet
    have hsub_roots : ((S : Set ℂ)ᶜ) ⊆ ((pCoeff k₀ - 1).roots.toFinset : Set ℂ) := fun y hy =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (hinf_eq y hy))
    exact hsub_inf (((pCoeff k₀ - 1).roots.toFinset).finite_toSet.subset hsub_roots)
  have hF_deg : F.natDegree = k₀ := by
    apply le_antisymm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have := Finset.mem_range.mp hj
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      dsimp only [F]
      rw [coeff_finset_sum']
      rw [Finset.sum_eq_single k₀]
      · rw [Polynomial.coeff_monomial_same, hp_lead]; exact one_ne_zero
      · intro i _ hik; simp [Polynomial.coeff_monomial, hik]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hF_monic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hF_deg]
    dsimp only [F]
    rw [coeff_finset_sum']
    rw [Finset.sum_eq_single k₀]
    · rw [Polynomial.coeff_monomial_same, hp_lead]
    · intro i _ hik; simp [Polynomial.coeff_monomial, hik]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Divide qfPolyY ℂ by monic F in (ℂ[Y])[X]: the remainder R vanishes for all y ∉ S, hence R = 0!
  let R : (ℂ[X])[X] := Polynomial.modByMonic (Stage2.qfPolyY ℂ) F
  have hR_zero : R = 0 := by
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun j => ?_
    change R.coeff j = 0
    by_contra hne
    have hsub_inf : ((S : Set ℂ)ᶜ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff S.finite_toSet
    have hsub_roots : ((S : Set ℂ)ᶜ) ⊆ ((R.coeff j).roots.toFinset : Set ℂ) := by
      intro y hy
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      have hdiv_y : F.map (Polynomial.evalRingHom y) ∣ qfCubicAt y := by
        rw [hF_eval y hy]
        have hfull : qfCubicAt y = ∏ x ∈ rootsOf y, (Polynomial.X - Polynomial.C x) := by
          have hnodup : (qfCubicAt y).roots.Nodup :=
            Polynomial.nodup_roots (qfCubicAt_separable (hS y hy))
          have hsp := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits (qfCubicAt y))
          rw [(qfCubicAt_monic y).leadingCoeff, map_one, one_mul] at hsp
          have hprod_eq : (Multiset.map (fun x => Polynomial.X - Polynomial.C x) (qfCubicAt y).roots).prod =
              ∏ x ∈ rootsOf y, (Polynomial.X - Polynomial.C x) := by
            change _ = (Multiset.map (fun x => Polynomial.X - Polynomial.C x) (rootsOf y).val).prod
            have hval : (rootsOf y).val = (qfCubicAt y).roots := Multiset.dedup_eq_self.mpr hnodup
            rw [hval]
          rw [hsp, hprod_eq]
        rw [hfull]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have hrem_map : R.map (Polynomial.evalRingHom y) =
          Polynomial.modByMonic (qfCubicAt y) (F.map (Polynomial.evalRingHom y)) := by
        have hQ_map : (Stage2.qfPolyY ℂ).map (Polynomial.evalRingHom y) = qfCubicAt y := by
          simp [Stage2.qfPolyY, qfCubicAt]
        rw [← hQ_map]
        exact Polynomial.map_modByMonic (Polynomial.evalRingHom y) hF_monic
      have hrem0 : R.map (Polynomial.evalRingHom y) = 0 := by
        rw [hrem_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic.map _)).mpr hdiv_y
      have hc := congrArg (fun Q : ℂ[X] => Q.coeff j) hrem0
      simpa using hc
    exact hsub_inf ((R.coeff j).roots.toFinset.finite_toSet.subset hsub_roots)
  -- Therefore F ∣ qfPolyY ℂ in (ℂ[Y])[X], contradicting irreducibility of qfPolyY_ratFunc ℂ!
  have hFdvd : F ∣ Stage2.qfPolyY ℂ := (Polynomial.modByMonic_eq_zero_iff_dvd hF_monic).mp hR_zero
  obtain ⟨G, hFG⟩ := hFdvd
  let F_rf : (RatFunc ℂ)[X] := F.map (algebraMap ℂ[X] (RatFunc ℂ))
  let G_rf : (RatFunc ℂ)[X] := G.map (algebraMap ℂ[X] (RatFunc ℂ))
  have hfac : Stage2.qfPolyY_ratFunc ℂ = F_rf * G_rf := by
    dsimp [Stage2.qfPolyY_ratFunc, F_rf, G_rf]
    rw [hFG, Polynomial.map_mul]
  have hF_rf_deg : F_rf.natDegree = k₀ := by
    rw [Polynomial.Monic.natDegree_map hF_monic, hF_deg]
  have hG_rf_ne : G_rf ≠ 0 := fun h0 =>
    (Stage2.qfPolyY_ratFunc_monic ℂ).ne_zero (by rw [hfac, h0, mul_zero])
  have hF_rf_ne : F_rf ≠ 0 := (hF_monic.map _).ne_zero
  have hG_rf_deg : G_rf.natDegree = 3 - k₀ := by
    have hsum := Polynomial.natDegree_mul hF_rf_ne hG_rf_ne
    rw [← hfac, Stage2.qfPolyY_ratFunc_natDegree ℂ, hF_rf_deg] at hsum
    omega
  have hirr := Stage2.qfPolyY_ratFunc_irreducible ℂ
  rcases hirr.isUnit_or_isUnit hfac with hFu | hGu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hFu; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hGu; omega

end BdmtvSplitCartan13.Stage3
