import Lib.Analytic.Landau
import New.Reduction.Zeros.PrimeError

/-!
# The one-sided criterion for a nonvanishing half-plane over a totally real field `k`

* `New.IsPolar.order_eq_of_le_real` (`lem:propagation`, Roadmap §3.1): propagation of vanishing
  orders from the real interval `(β, 1)` to the half-plane `re s > β`.
* `New.LFunction_ne_zero_of_primeRemainder_le` (`thm:criterion`, Roadmap §3.1 & `#1073` Steer
  `#1239` intrinsic CM host `F = k(√-δ)`): an eventual upper bound on the intrinsic polar prime
  remainder for every totally positive degree-one prime generator `δ ≡ δ₀ [MOD q₀ 𝓞 k]`, together
  with `ERH.Target1_choice_of_d k`, excludes zeros `ρ ≠ 1` of
  `New.entireRayHeckeL k (New.normRayClassChar k ψ)` in `re ρ > β`.
* `ERH.main_of_polar_family` & `ERH.dedekindZeta_nonvanishing_of_polar_family`: intrinsic assembly
  from any polar-family one-sided bound and `ERH.Target1_choice_of_d k`.
* `New.hasPrimeDensity_totallyPositive_prime_modEq` & `ERH.target1_choice_of_d_of_box_count`:
  narrow ray-class prime-element density and reduction of `ERH.Target1_choice_of_d k` to a box count.

## Relation to the literature

Related work: M. Suzuki, On variants of Chebyshev's conjecture, arXiv 2411.07436, 2024;
Montgomery–Vaughan, Multiplicative Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von
Tschebyschef, 1905.

## Superseded transitional declarations

The former `ℚ`-only identification lemmas `New.isEntireRayHeckeL_mul_quad_rat` and
`New.entireRayHeckeL_mul_quad_rat` are strictly superseded by the arbitrary totally-real-field
`New.quadRayClassChar` + `ERH.main_of_polar_family` pipeline.
-/

open Complex Filter Nat Real Set MeasureTheory Topology NumberField

/-- **Propagation lemma (`lem:propagation`, Roadmap §3.1).** Let `u : ℝ → ℝ` be polar with residue
`r : ℂ → ℂ`, `h > 0`, `β > 0`, and `n, t : ℂ → ℕ` total-order functions such that `r 1 = 0`,
`r s = (n s - t s) / (h · s (1 - s))` for `s ≠ 1` with `re s > β`, both `n` and `t` vanish at
real `x ≥ 1`, and `t x ≤ n x` at every real `x ∈ (β, 1)`. If `u v ≤ exp ((β - 1) v)` for all large
`v`, then `t ρ = n ρ` for every `ρ ≠ 1` with `re ρ > β`. -/
lemma New.IsPolar.order_eq_of_le_real {u : ℝ → ℝ} {r : ℂ → ℂ} (h_polar : IsPolar u r)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {n t : ℂ → ℕ}
    (hr_one : r 1 = 0)
    (hr : ∀ s : ℂ, β < s.re → s ≠ 1 → r s = ((n s : ℂ) - t s) / h / (s * (1 - s)))
    (h_ge_one : ∀ x : ℝ, 1 ≤ x → n x = 0 ∧ t x = 0)
    (h_real : ∀ x : ℝ, β < x → x < 1 → t x ≤ n x)
    (h_exp : ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    t ρ = n ρ := by
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
    · have hx_ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx_lt.ne
      have h_real_eq : r x = ((((n x : ℝ) - t x) / h / (x * (1 - x)) : ℝ) : ℂ) := by
        rw [hr x (by simpa using hx) hx_ne]
        push_cast
        rfl
      rw [h_real_eq, ofReal_re]
      have h_num : (0 : ℝ) ≤ (n x : ℝ) - t x := sub_nonneg.2 (Nat.cast_le.2 (h_real x hx hx_lt))
      have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_lt.le)
      positivity
    · simp [hr_one]
    · have hx_ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx_gt.ne'
      obtain ⟨hn, ht⟩ := h_ge_one x hx_gt.le
      rw [hr x (by simpa using hx) hx_ne, hn, ht]
      simp
  have h_landau : r ρ = 0 :=
    h_polar.landau hβ.le h_nonneg (C' := 1) (by simpa using h_exp) hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (hβ.trans hρ_re)
  rw [hr ρ hρ_re hρ_ne] at h_landau
  have h_sub_zero : (n ρ : ℂ) - t ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, hh.ne'] using h_landau
  exact_mod_cast (sub_eq_zero.1 h_sub_zero).symm

/-- **Theorem `thm:criterion` (Intrinsic one-sided criterion over a totally real field `k`,
Roadmap §3.1 & `#1073` Steer `#1239`).** Let `k` be totally real, `q₀` a positive multiple of
`8 * rad(d_k) * f(k^ab)`, `δ₀ : 𝓞 k` totally positive with `(8 : 𝓞 k) ∣ δ₀ + 1` and
`IsCoprime δ₀ (q₀ : 𝓞 k)`, and `β > 1/2`. Assume `ERH.Target1_choice_of_d k`, and suppose that for
every totally positive degree-one prime generator `δ : 𝓞 k` unramified over `ℚ` with
`(q₀ : 𝓞 k) ∣ δ - δ₀`, there is a polar remainder function `u_δ : ℝ → ℝ` with residue
`(n(s) - t_δ(s)) / (φ(q₀) * s * (1 - s))` (and `0` at `1`) satisfying `u_δ v ≤ exp ((β - 1) * v)`
for all large `v` (entire continuation and nonvanishing on `Re s > 31 / 32`, hence on `Re s ≥ 1`,
for both `New.entireRayHeckeL k (New.normRayClassChar k ξ)` and
`New.entireRayHeckeL k (RayOperations.mul (New.normRayClassChar k ξ) η_δ)` are discharged
unconditionally via `New.entireRayHeckeL_ne_zero_of_re_gt`). Then
`New.entireRayHeckeL k (New.normRayClassChar k ψ) ρ ≠ 0` for every
`ψ : DirichletCharacter ℂ q₀` and every `ρ ≠ 1` with `re ρ > β`. -/
theorem New.LFunction_ne_zero_of_primeRemainder_le
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hTarget1 : ERH.Target1_choice_of_d k)
    {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 * discrRad k * abelianConductor k ∣ q₀)
    {δ₀ : 𝓞 k} (hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re)
    (hδ₀_8 : (8 : 𝓞 k) ∣ δ₀ + 1) (hδ₀_cop : IsCoprime δ₀ (q₀ : 𝓞 k))
    {β : ℝ} (hβ : 1 / 2 < β)
    (h_polar_family : ∀ (δ : 𝓞 k)
      (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
      (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
      (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
      (hδ_cong : (q₀ : 𝓞 k) ∣ δ - δ₀),
      let h8q : 8 ∣ q₀ :=
        ((dvd_mul_right 8 (discrRad k)).trans (dvd_mul_right _ (abelianConductor k))).trans hq₀
      let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
      ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
        IsPolar u r ∧
        r 1 = 0 ∧
        (∀ s : ℂ, s ≠ 1 → r s =
          (((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
            ((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt
                  (New.entireRayHeckeL k
                    (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                      (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
          (φ q₀ : ℝ) / (s * (1 - s))) ∧
        ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k ψ) ρ ≠ 0 := by
  by_cases hρ_ge : 1 ≤ ρ.re
  · exact New.entireNormHeckeL_ne_zero_of_re_gt k ψ (by linarith)
  have hρ_lt : ρ.re < 1 := not_le.1 hρ_ge
  obtain ⟨δ, hδ_pos, hδ_cong, hδ_prime, hδ_discr, hA, hB⟩ :=
    hTarget1 q₀ hq₀ hδ₀_pos hδ₀_8 hδ₀_cop (hβ.trans hρ_re) hρ_lt
  obtain ⟨u, r, h_polar, hr_one, hr, h_exp₀⟩ :=
    h_polar_family δ hδ_pos hδ_prime hδ_discr hδ_cong
  have h8q : 8 ∣ q₀ :=
    ((dvd_mul_right 8 (discrRad k)).trans (dvd_mul_right _ (abelianConductor k))).trans hq₀
  let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
  have hm_q₀ : Ideal.span {(q₀ : 𝓞 k)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (NeZero.ne q₀))
  have hm_ne : Ideal.span {(q₀ : 𝓞 k)} * Ideal.span {δ} ≠ ⊥ := by
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hpos := hδ_pos (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
      simp [h0] at hpos
    exact mul_ne_zero hm_q₀ (mt Ideal.span_singleton_eq_bot.1 hδ_ne)
  have h_untwist_ne (ξ : DirichletCharacter ℂ q₀) {s : ℂ} (hs : 1 ≤ s.re) :
      New.entireRayHeckeL k (New.normRayClassChar k ξ) s ≠ 0 :=
    New.entireNormHeckeL_ne_zero_of_re_gt k ξ (by linarith)
  have h_twist_ne (ξ : DirichletCharacter ℂ q₀) {s : ℂ} (hs : 1 ≤ s.re) :
      New.entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) s ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt k hm_ne
      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)
      (by linarith)
  have h_ord_untwist (ξ : DirichletCharacter ℂ q₀) (s : ℂ) :
      analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s = 0 ↔
        New.entireRayHeckeL k (New.normRayClassChar k ξ) s ≠ 0 :=
    New.analyticOrderNatAt_entireRayHeckeL_eq_zero_iff hm_q₀ (New.normRayClassChar k ξ) s
  have h_ord_twist (ξ : DirichletCharacter ℂ q₀) (s : ℂ) :
      analyticOrderNatAt
        (New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)) s = 0 ↔
        New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) s ≠ 0 := by
    let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η
    have h_ne_top : analyticOrderAt (New.entireRayHeckeL k χ_tw) s ≠ ⊤ := fun h_top ↦
      h_twist_ne ξ (s := 1) (by simp)
        (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ New.analyticAt_entireRayHeckeL k χ_tw z)
          isPreconnected_univ (Set.mem_univ s) (analyticOrderAt_eq_top.1 h_top) (Set.mem_univ 1))
    rw [← (New.analyticAt_entireRayHeckeL k χ_tw s).analyticOrderAt_eq_zero,
      ← Nat.cast_analyticOrderNatAt h_ne_top, Nat.cast_eq_zero]
  have h_punct (ξ : DirichletCharacter ℂ q₀) :
      ∀ᶠ z : ℂ in 𝓝[≠] (ρ.re : ℂ),
        New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) z ≠ 0 := by
    let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η
    rcases (New.analyticAt_entireRayHeckeL k χ_tw (ρ.re : ℂ)).eventually_eq_zero_or_eventually_ne_zero
      with h_zero | h_ne
    · exfalso
      have h_all : Set.EqOn (New.entireRayHeckeL k χ_tw) 0 Set.univ :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ New.analyticAt_entireRayHeckeL k χ_tw z)
          isPreconnected_univ (Set.mem_univ (ρ.re : ℂ)) h_zero
      exact h_twist_ne ξ le_rfl (h_all (Set.mem_univ (1 : ℂ)))
    · exact h_ne
  have h_punct_all :
      ∀ᶠ z : ℂ in 𝓝[≠] (ρ.re : ℂ),
        ∀ ξ : DirichletCharacter ℂ q₀,
          New.entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) z ≠ 0 :=
    eventually_all.2 h_punct
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.1 h_punct_all
  let β' : ℝ := max β (ρ.re - ε / 2)
  have hβ_le : β ≤ β' := le_max_left _ _
  have hβ'_lt : β' < ρ.re := max_lt hρ_re (by linarith)
  have hβ'_pos : 0 < β' := by linarith
  let n (s : ℂ) : ℕ :=
    ∑ ξ : DirichletCharacter ℂ q₀,
      analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s
  let t (s : ℂ) : ℕ :=
    ∑ ξ : DirichletCharacter ℂ q₀,
      analyticOrderNatAt
        (New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)) s
  have h_real (x : ℝ) (hx_gt : β' < x) (hx_lt : x < 1) : t x ≤ n x := by
    by_cases hx_ge : ρ.re ≤ x
    · exact hA x hx_ge hx_lt
    · have hx_lt_re : x < ρ.re := not_le.1 hx_ge
      have h_dist : dist (x : ℂ) (ρ.re : ℂ) < ε := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (sub_neg.2 hx_lt_re)]
        have : ρ.re - ε / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx_gt
        linarith
      have h_ne : (x : ℂ) ≠ (ρ.re : ℂ) := by exact_mod_cast hx_lt_re.ne
      have h_all_ne := hε_sub ⟨Metric.mem_ball.2 h_dist, h_ne⟩
      have ht_zero : t x = 0 := Finset.sum_eq_zero fun ξ _ ↦
        (h_ord_twist ξ (x : ℂ)).2 (h_all_ne ξ)
      omega
  have h_exp : ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β' - 1) * v) := by
    filter_upwards [h_exp₀, eventually_ge_atTop (0 : ℝ)] with v hv hv0
    exact hv.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hv0))
  have h_eq : t ρ = n ρ := by
    refine h_polar.order_eq_of_le_real
      (h := (φ q₀ : ℝ)) (Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos q₀))) hβ'_pos
      (n := n) (t := t) hr_one (fun s _ hs1 ↦ hr s hs1) (fun x hx ↦ ?_) h_real h_exp hρ_ne hβ'_lt
    exact ⟨Finset.sum_eq_zero fun ξ _ ↦ (h_ord_untwist ξ x).2 (h_untwist_ne ξ (by simpa using hx)),
      Finset.sum_eq_zero fun ξ _ ↦ (h_ord_twist ξ x).2 (h_twist_ne ξ (by simpa using hx))⟩
  have ht_ρ : t ρ = 0 := Finset.sum_eq_zero fun ξ _ ↦ (h_ord_twist ξ ρ).2 (hB ξ)
  have h_count : n ρ = 0 := h_eq.symm.trans ht_ρ
  exact (h_ord_untwist ψ ρ).1 (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))

section IntrinsicAssembly

open scoped Classical

/-- **Level-change Euler-factor identity for `New.entireRayHeckeL` on `New.normRayClassChar`.**
For any number field `k`, moduli `q ∣ q₀`, and `χ : DirichletCharacter ℂ q`, inducing `χ` from `q`
to `q₀` preserves `(New.normRayClassChar k _).IsPrincipal` and multiplies
`New.entireRayHeckeL k (New.normRayClassChar k χ)` by the finite Euler product
`∏_{v ∣ q₀, q.Coprime v.q} (1 - χ(v.q) v.q^{-s})` everywhere on `ℂ`. -/
theorem ERH.entireNormHeckeL_changeLevel_eq_mul_prod
    (k : Type) [Field k] [NumberField k]
    {q q₀ : ℕ} [NeZero q] [NeZero q₀] (hq : q ∣ q₀) (χ : DirichletCharacter ℂ q) :
    let Q : Finset (New.FinPlace k) :=
      (q₀.primeFactors.biUnion (New.finPlacesAbove k)).filter fun v ↦ q.Coprime v.q
    ((New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal ↔
      (New.normRayClassChar k χ).IsPrincipal) ∧
    ∀ s : ℂ, New.entireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq)) s =
      New.entireRayHeckeL k (New.normRayClassChar k χ) s *
        ∏ v ∈ Q, (1 - χ v.q * (v.q : ℂ) ^ (-s)) := by
  intro Q
  let L₁ := New.entireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq))
  let L₀ := New.entireRayHeckeL k (New.normRayClassChar k χ)
  have hL₁ : New.IsEntireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq)) L₁ :=
    New.isEntireRayHeckeL_normRayClassChar k (χ.changeLevel hq)
  have hL₀ : New.IsEntireRayHeckeL k (New.normRayClassChar k χ) L₀ :=
    New.isEntireRayHeckeL_normRayClassChar k χ
  have h_eq₁ : New.entireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq)) = L₁ := rfl
  have h_eq₀ : New.entireRayHeckeL k (New.normRayClassChar k χ) = L₀ := rfl
  let P (s : ℂ) : ℂ := ∏ v ∈ Q, (1 - χ v.q * (v.q : ℂ) ^ (-s))
  let a (v : New.FinPlace k) : ℂ := χ v.q
  have ha (v : New.FinPlace k) : ‖a v‖ ≤ 1 := χ.norm_le_one _
  have h_ind (v : New.FinPlace k) :
      Set.indicator (Q : Set (New.FinPlace k))ᶜ a v = (χ.changeLevel hq) v.q := by
    have hq_pos : 0 < v.q := v.q_pos
    have h_mem_Q : v ∈ Q ↔ ¬q₀.Coprime v.q ∧ q.Coprime v.q := by
      simp only [Q, Finset.mem_filter, Finset.mem_biUnion, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨p, ⟨hp, hp_dvd, -⟩, hv_mem⟩, h_cop_q⟩
        refine ⟨fun h_cop ↦ ?_, h_cop_q⟩
        have hp_dvd_q : p ∣ v.q := by
          have : Fact p.Prime := ⟨hp⟩
          rw [v.q_eq_pow_inertiaDeg ((New.mem_finPlacesAbove_iff hp).1 hv_mem)]
          exact dvd_pow_self p (Ideal.inertiaDeg_pos _ _).ne'
        exact hp.not_dvd_one (h_cop.symm.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_q hp_dvd)
      · rintro ⟨h_ncop, h_cop_q⟩
        have h_gcd_ne : q₀.gcd v.q ≠ 1 := h_ncop
        let p : ℕ := (q₀.gcd v.q).minFac
        have hp : p.Prime := Nat.minFac_prime h_gcd_ne
        have hp_dvd_q₀ : p ∣ q₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left q₀ v.q)
        have hp_dvd_vq : p ∣ v.q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right q₀ v.q)
        have h_ind_dvd : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 k) ∈ v.asIdeal →
            ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (r : 𝓞 k) ∈ v.asIdeal := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro hn0 hn
            rcases eq_or_ne n 1 with rfl | hn1
            · exact absurd (Ideal.eq_top_of_isUnit_mem v.asIdeal (by simpa using hn) isUnit_one)
                v.isPrime.ne_top
            let r := n.minFac
            have hr : r.Prime := Nat.minFac_prime hn1
            obtain ⟨k', hk'⟩ := Nat.minFac_dvd n
            have hmul' : (r : 𝓞 k) * (k' : 𝓞 k) ∈ v.asIdeal := by
              rw [← Nat.cast_mul, ← hk']; exact hn
            rcases v.isPrime.mem_or_mem hmul' with hr_mem | hk'_mem
            · exact ⟨r, hr, Nat.minFac_dvd n, hr_mem⟩
            · have hk'_ne : k' ≠ 0 := fun h0 ↦ by simp [h0] at hk'; exact hn0 hk'
              have hk'_lt : k' < n := by
                have hpos : 0 < k' := Nat.pos_of_ne_zero hk'_ne
                calc k' < 2 * k' := by omega
                  _ ≤ r * k' := Nat.mul_le_mul_right k' hr.two_le
                  _ = n := hk'.symm
              obtain ⟨r', hr', hr'_dvd, hr'_mem⟩ := ih k' hk'_lt hk'_ne hk'_mem
              exact ⟨r', hr', hr'_dvd.trans ⟨r, by rw [mul_comm]; exact hk'⟩, hr'_mem⟩
        obtain ⟨r, hr, -, hr_mem⟩ := h_ind_dvd v.q v.q_pos.ne' (Ideal.absNorm_mem v.asIdeal)
        have hv_mem : (p : 𝓞 k) ∈ v.asIdeal := by
          have : Fact r.Prime := ⟨hr⟩
          have hq_eq : v.q = r ^ v.asIdeal.inertiaDeg ℤ := v.q_eq_pow_inertiaDeg hr_mem
          have hp_eq : p = r :=
            (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow (hq_eq ▸ hp_dvd_vq))
          exact hp_eq ▸ hr_mem
        exact ⟨⟨p, ⟨hp, hp_dvd_q₀, NeZero.ne q₀⟩, (New.mem_finPlacesAbove_iff hp).2 hv_mem⟩, h_cop_q⟩
    by_cases h_mem : v ∈ Q
    · rw [Set.indicator_of_notMem (by simpa using h_mem)]
      have h_ncop : ¬q₀.Coprime v.q := (h_mem_Q.1 h_mem).1
      have h_nu : ¬IsUnit ((v.q : ℕ) : ZMod q₀) := by
        rwa [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
      exact (MulChar.map_nonunit _ h_nu).symm
    · rw [Set.indicator_of_mem (by simpa using h_mem)]
      by_cases h_cop_q₀ : q₀.Coprime v.q
      · have h_isCop : IsCoprime (v.q : ℤ) (q₀ : ℤ) := by exact_mod_cast h_cop_q₀.symm
        simpa [a] using (DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hq h_isCop).symm
      · have h_ncop_q : ¬q.Coprime v.q := fun hq_c ↦ h_mem (h_mem_Q.2 ⟨h_cop_q₀, hq_c⟩)
        have h_nu_q : ¬IsUnit ((v.q : ℕ) : ZMod q) := by
          rwa [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
        have h_nu_q₀ : ¬IsUnit ((v.q : ℕ) : ZMod q₀) := by
          rwa [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
        rw [show a v = 0 from MulChar.map_nonunit χ h_nu_q,
          MulChar.map_nonunit (χ.changeLevel hq) h_nu_q₀]
  obtain ⟨-, hP_one, h_erase⟩ := New.eulerProd_erase ha Q
  have h_real_eq (x : ℝ) (hx : 1 < x) :
      (if (New.normRayClassChar k χ).IsPrincipal then (x : ℂ) - 1 else 1) * L₁ x =
        (if (New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal then (x : ℂ) - 1 else 1) *
          (L₀ x * P x) := by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have h_tsum {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) :
        ∑' I : Ideal (𝓞 k), New.normRayClassChar k ψ I * (I.absNorm : ℂ) ^ (-(x : ℂ)) =
          New.eulerProd (fun v : New.FinPlace k ↦ ψ v.q) x := by
      let ψI : Ideal (𝓞 k) →* ℂ :=
        { toFun I := ψ I.absNorm
          map_one' := by simp
          map_mul' I J := by rw [map_mul Ideal.absNorm I J, Nat.cast_mul, map_mul] }
      have hψI (I : Ideal (𝓞 k)) : ‖ψI I‖ ≤ 1 := ψ.norm_le_one _
      have h_eq_fun : (fun I : Ideal (𝓞 k) ↦ New.normRayClassChar k ψ I * (I.absNorm : ℂ) ^ (-(x : ℂ))) =
          fun I : Ideal (𝓞 k) ↦ ψI I * (I.absNorm : ℂ) ^ (-(x : ℂ)) := by
        funext I
        by_cases hI : I = ⊥
        · subst hI
          have hx_ne : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 (zero_lt_one.trans hx).ne')
          simp [New.normRayClassChar_apply, Complex.zero_cpow hx_ne]
        · simp [New.normRayClassChar_apply, ite_eq_right hI, ψI]
      rw [h_eq_fun, (New.hasSum_eulerProd ψI hψI hx).tsum_eq]
      rfl
    rw [hL₁.2 x hx_re, hL₀.2 x hx_re, h_tsum (χ.changeLevel hq), h_tsum χ]
    have h_fun : (fun v : New.FinPlace k ↦ (χ.changeLevel hq) v.q) =
        Set.indicator (Q : Set (New.FinPlace k))ᶜ a := (funext h_ind).symm
    rw [h_fun, h_erase x hx]
    ring
  have hP_diff : Differentiable ℂ P := by
    have h_prod : ∀ T : Finset (New.FinPlace k),
        Differentiable ℂ (fun z : ℂ ↦ ∏ v ∈ T, (1 - χ v.q * (v.q : ℂ) ^ (-z))) := by
      intro T
      induction T using Finset.induction with
      | empty => simp [differentiable_const]
      | insert v T hv ih =>
        have h_eq : (fun z : ℂ ↦ ∏ w ∈ insert v T, (1 - χ w.q * (w.q : ℂ) ^ (-z))) =
            fun z ↦ (1 - χ v.q * (v.q : ℂ) ^ (-z)) * ∏ w ∈ T, (1 - χ w.q * (w.q : ℂ) ^ (-z)) :=
          funext fun z ↦ Finset.prod_insert hv
        rw [h_eq]
        refine Differentiable.mul (fun z ↦ ?_) ih
        exact (differentiableAt_const 1).sub ((differentiableAt_const (χ v.q)).mul
          ((differentiableAt_const _).cpow differentiableAt_id.neg
            (Or.inl (by exact_mod_cast v.q_pos))))
    exact h_prod Q
  have h_id_all : ∀ s : ℂ,
      (if (New.normRayClassChar k χ).IsPrincipal then s - 1 else 1) * L₁ s =
        (if (New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal then s - 1 else 1) * (L₀ s * P s) := by
    let f₁ (s : ℂ) : ℂ := (if (New.normRayClassChar k χ).IsPrincipal then s - 1 else 1) * L₁ s
    let f₂ (s : ℂ) : ℂ :=
      (if (New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal then s - 1 else 1) * (L₀ s * P s)
    have hf₁ : Differentiable ℂ f₁ := by
      refine Differentiable.mul ?_ hL₁.1
      split_ifs <;> fun_prop
    have hf₂ : Differentiable ℂ f₂ := by
      refine Differentiable.mul ?_ (hL₀.1.mul hP_diff)
      split_ifs <;> fun_prop
    have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f₁ z = f₂ z := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
      let x : ℝ := 2 + min (1 / 2) (δ / 2)
      have hx_gt : 1 < x := by
        have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        linarith
      have h_ne : (x : ℂ) ≠ 2 := by
        have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        exact_mod_cast (show x ≠ 2 by linarith)
      have h_dist : dist (x : ℂ) 2 < δ := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        have hle : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
        rw [show x - 2 = min (1 / 2) (δ / 2) by simp [x], abs_of_pos hpos]
        linarith
      exact ⟨(x : ℂ), hδ_sub ⟨Metric.mem_ball.2 h_dist, h_ne⟩, h_real_eq x hx_gt⟩
    intro s
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hf₁.analyticAt z) (fun z _ ↦ hf₂.analyticAt z)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_freq (Set.mem_univ s)
  have hL₁_one : L₁ 1 ≠ 0 := by
    rw [← h_eq₁]; exact New.entireNormHeckeL_ne_zero_of_re_gt k (χ.changeLevel hq) (by norm_num)
  have hL₀_one : L₀ 1 ≠ 0 := by
    rw [← h_eq₀]; exact New.entireNormHeckeL_ne_zero_of_re_gt k χ (by norm_num)
  have h_prin_iff :
      (New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal ↔
        (New.normRayClassChar k χ).IsPrincipal := by
    have h1 := h_id_all 1
    by_cases hp1 : (New.normRayClassChar k (χ.changeLevel hq)).IsPrincipal <;>
      by_cases hp0 : (New.normRayClassChar k χ).IsPrincipal
    · exact ⟨fun _ ↦ hp0, fun _ ↦ hp1⟩
    · simp only [hp1, hp0, ↓reduceIte, sub_self, zero_mul, one_mul] at h1
      exact absurd h1 hL₁_one
    · simp only [hp1, hp0, ↓reduceIte, sub_self, zero_mul, one_mul] at h1
      exact absurd h1.symm (mul_ne_zero hL₀_one hP_one)
    · exact ⟨fun h ↦ absurd h hp1, fun h ↦ absurd h hp0⟩
  refine ⟨h_prin_iff, fun s ↦ ?_⟩
  rw [h_eq₁, h_eq₀]
  have h_eq_ne : ∀ z : ℂ, z ≠ 1 → L₁ z = L₀ z * P z := fun z hz ↦ by
    have h := h_id_all z
    simp only [h_prin_iff] at h
    by_cases hp0 : (New.normRayClassChar k χ).IsPrincipal
    · simp only [hp0, ↓reduceIte] at h
      exact mul_left_cancel₀ (sub_ne_zero.2 hz) h
    · simpa [hp0] using h
  by_cases hs1 : s = 1
  · subst hs1
    have h_ev : L₁ =ᶠ[𝓝[≠] (1 : ℂ)] fun z ↦ L₀ z * P z :=
      eventually_nhdsWithin_of_forall fun z hz ↦ h_eq_ne z hz
    have h_t1 : Tendsto L₁ (𝓝[≠] (1 : ℂ)) (𝓝 (L₁ 1)) :=
      hL₁.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_t2 : Tendsto (fun z ↦ L₀ z * P z) (𝓝[≠] (1 : ℂ)) (𝓝 (L₀ 1 * P 1)) :=
      (hL₀.1.continuous.mul hP_diff.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h_t1 (h_t2.congr' h_ev.symm)
  · exact h_eq_ne s hs1

/-- **M9 Intrinsic Assembly (`ERH.main_of_polar_family`):** for any totally real number field `k`,
assuming `ERH.Target1_choice_of_d k` and the uniform intrinsic polar-family one-sided bound (for
every working modulus `q₀` divisible by `18480 * discrRad k * abelianConductor k`, residue class
`δ₀ = q₀ / 2 - 1`, exponent `β > 1 / 2`, and totally positive degree-one prime generator
`δ ≡ δ₀ [MOD q₀ 𝓞 k]`), every norm-composed Hecke `L`-function
`New.entireRayHeckeL k (New.normRayClassChar k χ)`
(`χ : DirichletCharacter ℂ q`, any `q ≥ 1`) is nonzero on the entire half-plane `Re ρ > 1 / 2`. -/
theorem ERH.main_of_polar_family
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hTarget1 : ERH.Target1_choice_of_d k)
    (h_polar_all : ∀ (q₀ : ℕ) [NeZero q₀]
      (hq₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀),
      ∀ {β : ℝ}, 1 / 2 < β →
      ∀ (δ : 𝓞 k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
        (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
        (hδ_cong : (q₀ : 𝓞 k) ∣ δ - ((q₀ / 2 - 1 : ℕ) : 𝓞 k)),
        let h16 : 16 ∣ q₀ :=
          ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
            ((dvd_mul_right _ _).trans hq₀)
        let h8q : 8 ∣ q₀ := (by decide : 8 ∣ 16).trans h16
        let hδ₀_8 : (8 : 𝓞 k) ∣ ((q₀ / 2 - 1 : ℕ) : 𝓞 k) + 1 := by
          obtain ⟨m, hm⟩ := h16
          have hpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp [hm] at hq₀; exact absurd (by simpa using hm) (NeZero.ne q₀)
            · exact hpos
          exact ⟨(m : 𝓞 k), by exact_mod_cast (show q₀ / 2 - 1 + 1 = 8 * m by omega)⟩
        let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
        ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
          New.IsPolar u r ∧
          r 1 = 0 ∧
          (∀ s : ℂ, s ≠ 1 → r s =
            (((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
              ((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt
                    (New.entireRayHeckeL k
                      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                        (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
            (φ q₀ : ℝ) / (s * (1 - s))) ∧
          ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  by_cases hρ_ge : 1 ≤ ρ.re
  · exact New.entireNormHeckeL_ne_zero_of_re_gt k χ (by linarith)
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ hρ_ge (by simp [h1])
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  let q₀ : ℕ := 18480 * New.discrRad k * New.abelianConductor k * q
  have hq₀_pos : 0 < q₀ := by
    have h1 : 0 < New.discrRad k := NeZero.pos _
    have h2 : 0 < New.abelianConductor k := NeZero.pos _
    have h3 : 0 < q := NeZero.pos q
    positivity
  have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
  have h16_dvd : 16 ∣ q₀ := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _
    decide
  have hq₀_18480 : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀ := dvd_mul_right _ q
  have hq₀_8 : 8 * New.discrRad k * New.abelianConductor k ∣ q₀ := by
    refine dvd_trans ?_ hq₀_18480
    exact mul_dvd_mul_right (mul_dvd_mul_right (by decide : 8 ∣ 18480) _) _
  have hq_dvd : q ∣ q₀ := dvd_mul_left q _
  let d₀ : ℕ := q₀ / 2 - 1
  have hd₀_pos : 0 < d₀ := by
    obtain ⟨m, hm⟩ := h16_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [hm] at hq₀_pos
      · exact hpos
    omega
  have hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (((d₀ : ℕ) : 𝓞 k) : k)).re := fun ψ ↦ by
    have hval : ((((d₀ : ℕ) : 𝓞 k) : k)) = (d₀ : k) := by simp
    rw [hval, map_natCast]
    simpa using Nat.cast_pos (α := ℝ).2 hd₀_pos
  have hδ₀_8 : (8 : 𝓞 k) ∣ ((d₀ : ℕ) : 𝓞 k) + 1 := by
    obtain ⟨m, hm⟩ := h16_dvd
    refine ⟨(m : 𝓞 k), ?_⟩
    have hnat : d₀ + 1 = 8 * m := by omega
    exact_mod_cast hnat
  have hδ₀_cop : IsCoprime ((d₀ : ℕ) : 𝓞 k) (q₀ : 𝓞 k) := by
    obtain ⟨m, hm⟩ := h16_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [hm] at hq₀_pos
      · exact hpos
    have hcop_nat : d₀.Coprime q₀ := by
      have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
      have h_eq : q₀ = 2 * (d₀ + 1) := by omega
      rw [h_eq]
      exact h_two.mul_right (by simp)
    have h_ic : IsCoprime (d₀ : ℤ) (q₀ : ℤ) := by exact_mod_cast hcop_nat
    obtain ⟨a, b, hab⟩ := h_ic
    refine ⟨(a : 𝓞 k), (b : 𝓞 k), ?_⟩
    exact_mod_cast hab
  have h_induced : New.entireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq_dvd)) ρ ≠ 0 :=
    New.LFunction_ne_zero_of_primeRemainder_le k hTarget1 hq₀_8 hδ₀_pos hδ₀_8 hδ₀_cop hβ
      (h_polar_all q₀ hq₀_18480 hβ)
      (χ.changeLevel hq_dvd) hρ_ne hβρ
  obtain ⟨-, h_change⟩ := ERH.entireNormHeckeL_changeLevel_eq_mul_prod k hq_dvd χ
  rw [h_change ρ] at h_induced
  exact left_ne_zero_of_mul h_induced

/-- **M9 Dedekind Zeta Specialisation (`ERH.dedekindZeta_nonvanishing_of_polar_family`):** under
the hypotheses of `ERH.main_of_polar_family`, the completed Dedekind zeta function
`New.entireRayHeckeL k (New.normRayClassChar k 1)` has no zero in `Re ρ > 1 / 2`. -/
theorem ERH.dedekindZeta_nonvanishing_of_polar_family
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hTarget1 : ERH.Target1_choice_of_d k)
    (h_polar_all : ∀ (q₀ : ℕ) [NeZero q₀]
      (hq₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀),
      ∀ {β : ℝ}, 1 / 2 < β →
      ∀ (δ : 𝓞 k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
        (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
        (hδ_cong : (q₀ : 𝓞 k) ∣ δ - ((q₀ / 2 - 1 : ℕ) : 𝓞 k)),
        let h16 : 16 ∣ q₀ :=
          ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
            ((dvd_mul_right _ _).trans hq₀)
        let h8q : 8 ∣ q₀ := (by decide : 8 ∣ 16).trans h16
        let hδ₀_8 : (8 : 𝓞 k) ∣ ((q₀ / 2 - 1 : ℕ) : 𝓞 k) + 1 := by
          obtain ⟨m, hm⟩ := h16
          have hpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp [hm] at hq₀; exact absurd (by simpa using hm) (NeZero.ne q₀)
            · exact hpos
          exact ⟨(m : 𝓞 k), by exact_mod_cast (show q₀ / 2 - 1 + 1 = 8 * m by omega)⟩
        let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
        ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
          New.IsPolar u r ∧
          r 1 = 0 ∧
          (∀ s : ℂ, s ≠ 1 → r s =
            (((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
              ((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt
                    (New.entireRayHeckeL k
                      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                        (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
            (φ q₀ : ℝ) / (s * (1 - s))) ∧
          ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.main_of_polar_family k hTarget1 h_polar_all 1 1 hρ

end IntrinsicAssembly

/-! ### Narrow ray-class prime-element density and reduction of `ERH.Target1_choice_of_d k` to a box count -/

section NarrowRayDensityAndTarget1Reduction

open scoped Classical

/-- A degree-one prime ideal `v` of `k` is bad for `(q, δ₀, β, H)` if some totally positive
generator `δ ≡ δ₀ [MOD q 𝓞 k]` of `v` with `(4 : 𝓞 k) ∣ 1 + δ` has a twist
`New.entireRayHeckeL k (RayOperations.mul (New.normRayClassChar k ξ) (New.quadRayClassChar k …))`
vanishing in the box `β ≤ Re s`, `|Im s| ≤ H`. -/
def ERH.IsBadIntrinsicPrime (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q : ℕ) (δ₀ : 𝓞 k) (β H : ℝ) (v : New.FinPlace k) : Prop :=
  v.q.Prime ∧
  ∃ (δ : 𝓞 k)
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ),
    Ideal.span {δ} = v.asIdeal ∧
    (q : 𝓞 k) ∣ δ - δ₀ ∧
    ∃ (ξ : DirichletCharacter ℂ q) (s : ℂ),
      β ≤ s.re ∧ |s.im| ≤ H ∧
      New.entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
          (New.normRayClassChar k ξ) (New.quadRayClassChar k hδ_pos hδ_4)) s = 0

/-- The open narrow congruence subgroup `W_q ≤ idelesUnitOff ∅` of unit ideles `u ≡ 1 [MOD q]`
at every finite place dividing `q`. -/
private def narrowUnitCongruence (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    Subgroup (New.𝔸f k)ˣ where
  carrier := {u | u ∈ New.idelesUnitOff ∅ ∧
    ∀ v : New.FinPlace k, (q : 𝓞 k) ∈ v.asIdeal →
      Valued.v (u.val v - 1) ≤ v.intValuation (q : 𝓞 k)}
  one_mem' := ⟨one_mem _, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨ha_u, ha_c⟩ ⟨hb_u, hb_c⟩
    refine ⟨mul_mem ha_u hb_u, fun v hv ↦ ?_⟩
    have hb_v : Valued.v (b.val v) = 1 := New.mem_idelesUnitOff.1 hb_u v (Set.notMem_empty v)
    have hmul : (a * b).val v - 1 = (a.val v - 1) * b.val v + (b.val v - 1) := by
      change a.val v * b.val v - 1 = _; ring
    rw [hmul]
    refine (Valued.v.map_add _ _).trans (max_le ?_ (hb_c v hv))
    rw [map_mul, hb_v, mul_one]
    exact ha_c v hv
  inv_mem' := by
    rintro a ⟨ha_u, ha_c⟩
    refine ⟨inv_mem ha_u, fun v hv ↦ ?_⟩
    have ha_v : Valued.v (a.val v) = 1 := New.mem_idelesUnitOff.1 ha_u v (Set.notMem_empty v)
    have ha_inv : Valued.v (a⁻¹.val v) = 1 := by
      have h1 : Valued.v (a.val v) * Valued.v (a⁻¹.val v) = 1 := by
        rw [← map_mul]; change Valued.v ((a * a⁻¹).val v) = 1; simp
      rwa [ha_v, one_mul] at h1
    have hinv : a⁻¹.val v - 1 = -(a⁻¹.val v * (a.val v - 1)) := by
      have h1 : a⁻¹.val v * a.val v = 1 := by change (a⁻¹ * a).val v = 1; simp
      calc a⁻¹.val v - 1 = a⁻¹.val v - a⁻¹.val v * a.val v := by rw [h1]
        _ = -(a⁻¹.val v * (a.val v - 1)) := by ring
    rw [hinv, Valuation.map_neg, map_mul, ha_inv, one_mul]
    exact ha_c v hv

private lemma isOpen_narrowUnitCongruence (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    (narrowUnitCongruence k q).IsOpen := by
  let S : Set (New.FinPlace k) := {v : New.FinPlace k | (q : 𝓞 k) ∈ v.asIdeal}
  have hS_fin : S.Finite := by
    have hq_ne : (q : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    have h_sub : S ⊆
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(q : 𝓞 k)})).toFinset.preimage
          IsDedekindDomain.HeightOneSpectrum.asIdeal
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn) := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset]
      have hdvd : v.asIdeal ∣ Ideal.span {(q : 𝓞 k)} := Ideal.dvd_span_singleton.2 hv
      have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨P, hP_mem, hP_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        (Ideal.span_singleton_eq_bot.not.2 hq_ne) hv_prim.irreducible hdvd
      rwa [associated_iff_eq.1 hP_ass]
    exact (Finset.finite_toSet _).subset h_sub
  have h_eq : (narrowUnitCongruence k q : Set (New.𝔸f k)ˣ) =
      ((New.idelesUnitOff (K := k) ∅ : Subgroup (New.𝔸f k)ˣ) : Set (New.𝔸f k)ˣ) ∩
        ⋂ v ∈ S, {u : (New.𝔸f k)ˣ | Valued.v (u.val v - 1) ≤ v.intValuation (q : 𝓞 k)} := by
    ext u
    simp [narrowUnitCongruence, S]
  refine (narrowUnitCongruence k q).isOpen_of_mem_nhds (g := 1) ?_
  rw [h_eq]
  refine Filter.inter_mem ((New.isOpen_idelesUnitOff (K := k) ∅).mem_nhds (one_mem _)) ?_
  refine (Filter.biInter_mem hS_fin).2 fun v _ ↦ ?_
  have hq_ne : (q : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h_val_ne : v.intValuation (q : 𝓞 k) ≠ 0 := v.intValuation_ne_zero (q : 𝓞 k) hq_ne
  let q_loc : New.LocField v := New.evalAt v (algebraMap k (New.𝔸f k) (q : k))
  have hq_loc_val : Valued.v q_loc = v.intValuation (q : 𝓞 k) :=
    (New.v_algebraMap_eq_valuation ((q : 𝓞 k) : k)).trans (v.valuation_of_algebraMap (K := k) (q : 𝓞 k))
  have hq_loc_ne : Valued.v.restrict q_loc ≠ 0 := fun h0 ↦
    h_val_ne (hq_loc_val ▸ Valued.v.restrict_eq_zero_iff.1 h0)
  have h_ball_open : IsOpen {x : New.LocField v | Valued.v (x - 1) ≤ v.intValuation (q : 𝓞 k)} := by
    have h_eq_pre : {x : New.LocField v | Valued.v (x - 1) ≤ v.intValuation (q : 𝓞 k)} =
        (fun x : New.LocField v ↦ x - 1) ⁻¹'
          {y : New.LocField v | Valued.v.restrict y ≤ Valued.v.restrict q_loc} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valued.v.restrict_le_iff, hq_loc_val]
    rw [h_eq_pre]
    exact (Valued.isOpen_closedBall _ hq_loc_ne).preimage (continuous_id.sub continuous_const)
  have h_ball : {x : New.LocField v | Valued.v (x - 1) ≤ v.intValuation (q : 𝓞 k)} ∈ 𝓝 (1 : New.LocField v) :=
    h_ball_open.mem_nhds (by simp)
  have h_cont : Continuous (fun u : (New.𝔸f k)ˣ ↦ (New.ideleAt v u).val) :=
    Units.continuous_val.comp (New.continuous_ideleAt v)
  have h_pre : (fun u : (New.𝔸f k)ˣ ↦ (New.ideleAt v u).val) ⁻¹'
      {x : New.LocField v | Valued.v (x - 1) ≤ v.intValuation (q : 𝓞 k)} ∈ 𝓝 (1 : (New.𝔸f k)ˣ) :=
    (h_cont.continuousAt (x := (1 : (New.𝔸f k)ˣ))).preimage_mem_nhds (by simpa using h_ball)
  exact h_pre

private def isTotallyPositive_subgroup (k : Type) [Field k] [NumberField k] :
    Subgroup kˣ where
  carrier := {x : kˣ | New.IsTotallyPositive x.val}
  one_mem' := fun σ ↦ by simp
  mul_mem' := fun ha hb σ ↦ by simpa [map_mul] using mul_pos (ha σ) (hb σ)
  inv_mem' := fun ha σ ↦ by simpa [map_inv₀] using inv_pos.2 (ha σ)

private lemma neg_valuation_log_eq_count {E : Type} [Field E] [NumberField E]
    (v : New.FinPlace E) {α : 𝓞 E} (hα : α ≠ 0) :
    -(v.valuation E (α : E)).log =
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal : ℤ) := by
  have hspan_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
  have hval_ne : v.valuation E (α : E) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (show (α : E) ≠ 0 from fun h ↦ hα (Subtype.ext h))
  have h_le_iff (n : ℕ) : -(n : ℤ) ≥ (v.valuation E (α : E)).log ↔ v.asIdeal ^ n ∣ Ideal.span {α} := by
    rw [ge_iff_le, ← WithZero.exp_le_exp, WithZero.exp_log hval_ne]
    change v.valuation E (algebraMap (𝓞 E) E α) ≤ WithZero.exp (-(n : ℤ)) ↔ _
    rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem α n,
      ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  have h_count_iff (n : ℕ) :
      v.asIdeal ^ n ∣ Ideal.span {α} ↔
        n ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal := by
    have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero n v.ne_bot) hspan_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prime.irreducible,
      Multiset.nsmul_singleton, Multiset.le_iff_count]
    constructor
    · intro h
      simpa using h v.asIdeal
    · intro h P
      by_cases hP : P = v.asIdeal
      · subst hP; simpa using h
      · simp [Multiset.count_replicate, Ne.symm hP]
  have h_nonpos : (v.valuation E (α : E)).log ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hval_ne, WithZero.exp_zero]
    change v.valuation E (algebraMap (𝓞 E) E α) ≤ 1
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_le_one α
  set m : ℕ := (-(v.valuation E (α : E)).log).toNat
  have hm_eq : (m : ℤ) = -(v.valuation E (α : E)).log := Int.toNat_of_nonneg (by omega)
  have h1 : m ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal :=
    (h_count_iff m).1 ((h_le_iff m).1 (by omega))
  have h2 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal ≤ m := by
    have hle := (h_le_iff _).2 ((h_count_iff _).2 le_rfl)
    omega
  have : m = (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal :=
    le_antisymm h1 h2
  omega

/-- **Narrow Ray-Class Prime-Element Dirichlet Density (`New.hasPrimeDensity_totallyPositive_prime_modEq`):**
for EVERY number field `k`, every `q ≥ 1`, and every totally positive `δ₀ : 𝓞 k` coprime to
`(q : 𝓞 k)`, the set of degree-one unramified primes `v : New.FinPlace k` admitting a totally
positive generator `δ : 𝓞 k` with `Ideal.span {δ} = v.asIdeal` and `(q : 𝓞 k) ∣ δ - δ₀` has
strictly positive Dirichlet density `1 / C > 0` (`HasPrimeDensity (if v ∈ P then C else 0) 1`).
Proved directly from `New.exists_entire_rayHeckeL_ne_zero_of_re_gt`, `New.hasPrimeDensity_of_tendsto`,
and `New.exists_hasPrimeDensity_addChar_uniformizer` (zero `Lib/Tate`). -/
theorem New.hasPrimeDensity_totallyPositive_prime_modEq
    (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q]
    {δ₀ : 𝓞 k} (hδ₀_ne : δ₀ ≠ 0) (hδ₀_cop : IsCoprime δ₀ (q : 𝓞 k)) :
    ∃ C : ℕ, 0 < C ∧
      New.HasPrimeDensity
        (fun v : New.FinPlace k ↦
          if ¬(v.q : ℤ) ∣ NumberField.discr k ∧
              ∃ δ : 𝓞 k,
                (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧
                Ideal.span {δ} = v.asIdeal ∧
                (q : 𝓞 k) ∣ δ - δ₀
          then (C : ℂ) else 0) 1 := by
  have hv_eval (w : New.FinPlace k) (x : k) :
      Valued.v (New.evalAt w (algebraMap k (New.𝔸f k) x)) = w.valuation k x :=
    New.v_algebraMap_eq_valuation x
  have hv_princ (w : New.FinPlace k) (x : kˣ) :
      Valued.v ((New.principalIdele x).val w) = w.valuation k x.val :=
    hv_eval w x.val
  let W_q : Subgroup (New.𝔸f k)ˣ := narrowUnitCongruence k q
  let P_pos : Subgroup (New.𝔸f k)ˣ := (isTotallyPositive_subgroup k).map New.principalIdele
  let W : Subgroup (New.𝔸f k)ˣ := P_pos ⊔ W_q
  have hW_open : W.IsOpen := Subgroup.isOpen_mono le_sup_right (isOpen_narrowUnitCongruence k q)
  have hW_pos : ∀ x : kˣ, New.IsTotallyPositive x.val → New.principalIdele x ∈ W :=
    fun x hx ↦ (le_sup_left : P_pos ≤ W) ⟨x, hx, rfl⟩
  have h_fin : W.FiniteIndex := New.finiteIndex_idele_subgroup_of_isOpen W hW_open hW_pos
  have : Fintype ((New.𝔸f k)ˣ ⧸ W) := Fintype.ofFinite _
  let mq : Ideal (𝓞 k) := Ideal.span {(q : 𝓞 k)}
  have hmq_ne : mq ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  -- Every character `f` of `(𝔸f k)ˣ ⧸ W` has prime density `1` if `f = 0`, and `0` if `f ≠ 0`.
  have h_dens_char (f : AddChar (Additive ((New.𝔸f k)ˣ ⧸ W)) ℂ) :
      New.HasPrimeDensity
        (fun v : New.FinPlace k ↦ f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧))
        (if f = 0 then 1 else 0) := by
    by_cases hf : f = 0
    · subst hf
      simpa using New.hasPrimeDensity_const (K := k) 1
    · rw [ite_eq_right hf]
      obtain ⟨m, hm⟩ := New.exists_hasPrimeDensity_addChar_uniformizer hW_open hW_pos f
      rw [ite_eq_right hf, zero_sub] at hm
      -- Build the narrow ray-class character `η` modulo `mq` corresponding to `f`.
      let η_p (v : New.FinPlace k) : ℂ :=
        if (q : 𝓞 k) ∈ v.asIdeal then 0
        else f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧)
      let η (I : Ideal (𝓞 k)) : ℂ :=
        if I = ⊥ then 0
        else ((UniqueFactorizationMonoid.normalizedFactors I).map
          (IsDedekindDomain.HeightOneSpectrum.asIdeal.extend η_p 0)).prod
      have hf_norm_one (x : Additive ((New.𝔸f k)ˣ ⧸ W)) : ‖f x‖ = 1 := by
        have hpow : f x ^ Fintype.card ((New.𝔸f k)ˣ ⧸ W) = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          have hord : Fintype.card ((New.𝔸f k)ˣ ⧸ W) • x = 0 :=
            Additive.toMul.injective (by simp)
          rw [hord, AddChar.map_zero_eq_one]
        have hpos : 0 < Fintype.card ((New.𝔸f k)ˣ ⧸ W) := Fintype.card_pos
        have hnpow : ‖f x‖ ^ Fintype.card ((New.𝔸f k)ˣ ⧸ W) = 1 := by
          rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').1 hnpow
      have hη_p_le (v : New.FinPlace k) : ‖η_p v‖ ≤ 1 := by
        dsimp only [η_p]
        split_ifs
        · simp
        · exact (hf_norm_one _).le
      have hη_p_ne (v : New.FinPlace k) (hv : (q : 𝓞 k) ∉ v.asIdeal) : η_p v ≠ 0 := by
        rw [show η_p v = f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧) by simp [η_p, hv]]
        intro h0
        have := hf_norm_one (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧)
        rw [h0, norm_zero] at this
        norm_num at this
      have hη_top : η ⊤ = 1 := by
        dsimp only [η]
        rw [ite_eq_right top_ne_bot, ← Ideal.one_eq_top,
          UniqueFactorizationMonoid.normalizedFactors_one]
        simp
      have hη_mul (I J : Ideal (𝓞 k)) : η (I * J) = η I * η J := by
        by_cases hI : I = ⊥
        · subst hI; simp [η]
        · by_cases hJ : J = ⊥
          · subst hJ; simp [η]
          · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
            simp only [η, hI, hJ, hIJ, ite_false,
              UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add,
              Multiset.prod_add]
      have hη_prime (v : New.FinPlace k) : η v.asIdeal = η_p v := by
        have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
        have hnorm_eq : normalize v.asIdeal = v.asIdeal :=
          associated_iff_eq.1 (normalize_associated v.asIdeal)
        simp only [η, v.ne_bot, ite_false,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prim.irreducible,
          Multiset.map_singleton, Multiset.prod_singleton, hnorm_eq]
        exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply η_p 0 v
      have hη_zero (I : Ideal (𝓞 k)) : η I = 0 ↔ I = ⊥ ∨ I ⊔ mq ≠ ⊤ := by
        by_cases hI : I = ⊥
        · subst hI; simp [η]
        · simp only [η, hI, ite_false, false_or, Multiset.prod_eq_zero_iff, Multiset.mem_map]
          constructor
          · rintro ⟨P, hP_mem, hP_zero⟩
            have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
            let v : New.FinPlace k := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
            have h_ext : IsDedekindDomain.HeightOneSpectrum.asIdeal.extend η_p 0 P = η_p v :=
              IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply η_p 0 v
            rw [h_ext] at hP_zero
            have hq_in : (q : 𝓞 k) ∈ v.asIdeal := by
              by_contra hnot
              exact hη_p_ne v hnot hP_zero
            have hmq_le : mq ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hq_in
            have hI_le : I ≤ P := Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem)
            intro htop
            exact v.isPrime.ne_top (top_unique (htop ▸ sup_le hI_le hmq_le))
          · intro hne
            obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ mq) hne
            have hI_le : I ≤ P := le_sup_left.trans hle
            have hmq_le : mq ≤ P := le_sup_right.trans hle
            have hP_ne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hI_le))
            have hP_prim : Prime P := Ideal.prime_of_isPrime hP_ne hP_max.isPrime
            obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
              UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI hP_prim.irreducible
                (Ideal.dvd_iff_le.2 hI_le)
            have hQP : Q = P := associated_iff_eq.1 hQ_ass.symm
            refine ⟨Q, hQ_mem, ?_⟩
            subst hQP
            let v : New.FinPlace k := ⟨Q, hP_max.isPrime, hP_ne⟩
            rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply η_p 0 v]
            have hq_in : (q : 𝓞 k) ∈ Q := (Ideal.span_singleton_le_iff_mem Q).1 hmq_le
            simp [η_p, v, hq_in]
      have hη_span (α : 𝓞 k) (hα : α ≠ 0) (hmod : α - 1 ∈ mq) (hpos : ∀ σ : k →+* ℝ, 0 < σ (α : k)) :
          η (Ideal.span {α}) = 1 := by
        let αU : kˣ := Units.mk0 (α : k) (fun h0 ↦ hα (Subtype.ext h0))
        have hα_pos : New.IsTotallyPositive (αU : k) := hpos
        have h_in_W : New.principalIdele αU ∈ W := hW_pos αU hα_pos
        have hf_one : f (Additive.ofMul ⟦New.principalIdele αU⟧) = 1 := by
          have hq1 : (QuotientGroup.mk (s := W) (New.principalIdele αU)) = 1 :=
            (QuotientGroup.eq_one_iff _).2 h_in_W
          change f (Additive.ofMul (QuotientGroup.mk (s := W) (New.principalIdele αU))) = 1
          rw [hq1, ofMul_one, AddChar.map_zero_eq_one]
        let hspan_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
        let J := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset
        let toPlace (P : J) : New.FinPlace k :=
          ⟨P.1, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1
            (Multiset.mem_toFinset.1 P.2)),
            (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.1 P.2)).ne_zero⟩
        let cnt (P : J) : ℕ := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count P.1
        let prodIdele : (New.𝔸f k)ˣ := ∏ P : J, New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P
        let u : (New.𝔸f k)ˣ := prodIdele⁻¹ * New.principalIdele αU
        have h_disj_q (P : J) : (q : 𝓞 k) ∉ P.1 := fun hq_mem ↦ by
          have hα_mem : α ∈ P.1 :=
            (Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
              (Multiset.mem_toFinset.1 P.2))) (Ideal.subset_span rfl)
          have hsub_mem : α - 1 ∈ P.1 := ((Ideal.span_singleton_le_iff_mem P.1).2 hq_mem) hmod
          have h1 : (1 : 𝓞 k) ∈ P.1 := by
            have : (1 : 𝓞 k) = α - (α - 1) := by ring
            rw [this]; exact P.1.sub_mem hα_mem hsub_mem
          exact (toPlace P).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        have h_prod_eval (v : New.FinPlace k) :
            prodIdele.val v =
              if h : v.asIdeal ∈ J then
                ((New.uniformizer v : New.LocField v) ^ cnt ⟨v.asIdeal, h⟩)
              else 1 := by
          have h_eval_hom : prodIdele.val v =
              ∏ P : J, ((New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P).val v) := by
            change ((New.ideleAt v) prodIdele).val = _
            rw [map_prod]
            change (Units.coeHom (New.LocField v)) _ = _
            rw [map_prod]
            rfl
          rw [h_eval_hom]
          by_cases hvJ : v.asIdeal ∈ J
          · rw [dite_eq_left hvJ]
            let P₀ : J := ⟨v.asIdeal, hvJ⟩
            rw [Finset.prod_eq_single P₀]
            · have h_eq_p : toPlace P₀ = v := IsDedekindDomain.HeightOneSpectrum.ext rfl
              rw [h_eq_p]
              change ((New.ideleAt v (New.locIdele v (New.uniformizer v) ^ cnt P₀)).val) = _
              rw [map_pow, New.ideleAt_locIdele]
              rfl
            · intro P _ hP_ne
              have hne : toPlace P ≠ v := fun heq ↦
                hP_ne (Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq))
              change ((New.ideleAt v (New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P)).val) = 1
              rw [map_pow, New.ideleAt_locIdele_of_ne hne.symm, one_pow, Units.val_one]
            · intro h; exact absurd (Finset.mem_univ P₀) h
          · rw [dite_eq_right hvJ]
            refine Finset.prod_eq_one fun P _ ↦ ?_
            have hne : toPlace P ≠ v := fun heq ↦ hvJ (heq ▸ P.2)
            change ((New.ideleAt v (New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P)).val) = 1
            rw [map_pow, New.ideleAt_locIdele_of_ne hne.symm, one_pow, Units.val_one]
        have hu_mem_Wq : u ∈ W_q := by
          refine ⟨New.mem_idelesUnitOff.2 fun v _ ↦ ?_, fun v hv_q ↦ ?_⟩
          · have h1 : Valued.v (u.val v) = (Valued.v (prodIdele.val v))⁻¹ *
                Valued.v ((New.principalIdele αU).val v) := by
              have h_prod : u.val v = (prodIdele.val v)⁻¹ * (New.principalIdele αU).val v := by
                have hinv : prodIdele⁻¹.val v = (prodIdele.val v)⁻¹ := by
                  have hmul : prodIdele⁻¹.val v * prodIdele.val v = 1 := by
                    change (prodIdele⁻¹ * prodIdele).val v = 1; simp
                  exact eq_inv_of_mul_eq_one_left hmul
                change prodIdele⁻¹.val v * (New.principalIdele αU).val v = _
                rw [hinv]
              rw [h_prod, map_mul, map_inv₀]
            rw [h1, hv_princ v αU, show (αU : k) = (α : k) from rfl]
            have h_cnt_val : v.valuation k (α : k) =
                WithZero.exp (-((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal : ℤ)) := by
              have hne : v.valuation k (α : k) ≠ 0 :=
                (Valuation.ne_zero_iff _).2 (show (α : k) ≠ 0 from fun h ↦ hα (Subtype.ext h))
              rw [← WithZero.exp_log hne, ← neg_neg (v.valuation k (α : k)).log,
                neg_valuation_log_eq_count v hα]
            rw [h_prod_eval v]
            by_cases hvJ : v.asIdeal ∈ J
            · rw [dite_eq_left hvJ, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, h_cnt_val,
                nsmul_eq_mul, mul_neg_one, inv_mul_cancel₀ WithZero.exp_ne_zero]
            · rw [dite_eq_right hvJ, map_one, inv_one, one_mul, h_cnt_val]
              have hc0 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal = 0 :=
                Multiset.count_eq_zero.2 fun hmem ↦ hvJ (Multiset.mem_toFinset.2 hmem)
              simp [hc0]
          · have hv_notJ : v.asIdeal ∉ J := fun hmem ↦ h_disj_q ⟨v.asIdeal, hmem⟩ hv_q
            have h_prod1 : prodIdele.val v = 1 := by rw [h_prod_eval v, dite_eq_right hv_notJ]
            have hu_eq : u.val v = (New.principalIdele αU).val v := by
              have hinv : prodIdele⁻¹.val v = 1 := by
                have hmul : prodIdele⁻¹.val v * prodIdele.val v = 1 := by
                  change (prodIdele⁻¹ * prodIdele).val v = 1; simp
                rwa [h_prod1, mul_one] at hmul
              change prodIdele⁻¹.val v * (New.principalIdele αU).val v = _
              rw [hinv, one_mul]
            rw [hu_eq]
            have h_sub : (New.principalIdele αU).val v - 1 =
                New.evalAt v (algebraMap k (New.𝔸f k) ((α - 1 : 𝓞 k) : k)) := by
              change New.evalAt v (algebraMap k (New.𝔸f k) (α : k)) - 1 = _
              rw [show ((α - 1 : 𝓞 k) : k) = (α : k) - 1 from rfl, map_sub, map_one, map_sub, map_one]
            rw [h_sub, hv_eval v]
            change v.valuation k (algebraMap (𝓞 k) k (α - 1)) ≤ v.intValuation (q : 𝓞 k)
            rw [v.valuation_of_algebraMap]
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmod
            rw [hc, map_mul]
            exact (mul_le_mul' le_rfl (v.intValuation_le_one c)).trans_eq (mul_one _)
        have hu_W : u ∈ W := (le_sup_right : W_q ≤ W) hu_mem_Wq
        have h_prod_eq_one : f (Additive.ofMul ⟦prodIdele⟧) = 1 := by
          have h_eq : (⟦New.principalIdele αU⟧ : (New.𝔸f k)ˣ ⧸ W) = ⟦prodIdele⟧ := by
            rw [QuotientGroup.eq]
            have : (New.principalIdele αU)⁻¹ * prodIdele = u⁻¹ := by
              simp [u, mul_inv_rev]
            rw [this]
            exact W.inv_mem hu_W
          rw [← h_eq]
          exact hf_one
        have h_eval_prod : f (Additive.ofMul ⟦prodIdele⟧) =
            ∏ P : J, η_p (toPlace P) ^ cnt P := by
          have h_hom : ∀ s : Finset J,
              f (Additive.ofMul ⟦∏ P ∈ s, New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P⟧) =
              ∏ P ∈ s, f (Additive.ofMul ⟦New.locIdele (toPlace P) (New.uniformizer (toPlace P))⟧) ^ cnt P := by
            intro s
            induction s using Finset.induction with
            | empty =>
              change f (Additive.ofMul (QuotientGroup.mk (s := W)
                (∏ P ∈ (∅ : Finset J), New.locIdele (toPlace P) (New.uniformizer (toPlace P)) ^ cnt P))) = _
              rw [Finset.prod_empty, QuotientGroup.mk_one, ofMul_one, AddChar.map_zero_eq_one,
                Finset.prod_empty]
            | insert P s hPs ih =>
              rw [Finset.prod_insert hPs, Finset.prod_insert hPs]
              change f (Additive.ofMul (QuotientGroup.mk (s := W) _)) = _
              rw [QuotientGroup.mk_mul, ofMul_mul, AddChar.map_add_eq_mul, ih]
              congr 1
              rw [QuotientGroup.mk_pow, ofMul_pow, AddChar.map_nsmul_eq_pow]
          rw [h_hom Finset.univ]
          refine Finset.prod_congr rfl fun P _ ↦ ?_
          have hnd : (q : 𝓞 k) ∉ (toPlace P).asIdeal := h_disj_q P
          simp [η_p, hnd]
        have hη_eq : η (Ideal.span {α}) = ∏ P : J, η_p (toPlace P) ^ cnt P := by
          simp only [η, hspan_ne, ite_false]
          rw [Finset.prod_multiset_map_count, ← Finset.prod_coe_sort J]
          refine Finset.prod_congr rfl fun P _ ↦ ?_
          congr 1
          exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply η_p 0 (toPlace P)
        rw [hη_eq, ← h_eval_prod, h_prod_eq_one]
      -- Now use `New.exists_entire_rayHeckeL_ne_zero_of_re_gt` + `hasPrimeDensity_of_tendsto`
      -- to force `m = 0`!
      obtain ⟨L, ⟨hL_diff, hL_eq_raw⟩, hL_nz⟩ :=
        New.exists_entire_rayHeckeL_ne_zero_of_re_gt k hmq_ne
          { toFun := η
            map_mul' := hη_mul
            map_top' := hη_top
            eq_zero_iff' := hη_zero
            map_span' := hη_span }
      let P_prin : Prop := ∀ I : Ideal (𝓞 k), I ≠ ⊥ → I ⊔ mq = ⊤ → η I = 1
      have hL_eq : ∀ s : ℂ, 1 < s.re →
          L s = (if P_prin then s - 1 else 1) *
            ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, η I.1 * (I.1.absNorm : ℂ) ^ (-s) := fun s hs ↦ by
        have h1 : L s = (if P_prin then s - 1 else 1) *
            ∑' I : Ideal (𝓞 k), η I * (I.absNorm : ℂ) ^ (-s) := hL_eq_raw s hs
        rw [h1]
        congr 1
        symm
        refine tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 k) | I ≠ ⊥})
          (f := fun I : Ideal (𝓞 k) ↦ η I * (I.absNorm : ℂ) ^ (-s)) fun I hI ↦ ?_
        simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hI ⊢
        intro hbot; subst hbot; simp [(hη_zero ⊥).2 (Or.inl rfl)] at hI
      let ηHom : Ideal (𝓞 k) →* ℂ :=
        { toFun := η
          map_one' := by rw [Ideal.one_eq_top]; exact hη_top
          map_mul' := hη_mul }
      have hηHom_le (I : Ideal (𝓞 k)) : ‖ηHom I‖ ≤ 1 := by
        change ‖η I‖ ≤ 1
        by_cases hI : I = ⊥
        · subst hI; simp [η]
        · simp only [η, hI, ite_false]
          have h_prod_le : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ ≤ 1) → ‖s.prod‖ ≤ 1 := by
            intro s
            induction s using Multiset.induction with
            | empty => intro _; simp
            | cons a s ih =>
              intro hs
              rw [Multiset.prod_cons, norm_mul]
              exact (mul_le_mul (hs a (Multiset.mem_cons_self _ _))
                (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
                (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
          refine h_prod_le _ fun z hz ↦ ?_
          obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hz
          have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
          let v : New.FinPlace k := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
          rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply η_p 0 v]
          exact hη_p_le v
      have h_L_euler (s : ℝ) (hs : 1 < s) :
          L (s : ℂ) = (if P_prin then (s : ℂ) - 1 else 1) * New.eulerProd η_p s := by
        have h1 := New.eq_exp_neg_tsum_log_of_mulHom (χI := ηHom) hηHom_le (P_prin := P_prin)
          hL_diff hL_eq (show 1 < (s : ℂ).re by rw [Complex.ofReal_re]; exact hs)
        rw [h1, New.eulerProd_eq_exp_neg_tsum_log_of_norm_le_one hη_p_le hs]
        congr 3
        refine tsum_congr fun v ↦ ?_
        have hv_eq : ηHom v.asIdeal = η_p v := hη_prime v
        rw [hv_eq]
      let l₀ : ℂ := if P_prin then 1 else 0
      have h_tendsto_L : Filter.Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) ^ l₀ * New.eulerProd η_p s)
          (𝓝[>] 1) (𝓝 (L 1)) := by
        have h_cont : Filter.Tendsto (fun s : ℝ ↦ L (s : ℂ)) (𝓝[>] 1) (𝓝 (L 1)) := by
          have h := ((hL_diff.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
          simpa only [Function.comp_def, Complex.ofReal_one] using h
        refine h_cont.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [h_L_euler s hs]
        dsimp only [l₀]
        split_ifs <;> simp
      have h_dens_η : New.HasPrimeDensity η_p l₀ :=
        New.hasPrimeDensity_of_tendsto hη_p_le (hL_nz 1 (by norm_num)) h_tendsto_L
      -- `η_p` agrees with `f ∘ uniformizer` on cofinitely many primes (`v ∤ q`), so `l₀.re = -(m : ℝ)`.
      have h_cofin : ∀ᶠ v : New.FinPlace k in Filter.cofinite, (q : 𝓞 k) ∉ v.asIdeal := by
        have hq_ne : (q : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
        have hfin : {v : New.FinPlace k | (q : 𝓞 k) ∈ v.asIdeal}.Finite := by
          have h_sub : {v : New.FinPlace k | (q : 𝓞 k) ∈ v.asIdeal} ⊆
              (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(q : 𝓞 k)})).toFinset.preimage
                IsDedekindDomain.HeightOneSpectrum.asIdeal
                (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn) := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset]
            have hdvd : v.asIdeal ∣ Ideal.span {(q : 𝓞 k)} := Ideal.dvd_span_singleton.2 hv
            have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
            obtain ⟨P, hP_mem, hP_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
              (Ideal.span_singleton_eq_bot.not.2 hq_ne) hv_prim.irreducible hdvd
            rwa [associated_iff_eq.1 hP_ass]
          exact (Finset.finite_toSet _).subset h_sub
        exact hfin.compl_mem_cofinite
      have h_le1 : l₀.re ≤ (-(m : ℂ)).re :=
        h_dens_η.re_le_re hm (h_cofin.mono fun v hv _ ↦ by simp [η_p, hv])
      have h_le2 : (-(m : ℂ)).re ≤ l₀.re :=
        hm.re_le_re h_dens_η (h_cofin.mono fun v hv _ ↦ by simp [η_p, hv])
      have hm0 : m = 0 := by
        have hre : l₀.re = -(m : ℝ) := by
          have : (-(m : ℂ)).re = -(m : ℝ) := by simp
          linarith
        dsimp only [l₀] at hre
        split_ifs at hre
        · simp at hre; linarith
        · simp only [zero_re] at hre
          have hm_real : (m : ℝ) = 0 := by linarith
          exact_mod_cast hm_real
      simpa [hm0] using hm
  -- Construct the unit idele `a` equal to `δ₀⁻¹` at `v ∣ q` and `1` elsewhere.
  let δ₀U : kˣ := Units.mk0 (δ₀ : k) (fun h0 ↦ hδ₀_ne (Subtype.ext h0))
  let Sq_fin : Finset (New.FinPlace k) :=
    ((UniqueFactorizationMonoid.normalizedFactors mq).toFinset.preimage
      IsDedekindDomain.HeightOneSpectrum.asIdeal
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)).filter
      fun v ↦ (q : 𝓞 k) ∈ v.asIdeal
  have hmem_Sq (v : New.FinPlace k) : v ∈ Sq_fin ↔ (q : 𝓞 k) ∈ v.asIdeal := by
    simp only [Sq_fin, Finset.mem_filter, Finset.mem_preimage, Multiset.mem_toFinset, and_iff_right_iff_imp]
    intro hv
    have hdvd : v.asIdeal ∣ mq := Ideal.dvd_span_singleton.2 hv
    have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    obtain ⟨P, hP_mem, hP_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hmq_ne hv_prim.irreducible hdvd
    rwa [associated_iff_eq.1 hP_ass]
  let a : (New.𝔸f k)ˣ := ∏ v ∈ Sq_fin, New.locIdele v (New.ideleAt v (New.principalIdele δ₀U))⁻¹
  have ha_eval (v : New.FinPlace k) :
      a.val v = if (q : 𝓞 k) ∈ v.asIdeal then ((New.principalIdele δ₀U).val v)⁻¹ else 1 := by
    have h_prod : a.val v =
        ∏ w ∈ Sq_fin, ((New.locIdele w (New.ideleAt w (New.principalIdele δ₀U))⁻¹).val v) := by
      change ((New.ideleAt v) a).val = _
      rw [map_prod]
      change (Units.coeHom (New.LocField v)) _ = _
      rw [map_prod]
      rfl
    rw [h_prod]
    by_cases hv : (q : 𝓞 k) ∈ v.asIdeal
    · rw [ite_eq_left hv, Finset.prod_eq_single v]
      · change (New.ideleAt v (New.locIdele v (New.ideleAt v (New.principalIdele δ₀U))⁻¹)).val = _
        rw [New.ideleAt_locIdele]
        have hmul : ((New.ideleAt v (New.principalIdele δ₀U))⁻¹).val * (New.principalIdele δ₀U).val v = 1 := by
          change ((New.ideleAt v (New.principalIdele δ₀U))⁻¹ * (New.ideleAt v (New.principalIdele δ₀U))).val = 1
          simp
        exact eq_inv_of_mul_eq_one_left hmul
      · intro w _ hwv
        change (New.ideleAt v (New.locIdele w (New.ideleAt w (New.principalIdele δ₀U))⁻¹)).val = 1
        rw [New.ideleAt_locIdele_of_ne hwv.symm, Units.val_one]
      · intro hnot; exact absurd ((hmem_Sq v).2 hv) hnot
    · rw [ite_eq_right hv]
      refine Finset.prod_eq_one fun w hw ↦ ?_
      have hwv : w ≠ v := fun heq ↦ hv (heq ▸ (hmem_Sq w).1 hw)
      change (New.ideleAt v (New.locIdele w (New.ideleAt w (New.principalIdele δ₀U))⁻¹)).val = 1
      rw [New.ideleAt_locIdele_of_ne hwv.symm, Units.val_one]
  -- Sum over all characters `f` of `(𝔸f k)ˣ ⧸ W` to isolate the coset `a W`.
  have h_dens_coset :
      New.HasPrimeDensity
        (fun v : New.FinPlace k ↦
          if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0) 1 := by
    have hsum := New.HasPrimeDensity.sum
      (fun f : AddChar (Additive ((New.𝔸f k)ˣ ⧸ W)) ℂ ↦ f (Additive.ofMul ⟦a⁻¹⟧)) h_dens_char
    have h_rhs : (∑ f : AddChar (Additive ((New.𝔸f k)ˣ ⧸ W)) ℂ,
        f (Additive.ofMul ⟦a⁻¹⟧) * (if f = 0 then (1 : ℂ) else 0)) = 1 := by
      simp
    rw [h_rhs] at hsum
    have h_lhs (v : New.FinPlace k) :
        (∑ f : AddChar (Additive ((New.𝔸f k)ˣ ⧸ W)) ℂ,
          f (Additive.ofMul ⟦a⁻¹⟧) * f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧)) =
        if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0 := by
      have h_mul (f : AddChar (Additive ((New.𝔸f k)ˣ ⧸ W)) ℂ) :
          f (Additive.ofMul ⟦a⁻¹⟧) * f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v)⟧) =
            f (Additive.ofMul ⟦New.locIdele v (New.uniformizer v) / a⟧) := by
        rw [← AddChar.map_add_eq_mul, ← ofMul_mul, ← QuotientGroup.mk_mul, mul_comm a⁻¹,
          div_eq_mul_inv]
      simp_rw [h_mul]
      rw [AddChar.sum_apply_eq_ite]
      have h_iff : (Additive.ofMul ⟦New.locIdele v (New.uniformizer v) / a⟧ :
            Additive ((New.𝔸f k)ˣ ⧸ W)) = 0 ↔
          New.locIdele v (New.uniformizer v) / a ∈ W := by
        rw [ofMul_eq_zero, QuotientGroup.eq_one_iff]
      have h_card : (Fintype.card (Additive ((New.𝔸f k)ˣ ⧸ W)) : ℂ) = (W.index : ℂ) := by
        rw [← Nat.card_eq_fintype_card]
        change (Nat.card ((New.𝔸f k)ˣ ⧸ W) : ℂ) = (W.index : ℂ)
        rw [Subgroup.index_eq_card]
      by_cases hmem : New.locIdele v (New.uniformizer v) / a ∈ W
      · rw [ite_eq_left (h_iff.2 hmem), ite_eq_left hmem, h_card]
      · rw [ite_eq_right (mt h_iff.1 hmem), ite_eq_right hmem]
    simpa only [h_lhs] using hsum
  -- Every prime `v ∤ q * discr k` in the coset `a W` has a totally positive generator `δ ≡ δ₀ [MOD q 𝓞 k]`.
  have h_extract (v : New.FinPlace k) (hv_nq : (q : 𝓞 k) ∉ v.asIdeal)
      (hmem : New.locIdele v (New.uniformizer v) / a ∈ W) :
      ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
        (q : 𝓞 k) ∣ δ - δ₀ := by
    rw [Subgroup.mem_sup] at hmem
    obtain ⟨p_id, ⟨δU, hδU_pos, rfl⟩, u, hu_Wq, h_eq⟩ := hmem
    -- Show `δU` is integral (`δ ∈ 𝓞 k`) with `Ideal.span {δ} = v.asIdeal` and `(q : 𝓞 k) ∣ δ - δ₀`.
    have h_val_eq (w : New.FinPlace k) :
        w.valuation k (δU : k) = if w = v then WithZero.exp (-1 : ℤ) else 1 := by
      have h_at_w : (New.principalIdele δU).val w * u.val w =
          (New.locIdele v (New.uniformizer v)).val w * (a.val w)⁻¹ := by
        have h1 := congrArg (fun z : (New.𝔸f k)ˣ ↦ z.val w) h_eq
        have ha_inv : a⁻¹.val w = (a.val w)⁻¹ := by
          have hmul : a⁻¹.val w * a.val w = 1 := by change (a⁻¹ * a).val w = 1; simp
          exact eq_inv_of_mul_eq_one_left hmul
        change (New.principalIdele δU).val w * u.val w =
          (New.locIdele v (New.uniformizer v)).val w * a⁻¹.val w at h1
        rwa [ha_inv] at h1
      have h_v := congrArg Valued.v h_at_w
      rw [map_mul, map_mul, hv_princ w δU,
        New.mem_idelesUnitOff.1 hu_Wq.1 w (Set.notMem_empty w), mul_one] at h_v
      have ha_val1 : Valued.v (a.val w) = 1 := by
        rw [ha_eval w]
        split_ifs with hwq
        · rw [map_inv₀, hv_princ w δ₀U, show (δ₀U : k) = (δ₀ : k) from rfl]
          have hδ₀_not : δ₀ ∉ w.asIdeal := fun hmem ↦ by
            obtain ⟨r, s, hrs⟩ := hδ₀_cop
            have h1 : (1 : 𝓞 k) ∈ w.asIdeal := by
              rw [← hrs]
              exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left r hmem)
                (w.asIdeal.mul_mem_left s hwq)
            exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
          have hle : w.valuation k (δ₀ : k) ≤ 1 := by
            change w.valuation k (algebraMap (𝓞 k) k δ₀) ≤ 1
            rw [w.valuation_of_algebraMap]; exact w.intValuation_le_one δ₀
          have hnotlt : ¬w.valuation k (δ₀ : k) < 1 := fun hlt ↦ by
            change w.valuation k (algebraMap (𝓞 k) k δ₀) < 1 at hlt
            rw [w.valuation_of_algebraMap] at hlt
            exact hδ₀_not ((w.intValuation_lt_one_iff_mem δ₀).1 hlt)
          rw [le_antisymm hle (not_lt.1 hnotlt), inv_one]
        · exact map_one _
      rw [map_inv₀, ha_val1, inv_one, mul_one] at h_v
      rw [h_v]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl, New.locIdele_apply_self, New.v_uniformizer]
      · rw [ite_eq_right hwv]
        change Valued.v ((New.ideleAt w (New.locIdele v (New.uniformizer v))).val) = 1
        rw [New.ideleAt_locIdele_of_ne hwv, Units.val_one, map_one]
    obtain ⟨δ, hδ_coe⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one k (δU : k) fun w ↦ by
      rw [h_val_eq w]
      split_ifs
      · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      · exact le_rfl
    have hδ_val : (δ : k) = (δU : k) := hδ_coe
    have hδ_ne : δ ≠ 0 := fun h0 ↦ δU.ne_zero (by rw [← hδ_val, h0]; rfl)
    have hspan_eq : Ideal.span {δ} = v.asIdeal := by
      have hspan_ne : Ideal.span {δ} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hδ_ne
      have h_fact : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ}) = {v.asIdeal} := by
        ext P
        by_cases hP_prime : P.IsPrime ∧ P ≠ ⊥
        · let w : New.FinPlace k := ⟨P, hP_prime.1, hP_prime.2⟩
          have hcnt : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).count P : ℤ) =
              if P = v.asIdeal then 1 else 0 := by
            rw [← neg_valuation_log_eq_count w hδ_ne, hδ_val, h_val_eq w]
            by_cases hwv : w = v
            · subst hwv; simp [w]
            · have hne : P ≠ v.asIdeal := fun h ↦ hwv (IsDedekindDomain.HeightOneSpectrum.ext h)
              simp [hwv, hne]
          have hcnt_nat : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).count P =
              if P = v.asIdeal then 1 else 0 := by
            split_ifs at hcnt ⊢ <;> omega
          rw [hcnt_nat, Multiset.count_singleton]
        · have h_not_in : P ∉ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ}) := fun hm ↦
            hP_prime ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hm),
              (UniqueFactorizationMonoid.prime_of_normalized_factor P hm).ne_zero⟩
          have h_ne : P ≠ v.asIdeal := fun heq ↦ hP_prime (heq ▸ ⟨v.isPrime, v.ne_bot⟩)
          rw [Multiset.count_eq_zero.2 h_not_in, Multiset.count_singleton, ite_eq_right h_ne]
      have h_prod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hspan_ne)
      rw [h_fact, Multiset.prod_singleton] at h_prod
      exact h_prod.symm
    have hq_dvd : (q : 𝓞 k) ∣ δ - δ₀ := by
      rw [← Ideal.mem_span_singleton]
      -- Check locally at every finite place `w`: `w.intValuation (δ - δ₀) ≤ w.intValuation q`.
      have h_loc (w : New.FinPlace k) : w.intValuation (δ - δ₀) ≤ w.intValuation (q : 𝓞 k) := by
        by_cases hwq : (q : 𝓞 k) ∈ w.asIdeal
        · have hwv : w ≠ v := fun heq ↦ hv_nq (heq ▸ hwq)
          have h_at_w : (New.principalIdele δU).val w * u.val w = (New.principalIdele δ₀U).val w := by
            have h1 := congrArg (fun z : (New.𝔸f k)ˣ ↦ z.val w) h_eq
            have ha_inv : a⁻¹.val w = (a.val w)⁻¹ := by
              have hmul : a⁻¹.val w * a.val w = 1 := by change (a⁻¹ * a).val w = 1; simp
              exact eq_inv_of_mul_eq_one_left hmul
            have hloc1 : (New.locIdele v (New.uniformizer v)).val w = 1 := by
              change (New.ideleAt w (New.locIdele v (New.uniformizer v))).val = 1
              rw [New.ideleAt_locIdele_of_ne hwv, Units.val_one]
            change (New.principalIdele δU).val w * u.val w =
              (New.locIdele v (New.uniformizer v)).val w * a⁻¹.val w at h1
            rw [hloc1, one_mul, ha_inv, ha_eval w, ite_eq_left hwq, inv_inv] at h1
            exact h1
          have h_diff_eq : (New.principalIdele δU).val w - (New.principalIdele δ₀U).val w =
              -((New.principalIdele δU).val w * (u.val w - 1)) := by
            calc (New.principalIdele δU).val w - (New.principalIdele δ₀U).val w
                = (New.principalIdele δU).val w - (New.principalIdele δU).val w * u.val w := by
                  rw [h_at_w]
              _ = -((New.principalIdele δU).val w * (u.val w - 1)) := by ring
          have h_val_diff : w.valuation k ((δ - δ₀ : 𝓞 k) : k) =
              Valued.v ((New.principalIdele δU).val w - (New.principalIdele δ₀U).val w) := by
            have h_eval : New.evalAt w (algebraMap k (New.𝔸f k) ((δ - δ₀ : 𝓞 k) : k)) =
                (New.principalIdele δU).val w - (New.principalIdele δ₀U).val w := by
              rw [show ((δ - δ₀ : 𝓞 k) : k) = (δ : k) - (δ₀ : k) from rfl, hδ_val, map_sub, map_sub]
              rfl
            rw [← h_eval, hv_eval]
          rw [← w.valuation_of_algebraMap (K := k) (δ - δ₀)]
          change w.valuation k ((δ - δ₀ : 𝓞 k) : k) ≤ w.intValuation (q : 𝓞 k)
          rw [h_val_diff, h_diff_eq, Valuation.map_neg, map_mul, hv_princ w δU,
            h_val_eq w, ite_eq_right hwv, one_mul]
          exact hu_Wq.2 w hwq
        · have hq_unit : w.intValuation (q : 𝓞 k) = 1 :=
            le_antisymm (w.intValuation_le_one _)
              (not_lt.1 fun hlt ↦ hwq ((w.intValuation_lt_one_iff_mem _).1 hlt))
          rw [hq_unit]
          exact w.intValuation_le_one _
      obtain ⟨c, hc⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k
          (((δ - δ₀ : 𝓞 k) : k) / (q : k)) fun w ↦ by
        rw [map_div₀]
        have h1 : w.valuation k ((δ - δ₀ : 𝓞 k) : k) ≤ w.valuation k (q : k) := by
          change w.valuation k (algebraMap (𝓞 k) k (δ - δ₀)) ≤
            w.valuation k (algebraMap (𝓞 k) k (q : 𝓞 k))
          rw [w.valuation_of_algebraMap, w.valuation_of_algebraMap]
          exact h_loc w
        exact div_le_one_of_le₀ h1 _root_.zero_le
      refine Ideal.mem_span_singleton.2 ⟨c, ?_⟩
      apply Subtype.ext
      change ((δ - δ₀ : 𝓞 k) : k) = (q : k) * (c : k)
      rw [show (c : k) = ((δ - δ₀ : 𝓞 k) : k) / (q : k) from hc]
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne q))).symm
    exact ⟨δ, fun σ ↦ by rw [hδ_val]; exact hδU_pos σ, hspan_eq, hq_dvd⟩
  -- Transfer `HasPrimeDensity` from the coset `a W` to the good prime-element set.
  refine ⟨W.index, Subgroup.index_pos, ?_⟩
  have h_cofin_bad : ∀ᶠ v : New.FinPlace k in Filter.cofinite,
      (q : 𝓞 k) ∉ v.asIdeal ∧ ¬(v.q : ℤ) ∣ NumberField.discr k := by
    have hq_fin : {v : New.FinPlace k | (q : 𝓞 k) ∈ v.asIdeal}.Finite :=
      Sq_fin.finite_toSet.subset fun v hv ↦ (hmem_Sq v).2 hv
    have hd_fin : {v : New.FinPlace k | (v.q : ℤ) ∣ NumberField.discr k}.Finite := by
      have hd_ne : (NumberField.discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
      have h_sub : {v : New.FinPlace k | (v.q : ℤ) ∣ NumberField.discr k} ⊆
          (Finset.biUnion ((NumberField.discr k).natAbs.divisors) fun m ↦
            New.finPlacesAbove k m.minFac : Set (New.FinPlace k)) := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_biUnion]
        have hvq_dvd : v.q ∣ (NumberField.discr k).natAbs := Int.ofNat_dvd_left.1 hv
        refine ⟨v.q, Nat.mem_divisors.2 ⟨hvq_dvd, hd_ne⟩, ?_⟩
        have hp : v.q.minFac.Prime := Nat.minFac_prime v.one_lt_q.ne'
        rw [New.mem_finPlacesAbove_iff hp]
        have h_under_prime := Nat.absNorm_under_prime v.asIdeal
        have h_pow : (v.asIdeal.under ℤ).absNorm ^ v.asIdeal.inertiaDeg ℤ = v.q :=
          (v.asIdeal.under ℤ).absNorm_pow_inertiaDeg v.asIdeal
        have h_min : v.q.minFac = (v.asIdeal.under ℤ).absNorm := by
          rw [← h_pow, h_under_prime.pow_minFac (v.asIdeal.inertiaDeg_pos ℤ).ne']
        have h_mem_under : ((v.asIdeal.under ℤ).absNorm : ℤ) ∈ v.asIdeal.under ℤ := by
          obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
          have hg_abs : g.natAbs = (v.asIdeal.under ℤ).absNorm := by
            have := congrArg Ideal.absNorm hg
            rw [Ideal.absNorm_span_singleton, Algebra.norm_self] at this
            simpa using this.symm
          rw [← hg_abs, hg, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        rw [h_min]
        simpa [Ideal.mem_under] using h_mem_under
      exact (Finset.finite_toSet _).subset h_sub
    exact Filter.mem_of_superset (Set.Finite.compl_mem_cofinite (hq_fin.union hd_fin)) fun v hv ↦
      ⟨fun h ↦ hv (Or.inl h), fun h ↦ hv (Or.inr h)⟩
  -- Build `HasPrimeDensity` directly via `h_dens_coset` and cofinite comparison.
  -- Notice: for `v ∉ bad`, `locIdele v (uniformizer v) / a ∈ W` implies the target predicate.
  -- To get exact equality, observe that if `δ` is totally positive with `(δ) = v` and `q ∣ δ - δ₀`,
  -- then `locIdele v (uniformizer v) / a ∈ W` holds as well!
  have h_iff_cofin : ∀ᶠ v : New.FinPlace k in Filter.cofinite,
      (New.locIdele v (New.uniformizer v) / a ∈ W) ↔
        (¬(v.q : ℤ) ∣ NumberField.discr k ∧
          ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
            (q : 𝓞 k) ∣ δ - δ₀) := by
    refine h_cofin_bad.mono fun v ⟨hv_nq, hv_nd⟩ ↦ ⟨fun hW_mem ↦ ⟨hv_nd, h_extract v hv_nq hW_mem⟩, ?_⟩
    rintro ⟨-, δ, hδ_pos, hδ_span, hδ_cong⟩
    have hδ_ne : δ ≠ 0 := fun h0 ↦ v.ne_bot (by rw [← hδ_span, h0]; simp)
    let δU : kˣ := Units.mk0 (δ : k) (fun h0 ↦ hδ_ne (Subtype.ext h0))
    let u : (New.𝔸f k)ˣ := (New.principalIdele δU)⁻¹ * (New.locIdele v (New.uniformizer v) / a)
    have h_eq : New.locIdele v (New.uniformizer v) / a = New.principalIdele δU * u := by
      simp [u]
    rw [h_eq]
    refine mul_mem (hW_pos δU hδ_pos) ((le_sup_right : W_q ≤ W) ?_)
    have h_val_δ (w : New.FinPlace k) :
        w.valuation k (δU : k) = if w = v then WithZero.exp (-1 : ℤ) else 1 := by
      change w.valuation k (algebraMap (𝓞 k) k δ) = _
      rw [w.valuation_of_algebraMap]
      have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      have h_ne : w.intValuation δ ≠ 0 := w.intValuation_ne_zero δ hδ_ne
      rw [← WithZero.exp_log h_ne, ← neg_neg (w.intValuation δ).log]
      have h_log : -(w.intValuation δ).log =
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).count w.asIdeal : ℤ) := by
        have := neg_valuation_log_eq_count w hδ_ne
        simpa [← w.valuation_of_algebraMap (K := k) δ] using this
      rw [h_log, hδ_span, UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prim.irreducible,
        Multiset.count_singleton]
      by_cases hwv : w = v
      · subst hwv; simp
      · have hne : w.asIdeal ≠ v.asIdeal := fun h ↦ hwv (IsDedekindDomain.HeightOneSpectrum.ext h)
        simp [hwv, hne]
    refine ⟨New.mem_idelesUnitOff.2 fun w _ ↦ ?_, fun w hwq ↦ ?_⟩
    · have hu_w : u.val w = ((New.principalIdele δU).val w)⁻¹ *
          ((New.locIdele v (New.uniformizer v)).val w * (a.val w)⁻¹) := by
        have h1 : (New.principalIdele δU)⁻¹.val w = ((New.principalIdele δU).val w)⁻¹ := by
          have hmul : (New.principalIdele δU)⁻¹.val w * (New.principalIdele δU).val w = 1 := by
            change ((New.principalIdele δU)⁻¹ * New.principalIdele δU).val w = 1; simp
          exact eq_inv_of_mul_eq_one_left hmul
        have h2 : a⁻¹.val w = (a.val w)⁻¹ := by
          have hmul : a⁻¹.val w * a.val w = 1 := by change (a⁻¹ * a).val w = 1; simp
          exact eq_inv_of_mul_eq_one_left hmul
        change (New.principalIdele δU)⁻¹.val w * ((New.locIdele v (New.uniformizer v)).val w * a⁻¹.val w) = _
        rw [h1, h2]
      rw [hu_w, map_mul, map_mul, map_inv₀, map_inv₀, hv_princ w δU, h_val_δ w]
      have ha_val1 : Valued.v (a.val w) = 1 := by
        rw [ha_eval w]
        split_ifs with hwq
        · rw [map_inv₀, hv_princ w δ₀U, show (δ₀U : k) = (δ₀ : k) from rfl]
          have hδ₀_not : δ₀ ∉ w.asIdeal := fun hmem ↦ by
            obtain ⟨r, s, hrs⟩ := hδ₀_cop
            have h1 : (1 : 𝓞 k) ∈ w.asIdeal := by
              rw [← hrs]
              exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left r hmem)
                (w.asIdeal.mul_mem_left s hwq)
            exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
          have hle : w.valuation k (δ₀ : k) ≤ 1 := by
            change w.valuation k (algebraMap (𝓞 k) k δ₀) ≤ 1
            rw [w.valuation_of_algebraMap]; exact w.intValuation_le_one δ₀
          have hnotlt : ¬w.valuation k (δ₀ : k) < 1 := fun hlt ↦ by
            change w.valuation k (algebraMap (𝓞 k) k δ₀) < 1 at hlt
            rw [w.valuation_of_algebraMap] at hlt
            exact hδ₀_not ((w.intValuation_lt_one_iff_mem δ₀).1 hlt)
          rw [le_antisymm hle (not_lt.1 hnotlt), inv_one]
        · exact map_one _
      rw [ha_val1, inv_one, mul_one]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl, New.locIdele_apply_self, New.v_uniformizer,
          inv_mul_cancel₀ WithZero.exp_ne_zero]
      · rw [ite_eq_right hwv, inv_one, one_mul]
        change Valued.v ((New.ideleAt w (New.locIdele v (New.uniformizer v))).val) = 1
        rw [New.ideleAt_locIdele_of_ne hwv, Units.val_one, map_one]
    · have hwv : w ≠ v := fun heq ↦ hv_nq (heq ▸ hwq)
      have hloc1 : (New.locIdele v (New.uniformizer v)).val w = 1 := by
        change (New.ideleAt w (New.locIdele v (New.uniformizer v))).val = 1
        rw [New.ideleAt_locIdele_of_ne hwv, Units.val_one]
      have ha_inv : a⁻¹.val w = (New.principalIdele δ₀U).val w := by
        have hmul : a⁻¹.val w * a.val w = 1 := by change (a⁻¹ * a).val w = 1; simp
        have h1 : a⁻¹.val w = (a.val w)⁻¹ := eq_inv_of_mul_eq_one_left hmul
        rw [h1, ha_eval w, ite_eq_left hwq, inv_inv]
      have hu_w : u.val w = ((New.principalIdele δU).val w)⁻¹ * (New.principalIdele δ₀U).val w := by
        have h1 : (New.principalIdele δU)⁻¹.val w = ((New.principalIdele δU).val w)⁻¹ := by
          have hmul : (New.principalIdele δU)⁻¹.val w * (New.principalIdele δU).val w = 1 := by
            change ((New.principalIdele δU)⁻¹ * New.principalIdele δU).val w = 1; simp
          exact eq_inv_of_mul_eq_one_left hmul
        change (New.principalIdele δU)⁻¹.val w * ((New.locIdele v (New.uniformizer v)).val w * a⁻¹.val w) = _
        rw [h1, hloc1, one_mul, ha_inv]
      have h_sub : u.val w - 1 =
          -((New.principalIdele δU).val w)⁻¹ * ((New.principalIdele δU).val w - (New.principalIdele δ₀U).val w) := by
        have hne : (New.principalIdele δU).val w ≠ 0 := by
          have h1 : Valued.v ((New.principalIdele δU).val w) = 1 := by
            rw [hv_princ w δU, h_val_δ w, ite_eq_right hwv]
          intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
        rw [hu_w]
        field_simp [hne]
        ring
      rw [h_sub, map_mul, Valuation.map_neg, map_inv₀, hv_princ w δU,
        h_val_δ w, ite_eq_right hwv, inv_one, one_mul]
      have h_eval : New.evalAt w (algebraMap k (New.𝔸f k) ((δ - δ₀ : 𝓞 k) : k)) =
          (New.principalIdele δU).val w - (New.principalIdele δ₀U).val w := by
        rw [show ((δ - δ₀ : 𝓞 k) : k) = (δ : k) - (δ₀ : k) from rfl, map_sub, map_sub]; rfl
      rw [← h_eval, hv_eval]
      change w.valuation k (algebraMap (𝓞 k) k (δ - δ₀)) ≤ w.intValuation (q : 𝓞 k)
      rw [w.valuation_of_algebraMap]
      obtain ⟨c, hc⟩ := hδ_cong
      rw [hc, map_mul]
      exact (mul_le_mul' le_rfl (w.intValuation_le_one c)).trans_eq (mul_one _)
  obtain ⟨err, herr_O, herr_sum⟩ := h_dens_coset
  let P_good (v : New.FinPlace k) : Prop :=
    ¬(v.q : ℤ) ∣ NumberField.discr k ∧
      ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
        (q : 𝓞 k) ∣ δ - δ₀
  let diffFin : Finset (New.FinPlace k) :=
    (Filter.eventually_cofinite.1 h_iff_cofin).toFinset
  let corr (s : ℝ) : ℂ :=
    ∑ v ∈ diffFin,
      (if v.q.Prime then (if P_good v then (W.index : ℂ) else 0) -
        (if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0) else 0) *
      (v.q : ℂ) ^ (-s : ℂ)
  have h_corr_O : corr =O[𝓝[>] 1] (1 : ℝ → ℝ) := by
    refine Asymptotics.IsBigO.of_bound (diffFin.card * (2 * W.index)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Pi.one_apply, norm_one, mul_one]
    calc ‖corr s‖
        ≤ ∑ v ∈ diffFin, ‖(if v.q.Prime then (if P_good v then (W.index : ℂ) else 0) -
            (if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0) else 0) *
            (v.q : ℂ) ^ (-s : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _v ∈ diffFin, (2 * (W.index : ℝ)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q)]
          have hpow : (v.q : ℝ) ^ (-(s : ℂ)).re ≤ 1 := by
            rw [neg_re, ofReal_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast v.one_lt_q.le) (by linarith)
          have hcoef : ‖(if v.q.Prime then (if P_good v then (W.index : ℂ) else 0) -
              (if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0) else 0)‖ ≤
              2 * (W.index : ℝ) := by
            split_ifs <;> simp <;> linarith
          calc _ ≤ (2 * (W.index : ℝ)) * 1 := mul_le_mul hcoef hpow (by positivity) (by positivity)
            _ = 2 * (W.index : ℝ) := mul_one _
      _ = diffFin.card * (2 * (W.index : ℝ)) := by simp
  refine ⟨fun s ↦ err s + corr s, herr_O.add h_corr_O, ?_⟩
  filter_upwards [herr_sum] with s hs
  have h_corr_sum : HasSum (fun v : New.FinPlace k ↦
      (if v.q.Prime then (if P_good v then (W.index : ℂ) else 0) -
        (if New.locIdele v (New.uniformizer v) / a ∈ W then (W.index : ℂ) else 0) else 0) *
      (v.q : ℂ) ^ (-s : ℂ)) (corr s) := by
    refine hasSum_sum_of_ne_finset_zero fun v hv ↦ ?_
    have hiff : (New.locIdele v (New.uniformizer v) / a ∈ W) ↔ P_good v := by
      by_contra hne
      exact hv (Set.Finite.mem_toFinset _ |>.2 hne)
    by_cases h1 : P_good v
    · simp [h1, hiff.2 h1]
    · simp [h1, mt hiff.1 h1]
  have h_add := hs.add h_corr_sum
  convert h_add using 1
  · ext v
    by_cases hp : v.q.Prime <;> simp [hp, sub_mul, P_good]
  · ring

/-- **Dyadic summability criterion:** if `S : Set (New.FinPlace k)` has at most `O(X ^ (1 - η))`
elements of norm `≤ X` for some `η > 0`, then `∑_{v ∈ S, v.q prime} v.q ^ (-1)` converges, hence
`S` has Dirichlet density `0` (`HasPrimeDensity (if v ∈ S then C else 0) 0`). -/
private lemma hasPrimeDensity_zero_of_ncard_isBigO {k : Type} [Field k] [NumberField k]
    {S : Set (New.FinPlace k)} {η : ℝ} (hη : 0 < η) (C : ℂ)
    (hO : (fun X : ℕ ↦ (({v : New.FinPlace k | v.q ≤ X ∧ v ∈ S}.ncard) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - η)) :
    New.HasPrimeDensity (fun v : New.FinPlace k ↦ if v ∈ S then C else 0) 0 := by
  obtain ⟨M, hM_pos, hM_ev⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hM_ev
  obtain ⟨X₀, hX₀⟩ := hM_ev
  -- Bound the sum over any finite set of places in `S` by splitting into dyadic shells `[2^j, 2^(j+1))`.
  have h_fin_le (X : ℕ) : {v : New.FinPlace k | v.q ≤ X}.Finite := by
    have h_sub : {v : New.FinPlace k | v.q ≤ X} ⊆
        (Finset.biUnion (Finset.Icc 2 X) fun m ↦ New.finPlacesAbove k m.minFac : Set (New.FinPlace k)) := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨v.q, Finset.mem_Icc.2 ⟨v.one_lt_q, hv⟩, ?_⟩
      have hp : v.q.minFac.Prime := Nat.minFac_prime v.one_lt_q.ne'
      rw [New.mem_finPlacesAbove_iff hp]
      have h_under_prime := Nat.absNorm_under_prime v.asIdeal
      have h_pow : (v.asIdeal.under ℤ).absNorm ^ v.asIdeal.inertiaDeg ℤ = v.q :=
        (v.asIdeal.under ℤ).absNorm_pow_inertiaDeg v.asIdeal
      have h_min : v.q.minFac = (v.asIdeal.under ℤ).absNorm := by
        rw [← h_pow, h_under_prime.pow_minFac (v.asIdeal.inertiaDeg_pos ℤ).ne']
      have h_mem_under : ((v.asIdeal.under ℤ).absNorm : ℤ) ∈ v.asIdeal.under ℤ := by
        obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
        have hg_abs : g.natAbs = (v.asIdeal.under ℤ).absNorm := by
          have := congrArg Ideal.absNorm hg
          rw [Ideal.absNorm_span_singleton, Algebra.norm_self] at this
          simpa using this.symm
        rw [← hg_abs, hg, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      rw [h_min]
      simpa [Ideal.mem_under] using h_mem_under
    exact (Finset.finite_toSet _).subset h_sub
  let M' : ℝ := M + ({v : New.FinPlace k | v.q ≤ X₀}.ncard : ℝ)
  have hM'_pos : 0 ≤ M' := by positivity
  -- Replace `η` by `η' := min η (1 / 2) ∈ (0, 1/2]` so `1 - η' ≥ 1 / 2 > 0` unconditionally.
  have h_summable_inv :
      Summable (fun v : New.FinPlace k ↦ if v ∈ S then (v.q : ℝ)⁻¹ else 0) := by
    let η' : ℝ := min η (1 / 2)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    have hη'_le : η' ≤ 1 / 2 := min_le_right _ _
    have h_cnt (X : ℕ) (hX : 1 ≤ X) :
        (({v : New.FinPlace k | v.q ≤ X ∧ v ∈ S}.ncard) : ℝ) ≤ M' * (X : ℝ) ^ (1 - η') := by
      by_cases hge : X₀ ≤ X
      · have h1 := hX₀ X hge
        rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at h1
        have hrp : (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ (1 - η') :=
          Real.rpow_le_rpow_of_exponent_le (mod_cast hX) (by linarith [min_le_left η (1 / 2)])
        calc _ ≤ M * (X : ℝ) ^ (1 - η) := h1
          _ ≤ M * (X : ℝ) ^ (1 - η') := mul_le_mul_of_nonneg_left hrp hM_pos.le
          _ ≤ M' * (X : ℝ) ^ (1 - η') :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
              (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      · have hle : {v : New.FinPlace k | v.q ≤ X ∧ v ∈ S}.ncard ≤
            {v : New.FinPlace k | v.q ≤ X₀}.ncard :=
          Set.ncard_le_ncard (fun v hv ↦ hv.1.trans (by omega)) (h_fin_le X₀)
        have h1le : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η') :=
          Real.one_le_rpow (mod_cast hX) (by linarith)
        calc (({v : New.FinPlace k | v.q ≤ X ∧ v ∈ S}.ncard) : ℝ)
            ≤ ({v : New.FinPlace k | v.q ≤ X₀}.ncard : ℝ) := mod_cast hle
          _ ≤ M' * 1 := by dsimp only [M']; linarith
          _ ≤ M' * (X : ℝ) ^ (1 - η') := mul_le_mul_of_nonneg_left h1le hM'_pos
    let r : ℝ := (2 : ℝ) ^ (-η')
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hη'_pos)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
    refine summable_of_sum_le (fun v ↦ by split_ifs <;> positivity)
      (c := (2 * M') / (1 - r)) fun u ↦ ?_
    let N : ℕ := u.sup (fun v ↦ Nat.log 2 v.q) + 1
    have h_shell (v : New.FinPlace k) (hv : v ∈ u) :
        ∃ j ∈ Finset.range N, 2 ^ j ≤ v.q ∧ v.q < 2 ^ (j + 1) := by
      refine ⟨Nat.log 2 v.q, Finset.mem_range.2 ?_, Nat.pow_log_le_self 2 (zero_lt_one.trans v.one_lt_q).ne',
        Nat.lt_pow_succ_log_self one_lt_two v.q⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun w : New.FinPlace k ↦ Nat.log 2 w.q) hv)
    let f_shell (j : ℕ) : Finset (New.FinPlace k) :=
      u.filter fun v ↦ v ∈ S ∧ 2 ^ j ≤ v.q ∧ v.q < 2 ^ (j + 1)
    have h_sum_le : ∑ v ∈ u, (if v ∈ S then (v.q : ℝ)⁻¹ else 0) ≤
        ∑ j ∈ Finset.range N, ∑ v ∈ f_shell j, (v.q : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      have hsub : u.filter (· ∈ S) ⊆ (Finset.range N).biUnion f_shell := by
        intro v hv
        obtain ⟨hvu, hvS⟩ := Finset.mem_filter.1 hv
        obtain ⟨j, hj, hj1, hj2⟩ := h_shell v hvu
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨hvu, hvS, hj1, hj2⟩⟩
      have h_disj : ((Finset.range N : Set ℕ).PairwiseDisjoint f_shell) := by
        intro i _ j _ hij
        change Disjoint (f_shell i) (f_shell j)
        rw [Finset.disjoint_left]
        intro v hvi hvj
        have hi := (Finset.mem_filter.1 hvi).2.2
        have hj := (Finset.mem_filter.1 hvj).2.2
        have h1 : i < j + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (hi.1.trans_lt hj.2)
        have h2 : j < i + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (hj.1.trans_lt hi.2)
        exact hij (by omega)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans_eq
        (Finset.sum_biUnion h_disj)
    have h_each (j : ℕ) : ∑ v ∈ f_shell j, (v.q : ℝ)⁻¹ ≤ (2 * M') * r ^ j := by
      have hcard : ((f_shell j).card : ℝ) ≤ M' * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - η') := by
        have hsub : (f_shell j : Set (New.FinPlace k)) ⊆ {v : New.FinPlace k | v.q ≤ 2 ^ (j + 1) ∧ v ∈ S} := by
          intro v hv
          obtain ⟨_, hvS, _, hj2⟩ := Finset.mem_filter.1 hv
          exact ⟨hj2.le, hvS⟩
        have hle_nc : (f_shell j).card ≤ {v : New.FinPlace k | v.q ≤ 2 ^ (j + 1) ∧ v ∈ S}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub ((h_fin_le (2 ^ (j + 1))).subset fun _ hv ↦ hv.1)
        exact (Nat.cast_le.2 hle_nc).trans (h_cnt (2 ^ (j + 1)) (Nat.one_le_pow _ _ two_pos))
      calc ∑ v ∈ f_shell j, (v.q : ℝ)⁻¹
          ≤ ∑ _v ∈ f_shell j, ((2 ^ j : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hge : 2 ^ j ≤ v.q := (Finset.mem_filter.1 hv).2.2.1
            exact inv_anti₀ (by positivity) (mod_cast hge)
        _ = ((f_shell j).card : ℝ) * ((2 ^ j : ℕ) : ℝ)⁻¹ := by simp
        _ ≤ (M' * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - η')) * ((2 ^ j : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = M' * (2 : ℝ) ^ (1 - η') * r ^ j := by
            push_cast
            rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_neg zero_le_two, mul_assoc, mul_assoc,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            have hexp : (j : ℝ) * (1 - η') + ((1 - η') + -(j : ℝ)) = (1 - η') + (-η' * (j : ℝ)) := by ring
            rw [hexp, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast]
            ring
        _ ≤ (2 * M') * r ^ j := by
            have h2le : (2 : ℝ) ^ (1 - η') ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            have hrp : 0 ≤ r ^ j := pow_nonneg hr_nn j
            calc M' * (2 : ℝ) ^ (1 - η') * r ^ j
                ≤ M' * 2 * r ^ j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le hM'_pos) hrp
              _ = 2 * M' * r ^ j := by ring
    calc ∑ v ∈ u, (if v ∈ S then (v.q : ℝ)⁻¹ else 0)
        ≤ ∑ j ∈ Finset.range N, (2 * M') * r ^ j := h_sum_le.trans (Finset.sum_le_sum fun j _ ↦ h_each j)
      _ = (2 * M') * ∑ j ∈ Finset.range N, r ^ j := by rw [← Finset.mul_sum]
      _ ≤ (2 * M') * (1 - r)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hr_lt.ne]
          have h1mr : 0 < 1 - r := sub_pos.2 hr_lt
          rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
          have : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg hr_nn N]
          exact div_le_div_of_nonneg_right this h1mr.le
      _ = (2 * M') / (1 - r) := by rw [div_eq_mul_inv]
  -- Since `∑_{v ∈ S} v.q⁻¹` converges, the Dirichlet sum over `S` is `O(1)` as `s → 1⁺`, so density is `0`.
  let K_sum : ℝ := ∑' v : New.FinPlace k, if v ∈ S then (v.q : ℝ)⁻¹ else 0
  have h_sum_s (s : ℝ) (hs : 1 < s) :
      Summable (fun v : New.FinPlace k ↦
        (if v.q.Prime then (if v ∈ S then C else 0) else 0) * (v.q : ℂ) ^ (-s : ℂ)) := by
    refine (h_summable_inv.mul_left ‖C‖).of_norm_bounded fun v ↦ ?_
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re, ofReal_re]
    by_cases hvS : v ∈ S
    · by_cases hvp : v.q.Prime
      · simp only [hvS, hvp, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg C)
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
      · simp [hvp, hvS]
    · simp [hvS]
  refine ⟨fun s ↦ ∑' v : New.FinPlace k,
      (if v.q.Prime then (if v ∈ S then C else 0) else 0) * (v.q : ℂ) ^ (-s : ℂ),
    ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (‖C‖ * K_sum) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Pi.one_apply, norm_one, mul_one]
    calc ‖∑' v : New.FinPlace k,
            (if v.q.Prime then (if v ∈ S then C else 0) else 0) * (v.q : ℂ) ^ (-s : ℂ)‖
        ≤ ∑' v : New.FinPlace k, ‖(if v.q.Prime then (if v ∈ S then C else 0) else 0) *
            (v.q : ℂ) ^ (-s : ℂ)‖ := norm_tsum_le_tsum_norm (h_sum_s s hs).norm
      _ ≤ ∑' v : New.FinPlace k, ‖C‖ * (if v ∈ S then (v.q : ℝ)⁻¹ else 0) := by
          refine Summable.tsum_le_tsum (fun v ↦ ?_) (h_sum_s s hs).norm (h_summable_inv.mul_left ‖C‖)
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re, ofReal_re]
          by_cases hvS : v ∈ S
          · by_cases hvp : v.q.Prime
            · simp only [hvS, hvp, ↓reduceIte]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg C)
              rw [← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
            · simp [hvp, hvS]
          · simp [hvS]
      _ = ‖C‖ * K_sum := tsum_mul_left
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using (h_sum_s s hs).hasSum

end NarrowRayDensityAndTarget1Reduction

/-- **M1 Stage-2 Reduction (`ERH.target1_choice_of_d_of_box_count`):** for EVERY totally real number
field `k` (abelian or non-abelian!), `ERH.Target1_choice_of_d k` follows unconditionally from a
single power-saving box count `O(X ^ (1 - η))` (`η > 0`) on `ERH.IsBadIntrinsicPrime` (Theorem E
of `target1-count-without-large-sieve-erh-9.md`, mirroring `exists_entireL_quadTwist_ne_zero` in
`Lib/Analytic/QuadraticTwist.lean` via `New.hasPrimeDensity_totallyPositive_prime_modEq`). -/
theorem ERH.target1_choice_of_d_of_box_count
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_count : ∀ (q : ℕ) [NeZero q], 8 * New.discrRad k * New.abelianConductor k ∣ q →
      ∀ {δ₀ : 𝓞 k}, (∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re) →
        (8 : 𝓞 k) ∣ δ₀ + 1 → IsCoprime δ₀ (q : 𝓞 k) →
      ∀ {β : ℝ} (H : ℝ), 1 / 2 < β → β < 1 →
        ∃ η : ℝ, 0 < η ∧
          (fun X : ℕ ↦ (({v : New.FinPlace k | v.q ≤ X ∧
            ERH.IsBadIntrinsicPrime k q δ₀ β H v}.ncard) : ℝ)) =O[atTop]
            fun X : ℕ ↦ (X : ℝ) ^ (1 - η)) :
    ERH.Target1_choice_of_d k := by
  intro q _ hq δ₀ hδ₀_pos hδ₀_8 hδ₀_cop ρ₀ hρ₀_gt hρ₀_lt
  have hδ₀_ne : δ₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨ψ⟩ : Nonempty (k →+* ℂ) := inferInstance
    have h := hδ₀_pos ψ
    simp [h0] at h
  obtain ⟨C, hC_pos, h_dens_good⟩ :=
    New.hasPrimeDensity_totallyPositive_prime_modEq k q hδ₀_ne hδ₀_cop
  obtain ⟨η, hη_pos, hO_bad⟩ :=
    h_count q hq hδ₀_pos hδ₀_8 hδ₀_cop |ρ₀.im| hρ₀_gt hρ₀_lt
  have h_dens_bad := hasPrimeDensity_zero_of_ncard_isBigO
    (S := {v : New.FinPlace k | ERH.IsBadIntrinsicPrime k q δ₀ ρ₀.re |ρ₀.im| v})
    hη_pos (C : ℂ) hO_bad
  -- There must exist a good degree-one unramified prime `v` that is NOT bad.
  have h_exists_good : ∃ v : New.FinPlace k,
      v.q.Prime ∧ ¬(v.q : ℤ) ∣ NumberField.discr k ∧
      (∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
        (q : 𝓞 k) ∣ δ - δ₀) ∧
      ¬ERH.IsBadIntrinsicPrime k q δ₀ ρ₀.re |ρ₀.im| v := by
    classical
    by_contra! h_all_bad
    have h_le : (1 : ℂ).re ≤ (0 : ℂ).re := by
      apply h_dens_good.re_le_re h_dens_bad
      refine Filter.Eventually.of_forall fun v hv_prime ↦ ?_
      by_cases hgood : ¬(v.q : ℤ) ∣ NumberField.discr k ∧
          ∃ δ : 𝓞 k, (∀ σ : k →+* ℝ, 0 < σ (δ : k)) ∧ Ideal.span {δ} = v.asIdeal ∧
            (q : 𝓞 k) ∣ δ - δ₀
      · have hbad : ERH.IsBadIntrinsicPrime k q δ₀ ρ₀.re |ρ₀.im| v :=
          h_all_bad v hv_prime hgood.1 hgood.2
        simp [hgood, hbad]
      · simp only [hgood, ↓reduceIte, zero_re]
        split_ifs
        · simp
        · exact le_rfl
    norm_num at h_le
  obtain ⟨v, hv_prime, hv_nd, ⟨δ, hδ_pos_real, hδ_span, hδ_cong⟩, hv_not_bad⟩ := h_exists_good
  have hδ_pos_C : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re := fun ψ ↦ by
    have hreal : ComplexEmbedding.IsReal ψ := NumberField.IsTotallyReal.complexEmbedding_isReal ψ
    let σ : k →+* ℝ :=
      { toFun := fun x ↦ (ψ x).re
        map_one' := by simp
        map_mul' := fun x y ↦ by
          have hx := Complex.conj_eq_iff_im.1 (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x)
          have hy := Complex.conj_eq_iff_im.1 (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) y)
          simp [hx, hy]
        map_zero' := by simp
        map_add' := fun x y ↦ by simp }
    exact hδ_pos_real σ
  have h8q : 8 ∣ q :=
    ((dvd_mul_right 8 (New.discrRad k)).trans (dvd_mul_right _ (New.abelianConductor k))).trans hq
  have hδ_4 : (4 : 𝓞 k) ∣ 1 + δ := New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong
  let η := New.quadRayClassChar k hδ_pos_C hδ_4
  have hm_ne : Ideal.span {(q : 𝓞 k)} * Ideal.span {δ} ≠ ⊥ := by
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hpos := hδ_pos_C (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
      simp [h0] at hpos
    exact mul_ne_zero
      (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (NeZero.ne q)))
      (mt Ideal.span_singleton_eq_bot.1 hδ_ne)
  have h_ne_box (ξ : DirichletCharacter ℂ q) (s : ℂ) (hs_re : ρ₀.re ≤ s.re)
      (hs_im : |s.im| ≤ |ρ₀.im|) :
      New.entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) s ≠ 0 :=
    fun h0 ↦ hv_not_bad ⟨hv_prime, δ, hδ_pos_C, hδ_4, hδ_span, hδ_cong, ξ, s, hs_re, hs_im, h0⟩
  have h_norm_eq : (Ideal.span {δ}).absNorm = v.q := by rw [hδ_span]
  have h_ord_le (x : ℝ) (hx : ρ₀.re ≤ x) (_ : x < 1) :
      ∑ ξ : DirichletCharacter ℂ q,
          analyticOrderNatAt
            (New.entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η))
            (x : ℂ) ≤
        ∑ ξ : DirichletCharacter ℂ q,
          analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) (x : ℂ) := by
    have ht_zero : ∑ ξ : DirichletCharacter ℂ q,
        analyticOrderNatAt
          (New.entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η))
          (x : ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro ξ _
      let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η
      have h_ne_top : analyticOrderAt (New.entireRayHeckeL k χ_tw) (x : ℂ) ≠ ⊤ := by
        intro h_top
        exact New.entireRayHeckeL_ne_zero_of_re_gt k hm_ne χ_tw
          (by norm_num : (31 : ℝ) / 32 < (1 : ℂ).re)
          (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (fun z _ ↦ New.analyticAt_entireRayHeckeL k χ_tw z)
            isPreconnected_univ (Set.mem_univ (x : ℂ)) (analyticOrderAt_eq_top.1 h_top) (Set.mem_univ 1))
      have h_ord_iff :
          analyticOrderNatAt (New.entireRayHeckeL k χ_tw) (x : ℂ) = 0 ↔
            New.entireRayHeckeL k χ_tw (x : ℂ) ≠ 0 := by
        rw [← (New.analyticAt_entireRayHeckeL k χ_tw (x : ℂ)).analyticOrderAt_eq_zero,
          ← Nat.cast_analyticOrderNatAt h_ne_top, Nat.cast_eq_zero]
      exact h_ord_iff.2 (h_ne_box ξ (x : ℂ) (by simpa using hx) (by simp))
    rw [ht_zero]
    exact Nat.zero_le _
  exact ⟨δ, hδ_pos_C, hδ_cong, h_norm_eq.symm ▸ hv_prime, h_norm_eq.symm ▸ hv_nd,
    h_ord_le, fun ξ ↦ h_ne_box ξ ρ₀ le_rfl le_rfl⟩
