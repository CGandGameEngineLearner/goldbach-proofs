-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Heights.GaussPoints.MainComponentCurve
import GaussianModel.RankTwo.Heights.GaussPoints.FewSections
import GaussianModel.RankTwo.Heights.GaussPoints.FrameComparison

namespace RankTwoForms.Heights.Gauss.Curve
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter Topology

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} [w.IsMean] {ε : ℝ}

theorem exists_part {N V : Pad K P} {M Z : Samp K P} {q r a ζ η : ℝ} {m : ℕ} [Z.HasMeanExchangeableKernel w] (kn : N.sys.HasRank w N.rank) (kv : V.sys.HasRank w V.rank)
    (km : M.HasRank w r) (size : Z.size = 1) (rank : ∀ z, Z.rank z = q) (q0 : 0 < q) (a0 : 0 < a) (am : a ≤ m) (m1 : (1 : ℝ) ≤ m) (η0 : 0 < η)
    (eη : 5 * m * η = ζ) (z1 : 3 * ζ ≤ 1) (cut : M.HasCut w V.sys (a / (V.unit * V.rank)) r η) (nz : N.Fills w Z q 1 ζ)
    (nv : N.Fills w V.sys V.rank V.unit η) (nm : (N.sys * M).hull w (3 * m / η * N.unit) ≤ (a + 3 * ζ) * N.unit * (N.rank * r))
    (nmz : (N.sys * (M * Z)).hull w (3 * m / η * N.unit) ≤ (a + 1 + 3 * ζ) * N.unit * (N.rank * (r * q))) :
    ∃ Y : Samp K P, Y.IsSub (N.sys * M) ∧ (N.sys * M).size - Y.size ≤ 7 * ζ * m * N.unit * (N.rank * r) ∧
      (Y * Z ^ m).hull w (m * N.unit) ≤ r * (N.sys * Z ^ m).hull w (m * N.unit) + (3 * a + 10 * ζ * m) * N.unit * (N.rank * r * q ^ m) := by
  obtain ⟨⟨N, n, u, n0, u0⟩, V, v, B, v0, B0⟩ := N, V
  dsimp only [Pad.Fills] at *
  have r0 := cut.generates.pos; have z0 : 0 < ζ := eη ▸ by positivity
  have le_size {X : Samp K P} {x} (h : X.HasRank w x) : x ≤ X.size := by simpa [h.mean_eq] using w.mono X.rank_le_size
  obtain ⟨G, g, rfl, gen⟩ := Z.exists_general w q0.le (le_size (.of_forall rank)) (mul_pos η0 q0)
  have kz : Z.HasRank w G.size := .of_forall rank
  replace gen : G.Generates w G.size η := ⟨q0, η0.le, kz.le.sub g, by
    simp only [rank, min_self, abs_sub_comm, ← G.surplus_add_shortfall] at gen; simp; linarith [G.surplus_nonneg w G.size]⟩
  have dim {X : Samp K P} {d x} (h : X.hull w (3 * m / η * u) ≤ d * u * x) (l : d ≤ 3 * m) (x0 : 0 < x) : X.DimLE w (d * u * x) (η * x) :=
    (X.dimLE_hull w (3 * m / η * u)).mono h (by grw [h, l]; exact le_of_eq (by field_simp))
  rw [← mul_assoc N] at nmz
  obtain ⟨Y, i, corank, gap⟩ := exists_gap (δ := η * (n * r)) (t := G.size * (1 + (m : ℝ)⁻¹)) (Λ := (1 + a) * u) (ε := ζ * u * n * r * G.size)
    (D := (1 + a - 2 * ζ) * u * n * r * G.size) size rank g r0.le (le_size km) ((dim nmz (by linarith) (by positivity)).mono le_rfl)
    (dim nm (by linarith) (by positivity)) (by positivity) (by positivity) (by positivity) fun X lo hi => by
      have newton := cut.newton kv.le ((kn.mul kz).le.sub hi) (1 * u) (B * u)
      have x := (gen.mul_hull_le (kn.mul kv).le (Λ := B * u))
      grw [mul_left_comm G, ← mul_assoc N, (lo.mul_right V).hull_le w, ← nv] at x
      grw [← sub_le_iff_le_add.2 x, ← sub_le_iff_le_add.2 (nz.trans (hi.hull_le_add w))] at newton
      rw [show 1 * u + a / (B * v) * v * (B * u) = (1 + a) * u by field_simp] at newton
      generalize (M * X).hull w _ = H at newton
      rw [Weight.IsMean.mass_eq] at newton
      field_simp at newton
      linear_combination newton + u * n * r * G.size * (η * (4 * am + m1) + eη)
  refine ⟨Y, i, le_of_mul_le_mul_left ?_ (by positivity : 0 < G.size / m), (gap m _ (by positivity)).trans ?_⟩
  · linear_combination corank + u * n * r * G.size * (η * (am + m1) + eη + 3 * m * η0.le - 7 * ζ * mul_inv_cancel₀ (by positivity : (m : ℝ) ≠ 0))
  · grw [mul_pow, Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le]
    linear_combination u * n * r * G.size ^ m * ((9 * ζ + m * η) * m1 + m * eη + 3 * m ^ 2 * η0.le)

theorem eventually_fills (e : 0 < ε) (e1 : ε ≤ 1 / 2) : ∀ᶠ m : ℕ in atTop, ∀ (𝒞 : Curve K w) {Z : Samp K P} {q b} [Z.HasMeanExchangeableKernel w], 𝒞.Has Z q 1 → Z.size = 1 →
    (∀ z, Z.rank z = q) → 0 < b → b ≤ ε ^ 4 / 8 → (∀ᶠ N in 𝒞.frames b, N.Fills w Z q 1 (ε ^ 4 / 8)) →
      ∀ᶠ N in 𝒞.frames b, N.Fills w (Z ^ m) (q ^ m) m (15 * ε) := by
  obtain ⟨ζ, z0, eζ⟩ : ∃ ζ > 0, ε ^ 4 / 8 = ζ := ⟨_, by positivity, rfl⟩
  have z3 : 16 * ζ ≤ ε ^ 3 := by linear_combination 2 * ε ^ 3 * e1 - 16 * eζ
  have z1 : 64 * ζ ≤ ε := by linear_combination 4 * z3 + (4 * ε ^ 2 + 2 * ε) * e1
  rw [eζ]
  filter_upwards [eventually_hasCut (K := K) (w := w) z0 (by linarith), eventually_ge_atTop 1] with m wide m1 𝒞 Z q b _ z size rank b0 b1 fills
  replace m1 : (1 : ℝ) ≤ m := mod_cast m1
  obtain ⟨η, η0, eη⟩ : ∃ η > 0, 5 * m * η = ζ := ⟨ζ / (5 * m), by positivity, by field_simp⟩
  have η1 : 5 * η ≤ ζ := by linear_combination eη + 5 * η * m1
  have a0 : 0 < ε * m := by positivity
  obtain ⟨V, ⟨S, y, s, cut'⟩, ⟨M, r, has, cut⟩, nv, ⟨v, -⟩, big⟩ := ((wide 𝒞 z b0 fills).and <| (𝒞.knife a0 (lt_add_of_pos_right _ z0) η0).and <|
    (𝒞.fills b0 η0).and <| (𝒞.block e).and ((𝒞.tendsto.const_mul_atTop (pow_pos e 4)).eventually_gt_atTop (b + ε * m + ζ))).exists
  have := V.unit_pos; have := V.rank_pos; have := 𝒞.pos z; have := 𝒞.pos s; have := 𝒞.pos has; have := 𝒞.neBot b0
  have frame := 𝒞.has_frame b0 (lt_add_of_pos_right b z0)
  have newton {X : Samp K P} {x a ε} {N : Pad K P} (cut : X.HasCut w V.sys (a / (V.unit * V.rank)) x ε) (n : 𝒞.Has N.sys N.rank (b + ζ))
      (nv : N.Fills w V.sys V.rank V.unit η) (a0 : 0 ≤ a) : (1 - η - 2 * ε) * (a * N.unit) * (N.rank * x) ≤ (N.sys * X).hull w (a * N.unit) := by
    have := N.unit_pos; have := N.rank_pos; have := cut.generates.pos
    have h := cut.newton (𝒞.rank v).le (𝒞.rank n).le 0 (V.unit * N.unit)
    grw [← show _ ≤ _ from nv, mul_comm X, hull_zero, show 0 + a / (V.unit * V.rank) * V.rank * (V.unit * N.unit) = a * N.unit by rw [zero_add]; field_simp] at h
    generalize (N.sys * X).hull w _ = H at h
    simp only [zero_add, Weight.IsMean.mass_eq] at h; field_simp at h; linarith
  filter_upwards [frame, fills, nv, 𝒞.upper has b0 (ε * m + 3 * ζ) (by linarith) (3 * m / η) (by positivity),
    𝒞.upper (𝒞.mul has z) b0 (ε * m + 1 + 3 * ζ) (by linarith) (3 * m / η) (by positivity),
    𝒞.upper (𝒞.mul has v) b0 ((1 + ε ^ 4) * V.unit) (by linarith) (2 * V.unit) (by positivity)] with N n nz nv₁ nm nmz nmv
  obtain ⟨Y, i, corank, gap⟩ := exists_part (𝒞.rank n) (𝒞.rank v) (𝒞.rank has) size rank (𝒞.pos z) a0 (by nlinarith) m1 η0 eη (by linarith) cut nz nv₁ nm nmz
  obtain ⟨N', n', nv₂, ts⟩ := (frame.and <| nv.and <| 𝒞.upper (𝒞.mul (𝒞.mul n has) s) b0 ((1 + ε ^ 2) * (ε * m))
    (by linear_combination (m : ℝ) * z3 + 2 * b1 + (m : ℝ) * b1 + 4 * ζ * m1 + 8 * (m : ℝ) * z0) (2 * (V.unit + m)) (by positivity)).exists
  have := N.unit_pos; have := N.rank_pos; have := N'.unit_pos; have := N'.rank_pos
  have wide := (newton cut' n' nv₂ (mul_nonneg (by linarith) m.cast_nonneg)).trans
    (hull_mono _ w (show _ ≤ m * N'.unit by linear_combination 5 * m * N'.unit * z0.le))
  obtain ⟨k, k0, ek⟩ : ∃ k > 0, N'.unit = k * N.unit := ⟨N'.unit / N.unit, by positivity, by field_simp⟩
  have more {X : Samp K P} {x c} {N : Pad K P} (h : 𝒞.Has X x c) (nv : N.Fills w V.sys V.rank V.unit η) :
      (1 - ε ^ 4) * (V.unit * N.unit) * (N.rank * x * V.rank) ≤ (N.sys * X * V.sys).hull w (V.unit * N.unit) := by
    have := N.unit_pos; have := N.rank_pos; have := 𝒞.pos h
    grw [mul_comm N.sys, mul_assoc X, ← (𝒞.rank h).ge.mul_hull_le _, ← show _ ≤ _ from nv, show η ≤ ε ^ 4 by linarith]; linarith
  have key := transfer (s := k) (μ := ε * m * N.unit) (ν := V.unit * N.unit) (Λ := m * N.unit) (Λ' := 2 * (V.unit + m) * N'.unit) (𝒞.rank (𝒞.mul n has))
    (𝒞.rank (𝒞.mul n' s)) (𝒞.rank v) (by positivity) (by positivity) V.rank_pos k0 (by positivity) (by positivity) e e1 (by positivity)
    (by rw [ek]; linear_combination 2 * m * N.unit * k0.le) (by rw [ek]; linear_combination 2 * V.unit * N.unit * k0.le)
    (le_trans (by gcongr ?_ * _ * _; linarith) (newton cut n nv₁ a0.le)) (more has nv₁) (by simpa only [mul_assoc] using nmv)
    (by simpa only [ek, mul_left_comm k] using more s nv₂) (by rw [mul_left_comm (N.sys * M)]; exact ts.trans (by rw [ek]; linarith)) i
    (by linear_combination corank + m * N.unit * N.rank * r * (z3 + 9 * z0.le)) (Z ^ m) ((𝒞.rank z).pow m)
  grw [mul_assoc N'.sys, mul_left_comm k, ← ek, ← wide, gap, ek] at key
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < k * N'.rank * y * r)
  linear_combination key + k * N'.rank * y * r * N.rank * q ^ m * m * N.unit * (z1 + η1 / 5 + (234 / 5 + 5 * η + 10 * ζ) * z0.le)

end RankTwoForms.Heights.Gauss.Curve
