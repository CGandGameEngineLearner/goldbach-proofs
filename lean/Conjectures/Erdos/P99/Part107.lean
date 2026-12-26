import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part085
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part095
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part103
import Conjectures.Erdos.P99.Part104
import Conjectures.Erdos.P99.Part105
import Conjectures.Erdos.P99.Part106

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Zigzag.Reduce
open scoped EuclideanGeometry Topology
open Real Filter
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
variable {S : Para}
theorem isWindow_near {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {φ ℓ h η t τ : ℝ} (H : IsWindow Y 𝒯 φ ℓ h η t) (hη : 0 ≤ η) (hh : 0 ≤ h) (hℓ : 0 < ℓ)
    (hτ : |τ - t| ≤ η / ℓ) : IsWindow Y 𝒯 φ ℓ h (2 * η) τ := by
  have h1 : 2 * η / ℓ = η / ℓ + η / ℓ := by ring
  have h2 : 0 ≤ η / ℓ := by positivity
  have h3 : η * h * ℓ ^ 2 ≤ 2 * η * h * ℓ ^ 2 := by
    have : 0 ≤ η * h * ℓ ^ 2 := by positivity
    linarith
  refine ⟨H.sep, H.del, H.clean, ?_, ?_⟩
  · obtain ⟨θ, o, h4, h5⟩ := H.up
    exact ⟨θ, o, by linarith, h5.mono subset_rfl (by linarith) h3⟩
  · obtain ⟨θ, o, h4, h5⟩ := H.low
    refine ⟨θ, o, ?_, h5.mono subset_rfl (by linarith) h3⟩
    have h6 := tiltDist_triangle θ t τ
    have h7 := tiltDist_le_abs t τ
    rw [abs_sub_comm] at h7
    linarith
def TwoWindows (M C τ₀ η L₀ r : ℝ) : Prop :=
  ∀ (τ h : ℝ) (Y Y' : Finset R2d) (𝒯 𝒯' : Finset (Finset R2d)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η
def Core (S : Para) (M K W : ℝ) : Prop :=
  ∀ᶠ n in (S.𝒰 : Filter ℕ), ∀ α α' c c' lam lam' : ℝ, S.Win n α c → S.Win n α' c' → 0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M →
    lam • e (α + π / 2) + lam' • e (α' + π / 2) = e (π / 2) → W ≤ lam * c + lam' * c' + K
theorem at_index {τ₀ η₁ L₀ r M C W : ℝ} (hr : 0 < r) (hS : S.Ok τ₀ η₁ L₀ (r / 2)) (hz : TwoWindows M C τ₀ (2 * S.η) L₀ r) (hW : S.Floor W) :
    Core S M (C * √(2 * S.η)) W := by
  have hη := hS.η_pos
  filter_upwards [hW, hS.tilt, hS.H_top.eventually_ge_atTop (max 1 (2 * S.B / r))] with n ⟨τ, h1, h2⟩ h3 h4
  have hH1 : 1 ≤ S.H n := (le_max_left _ _).trans h4
  have hH : 0 < S.H n := by linarith
  have h5 : S.B / S.H n ≤ r / 2 := by
    have h6 := (le_max_right _ _).trans h4
    rw [div_le_iff₀ hr] at h6
    rw [div_le_iff₀ hH]
    linarith
  have h7 : |τ - τ₀| ≤ r := by
    have h8 := abs_sub_le τ (S.t n) τ₀
    linarith
  have key : ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ * (1 + S.B) ≤ S.η * S.H n → |τ - S.t n| ≤ S.η / ℓ := by
    intro ℓ hℓ h9
    refine h1.trans ?_
    rw [div_le_div_iff₀ hH (by linarith)]
    nlinarith
  rintro α α' c c' lam lam' ⟨Y, 𝒯, ℓ, a1, a2, a3, a4, a5⟩ ⟨Y', 𝒯', ℓ', b1, b2, b3, b4, b5⟩ hl hl' hM hs
  have hℓ : 0 < ℓ := by linarith
  have hℓ' : 0 < ℓ' := by linarith
  have h10 := hz τ S.h Y Y' 𝒯 𝒯' α α' ℓ ℓ' lam lam' h7 hS.h_pos (by linarith [hS.h_le]) a1 b1 (hS.L_ge.trans a2) (hS.L_ge.trans b2)
    (isWindow_near a4 hη.le hS.h_pos.le hℓ (key ℓ a1 a3)) (isWindow_near b4 hη.le hS.h_pos.le hℓ' (key ℓ' b1 b3)) hl hl' hM hs
  have h11 : windowEx 𝒯 α ℓ S.h / ℓ ≤ c := (div_le_iff₀ hℓ).2 a5
  have h12 : windowEx 𝒯' α' ℓ' S.h / ℓ' ≤ c' := (div_le_iff₀ hℓ').2 b5
  have h13 := mul_le_mul_of_nonneg_left h11 hl
  have h14 := mul_le_mul_of_nonneg_left h12 hl'
  linarith
theorem abs_coord_le (v w : R2d) : |v 0 - w 0| ≤ dist v w ∧ |v 1 - w 1| ≤ dist v w := by
  have h := dist_sq_eq v w
  constructor <;> refine abs_le_of_sq_le_sq ?_ dist_nonneg
  · nlinarith [sq_nonneg (v 1 - w 1)]
  · nlinarith [sq_nonneg (v 0 - w 0)]
theorem one_term {K W c₁ c₂ : ℝ} (hcore : Core S 3 K W) (h1 : S.Supplied (e (π / 2)) c₁) (h2 : S.Supplied (e (π / 2 + π / 3)) c₂)
    (h3 : S.Supplied (e (π / 2 - π / 3)) c₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) : W ≤ c₁ + K := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 10) (δ / (10 * (c₁ + c₂ + 1))) := ⟨_, rfl⟩
  have hD : 0 < 10 * (c₁ + c₂ + 1) := by positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := hε ▸ min_le_left _ _
  have hε2 : ε * (10 * (c₁ + c₂ + 1)) ≤ δ := (le_div_iff₀ hD).1 (hε ▸ min_le_right _ _)
  obtain ⟨n, hn, ⟨α, a1, a2⟩, ⟨β, b1, b2⟩, γ, g1, g2⟩ :=
    (Filter.Eventually.and hcore ((h1 ε hε0).and ((h2 ε hε0).and (h3 ε hε0)))).exists
  have s3 : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨a3, a4⟩ := abs_coord_le (e (α + π / 2)) (e (π / 2))
  obtain ⟨b3, b4⟩ := abs_coord_le (e (β + π / 2)) (e (π / 2 + π / 3))
  obtain ⟨g3, g4⟩ := abs_coord_le (e (γ + π / 2)) (e (π / 2 - π / 3))
  have k1 : e (π / 2) 0 = 0 := by simp
  have k2 : e (π / 2) 1 = 1 := by simp
  have k3 : e (π / 2 + π / 3) 0 = -(√3 / 2) := by
    rw [e_zero_coord, add_comm, Real.cos_add_pi_div_two, Real.sin_pi_div_three]
  have k4 : e (π / 2 + π / 3) 1 = 1 / 2 := by
    rw [e_one_coord, add_comm, Real.sin_add_pi_div_two, Real.cos_pi_div_three]
  have k5 : e (π / 2 - π / 3) 0 = √3 / 2 := by
    rw [e_zero_coord, Real.cos_pi_div_two_sub, Real.sin_pi_div_three]
  have k6 : e (π / 2 - π / 3) 1 = 1 / 2 := by
    rw [e_one_coord, Real.sin_pi_div_two_sub, Real.cos_pi_div_three]
  rw [k1] at a3
  rw [k2] at a4
  rw [k3] at b3
  rw [k4] at b4
  rw [k5] at g3
  rw [k6] at g4
  obtain ⟨a5, a6⟩ := abs_le.1 (a3.trans a1)
  obtain ⟨a7, a8⟩ := abs_le.1 (a4.trans a1)
  obtain ⟨b5, b6⟩ := abs_le.1 (b3.trans b1)
  obtain ⟨b7, b8⟩ := abs_le.1 (b4.trans b1)
  obtain ⟨g5, g6⟩ := abs_le.1 (g3.trans g1)
  obtain ⟨g7, g8⟩ := abs_le.1 (g4.trans g1)
  have fin : ∀ (α' l₁ l₂ : ℝ), S.Win n α' (c₂ + ε) → 0 ≤ l₁ → 0 ≤ l₂ → l₁ ≤ 1 + 2 * ε → l₂ ≤ 4 * ε →
      l₁ • e (α + π / 2) + l₂ • e (α' + π / 2) = e (π / 2) → W ≤ c₁ + K + δ := by
    intro α' l₁ l₂ hw q1 q2 q3 q4 q5
    have q6 := hn α α' (c₁ + ε) (c₂ + ε) l₁ l₂ a2 hw q1 q2 (by linarith) q5
    have q7 : l₁ * (c₁ + ε) ≤ (1 + 2 * ε) * (c₁ + ε) := mul_le_mul_of_nonneg_right q3 (by linarith)
    have q8 : l₂ * (c₂ + ε) ≤ 4 * ε * (c₂ + ε) := mul_le_mul_of_nonneg_right q4 (by linarith)
    have q9 : ε * ε ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left hε1 hε0.le
    have q10 : 0 ≤ ε * c₁ := mul_nonneg hε0.le hc₁
    have q11 : 0 ≤ ε * c₂ := mul_nonneg hε0.le hc₂
    have q12 : (1 + 2 * ε) * (c₁ + ε) = c₁ + ε + 2 * (ε * c₁) + 2 * (ε * ε) := by ring
    have q13 : 4 * ε * (c₂ + ε) = 4 * (ε * c₂) + 4 * (ε * ε) := by ring
    have q14 : ε * (10 * (c₁ + c₂ + 1)) = 10 * (ε * c₁) + 10 * (ε * c₂) + 10 * ε := by ring
    rw [q12] at q7
    rw [q13] at q8
    rw [q14] at hε2
    linarith
  rcases le_total 0 (e (α + π / 2) 0) with hx | hx
  · obtain ⟨l₁, l₂, q1, q2, q3, q4, q5, q6⟩ := one_plane (A := e (α + π / 2) 0) (c := e (α + π / 2) 1) (p := e (β + π / 2) 0) (q := e (β + π / 2) 1)
      hε0 hε1 hx (by linarith) (by linarith) (by linarith) (by linarith)
    refine fin β l₁ l₂ b2 q1 q2 q3 q4 (ext2 ?_ ?_)
    · rw [k1]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q5
    · rw [k2]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q6
  · obtain ⟨l₁, l₂, q1, q2, q3, q4, q5, q6⟩ := one_plane (A := -e (α + π / 2) 0) (c := e (α + π / 2) 1) (p := -e (γ + π / 2) 0) (q := e (γ + π / 2) 1)
      hε0 hε1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine fin γ l₁ l₂ g2 q1 q2 q3 q4 (ext2 ?_ ?_)
    · rw [k1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · rw [k2]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using q6
theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → R2d} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => cross (f x) (g x) := by
  unfold cross
  fun_prop
set_option maxHeartbeats 800000 in
theorem two_term {M K W c₁ c₂ a b : ℝ} {ν₁ ν₂ : R2d} (hcore : Core S M K W) (h1 : S.Supplied ν₁ c₁) (h2 : S.Supplied ν₂ c₂) (ha : 0 < a) (hb : 0 < b)
    (hM : a + b < M) (hD : cross ν₁ ν₂ ≠ 0) (hs : a • ν₁ + b • ν₂ = e (π / 2)) : W ≤ a * c₁ + b * c₂ + K := by
  set u₀ : R2d := e (π / 2) with hu₀
  clear_value u₀
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let D : (R2d × R2d) × ℝ → ℝ := fun x => cross x.1.1 x.1.2
  let A : (R2d × R2d) × ℝ → ℝ := fun x => cross u₀ x.1.2 / D x
  let B : (R2d × R2d) × ℝ → ℝ := fun x => cross x.1.1 u₀ / D x
  let x₀ : (R2d × R2d) × ℝ := ((ν₁, ν₂), 0)
  have c1 : Continuous fun x : (R2d × R2d) × ℝ => x.1.1 := continuous_fst.comp continuous_fst
  have c2 : Continuous fun x : (R2d × R2d) × ℝ => x.1.2 := continuous_snd.comp continuous_fst
  have cD : ContinuousAt D x₀ := (continuous_cross c1 c2).continuousAt
  have cA : ContinuousAt A x₀ := ContinuousAt.div (continuous_cross continuous_const c2).continuousAt cD hD
  have cB : ContinuousAt B x₀ := ContinuousAt.div (continuous_cross c1 continuous_const).continuousAt cD hD
  have eA : A x₀ = a := by
    show cross u₀ ν₂ / cross ν₁ ν₂ = a
    rw [← hs, cross_add_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, add_zero, mul_div_assoc, div_self hD, mul_one]
  have eB : B x₀ = b := by
    show cross ν₁ u₀ / cross ν₁ ν₂ = b
    rw [← hs, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add, mul_div_assoc, div_self hD, mul_one]
  have cF : ContinuousAt (fun x => A x * (c₁ + x.2) + B x * (c₂ + x.2)) x₀ :=
    (cA.mul (continuous_const.add continuous_snd).continuousAt).add (cB.mul (continuous_const.add continuous_snd).continuousAt)
  have eF : A x₀ * (c₁ + x₀.2) + B x₀ * (c₂ + x₀.2) = a * c₁ + b * c₂ := by
    rw [eA, eB]
    show a * (c₁ + 0) + b * (c₂ + 0) = _
    rw [add_zero, add_zero]
  have v1 : ∀ᶠ x in 𝓝 x₀, D x ≠ 0 := cD.eventually_ne hD
  have v2 : ∀ᶠ x in 𝓝 x₀, 0 < A x := cA.eventually_const_lt (by rw [eA]; exact ha)
  have v3 : ∀ᶠ x in 𝓝 x₀, 0 < B x := cB.eventually_const_lt (by rw [eB]; exact hb)
  have v4 : ∀ᶠ x in 𝓝 x₀, A x + B x < M := (cA.add cB).eventually_lt_const (by show A x₀ + B x₀ < M; rw [eA, eB]; exact hM)
  have v5 : ∀ᶠ x in 𝓝 x₀, A x * (c₁ + x.2) + B x * (c₂ + x.2) < a * c₁ + b * c₂ + δ := cF.eventually_lt_const (lt_of_eq_of_lt eF (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (v1.and (v2.and (v3.and (v4.and v5))))
  obtain ⟨n, hn, ⟨α, a1, a2⟩, β, b1, b2⟩ :=
    (Filter.Eventually.and hcore ((h1 (ρ / 2) (by linarith)).and (h2 (ρ / 2) (by linarith)))).exists
  have hx : dist (((e (α + π / 2), e (β + π / 2)), ρ / 2) : (R2d × R2d) × ℝ) x₀ < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt (max_lt (by show dist (e (α + π / 2)) ν₁ < ρ; linarith) (by show dist (e (β + π / 2)) ν₂ < ρ; linarith)) ?_
    show dist (ρ / 2) 0 < ρ
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨w1, w2, w3, w4, w5⟩ := hball hx
  obtain ⟨x, hx'⟩ : ∃ x : (R2d × R2d) × ℝ, x = ((e (α + π / 2), e (β + π / 2)), ρ / 2) := ⟨_, rfl⟩
  rw [← hx'] at w1 w2 w3 w4 w5
  have hsum : A x • e (α + π / 2) + B x • e (β + π / 2) = u₀ := by
    have h3 := cramer u₀ (e (α + π / 2)) (e (β + π / 2))
    have h4 : D x = cross (e (α + π / 2)) (e (β + π / 2)) := by rw [hx']
    have h5 : A x = cross u₀ (e (β + π / 2)) * (D x)⁻¹ := by rw [hx']; rfl
    have h6 : B x = cross (e (α + π / 2)) u₀ * (D x)⁻¹ := by rw [hx']; rfl
    rw [← h4] at h3
    rw [h5, h6, mul_comm _ (D x)⁻¹, mul_comm _ (D x)⁻¹, mul_smul, mul_smul, ← smul_add, ← h3, smul_smul, inv_mul_cancel₀ w1, one_smul]
  have h7 := hn α β (c₁ + ρ / 2) (c₂ + ρ / 2) (A x) (B x) a2 b2 w2.le w3.le w4.le (hu₀ ▸ hsum)
  have h8 : x.2 = ρ / 2 := by rw [hx']
  rw [h8] at w5
  linarith
end Rd
end
end Zigzag
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.Zigzag
open E99Hoop.Zigzag.Rd
variable {S : Para}
theorem E99Hoop.Zigzag.sawtoothWall_of {b : ℝ} (hb : 0 < b) (hz : ZigzagWall') (hp : PriceBounds b) : SawtoothWall := by
  obtain ⟨ηp, hηp, Cp, hp⟩ := hp
  obtain ⟨ηa, hηa, Ca, hza⟩ := hz 3
  obtain ⟨C', hC'⟩ : ∃ C', C' = |Cp| + 2 * |Ca| := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨ηb, hηb, Cb, hzb⟩ := hz (2 * C' / b + 1)
  refine ⟨min (min ηp 1) (min (ηa / 2) (ηb / 2)), by positivity, 2 * |Ca| + 2 * |Cb|, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  have e1 : η ≤ ηp := hη1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ 1 := hη1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ ηa / 2 := hη1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ ηb / 2 := hη1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Lp, rp, hrp, hp⟩ := hp τ₀ hτ₀ η hη e1
  obtain ⟨La, ra, hra, hza⟩ := hza τ₀ hτ₀ (2 * η) (by linarith) (by linarith)
  obtain ⟨Lb, rb, hrb, hzb⟩ := hzb τ₀ hτ₀ (2 * η) (by linarith) (by linarith)
  refine ⟨max Lp (max La Lb), min rp (min (ra / 2) (rb / 2)), by positivity, fun S hSη hS W m lam ν hW hlam hν hs => ?_⟩
  have hSp : S.Ok τ₀ ηp Lp rp := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) (min_le_left _ _)
  have hSa : S.Ok τ₀ ηp La (ra / 2) := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
  have hSb : S.Ok τ₀ ηp Lb (rb / 2) := Ok.mono hS ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  have hP := hp S hSη hSp
  have coreA : Core S 3 (Ca * √(2 * S.η)) W := at_index hra hSa (by rw [hSη]; exact hza) hW
  have coreB : Core S (2 * C' / b + 1) (Cb * √(2 * S.η)) W := at_index hrb hSb (by rw [hSη]; exact hzb) hW
  rw [hSη] at coreA coreB
  have hsq : √(2 * η) ≤ 2 * √η := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hη.le]
    linarith
  have hη0 : 0 ≤ √η := Real.sqrt_nonneg _
  have hη2 : √η ≤ 1 := Real.sqrt_le_one.2 e2
  have herr : ∀ C : ℝ, C * √(2 * η) ≤ 2 * |C| * √η := fun C => by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (2 * η))
    have h2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
    linarith
  have hpos : ∀ v : R2d, ‖v‖ = 1 → 0 < S.price v := fun v hv => by linarith [(hP v hv).2.1]
  have hle : ∀ v : R2d, ‖v‖ = 1 → S.Supplied v |Cp| := fun v hv => Supplied.mono (hP v hv).1 ((hP v hv).2.2.trans (le_abs_self _))
  have h1 : W ≤ S.price (e (π / 2)) + 2 * |Ca| * √η := by
    have h2 := one_term coreA (hP _ (norm_e _)).1 (hle _ (norm_e _)) (hle _ (norm_e _)) (hpos _ (norm_e _)).le (abs_nonneg _)
    linarith [herr Ca]
  have hWC : W ≤ C' := by
    have h2 := (hP _ (norm_e (π / 2))).2.2.trans (le_abs_self Cp)
    have h3 : 2 * |Ca| * √η ≤ 2 * |Ca| * 1 := mul_le_mul_of_nonneg_left hη2 (by positivity)
    rw [hC']
    linarith
  have g1 : 0 ≤ |Ca| * √η := by positivity
  have g2 : 0 ≤ |Cb| * √η := by positivity
  have g3 : (2 * |Ca| + 2 * |Cb|) * √η = 2 * (|Ca| * √η) + 2 * (|Cb| * √η) := by ring
  rw [g3]
  rcases two_terms (φ := fun i => S.price (ν i)) hlam (fun i => hpos _ (hν i)) hν hs with ⟨i, h2, h3⟩ | ⟨i, j, a, c, ha, hc, h2, h3, h4⟩
  · simp only [h2] at h3
    linarith
  · by_cases h5 : W ≤ ∑ i, lam i * S.price (ν i)
    · linarith
    · push Not at h5
      have h6 := mul_le_mul_of_nonneg_left (hP _ (hν i)).2.1 ha.le
      have h7 := mul_le_mul_of_nonneg_left (hP _ (hν j)).2.1 hc.le
      have h8 : a + c ≤ 2 * C' / b := by
        rw [le_div_iff₀ hb]
        linarith
      have h9 := two_term coreB (hP _ (hν i)).1 (hP _ (hν j)).1 ha hc (by linarith) h2 h3
      linarith [herr Cb]
end
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
variable {S : Para}
end Rd
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Zigzag.SupplyTurn
open scoped EuclideanGeometry
open Real Filter MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
open Classical in
def turnF (β : ℝ) (T : Finset R2d) : Finset R2d := T.image (rot β)
theorem rot_inj (β : ℝ) : Function.Injective (rot β) := (Exchange.rotLI β).injective
theorem coe_turnF (β : ℝ) (T : Finset R2d) : ((turnF β T : Finset R2d) : Set R2d) = rot β '' (T : Set R2d) := by
  classical
  unfold turnF
  exact Finset.coe_image
theorem mem_turnF {β : ℝ} {T : Finset R2d} {x : R2d} : x ∈ turnF β T ↔ ∃ t ∈ T, rot β t = x := by
  classical
  unfold turnF
  exact Finset.mem_image
theorem rot_mem_turnF {β : ℝ} {T : Finset R2d} {x : R2d} (h : x ∈ T) : rot β x ∈ turnF β T := mem_turnF.2 ⟨x, h, rfl⟩
theorem turnF_inj (β : ℝ) : Function.Injective (turnF β) := by
  classical
  exact Finset.image_injective (rot_inj β)
theorem card_turnF (β : ℝ) (T : Finset R2d) : (turnF β T).card = T.card := by
  classical
  exact Finset.card_image_of_injective _ (rot_inj β)
theorem hull_turnF (β : ℝ) (T : Finset R2d) : convexHull ℝ ((turnF β T : Finset R2d) : Set R2d) = rot β '' convexHull ℝ (T : Set R2d) := by
  rw [coe_turnF]
  exact ((Exchange.rotLI β).toLinearEquiv.toLinearMap.image_convexHull (T : Set R2d)).symm
theorem interior_turn (β : ℝ) (s : Set R2d) : interior (rot β '' s) = rot β '' interior s :=
  ((Exchange.rotLI β).toHomeomorph.image_interior s).symm
theorem volume_turn (β : ℝ) (s : Set R2d) : volume (rot β '' s) = volume s := by
  rw [Exchange.rot_image_eq]
  exact MeasurePreserving.measure_preimage_equiv (f := (Exchange.rotLI (-β)).toMeasurableEquiv) (Exchange.rotLI (-β)).measurePreserving s
theorem exF_turn (β : ℝ) (T : Finset R2d) : exF (turnF β T) = exF T := by
  rw [exF, exF, triVol, triVol, hull_turnF, volume_turn]
theorem centroid_turn (β : ℝ) (T : Finset R2d) : centroid (turnF β T) = rot β (centroid T) := by
  classical
  have h : ∑ t ∈ turnF β T, t = rot β (∑ t ∈ T, t) := by
    unfold turnF
    rw [Finset.sum_image fun x _ y _ h => rot_inj β h]
    exact (map_sum (Exchange.rotLI β) (fun t => t) T).symm
  rw [centroid, centroid, h, rot_smul]
theorem admissibleF_turn {β : ℝ} {T : Finset R2d} (h : AdmissibleF T) : AdmissibleF (turnF β T) := by
  obtain ⟨p, q, r, h1, h2⟩ := h
  refine ⟨rot β p, rot β q, rot β r, ?_, h2.map (rot β) (dist_rot β)⟩
  rw [coe_turnF, h1, Set.image_insert_eq, Set.image_pair]
theorem sep_turn {β : ℝ} {Y : Finset R2d} (h : Sep (Y : Set R2d)) : Sep ((turnF β Y : Finset R2d) : Set R2d) := by
  rw [coe_turnF]
  exact h.image (dist_rot β)
open Classical in
def turnT (β : ℝ) (𝒯 : Finset (Finset R2d)) : Finset (Finset R2d) := 𝒯.image (turnF β)
theorem mem_turnT {β : ℝ} {𝒯 : Finset (Finset R2d)} {T : Finset R2d} : T ∈ turnT β 𝒯 ↔ ∃ S ∈ 𝒯, turnF β S = T := by
  classical
  unfold turnT
  exact Finset.mem_image
theorem iUnion_turnT (β : ℝ) (𝒯 : Finset (Finset R2d)) :
    ⋃ T ∈ turnT β 𝒯, convexHull ℝ (T : Set R2d) = rot β '' ⋃ T ∈ 𝒯, convexHull ℝ (T : Set R2d) := by
  ext z
  simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨T, hT, hz⟩
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    rw [hull_turnF] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
  · rintro ⟨x, ⟨S, hS, hx⟩, rfl⟩
    refine ⟨_, mem_turnT.2 ⟨S, hS, rfl⟩, ?_⟩
    rw [hull_turnF]
    exact ⟨x, hx, rfl⟩
theorem isDelaunay_turn {β : ℝ} {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) : IsDelaunay (turnF β Y) (turnT β 𝒯) where
  triple := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨h1, h2, h3⟩ := h.triple S hS
    refine ⟨fun x hx => ?_, by rw [card_turnF, h2], ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_turnF.1 hx
      exact rot_mem_turnF (h1 ht)
    · rw [hull_turnF, interior_turn]
      exact h3.image _
  cover := by rw [iUnion_turnT, h.cover, hull_turnF]
  disj := by
    intro S hS T hT hne
    obtain ⟨S', hS', rfl⟩ := mem_turnT.1 hS
    obtain ⟨T', hT', rfl⟩ := mem_turnT.1 hT
    rw [hull_turnF, hull_turnF, interior_turn, interior_turn]
    exact (Set.disjoint_image_iff (rot_inj β)).2 (h.disj S' hS' T' hT' fun h1 => hne (by rw [h1]))
  empty := by
    intro T hT c r hc y hy
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨z, hz, rfl⟩ := mem_turnF.1 hy
    have h1 : ∀ x, dist (rot β x) c = dist x (rot (-β) c) := fun x => by
      conv_lhs => rw [← Exchange.rot_rot_neg β c, dist_rot]
    rw [h1]
    exact h.empty S hS _ r (fun t ht => by rw [← h1]; exact hc _ (rot_mem_turnF ht)) z hz
theorem inner_rot (β : ℝ) (v w : R2d) : (inner ℝ (rot β v) (rot β w) : ℝ) = inner ℝ v w := (Exchange.rotLI β).inner_map_map v w
theorem mem_slab_turn {β φ l a c : ℝ} {z : R2d} : rot β z ∈ slab 0 (φ + β) l a c ↔ z ∈ slab 0 φ l a c := by
  have h1 : pos 0 (φ + β) (rot β z) = pos 0 φ z := by
    rw [pos, pos, sub_zero, sub_zero, ← rot_e, inner_rot]
  have h2 : lvl 0 (φ + β) (rot β z) = lvl 0 φ z := by
    rw [lvl, lvl, sub_zero, sub_zero, add_right_comm, ← rot_e, inner_rot]
  rw [mem_slab, mem_slab, h1, h2]
theorem exIn_turn {β φ l a c : ℝ} (𝒯 : Finset (Finset R2d)) : exIn (turnT β 𝒯) (slab 0 (φ + β) l a c) = exIn 𝒯 (slab 0 φ l a c) := by
  classical
  unfold exIn
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold turnT
  rw [Finset.sum_image fun x _ y _ h => turnF_inj β h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [centroid_turn, exF_turn, if_congr mem_slab_turn rfl rfl]
theorem cleanOn_turn {β φ l a c : ℝ} {𝒯 : Finset (Finset R2d)} (h : CleanOn 𝒯 (slab 0 φ l a c)) : CleanOn (turnT β 𝒯) (slab 0 (φ + β) l a c) := by
  constructor
  · intro T hT hne
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨z, hz, hz1⟩ := hne
    rw [hull, hull_turnF] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact admissibleF_turn (h.1 S hS ⟨x, hx, mem_slab_turn.1 hz1⟩)
  · intro z hz
    rw [← Exchange.rot_rot_neg β z] at hz ⊢
    have h1 := h.2 (mem_slab_turn.1 hz)
    have h2 := iUnion_turnT β 𝒯
    unfold hull
    rw [h2]
    exact ⟨_, h1, rfl⟩
theorem fits_turn {β φ l a c θ σ m : ℝ} {o : R2d} {Y : Finset R2d} (h : Fits (unitLattice θ o) Y (slab 0 φ l a c) σ m) :
    Fits (unitLattice (θ + β) (rot β o)) (turnF β Y : Finset R2d) (slab 0 (φ + β) l a c) σ m := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨turnF β B, turnF β B', by rwa [card_turnF], by rwa [card_turnF], ?_, ?_⟩
  · rintro y ⟨hy, hy1⟩ hB
    obtain ⟨z, hz, rfl⟩ := mem_turnF.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, hd⟩ := h3 z ⟨hz, mem_slab_turn.1 hy1⟩ fun h5 => hB (rot_mem_turnF h5)
    exact ⟨rot β x, rot_mem_unitLattice β hx, by rwa [dist_rot]⟩
  · rintro x ⟨hx, hx1⟩ hB
    have h5 : rot (-β) x ∈ unitLattice θ o := by
      have h6 := rot_mem_unitLattice (-β) hx
      rwa [add_neg_cancel_right, Exchange.rot_neg_rot] at h6
    rw [← Exchange.rot_rot_neg β x] at hx1 hB ⊢
    obtain ⟨y, hy, hd⟩ := h4 _ ⟨h5, mem_slab_turn.1 hx1⟩ fun h6 => hB (rot_mem_turnF h6)
    exact ⟨rot β y, rot_mem_turnF hy, by rwa [dist_rot]⟩
theorem isWindow_turn {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {φ ℓ h η τ : ℝ} (k : ℤ) (H : IsWindow Y 𝒯 φ ℓ h η τ) :
    IsWindow (turnF (k * (π / 3)) Y) (turnT (k * (π / 3)) 𝒯) (φ + k * (π / 3)) ℓ h η τ where
  sep := sep_turn H.sep
  del := isDelaunay_turn H.del
  clean := cleanOn_turn H.clean
  up := by
    obtain ⟨θ, o, h1, h2⟩ := H.up
    exact ⟨_, _, by rwa [tiltDist_add_int], fits_turn h2⟩
  low := by
    obtain ⟨θ, o, h1, h2⟩ := H.low
    exact ⟨_, _, by rwa [tiltDist_add_int], fits_turn h2⟩
variable {S : Para} {ν : R2d}
theorem win_turn {n : ℕ} {α c : ℝ} (k : ℤ) (h : S.Win n α c) : S.Win n (α + k * (π / 3)) c := by
  obtain ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, ℓ, h1, h2, h3, isWindow_turn k h4, ?_⟩
  rw [windowEx, exIn_turn]
  exact h5
theorem supplied_turn {c : ℝ} (k : ℤ) (h : S.Supplied ν c) : S.Supplied (rot (k * (π / 3)) ν) c := by
  intro ε hε
  filter_upwards [h ε hε] with n ⟨α, h1, h2⟩
  refine ⟨_, ?_, win_turn k h2⟩
  rwa [add_right_comm, ← rot_e, dist_rot]
theorem price_turn_int (S : Para) (k : ℤ) (ν : R2d) : S.price (rot (k * (π / 3)) ν) = S.price ν := by
  unfold Para.price
  congr 1
  ext c
  refine ⟨fun h => ?_, fun h => supplied_turn k h⟩
  have h1 := supplied_turn (-k) (show S.Supplied _ c from h)
  rw [Int.cast_neg, neg_mul, Exchange.rot_neg_rot] at h1
  exact h1
theorem price_turn (S : Para) (ν : R2d) : S.price (rot (π / 3) ν) = S.price ν := by
  have h := price_turn_int S 1 ν
  rwa [Int.cast_one, one_mul] at h
end Rd
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Block.RimOther
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
open Price Ro
theorem rimOther_of {b : ℝ} (h : RimWindowPrice b) : RimOther b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := h
  intro S ι θ B j x D hι hj hx hD
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hfar := (B.along j).resolve_left hj
  obtain ⟨hx0, hx1, _, _⟩ := hx.mem
  refine density_ge (g := fun r => B.μ.real (Metric.closedBall x r)) (k := 3) (K := 3 * |C|) (by norm_num) hD fun h hh hh8 => ?_
  have hσ0 : 0 < min σ₀ h := lt_min hσ₀ hh
  obtain ⟨ϑ, hϑ, hc⟩ := Box.collarFits (3 / 5) (-(3 * h)) (-(h / 2)) (h / 2 / 2) (by norm_num) (by linarith) (by positivity) (min σ₀ h) hσ0 (h ^ 2) (by positivity)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min 1 (min (pos 0 S.φ x / 2) ((S.lam - pos 0 S.φ x) / 2)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min one_pos (lt_min (half_pos hx0) (half_pos (sub_pos.2 hx1)))))
  filter_upwards [Ro.ball_sub hx, Ro.collar_small (l := 3 / 5) (a := h / 2) (c := 3 * h) hx (by norm_num) (by positivity) (by linarith) hϑ, s3,
    self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d, hfit, hd⟩ := hc B.lim B.K x S.φ ρ hρ s2.1 s2.2.1
  have hhρ : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hs : (1 / 2 + 3 * h) * ρ ≤ ρ := by linarith
  refine rim_scale hW hx0 hx1 hx.rim hR hfar (hd j s2.2.2) hh hh8 hσ0.le (min_le_left _ _) (min_le_right _ _) hρ (s3.le.trans (min_le_left _ _))
    (s3.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (s3.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hfit fun η hη => ?_
  refine (Ro.exIn_lt B (y := x) (s := (1 / 2 + 3 * h) * ρ) (by positivity) hη ((Metric.closedBall_subset_closedBall hs).trans s1) ?_).mono fun n hn => hn.le
  filter_upwards [hR.eventually_gt_atTop 0] with n hn z hz
  have h1 : 0 < h * (S.R n * ρ) := by positivity
  exact mem_ball_of_slab hz (k := 3 * h * (S.R n * ρ)) le_rfl (by linarith) (le_of_eq (by ring))
theorem rimOther {b : ℝ} (hw : ExistsWave b) : RimOther b := rimOther_of (rimWindowPrice hw)
end
end E99Hoop.Block
end

section -- E99Hoop.Block.ExistsPre
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ex
variable (S : Runs)
def sc (n : ℕ) (z : R2d) : R2d := (S.R n)⁻¹ • (z - S.o n)
theorem R_pos (n : ℕ) : 0 < S.R n := Real.sqrt_pos.2 (by linarith [(S.H n).D_ge])
theorem R_top : Tendsto S.R atTop atTop := Real.tendsto_sqrt_atTop.comp S.top
theorem pos_sc (n : ℕ) (z : R2d) : pos (S.o n) S.φ z = S.R n * pos 0 S.φ (sc S n z) := by
  have h := Price.pos_scale (R_pos S n).ne' (S.o n) 0 z S.φ
  rwa [smul_zero, add_zero] at h
theorem lvl_sc (n : ℕ) (z : R2d) : lvl (S.o n) S.φ z = S.R n * lvl 0 S.φ (sc S n z) := by
  have h := Price.lvl_scale (R_pos S n).ne' (S.o n) 0 z S.φ
  rwa [smul_zero, add_zero] at h
theorem continuous_pos (φ : ℝ) : Continuous fun z : R2d => pos 0 φ z := by
  unfold pos
  fun_prop
theorem continuous_lvl (φ : ℝ) : Continuous fun z : R2d => lvl 0 φ z := by
  unfold lvl
  fun_prop
theorem norm_le (φ : ℝ) (z : R2d) : ‖z‖ ≤ |pos 0 φ z| + |lvl 0 φ z| := by
  have h := Price.dist_le_pos_lvl 0 φ z 0
  rwa [Price.pos_self, Price.lvl_self, sub_zero, sub_zero, dist_zero_right] at h
def box (φ a b c d : ℝ) : Set R2d := {z | a < pos 0 φ z ∧ pos 0 φ z < b ∧ c < lvl 0 φ z ∧ lvl 0 φ z < d}
theorem isOpen_box (φ a b c d : ℝ) : IsOpen (box φ a b c d) :=
  (isOpen_lt continuous_const (continuous_pos φ)).inter ((isOpen_lt (continuous_pos φ) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_lvl φ)).inter (isOpen_lt (continuous_lvl φ) continuous_const)))
theorem gap {φ a b c d : ℝ} {K : Set R2d} (hK : IsCompact K) (h : K ⊆ box φ a b c d) :
    ∃ δ > 0, ∀ w ∈ K, a + δ ≤ pos 0 φ w ∧ pos 0 φ w ≤ b - δ ∧ c + δ ≤ lvl 0 φ w ∧ lvl 0 φ w ≤ d - δ := by
  have h1 := continuous_pos φ
  have h2 := continuous_lvl φ
  obtain ⟨δ, hδ, h3⟩ := hK.exists_forall_le' (f := fun w => min (min (pos 0 φ w - a) (b - pos 0 φ w)) (min (lvl 0 φ w - c) (d - lvl 0 φ w))) (a := 0)
    (by fun_prop) fun w hw => by
      obtain ⟨h4, h5, h6, h7⟩ := h hw
      exact lt_min (lt_min (sub_pos.2 h4) (sub_pos.2 h5)) (lt_min (sub_pos.2 h6) (sub_pos.2 h7))
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h4 := h3 w hw
  simp only [le_min_iff] at h4
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem G'_eq (ι : ℝ) : S.G' ι = box S.φ 0 S.lam (-(3 * ι * S.lam)) 1 := rfl
theorem G_eq (ι : ℝ) : S.G ι = box S.φ 0 S.lam (-(3 * ι * S.lam)) 0 := by
  ext z
  simp only [Runs.G, Runs.G', Runs.ν, Dens.halfPlane, box, Set.mem_inter_iff, Set.mem_ofPred_eq]
  change lvl 0 S.φ z < 0 ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨h2, h3, h4, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h4, h1, h2, h3, h4.trans one_pos⟩
theorem strip_eq (ι : ℝ) : S.strip ι = box S.φ 0 S.lam (-(2 * ι * S.lam)) (-(ι * S.lam)) := rfl
theorem isOpen_G (ι : ℝ) : IsOpen (S.G ι) := by
  rw [G_eq]
  exact isOpen_box _ _ _ _ _
theorem isOpen_strip (ι : ℝ) : IsOpen (S.strip ι) := by
  rw [strip_eq]
  exact isOpen_box _ _ _ _ _
theorem G_sub (ι : ℝ) : S.G ι ⊆ S.G' ι := Set.inter_subset_right
theorem strip_sub {ι : ℝ} (hι : 0 < ι) : S.strip ι ⊆ S.G ι := by
  rw [G_eq, strip_eq]
  rintro z ⟨h1, h2, h3, h4⟩
  have h5 := mul_pos hι S.lam_pos
  exact ⟨h1, h2, by linarith, by linarith⟩
theorem len_mul (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (k * S.lam - δ) * S.R n ≤ k * S.N n ∧ k * S.N n ≤ (k * S.lam + δ) * S.R n := by
  have h := S.len.const_mul k
  filter_upwards [h.eventually_const_lt (show k * S.lam - δ < k * S.lam by linarith), h.eventually_lt_const (show k * S.lam < k * S.lam + δ by linarith)] with n h1 h2
  have hR := R_pos S n
  have h3 : k * ((S.N n : ℝ) / √(S.H n).D) = k * S.N n / S.R n := (mul_div_assoc _ _ _).symm
  rw [h3] at h1 h2
  exact ⟨((lt_div_iff₀ hR).1 h1).le, ((div_lt_iff₀ hR).1 h2).le⟩
theorem near_hull (h1 : HullLocal) {ι : ℝ} (hι : 0 < ι) {K : Set R2d} (hK : IsCompact K) (h : K ⊆ S.G ι) :
    ∀ᶠ n in atTop, ∀ z, sc S n z ∈ K → z ∈ hull (S.A n) := by
  rw [G_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have hl := S.lam_pos
  have h0 := mul_pos hι hl
  filter_upwards [h1 S (S.lam + 3 * ι * S.lam) δ (by nlinarith) hδ] with n hn z hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  refine (hn z ?_).1 ?_ ?_
  · rw [pos_sc, abs_mul, abs_of_pos hR, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hR.le
  · rw [lvl_sc, mul_comm (S.R n), ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  · rw [lvl_sc, mul_comm (S.R n), ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
theorem near_band (h2 : Column) {ι : ℝ} (hι : 0 < ι) {K : Set R2d} (hK : IsCompact K) (h : K ⊆ S.G' ι) :
    ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), sc S n z ∈ K → z ∈ (S.H n).band (S.a n) (S.N n) 0 (3 * ι * S.N n) := by
  rw [G'_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have h0 := mul_pos hι S.lam_pos
  filter_upwards [h2 S (3 * ι * S.lam) (δ / 2) (by linarith) (by linarith), len_mul S (3 * ι) (half_pos hδ)] with n hn hN z hzA hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  have p1 : δ / 2 * S.R n ≤ pos (S.o n) S.φ z := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p2 : pos (S.o n) S.φ z ≤ (S.lam - δ / 2) * S.R n := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p3 : (-(3 * ι * S.lam) + δ) * S.R n ≤ lvl (S.o n) S.φ z := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g3 hR.le
  have p4 := mul_pos hδ hR
  obtain ⟨q1, -, q3⟩ := hn z hzA p1 p2 (by linarith)
  refine ⟨hzA, q1, Metric.infDist_nonneg, ?_⟩
  have := (abs_le.1 q3).2
  linarith [hN.1]
theorem near_strip (h1 : HullLocal) (h2 : Column) {ι : ℝ} (hι : 0 < ι) {K : Set R2d} (hK : IsCompact K) (h : K ⊆ S.strip ι) :
    ∀ᶠ n in atTop, ∀ z, sc S n z ∈ K → z ∈ (S.H n).band (S.a n) (S.N n) (ι * S.N n) (2 * ι * S.N n) ∩ (S.H n).ends (S.a n) (S.N n) := by
  have h' := h.trans (strip_sub S hι)
  rw [strip_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have h0 := mul_pos hι S.lam_pos
  filter_upwards [near_hull S h1 hι hK h', h2 S (3 * ι * S.lam) (δ / 2) (by linarith) (by linarith), len_mul S ι (half_pos hδ),
    len_mul S (2 * ι) (half_pos hδ)] with n hA hn hN hN' z hz
  have hzA := hA z hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  have p1 : δ / 2 * S.R n ≤ pos (S.o n) S.φ z := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p2 : pos (S.o n) S.φ z ≤ (S.lam - δ / 2) * S.R n := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p3 : (-(2 * ι * S.lam) + δ) * S.R n ≤ lvl (S.o n) S.φ z := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g3 hR.le
  have p4 : lvl (S.o n) S.φ z ≤ (-(ι * S.lam) - δ) * S.R n := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g4 hR.le
  have p5 := mul_pos hδ hR
  have p6 := mul_pos h0 hR
  obtain ⟨q1, q2, q3⟩ := hn z hzA p1 p2 (by linarith)
  obtain ⟨q4, q5⟩ := abs_le.1 q3
  exact ⟨⟨hzA, q1, by linarith [hN.2], by linarith [hN'.1]⟩, q2⟩
def U (ι : ℝ) (n : ℕ) : Set R2d := {z | z ∈ (S.H n).band (S.a n) (S.N n) 0 (3 * ι * S.N n) ∧ ‖sc S n z‖ ≤ S.lam + 3 * ι * S.lam + 1}
def Pre (ι : ℝ) (μ : Measure R2d) : Prop :=
  ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (S.R n)⁻¹ * Box.exWith (S.tri n) (U S ι n) fun T => f (sc S n (centroid T))) atTop (𝓝 (∫ z, f z ∂μ))
theorem Pre.comp {S : Runs} {ι : ℝ} {μ : Measure R2d} (h : Pre S ι μ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Pre (S.comp hψ) ι μ :=
  fun f h1 h2 => (h f h1 h2).comp hψ.tendsto_atTop
theorem ex_nonneg {n : ℕ} {T : Finset R2d} (hT : T ∈ S.tri n) : 0 ≤ exF T := ((S.H n).adm T hT).exF_nonneg
theorem exIn_U_le (ι : ℝ) (n : ℕ) : exIn (S.tri n) (U S ι n) ≤ (S.H n).cost ι (S.a n) (S.N n) := by
  classical
  unfold Rim.RimData.cost exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ex_nonneg S (Finset.mem_filter.1 hT).1
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, h2.1⟩
theorem exists_pre {ι c : ℝ} (hι : 0 < ι) (hc : ∀ n, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (μ : Measure R2d), IsFiniteMeasure μ ∧ Pre (S.comp hψ) ι μ := by
  classical
  set M := S.lam + 3 * ι * S.lam + 1 with hM
  have hM0 : 0 < M := by
    have h1 := S.lam_pos
    have h2 := mul_pos hι h1
    linarith
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => (S.tri n).filter fun T => centroid T ∈ U S ι n)
    (fun n T => (S.R n)⁻¹ * exF T) (fun n T => M⁻¹ • sc S n (centroid T)) (K := c)
    (fun n T hT => mul_nonneg (inv_pos.2 (R_pos S n)).le (ex_nonneg S (Finset.mem_filter.1 hT).1))
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (R_pos S n), mul_comm]
      exact (exIn_U_le S ι n).trans (hc n))
    (Eventually.of_forall fun n T hT => by
      have h1 : ‖sc S n (centroid T)‖ ≤ M := (Finset.mem_filter.1 hT).2.2
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hM0).le, inv_mul_le_iff₀ hM0]
      linarith)
  have hcont : Continuous fun z : R2d => M • z := continuous_const_smul _
  refine ⟨ψ, hψ, ν.map fun z => M • z, inferInstance, fun f hf hfc => ?_⟩
  rw [integral_map hcont.aemeasurable hf.aestronglyMeasurable]
  refine (hlim (fun z => f (M • z)) (hf.comp hcont) (hfc.comp_smul hM0.ne')).congr fun n => ?_
  rw [Box.exWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [mul_assoc]
  rw [smul_inv_smul₀ hM0.ne']
  rfl
variable {S} {ι : ℝ} {μ : Measure R2d}
theorem centroid_mem {n : ℕ} {T : Finset R2d} (hT : T ∈ S.tri n) : centroid T ∈ hull (S.A n) := by
  have h := (S.H n).del.triple T hT
  exact convexHull_mono (Finset.coe_subset.2 h.1) (Price.centroid_mem_hull h.2.1)
theorem Pre.weak (h : Pre S ι μ) (h2 : Column) (hι : 0 < ι) (f : R2d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfG : tsupport f ⊆ S.G' ι) :
    Tendsto (fun n => (S.R n)⁻¹ * ∑ T ∈ S.tri n, exF T * f ((S.R n)⁻¹ • (centroid T - S.o n))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  refine (h f hf hfc).congr' ?_
  filter_upwards [near_band S h2 hι hfc hfG] with n hn
  congr 1
  rw [Box.exWith]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
  have h1 : sc S n (centroid T) ∉ tsupport f := fun hcon => by
    refine hT' (Finset.mem_filter.2 ⟨hT, hn _ (centroid_mem hT) hcon, ?_⟩)
    obtain ⟨g1, g2, g3, g4⟩ := hfG hcon
    have h3 := norm_le S.φ (sc S n (centroid T))
    have h4 := mul_pos hι S.lam_pos
    have h5 : |pos 0 S.φ (sc S n (centroid T))| ≤ S.lam := abs_le.2 ⟨by linarith, g2.le⟩
    have h6 : |lvl 0 S.φ (sc S n (centroid T))| ≤ 3 * ι * S.lam + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  change exF T * f (sc S n (centroid T)) = 0
  rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
theorem Pre.mass [IsFiniteMeasure μ] (h : Pre S ι μ) (c : ℝ) (hc : ∀ᶠ n in atTop, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) : μ.real Set.univ ≤ c := by
  classical
  have hc0 : 0 ≤ c := by
    obtain ⟨n, hn⟩ := hc.exists
    have h1 : 0 ≤ (S.H n).cost ι (S.a n) (S.N n) := by
      unfold Rim.RimData.cost exIn
      exact Finset.sum_nonneg fun T hT => ex_nonneg S (Finset.mem_filter.1 hT).1
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1.trans hn) (R_pos S n)
  refine ENNReal.toReal_le_of_le_ofReal hc0 (Box.Cl.measure_le_of_test isOpen_univ fun f hf hfc _ hf01 => ?_)
  refine le_of_tendsto (h f hf hfc) (hc.mono fun n hn => ?_)
  rw [inv_mul_le_iff₀ (R_pos S n), mul_comm]
  exact (Box.Cl.exWith_le (fun T => hf01 _) (fun T _ h1 _ => h1) fun T hT _ => ex_nonneg S hT).trans ((exIn_U_le S ι n).trans hn)
theorem Pre.lim (h : Pre S ι μ) (h1 : HullLocal) (h2 : Column) (hι : 0 < ι) : Box.Lim (S.G ι) S.R S.A S.o S.tri (μ.restrict (S.G ι)) where
  isOpen := isOpen_G S ι
  sep := fun n => (S.H n).hoop.sep
  del := fun n => (S.H n).del
  top := R_top S
  clean := fun y s _ hG => by
    filter_upwards [near_hull S h1 hι (isCompact_closedBall y s) hG] with n hn
    refine ⟨fun T hT _ => (S.H n).adm T hT, fun z hz => ?_⟩
    have h3 : z ∈ hull (S.A n) := hn z ((Box.mem_disk (R_pos S n)).1 hz)
    exact ((S.H n).del.cover).ge h3
  weak := fun f hf hfc hfG => by
    have h3 : ∫ x, f x ∂(μ.restrict (S.G ι)) = ∫ x, f x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun hcon => hx (hfG hcon)
    rw [h3]
    exact h.weak h2 hι f hf hfc (hfG.trans (G_sub S ι))
end Ex
end
end E99Hoop.Block
end

section -- E99Hoop.Box.BoxLimitMain
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Cl
theorem volume_band (y₁ y₂ : ℝ) : volume (band y₁ y₂) = ENNReal.ofReal (y₂ - y₁) := by
  have h1 := mp_coords.measure_preimage (isOpen_band y₁ y₂).measurableSet.nullMeasurableSet
  have h2 : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' band y₁ y₂ = Set.Ioo 0 1 ×ˢ Set.Ioo y₁ y₂ := by
    ext p
    simp [band, and_assoc]
  rw [← h1, h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp
theorem exists_class {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {μ : Measure R2d} (K : Classes G R Y o μ) (hR : Tendsto R atTop atTop) {t : ℕ → ℝ}
    (hdich : ∀ i, Limit.Near R (K.dir i) t ∨ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop) {y₁ y₂ v : ℝ} (hG : band y₁ y₂ ⊆ G)
    (hv : 0 ≤ v) (hvy : v < y₂ - y₁)
    (hfar : volume {z | z ∈ band y₁ y₂ ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal v) :
    ∃ P, Limit.Near R (K.dir P) t ∧ volume.real (band y₁ y₂ \ K.E P) ≤ v := by
  set S := {z | z ∈ band y₁ y₂ ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop}
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  obtain ⟨P, hP⟩ : ∃ P, Limit.Near R (K.dir P) t := by
    by_contra! hno
    have h1 : band y₁ y₂ ⊆ S ∪ (G \ ⋃ i, K.E i) := by
      intro z hz
      by_cases h : z ∈ ⋃ i, K.E i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact Or.inl ⟨hz, i, hi, (hdich i).resolve_left (hno i)⟩
      · exact Or.inr ⟨hG hz, h⟩
    have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
    rw [K.part.cover, add_zero, volume_band] at h2
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hv).1 (h2.trans hfar)) (not_le.2 hvy)
  refine ⟨P, hP, ENNReal.toReal_le_of_le_ofReal hv ?_⟩
  have h1 : band y₁ y₂ \ K.E P ⊆ S ∪ (G \ ⋃ i, K.E i) := by
    rintro z ⟨hz, hzP⟩
    by_cases h : z ∈ ⋃ i, K.E i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      refine Or.inl ⟨hz, i, hi, (hdich i).resolve_left fun hn => ?_⟩
      have hne : i ≠ P := fun hiP => hzP (hiP ▸ hi)
      exact (hn.trans hR0 hP.symm).not_tendsto (K.far i P hne)
    · exact Or.inr ⟨hG hz, h⟩
  have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
  rw [K.part.cover, add_zero] at h2
  exact h2.trans hfar
theorem tiltDist_thirty {x : ℝ} (hx : |x| ≤ 1 / 100) : 1 / 2 ≤ tiltDist 0 (π / 6 + x) := by
  have h1 : tiltDist (π / 6) 0 = π / 6 := by
    have h := AddCircle.norm_half_period_eq (π / 3)
    rw [abs_of_pos (by positivity)] at h
    rw [tiltDist, sub_zero, show π / 6 = π / 3 / 2 by ring, h]
  have h2 := tiltDist_triangle (π / 6) (π / 6 + x) 0
  have h3 := tiltDist_le_abs (π / 6) (π / 6 + x)
  rw [sub_add_cancel_left, abs_neg] at h3
  rw [h1, tiltDist_comm (π / 6 + x) 0] at h2
  linarith [Real.pi_gt_d2]
end Cl
theorem boxLimits : BoxLimits := by
  obtain ⟨σa, hσa, harea⟩ := Cl.area_far
  refine ⟨min σa (1 / 200), lt_min hσa (by norm_num), ?_⟩
  intro κ b M η η₂ hκ hκ1 hb hM _ hη0 hη₂ Y tri a ℓ H x hsep hdel hone htop hx hgood hex
  have hB : Cl.Boxes κ b M η η₂ Y tri a ℓ H x := ⟨hsep, hdel, hone, htop, hx, hgood, hex⟩
  obtain ⟨φ, hφ, Hb, μ, hμ, hpre⟩ := Cl.exists_pre hB
  have hHb := hpre.Hb_mem
  have hne : (rect Hb).Nonempty := by
    refine ⟨!₂[1 / 2, Hb / 2], ?_⟩
    have h1 : 0 < Hb := by linarith [hHb.1]
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < Hb / 2 ∧ Hb / 2 < Hb
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  obtain ⟨ψ, hψ, ⟨K₀⟩⟩ := classesExist hne hpre.lim
  have hpre₁ := hpre.comp hψ
  have hcount := K₀.countable
  obtain ⟨χ, hχ, -, hdich⟩ := Limit.exists_extraction ((ℓ ∘ φ) ∘ ψ)
    (Sum.elim K₀.dir (Sum.elim (fun _ : Unit => fun _ => 0) fun _ : Unit => fun n => π / 6 + ((x ∘ φ) ∘ ψ) n))
  have hp := hpre₁.comp hχ
  let K := Cl.classesComp K₀ hχ
  have hpos := hp.boxes.pos
  have hv : 200 * π * (η₂ * κ ^ 2) ≤ κ / 16 := by
    have h1 : η₂ ≤ 1 / 200 := hη₂.trans (min_le_right _ _)
    have h2 : η₂ * κ ^ 2 ≤ 1 / 200 * (κ * (1 / 100)) := by
      rw [sq]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hκ1 hκ.le) (by positivity) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 200 * π by positivity)
    have h4 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hκ.le
    linarith
  have hV : ∀ {y₁ y₂ : ℝ} {α β : ℕ → ℝ}, Tendsto (fun n => α n / (((ℓ ∘ φ) ∘ ψ) ∘ χ) n) atTop (𝓝 y₁) →
      Tendsto (fun n => β n / (((ℓ ∘ φ) ∘ ψ) ∘ χ) n) atTop (𝓝 y₂) → ∀ y s, Metric.closedBall y s ⊆ band y₁ y₂ → ∀ᶠ n in atTop,
        disk ((((ℓ ∘ φ) ∘ ψ) ∘ χ) n) ((((a ∘ φ) ∘ ψ) ∘ χ) n) y s ⊆ boxPart ((((a ∘ φ) ∘ ψ) ∘ χ) n) 0 ((((ℓ ∘ φ) ∘ ψ) ∘ χ) n) (α n) (β n) := by
    intro y₁ y₂ α β hα hβ y s hys
    filter_upwards [Cl.compact_band (isCompact_closedBall y s) hys hα hβ] with n hn z hz
    exact (Cl.mem_boxPart (hpos n)).2 (hn ((mem_disk (hpos n)).1 hz))
  obtain ⟨P, hP, haP⟩ := Cl.exists_class K hp.boxes.top (t := fun _ => 0) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inl ())))
    (y₁ := Hb - κ) (y₂ := Hb) (v := κ / 16) (fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2.1, hHb.1], hz.2.2.2⟩) (by positivity) (by linarith)
    ((harea K hp.boxes.top hp.boxes.sep (Cl.isOpen_band _ _) (hV hp.tendsto_top hp.height) (hη₂.trans (min_le_left _ _))
      fun n => (hp.boxes.good n).top).trans (ENNReal.ofReal_le_ofReal hv))
  obtain ⟨L, hL, haL⟩ := Cl.exists_class K hp.boxes.top (t := fun n => π / 6 + (((x ∘ φ) ∘ ψ) ∘ χ) n) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inr ())))
    (y₁ := 0) (y₂ := κ) (v := κ / 16) (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, hHb.1]⟩) (by positivity) (by linarith)
    ((harea K hp.boxes.top hp.boxes.sep (Cl.isOpen_band _ _) (hV (α := fun _ => 0) (by simp only [zero_div]; exact tendsto_const_nhds) hp.tendsto_low)
      (hη₂.trans (min_le_left _ _)) fun n => by
        obtain ⟨θ, oL, h1, h2⟩ := (hp.boxes.good n).bot
        rw [zero_add] at h1
        exact ⟨θ, oL, h1, h2⟩).trans (ENNReal.ofReal_le_ofReal hv))
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), Hb, μ, hμ, ⟨{
    lim := hp.lim
    K := K
    Hb_ge := hHb.1
    Hb_le := hHb.2
    height := hp.height
    weakBox := hp.weakBox
    mass := hp.mass hM
    supp := hp.supp
    P := P
    L := L
    ne := ?_
    dirP := hP
    dirL := hL
    areaP := haP
    areaL := haL
    massP := hp.massP hκ hb
    massL := hp.massL hκ hb }⟩⟩
  rintro rfl
  obtain ⟨C, hC⟩ := hP.symm.trans (hp.boxes.top.eventually_ge_atTop 0) hL
  obtain ⟨n, h1, h2⟩ := (hC.and (hp.boxes.top.eventually_gt_atTop (2 * |C|))).exists
  have h3 := mul_le_mul_of_nonneg_left (Cl.tiltDist_thirty (hp.boxes.xs n)) (hpos n).le
  have h4 := le_abs_self C
  linarith
end
end E99Hoop.Box
end

section -- E99Hoop.ShortRun.Block
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.ShortRun
noncomputable section
namespace Bk
open Box
variable {G : Set R2d} {S : ℕ → ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d}
theorem disk_subset {R : ℝ} (hR : 0 < R) {y : R2d} {s : ℝ} (h : Metric.closedBall y s ⊆ G) : disk R 0 y s ⊆ scaled R G := fun z hz => by
  have h1 := h ((mem_disk hR).1 hz)
  rwa [sub_zero] at h1
theorem exists_lim {B : ℝ} (hG : IsOpen G) (hb : Bornology.IsBounded G) (hsep : ∀ n, Sep (Y n : Set R2d)) (hdel : ∀ n, IsDelaunay (Y n) (tri n))
    (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T) (hS : ∀ n, 0 < S n) (htop : Tendsto S atTop atTop) (hhull : ∀ n, scaled (S n) G ⊆ hull (Y n))
    (hex : ∀ n, exIn (tri n) (scaled (S n) G) ≤ B * S n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure R2d, IsFiniteMeasure μ ∧ Lim G (S ∘ φ) (Y ∘ φ) (fun _ => 0) (tri ∘ φ) μ := by
  classical
  obtain ⟨M₀, hM₀⟩ := hb.subset_closedBall (0 : R2d)
  obtain ⟨M, hM, hGM⟩ : ∃ M : ℝ, 0 < M ∧ G ⊆ Metric.closedBall 0 M :=
    ⟨max M₀ 1, lt_max_of_lt_right one_pos, hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => (tri n).filter fun T => centroid T ∈ scaled (S n) G)
    (fun n T => (S n)⁻¹ * exF T) (fun n T => M⁻¹ • (S n)⁻¹ • centroid T) (K := B)
    (fun n T hT => mul_nonneg (inv_pos.2 (hS n)).le (hadm n T (Finset.mem_filter.1 hT).1).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (hS n), mul_comm]
      exact hex n)
    (Eventually.of_forall fun n T hT => by
      have h1 := hGM (Finset.mem_filter.1 hT).2
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, inv_mul_le_iff₀ hM]
      linarith)
  have hc : Continuous fun z : R2d => M • z := continuous_const_smul _
  refine ⟨ψ, hψ, ν.map fun z => M • z, inferInstance, ?_⟩
  refine ⟨hG, fun n => hsep _, fun n => hdel _, htop.comp hψ.tendsto_atTop, fun y s _ hy => Eventually.of_forall fun n => ?_, fun f hf hfc hfG => ?_⟩
  · refine ⟨fun T hT _ => hadm _ T hT, ?_⟩
    have h1 := (disk_subset (hS (ψ n)) hy).trans (hhull (ψ n))
    rw [hull, ← (hdel (ψ n)).cover] at h1
    exact h1
  · rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]
    refine (hlim (fun z => f (M • z)) (hf.comp hc) (hfc.comp_smul hM.ne')).congr fun n => ?_
    simp only [Function.comp_apply, smul_inv_smul₀ hM.ne', sub_zero, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
    have h1 : (S (ψ n))⁻¹ • centroid T ∉ tsupport f := fun hcon => hT' (Finset.mem_filter.2 ⟨hT, hfG hcon⟩)
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
theorem lower [IsFiniteMeasure μ] (h : Lim G S Y (fun _ => 0) tri μ) (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T) {U : Set R2d} (hU : IsOpen U) (hUG : U ⊆ G)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (μ.real U - δ) * S n ≤ exIn (tri n) (scaled (S n) U) := by
  classical
  obtain ⟨K, hKU, hK, hK1⟩ := hU.measurableSet.exists_isCompact_lt_add (measure_ne_top μ U) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuous_one_zero_of_isCompact hK hV.isClosed_compl (Set.disjoint_left.2 fun x hx hx' => hx' (hKV hx))
  have hts : tsupport f ⊆ U := (closure_mono fun x hx => by
    by_contra hcon
    exact hx (f2 hcon)).trans hVU
  have h1 : μ.real U < μ.real K + δ := by
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩)).2 hK1
    rwa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h2
  have h2 : μ.real K ≤ ∫ x, f x ∂μ := by
    rw [← MeasureTheory.integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (f.continuous.integrable_of_hasCompactSupport f3) fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, f1 hx]
    · rw [Set.indicator_of_notMem hx]
      exact (f4 x).1
  filter_upwards [(h.weak f f.continuous f3 (hts.trans hUG)).eventually_const_lt (show μ.real U - δ < ∫ x, f x ∂μ by linarith), h.pos] with n h3 hR
  rw [lt_inv_mul_iff₀ hR, mul_comm] at h3
  refine h3.le.trans ?_
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [sub_zero]
  split_ifs with hc
  · exact mul_le_of_le_one_right (hadm n T hT).exF_nonneg (f4 _).2
  · rw [image_eq_zero_of_notMem_tsupport fun hcon => hc (hts hcon), mul_zero]
theorem flux_class {b : ℝ} (hb : 0 < b) (hfl : PairFloor b) [IsFiniteMeasure μ] {o : ℕ → R2d} (h : Lim G S Y o tri μ) (K : Classes G S Y o μ) (i : K.ι) :
    FluxLe b G μ (K.E i) := by
  obtain ⟨C, hC, hiso⟩ := K.iso
  obtain ⟨C₁, -, hpair⟩ := Dens.pair_of_iso.{0} C hC
  obtain ⟨g, hg, -, hp⟩ := hpair h.isOpen K.part hiso
  have hgb : ∀ᵐ x ∂μ, x ∈ G → ‖g i x‖ ≤ 1 / b := by
    have hb0 : 0 ≤ 1 / b := by positivity
    filter_upwards [hp] with x hx hxG
    rcases hx hxG with h1 | ⟨j, k, h1⟩
    · rwa [h1 i, norm_zero]
    · have h3 : ‖g j x‖ ≤ 1 / b := by
        rw [le_div_iff₀ hb, mul_comm]
        exact hfl h K j k x (g j x) hxG h1.ne h1.ne_zero h1.flat h1.fills_left h1.fills_right
      by_cases hj : i = j
      · rwa [hj]
      · by_cases hk : i = k
        · rwa [hk, h1.opp, norm_neg]
        · rwa [h1.other i hj hk, norm_zero]
  intro f hf hf0 v hv
  rw [hg.flux i f v hf, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.integrable μ).const_mul _) ?_
  filter_upwards [hgb] with x hx
  by_cases hxG : x ∈ G
  · have h1 : |(inner ℝ v (g i x) : ℝ)| ≤ 1 / b :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (hx hxG))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (hf0 x)
  · rw [hf.eq_zero hxG]
    simp
def Concl (b : ℝ) (G : Set R2d) (S d : ℕ → ℝ) (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (μ : Measure R2d) (E : Set R2d) : Prop :=
  MeasurableSet E ∧ E ⊆ G ∧ FluxLe b G μ E ∧
    (∀ U : Set R2d, IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * S n ≤ exIn (tri n) (scaled (S n) U)) ∧
    (∀ᵐ x, x ∈ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : R2d),
      Fits (unitLattice θ o) (Y n : Set R2d) (Metric.closedBall (S n • x) (S n * s)) σ (ε * (S n * s) ^ 2) ∧ S n * tiltDist θ (d n) ≤ C) ∧
    (∀ᵐ x, x ∈ G \ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : R2d),
      Fits (unitLattice θ o) (Y n : Set R2d) (Metric.closedBall (S n • x) (S n * s)) σ (ε * (S n * s) ^ 2) ∧ C ≤ S n * tiltDist θ (d n))
theorem fluxLe_empty (b : ℝ) (hb : 0 < b) (G : Set R2d) (μ : Measure R2d) : FluxLe b G μ ∅ := fun f _ hf0 v _ => by
  rw [setIntegral_empty, abs_zero]
  exact mul_nonneg (by positivity) (integral_nonneg hf0)
theorem of_lim {b : ℝ} (hb : 0 < b) (hfl : PairFloor b) [IsFiniteMeasure μ] (h : Lim G S Y (fun _ => 0) tri μ) (hadm : ∀ n, ∀ T ∈ tri n, AdmissibleF T)
    (K : Classes G S Y (fun _ => 0) μ) {d : ℕ → ℝ}
    (hd : ∀ i, Limit.Near S (K.dir i) d ∨ Tendsto (fun n => S n * tiltDist (K.dir i n) (d n)) atTop atTop) : ∃ E, Concl b G S d Y tri μ E := by
  have hR0 : ∀ᶠ n in atTop, 0 ≤ S n := h.top.eventually_ge_atTop 0
  have hdisk : ∀ (n : ℕ) (x : R2d) (s : ℝ), disk (S n) 0 x s = Metric.closedBall (S n • x) (S n * s) := fun n x s => by rw [disk, zero_add]
  refine ⟨⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i, ?_, ?_, ?_, fun U hU hUG δ hδ => lower h hadm hU hUG hδ, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => K.part.meas i
  · exact Set.iUnion_subset fun i => Set.iUnion_subset fun _ => K.part.sub i
  · by_cases hn : ∃ i, Limit.Near S (K.dir i) d
    · obtain ⟨i, hi⟩ := hn
      have h1 : (⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i) = K.E i := by
        refine Set.Subset.antisymm (Set.iUnion₂_subset fun j hj => ?_) (Set.subset_iUnion₂ (s := fun i (_ : Limit.Near S (K.dir i) d) => K.E i) i hi)
        have h2 : j = i := by
          by_contra hji
          exact (hj.trans hR0 hi.symm).not_tendsto (K.far j i hji)
        rw [h2]
      rw [h1]
      exact flux_class hb hfl h K i
    · have h1 : (⋃ i, ⋃ _ : Limit.Near S (K.dir i) d, K.E i) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
          exact hn ⟨i, hi⟩
      rw [h1]
      exact fluxLe_empty b hb G μ
  · filter_upwards [K.fits] with x hx hxE σ hσ ε hε
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxE
    obtain ⟨s₀, hs₀, h1⟩ := hx i hxi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨d', h2, h3⟩ := h1 s hs hss
    obtain ⟨C, h4⟩ := h3.trans hR0 hi
    refine ⟨C, ?_⟩
    filter_upwards [h2, h4] with n ⟨oL, h5⟩ h6
    rw [hdisk] at h5
    exact ⟨d' n, oL, h5, h6⟩
  · have hcov : ∀ᵐ x, x ∈ G → ∃ i, x ∈ K.E i := by
      have h1 := measure_eq_zero_iff_ae_notMem.1 K.part.cover
      filter_upwards [h1] with x hx hxG
      by_contra hcon
      exact hx ⟨hxG, fun h2 => hcon (Set.mem_iUnion.1 h2)⟩
    filter_upwards [K.fits, hcov] with x hx hxc hxE σ hσ ε hε
    obtain ⟨i, hxi⟩ := hxc hxE.1
    have hfar := (hd i).resolve_left fun hi => hxE.2 (Set.mem_iUnion₂.2 ⟨i, hi, hxi⟩)
    obtain ⟨s₀, hs₀, h1⟩ := hx i hxi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss C => ?_⟩
    obtain ⟨d', h2, C', h3⟩ := h1 s hs hss
    filter_upwards [h2, h3, hfar.eventually_ge_atTop (C + C'), hR0] with n ⟨oL, h5⟩ h6 h7 h8
    rw [hdisk] at h5
    refine ⟨d' n, oL, h5, ?_⟩
    have h9 := mul_le_mul_of_nonneg_left (tiltDist_triangle (K.dir i n) (d' n) (d n)) h8
    rw [tiltDist_comm (d' n)] at h6
    linarith
end Bk
theorem blockFlux {b : ℝ} (hb : 0 < b) (hwin : WindowPrice b) : BlockFlux b := by
  intro Y tri S d G B hG hGb hsep hdel hadm htop hhull hex
  have hfl : Box.PairFloor b := Box.pairFloor_of Box.sideFits hwin
  suffices hmain : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure R2d, IsFiniteMeasure μ ∧ ∃ E, Bk.Concl b G (S ∘ φ) (d ∘ φ) (Y ∘ φ) (tri ∘ φ) μ E by
    obtain ⟨φ, hφ, μ, hμ, E, h1, h2, h3, h4, h5, h6⟩ := hmain
    exact ⟨φ, hφ, μ, hμ, E, h1, h2, h3, h4, h5, h6⟩
  rcases G.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, strictMono_id, 0, inferInstance, ∅, MeasurableSet.empty, subset_rfl, Bk.fluxLe_empty b hb _ _, fun U _ hU δ hδ => ?_,
      Eventually.of_forall fun x hx => hx.elim, Eventually.of_forall fun x hx => hx.1.elim⟩
    filter_upwards [htop.eventually_ge_atTop 0] with n hn
    rw [Set.subset_empty_iff.1 hU, measureReal_empty, zero_sub]
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn) ?_
    unfold exIn
    classical
    exact Finset.sum_nonneg fun T hT => (hadm _ T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htop.eventually_gt_atTop 0)
  have t0 : StrictMono fun n : ℕ => n + n₀ := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨φ₁, t1, μ, hμ, hL⟩ := Bk.exists_lim (S := fun n => S (n + n₀)) (Y := fun n => Y (n + n₀)) (tri := fun n => tri (n + n₀)) hG hGb (fun n => hsep _)
    (fun n => hdel _) (fun n => hadm _) (fun n => hn₀ _ (Nat.le_add_left _ _)) (htop.comp t0.tendsto_atTop) (fun n => hhull _) (fun n => hex _)
  obtain ⟨φ₂, t2, ⟨K⟩⟩ := Box.classesExist hne hL
  have hL2 := hL.comp t2
  let D : Option K.ι → ℕ → ℝ := fun q => q.elim (fun n => d (φ₁ (φ₂ n) + n₀)) K.dir
  obtain ⟨φ₃, t3, -, hdich⟩ := Limit.exists_extraction (fun n => S (φ₁ (φ₂ n) + n₀)) D
  have hL3 := hL2.comp t3
  refine ⟨fun n => φ₁ (φ₂ (φ₃ n)) + n₀, t0.comp (t1.comp (t2.comp t3)), μ, hμ, ?_⟩
  exact Bk.of_lim hb hfl hL3 (fun n => hadm _) (Box.Cl.classesComp K t3) fun i => hdich (some i) none
end
end E99Hoop.ShortRun
end

section -- E99Hoop.Corner.Layer
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
theorem ringBound : RingBound := ring_bound
namespace Layer
open Thick
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem φ_add_mul (w : Walk X o R ε v φ) (i k : ℕ) : φ (i + k * X.card) = φ i + k * (2 * Real.pi) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * X.card = i + k * X.card + X.card by ring, w.per_φ, ih]
    push_cast
    ring
theorem v_add_mul (w : Walk X o R ε v φ) (i k : ℕ) : v (i + k * X.card) = v i := by
  rw [← v_mod w (i + k * X.card), Nat.add_mul_mod_self_right, v_mod w]
theorem exists_index (w : Walk X o R ε v φ) (i : ℕ) (k : ℤ) (h : φ 0 < φ i + k * (2 * Real.pi)) :
    ∃ i', φ i' = φ i + k * (2 * Real.pi) ∧ v i' = v i ∧ v (i' + 1) = v (i + 1) := by
  have hpi := Real.pi_pos
  have hp : 0 < X.card := Finset.card_pos.2 ⟨_, (w.side 0).1⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, φ i = φ (i % X.card) + d * (2 * Real.pi) := ⟨i / X.card, by rw [← φ_add_mul w, Nat.mod_add_div']⟩
  have h1 := hd
  have h2 : φ (i % X.card) ≤ φ 0 + 2 * Real.pi := by
    rw [← w.per_φ 0]
    exact w.mono (by have := Nat.mod_lt i hp; omega)
  have h3 : (0 : ℤ) ≤ k + d := by
    by_contra hc
    push Not at hc
    have h4 : ((k + d : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k + (d : ℤ) ≤ -1)
    push_cast at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h3
  have hm' : (k : ℝ) + (d : ℝ) = m := by exact_mod_cast hm
  refine ⟨i % X.card + m * X.card, ?_, ?_, ?_⟩
  · rw [φ_add_mul w, h1, ← hm']
    ring
  · rw [v_add_mul w, v_mod w]
  · rw [show i % X.card + m * X.card + 1 = i % X.card + 1 + m * X.card by ring, v_add_mul w, v_mod_succ w]
theorem near_of_cos {t : ℝ} (ht : √3 / 2 < Real.cos t) : ∃ k : ℤ, |t + k * (2 * Real.pi)| ≤ Real.pi / 6 := by
  rw [← Real.cos_pi_div_six] at ht
  exact exists_int_of_cos_lt (by positivity) ht
theorem crossSet_conn {A X : Finset R2d} {p q : R2d × R2d} (h : q ∈ crossSet A X p) : IsConn A X p := (Finset.mem_filter.1 h).2.1
theorem crossSet_subset (A X : Finset R2d) (p : R2d × R2d) : crossSet A X p ⊆ posStrips A X := by
  intro q hq
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
  exact Finset.mem_filter.2 ⟨h1, p, h2⟩
variable {n : ℕ} {A : Finset R2d} {δ : ℝ}
theorem conn_index (h : Ring n A X o R δ) (w : Walk X o R ε v φ) {p : R2d × R2d} (hp : IsConn A X p) : ∃ i, p = (v (i + 1), v i) := by
  obtain ⟨i, -, hi⟩ := w.surj p.2 hp.2.1.1
  have h1 : IsSide X p.2 (v (i + 1)) := hi ▸ w.side i
  exact ⟨i, Prod.ext (hp.2.1.succ_unique h.cell.2.1 h1) hi.symm⟩
theorem inner_dir {q : R2d × R2d} {α : ℝ} (hα : q.2 - q.1 = e α) (β : ℝ) : inner ℝ (e β) (q.2 - q.1) = Real.cos (β - α) := by
  rw [hα, inner_e_e]
theorem exists_arc (h : Ring n A X o R δ) (w : Walk X o R ε v φ)
    (hcos : ∀ i, ∀ q ∈ crossSet A X (v (i + 1), v i), √3 / 2 < inner ℝ (e (φ i)) (q.2 - q.1)) {q : R2d × R2d} (hq : q ∈ posStrips A X) :
    ∃ (α : ℝ) (i₁ i₂ : ℕ), q.2 - q.1 = e α ∧ φ 0 + Real.pi ≤ α ∧ α < φ 0 + 3 * Real.pi ∧ i₁ ≤ i₂ ∧
      q ∈ crossSet A X (v (i₁ + 1), v i₁) ∧ q ∈ crossSet A X (v (i₂ + 1), v i₂) ∧ |φ i₁ - α| ≤ Real.pi / 6 ∧ |φ i₂ - α| ≤ Real.pi / 6 ∧
      ∀ i, q ∈ crossSet A X (v (i + 1), v i) → ∃ k : ℤ, φ i₁ ≤ φ i + k * (2 * Real.pi) ∧ φ i + k * (2 * Real.pi) ≤ φ i₂ := by
  have hpi := Real.pi_pos
  obtain ⟨hqi, p, hpq⟩ := Finset.mem_filter.1 hq
  have hstrip := (mem_innerStrips.1 hqi).1
  obtain ⟨α₀, -, hα₀⟩ := exists_e_eq (hstrip.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex))
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos α₀ (φ 0 + Real.pi)
  rw [zsmul_eq_mul] at hk₀
  set α := α₀ + k₀ * (2 * Real.pi) with hαdef
  have hα : q.2 - q.1 = e α := by rw [hα₀, hαdef, e_add_int_two_pi]
  have hcopy : ∀ i, q ∈ crossSet A X (v (i + 1), v i) → ∃ i', q ∈ crossSet A X (v (i' + 1), v i') ∧ |φ i' - α| ≤ Real.pi / 6 ∧
      ∃ k : ℤ, φ i' = φ i + k * (2 * Real.pi) := by
    intro i hi
    have h1 := hcos i q hi
    rw [inner_dir hα] at h1
    obtain ⟨k, hk⟩ := near_of_cos h1
    have hk' := abs_le.1 hk
    obtain ⟨i', e1, e2, e3⟩ := exists_index w i k (by linarith [hk₀.1, hk'.1])
    refine ⟨i', by rw [e2, e3]; exact hi, ?_, k, e1⟩
    rw [e1, show φ i + k * (2 * Real.pi) - α = φ i - α + k * (2 * Real.pi) by ring]
    exact hk
  set I := (Finset.range (3 * X.card)).filter (fun i => q ∈ crossSet A X (v (i + 1), v i) ∧ |φ i - α| ≤ Real.pi / 6) with hI
  have hmemI : ∀ i, q ∈ crossSet A X (v (i + 1), v i) → |φ i - α| ≤ Real.pi / 6 → i ∈ I := by
    intro i h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h1, h2⟩
    by_contra hc
    push Not at hc
    have h3 := w.mono hc
    have h4 := φ_add_mul w 0 3
    rw [zero_add] at h4
    push_cast at h4
    linarith [(abs_le.1 h2).2, hk₀.2]
  obtain ⟨i₀, hi₀⟩ := conn_index h w hpq.1
  have hq₀ : q ∈ crossSet A X (v (i₀ + 1), v i₀) := by
    rw [← hi₀]
    exact Finset.mem_filter.2 ⟨hqi, hpq⟩
  obtain ⟨i', h1, h2, -⟩ := hcopy i₀ hq₀
  have hIne : I.Nonempty := ⟨i', hmemI i' h1 h2⟩
  obtain ⟨-, m1, m2⟩ := Finset.mem_filter.1 (I.min'_mem hIne)
  obtain ⟨-, m3, m4⟩ := Finset.mem_filter.1 (I.max'_mem hIne)
  refine ⟨α, I.min' hIne, I.max' hIne, hα, hk₀.1, by linarith [hk₀.2], I.min'_le_max' hIne, m1, m3, m2, m4, ?_⟩
  intro i hi
  obtain ⟨j, j1, j2, k, j3⟩ := hcopy i hi
  have hj := hmemI j j1 j2
  refine ⟨k, ?_, ?_⟩
  · rw [← j3]
    exact w.mono (I.min'_le j hj)
  · rw [← j3]
    exact w.mono (I.le_max' j hj)
theorem sum_sides (h : Ring n A X o R δ) (w : Walk X o R ε v φ) (f : R2d × R2d → ℕ) :
    ∑ s ∈ ccwSides X, f s = ∑ i ∈ Finset.range X.card, f (v i, v (i + 1)) := by
  symm
  refine Finset.sum_bij (fun i _ => (v i, v (i + 1))) (fun i _ => mem_ccwSides.2 (w.side i)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    exact w.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) (Prod.ext_iff.1 hij).1
  · intro s hs
    have hs' := mem_ccwSides.1 hs
    obtain ⟨i, hi, he⟩ := w.surj s.1 hs'.1
    refine ⟨i, Finset.mem_range.2 hi, Prod.ext he ?_⟩
    have h1 : IsSide X s.1 (v (i + 1)) := he ▸ w.side i
    exact h1.succ_unique h.cell.2.1 hs'
end Layer
open Layer
theorem layerExists : LayerExists := by
  obtain ⟨κ₀, hκ₀, K₀, R₁, hbound⟩ := ringBound
  obtain ⟨K₁, hout⟩ := outsideCount K₀
  obtain ⟨R₂, hthick⟩ := stripThick
  set K : ℕ := 5 * K₀ + 14 + K₁ with hK
  obtain ⟨R₃, hrev⟩ := stripRev K
  obtain ⟨C₀, R₄, η₁, hη₁, hbetween⟩ := stripBetween K
  refine ⟨K, fun ε hε => ?_⟩
  obtain ⟨η₂, hη₂, R₅, hnear⟩ := nearStrip K ε hε
  set ε' := min (ε / 4) (min η₁ η₂) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ ε / 4 := min_le_left _ _
  have hε'2 : ε' ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₁, hκ₁, R₆, hwalk⟩ := walkExists ε' hε'0
  refine ⟨min (min κ₀ κ₁) (min (min η₁ η₂) (1 / ((K₁ : ℝ) + 1))), by positivity,
    max (max (max R₁ R₂) (max R₃ R₄)) (max (max R₅ R₆) (max (K₁ : ℝ) (max (C₀ : ℝ) (C₀ * (4 / ε))))), fun n A X o R δ h hR hδ => ?_⟩
  have hR' := max_le_iff.1 hR
  obtain ⟨⟨hR12, hR34⟩, hR56, hR7⟩ := (⟨max_le_iff.1 hR'.1, max_le_iff.1 hR'.2⟩ : _ ∧ _)
  obtain ⟨r1, r2⟩ := max_le_iff.1 hR12
  obtain ⟨r3, r4⟩ := max_le_iff.1 hR34
  obtain ⟨r5, r6⟩ := max_le_iff.1 hR56
  obtain ⟨r7, hR8⟩ := max_le_iff.1 hR7
  obtain ⟨r8, r9⟩ := max_le_iff.1 hR8
  have hR0 := h.R_pos
  have hδ' : ∀ κ, min (min κ₀ κ₁) (min (min η₁ η₂) (1 / ((K₁ : ℝ) + 1))) ≤ κ → δ ≤ κ * R := fun κ hκ =>
    hδ.trans (mul_le_mul_of_nonneg_right hκ hR0.le)
  have d1 := hδ' κ₀ ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := hδ' κ₁ ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := hδ' η₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have d4 := hδ' η₂ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have d5 : K₁ * δ ≤ R := by
    have h1 := hδ' (1 / ((K₁ : ℝ) + 1)) ((min_le_right _ _).trans (min_le_right _ _))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    have h2 := h.round.nonneg
    linarith
  obtain ⟨b1, b2⟩ := hbound n A X o R δ h r1 d1
  have hinner := innerCount n A X o R δ h
  have hfew := fewSides n A X o R δ h
  have hcount := hout n A X o R δ h b1 b2 r7 d5
  set m : ℤ := ((edgesT A).card : ℤ) - X.card with hm
  have hiK : (innerStrips A X).card ≤ K := by omega
  have hposc := hrev n A X o R δ h r3 hiK
  obtain ⟨v, φ, w⟩ := hwalk n A X o R δ h r6 d2
  have hth : ∀ i, IsConn A X (v (i + 1), v i) → _ := fun i hi => hthick n A X o R δ h r2 _ (φ i) hi (w.dir i)
  have hcos : ∀ i, ∀ q ∈ crossSet A X (v (i + 1), v i), √3 / 2 < inner ℝ (e (φ i)) (q.2 - q.1) := fun i q hq =>
    (hth i (crossSet_conn hq)).2.1 q hq
  set M := (posStrips A X).card with hMdef
  set E : Fin M ≃ posStrips A X := (posStrips A X).equivFin.symm with hE
  have harc : ∀ j : Fin M, _ := fun j => exists_arc h w hcos (E j).2
  choose α i₁ i₂ hα hα1 hα2 hi12 hc1 hc2 hn1 hn2 hall using harc
  set C : ℕ → Finset (Fin M) := fun i => Finset.univ.filter (fun j => (E j).1 ∈ crossSet A X (v (i + 1), v i)) with hC
  have hCmem : ∀ i j, j ∈ C i ↔ (E j).1 ∈ crossSet A X (v (i + 1), v i) := fun i j => by simp [hC]
  have hCsum : ∀ (i : ℕ) (β : Type) [AddCommMonoid β] (f : R2d × R2d → β),
      ∑ j ∈ C i, f (E j).1 = ∑ q ∈ crossSet A X (v (i + 1), v i), f q := by
    intro i β _ f
    refine Finset.sum_bij (fun j _ => (E j).1) (fun j hj => (hCmem i j).1 hj) ?_ ?_ (fun _ _ => rfl)
    · intro j _ j' _ hjj
      exact E.injective (Subtype.ext hjj)
    · intro q hq
      refine ⟨E.symm ⟨q, crossSet_subset A X _ hq⟩, ?_, ?_⟩
      · rw [hCmem, Equiv.apply_symm_apply]
        exact hq
      · rw [Equiv.apply_symm_apply]
  have hCcard : ∀ i, (C i).card = (crossSet A X (v (i + 1), v i)).card := by
    intro i
    have h1 := hCsum i ℕ (fun _ => 1)
    rwa [← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones] at h1
  have hCconn : ∀ i, (C i).Nonempty ↔ IsConn A X (v (i + 1), v i) := by
    intro i
    constructor
    · rintro ⟨j, hj⟩
      exact crossSet_conn ((hCmem i j).1 hj)
    · intro hi
      rw [← Finset.card_pos, hCcard, (hth i hi).2.2]
      exact hi.1.one_le_hopLen
  have hbad : ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card ≤ 5 * K₀ := by
    have h1 : ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card =
        ((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact (sum_sides h w (fun s => if ¬ IsConn A X (s.2, s.1) then 1 else 0)).symm
    rw [h1]
    omega
  have hMK : M ≤ K := by omega
  have hφ0 := w.start
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨M, m, v, φ, C, α, fun j => φ (i₁ j), fun j => φ (i₂ j), ⟨w.mono_error hR0.le (by linarith), h.cell.2.1,
    h.cell.1.trans (Erdos99Lean.core_subset A), ?_, h.round.diam, ?_, ?_, ?_⟩, ⟨?_, Thick.thick_periodic A X, hMK, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun p hp q hq hpq => lex_sep h.lex p hp q hq hpq
  · intro i
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fin]
    exact hMK
  · refine le_trans (Finset.card_le_card ?_) (hbad.trans (by omega))
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨h1, fun hc => ?_⟩
    exact (Finset.card_pos.2 ((hCconn i).2 hc)).ne' h2
  · refine hcount.trans (add_le_add ?_ (by omega))
    rw [Finset.sum_filter, sum_sides h w (fun s => if IsConn A X (s.2, s.1) then hopLen (core A) (s.2, s.1) else 0)]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [hCcard, (hth i hi).2.2]
    · exact Nat.zero_le _
  · exact Thick.continuous_thick (Finset.card_pos.1 (by have := three_le_diam h.lex h.three_le; omega)) ⟨_, (w.side 0).1⟩
  · have h1 := perimeterThick n A X o R δ h
    rw [hm]
    push_cast
    exact h1
  · intro j
    rw [abs_le]
    constructor <;> linarith [hα1 j, hα2 j, hφ0.1, hφ0.2]
  · intro j
    linarith [(abs_le.1 (hn1 j)).1]
  · intro j
    linarith [(abs_le.1 (hn2 j)).2]
  · intro j
    exact w.mono (hi12 j)
  · intro i hi
    rw [(hth i ((hCconn i).1 hi)).1, ← hCsum i ℝ (fun q => inner ℝ (e (φ i)) (q.2 - q.1))]
    exact Finset.sum_congr rfl fun j _ => inner_dir (hα j) (φ i)
  · intro θ
    obtain ⟨i, hi, k, h1, h2⟩ := hnear n A X o R δ v φ h r5 d4 (w.mono_error hR0.le hε'3) (hbad.trans (by omega)) hiK θ
    exact ⟨i, (hCconn i).2 hi, k, h1, h2⟩
  · intro i j hj
    exact hall j i ((hCmem i j).1 hj)
  · intro i hi j k ha hb
    have hconn := (hCconn i).1 hi
    have hn1' := abs_le.1 (hn1 j)
    obtain ⟨i', e1, e2, e3⟩ := exists_index w i k (by linarith [hα1 j])
    rw [← e1] at ha hb
    have hC₀ : (C₀ : ℝ) / R ≤ ε / 4 := by
      rw [div_le_iff₀ hR0]
      have h1 : (C₀ : ℝ) = C₀ * (4 / ε) * (ε / 4) := by field_simp
      rw [h1, mul_comm (ε / 4)]
      exact mul_le_mul_of_nonneg_right r9 (by positivity)
    have hC₀X : C₀ ≤ 2 * X.card := by
      have h1 := h.card_ge
      have h2 : (C₀ : ℝ) ≤ ((2 * X.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hstep : ∀ s, φ (s + C₀) - φ s ≤ ε / 2 := by
      intro s
      have h1 := (abs_le.1 (w.lin s (s + C₀) (by omega) (by omega))).2
      push_cast at h1
      rw [add_sub_cancel_left] at h1
      linarith
    have g1 : i₁ j + C₀ ≤ i' := by
      by_contra hc
      push Not at hc
      have h1 := w.mono hc.le
      have h2 := hstep (i₁ j)
      linarith
    have g2 : i' + C₀ ≤ i₂ j := by
      by_contra hc
      push Not at hc
      have h1 := w.mono hc.le
      have h2 := hstep i'
      linarith
    have h1 := hbetween n A X o R δ ε' v φ h r4 d3 hε'2 hiK w (E j).1 (α j) (i₁ j) i' (i₂ j) (hα j) g1 g2 (hn1 j) (hn2 j) (hc1 j) (hc2 j)
      (by rw [e2, e3]; exact hconn)
    rw [e2, e3] at h1
    exact (hCmem i j).2 h1
end E99Hoop.Corner
end

section -- E99Hoop.Rim.FlatSlab
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
noncomputable section
namespace Pb
open Exchange Exchange.Blk Exchange.DTile
theorem exists_turn {α τ ε : ℝ} (h : tiltDist α τ ≤ ε) : ∃ (κ : ℝ) (k : ℤ), |κ| ≤ ε ∧ α = τ + κ + k * (π / 3) := by
  refine ⟨α - τ - (round ((π / 3)⁻¹ * (α - τ)) : ℝ) * (π / 3), round ((π / 3)⁻¹ * (α - τ)), ?_, by ring⟩
  rwa [tiltDist, AddCircle.norm_eq] at h
theorem norm_le_abs_add (v : R2d) : ‖v‖ ≤ |v 0| + |v 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
theorem sum_up_le {Q : Cut} {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {ca η : ℝ} (hD : IsDelaunay Y 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (hσ : Q.σ ≤ 1 / 100)
    (hca : ca + 20 ≤ Q.c) (htop : ∀ z ∈ hull Y, |pos Q.z₀ Q.φ z| ≤ Q.ℓ / 2 + 10 → lvl Q.z₀ Q.φ z ≤ η) :
    ∑ T ∈ Q.up 𝒯, exF T ≤ exIn 𝒯 (slab Q.z₀ Q.φ (Q.ℓ / 2) ca η) := by
  classical
  rw [exIn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨hT1, hA, hc, p, hp, hpa⟩ := Cut.mem_up.1 hT
  have hc' : |pos Q.z₀ Q.φ (centroid T)| ≤ Q.ℓ / 2 := hc
  have h3 := (hD.triple T hT1).2.1
  have hcT := Cut.centroid_mem h3
  have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcT
  have h2 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p (centroid T))).2
  have h4 : Q.c - 1 / 100 < lvl Q.z₀ Q.φ p := hpa.lv_gt hσ
  have h5 : centroid T ∈ hull Y := convexHull_mono (by exact_mod_cast (hD.triple T hT1).1) hcT
  exact Finset.mem_filter.2 ⟨hT1, mem_slab.2 ⟨hc', by linarith, htop _ h5 (by linarith)⟩⟩
theorem last_sum {W M v f n exUp Ex X X' μ D L ℓ S Cc Ccut Cw h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hCc : 0 ≤ Cc) (hX : 0 ≤ X) (hXX : 0 ≤ X') (hXX' : X' ≤ X) (hμ : 0 ≤ μ)
    (hD : 0 ≤ D) (hL : ℓ - n ≤ L) (hL0 : 0 ≤ L) (hnf : n ≤ f) (hu : exUp ≤ Ex) (hS : Cw * (S + 1) ≤ X)
    (hcount : M - v + h * f ≤ exUp + Cc * (Ccut * (X' + μ + 1) + D + 1))
    (hwall : W - h * ℓ ≤ M + (8 * (D + 2) + 10 * X) - v + Cw * (S + 1)) :
    W ≤ Ex + (Cc * (|Ccut| + 1) + 40) * (X + μ + D + L + 1) := by
  have a1 : h * (ℓ - f) ≤ L := by
    have b1 : h * (ℓ - f) ≤ h * L := mul_le_mul_of_nonneg_left (by linarith) h0
    have b2 : h * L ≤ 1 * L := mul_le_mul_of_nonneg_right h1 hL0
    linarith
  have a2 : Cc * (Ccut * (X' + μ + 1)) ≤ Cc * |Ccut| * (X + μ + 1) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCc
    exact (mul_le_mul_of_nonneg_right (le_abs_self Ccut) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have a3 : 0 ≤ Cc * |Ccut| * (D + L) := by positivity
  have a4 : 0 ≤ Cc * (X + μ + L) := by positivity
  nlinarith
end Pb
open Pb Exchange Exchange.Blk Exchange.DTile
set_option maxHeartbeats 800000 in
theorem flatSlab_of (hW : WallOfPieces) : FlatSlab := by
  classical
  obtain ⟨Cw, hCw, hW⟩ := hW
  obtain ⟨Ccut, hcut⟩ := cutLemma
  obtain ⟨Cc, hCc, hcount⟩ := IsCut.count_above
  refine ⟨Cc * (|Ccut| + 1) + 40, by positivity, 1 / 1024, by norm_num, fun τ₀ hτ₀ η hη0 hη => ?_⟩
  obtain ⟨S, hS, r, hr, hlay⟩ := exists_lay hτ₀ hη0
  obtain ⟨r0, r1, r2, r3⟩ := Pb.sqrt_facts hη0 hη
  refine ⟨r / 2, by positivity, max (4 * (S + 20)) (max (Cw * (S + 1) / √η) (20 * η / r)), ?_⟩
  intro Y 𝒯 z₀ φ ℓ ca cb m θ τ o n hs hD hadm hR hℓ hcab hcb hca hm htop hin hfit hn hτ hττ htilt
  have hR1 : 4 * (S + 20) ≤ ℓ := (le_max_left _ _).trans hR
  have hR2 : Cw * (S + 1) ≤ √η * ℓ := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    rw [div_le_iff₀ r0] at h1
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hR3 : 10 * η / ℓ ≤ r / 2 := by
    have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    rw [div_le_iff₀ hr] at h1
    rw [div_le_iff₀ hℓ0]
    linarith
  have hclean : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) := by
    refine ⟨fun T hT _ => hadm T hT, fun z hz => ?_⟩
    obtain ⟨T, hT, hzT⟩ := hD.exists_mem (hin ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith)⟩)
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hs hD z₀ φ ℓ ca cb η m θ o hℓ hcab hη0.le (by linarith) hm hclean hfit
  set Q : Cut := ⟨θ, o, z₀, φ, ℓ, η, c⟩ with hQdef
  have hQσ : Q.σ ≤ 1 / 100 := by rw [hQdef]; linarith
  obtain ⟨d, hsk, hgen⟩ := exists_skew Y Q
  have hcnt := hcount Y 𝒯 Q _ (-ca) hs hD hℓ hη0.le (show η ≤ 1 / 100 by linarith) (by linarith) hQ (fun T hT _ => hadm T hT) (fun y hy _ h2 => by
    have h3 := htop y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)) (h2.trans (show ℓ / 2 + 4 ≤ ℓ / 2 + 10 by linarith))
    change lvl z₀ φ y ≤ c + -ca
    linarith) d hsk hgen
  set V₀ : Finset R2d := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} with hV₀
  obtain ⟨κ, k, hκ, hθ⟩ := exists_turn htilt
  have hθ' : θ = τ + (φ + κ) + k * (π / 3) := by linarith
  have hκ' : |τ + κ - τ₀| ≤ r := by
    have h1 := abs_add_le (τ - τ₀) κ
    rw [show τ + κ - τ₀ = τ - τ₀ + κ by ring]
    linarith
  have hwall := hW τ (rot (-(φ + κ)) '' dT θ d) (V₀.image (F z₀ φ ℓ η)) ℓ (-ca) S
    (volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * ℓ)) hτ (tile hθ' hsk) (by
      rw [Finset.coe_image]
      exact Sep.image (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (dist_F z₀ φ ℓ η)) hℓ (by linarith) hS (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hqY, hq1, hq2⟩ := Finset.mem_filter.1 hq
      have hq1 : |pos z₀ φ q| ≤ ℓ / 2 := hq1
      have h1 := abs_le.1 hq1
      have h2 : c - 1 / 100 < lvl z₀ φ q := by
        have h2' := hq2.lv_gt (show Q.σ ≤ 1 / 100 by rw [hQdef]; linarith)
        simpa only [hQdef, Cut.lv] using h2'
      have h3 := htop q (subset_convexHull ℝ _ (Finset.mem_coe.2 hqY)) (by linarith)
      rw [F_zero, F_one]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) (fun o' t₀ => by
      obtain ⟨s, g, c₀, hs0, hs1, hc₀, hlat, herr⟩ := hlay θ φ κ τ k hθ' hκ' z₀ o o' !₂[t₀ + ℓ / 2, 0] ℓ (8 * √η) t₀
      refine ⟨s, hs0, hs1, ?_⟩
      refine pieceBad_le (Q := Q) (V₀ := V₀) (g := g) (c₀ := c₀) (κ := κ) hℓ hη0.le le_rfl hη0 hη hc1 (by linarith) hin hlat (fun y h1 h2 h3 h4 => ?_) (fun p hp => ?_)
        fun q hq => (Finset.mem_filter.1 hq).2.2
      · refine (herr y).trans ?_
        have h2 : y 0 ≤ s + ℓ + 4 := h2
        have k0 := abs_le.1 ((Slides.abs_coord_le (c₀ - !₂[t₀ + ℓ / 2, 0]) 0).trans hc₀)
        have k1 := abs_le.1 ((Slides.abs_coord_le (c₀ - !₂[t₀ + ℓ / 2, 0]) 1).trans hc₀)
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k0 k1
        have k2 : ‖y - c₀‖ ≤ ℓ := by
          refine (Pb.norm_le_abs_add _).trans ?_
          have b0 : |(y - c₀) 0| ≤ ℓ / 2 + S + 6 := by
            rw [PiLp.sub_apply]
            exact abs_le.2 ⟨by linarith [k0.2], by linarith [k0.1]⟩
          have b1 : |(y - c₀) 1| ≤ -ca + 6 := by
            rw [PiLp.sub_apply]
            exact abs_le.2 ⟨by linarith [k1.2], by linarith [k1.1]⟩
          linarith
        have k3 : |κ| * ‖y - c₀‖ ≤ 10 * η / ℓ * ℓ := mul_le_mul hκ k2 (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ hℓ0.ne'] at k3
        linarith
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact ⟨q, hq, rfl⟩)
  rw [Finset.card_image_of_injective _ (F_injective z₀ φ ℓ η)] at hwall
  have hrim : (n : ℝ) ≤ (({p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} : Finset R2d).card : ℝ) := by
    refine Nat.cast_le.2 (hn.trans (Finset.card_le_card fun p hp => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, ⟨h2, Or.inl ?_⟩, h3⟩
    change c + 3 < lvl z₀ φ p
    linarith
  have hsum := sum_up_le (Q := Q) hD hadm (show η ≤ 1 / 100 by linarith) hc1 htop
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hX : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
  refine last_sum (h := √3 / 4) (X := √η * ℓ) (X' := η * ℓ) (S := S) (Cw := Cw) (by positivity) (by linarith) hCc (by positivity) (by positivity) hX
    (div_nonneg hm (by linarith)) (by linarith) (le_abs_self _) (abs_nonneg _) hrim hsum hR2 hcnt ?_
  rw [measureReal_def] at hwall
  linarith
end
end Rim
end E99Hoop
end

section -- E99Hoop.Zigzag.Copy
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Cp
noncomputable section
theorem recenter {θ β ε : ℝ} (o : R2d) (h : tiltDist θ β ≤ ε) : ∃ (x : ℝ) (o' : R2d), |x| ≤ ε ∧ ‖o'‖ ≤ 1 ∧ unitLattice θ o = unitLattice (β + x) o' := by
  obtain ⟨x, j, h1, h2⟩ := exists_offset θ β
  obtain ⟨s, hs, hd⟩ := unitLattice_cover θ o 0
  refine ⟨x, s, h2 ▸ h, by rwa [dist_comm, dist_zero_right] at hd, ?_⟩
  rw [← unitLattice_eq_of_mem hs, h1, unitLattice_add_int_mul]
theorem norm_le_frame (φ : ℝ) (u : R2d) : ‖u‖ ≤ |pos 0 φ u| + |lvl 0 φ u| := by
  have h1 := dist_sq_pos_lvl 0 φ u 0
  have e1 : pos 0 φ (0 : R2d) = 0 := by rw [pos, sub_self, inner_zero_left]
  have e2 : lvl 0 φ (0 : R2d) = 0 := by rw [lvl, sub_self, inner_zero_left]
  rw [e1, e2, sub_zero, sub_zero, dist_zero_right] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, ← sq_abs (pos 0 φ u), ← sq_abs (lvl 0 φ u)]
  nlinarith [mul_nonneg (abs_nonneg (pos 0 φ u)) (abs_nonneg (lvl 0 φ u))]
def reg (Q Q' : Cut) (d : R2d) : Set R2d := {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (Q.lowD d ∪ Q'.lowD d)
theorem reg_swap {Q Q' : Cut} (h : Q.Faces Q') (d : R2d) : reg Q' Q d = reg Q Q' d := by
  ext z
  have h1 : |Q'.ps z| ≤ Q'.ℓ / 2 ↔ |Q.ps z| ≤ Q.ℓ / 2 := by rw [h.symm, h.ℓ]
  have h2 := h.lv z
  constructor
  · rintro ⟨⟨a, b, c⟩, hl⟩
    exact ⟨⟨h1.1 a, by linarith, by linarith⟩, fun h => hl (Or.symm h)⟩
  · rintro ⟨⟨a, b, c⟩, hl⟩
    exact ⟨⟨h1.2 a, by linarith, by linarith⟩, fun h => hl (Or.symm h)⟩
def ends (Q : Cut) (ρ k : ℝ) : Set R2d := {z | (Q.ℓ / 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 + ρ) ∧ |Q.lv z| ≤ 4 * k + 1}
theorem volume_ends (Q : Cut) {ρ k : ℝ} (hρ : 0 ≤ ρ) (hk : 0 ≤ k) : volume (ends Q ρ k) ≤ ENNReal.ofReal (2 * (ρ * (8 * k + 2))) := by
  have hsub : ends Q ρ k ⊆ {z | (Q.ℓ / 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2 + ρ) ∧ -(4 * k + 1) ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 4 * k + 1} ∪
      {z | (-(Q.ℓ / 2 + ρ) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2)) ∧ -(4 * k + 1) ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 4 * k + 1} := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rcases le_abs.1 h1 with h | h
    · exact Or.inl ⟨⟨h, h6⟩, abs_le.1 h3⟩
    · exact Or.inr ⟨⟨h5, by linarith⟩, abs_le.1 h3⟩
  have h0 : 0 ≤ ρ * (8 * k + 2) := by positivity
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [rect_area _ _ (by linarith) (by linarith), rect_area _ _ (by linarith) (by linarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
theorem Side.half {Q Q' : Cut} {θ : ℝ} {q v : R2d} {V : Finset R2d} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) (hf : ∀ z, Q'.lv z = -Q.lv z) {d : R2d}
    (hd : Far θ d) {z : R2d} {k : ℝ} (hk0 : 0 ≤ k) (hr : Q.ℓ / 2 + 4 * k + 1 ≤ r) (hk : Q.c + 20 ≤ -k) (hk' : Q'.c + 20 ≤ -k) (ht : δ + ρ ≤ 1 / 2)
    (hz0 : |Q.ps (z - v)| ≤ Q.ℓ / 2) (hz1 : -(4 * k) ≤ Q.lv (z - v)) (hz2 : Q.lv (z - v) ≤ 0)
    (hbad : ∀ s ∈ unitLattice θ 0, Q.lv (s - v) ≤ -k → (∀ w ∈ V, 1 ≤ dist s (w + v)) → z - s ∉ cellD θ d) :
    Exchange.Blk.mo Q.o (Q.θ - θ) q z ∈ (reg Q Q' d ∩ {x | Q.lv x ≤ δ + ρ}) ∪ (ends Q ρ k ∪ Exchange.Mv.highD Q d) := by
  have hz : ‖z - v‖ ≤ Q.ℓ / 2 + 4 * k := by
    have h1 := norm_le_frame Q.φ (z - v)
    have h2 : |lvl 0 Q.φ (z - v)| ≤ 4 * k := by
      rw [← h.z₀]
      exact abs_le.2 ⟨hz1, hz2.trans (by linarith)⟩
    have h3 : |pos 0 Q.φ (z - v)| ≤ Q.ℓ / 2 := by
      rw [← h.z₀]
      exact hz0
    linarith
  obtain ⟨a, ha, hac, hga⟩ := h.key hd (z := z) (by linarith) (k := k) (by linarith [h.δ0]) hbad
  have hn := h.near z (by linarith)
  set g := Exchange.Blk.mo Q.o (Q.θ - θ) q z with hg
  set f := g - z - (δ • e (Q.φ + π / 2) - v) with hfd
  have hn1 : ‖e (Q.φ + π / 2)‖ = 1 := norm_e _
  have e1 : Q.lv g = Q.lv (z - v) + δ + inner ℝ f (e (Q.φ + π / 2)) := by
    have h1 : Q.lv g - Q.lv (z - v) = δ + inner ℝ f (e (Q.φ + π / 2)) := by
      change lvl Q.z₀ Q.φ _ - lvl Q.z₀ Q.φ _ = _
      rw [lvl_sub, show g - (z - v) = δ • e (Q.φ + π / 2) + f by rw [hfd]; abel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]
      ring
    linarith
  have e2 : Q.ps g = Q.ps (z - v) + inner ℝ f (e Q.φ) := by
    have h1 : Q.ps g - Q.ps (z - v) = inner ℝ f (e Q.φ) := by
      change pos Q.z₀ Q.φ _ - pos Q.z₀ Q.φ _ = _
      have h3 : (inner ℝ (e (Q.φ + π / 2)) (e Q.φ) : ℝ) = 0 := by
        rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]
      rw [pos_sub, show g - (z - v) = δ • e (Q.φ + π / 2) + f by rw [hfd]; abel, inner_add_left, real_inner_smul_left, h3, mul_zero, zero_add]
    linarith
  have h1 := abs_real_inner_le_norm f (e (Q.φ + π / 2))
  have h2 := abs_real_inner_le_norm f (e Q.φ)
  rw [norm_e, mul_one] at h1 h2
  have h1 := abs_le.1 (h1.trans hn)
  have h2 := h2.trans hn
  have hδ := h.δ0
  by_cases hlow : g ∈ Q.lowD d
  · exact Or.inr (Or.inr (Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨ha, hac⟩) ⟨hga, hlow⟩))
  by_cases hp : |Q.ps g| ≤ Q.ℓ / 2
  · refine Or.inl ⟨⟨⟨hp, ?_, by linarith⟩, ?_⟩, show Q.lv g ≤ δ + ρ by linarith⟩
    · have h3 := Cut.dist_le_of_mem_D hga
      have h4 := Cut.lv_sub_le (Q := Q) a g
      rw [dist_comm] at h4
      linarith
    · rintro (h3 | h3)
      · exact hlow h3
      · have h4 := Cut.lv_le_of_mem_lowD h3
        rw [hf] at h4
        linarith
  · refine Or.inr (Or.inl ⟨⟨(not_le.1 hp).le, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩)
    rw [e2]
    exact (abs_add_le _ _).trans (by linarith)
theorem mkSide {Q : Cut} {β x η ℓ δ : ℝ} {q v : R2d} {V : Finset R2d} (hz₀ : Q.z₀ = 0) (hθ : Q.θ = β + x) (hσ : Q.σ = η) (ho : ‖Q.o‖ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 4096)
    (hℓ : 10 ≤ ℓ) (hx : |x| ≤ η / ℓ) (hδ : 0 ≤ δ) (hδ2 : δ ^ 2 = 64 * η) (hδ1 : δ ≤ 1 / 4) (hq : q ∈ latVec β)
    (hv : ‖v - (δ • e (Q.φ + π / 2) - Q.o) - q‖ ≤ η) (hV : ∀ w ∈ V, Q.Above w) : Side Q β q v V δ (4 * η) (2 * ℓ) := by
  have hxe : Q.θ - β = x := by rw [hθ]; ring
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : η / ℓ ≤ η := div_le_self hη.le (by linarith)
  refine ⟨hz₀, by rw [hxe]; linarith, hq, fun z hz => ?_, hV, hδ, by linarith, ?_⟩
  · rw [hxe]
    refine (Exchange.Mv.norm_mo_sub_le _ _ _ _ _).trans ?_
    have h2 : Q.o - q - (δ • e (Q.φ + π / 2) - v) = v - (δ • e (Q.φ + π / 2) - Q.o) - q := by abel
    have h3 : ‖z - q‖ ≤ 3 * ℓ := by
      have h4 : z - q = (z - v) + ((v - (δ • e (Q.φ + π / 2) - Q.o) - q) + (δ • e (Q.φ + π / 2) - Q.o)) := by abel
      have h5 : ‖δ • e (Q.φ + π / 2) - Q.o‖ ≤ δ + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hδ]
        linarith
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      have h6 := norm_add_le (v - (δ • e (Q.φ + π / 2) - Q.o) - q) (δ • e (Q.φ + π / 2) - Q.o)
      linarith
    have h7 : |x| * ‖z - q‖ ≤ η / ℓ * (3 * ℓ) := mul_le_mul hx h3 (norm_nonneg _) (by positivity)
    have h8 : η / ℓ * (3 * ℓ) = 3 * η := by field_simp
    rw [h2]
    linarith
  · refine le_trans (pow_le_pow_left₀ (by rw [hσ]; linarith) ?_ 2) (room_six hη.le le_rfl (by linarith) hδ2)
    rw [hσ]
    linarith
end
end Cp
end Zigzag
end E99Hoop
end

section -- E99Hoop.Zigzag.GeomCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Ge
noncomputable section
variable {τ : ℝ} {P₀ P₁ : Set R2d} {g : R2d → ℝ} {W : Set R2d} {D : ℝ}
theorem eRim_le_of_periods (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁) (hS : SawData g W D) {M E B : ℝ} {n : ℕ}
    (hM : 0 < M) (hE : 0 ≤ E) (hB : 0 ≤ B) (Z : ℤ → Set R2d) (w : ℤ → Finset R2d) (hW : ∀ i, ∀ x ∈ w i, x ∈ W) (hn : ∀ i, (w i).card = n)
    (hd : ∀ i j, i ≠ j → Disjoint (w i) (w j)) (hw : ∀ i, ∀ x ∈ w i, |x 0 - i * M| ≤ E) (hZ : ∀ z ∈ unc τ P₀ P₁ g W, ∃ i, z ∈ Z i)
    (hZw : ∀ i, ∀ z ∈ Z i, |z 0 - i * M| ≤ E) (hZv : ∀ i, volume (Z i) ≤ ENNReal.ofReal (√3 / 2 * n + B)) : eRim τ ≤ B / M := by
  classical
  set u : ℝ := √3 / 2 * n with hu
  have hu0 : 0 ≤ u := by positivity
  set q : ℝ := 2 * (E / M) + 1 with hq
  have hEM : 0 ≤ E / M := by positivity
  refine wallCount τ P₀ P₁ g W D (B / M) (q * (u + B) + u * q) h0 hP h1 hS fun N hN => ?_
  have hNM : 0 ≤ N / M := by positivity
  set R : Finset ℤ := Finset.Icc ⌈-(E / M)⌉ ⌊N / M + E / M⌋ with hR
  set I : Finset ℤ := Finset.Ico ⌈E / M⌉ ⌈N / M - E / M⌉ with hI
  have cR : (R.card : ℝ) ≤ N / M + q := by
    have a1 : ((⌊N / M + E / M⌋ + 1 - ⌈-(E / M)⌉ : ℤ) : ℝ) ≤ N / M + q := by
      push_cast
      linarith [Int.floor_le (N / M + E / M), Int.le_ceil (-(E / M))]
    have a2 : ((R.card : ℤ) : ℝ) = ((max (⌊N / M + E / M⌋ + 1 - ⌈-(E / M)⌉) 0 : ℤ) : ℝ) := by rw [hR, Int.card_Icc, Int.toNat_eq_max]
    rw [Int.cast_natCast] at a2
    rw [a2, Int.cast_max, Int.cast_zero]
    exact max_le a1 (by linarith)
  have cI : N / M - q ≤ (I.card : ℝ) := by
    have a1 : N / M - q ≤ ((⌈N / M - E / M⌉ - ⌈E / M⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil (N / M - E / M), Int.ceil_lt_add_one (E / M)]
    have a2 : ((I.card : ℤ) : ℝ) = ((max (⌈N / M - E / M⌉ - ⌈E / M⌉) 0 : ℤ) : ℝ) := by rw [hI, Int.card_Ico, Int.toNat_eq_max]
    rw [Int.cast_natCast] at a2
    rw [a2, Int.cast_max]
    exact a1.trans (le_max_left _ _)
  have hsub : unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N} ⊆ ⋃ i ∈ R, Z i := by
    rintro z ⟨hz, h2, h3⟩
    obtain ⟨i, hi⟩ := hZ z hz
    obtain ⟨h4, h5⟩ := abs_le.1 (hZw i z hi)
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, hi⟩
    · rw [← neg_div, div_le_iff₀ hM]; linarith
    · rw [← add_div, le_div_iff₀ hM]; linarith
  have area : volume.real (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) ≤ R.card * (u + B) := by
    have a1 : volume (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) ≤ ENNReal.ofReal (R.card * (u + B)) := by
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hZv i).trans ?_))
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) a1
  have fW : {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.Finite := by
    refine (rect_finite hS.sep 0 N (-D) 0).subset ?_
    rintro p ⟨hp, h2, h3⟩
    exact ⟨hp, ⟨h2, h3.le⟩, by linarith [hS.high p hp], by linarith [hS.deep p hp]⟩
  have pts : (I.card * n : ℕ) ≤ {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard := by
    have a1 : (I.biUnion w).card = I.card * n := by
      rw [Finset.card_biUnion fun i _ j _ hij => hd i j hij, Finset.sum_congr rfl fun i _ => hn i, Finset.sum_const, smul_eq_mul]
    rw [← a1, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) fW
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨h4, h5⟩ := abs_le.1 (hw i x hx)
    obtain ⟨h6, h7⟩ := Finset.mem_Ico.1 hi
    have h8 := Int.ceil_le.1 h6
    have h9 := Int.lt_ceil.1 h7
    rw [div_le_iff₀ hM] at h8
    rw [← sub_div, lt_div_iff₀ hM] at h9
    exact ⟨hW i x hx, by linarith, by linarith⟩
  have pts' : (I.card : ℝ) * n ≤ ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) := by exact_mod_cast pts
  have b1 := mul_le_mul_of_nonneg_right cR (show 0 ≤ u + B by linarith)
  have b2 := mul_le_mul_of_nonneg_left pts' (show 0 ≤ √3 / 2 by positivity)
  have b3 := mul_le_mul_of_nonneg_right cI hu0
  have b4 : √3 / 2 * (I.card * n) = I.card * u := by rw [hu]; ring
  have b5 : B / M * N = N / M * B := by ring
  rw [b4] at b2
  rw [b5]
  linarith
end
end Ge
end Zigzag
end E99Hoop
end

section -- E99Hoop.Slim.S12.SkinCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Slim.S12
noncomputable section
namespace Sk
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} {F : R2d → ℝ} {T K s N : ℝ}
theorem sum_int (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) : ∑ S ∈ 𝒮, ∫ z in hull S, F z ≤ ∫ z, F z := by
  rw [Finset.sum_congr rfl fun S _ => (setIntegral_congr_set (interior_ae_eq_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier volume))).symm,
    ← integral_biUnion_finset 𝒮 (fun S _ => isOpen_interior.measurableSet) (fun S hS S' hS' => h.disj S (h𝒮 hS) S' (h𝒮 hS')) fun S _ => hF.integrableOn]
  exact setIntegral_le_integral hF (.of_forall h0)
theorem good (h : IsDelaunay Y 𝒯) {θ : ℝ} {v d : R2d} (hm : Match Y θ v 0) (hv : v ∈ Y) (hA : ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S) {S S' : Finset R2d}
    (hS : S ∈ 𝒯) (hS' : S' ∈ 𝒯) (h1 : Enters S v d) (h2 : Enters S' v (-d)) : ∃ k, hull S = utri θ v k ∧ hull S' = utri θ v (k + 3) := by
  obtain ⟨k, -, p, q, hT, hp, hq⟩ := (h.dtri hS).triangle_at_site hm (dist_self v).le h1.mem (hA S hS h1.mem)
  obtain ⟨S₁, hS₁, p', q', hT', hp', hq'⟩ := h.six_triangles hm hv (dist_self v).le hA (k + 3)
  obtain ⟨p₁, q₁, hT₁, c1, c2⟩ := h1
  obtain ⟨rfl, rfl⟩ := hT.unique_first hT₁
  rw [dist_le_zero] at hp hq hp' hq'
  subst hp hq hp' hq'
  have e : ∀ j : ℕ, nbr θ v (j + 3) - v = -(nbr θ v j - v) := fun j => by rw [nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, e_opp]
  obtain rfl : S' = S₁ := h.enters_unique hS' hS₁ h2 ⟨_, _, hT', by rwa [e, cross_neg_left, cross_neg_right, neg_neg], by
    rwa [add_right_comm, e, cross_neg_left, cross_neg_right, neg_neg]⟩
  exact ⟨k, by rw [utri, ← hT.1], by rw [utri, ← hT'.1]⟩
def W (T K s N : ℝ) (z : R2d) : ℝ :=
  (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(T + K)) (7 * √3)).indicator (fun y => ramp T K (-y)) (z 1)
theorem W_eq (hK : 0 < K) {z : R2d} (h1 : s ≤ z 0) (h2 : z 0 < s + N) (h3 : z 1 ≤ 7 * √3) : W T K s N z = ramp T K (-z 1) := by
  rw [W, Set.indicator_of_mem (Set.mem_Ico.2 ⟨h1, h2⟩), one_mul]
  by_cases h : -(T + K) ≤ z 1
  · exact Set.indicator_of_mem (Set.mem_Icc.2 ⟨h, h3⟩) _
  · rw [Set.indicator_of_notMem (show z 1 ∉ Set.Icc (-(T + K)) (7 * √3) from fun h' => h h'.1), ramp_eq_zero hK (by linarith)]
theorem W_int (hT : 0 ≤ T) (hK : 0 < K) (hN : 0 ≤ N) : ∫ z, W T K s N z = N * (T + K / 2 + 7 * √3) := by
  have c := continuous_ramp T K
  have c2 : Continuous fun y => ramp T K (-y) := c.comp continuous_neg
  have h3 : 0 ≤ 7 * √3 := by positivity
  have h1 : ∫ y in -(7 * √3)..0, ramp T K y = 7 * √3 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun y hy => ramp_eq_one hK (by rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.2])]
    simp
  unfold W
  rw [integral_stretch _ (c2.measurable.indicator measurableSet_Icc) s hN, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_neg (fun d => ramp T K d), neg_neg,
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _), h1, integral_ramp hT hK le_rfl]
  ring
theorem le_ramp (hK : 0 < K) {x : ℝ} (h : T ≤ x) : (T + K - x) / K ≤ ramp T K x :=
  (le_min ((div_le_one hK).2 (by linarith)) le_rfl).trans (le_max_right _ _)
theorem le_int {c : ℝ} (S : Finset R2d) (hF : Integrable F) (h : ∀ z ∈ hull S, c ≤ F z) : c * triVol S ≤ ∫ z in hull S, F z :=
  setIntegral_ge_of_const_le_real (S.finite_toSet.isClosed_convexHull ℝ).measurableSet (volume_hull_ne_top S) h hF.integrableOn
theorem pair {c : ℝ} {v : R2d} {S S' : Finset R2d} (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) (hv : ∀ z ∈ hull S, (2 : ℝ) • v - z ∈ hull S')
    (h : ∀ z ∈ hull S, c ≤ F z + F ((2 : ℝ) • v - z)) : c * triVol S ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := by
  have p := Measure.measurePreserving_sub_left (volume : Measure R2d) ((2 : ℝ) • v)
  have em := (Homeomorph.subLeft ((2 : ℝ) • v)).measurableEmbedding
  have i2 : Integrable fun z => F ((2 : ℝ) • v - z) := (p.integrable_comp_emb em).2 hF
  have h2 := le_int S (hF.add i2) h
  simp only [Pi.add_apply] at h2
  rw [integral_add hF.integrableOn i2.integrableOn] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  rw [← p.setIntegral_preimage_emb em F (hull S')]
  exact setIntegral_mono_set i2.integrableOn (.of_forall fun z => h0 _) (.of_forall hv)
theorem co {p q : R2d} {r : ℝ} (h : dist p q ≤ r) : (q 0 - r ≤ p 0 ∧ p 0 ≤ q 0 + r) ∧ q 1 - r ≤ p 1 ∧ p 1 ≤ q 1 + r := by
  obtain ⟨h1, h2⟩ := LatK.abs_coord_le (p - q)
  rw [← dist_eq_norm, PiLp.sub_apply] at h1 h2
  have h1 := abs_le.1 (h1.trans h)
  have h2 := abs_le.1 (h2.trans h)
  exact by constructor <;> constructor <;> linarith
theorem height {v z : R2d} {k : ℕ} (h : z ∈ utri 0 v k) : z 1 ∈ Set.Icc (v 1 - √3 / 2) (v 1 + √3 / 2) := by
  have n : ∀ k, nbr 0 v k 1 ∈ Set.Icc (v 1 - √3 / 2) (v 1 + √3 / 2) := fun k => by
    have h1 := abs_le.1 (Zigzag.Ge.abs_sin_le k)
    rw [nbr, PiLp.add_apply, e_one_coord]
    constructor <;> linarith
  refine convexHull_min ?_ ((convex_Icc _ _).is_linear_preimage (f := fun z : R2d => z 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h
  rintro x (rfl | rfl | rfl)
  exacts [by constructor <;> linarith [Real.sqrt_nonneg 3], n _, n _]
def G (T K : ℝ) (v : R2d) : ℝ := if v 1 < 7 * √3 then 2 * ramp T K (-v 1) else 1
def er (T K : ℝ) (v : R2d) : ℝ := if -(T + 5) ≤ v 1 ∧ v 1 ≤ -(T - 2) then 28 / K else 0
theorem G_bd (T K : ℝ) (v : R2d) : 0 ≤ G T K v ∧ G T K v ≤ 2 := by
  unfold G
  split_ifs <;> constructor <;> linarith [ramp_nonneg T K (-v 1), ramp_le_one T K (-v 1)]
theorem one (hT : 0 ≤ T) (hK : 0 < K) (hD : IsDelaunay Y 𝒯) (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) {v d : R2d} (hv : v ∈ Y) (h4 : v 1 ≤ 7 * √3)
    (hA : ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S) (Fe : ∀ z : R2d, v 0 - 2 ≤ z 0 → z 0 ≤ v 0 + 2 → z 1 ≤ 7 * √3 → F z = ramp T K (-z 1))
    (lo : v 1 < -(T + 5) → ∃ θ, Match Y θ v 0) (hi : 5 < v 1 → Match Y 0 v 0 ∧ v ∈ unitLattice 0 0) {S S' : Finset R2d} (hS : S ∈ 𝒯) (hS' : S' ∈ 𝒯)
    (hE : Enters S v d) (hE' : Enters S' v (-d)) : √3 / 4 * G T K v + (exF S + exF S') - er T K v ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := by
  have q1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e0 : 0 ≤ er T K v := by unfold er; split_ifs <;> positivity
  unfold exF
  by_cases c : -(T + 5) ≤ v 1 ∧ v 1 ≤ 5
  · have low : ∀ x ≤ 2 - v 1, 1 - er T K v / 4 ≤ ramp T K x := fun x hx => by
      by_cases c2 : x ≤ T
      · rw [ramp_eq_one hK c2]
        linarith
      · refine le_trans ?_ (le_ramp hK (not_le.1 c2).le)
        rw [er, if_pos ⟨c.1, by linarith⟩, le_div_iff₀ hK, show (1 - 28 / K / 4) * K = K - 7 by field_simp; ring]
        linarith [c.1]
    have key : ∀ S ∈ 𝒯, v ∈ S → triVol S - er T K v / 2 ≤ ∫ z in hull S, F z := fun S hS hvS => by
      obtain ⟨a, b, c', h⟩ := hD.exists_triOf hS
      have d2 := fun t ht => (dist_eq_norm t a).symm.trans_le ((hA S hS hvS).dist_le_two ht h.ha)
      have h1 := (le_abs_self _).trans ((abs_cross_le (b - a) (c' - a)).trans (mul_le_mul (d2 b h.hb) (d2 c' h.hc) (norm_nonneg _) zero_le_two))
      have h2 : triVol S = cross (b - a) (c' - a) / 2 := h.triVol_eq_ori
      have h7 := le_int S (c := 1 - er T K v / 4) hF fun z hz => by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co ((hA S hS hvS).dist_le_two_of_mem hz (subset_convexHull ℝ _ hvS))
        rw [Fe z a1 a2 (by linarith)]
        exact low _ (by linarith)
      linarith [mul_le_mul_of_nonneg_left (show triVol S ≤ 2 by linarith) e0]
    linarith [key S hS hE.mem, key S' hS' hE'.mem, mul_le_mul_of_nonneg_left (G_bd T K v).2 (show 0 ≤ √3 / 4 by positivity)]
  · have site : ∀ θ, Match Y θ v 0 → (∀ k, ∀ z ∈ utri θ v k, G T K v ≤ F z + F ((2 : ℝ) • v - z)) →
        √3 / 4 * G T K v + (triVol S - √3 / 4 + (triVol S' - √3 / 4)) - er T K v ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := fun θ hm h5 => by
      obtain ⟨k, h6, h7⟩ := good hD hm hv hA hS hS' hE hE'
      have vo : ∀ (S : Finset R2d) (k : ℕ), hull S = utri θ v k → triVol S = √3 / 4 := fun S k h =>
        (congrArg (fun A => (volume A).toReal) h).trans (by simp only [volume_utri, ENNReal.toReal_ofReal (show 0 ≤ √3 / 4 by positivity)])
      have h8 := pair hF h0 (v := v) (S := S) (S' := S') (fun z hz => by
        rw [h7, Exchange.DTile.mem_utri_iff, show (2 : ℝ) • v - z - v = -(z - v) by module]
        rw [h6, Exchange.DTile.mem_utri_iff] at hz
        exact Exchange.DTile.neg_mem_utri hz) fun z hz => h5 k z (h6 ▸ hz)
      rw [vo S k h6] at h8
      rw [vo S k h6, vo S' _ h7]
      linarith
    have r2 : ∀ (z : R2d) (i : Fin 2), ((2 : ℝ) • v - z) i = 2 * v i - z i := fun _ _ => rfl
    have F2 : ∀ (θ : ℝ) (k : ℕ), ∀ z ∈ utri θ v k, (z 1 ≤ 7 * √3 → F z = ramp T K (-z 1)) ∧
        (2 * v 1 - z 1 ≤ 7 * √3 → F ((2 : ℝ) • v - z) = ramp T K (-(2 * v 1 - z 1))) ∧ v 1 - 1 ≤ z 1 ∧ z 1 ≤ v 1 + 1 := fun θ k z hz => by
      obtain ⟨⟨a1, a2⟩, a3⟩ := co (dist_le_of_mem_utri hz)
      exact ⟨Fe z (by linarith) (by linarith), Fe _ (by rw [r2]; linarith) (by rw [r2]; linarith), a3⟩
    by_cases c1 : v 1 ≤ 5
    · have c2 : v 1 < -(T + 5) := not_le.1 fun h => c ⟨h, c1⟩
      obtain ⟨θ, hm⟩ := lo c2
      refine site θ hm fun k z hz => ?_
      obtain ⟨g1, g2, a3, a4⟩ := F2 θ k z hz
      rw [G, if_pos (by linarith), g1 (by linarith), g2 (by linarith)]
      have b1 := le_ramp hK (T := T) (x := -z 1) (by linarith)
      have b2 := le_ramp hK (T := T) (x := -(2 * v 1 - z 1)) (by linarith)
      have b4 : 2 * ((T + K - -v 1) / K) = (T + K - -z 1) / K + (T + K - -(2 * v 1 - z 1)) / K := by ring
      have b3 : ramp T K (-v 1) ≤ max 0 ((T + K - -v 1) / K) := max_le_max le_rfl (min_le_right _ _)
      rcases le_max_iff.1 b3 with b3 | b3
      · linarith [ramp_nonneg T K (-z 1), ramp_nonneg T K (-(2 * v 1 - z 1))]
      · linarith
    · obtain ⟨hm, hvL⟩ := hi (not_le.1 c1)
      refine site 0 hm fun k z hz => ?_
      obtain ⟨g1, g2, a3, a4⟩ := F2 0 k z hz
      obtain ⟨a5, a6⟩ := height hz
      rw [ramp_eq_one hK (by linarith)] at g1 g2
      by_cases c3 : v 1 < 7 * √3
      · obtain ⟨n, hn⟩ := Zigzag.Ge.site_height hvL
        have hn1 : (n : ℝ) < 14 := by nlinarith
        have hn2 : (n : ℝ) ≤ 13 := by exact_mod_cast Int.lt_add_one_iff.1 (show n < 13 + 1 by exact_mod_cast hn1)
        have hn3 : v 1 ≤ 13 * (√3 / 2) := by rw [hn]; nlinarith
        rw [g1 (by linarith), g2 (by linarith)]
        linarith [(G_bd T K v).2]
      · rw [G, if_neg c3]
        rcases le_total (z 1) (v 1) with b | b
        · linarith [g1 (by linarith), h0 ((2 : ℝ) • v - z)]
        · linarith [g2 (by linarith), h0 z]
theorem rows {V : Finset R2d} (hT : 0 ≤ T) (hK : 0 < K) (h : ∀ p ∈ unitLattice 0 0, 0 < p 1 → s ≤ p 0 → p 0 ≤ s + N → p 1 ≤ 7 * √3 → p ∈ V) :
    27 * (N - 1) ≤ ∑ v ∈ V with 0 < v 1, G T K v := by
  classical
  have h3 : 0 < √3 := by positivity
  set φ : ℕ × ℕ → R2d := fun j => 0 + (((⌈s - (j.1 + 1) / 2⌉ + j.2 : ℤ) : ℝ) • e 0 + ((j.1 + 1 : ℤ) : ℝ) • e (0 + π / 3)) with hφ
  have e0 : ∀ i j, φ (i, j) 0 = ⌈s - (i + 1) / 2⌉ + j + (i + 1) / 2 := fun i j => by simp [hφ]; ring
  have e1 : ∀ i j, φ (i, j) 1 = (i + 1) * (√3 / 2) := fun i j => by simp [hφ]
  have hi : Set.InjOn φ (Finset.range 14 ×ˢ Finset.range ⌊N⌋₊ : Finset (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ - ⟨k, l⟩ - h
    obtain ⟨h1, h2⟩ := lat_coord_unique (add_left_cancel h)
    obtain rfl : i = k := by simpa using h2
    simpa using h1
  have hs : (Finset.range 14 ×ˢ Finset.range ⌊N⌋₊).image φ ⊆ V.filter fun v => 0 < v 1 := fun v hv => by
    obtain ⟨⟨i, j⟩, hj, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_product, Finset.mem_range] at hj
    have h6 : (i : ℝ) + 1 ≤ 14 := by exact_mod_cast hj.1
    have h7 := (Nat.le_floor_iff' j.succ_ne_zero).1 hj.2
    push_cast at h7
    have h8 : 0 < φ (i, j) 1 := by rw [e1]; positivity
    refine Finset.mem_filter.2 ⟨h _ ⟨_, _, rfl⟩ h8 ?_ ?_ (by rw [e1]; nlinarith), h8⟩ <;> rw [e0] <;>
      linarith [Int.le_ceil (s - ((i : ℝ) + 1) / 2), Int.ceil_lt_add_one (s - ((i : ℝ) + 1) / 2), j.cast_nonneg (α := ℝ)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun v _ _ => (G_bd T K v).1)
  have g : ∀ i j, G T K (φ (i, j)) = if i < 13 then 2 else 1 := fun i j => by
    rw [G, e1, ramp_eq_one hK (by nlinarith [show 0 ≤ ((i : ℝ) + 1) * (√3 / 2) by positivity]), mul_one]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact_mod_cast (show (i : ℝ) < 13 by nlinarith)
    · nlinarith [show (i : ℝ) < 13 by exact_mod_cast h]
  rw [Finset.sum_image hi, Finset.sum_product]
  simp only [g, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum, show ∑ i ∈ Finset.range 14, (if i < 13 then 2 else 1 : ℝ) = 27 by norm_num [Finset.sum_range_succ]]
  linarith [Nat.lt_floor_add_one N]
end Sk
open Sk
theorem skinCount : SkinCount := by
  classical
  refine ⟨20000, by norm_num, fun τ o X Y 𝒯 T K s N hT hK hN hX hY hD hC hP => ?_⟩
  have k0 : 0 < K := by linarith
  have q1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨d, -, hd⟩ := exists_genDir Y isOpen_univ Set.univ_nonempty
  set F := W T K (s - 6) (N + 12)
  have h0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _)
  have hFi : ∫ z, F z = (N + 12) * (T + K / 2 + 7 * √3) := W_int hT k0 (by linarith)
  have hF : Integrable F := .of_integral_ne_zero (by rw [hFi]; positivity)
  set V := Y.filter fun v => (s - 3 ≤ v 0 ∧ v 0 ≤ s + N + 3) ∧ -(T + K + 10) ≤ v 1 ∧ v 1 ≤ 7 * √3
  have mV : ∀ v, v ∈ V ↔ v ∈ Y ∧ (s - 3 ≤ v 0 ∧ v 0 ≤ s + N + 3) ∧ -(T + K + 10) ≤ v 1 ∧ v 1 ≤ 7 * √3 := fun v => Finset.mem_filter
  have bx : ∀ v ∈ V, ∀ y, dist y v ≤ 3 → (s - 20 ≤ y 0 ∧ y 0 ≤ s + N + 20) ∧ -(T + K + 20) ≤ y 1 ∧ y 1 ≤ 20 := fun v hv y hy => by
    obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := (mV v).1 hv
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co hy
    exact by constructor <;> constructor <;> linarith
  have adm : ∀ v ∈ V, ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S := fun v hv S hS hvS => hC.1 S hS ⟨v, subset_convexHull ℝ _ hvS, bx v hv v (by simp)⟩
  set c : Bool → R2d := fun b => cond b d (-d)
  have ht : ∀ v ∈ V, ∀ b, ∃ S ∈ 𝒯, Enters S v (c b) := fun v hv b => by
    refine (hD.exists_enters_iff (by cases b; exacts [hd.neg, hd]) ((mV v).1 hv).1).2 ⟨1 / (‖c b‖ + 1), by positivity, ?_⟩
    rw [← hD.cover]
    refine hC.2 (bx v hv _ (le_trans ?_ (by norm_num : (1 : ℝ) ≤ 3)))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  choose! t ht1 ht2 using ht
  have uq : ∀ S ∈ 𝒯, ∃ p₀ : R2d × Bool, Enters S p₀.1 (c p₀.2) ∧ ∀ v b, Enters S v (c b) → (v, b) = p₀ := fun S hS => by
    obtain ⟨_, _, _, h⟩ := hD.exists_triOf hS
    obtain ⟨v, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_enters h (hD.triple S hS).1 hd
    · exact ⟨(v, true), h1, by rintro w (_ | _) h4; exacts [absurd h4 (h3 w), by rw [h2 w h4]]⟩
    · exact ⟨(v, false), h1, by rintro w (_ | _) h4; exacts [by rw [h2 w h4], absurd h4 (h3 w)]⟩
  set 𝒮 := (V ×ˢ Finset.univ).image fun p : R2d × Bool => t p.1 p.2
  have m𝒮 : ∀ S ∈ 𝒮, ∃ v ∈ V, ∃ b, t v b = S := fun S hS => by
    obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hS
    exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, h⟩
  have sm : ∀ f : Finset R2d → ℝ, ∑ S ∈ 𝒮, f S = ∑ v ∈ V, (f (t v true) + f (t v false)) := fun f => by
    have inj : Set.InjOn (fun p : R2d × Bool => t p.1 p.2) (V ×ˢ Finset.univ : Finset (R2d × Bool)) := fun p hp q hq (hpq : t p.1 p.2 = t q.1 q.2) => by
      have hp := (Finset.mem_product.1 hp).1
      obtain ⟨p₀, -, h⟩ := uq _ (ht1 _ hp p.2)
      exact (h _ _ (ht2 _ hp p.2)).trans (h _ _ (hpq ▸ ht2 _ (Finset.mem_product.1 hq).1 q.2)).symm
    rw [Finset.sum_image inj, Finset.sum_product]
    simp only [Fintype.sum_bool]
  have tot := sum_int hD (𝒮 := 𝒮) (fun S hS => by obtain ⟨v, hv, b, rfl⟩ := m𝒮 S hS; exact ht1 v hv b) hF h0
  rw [sm, hFi] at tot
  have win : ∀ U : Set R2d, (∀ z ∈ U, (s ≤ z 0 ∧ z 0 ≤ s + N) ∧ -(T + 8) ≤ z 1 ∧ z 1 ≤ 8) → exIn 𝒯 U ≤ ∑ v ∈ V, (exF (t v true) + exF (t v false)) := fun U hU => by
    rw [← sm, exIn]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S hS _ => ?_
    · obtain ⟨hS, h⟩ := Finset.mem_filter.1 hS
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU _ h
      have hc := Cut.centroid_mem (hD.triple S hS).2.1
      have hA := hC.1 S hS ⟨_, hc, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      obtain ⟨p, hE, -⟩ := uq S hS
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co (hA.dist_le_two_of_mem (subset_convexHull ℝ _ hE.mem) hc)
      have hp : p.1 ∈ V := (mV _).2 ⟨(hD.triple S hS).1 hE.mem, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact Finset.mem_image.2 ⟨p, by simp [hp], hD.enters_unique (ht1 _ hp _) hS (ht2 _ hp _) hE⟩
    · obtain ⟨v, hv, b, rfl⟩ := m𝒮 S hS
      exact (adm v hv _ (ht1 v hv b) (ht2 v hv b).mem).exF_nonneg
  have on : ∀ v ∈ V, √3 / 4 * G T K v + (exF (t v true) + exF (t v false)) - er T K v ≤ (∫ z in hull (t v true), F z) + ∫ z in hull (t v false), F z := by
    intro v hv
    obtain ⟨hvY, ⟨h1, h2⟩, h3, h4⟩ := (mV v).1 hv
    have nr : ∀ y, dist y v ≤ 3 → _ := fun y hy => have h := bx v hv y hy; hP y h.1.1 h.1.2 h.2.1 h.2.2
    have mat : ∀ θ o, v ∈ unitLattice θ o → (∀ y, dist y v ≤ 3 → (y ∈ Y ↔ y ∈ unitLattice θ o)) → Match Y θ v 0 := fun θ o hv h => by
      rw [← unitLattice_eq_of_mem hv] at h
      exact ⟨by norm_num, fun y hy hd => ⟨y, (h y hd).1 hy, by simp⟩, fun x hx hd => ⟨x, (h x (by linarith)).2 hx, by simp⟩⟩
    have nv := (nr v (by simp)).2
    refine one hT k0 hD hF h0 hvY h4 (adm v hv) (fun z a1 a2 => W_eq k0 (by linarith) (by linarith))
      (fun c => ⟨τ, mat τ o (nv.1 hvY (by linarith)) fun y hy => ?_⟩) (fun c => ⟨mat 0 0 (nv.2 hvY (by linarith)) fun y hy => ?_, nv.2 hvY (by linarith)⟩)
      (ht1 v hv _) (ht1 v hv _) (ht2 v hv true) (ht2 v hv false) <;> obtain ⟨-, a3, a4⟩ := co hy <;> obtain ⟨b1, b2, b3⟩ := nr y hy
    · exact ⟨fun h => b2 h (by linarith), fun h => b1 (.inl ((hX.2.2 y (by linarith)).2 h))⟩
    · exact ⟨fun h => b3 h (by linarith), fun h => b1 (.inr ⟨h, by linarith⟩)⟩
  have ad : ∀ p : R2d, (p ∈ X ∨ p ∈ unitLattice 0 0 ∧ 0 < p 1) → s ≤ p 0 → p 0 ≤ s + N → -(T + K) ≤ p 1 → p 1 ≤ 7 * √3 → p ∈ V := fun p hp a1 a2 a3 a4 =>
    (mV p).2 ⟨(hP p (by linarith) (by linarith) (by linarith) (by linarith)).1 hp, ⟨by linarith, by linarith⟩, by linarith, a4⟩
  have cnt : 2 * ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) + 27 * (N - 1) ≤ ∑ v ∈ V, G T K v := by
    have h1 : strip X s N (T + K) = ((V.filter fun v => ¬ 0 < v 1).filter (· ∈ strip X s N (T + K)) : Finset R2d) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      refine ⟨fun h => ⟨⟨?_, (hX.2.1 p h.1).not_gt⟩, h⟩, fun h => h.2⟩
      exact ad p (.inl h.1) h.2.1 h.2.2.1.le h.2.2.2 ((hX.2.1 p h.1).trans (by positivity))
    rw [← Finset.sum_filter_add_sum_filter_not V fun v => 0 < v 1, h1, finsum_mem_coe_finset, Finset.mul_sum, add_comm]
    refine add_le_add (rows (s := s) hT k0 fun p hp a1 a2 a3 a4 => ad p (.inr ⟨hp, a1⟩) a2 a3 (by linarith) a4) ?_
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => (G_bd T K v).1)
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    rw [G, if_pos (by linarith)]
  have err : ∑ v ∈ V, er T K v ≤ 1200 * (N / K) + 9000 := by
    have h1 : ((V.filter fun v => -(T + 5) ≤ v 1 ∧ v 1 ≤ -(T - 2)).card : ℝ) ≤ 4 / 3 * ((N + 6 + 1) * (7 + 1)) := by
      refine card_rect_le (x₀ := s - 3) (y₀ := -(T + 5)) (hY.mono fun x hx => ((mV x).1 (Finset.mem_filter.1 hx).1).1) (by linarith) (by norm_num) fun x hx => ?_
      obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, ⟨h2, h3⟩, -⟩ := (mV x).1 hx
      exact ⟨⟨h2, by linarith⟩, hk.1, by linarith [hk.2]⟩
    unfold er
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [show 4 / 3 * ((N + 6 + 1) * (7 + 1)) * (28 / K) = 896 / 3 * (N / K) + 6272 / 3 * (1 / K) by ring]
    linarith [show 0 ≤ N / K by positivity, (div_le_one k0).2 hK]
  have h1 := (Finset.sum_le_sum on).trans tot
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left cnt (show 0 ≤ √3 / 4 by positivity)
  have h3 : 0 ≤ N / K := by positivity
  refine (win _ fun _ h => h).trans ?_
  rw [stretchCost]
  nlinarith
end
end E99Hoop.Slim.S12
end
