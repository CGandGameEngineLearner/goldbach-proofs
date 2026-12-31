import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailNear

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailNear

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTail

/-! ### Abstract Bivariate Sphere Splitting and Near-Scale Partition of Unity -/

/-- Abstract splitting of the sphere bivariate signed form across a finite sum plus remainder of continuous kernels. -/
private lemma sph_biv_sum_add {d N : ℕ} {ι : Type*} (x : Fin N → Sphere d) (s : Finset ι)
    (K_tot K_far : Sphere d → Sphere d → ℝ) (K_sh : ι → Sphere d → Sphere d → ℝ)
    (hK_eq : ∀ ζ η : Sphere d, K_tot ζ η = (∑ j ∈ s, K_sh j ζ η) + K_far ζ η)
    (hcont_sh : ∀ j ∈ s, Continuous (fun p : Sphere d × Sphere d => K_sh j p.1 p.2))
    (hcont_far : Continuous (fun p : Sphere d × Sphere d => K_far p.1 p.2)) :
    let F : (Sphere d → Sphere d → ℝ) → ℝ := fun K =>
      (∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) -
        (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d)
    F K_tot = (∑ j ∈ s, F (K_sh j)) + F K_far := by
  dsimp only
  simp_rw [hK_eq]
  have hs1 : ∑ i : Fin N, ∑ j : Fin N, ((∑ k ∈ s, K_sh k (x i) (x j)) + K_far (x i) (x j)) =
      (∑ k ∈ s, ∑ i : Fin N, ∑ j : Fin N, K_sh k (x i) (x j)) +
        ∑ i : Fin N, ∑ j : Fin N, K_far (x i) (x j) := by
    simp_rw [Finset.sum_add_distrib]; congr 1
    calc ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ s, K_sh k (x i) (x j)
        = ∑ i : Fin N, ∑ k ∈ s, ∑ j : Fin N, K_sh k (x i) (x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i : Fin N, ∑ j : Fin N, K_sh k (x i) (x j) :=
          Finset.sum_comm
  have hs2 : ∑ i : Fin N, ∫ η : Sphere d, ((∑ k ∈ s, K_sh k (x i) η) + K_far (x i) η) ∂(σ d) =
      (∑ k ∈ s, ∑ i : Fin N, ∫ η : Sphere d, K_sh k (x i) η ∂(σ d)) +
        ∑ i : Fin N, ∫ η : Sphere d, K_far (x i) η ∂(σ d) := by
    have hi : ∀ i : Fin N, ∫ η : Sphere d, ((∑ k ∈ s, K_sh k (x i) η) + K_far (x i) η) ∂(σ d) =
        (∑ k ∈ s, ∫ η : Sphere d, K_sh k (x i) η ∂(σ d)) +
          ∫ η : Sphere d, K_far (x i) η ∂(σ d) := fun i => by
      have hI_sh : ∀ k ∈ s, Integrable (fun η : Sphere d => K_sh k (x i) η) (σ d) :=
        fun k hk => continuous_integrable_sphere ((hcont_sh k hk).comp (continuous_const.prodMk continuous_id))
      have hI_far : Integrable (fun η : Sphere d => K_far (x i) η) (σ d) :=
        continuous_integrable_sphere (hcont_far.comp (continuous_const.prodMk continuous_id))
      rw [integral_add (integrable_finsetSum s hI_sh) hI_far, integral_finsetSum s hI_sh]
    simp_rw [hi, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  have hs3 : ∑ j : Fin N, ∫ ζ : Sphere d, ((∑ k ∈ s, K_sh k ζ (x j)) + K_far ζ (x j)) ∂(σ d) =
      (∑ k ∈ s, ∑ j : Fin N, ∫ ζ : Sphere d, K_sh k ζ (x j) ∂(σ d)) +
        ∑ j : Fin N, ∫ ζ : Sphere d, K_far ζ (x j) ∂(σ d) := by
    have hj : ∀ j : Fin N, ∫ ζ : Sphere d, ((∑ k ∈ s, K_sh k ζ (x j)) + K_far ζ (x j)) ∂(σ d) =
        (∑ k ∈ s, ∫ ζ : Sphere d, K_sh k ζ (x j) ∂(σ d)) +
          ∫ ζ : Sphere d, K_far ζ (x j) ∂(σ d) := fun j => by
      have hI_sh : ∀ k ∈ s, Integrable (fun ζ : Sphere d => K_sh k ζ (x j)) (σ d) :=
        fun k hk => continuous_integrable_sphere ((hcont_sh k hk).comp (continuous_id.prodMk continuous_const))
      have hI_far : Integrable (fun ζ : Sphere d => K_far ζ (x j)) (σ d) :=
        continuous_integrable_sphere (hcont_far.comp (continuous_id.prodMk continuous_const))
      rw [integral_add (integrable_finsetSum s hI_sh) hI_far, integral_finsetSum s hI_sh]
    simp_rw [hj, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  have hs4 : ∫ ζ : Sphere d, ∫ η : Sphere d, ((∑ k ∈ s, K_sh k ζ η) + K_far ζ η) ∂(σ d) ∂(σ d) =
      (∑ k ∈ s, ∫ ζ : Sphere d, ∫ η : Sphere d, K_sh k ζ η ∂(σ d) ∂(σ d)) +
        ∫ ζ : Sphere d, ∫ η : Sphere d, K_far ζ η ∂(σ d) ∂(σ d) := by
    have hζ : ∀ ζ : Sphere d, ∫ η : Sphere d, ((∑ k ∈ s, K_sh k ζ η) + K_far ζ η) ∂(σ d) =
        (∑ k ∈ s, ∫ η : Sphere d, K_sh k ζ η ∂(σ d)) +
          ∫ η : Sphere d, K_far ζ η ∂(σ d) := fun ζ => by
      have hI_sh : ∀ k ∈ s, Integrable (fun η : Sphere d => K_sh k ζ η) (σ d) :=
        fun k hk => continuous_integrable_sphere ((hcont_sh k hk).comp (continuous_const.prodMk continuous_id))
      have hI_far : Integrable (fun η : Sphere d => K_far ζ η) (σ d) :=
        continuous_integrable_sphere (hcont_far.comp (continuous_const.prodMk continuous_id))
      rw [integral_add (integrable_finsetSum s hI_sh) hI_far, integral_finsetSum s hI_sh]
    simp_rw [hζ]
    have hint_sh : ∀ k ∈ s, Integrable (fun ζ : Sphere d => ∫ η : Sphere d, K_sh k ζ η ∂(σ d)) (σ d) :=
      fun k hk => ((hcont_sh k hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hint_far : Integrable (fun ζ : Sphere d => ∫ η : Sphere d, K_far ζ η ∂(σ d)) (σ d) :=
      (hcont_far.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    rw [integral_add (integrable_finsetSum s hint_sh) hint_far, integral_finsetSum s hint_sh]
  rw [hs1, hs2, hs3, hs4]
  simp only [mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Near-scale smooth partition of unity on `Sphere d` into `≤ 22^d * (T / t)^d` chart tiles `χ_m`
(supported in `B(z_m, 4 d t / R)`) plus an outer piece `χ_out` (vanishing on `B(z0, 2 T / R)`). -/
private lemma near_pou_partition (d : ℕ) (hd : 2 ≤ d) :
    ∃ M_chi M_out : ℝ, 0 < M_chi ∧ 0 < M_out ∧
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T t : ℝ}, 0 < R → 1 ≤ t → t < T → T ≤ R / (64 * (d : ℝ)) →
        let z0 : Sphere d := restrictSphere U (e0 d)
        let r_t : ℝ := t / R
        let r_tile : ℝ := (4 * (d : ℝ)) * r_t
        ∃ (grid : Finset (Fin d → ℤ)) (χ_m : (Fin d → ℤ) → E d → ℝ)
          (z_m : (Fin d → ℤ) → Sphere d) (χ_out : E d → ℝ),
          (grid.card : ℝ) ≤ (22 : ℝ) ^ d * (T / t) ^ d ∧
          (∀ ζ : Sphere d, (∑ m ∈ grid, χ_m m ζ.1) + χ_out ζ.1 = 1) ∧
          (∀ m ∈ grid,
            ContDiff ℝ 2 (χ_m m) ∧
            (∀ y : E d, ‖y‖ ≤ 3 / 4 → χ_m m y = 0) ∧
            (∀ y : E d, r_tile < ‖y - (z_m m).1‖ → χ_m m y = 0) ∧
            (∀ y : E d, |χ_m m y| ≤ M_chi) ∧
            (∀ y : E d, ‖fderiv ℝ (χ_m m) y‖ ≤ M_chi * r_t⁻¹) ∧
            (∀ y : E d, ‖iteratedFDeriv ℝ 2 (χ_m m) y‖ ≤ M_chi * r_t ^ (-2 : ℝ))) ∧
          ContDiff ℝ 2 χ_out ∧
          (∀ y : E d, ‖y - z0.1‖ ≤ 2 * T / R → χ_out y = 0) ∧
          (∀ y : E d, |χ_out y| ≤ M_out) ∧
          (∀ y : E d, ‖fderiv ℝ χ_out y‖ ≤ M_out * r_t⁻¹) ∧
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ M_out * r_t ^ (-2 : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨θ, C_pb, hθ_cd, hθ_01, hθ_0, hθ_1, hθ1_bd, hθ2_bd, hCpb1, hpb⟩ := exists_pullback_cutoff_data d hd
  obtain ⟨θ_r, C_rc, _hθr_cd, _hθr_01, _hθr_0, _hθr_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  let M_phi : ℝ := (8 * C_pb) ^ d
  let M_chi : ℝ := C_pb * M_phi
  let M_out : ℝ := 4 * ((1 + C_rc) * (1 + M_chi))
  have hMphi_pos : 0 < M_phi := pow_pos (by linarith only [hCpb1]) d
  have hMchi_pos : 0 < M_chi := mul_pos (by linarith only [hCpb1]) hMphi_pos
  have hMout_pos : 0 < M_out := mul_pos (by norm_num) (mul_pos (by linarith only [hCrc_pos]) (by linarith only [hMchi_pos]))
  have h2_le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have h2ne : ((2 : ℕ) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by norm_num)
  refine ⟨M_chi, M_out, hMchi_pos, hMout_pos, fun U {R T t} hR_pos ht1 htT hTR => ?_⟩
  let z0 : Sphere d := restrictSphere U (e0 d)
  let r_t : ℝ := t / R
  let r_tile : ℝ := (4 * (d : ℝ)) * r_t
  have ht_pos : 0 < t := by linarith only [ht1]
  have hT_pos : 0 < T := by linarith only [ht1, htT]
  have hrt_pos : 0 < r_t := div_pos ht_pos hR_pos
  have ht_R16 : t ≤ R / 16 := by
    have h16 : (16 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
    exact htT.le.trans (hTR.trans (div_le_div_of_nonneg_left hR_pos.le (by norm_num) h16))
  have hrt_64d : r_t ≤ 1 / (64 * (d : ℝ)) := (div_le_iff₀ hR_pos).mpr (by
    rw [one_div, mul_comm, ← div_eq_mul_inv]; linarith only [htT, hTR])
  let m0 : ℕ := Nat.ceil (8 * T / t) + 2
  have hm0_ge : 8 * T / t ≤ (m0 : ℝ) - 1 := by
    have h1 : 8 * T / t ≤ (Nat.ceil (8 * T / t) : ℝ) := Nat.le_ceil _
    have h2 : (m0 : ℝ) = (Nat.ceil (8 * T / t) : ℝ) + 2 := by dsimp [m0]; push_cast; ring
    linarith only [h1, h2]
  have hm0_le : (2 * m0 : ℝ) ≤ 22 * (T / t) := by
    have hceil : (Nat.ceil (8 * T / t) : ℝ) < 8 * T / t + 1 := Nat.ceil_lt_add_one (by positivity)
    have hTt_ge1 : 1 ≤ T / t := (one_le_div ht_pos).mpr htT.le
    have h2 : (m0 : ℝ) = (Nat.ceil (8 * T / t) : ℝ) + 2 := by dsimp [m0]; push_cast; ring
    have h8 : 8 * T / t = 8 * (T / t) := by ring
    linarith only [hceil, hTt_ge1, h2, h8]
  let I_seg : Finset ℤ := Finset.Ico (-(m0 : ℤ)) (m0 : ℤ)
  let grid : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => I_seg
  have hgrid_card : (grid.card : ℝ) ≤ (22 : ℝ) ^ d * (T / t) ^ d := by
    have hI_card : I_seg.card = 2 * m0 := by dsimp [I_seg]; rw [Int.card_Ico]; omega
    have hg_card : grid.card = (2 * m0) ^ d := by
      dsimp [grid]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hI_card]
    rw [hg_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm0_le d
  let ψ1 : ℝ → ℝ := fun s => θ (s + 1) - θ s
  let Ψcov : ℝ → ℝ := fun s => θ (s + (m0 : ℝ) + 1) - θ (s - (m0 : ℝ) + 1)
  have htel_1d : ∀ s : ℝ, ∑ k ∈ I_seg, ψ1 (s - (k : ℝ)) = Ψcov s := fun s => by
    have hind : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        (θ (s - ((-(m0 : ℤ) + (j : ℤ)) : ℤ) + 1) - θ (s - ((-(m0 : ℤ) + (j : ℤ)) : ℤ))) =
        θ (s + (m0 : ℝ) + 1) - θ (s + (m0 : ℝ) + 1 - (n : ℝ)) := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
    have hbij : ∑ k ∈ I_seg, ψ1 (s - (k : ℝ)) =
        ∑ j ∈ Finset.range (2 * m0),
          (θ (s - ((-(m0 : ℤ) + (j : ℤ)) : ℤ) + 1) - θ (s - ((-(m0 : ℤ) + (j : ℤ)) : ℤ))) := by
      refine Finset.sum_bij (fun k _ => (k - (-(m0 : ℤ))).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨-(m0 : ℤ) + (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        have hkeq : (-(m0 : ℤ) + ((k - -(m0 : ℤ)).toNat : ℤ)) = k := by omega
        rw [hkeq]
    rw [hbij, hind (2 * m0)]; dsimp [Ψcov]; congr 2; push_cast; ring
  have h1d_bd : ∀ (c1 c2 : ℝ),
      let h : ℝ → ℝ := fun s => θ (s + c1) - θ (s + c2)
      ContDiff ℝ 2 h ∧ (∀ s, |h s| ≤ 2 * C_pb) ∧
      (∀ s, |deriv h s| ≤ 2 * C_pb) ∧ (∀ s, |deriv (deriv h) s| ≤ 2 * C_pb) := fun c1 c2 => by
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => θ (s + c1)) := hθ_cd.comp (contDiff_id.add contDiff_const)
    have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => θ (s + c2)) := hθ_cd.comp (contDiff_id.add contDiff_const)
    have hd1 : ∀ c s : ℝ, HasDerivAt (fun u : ℝ => θ (u + c)) (deriv θ (s + c)) s := fun c s => by
      have h := (hθ_cd.differentiable htop_ne (s + c)).hasDerivAt.comp s ((hasDerivAt_id s).add_const c)
      simpa [Function.comp_def] using h
    refine ⟨(hcd1.sub hcd2).of_le h2_le_top,
      fun s => by have h1 := hθ_01 (s + c1); have h2 := hθ_01 (s + c2); rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hCpb1],
      fun s => by
        have hsub := ((hd1 c1 s).sub (hd1 c2 s)).deriv
        have hfeq : (fun u : ℝ => θ (u + c1) - θ (u + c2)) = (fun u => θ (u + c1)) - (fun u => θ (u + c2)) := rfl
        rw [hfeq, hsub]
        exact (abs_sub _ _).trans (by linarith only [hθ1_bd (s + c1), hθ1_bd (s + c2)]),
      fun s => by
        have hfeq : (fun u : ℝ => θ (u + c1) - θ (u + c2)) = (fun u => θ (u + c1)) - (fun u => θ (u + c2)) := rfl
        have heq : deriv (fun u => θ (u + c1) - θ (u + c2)) = fun u => deriv θ (u + c1) - deriv θ (u + c2) :=
          funext fun u => by rw [hfeq, ((hd1 c1 u).sub (hd1 c2 u)).deriv]
        rw [heq]
        have hcd' : ContDiff ℝ 1 (deriv θ) := (contDiff_succ_iff_deriv.mp (hθ_cd.of_le h2_le_top)).2.2
        have ha : HasDerivAt (fun u : ℝ => deriv θ (u + c1)) (deriv (deriv θ) (s + c1)) s := by
          simpa [Function.comp_def] using
            ((hcd'.differentiable one_ne_zero (s + c1)).hasDerivAt.comp s ((hasDerivAt_id s).add_const c1))
        have hb : HasDerivAt (fun u : ℝ => deriv θ (u + c2)) (deriv (deriv θ) (s + c2)) s := by
          simpa [Function.comp_def] using
            ((hcd'.differentiable one_ne_zero (s + c2)).hasDerivAt.comp s ((hasDerivAt_id s).add_const c2))
        have hfeq2 : (fun u : ℝ => deriv θ (u + c1) - deriv θ (u + c2)) =
            (fun u => deriv θ (u + c1)) - (fun u => deriv θ (u + c2)) := rfl
        rw [hfeq2, (ha.sub hb).deriv]
        exact (abs_sub _ _).trans (by linarith only [hθ2_bd (s + c1), hθ2_bd (s + c2)])⟩
  let φ_m : (Fin d → ℤ) → Ed d → ℝ := fun m u => ∏ i : Fin d, ψ1 (u.ofLp i / t - (m i : ℝ))
  let Φ_cov : Ed d → ℝ := fun u => ∏ i : Fin d, Ψcov (u.ofLp i / t)
  have hsum_φ : ∀ u : Ed d, ∑ m ∈ grid, φ_m m u = Φ_cov u := fun u => by
    dsimp [Φ_cov, φ_m, grid]; symm
    have h1 : ∏ i ∈ (Finset.univ : Finset (Fin d)), ∑ k ∈ I_seg, ψ1 (u.ofLp i / t - (k : ℝ)) =
        ∑ m ∈ Fintype.piFinset (fun _ : Fin d => I_seg), ∏ i : Fin d, ψ1 (u.ofLp i / t - (m i : ℝ)) := by
      simpa [Fintype.piFinset] using
        (Finset.prod_univ_sum (t := fun _ : Fin d => I_seg) (f := fun i k => ψ1 (u.ofLp i / t - (k : ℝ))))
    rw [← h1]; exact Finset.prod_congr rfl fun i _ => (htel_1d (u.ofLp i / t)).symm
  have hφm_bd : ∀ m : Fin d → ℤ, ContDiff ℝ 2 (φ_m m) ∧
      (∀ u, |φ_m m u| ≤ M_phi) ∧ (∀ u, ‖fderiv ℝ (φ_m m) u‖ ≤ M_phi * t⁻¹) ∧
      (∀ u, ‖iteratedFDeriv ℝ 2 (φ_m m) u‖ ≤ M_phi * t ^ (-2 : ℝ)) := fun m => by
    have h := prod_coord_C2_bounds (d := d) (f := fun i s => θ (s + (1 - (m i : ℝ))) - θ (s + (-(m i : ℝ))))
      (K := 2 * C_pb) (t := t) (by linarith only [hCpb1]) ht_pos
      (fun i => (h1d_bd _ _).1) (fun i => (h1d_bd _ _).2.1) (fun i => (h1d_bd _ _).2.2.1) (fun i => (h1d_bd _ _).2.2.2)
    have heq : (fun u : Ed d => ∏ i : Fin d, (θ (u.ofLp i / t + (1 - (m i : ℝ))) - θ (u.ofLp i / t + (-(m i : ℝ))))) = φ_m m := by
      funext u; refine Finset.prod_congr rfl fun i _ => by dsimp [ψ1]; congr 1; congr 1; ring
    rw [heq, show 4 * (2 * C_pb) = 8 * C_pb by ring] at h; exact h
  have hΦcov_bd : ContDiff ℝ 2 Φ_cov ∧ (∀ u, |Φ_cov u| ≤ M_phi) ∧ (∀ u, ‖fderiv ℝ Φ_cov u‖ ≤ M_phi * t⁻¹) ∧
      (∀ u, ‖iteratedFDeriv ℝ 2 Φ_cov u‖ ≤ M_phi * t ^ (-2 : ℝ)) := by
    have h := prod_coord_C2_bounds (d := d) (f := fun _ s => θ (s + ((m0 : ℝ) + 1)) - θ (s + (1 - (m0 : ℝ))))
      (K := 2 * C_pb) (t := t) (by linarith only [hCpb1]) ht_pos
      (fun _ => (h1d_bd _ _).1) (fun _ => (h1d_bd _ _).2.1) (fun _ => (h1d_bd _ _).2.2.1) (fun _ => (h1d_bd _ _).2.2.2)
    have heq : (fun u : Ed d => ∏ i : Fin d, (θ (u.ofLp i / t + ((m0 : ℝ) + 1)) - θ (u.ofLp i / t + (1 - (m0 : ℝ))))) = Φ_cov := by
      funext u; refine Finset.prod_congr rfl fun i _ => by dsimp [Ψcov]; congr 2 <;> ring
    rw [heq, show 4 * (2 * C_pb) = 8 * C_pb by ring] at h; exact h
  let χ_ext : E d → ℝ := fun y =>
    1 - θ ((inner ℝ (U.symm y - (e0 d).1) (U.symm y - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))
  let η_rad : E d → ℝ := fun y => 1 - θ (((inner ℝ y y - 1) / r_t) ^ 2)
  let χ_m : (Fin d → ℤ) → E d → ℝ := fun m y =>
    if ‖U.symm y - (e0 d).1‖ < 1 / 4 then χ_ext y * η_rad y * φ_m m (R • eaChart0Inv d hd (U.symm y)) else 0
  let χ_cov : E d → ℝ := fun y =>
    if ‖U.symm y - (e0 d).1‖ < 1 / 4 then χ_ext y * η_rad y * Φ_cov (R • eaChart0Inv d hd (U.symm y)) else 0
  have hχ_sum : ∀ y : E d, ∑ m ∈ grid, χ_m m y = χ_cov y := fun y => by
    dsimp [χ_m, χ_cov]; split_ifs
    · rw [← Finset.mul_sum, hsum_φ]
    · simp
  have hχm_pb := fun m => hpb U hR_pos ht_pos ht_R16 hMphi_pos.le
    (hφm_bd m).1 (hφm_bd m).2.1 (hφm_bd m).2.2.1 (hφm_bd m).2.2.2
  have hχcov_pb := hpb U hR_pos ht_pos ht_R16 hMphi_pos.le
    hΦcov_bd.1 hΦcov_bd.2.1 hΦcov_bd.2.2.1 hΦcov_bd.2.2.2
  let r_in : ℝ := 2 * T / R
  have hrin_pos : 0 < r_in := div_pos (mul_pos zero_lt_two hT_pos) hR_pos
  obtain ⟨hρin_cd, hρin_01, hρin_0, hρin_1, hρin_d1, hρin_d2⟩ := hrad z0.1 (r := r_in) hrin_pos
  let ρ_in : E d → ℝ := fun y => θ_r ((inner ℝ (y - z0.1) (y - z0.1) - r_in ^ 2) / (3 * r_in ^ 2))
  let χ_out : E d → ℝ := fun y => ρ_in y * (1 - χ_cov y)
  have hχout_cd : ContDiff ℝ 2 χ_out := (hρin_cd.of_le h2_le_top).mul (contDiff_const.sub hχcov_pb.1)
  have hχout_bd : (∀ y, |χ_out y| ≤ M_out) ∧ (∀ y, ‖fderiv ℝ χ_out y‖ ≤ M_out * r_t⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ M_out * r_t ^ (-2 : ℝ)) := by
    have hrin_rt1 : r_in⁻¹ ≤ r_t⁻¹ := by
      rw [inv_le_inv₀ hrin_pos hrt_pos]; dsimp [r_in, r_t]; exact div_le_div_of_nonneg_right (by linarith only [htT, ht_pos]) hR_pos.le
    have hrin_rt2 : r_in ^ (-2 : ℝ) ≤ r_t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrin_pos.le, Real.rpow_neg hrt_pos.le,
        Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hrin_pos.le) hrin_rt1 2
    exact norm_iteratedFDeriv_mul_le_two (hρin_cd.of_le h2_le_top) (contDiff_const.sub hχcov_pb.1)
      (Bf := 1 + C_rc) (Bg := 1 + M_chi) (r := r_t) (by linarith only [hCrc_pos]) (by linarith only [hMchi_pos]) hrt_pos
      (fun y => by have h01 := hρin_01 y; rw [abs_of_nonneg h01.1]; linarith only [h01.2, hCrc_pos])
      (fun y => (hρin_d1 y).trans (calc C_rc * r_in⁻¹ ≤ C_rc * r_t⁻¹ := mul_le_mul_of_nonneg_left hrin_rt1 hCrc_pos.le
        _ ≤ (1 + C_rc) * r_t⁻¹ := mul_le_mul_of_nonneg_right (by linarith only) (inv_nonneg.mpr hrt_pos.le)))
      (fun y => (hρin_d2 y).trans (calc C_rc * r_in ^ (-2 : ℝ) ≤ C_rc * r_t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hrin_rt2 hCrc_pos.le
        _ ≤ (1 + C_rc) * r_t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith only) (Real.rpow_nonneg hrt_pos.le _)))
      (fun y => (abs_sub _ _).trans (by rw [abs_one]; linarith only [hχcov_pb.2.2.2.2.1 y]))
      (fun y => by
        have hfd : fderiv ℝ (fun z => 1 - χ_cov z) y = -fderiv ℝ χ_cov y := by
          have h1 := ((hasFDerivAt_const (1 : ℝ) y).sub (hχcov_pb.1.differentiable h2ne y).hasFDerivAt).fderiv
          have hfeq : (fun z : E d => (1 : ℝ) - χ_cov z) = (fun _ : E d => (1 : ℝ)) - χ_cov := rfl
          rw [hfeq]; simpa only [zero_sub] using h1
        rw [hfd, norm_neg]
        exact (hχcov_pb.2.2.2.2.2.1 y).trans (mul_le_mul_of_nonneg_right (by linarith only) (inv_nonneg.mpr hrt_pos.le)))
      (fun y => by
        have hd2 : iteratedFDeriv ℝ 2 (fun z => 1 - χ_cov z) y = -iteratedFDeriv ℝ 2 χ_cov y := by
          have h1 := iteratedFDeriv_sub_apply (f := fun _ : E d => (1 : ℝ)) (g := χ_cov) (x := y) (i := 2) contDiffAt_const hχcov_pb.1.contDiffAt
          have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (1 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
          have hfeq : (fun z : E d => (1 : ℝ) - χ_cov z) = (fun _ : E d => (1 : ℝ)) - χ_cov := rfl
          rw [hfeq, h1, h0, zero_sub]
        rw [hd2, norm_neg]
        exact (hχcov_pb.2.2.2.2.2.2 y).trans (mul_le_mul_of_nonneg_right (by linarith only) (Real.rpow_nonneg hrt_pos.le _)))
  have hpart_sph : ∀ ζ : Sphere d, (∑ m ∈ grid, χ_m m ζ.1) + χ_out ζ.1 = 1 := fun ζ => by
    rw [hχ_sum ζ.1]; dsimp only [χ_out]
    by_cases hclose : ‖ζ.1 - z0.1‖ ≤ 4 * T / R
    · have hU_close : ‖U.symm ζ.1 - (e0 d).1‖ ≤ 4 * T / R := by
        have h1 : ‖ζ.1 - z0.1‖ = ‖U.symm ζ.1 - (e0 d).1‖ := by
          change ‖ζ.1 - U (e0 d).1‖ = _; rw [← U.symm.norm_map, map_sub, U.symm_apply_apply]
        linarith only [hclose, h1]
      have h10 : ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 10 := by
        have h1 : 4 * T / R ≤ 4 / (64 * (d : ℝ)) := by
          rw [div_le_div_iff₀ hR_pos (mul_pos (by norm_num) hd_pos)]
          have hmul := (le_div_iff₀ (mul_pos (by norm_num) hd_pos)).mp hTR
          linarith only [hmul]
        have h2 : 4 / (64 * (d : ℝ)) ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hd_pos) (by norm_num)]; linarith only [hd2]
        linarith only [hU_close, h1, h2]
      rw [show χ_cov ζ.1 = Φ_cov (R • eaChart0Inv d hd (U.symm ζ.1)) from hχcov_pb.2.1 ζ h10]
      have h14 : ‖U.symm ζ.1 - EuclideanSpace.single 0 1‖ ≤ 1 / 4 := by
        change ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 4; linarith only [h10]
      have hinv := eaChart0_eaChart0Inv d hd (by rw [U.symm.norm_map, norm_sphere_val ζ]) h14
      have hbi := (eaChart0_bilipschitz d hd (eaChart0Inv d hd (U.symm ζ.1))
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv.2) (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).1
      rw [sub_zero, hinv.1, eaChart0_zero] at hbi
      have hRg_le : ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ ≤ 8 * T := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        have h2 : ‖eaChart0Inv d hd (U.symm ζ.1)‖ ≤ 8 * T / R := by
          change (1 / 2) * ‖eaChart0Inv d hd (U.symm ζ.1)‖ ≤ ‖U.symm ζ.1 - (e0 d).1‖ at hbi
          have h8 : 2 * (4 * T / R) = 8 * T / R := by ring
          linarith only [hbi, hU_close, h8]
        have := mul_le_mul_of_nonneg_left h2 hR_pos.le; rwa [mul_div_cancel₀ _ hR_pos.ne'] at this
      have hΦ1 : Φ_cov (R • eaChart0Inv d hd (U.symm ζ.1)) = 1 := by
        dsimp [Φ_cov]; refine Finset.prod_eq_one fun i _ => ?_
        let s : ℝ := (R • eaChart0Inv d hd (U.symm ζ.1)).ofLp i / t
        have hci0 : |(R • eaChart0Inv d hd (U.symm ζ.1)).ofLp i| ≤ ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ := by
          have h := PiLp.norm_apply_le (R • eaChart0Inv d hd (U.symm ζ.1)) i
          rwa [Real.norm_eq_abs] at h
        have hci : |(R • eaChart0Inv d hd (U.symm ζ.1)).ofLp i| ≤ 8 * T := hci0.trans hRg_le
        have hdiv : |s| ≤ (m0 : ℝ) - 1 := by
          dsimp only [s]; rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          have hm0' := (div_le_iff₀ ht_pos).mp hm0_ge
          linarith only [hci, hm0']
        have h1s : 1 ≤ s + (m0 : ℝ) + 1 := by linarith only [(abs_le.mp hdiv).1]
        have h0s : s - (m0 : ℝ) + 1 ≤ 0 := by linarith only [(abs_le.mp hdiv).2]
        change θ (s + (m0 : ℝ) + 1) - θ (s - (m0 : ℝ) + 1) = 1
        rw [hθ_1 _ h1s, hθ_0 _ h0s, sub_zero]
      rw [hΦ1, sub_self, mul_zero, add_zero]
    · push Not at hclose
      have h2rin : 2 * r_in ≤ ‖ζ.1 - z0.1‖ := by
        have heq : 2 * r_in = 4 * T / R := by dsimp [r_in]; ring
        linarith only [heq, hclose]
      rw [show ρ_in ζ.1 = 1 from hρin_1 ζ.1 h2rin, one_mul, add_sub_cancel]
  let u_m : (Fin d → ℤ) → Ed d := fun m => WithLp.toLp 2 fun i : Fin d => (m i : ℝ) * r_t
  let z_m : (Fin d → ℤ) → Sphere d := fun m => eaUnitSphere d hd U (u_m m)
  refine ⟨grid, χ_m, z_m, χ_out, hgrid_card, hpart_sph, fun m hm => ?_, hχout_cd,
    fun y hy => by dsimp only [χ_out]; rw [show ρ_in y = 0 from hρin_0 y hy, zero_mul],
    hχout_bd.1, hχout_bd.2.1, hχout_bd.2.2⟩
  have hum_11 : ‖u_m m‖ ≤ 11 / 64 := by
    have hcoord : ∀ i : Fin d, |(m i : ℝ) * r_t| ≤ (m0 : ℝ) * r_t := fun i => by
      have hmi : m i ∈ I_seg := (Fintype.mem_piFinset.mp hm) i
      rw [Finset.mem_Ico] at hmi; rw [abs_mul, abs_of_pos hrt_pos]
      refine mul_le_mul_of_nonneg_right ?_ hrt_pos.le
      rw [abs_le]; constructor
      · exact_mod_cast (by omega : -(m0 : ℤ) ≤ m i)
      · exact_mod_cast (by omega : m i ≤ (m0 : ℤ))
    have hsq : ‖u_m m‖ ^ 2 ≤ (d : ℝ) * ((m0 : ℝ) * r_t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(m i : ℝ) * r_t‖ ^ 2 ≤ ∑ _i : Fin d, ((m0 : ℝ) * r_t) ^ 2 :=
            Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (d : ℝ) * ((m0 : ℝ) * r_t) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h11 : (d : ℝ) * ((m0 : ℝ) * r_t) ≤ 11 / 64 := by
      have h1 : (m0 : ℝ) * r_t ≤ 11 * (T / R) := by
        have hm0' : (m0 : ℝ) ≤ 11 * (T / t) := by linarith only [hm0_le]
        calc (m0 : ℝ) * r_t ≤ (11 * (T / t)) * (t / R) := mul_le_mul_of_nonneg_right hm0' hrt_pos.le
          _ = 11 * (T / R) := by field_simp [ht_pos.ne']
      have h2 : (d : ℝ) * (T / R) ≤ 1 / 64 := by
        rw [mul_div_assoc', div_le_iff₀ hR_pos]
        have hmul := (le_div_iff₀ (mul_pos (by norm_num) hd_pos)).mp hTR
        linarith only [hmul]
      have h3 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      calc (d : ℝ) * ((m0 : ℝ) * r_t) ≤ (d : ℝ) * (11 * (T / R)) := h3
        _ = 11 * ((d : ℝ) * (T / R)) := by ring
        _ ≤ 11 * (1 / 64) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 11 / 64 := by ring
    have hsq2 : ‖u_m m‖ ^ 2 ≤ (11 / 64 : ℝ) ^ 2 := by
      have hle1 : (d : ℝ) * ((m0 : ℝ) * r_t) ^ 2 ≤ ((d : ℝ) * ((m0 : ℝ) * r_t)) ^ 2 := by
        rw [mul_pow (d : ℝ)]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _)
      exact (hsq.trans hle1).trans (pow_le_pow_left₀ (by positivity) h11 2)
    have hsq3 := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 64)] at hsq3
  have hzm_val : (z_m m).1 = U (eaChart0 d hd (u_m m)) := eaUnitSphere_val_of_le d hd U (by linarith only [hum_11])
  have hχm_supp : ∀ y : E d, r_tile < ‖y - (z_m m).1‖ → χ_m m y = 0 := fun y hy => by
    by_contra hne
    obtain ⟨h15, hrad_lt, hφ_ne⟩ := (hχm_pb m).2.2.2.1 y hne
    let xU : E d := U.symm y
    have hxU_norm : ‖xU‖ = ‖y‖ := U.symm.norm_map y
    have hxU0 : (4 / 5 : ℝ) < xU.ofLp 0 := by
      have h1 := PiLp.norm_apply_le (xU - (e0 d).1) (0 : Fin (d + 1))
      have he0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
      have h15' : ‖xU - (e0 d).1‖ < 1 / 5 := h15
      have h1' : |xU.ofLp 0 - 1| ≤ ‖xU - (e0 d).1‖ := by simpa [he0, Real.norm_eq_abs] using h1
      linarith only [(abs_lt.mp (h1'.trans_lt h15')).1]
    have hdiff_u : ‖eaChart0Inv d hd xU - u_m m‖ ≤ (d : ℝ) * r_t := by
      have hcoord_diff : ∀ i : Fin d, |(eaChart0Inv d hd xU).ofLp i - (u_m m).ofLp i| < r_t := fun i => by
        let s_i : ℝ := R * (eaChart0Inv d hd xU).ofLp i / t - (m i : ℝ)
        dsimp [φ_m] at hφ_ne
        have hne_i : ψ1 s_i ≠ 0 :=
          fun h0 => hφ_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        have hlt1 : |s_i| < 1 := by
          by_contra hge; push Not at hge; apply hne_i; dsimp only [ψ1]
          rcases le_abs.mp hge with h | h
          · rw [hθ_1 _ (by linarith only [h]), hθ_1 _ (by linarith only [h]), sub_self]
          · rw [hθ_0 _ (by linarith only [h]), hθ_0 _ (by linarith only [h]), sub_self]
        have hEq : s_i = ((eaChart0Inv d hd xU).ofLp i - (u_m m).ofLp i) / r_t := by
          dsimp only [s_i, u_m, r_t]; field_simp [ht_pos.ne', hR_pos.ne']
        rwa [hEq, abs_div, abs_of_pos hrt_pos, div_lt_one hrt_pos] at hlt1
      have hsq : ‖eaChart0Inv d hd xU - u_m m‖ ^ 2 ≤ (d : ℝ) * r_t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(eaChart0Inv d hd xU).ofLp i - (u_m m).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin d, r_t ^ 2 := Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff i).le 2
          _ = (d : ℝ) * r_t ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq2 : ‖eaChart0Inv d hd xU - u_m m‖ ^ 2 ≤ ((d : ℝ) * r_t) ^ 2 := by
        rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hd1]) (sq_nonneg _))
      have hsq3 := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hd_pos.le hrt_pos.le)] at hsq3
    have hdrt : (d : ℝ) * r_t ≤ 1 / 64 := by
      have h1 := mul_le_mul_of_nonneg_left hrt_64d hd_pos.le
      have hEq : (d : ℝ) * (1 / (64 * (d : ℝ))) = 1 / 64 := by field_simp [hd_pos.ne']
      linarith only [h1, hEq]
    have hgy_le : ‖eaChart0Inv d hd xU‖ ≤ 1 / 2 := by
      have htr := norm_sub_le (eaChart0Inv d hd xU - u_m m) (-(u_m m))
      simp only [sub_neg_eq_add, norm_neg, sub_add_cancel] at htr; linarith only [htr, hdiff_u, hdrt, hum_11]
    have hxU_ea := norm_sub_eaChart0_eaChart0Inv_lt hd hrt_pos hxU0 hgy_le (by rwa [hxU_norm])
    have hbi := (eaChart0_bilipschitz d hd (eaChart0Inv d hd xU)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hgy_le) (u_m m)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith only [hum_11] : ‖u_m m‖ ≤ 1 / 2))).2
    have hyz : ‖y - (z_m m).1‖ = ‖xU - eaChart0 d hd (u_m m)‖ := by
      rw [hzm_val]; dsimp [xU]; rw [← U.symm.norm_map, map_sub, U.symm_apply_apply]
    have htri := norm_sub_le_norm_sub_add_norm_sub xU (eaChart0 d hd (eaChart0Inv d hd xU)) (eaChart0 d hd (u_m m))
    dsimp [r_tile] at hy
    have h2d : (2 : ℝ) * ((d : ℝ) * r_t) + 2 * r_t ≤ 4 * (d : ℝ) * r_t := by
      have hrt_le : r_t ≤ (d : ℝ) * r_t := le_mul_of_one_le_left hrt_pos.le hd1
      linarith only [hrt_le, hrt_pos]
    linarith only [hy, htri, hxU_ea, hbi, hdiff_u, hyz, h2d]
  exact ⟨(hχm_pb m).1, (hχm_pb m).2.2.1, hχm_supp,
    (hχm_pb m).2.2.2.2.1, (hχm_pb m).2.2.2.2.2.1, (hχm_pb m).2.2.2.2.2.2⟩

/-! ### Near-Scale Single-Shell Bound and Full Tail Bound -/

private lemma B_sph_shell_near_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_near > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T t B : ℝ}, 1 ≤ t → t < T → T ≤ R_scale d N / (64 * (d : ℝ)) → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
          |B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
            (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))))| ≤
            C_near * B * T ^ d / t := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨M_sh, hMsh_pos, hH_sh⟩ := shell_H_sphere_bounds d hd
  obtain ⟨C_sgc, hCsgc_pos, hCsgc⟩ := sphere_gauss_count_bound d hd (c_g := 32) (by norm_num)
  obtain ⟨C_sgc1024, hCsgc1024_pos, hCsgc1024⟩ := sphere_gauss_count_bound d hd (c_g := 1024) (by norm_num)
  obtain ⟨C_v, hCv_pos, hvExt_ex⟩ := exists_vExt d hd
  obtain ⟨M_chi, M_out, hMchi_pos, hMout_pos, hpou⟩ := near_pou_partition d hd
  obtain ⟨K_cap, hKcap_pos, hcap_ex⟩ := exists_cap_cutoff_32_74 d
  obtain ⟨Cs1, hCs1_pos, hCs1⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Cs2, hCs2_pos, hCs2⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Cs3, hCs3_pos, hCs3⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Cs4, hCs4_pos, hCs4⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 4 hs_pos
  obtain ⟨Cs5, hCs5_pos, hCs5⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 5 hs_pos
  obtain ⟨Cs, hCs_pos, hCs_all⟩ : ∃ Cs > 0, ∀ {t : ℝ}, 0 < t → ∀ k ≤ 5, 1 ≤ k →
      ∀ z : E d, ‖iteratedFDeriv ℝ k (shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))) z‖ ≤
        Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)) := by
    refine ⟨max Cs1 (max Cs2 (max Cs3 (max Cs4 Cs5))), by positivity, fun {t} ht k hk1 hk2 z => ?_⟩
    interval_cases k
    · exact (hCs1 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs2 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs3 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs4 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs5 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
  have hgp2 : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 256) ≤ 256 := fun u _ => by
    have h1 : 1 + u ^ 2 / 256 ≤ Real.exp (u ^ 2 / 256) := by linarith [Real.add_one_le_exp (u ^ 2 / 256)]
    have h2 : Real.exp (-(u ^ 2) / 256) ≤ (1 + u ^ 2 / 256)⁻¹ := by rw [neg_div, Real.exp_neg]; exact inv_anti₀ (by positivity) h1
    calc u ^ 2 * Real.exp (-(u ^ 2) / 256) ≤ u ^ 2 * (1 + u ^ 2 / 256)⁻¹ := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      _ = u ^ 2 / (1 + u ^ 2 / 256) := (div_eq_mul_inv _ _).symm
      _ ≤ 256 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  let r_mul : ℝ := 4 * (d : ℝ)
  let B_tile1 : ℝ := C12 * (256 * ((r_mul ^ 2 * M_sh) * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * (r_mul * C_v))))) * (2 * r_mul) ^ (d - 1)
  let K_h2 : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C12 * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * Cs * Real.exp (r_mul ^ 2 / 8))) * (2 * r_mul) ^ (d - 1)
  let B_tile2 : ℝ := C_sgc * (4 * K_h2 * (8 * C_v))
  let K_o : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C_sgc1024 * (4 * M_out * Cs) * (4 * 256)
  let B_out_c : ℝ := C12 * (4 * K_o * (4 * K_cap * (4 * C_v))) * (4 : ℝ) ^ (d - 1)
  let C_near : ℝ := ((d + 1 : ℕ) : ℝ) * ((22 : ℝ) ^ d * (B_tile1 + B_tile2) + B_out_c)
  have hBtile_nn : 0 ≤ B_tile1 + B_tile2 := by positivity
  have h2_le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  refine ⟨C_near, by positivity, fun {N} hN {x} hx U {T t B} ht1 htT hTR hB {w} hw hw_supp hw0 hw1 hw2 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith only [ht1]
  have hT_pos : 0 < T := by linarith only [ht1, htT]
  have hT_R16 : T ≤ R / 16 := by
    have h16 : (16 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
    exact hTR.trans (div_le_div_of_nonneg_left hR_pos.le (by norm_num) h16)
  have ht_R16 : t ≤ R / 16 := by linarith only [htT, hT_R16]
  have hrtile_14 : r_mul * (t / R) ≤ 1 / 4 := by
    have hrt_64d : t / R ≤ 1 / (64 * (d : ℝ)) := (div_le_iff₀ hR_pos).mpr (by
      rw [one_div, mul_comm, ← div_eq_mul_inv]; linarith only [htT, hTR])
    dsimp only [r_mul]
    have h1 := mul_le_mul_of_nonneg_left hrt_64d (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_pos.le)
    have h2 : 4 * (d : ℝ) * (1 / (64 * (d : ℝ))) = 1 / 16 := by field_simp [hd_pos.ne']; ring
    linarith only [h1, h2]
  obtain ⟨vExt, hvExt_cd, hvExt_eq, hv0, hv1, hv2⟩ :=
    hvExt_ex U hR_pos hT_pos hT_R16 hB (hw.of_le h2_le_top) hw_supp hw0 hw1 hw2
  let f := shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have h2t_pos : 0 < 2 * t := by linarith only [ht_pos]
    refine shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos h2t_pos _) ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2t_pos.le, Real.rpow_neg ht_pos.le,
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos ht_pos 2) (pow_le_pow_left₀ ht_pos.le (show t ≤ 2 * t by linarith only [ht_pos]) 2)
  let g_a : Fin (d + 1) → E d → E d → ℝ := fun a y η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
  let v_a : Fin (d + 1) → E d → ℝ := fun a y => (vExt y).ofLp a
  rw [B_sph_smooth_coord_decomp hd x hf_cd hvExt_cd.continuous hvExt_eq]
  let z0 : Sphere d := restrictSphere U (e0 d)
  obtain ⟨grid, χ_m, z_m, χ_out, hgrid_card, hpart_sph, hχm_all, hχout_cd, hχout_0, hχout0, hχout1, hχout2⟩ :=
    hpou U hR_pos ht1 htT hTR
  obtain ⟨χ_cap, hχc_cd, hχc_1, hχc_0, hχc0, hχc1, hχc2⟩ :=
    hcap_ex z0 (r := (7 / 4 : ℝ) * T / R) (div_pos (mul_pos (by norm_num) hT_pos) hR_pos)
  have hχc_one_32 : ∀ ζ : Sphere d, ‖ζ.1 - z0.1‖ ≤ (3 / 2 : ℝ) * T / R → χ_cap ζ.1 = 1 := fun ζ hζ =>
    hχc_1 ζ.1 (hζ.trans_eq (by ring))
  have ha_bd : ∀ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)| ≤
      ((22 : ℝ) ^ d * (B_tile1 + B_tile2) + B_out_c) * B * T ^ d / t := fun a => by
    have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
    have hTR_pos : 0 < T / R := div_pos hT_pos hR_pos
    obtain ⟨hva_cd, hva0, hva1, hva2⟩ := vExt_coord_deriv_bounds hvExt_cd hTR_pos hv0 hv1 hv2 a
    have hva_supp : ∀ ζ : Sphere d, (3 / 2 : ℝ) * T / R < ‖ζ.1 - z0.1‖ → v_a a ζ.1 = 0 := fun ζ hζ => by
      dsimp [v_a]; rw [hvExt_eq ζ, eaMicroPush_zero_of_dist_gt_three_halves hd U hR_pos hT_pos hT_R16 hw_supp hζ]; simp
    have hcont_m : ∀ (χ' : E d → ℝ), Continuous χ' →
        Continuous (fun p : Sphere d × Sphere d => χ' p.1.1 * g_a a p.1.1 p.2.1 * (v_a a p.1.1 - v_a a p.2.1)) :=
      fun χ' hχ' => ((hχ'.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hsg.2.2.1.comp (continuous_subtype_val.prodMap continuous_subtype_val))).mul
        ((hva_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub
          (hva_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    have hBloc_split : B_loc d N x (fun _ => 1) (v_a a) (g_a a) =
        (∑ m ∈ grid, B_loc d N x (χ_m m) (v_a a) (g_a a)) + B_loc d N x χ_out (v_a a) (g_a a) := by
      unfold B_loc
      exact sph_biv_sum_add x grid
        (fun ζ η => 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1))
        (fun ζ η => χ_out ζ.1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1))
        (fun m ζ η => χ_m m ζ.1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1))
        (fun ζ η => by rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul, hpart_sph ζ])
        (fun m hm => hcont_m (χ_m m) (hχm_all m hm).1.continuous)
        (hcont_m χ_out hχout_cd.continuous)
    obtain ⟨hH_cd, hH0, hH1, hH2⟩ := hH_sh hN hx ht1 ht_R16 a
    have htile_bd : ∀ m ∈ grid, |B_loc d N x (χ_m m) (v_a a) (g_a a)| ≤ (B_tile1 + B_tile2) * B * t ^ (d - 1) := fun m hm => by
      obtain ⟨hχ_cd, hχ_ball, hχ_supp, hχ0, hχ1, hχ2⟩ := hχm_all m hm
      rw [B_loc_split_center x (χ_m m) (v_a a) (g_a a) (v_a a (z_m m).1) hχ_cd.continuous hva_cd.continuous hsg.2.2.1]
      have h1 := near_tile_half1_bound hd hN hx hC12_pos hMsh_pos hMchi_pos hCv_pos
        ht1 htT hB (by dsimp only [r_mul]; linarith only [hd2]) hC12
        hH_cd hχ_cd hva_cd hχ_ball hrtile_14 hχ_supp hH0 hH1 hH2 hχ0 hχ1 hχ2 hva1 hva2
      have h2 := near_tile_half2_bound hd hN hx hC12_pos hCsgc_pos hCs_pos hMchi_pos hCv_pos
        ht1 htT ht_R16 hB (by dsimp only [r_mul]; linarith only [hd2]) hrtile_14
        hC12 hCsgc
        hf_cd (hCs_all ht_pos) a hχ_cd hva_cd hχ_supp hχ0 hχ1 hχ2 hva1 hva2
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [B_tile1, B_tile2, K_h2]; ring))
    have hout := near_outer_bound hd hN hx hC12_pos hCsgc1024_pos hCs_pos hCv_pos (by norm_num : (0 : ℝ) < 256)
      hMout_pos hKcap_pos ht1 htT hT_R16 hB hgp2
      hC12 hCsgc1024
      hf_cd (hCs_all ht_pos) a hχout_cd hχc_cd hva_cd
      hχout_0 hχout0 hχout1 hχout2 hχc_one_32 (fun y hy => hχc_0 y hy.le) hχc0 hχc1 hχc2 hva_supp hva0 hva1 hva2
    rw [hBloc_split]
    refine (abs_add_le _ _).trans ?_
    have hsum_t : |∑ m ∈ grid, B_loc d N x (χ_m m) (v_a a) (g_a a)| ≤ (22 : ℝ) ^ d * (B_tile1 + B_tile2) * B * T ^ d / t := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ grid, |B_loc d N x (χ_m m) (v_a a) (g_a a)|
          ≤ ∑ _m ∈ grid, ((B_tile1 + B_tile2) * B * t ^ (d - 1)) := Finset.sum_le_sum htile_bd
        _ = (grid.card : ℝ) * ((B_tile1 + B_tile2) * B * t ^ (d - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((22 : ℝ) ^ d * (T / t) ^ d) * ((B_tile1 + B_tile2) * B * t ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hgrid_card (mul_nonneg (mul_nonneg hBtile_nn hB) (pow_nonneg ht_pos.le (d - 1)))
        _ = (22 : ℝ) ^ d * (B_tile1 + B_tile2) * B * T ^ d / t := by
            rw [div_pow]
            have hpow : t ^ d = t * t ^ (d - 1) := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
            rw [hpow]; field_simp [ht_pos.ne', (pow_pos ht_pos (d - 1)).ne']
    calc |∑ m ∈ grid, B_loc d N x (χ_m m) (v_a a) (g_a a)| + |B_loc d N x χ_out (v_a a) (g_a a)|
        ≤ (22 : ℝ) ^ d * (B_tile1 + B_tile2) * B * T ^ d / t + B_out_c * B * T ^ d / t := add_le_add hsum_t hout
      _ = ((22 : ℝ) ^ d * (B_tile1 + B_tile2) + B_out_c) * B * T ^ d / t := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)|
      ≤ ∑ _a : Fin (d + 1), (((22 : ℝ) ^ d * (B_tile1 + B_tile2) + B_out_c) * B * T ^ d / t) := Finset.sum_le_sum fun a _ => ha_bd a
    _ = C_near * B * T ^ d / t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [C_near]; ring

/-- Dyadic step count `J` satisfying `R / 32 ≤ 2^J * L ≤ R / 16` for `0 < L ≤ R / 32`. -/
private lemma exists_dyadic_tail_J {R L : ℝ} (hR_pos : 0 < R) (hL_pos : 0 < L) (hL_R32 : L ≤ R / 32) :
    ∃ J : ℕ, R / 32 ≤ (2 : ℝ) ^ J * L ∧ (2 : ℝ) ^ J * L ≤ R / 16 := by
  let J : ℕ := Nat.clog 2 (Nat.ceil ((R / 32) / L))
  refine ⟨J, ?_, ?_⟩
  · have h1 : Nat.ceil ((R / 32) / L) ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) _
    have h2 : (R / 32) / L ≤ (2 : ℝ) ^ J := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rwa [div_le_iff₀ hL_pos] at h2
  · by_cases hJ0 : J = 0
    · rw [hJ0, pow_zero, one_mul]; linarith only [hL_R32, hR_pos]
    · have hgt1 : 1 < Nat.ceil ((R / 32) / L) := by
        by_contra hle; push Not at hle
        apply hJ0; dsimp [J]
        have hc : Nat.ceil ((R / 32) / L) = 0 ∨ Nat.ceil ((R / 32) / L) = 1 := by omega
        rcases hc with h0 | h1
        · simp [h0]
        · simp [h1]
      have hlt : 2 ^ (J - 1) < Nat.ceil ((R / 32) / L) := Nat.pow_pred_clog_lt_self 2 hgt1
      have hle_ceil : (2 : ℝ) ^ (J - 1) ≤ (R / 32) / L := by
        by_contra hgt; push Not at hgt
        have hceil_le : Nat.ceil ((R / 32) / L) ≤ 2 ^ (J - 1) :=
          Nat.ceil_le.mpr (by push_cast; exact hgt.le)
        omega
      have hmul := (le_div_iff₀ hL_pos).mp hle_ceil
      have hpow : (2 : ℝ) ^ J = 2 * (2 : ℝ) ^ (J - 1) := by conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]; linarith only [hmul]

/-- Smoothness and derivative splitting of `tailKVec` into `J` dyadic shells plus far tail. -/
private lemma tailKVec_fderiv_dyadic_split {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL_pos : 0 < L) (J : ℕ) :
    (∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞)
      (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ)))) ∧
    ContDiff ℝ (⊤ : ℕ∞) (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L)) ∧
    (∀ z : E d, fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) z =
      (∑ j ∈ Finset.range J, fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))) z) +
      fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L)) z) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  have hS_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞)
      (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))) := fun j => by
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) (j + 1)
    have hp1 : 0 < (2 : ℝ) ^ (j + 1) * L := mul_pos h2j1_pos hL_pos
    have hp0 : 0 < (2 : ℝ) ^ j * L := mul_pos h2j_pos hL_pos
    refine shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos hp1 _) ?_
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_neg hp0.le,
      Real.rpow_natCast, Real.rpow_natCast]
    have hle : (2 : ℝ) ^ j * L ≤ (2 : ℝ) ^ (j + 1) * L := by
      rw [pow_succ]; linarith only [hp0]
    exact inv_anti₀ (pow_pos hp0 2) (pow_le_pow_left₀ hp0.le hle 2)
  have hFfar_cd : ContDiff ℝ (⊤ : ℕ∞) (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L)) :=
    tailKVec_contDiff_infty hs_pos (mul_pos (pow_pos (by norm_num) J) hL_pos)
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  refine ⟨hS_cd, hFfar_cd, fun z => ?_⟩
  rw [tailKVec_dyadic_split (m := d + 1) hs_pos hL_pos J]
  exact ((HasFDerivAt.fun_sum (u := Finset.range J) fun j _ => ((hS_cd j).differentiable htop_ne z).hasFDerivAt).add
    (hFfar_cd.differentiable htop_ne z).hasFDerivAt).fderiv

/-- Abstract linearity of `B_sph_smooth` in a finite sum plus remainder of continuous kernel maps. -/
private lemma B_sph_smooth_sum_add {d N : ℕ} {ι : Type*} (x : Fin N → Sphere d) (v : Sphere d → E d)
    (s : Finset ι) (G_tot G_far : E d → E d →L[ℝ] ℝ) (G_sh : ι → E d → E d →L[ℝ] ℝ)
    (hG_eq : ∀ z : E d, G_tot z = (∑ j ∈ s, G_sh j z) + G_far z)
    (hcont_sh : ∀ j ∈ s, Continuous (fun p : Sphere d × Sphere d => G_sh j (R_scale d N • (p.1.1 - p.2.1)) (v p.1 - v p.2)))
    (hcont_far : Continuous (fun p : Sphere d × Sphere d => G_far (R_scale d N • (p.1.1 - p.2.1)) (v p.1 - v p.2))) :
    B_sph_smooth d N x v G_tot = (∑ j ∈ s, B_sph_smooth d N x v (G_sh j)) + B_sph_smooth d N x v G_far := by
  unfold B_sph_smooth
  exact sph_biv_sum_add x s
    (fun ζ η => G_tot (R_scale d N • (ζ.1 - η.1)) (v ζ - v η))
    (fun ζ η => G_far (R_scale d N • (ζ.1 - η.1)) (v ζ - v η))
    (fun j ζ η => G_sh j (R_scale d N • (ζ.1 - η.1)) (v ζ - v η))
    (fun ζ η => by rw [hG_eq]; simp only [add_apply, sum_apply])
    hcont_sh hcont_far

/-- `B_sph_smooth` splitting of `tailKVec` into `J` dyadic shells plus far tail. -/
private lemma B_sph_smooth_tail_dyadic_split {d N : ℕ} (hd : 2 ≤ d) (x : Fin N → Sphere d)
    (v : Sphere d → E d) (hv_cont : Continuous v) {L : ℝ} (hL_pos : 0 < L) (J : ℕ) :
    B_sph_smooth d N x v (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L)) =
      (∑ j ∈ Finset.range J, B_sph_smooth d N x v
        (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))))) +
      B_sph_smooth d N x v (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L))) := by
  obtain ⟨hS_cd, hFfar_cd, hfd_split⟩ := tailKVec_fderiv_dyadic_split hd hL_pos J
  have h1_le_top : ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hG_cont : ∀ {g : E d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      Continuous (fun p : Sphere d × Sphere d => fderiv ℝ g (R_scale d N • (p.1.1 - p.2.1)) (v p.1 - v p.2)) := fun {g} hg => by
    have hcd1 : ContDiff ℝ 1 g := hg.of_le h1_le_top
    have hfd : Continuous (fderiv ℝ g) := hcd1.continuous_fderiv one_ne_zero
    have harg : Continuous (fun p : Sphere d × Sphere d => R_scale d N • (p.1.1 - p.2.1)) :=
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).const_smul (R_scale d N)
    exact (hfd.comp harg).clm_apply ((hv_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd))
  exact B_sph_smooth_sum_add x v (Finset.range J)
    (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))
    (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L)))
    (fun j => fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))))
    hfd_split (fun j _ => hG_cont (hS_cd j)) (hG_cont hFfar_cd)

/-- Full tail bound for the sphere first-variation form (`1 ≤ L ≤ T ≤ R / (64 d)`):
`|B_sph_smooth (fderiv (tailKVec L))| ≤ C_tail * B * T^d / L`. -/
theorem B_sph_tail_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_tail > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T L B : ℝ}, 1 ≤ L → L ≤ T → T ≤ R_scale d N / (64 * (d : ℝ)) → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
          |B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
            (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))| ≤ C_tail * B * T ^ d / L := by
  obtain ⟨C_far, hCfar_pos, hfar⟩ := B_sph_tail_far_bound d hd
  obtain ⟨C_med, hCmed_pos, hmed⟩ := B_sph_shell_med_bound d hd
  obtain ⟨C_near, hCnear_pos, hnear⟩ := B_sph_shell_near_bound d hd
  obtain ⟨C_v, _, hvExt_ex⟩ := exists_vExt d hd
  let C_sh : ℝ := max C_med C_near
  let C_tail : ℝ := 2 * C_sh + C_far
  have hCsh_nn : 0 ≤ C_sh := le_trans hCmed_pos.le (le_max_left _ _)
  refine ⟨C_tail, by positivity, fun {N} hN {x} hx U {T L B} hL1 hLT hTR hB {w} hw hw_supp hw0 hw1 hw2 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hL_pos : 0 < L := by linarith only [hL1]
  have hT_pos : 0 < T := by linarith only [hL1, hLT]
  have hT1 : 1 ≤ T := by linarith only [hL1, hLT]
  have hT_R16 : T ≤ R / 16 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h16 : (16 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
    exact hTR.trans (div_le_div_of_nonneg_left hR_pos.le (by norm_num) h16)
  have hL_R32 : L ≤ R / 32 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h32 : (32 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
    exact hLT.trans (hTR.trans (div_le_div_of_nonneg_left hR_pos.le (by norm_num) h32))
  obtain ⟨J, hJ_ge, hJ_le⟩ := exists_dyadic_tail_J hR_pos hL_pos hL_R32
  have h2_le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let v : Sphere d → E d := eaMicroPush d hd U R w
  obtain ⟨vExt, hvExt_cd, hvExt_eq, _, _, _⟩ :=
    hvExt_ex U hR_pos hT_pos hT_R16 hB (hw.of_le h2_le_top) hw_supp hw0 hw1 hw2
  have hv_cont : Continuous v := by
    have heq : v = fun ζ : Sphere d => vExt ζ.1 := funext fun ζ => (hvExt_eq ζ).symm
    rw [heq]; exact hvExt_cd.continuous.comp continuous_subtype_val
  have hB_split := B_sph_smooth_tail_dyadic_split hd x v hv_cont hL_pos J
  have hj_bd : ∀ j ∈ Finset.range J,
      |B_sph_smooth d N x v (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))))| ≤
        C_sh * B * T ^ d / L * (1 / 2 : ℝ) ^ j := fun j hj => by
    have hj_lt : j < J := Finset.mem_range.mp hj
    let tj : ℝ := (2 : ℝ) ^ j * L
    have htj1 : 1 ≤ tj := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL1
    have htj_pos : 0 < tj := by linarith only [htj1]
    have htj_R16 : tj ≤ R / 16 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj_lt.le) hL_pos.le).trans hJ_le
    have hpow2 : (2 : ℝ) ^ (j + 1) * L = 2 * tj := by dsimp only [tj]; rw [pow_succ]; ring
    rw [hpow2]
    have hbd : |B_sph_smooth d N x v (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 * tj) ^ (-2 : ℝ)) (tj ^ (-2 : ℝ))))| ≤
        C_sh * B * T ^ d / tj := by
      by_cases hTtj : T ≤ tj
      · exact (hmed hN hx U hT1 hTtj htj_R16 hB hw hw_supp hw0 hw1 hw2).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) (pow_nonneg hT_pos.le d)) htj_pos.le)
      · push Not at hTtj
        exact (hnear hN hx U htj1 hTtj hTR hB hw hw_supp hw0 hw1 hw2).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) (pow_nonneg hT_pos.le d)) htj_pos.le)
    refine hbd.trans_eq ?_
    dsimp only [tj]; rw [one_div, inv_pow]; field_simp [hL_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne']
  have hfar_bd : |B_sph_smooth d N x v (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J * L)))| ≤ C_far * B * T ^ d / L :=
    (hfar hN hx U hT1 hT_R16 hJ_ge hB hw hw_supp hw0 hw1 hw2).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hCfar_pos.le hB) (pow_nonneg hT_pos.le d))
        hL_pos (by linarith only [hL_R32, hR_pos]))
  have hgeom : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ J := pow_nonneg (by norm_num) J
    have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
    linarith only [h1, hnn]
  change |B_sph_smooth d N x v (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))| ≤ _
  rw [hB_split]
  refine (abs_add_le _ _).trans ?_
  have hsum : |∑ j ∈ Finset.range J, B_sph_smooth d N x v
      (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ))))| ≤
      2 * C_sh * B * T ^ d / L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range J, (C_sh * B * T ^ d / L * (1 / 2 : ℝ) ^ j) := Finset.sum_le_sum hj_bd
      _ = C_sh * B * T ^ d / L * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ C_sh * B * T ^ d / L * 2 :=
          mul_le_mul_of_nonneg_left hgeom (div_nonneg (mul_nonneg (mul_nonneg hCsh_nn hB) (pow_nonneg hT_pos.le d)) hL_pos.le)
      _ = 2 * C_sh * B * T ^ d / L := by ring
  calc _ ≤ 2 * C_sh * B * T ^ d / L + C_far * B * T ^ d / L := by linarith only [hsum, hfar_bd]
    _ = C_tail * B * T ^ d / L := by dsimp only [C_tail]; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTail
