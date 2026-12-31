import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aBootstrap
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aBootstrap
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

theorem Conjectures.EdgePublic.GeoCapHalfPowerTransition : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, (d:ℝ)-1 < s → s < (d:ℝ) →
let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

let A := fun r : ℝ => ∫ t in (0:ℝ)..r, t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
 ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card:ℝ)
let expected := fun (N : ℕ) (r : ℝ) => (N:ℝ)*A r/A 2
∃ C : ℝ, 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

∀ (z : X) (r : ℝ) (closed : Bool), sphere z → 0 ≤ r → r ≤ Real.sqrt 2 →
let t := r/h N
let error := |cnt N x z r closed-expected N r|

let α := (d:ℝ)-s
error ≤ C*(if 1/2 < α then (1+t)^(d-1)
 else if α = 1/2 then (1+t)^(d-1)*Real.log (2+t) else (1+t)^(s-1/2)))) := by
  intro d hd s hs_gt hsd
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hS1 : SmoothCountHalfPower d s := smooth_count_half_power hd hs_gt hsd
  obtain ⟨C, hC_pos, hcap⟩ := cap_discrepancy_of_smooth_count hd hs_gt hsd hS1
  refine ⟨C, hC_pos, fun N hN x hbest z r closed hz hr0 hr_sqrt2 => ?_⟩
  have htoLp_norm : ∀ u : Fin (d + 1) → ℝ, ‖WithLp.toLp 2 u‖ = Real.sqrt (∑ i, (u i) ^ 2) := fun u => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖u i‖ ^ 2 = (u i) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have htoLp_dist : ∀ u v : Fin (d + 1) → ℝ,
      ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ = Real.sqrt (∑ i, (u i - v i) ^ 2) := fun u v => by
    have hsub : WithLp.toLp 2 u - WithLp.toLp 2 v = WithLp.toLp 2 (fun i => u i - v i) := rfl
    rw [hsub, htoLp_norm]
  have htoLp_mem : ∀ u : Fin (d + 1) → ℝ, (∑ i, (u i) ^ 2 = 1) → WithLp.toLp 2 u ∈ Metric.sphere (0 : Amb d) 1 :=
    fun u hu => by
      rw [Metric.mem_sphere, dist_zero_right, htoLp_norm, hu, Real.sqrt_one]
  let xS : Fin N → S d := fun i => ⟨WithLp.toLp 2 (x i), htoLp_mem (x i) (hbest.1.1 i)⟩
  let zS : S d := ⟨WithLp.toLp 2 z, htoLp_mem z hz⟩
  have hxS_inj : Function.Injective xS := fun i j hij => by
    have hx_inj : Function.Injective x := hbest.1.2 hs0.le
    apply hx_inj
    have hv : WithLp.toLp 2 (x i) = WithLp.toLp 2 (x j) := congr_arg Subtype.val hij
    exact (WithLp.ofLp_toLp 2 (x i)).symm.trans ((congr_arg WithLp.ofLp hv).trans (WithLp.ofLp_toLp 2 (x j)))
  have hxS_min : IsMinimizer d s N xS := by
    refine ⟨hxS_inj, fun yS hyS_inj => ?_⟩
    let y : Fin N → (Fin (d + 1) → ℝ) := fun i => WithLp.ofLp (yS i : Amb d)
    have hy_sph : ∀ i : Fin N, ∑ k, (y i k) ^ 2 = 1 := fun i => by
      have hn : ‖(yS i : Amb d)‖ = 1 := by simp
      have hsq : Real.sqrt (∑ k, (y i k) ^ 2) = 1 := by
        simpa [y, htoLp_norm] using hn
      have hnn : 0 ≤ ∑ k, (y i k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have := congr_arg (· ^ 2) hsq
      rwa [Real.sq_sqrt hnn, one_pow] at this
    have hy_inj : Function.Injective y := fun i j hij => by
      apply hyS_inj
      exact Subtype.ext ((WithLp.toLp_ofLp 2 (yS i : Amb d)).symm.trans
        ((congr_arg (WithLp.toLp 2) hij).trans (WithLp.toLp_ofLp 2 (yS j : Amb d))))
    have hcost_le := hbest.2 y ⟨hy_sph, fun _ => hy_inj⟩
    have hcost_x : rieszEnergy s xS =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          (if 0 < s then (Real.sqrt (∑ k, (x i k - x j k) ^ 2)) ^ (-s)
           else if s = 0 then -Real.log (Real.sqrt (∑ k, (x i k - x j k) ^ 2))
           else -((Real.sqrt (∑ k, (x i k - x j k) ^ 2)) ^ (-s))) := by
      unfold rieszEnergy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, hs0, xS, htoLp_dist]
    have hcost_y : rieszEnergy s yS =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          (if 0 < s then (Real.sqrt (∑ k, (y i k - y j k) ^ 2)) ^ (-s)
           else if s = 0 then -Real.log (Real.sqrt (∑ k, (y i k - y j k) ^ 2))
           else -((Real.sqrt (∑ k, (y i k - y j k) ^ 2)) ^ (-s))) := by
      unfold rieszEnergy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, hs0]
        have heq : ‖(yS i : Amb d) - (yS j : Amb d)‖ = Real.sqrt (∑ k, (y i k - y j k) ^ 2) := by
          simpa [y] using htoLp_dist (y i) (y j)
        rw [heq]
    rw [hcost_x, hcost_y]
    exact hcost_le
  have hbound := hcap N hN xS hxS_min zS r closed hr0 hr_sqrt2
  have hfilt : (Finset.univ.filter fun i : Fin N =>
        if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
        else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r) =
      (Finset.univ.filter fun i : Fin N =>
        if closed then ‖(xS i : Amb d) - (zS : Amb d)‖ ≤ r
        else ‖(xS i : Amb d) - (zS : Amb d)‖ < r) := by
    refine Finset.filter_congr fun i _ => ?_
    have hd_eq : Real.sqrt (∑ k, (z k - x i k) ^ 2) = ‖(xS i : Amb d) - (zS : Amb d)‖ := by
      rw [norm_sub_rev (xS i : Amb d) (zS : Amb d)]
      exact (htoLp_dist z (x i)).symm
    rw [hd_eq]
  have hexp_eq : (N : ℝ) * (∫ t in (0 : ℝ)..r, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) /
      (∫ t in (0 : ℝ)..2, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
      (N : ℝ) * (capArea d r / capArea d 2) := by
    rw [mul_div_assoc]; rfl
  dsimp only
  rw [hfilt, hexp_eq]
  exact hbound
