import Conjectures.Goldbach.SurplusAffineZeroMode.Sum
import Conjectures.Goldbach.SurplusAffineZeroMode.Numeric

open Finset Filter
open scoped Classical
namespace AffineZero

set_option maxRecDepth 8000 in
theorem finish (hm : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, Y ≤ V → V ≤ (N:ℝ)^((501:ℝ)/1000) → |E V C / σ - (1-b)| ≤ η))
    (hu : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ A₀ : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    ∀ e ∈ F Z,
      |(∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) -
        ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ)| ≤ 1/L^A₀)) :
    (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let model := ((N:ℝ)-2*lo) * ((Nat.totient N:ℝ)/N) / L^2 * (∑ e ∈ F Z, q Z C e / e * ∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) / M
    |model - (1-b)| ≤ η) := by
  intro δ hd hd' ε he he' η heta
  obtain ⟨Nm,hm'⟩ := hm δ hd hd' (η/3) (by positivity)
  obtain ⟨Nu,hu'⟩ := hu ε he he' 3
  let c : ℝ := 1/2-δ
  let b := Real.log (2*c/(1-c))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Nm, eventually_ge_atTop Nu,
    topL.eventually_ge_atTop 2,topL.eventually_ge_atTop (30/η),
    topL.eventually_ge_atTop (6*|1-b|/η)] with N hN hNm hNu hL ht ht'
  intro hev
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hx := zero_lt_one.trans hn
  let Z := (N:ℝ)^((1:ℝ)/2 + ε)
  have hyz : Y N ≤ Z := by
    have hneg : Real.exp (-3 * (Real.log (L N))^4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ (Real.log (L N))^4 by positivity])
    apply (mul_le_of_le_one_right (Real.sqrt_nonneg (N:ℝ)) hneg).trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have hzn : Z ≤ (N:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
      (show (1:ℝ)/2+ε ≤ 1 by linarith)
  have hz : Z ≤ (N:ℝ)^((501:ℝ)/1000) :=
    Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have hmain : |E N Z (C N δ) / sigma N - (1-b)| ≤ η/3 := hm' N hNm hev Z hyz hz
  have hj := joint_bound hN hzn hd (by linarith) (hu' N hNu hev)
  have hfin := numeric hx (sigma_ge_one N) hL heta ht ht' hj hmain
  rw [show ((N:ℝ)-2*((N:ℝ)/(L N)^300))/(L N)^2 * ((N.totient:ℝ)/N * joint N Z δ) =
    ((N:ℝ)-2*((N:ℝ)/(L N)^300)) * ((N.totient:ℝ)/N) / (L N)^2 * joint N Z δ by ring] at hfin
  exact hfin

end AffineZero
