import Conjectures.Goldbach.SurplusAffineProductBv.Model

open Finset Filter
open scoped Classical
noncomputable section
namespace SAPB

def TotientLaw : Prop := (by
  classical
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E V U / σ - 1| ≤ η)

namespace Model

theorem transfer {N : ℕ} {c : ℝ} (hN : 2 ≤ N)
    (hy : 0 < Y N) (hu : Y N ≤ N)
    (havg : ∑ d ∈ F N, |row N c d - ((pairs N c).card:ℝ) / d.totient| ≤ (N:ℝ) / (L N)^3) :
    |raw N c - ((pairs N c).card:ℝ) * L N / N * (E N unitWeight / sigma N)| ≤ 1/L N := by
  let m := ((pairs N c).card:ℝ)
  let H := ∑ d ∈ F N, q N unitWeight d * row N c d
  have hx : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn := zero_lt_one.trans hx
  have ht : 0 < L N := Real.log_pos hx
  have hs := sigma_ge_one N
  have hs' := zero_lt_one.trans_le hs
  have hh : |H - E N unitWeight * m| ≤ L N * ((N:ℝ)/(L N)^3) := by
    unfold H E
    rw [sum_mul, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left havg ht.le)
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [show q N unitWeight d / d.totient * m = q N unitWeight d * (m / d.totient)
      by ring, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (q_bound hu hd) (abs_nonneg _)
  rw [transform ht hy]
  rw [show H * L N / (sigma N * N) - m * L N / N * (E N unitWeight / sigma N) =
    (H - E N unitWeight * m) * L N / (sigma N * N) by ring,
    abs_div, abs_mul, abs_of_pos ht, abs_of_pos (mul_pos hs' hn)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh ht.le)
    (mul_pos hs' hn).le).trans ?_
  calc
    _ ≤ L N * ((N:ℝ)/(L N)^3) * L N / (1 * N) := by gcongr
    _ = 1 / L N := by field_simp

end Model

open Model in
set_option maxRecDepth 8000 in
theorem final_product (htot : TotientLaw) (δ : ℝ) (_hd : 0 < δ) (_hd' : δ < 1/20)
    (hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let c := 1/2 - δ
      |((pairs N c).card:ℝ) * L N / N - Real.log (2*c/(1-c))| ≤ ε)
    (havg : ∀ᶠ N : ℕ in atTop,
      let c := 1/2 - δ
      ∑ d ∈ F N, |(∑ x ∈ X N, if d ∣ N-x then B N c x else 0) -
        ((pairs N c).card:ℝ) / (d.totient:ℝ)| ≤ (N:ℝ) / L N ^ 3) :
    (by
  classical
  exact
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let U : ℕ → ℝ := fun _ => 1
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    |br B (S Y U) - b * (E Y U / σ)| ≤ η) := by
  intro η he
  obtain ⟨N₀, h₀⟩ := htot (1/4) (by norm_num) (by norm_num) 1 (by norm_num)
  let c : ℝ := 1/2 - δ
  let b := Real.log (2*c/(1-c))
  apply eventually_atTop.mp
  filter_upwards [hcount (η/4) (by positivity),havg,eventually_ge_atTop N₀,
    eventually_ge_atTop 2,topL.eventually_ge_atTop (2/η),
    y_range (δ:=1/2) (by norm_num)] with N hct hav hn₀ hN ht hy
  intro hev
  have hx : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < L N := Real.log_pos hx
  have hy' : (N:ℝ)^((1:ℝ)/4) ≤ Y N := by
    rw [show (1:ℝ)/4 = 1/2 - 1/2/2 by norm_num]
    exact hy.1
  have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hy'
  have hu : Y N ≤ (N:ℝ) := by
    apply hy.2.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx.le (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hmain : |E N unitWeight / sigma N - 1| ≤ 1 := h₀ N hn₀ hev (Y N) hy' hu
  have hb : |E N unitWeight / sigma N| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hmain
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have htr := transfer (c := c) hN hp hu hav
  have hh : 1 / L N ≤ η/2 := (div_le_iff₀ hL).mpr (by linarith [(div_le_iff₀ he).mp ht])
  let w := ((pairs N c).card:ℝ) * L N / N
  have hw : |w - b| ≤ η/4 := hct
  change |raw N c - b * (E N unitWeight / sigma N)| ≤ η
  apply (abs_sub_le _ (w * (E N unitWeight / sigma N)) _).trans
  rw [← sub_mul,abs_mul]
  exact (add_le_add (htr.trans hh) (mul_le_mul hw hb (abs_nonneg _) (by positivity))).trans_eq
    (by ring)

end SAPB
