import Mathlib
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination

noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius

namespace SunLow

lemma split_shell (D : Finset ℕ) (κ : ℕ → ℝ) (b G : ℝ) (A : ℕ → ℕ → ℝ)
    (χ : ℕ → ℤ) (hχ : ∀ n, |(χ n : ℝ)| ≤ 1) :
    let S := fun d : ℕ => d.divisors.filter Squarefree
    let f := fun d g => (χ d : ℝ) * ((μ g : ℤ) : ℝ) * A d g
    |(∑ d ∈ D, ∑ g ∈ S d, f d g) -
      (∑ d ∈ D.filter (fun d => κ d < b),
        ∑ g ∈ (S d).filter (fun g : ℕ => (g:ℝ) < G), f d g)| ≤
    |∑ d ∈ D, ∑ g ∈ (S d).filter (fun g : ℕ => G ≤ (g:ℝ)), f d g| +
      ∑ d ∈ D.filter (fun d => b ≤ κ d), ∑ g ∈ S d, |A d g| := by
  intro S f
  let F := fun d => ∑ g ∈ (S d).filter (fun g : ℕ => (g:ℝ) < G), f d g
  let H := fun d => ∑ g ∈ (S d).filter (fun g : ℕ => G ≤ (g:ℝ)), f d g
  have hs (d : ℕ) : ∑ g ∈ S d, f d g = H d + F d := by
    simpa only [not_le, H, F] using
      (sum_filter_add_sum_filter_not (S d) (fun g : ℕ => G ≤ (g:ℝ)) (f d)).symm
  have hd : ∑ d ∈ D, F d = (∑ d ∈ D.filter (fun d => b ≤ κ d), F d) +
      ∑ d ∈ D.filter (fun d => κ d < b), F d := by
    simpa only [not_le] using (sum_filter_add_sum_filter_not D (fun d => b ≤ κ d) F).symm
  change |(∑ d ∈ D, ∑ g ∈ S d, f d g) - (∑ d ∈ D.filter (fun d => κ d < b), F d)| ≤
    |∑ d ∈ D, H d| + _
  rw [sum_congr rfl (fun d _ => hs d), sum_add_distrib, hd, ← add_assoc, add_sub_cancel_right]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _))
  intro g _
  have hm : |((μ g : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [show f d g = (χ d : ℝ) * ((μ g : ℤ) : ℝ) * A d g from rfl, abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hχ d)).trans hm)

set_option maxHeartbeats 800000 in
theorem shell : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let Rlift : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ := fun d r N ξ =>
    ((Finset.range d ×ˢ Finset.range d).filter
      (fun z => z.1 % r = ξ.1 % r ∧ z.2 % r = ξ.2 % r ∧ F0 z.1 z.2 % d = N % d)).card
  let kappa : ℕ → ℕ := fun d =>
    ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  let P_LargeProj : Prop :=
    ∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∀ A : ℝ, 0 < A →
        ∃ B C K : ℝ, 0 < B ∧ 0 < C ∧ 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
          ∀ (P N a0 t0 v D1 D2 : ℕ),
            N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
            FourthPowerFree N →
            a0 < L → t0 < L → v ≤ 2 →
            (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
            P ^ 2 / 4 ≤ D1 → D1 ≤ D2 → D2 ≤ 4 * P ^ 2 →
            let GA : ℝ :=
              (Real.log (P : ℝ)) ^ C * Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2)
            let Dset : Finset ℕ :=
              (Finset.Icc D1 D2).filter (fun d => Nat.Coprime d L)
            let box : Finset (ℕ × ℕ) :=
              (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
            let Wsum : ℝ :=
              ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
            let Adg : ℕ → ℕ → ℝ := fun d g =>
              (1 / ((g : ℝ) ^ 2)) *
                ∑ ξ ∈ box,
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
            let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
            |∑ d ∈ Dset,
              ∑ g ∈ (d.divisors.filter Squarefree).filter (fun g : ℕ => GA ≤ (g : ℝ)),
                (chi4 d : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (Adg d g - Zd d)| ≤
              K * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ A
  exact
    (P_LargeProj →
      ∀ W : ℝ × ℝ → ℝ,
        ContDiff ℝ ⊤ W →
        (∀ u, 0 ≤ W u) →
        (∀ u, W u ≠ 0 →
          (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
        ∀ ε : ℝ, 0 < ε →
          ∃ B C1 C2 K : ℝ, 0 < B ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
            ∀ (P N a0 t0 v : ℕ),
              N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
              FourthPowerFree N →
              a0 < L → t0 < L → v ≤ 2 →
              (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
              let G : ℝ :=
                (Real.log (P : ℝ)) ^ C2 * Real.exp (C1 * (Real.log (Real.log (P : ℝ))) ^ 2)
              let Dfull : Finset ℕ :=
                (Finset.Icc (P ^ 2 / 2) (2 * P ^ 2)).filter (fun d => Nat.Coprime d L)
              let Dcore : Finset ℕ :=
                Dfull.filter (fun d => (kappa d : ℝ) < (Real.log (P : ℝ)) ^ B)
              let box : Finset (ℕ × ℕ) :=
                (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                  (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
              let Wsum : ℝ :=
                ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
              let Adg : ℕ → ℕ → ℝ := fun d g =>
                (1 / ((g : ℝ) ^ 2)) *
                  ∑ ξ ∈ box,
                    W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
              let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
              let term : ℕ → ℕ → ℝ := fun d g =>
                (chi4 d : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (Adg d g - Zd d)
              |(∑ d ∈ Dfull, ∑ g ∈ d.divisors.filter Squarefree, term d g) -
               (∑ d ∈ Dcore, ∑ g ∈ (d.divisors.filter Squarefree).filter (fun g : ℕ => (g : ℝ) < G), term d g)| ≤
                K * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ (1 - ε))) := by
  classical
  dsimp only
  intro proj W hw hn hs ε he
  obtain ⟨c₁,c₂,K,hc₁,hc₂,hK,P₀,hP₀,hproj⟩ := proj W hw hn hs 1 zero_lt_one
  have h := Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination
  dsimp only at h
  obtain ⟨B,C,hB,hC,N₀,hN₀,hsq⟩ := h W hw hn hs ε he
  refine ⟨B,c₁,c₂,K+C,hB,hc₁,hc₂,add_pos hK hC,max P₀ N₀,
    hP₀.trans (le_max_left _ _),?_⟩
  intro P N a t v hP hl hu hf ha ht hv hres
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hP
  have h32 := hP₀.trans h₁
  have hp4 : P ≤ P^4 := Nat.le_self_pow (by decide) _
  have hu' := (hsq P N a t v (h₂.trans (hp4.trans hl)) hl hu hf ha ht hv hres).2
  have hl' := hproj P N a t v (P^2/2) (2*P^2) h₁ hl hu hf ha ht hv hres
    (by omega) (by omega) (by omega)
  let D := (Icc (P^2/2) (2*P^2)).filter (fun d => d.Coprime SunD.L)
  let box := (Icc (P/10) (P/5) ×ˢ Icc (P/10) (P/5)).filter
    (fun z => z.1 % SunD.L = a ∧ z.2 % SunD.L = t)
  let w := fun z : SunD.Pt => W ((z.1:ℝ)/P,(z.2:ℝ)/P)
  let A := fun d g : ℕ => (1/(g:ℝ)^2) *
      (∑ z ∈ box, w z * (SunD.unpack d (d/g) N z : ℝ)) - SunD.expct box N w d
  let χ : ℕ → ℤ := fun n => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  have hχ (n : ℕ) : |(χ n : ℝ)| ≤ 1 := by unfold χ; split_ifs <;> norm_num
  let G := Real.log P ^ c₂ * Real.exp (c₁ * (Real.log (Real.log P))^2)
  have hh := split_shell D (fun d => (SunD.kp d : ℝ)) (Real.log P ^ B) G A χ hχ
  have htail : ∑ d ∈ D.filter (fun d => Real.log P ^ B ≤ (SunD.kp d:ℝ)),
      ∑ g ∈ d.divisors.filter Squarefree, |A d g| ≤
        C * (P:ℝ)^2 / Real.log P ^ (1-ε) := by
    unfold D
    rw [filter_filter]
    exact hu'
  have hlog : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by have : (32:ℝ) ≤ P := by exact_mod_cast h32
                                          linarith)
  have hmain : K * (P:ℝ)^2 / Real.log P ^ (1:ℝ) ≤
      K * (P:ℝ)^2 / Real.log P ^ (1-ε) :=
    div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _)
      (Real.rpow_le_rpow_of_exponent_le hlog (by linarith))
  refine hh.trans ((add_le_add (hl'.trans hmain) htail).trans ?_)
  rw [add_mul,add_div]

end SunLow
