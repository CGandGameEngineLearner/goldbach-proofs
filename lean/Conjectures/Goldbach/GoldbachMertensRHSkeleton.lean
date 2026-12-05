import Conjectures.Goldbach.GoldbachMertensBridge

/-!
# RH 路线骨架：把 `√t·log²t` 型的显式 ψ 误差接进 Mertens 桥

`GoldbachMertensBridge` 里的 `mertens_sharp_of_psi_error` 吃的是一般的 `ε`；本文件把 `ε` 固定成
RH 型误差对应的形状

    ε(t) = c · log²t / √t      （对应 |ψ(t) − t| ≤ c · √t · log²t）

并给出接口定理。剩下三件事（都已标明位置）：

1. 从 `RhSchoenfeldPsi` + `ResearchSupport.GRH` 的 `riemannHypothesis` 得到 `hψ`（`c = 1/(8π)`）；
2. 证 `hint1`/`hint2`（可积性）——`hint2` 其实化简成 `c·t^(−3/2)`，用
   `integrableOn_Ioi_rpow_of_lt` 即可；
3. 算 `hη`：三个尾积分之和 ≤ 容忍。粗估 `log²t ≤ 64·t^(1/4)` 时
   `∫ ε/(t log²t) ≤ ∫ c·√?` 总量 ≈ `10⁻¹⁰` 量级，而容忍是 `5.1875×10⁻⁸`，余量充足。

⚠ 本文件是**骨架**，不参与提交；真正的提交只允许一个文件
（`lean/Conjectures/Cuts/Taska7bb87b6c8feccf975aa84fb.lean`，见 `join-zh.txt` L57），
届时需要把 `GoldbachMertensBridge` 的声明内联进去。
-/

open MeasureTheory Set
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.PNTMertens
open GoldbachMertensBridge

namespace GoldbachMertensRHSkeleton

/-- **RH 型误差的接口**：若 `|ψ(t) − t| ≤ c·√t·log²t`（`t ≥ 2`），则可积性条件成立时，
`s6_mertens_sharp` 的原句成立。

这里 `ε(t) = c·log²t/√t`，所以 `ε(t)·t = c·√t·log²t`，正好与 RH 型误差对齐。 -/
theorem mertens_sharp_of_rh_psi_error {x : ℝ} (hx : Real.exp 100 < x) {c : ℝ}
    (hγ : γ = Real.eulerMascheroniConstant)
    (hψ : ∀ t : ℝ, 2 ≤ t → |psiS t - t| ≤ c * Real.sqrt t * Real.log t ^ 2)
    (hint1 : IntegrableOn (fun t : ℝ => (c * Real.log t ^ 2 / Real.sqrt t) / t) (Set.Ioi x))
    (hint2 : IntegrableOn
      (fun t : ℝ => (c * Real.log t ^ 2 / Real.sqrt t) / (t * Real.log t ^ 2)) (Set.Ioi x))
    (hη : (∫ t in Set.Ioi x, (c * Real.log t ^ 2 / Real.sqrt t) / (t * Real.log t ^ 2))
        + (1 / Real.log x) * (∫ t in Set.Ioi x, (c * Real.log t ^ 2 / Real.sqrt t) / t)
        + (c * Real.log x ^ 2 / Real.sqrt x) / Real.log x
        ≤ (1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4)) :
    Real.log (Real.log x) + Real.eulerMascheroniConstant
        - ((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
  have hε : ∀ t : ℝ, 2 ≤ t → |psiS t - t| ≤ (c * Real.log t ^ 2 / Real.sqrt t) * t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have h1 : (c * Real.log t ^ 2 / Real.sqrt t) * t = c * Real.sqrt t * Real.log t ^ 2 := by
      have htd : t / Real.sqrt t = Real.sqrt t := by
        rw [div_eq_iff hs0]
        exact (Real.mul_self_sqrt ht0.le).symm
      calc (c * Real.log t ^ 2 / Real.sqrt t) * t
          = c * Real.log t ^ 2 * (t / Real.sqrt t) := by
            field_simp
        _ = c * Real.log t ^ 2 * Real.sqrt t := by rw [htd]
        _ = c * Real.sqrt t * Real.log t ^ 2 := by ring
    rw [h1]
    exact hψ t ht
  have hx2 : (2 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (100 : ℝ)
    linarith
  exact mertens_sharp_of_psi_error hx hγ (fun (t : ℝ) (ht : x ≤ t) => hε t (le_trans hx2 ht))
    hint1 hint2 hη

end GoldbachMertensRHSkeleton
