import Mathlib
import PEqualNP.Outside.L_goldbach_frontier_skirt_polylog_moduli
import Conjectures.Goldbach.WideSignedRemainderBridge

-- 父目标 T n = (remainder n ∩ inner n) \ lowWideArcs n，预算 e/2。
-- 父目标已整体落在 inner n 之内，且 lowWideArcs n 已被排除，故既不能按 inner 二次二分，
-- 也不能按 lowWideArcs 二次二分（这两种切法都会让一个 child 退化为空集，无信息量）。
-- 这里改按 inner n 的**定义半径** R n = Q n * n^(1/6) 分层 /
-- split the parent target by the defining radius R n = Q n * n^(1/6) of the inner set:
--   halfInner n = {t | ∃ q a : ℕ, 1 ≤ q ≤ Q₁ n, a ≤ q, (a,q)=1,
--                     |t - a/q| ≤ (R n / 2)/(q n)}      （inner 的半径减半版本）
--   A n = T n ∩ halfInner n    （T 落在内半径 R/2 以内的部分）
--   B n = T n \ halfInner n    （T 落在 R/2 与 R 之间的夹层部分）
--   A n ∪ B n = T n，A n 与 B n 不交，预算 e/4 + e/4 = e/2（恰等于父预算，属精确归约）。
-- 两段都是非空的几何块（内半圆盘与 R/2..R 的环带），不是被父目标排除过的集合，故不会退化。
-- 两个 child 都是同一条 let 链下、只把半径 (Q n * n^(1/6)) 换成 (Q n * n^(1/6))/2 的 floor，
-- 预算更强（e/4），故可独立假定。
-- 证明只用 indicator 在测集上的可加性（局部 cutMeas / cutAdd；cutMeas 对半径 ρ 通用，
-- 故减半半径可直接复用），不调用 WideSignedRemainderBridge（其内部待证的正是父命题，会循环）。

-- child 1 zh: 父目标 T n 与半半径内层弧集 halfInner n 之交 A n 的积分实部，
--            在更强预算 −(e/4)n 下有无条件单侧下界，e 任意小。
-- child 1 en: Stronger-budget -((e/4)n) unconditional floor on the part of the parent
--            target inside the halved inner radius.
-- child 2 zh: 父目标中落在 halfInner n 之外（仍在 inner n 之内）的夹层部分 B n 的积分实部，
--            在更强预算 −(e/4)n 下有无条件单侧下界，e 任意小。
-- child 2 en: Stronger-budget -((e/4)n) unconditional floor on the annular part of the
--            parent target lying outside the halved inner radius.

theorem Conjectures.Cuts.Cutfa6b5048ef9cd7518a66b4c0
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (4 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => ((((x12 x16 ∩ x13 x16) \ x10 x16)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 x16 ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 x16) : ℝ) * (↑x16 : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑x16 : ℝ))}))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (4 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => ((((x12 x16 ∩ x13 x16) \ x10 x16)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 x16 ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 x16) : ℝ) * (↑x16 : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑x16 : ℝ))})) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (2 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (x12 x16 ∩ x13 x16) \ x10 x16) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 e he
  obtain ⟨N₁, k₁⟩ := h₁ e he
  obtain ⟨N₂, k₂⟩ := h₂ e he
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- 局部 helper：这类弧集（对半径 ρ 通用）可测。
  have cutMeas : ∀ (X : ℕ) (ρ n : ℝ),
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤X ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ ρ/((q:ℝ)*n)} := by
    intro X ρ n
    have h : {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤X ∧ a≤q ∧ Nat.Coprime a q ∧
          |t-(a:ℝ)/(q:ℝ)| ≤ ρ/((q:ℝ)*n)}
        = ⋃ q : ℕ, ⋃ a : ℕ, ({t : ℝ | 1≤q ∧ q≤X ∧ a≤q ∧ Nat.Coprime a q} ∩
          {t : ℝ | |t-(a:ℝ)/(q:ℝ)| ≤ ρ/((q:ℝ)*n)}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [h]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ?_
    exact measurableSet_le (by fun_prop) (by fun_prop)
  -- 局部 helper：不交并上 indicator 积分的实部可加。
  have cutAdd : ∀ (g : ℝ → ℂ), Continuous g → ∀ (P R : Set ℝ),
      MeasurableSet P → MeasurableSet R → Disjoint P R →
      (intervalIntegral (fun t => (P ∪ R).indicator g t) (0:ℝ) 1 MeasureTheory.volume).re =
        (intervalIntegral (fun t => P.indicator g t) (0:ℝ) 1 MeasureTheory.volume).re +
        (intervalIntegral (fun t => R.indicator g t) (0:ℝ) 1 MeasureTheory.volume).re := by
    intro g hg P R hP hR hd
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (fun t => D.indicator g t) MeasureTheory.volume 0 1 := by
      intro D hD
      have h0 := hg.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hD
    have hfun : (fun t => (P ∪ R).indicator g t) = fun t => P.indicator g t + R.indicator g t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    rw [hfun, intervalIntegral.integral_add (hi P hP) (hi R hR), Complex.add_re]
  -- 连续性（供 cutAdd 使用）。
  have hcont : Continuous (x6 n) := by
    simp only [x6, x3, x2]
    fun_prop
  -- 可测性：arcs / wideArcs / lowWideArcs / inner 都是同型弧集。
  have mAr : MeasurableSet (x5 n) := cutMeas (x4 n) (x4 n : ℝ) (n:ℝ)
  have mW : MeasurableSet (x9 n) := cutMeas (x7 n) (x8 n : ℝ) (n:ℝ)
  have mLw : MeasurableSet (x10 n) := cutMeas (x4 n) (x8 n : ℝ) (n:ℝ)
  have mI : MeasurableSet (x13 n) :=
    cutMeas (x7 n) ((x4 n : ℝ) * (n:ℝ)^(1/6:ℝ)) (n:ℝ)
  -- inner 的半径减半版本：同一个 cutMeas，ρ := (Q n * n^(1/6))/2。
  have mH : MeasurableSet {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))} :=
    cutMeas (x7 n) ((x4 n : ℝ) * (n:ℝ)^(1/6:ℝ) / (2:ℝ)) (n:ℝ)
  have mLp : MeasurableSet (x11 n) := mLw.diff mAr
  have mR : MeasurableSet (x12 n) := (mW.diff mAr).diff mLp
  have mT : MeasurableSet ((x12 n ∩ x13 n) \ x10 n) := (mR.inter mI).diff mLw
  have mA : MeasurableSet ((((x12 n ∩ x13 n) \ x10 n)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := mT.inter mH
  have mB : MeasurableSet ((((x12 n ∩ x13 n) \ x10 n)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := mT.diff mH
  -- 二分：T = (T ∩ halfInner) ∪ (T \ halfInner)，两半不交。
  have e1 : ((x12 n ∩ x13 n) \ x10 n) = ((((x12 n ∩ x13 n) \ x10 n)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) ∪ ((((x12 n ∩ x13 n) \ x10 n)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  have d1 : Disjoint ((((x12 n ∩ x13 n) \ x10 n)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) ((((x12 n ∩ x13 n) \ x10 n)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.2 ht.2
  -- J 在二分上是可加的。
  have key : x14 n ((x12 n ∩ x13 n) \ x10 n) = x14 n ((((x12 n ∩ x13 n) \ x10 n)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) + x14 n ((((x12 n ∩ x13 n) \ x10 n)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := by
    have hJd : ∀ A : Set ℝ,
        x14 n A = (intervalIntegral (fun t => A.indicator (x6 n) t) (0:ℝ) 1 MeasureTheory.volume).re :=
      fun A => rfl
    rw [hJd, hJd, hJd]
    conv_lhs => rw [e1]
    rw [cutAdd (x6 n) hcont _ _ mA mB d1]
  have b₁ : -((e/4) * (n:ℝ)) ≤ x14 n ((((x12 n ∩ x13 n) \ x10 n)) ∩ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := k₁ n a₁ hev
  have b₂ : -((e/4) * (n:ℝ)) ≤ x14 n ((((x12 n ∩ x13 n) \ x10 n)) \ {x20 : ℝ | ∃ (x21 : ℕ) (x22 : ℕ), (1 : ℕ) ≤ x21 ∧ x21 ≤ x7 n ∧ x22 ≤ x21 ∧ x22.Coprime x21 ∧ |x20 - (↑x22 : ℝ) / (↑x21 : ℝ)| ≤ ((↑(x4 n) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / (2 : ℝ)) / ((↑x21 : ℝ) * (↑n : ℝ))}) := k₂ n a₂ hev
  -- 预算相加：e/4 + e/4 = e/2。
  have hcoef : e/4 + e/4 = e/2 := by ring
  linarith [key, b₁, b₂, hcoef]
