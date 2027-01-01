import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace

/-! # 原临界点下的测试集和有界代表池

测试集统一放在原临界点的有限列空间上。有界代表图统一放在该空间与
临界点相对幂集的乘积中。原强极限假设给这两个源内池分别提供背景大小界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_short_relative_power_bound_l
    {μ X D P θ : M.Domain}
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) μ)
    (hθ : M.mem θ μ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D θ)
    (relativePower : Source_d X D P) :
    ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P β := by
  obtainₛ P₀, fullPower := ⟪𝒫(D)⟫
  obtain_dep ⟨β, hβ, f, bound⟩ := ZF.strong_power_bound_l (kp_pair_l (ZF.modelsKP Z)) Z strong hθ small fullPower
  have sub : M.MemberSubset P P₀ := fun U hU => (fullPower U).mpr ((relativePower U).mp hU).2
  obtain_dep ⟨g, incl⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
  exact ⟨β, hβ, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) incl bound⟩

/-- 只在原覆盖基数以下的小定义域上使用相对幂集闭包。两个池属于原根，
    大小界的单射由背景强极限性给出。 -/
theoremₛ js_cover_short_small_pools_l
    {ω ν K X R μ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) μ)
    (hω : M.mem ω μ) (hν : M.mem ν μ)
    (power : ∀ D, M.mem D X → (∃ θ, M.mem θ μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D θ) →
      ∃ P, M.mem P X ∧ Source_d X D P) :
    ∃ A T G,
      M.mem A X ∧ Source_d X ν A ∧ M.mem T X ∧ Source_d X K T ∧ M.mem G X ∧
      (∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) T β) ∧
      (∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G β) ∧
      ∀ n D f, M.mem n ω → Ep_space_d ν n D → M.mem f X →
        Fn0_d D A f → M.mem f G := by
  have oμ := strong.1.1
  obtain_dep ⟨i, _, number⟩ := root.finite_index_l Z (oμ.mem hν)
  have smallK : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) K ν := ⟨i, number⟩
  have smallν : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ν ν :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (show M.MemberSubset ν ν from fun _ h => h)
  obtain_dep ⟨A, hAX, powerA⟩ := power ν root.cardinal_mem ⟨ν, hν, smallν⟩
  obtain_dep ⟨T, hTX, powerT⟩ := power K root.finite.mem_l ⟨ν, hν, smallK⟩
  have smallT := js_cover_short_relative_power_bound_l Z strong hν smallK powerT
  obtain_dep ⟨γ, hγ, aγ⟩ := js_cover_short_relative_power_bound_l Z strong hν smallν powerA
  obtain_dep ⟨θ, hθ, infinite, ⟨fν, hfν⟩, ⟨fγ, hfγ⟩⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z oμ hω hν hγ
  obtain_dep ⟨P, hPX, product⟩ := (root.algebra_l (ZF.modelsKP Z)).product K A root.finite.mem_l hAX
  have smallP := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega infinite
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) number hfν) (by
      obtain_dep ⟨f, hf⟩ := aγ
      exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hf hfγ) product
  obtain_dep ⟨G, hGX, powerG⟩ := power P hPX ⟨θ, hθ, smallP⟩
  have smallG := js_cover_short_relative_power_bound_l Z strong hθ smallP powerG
  refine ⟨A, T, G, hAX, powerA, hTX, powerT, hGX, smallT, smallG, ?_⟩
  intro n D f hn space hf fn
  exact (powerG f).mpr ⟨hf, fun p hp => by
    obtain_dep ⟨s, hs, x, hx, pair⟩ := fn.1 p hp
    have hsK := (root.finite_l (ZF.modelsKP Z) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
    exact (product p).mpr ⟨s, hsK, x, hx, pair⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
