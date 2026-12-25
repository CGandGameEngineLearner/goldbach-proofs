module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory

theorem tendstoGt_21 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → mvPolynomialMatrix A) (β : κ → ℝ) (a : ι → mvPolynomialMatrix A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def evalIff_7 (η : ℝ) : kroneckerMapTraceEnd := adjoinIdentity 1 (fun k => ((b k).evalIff η).up (-β k)) (fun i => ((a i).evalIff η).up (α i)) m

def adjoinIdentity_17 (η : ℝ) : (adjoinIdentity 1 b a m).V → EuclideanPlane := (evalIff_7 b β a α m η).y

def adjoinIdentity_15 (η : ℝ) : ∀ v, (adjoinIdentity 1 b a m).X v → ℝ := (evalIff_7 b β a α m η).wt

theorem evalIffEqAdjoinIdentity (η : ℝ) :
    evalIff_7 b β a α m η = (adjoinIdentity 1 b a m).leftInvSourceEq (adjoinIdentity_17 b β a α m η) (adjoinIdentity_15 b β a α m η) (adjoinIdentity 1 b a m).finsuppStrictBound := rfl

theorem adjoinIdentityIdentity_7 (x y θ : ℝ) :
    adjoinIdentity_17 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentity_17 b β a α m x + θ • adjoinIdentity_17 b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : EuclideanPlane) + !₂[0, 1] = (1 - θ) • ((0 : EuclideanPlane) + !₂[0, 1]) + θ • ((0 : EuclideanPlane) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : EuclideanPlane) = (1 - θ) • (0 : EuclideanPlane) + θ • (0 : EuclideanPlane)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem adjoinIdentityIdentity_5 (x y θ : ℝ) :
    adjoinIdentity_15 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentity_15 b β a α m x + θ • adjoinIdentity_15 b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem evalIffBound (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalIff_7 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (evalIff_7 b β a α m x).ex F 1 + θ * (evalIff_7 b β a α m y).ex F 1 := by
  have h := kroneckerMapTraceEnd.addLePow_11 F (adjoinIdentity 1 b a m) (adjoinIdentity_17 b β a α m x) (adjoinIdentity_17 b β a α m y) (adjoinIdentity_15 b β a α m x)
    (adjoinIdentity_15 b β a α m y) (adjoinIdentity 1 b a m).finsuppStrictBound (adjoinIdentity 1 b a m).finsuppStrictBound hθ one_pos
  rw [← adjoinIdentityIdentity_7, ← adjoinIdentityIdentity_5, ← add_mul, sub_add_cancel, one_mul, ← evalIffEqAdjoinIdentity, ← evalIffEqAdjoinIdentity, ← evalIffEqAdjoinIdentity] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (kroneckerMapTraceEnd.valueNonneg_16 ..)
    (kroneckerMapTraceEnd.valueNonneg_16 ..) (sub_add_cancel ..))

theorem adjoinIdentityEqEvalIff (hF : F.IsPositivelyHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (adjoinIdentity s (fun k => ((b k).evalIff δ).up (-(s * β k))) (fun i => ((a i).evalIff δ).up (s * α i)) m).ex F s =
      (evalIff_7 b β a α m (δ / s)).ex F 1 := by
  rw [evalIff_7, ← evalIffIdentity_3 F hF hs 1 1]
  simp only [TagTransposeTransposeTheory.evalIffIdentity_5, TagTransposeTransposeTheory.evalIffIdentity, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem expIdentity_42 (s G c d : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (evalEqZero s t u).ex F G := by
  rw [← adjoinIdentityIdentity, ← adjoinIdentityIdentity, adjoinIdentityEqExp_4]

theorem evalIffLeExp {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).idealMembership ≤ R)
    (ha : ∀ i, (a i).idealMembership ≤ R) (hB : ∀ k i, (evalEqZero 1 ((b k).evalIff η) ((a i).evalIff η)).ex F 1 ≤ B) :
    (evalIff_7 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have hradImpl (e : mvPolynomialMatrix A) (he : e.idealMembership ≤ R) (c : ℝ) : ((e.evalIff η).up c).idealMembership ≤ R :=
    (e.evalIffEqMul_3 hη.1.le).trans_le ((mul_le_of_le_one_left e.valueNonneg_30 hη.2).trans he)
  rw [kroneckerMapTraceEnd.powIdentity_34 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) ?_ hG.le
  refine (sumBound_51 F zero_le_one _ _ m (fun k => hradImpl _ (hb k) _) (fun i => hradImpl _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [expIdentity_42, kroneckerMapTraceEnd.powIdentity_34 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory
