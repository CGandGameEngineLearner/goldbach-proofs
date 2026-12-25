module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem distIdentity_152 (x : M.F) : dist (x.shift 1) x = √M.mass := by
  rw [← Real.sqrt_sq dist_nonneg, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26,
    L2Filtration.matrixIdentity_33, L2Filtration.natAbsEqAdd]
  congr 1
  rw [show ArithmeticProofFramework.totalRank (M.Sub Unit) = M.mass from rfl]
  ring

theorem distLeAdd_19 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (roundedTruncation R z) z ≤ √M.mass + 1 := by
  filter_upwards [(L2Filtration.tendstoGtDist_2 z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.truncate R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (L2Filtration.distLeMul one_pos _).trans_eq (one_mul _)

theorem powLeAdd_17 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (radius x ^ 2 - radius y ^ 2) / 2 ≤ 4 * c * (radius z + 2 * c) := by
  have h₁ : radius x ≤ dist x z + radius z := dist_triangle x z 0
  have h₂ : radius y ≤ dist y z + radius z := dist_triangle y z 0
  have h₃ : radius z ≤ dist y z + radius y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (radius x - radius y) * (radius x + radius y) ≤ 4 * c * (2 * radius z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (valueNonneg x) (valueNonneg y)) (by positivity)
  linarith

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData M)

theorem stepBoundInProof_37 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    rank (S.G.oneLeFinrank H ⊓ S.idealMvPolynomial_2 θ H) ≤ rank (S.L₀.step (H * S.h)) - rank (S.L₀.step (H * S.h + θ)) := by
  have h := rank_sup_add_rank_inf (S.G.oneLeFinrank H ⊓ S.idealMvPolynomial_2 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.oneLeFinrank H ⊓ S.idealMvPolynomial_2 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.idealMvPolynomial_2 θ H), idealMvPolynomial_2, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.oneLeFinrank H ⊓ S.idealMvPolynomial_2 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, FiniteMassSubmoduleSystem.rank_bot] at h
  linarith [powLePowLeftSuccLeSuccLe le]

theorem notInPrimeBound_2 (hh : 0 < S.h) (ha : ∀ a, S.L₀.rankMeasure {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → rank (notInPrime S.G (S.idealMvPolynomial_2 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((L2Filtration.tendstoGtStep_6 S.L₀).eventually_le_const h3).and
    ((L2Filtration.tendstoGtStep_6 S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (rank (S.L₀.step (H * S.h)) - rank (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuousAtGtStep (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (notInPrimeLeIco _).trans ?_⟩
  have t₀ : rank (S.G.oneLeFinrank N) ≤ ε / 3 := by
    rw [S.ge]; exact (powLePowLeftSuccLeSuccLe (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : rank (S.G.valuationStrictBound_2 (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (powLePowLeftSuccLeSuccLe (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.stepBoundInProof_37 h H]

variable [Infinite K]

def DistCondition (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : ComplIsComplStepRevData M, dist (T.valuationLePow_3.saturatedFiltration.fiber v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem labLeMul (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.DistCondition v Λ → ∀ᶠ R in atTop,
    (radius (S.lab hΛ R).x₁ ^ 2 - radius ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.mass + 1 with hc
  have μ := Real.sqrt_nonneg M.mass
  refine ⟨4 * c * (radius S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [distLeAdd_19 (Λ • S.L₀), distLeAdd_19 (Λ • S.L₁),
    distLeAdd_19 ((Λ • S.L').shift 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (roundedTruncation R ((Λ • S.L').shift 1)) ((Λ • S.L').shift 1) (Λ • S.L')
  rw [distIdentity_152] at d''
  have hx : dist (S.lab hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (powLeAdd_17 hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [valuationIdentity_3, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem relLeNotInPrime {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hvImpl : v ≠ 0) (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.labLeMul v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.relLeLab p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ hvImpl).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem stepBoundInProof_2 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.rankMeasure {a} = 0) {v : K × K} (hvImpl : v ≠ 0)
    (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => RealValuedLattice.aLeB (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.notInPrimeBound_2 (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (RealValuedLattice.relBound _ (S.L₁.anti (by linarith))).trans
    ((S.relLeNotInPrime p hh hvImpl hfix n a β N).trans (h₁ (by positivity)))

end SubringGenEvalCanData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
