module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardLeSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SupportLeCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PairMemDomUpperData

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

def cardElim_4 {C : Type} (r : CardMonoCondition C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open KroneckerMapTagTheory in
theorem cardElimBound {C C' : Type} {r : CardMonoCondition C Unit} {r' : CardMonoCondition C' Unit} {r₂ : CardMonoCondition (C × C') Unit} {c₀ : C} {tagInProof_10 : C'}
    (h₀ : r.ackMembership ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.ackMembership ⟨(), 0⟩ ⟨tagInProof_10, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    cardElim_4 r c₀ a v * cardElim_4 r' tagInProof_10 a' v' ≤ cardElim_4 r₂ (c₀, tagInProof_10) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.hcolsMatrix
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨tagInProof_10, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [cardIdentity_54, h₀, mul_one]
  have heImpl : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [cardIdentity_54, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : relToReal_2 ω.M.toMeasuredSubmoduleSystem (.pow (ρ × ρ') (ω.K k)) (supportLeCard ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [supportLeCard, eNNRealToRealGt, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (supportLeCard ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    relDistinct_11 ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      relToReal_2 ω.M.toMeasuredSubmoduleSystem (.pow (ρ × ρ') (ω.K k)) (supportLeCard ω k a v a' v' ⊓ supportLeCard ω k e 1 a' v') =
        cardElim_4 r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [addIdentity_205 (T := supportLeCard ω k a v a' v' ⊔ supportLeCard ω k e 1 a' v') (by rw [elimIdentity_22]; exact fin _ _ _ _)
      (leSupRightLe_3 ..) (leSupRightLe_3 ..) le_sup_left le_sup_right, elimIdentity_22, len, len, len, he, cardElim_4]
    ring
  have four := addBound_145 (leSupRightLe_3 ω k a v a' v') (leSupRightLe_3 ω k a v e' 1) (leSupRightLe_3 ω k e 1 a' v')
    (leSupRightLe_3 ω k e 1 e' 1) (by rw [elimIdentity_25, elimIdentity_25, elimIdentity_22]; exact fin _ _ _ _)
  rw [elimIdentity_25, elimIdentity_25, meet, meet, meet, heImpl] at four
  have unit : supportLeCard (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      isUnitGtElim ω k (fun _ : ρ × ρ' => ⟨(c₀, tagInProof_10), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [supportLeCard, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have hLenIdentity_2 := len e 1 e' 1
  rw [unit, eNNRealToRealGt, he, heImpl] at hLenIdentity_2
  rw [unit, supportLeCard, elimIdentity_28, hLenIdentity_2] at four
  rw [cardElim_4.eq_1 r', cardElim_4.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.IsPositivelyHomogeneous) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem tagLePow (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    {c₀ : C} {r : CardMonoCondition C Unit}, KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * cardElim_4 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, cardElim_4] using W.cardLeMul_4 hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.tagEqMul hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have coneInProof_19 := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at coneInProof_19
    simp only [Tag.mul] at square
    rw [coneInProof_19, NNReal.coe_mul, ← sq] at square
    have fromColsBound := cardElimBound W.ackMembershipEqExp W.ackMembershipEqExp mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem cardElimLeMul {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {c₀ : C}
    {r : CardMonoCondition C Unit} (W : KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    cardElim_4 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / cardElim_4 r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact tagLePow hF h0 h1 k W a v
end powers

theorem elimDistinctFilter {F : Flat} (hF : F.IsPositivelyHomogeneous) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : IdealMembershipCondition (𝒱 : Filter S) u)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).MvPolynomialLenData) {r : CardMonoCondition C Unit}
    (hr : TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) 1 (injectiveEqAlgebraMap u)
      (fun _ z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2)) r) (hc : ∀ c, r.TagMatrixCondition c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := KroneckerMapTagTheory.elimLeAdd r ⟨(), 0⟩ hc a v h0
    rw [W.expIdentity_55 hF _ a v c, KroneckerMapTagTheory.cardIdentity_54, W.ackMembershipEqExp] at h
    linarith
  ·
    have bound : cardElim_4 r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (cardElimLeMul hF hl.1 hl.2 W _ v).trans_eq (W.expIdentity_55 hF _ a v (l * c))
    rw [cardElim_4, W.expIdentity_55 hF _ a v c] at bound
    linarith

end ArithmeticProofFramework.FlatRealization
