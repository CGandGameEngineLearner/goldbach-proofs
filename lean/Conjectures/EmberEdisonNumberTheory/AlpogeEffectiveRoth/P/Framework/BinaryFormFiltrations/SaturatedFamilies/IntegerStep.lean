module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.NotInPrime
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.PowIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.IsComplStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem powIdentity_320 {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = stabInProof_2 K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hdivImpl : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [stabInProof_2, ← powIdentity_128 K p _ hn k, ← hdivImpl, ← powIdentity_115, Ring.choose_natCast, Int.cast_natCast]

variable (T : ComplIsComplStepRevData M) (G : SubalgebraEndIdemSupportIdentityData_2 M) {idealMvPolynomial_2 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem valLeNotInPrime (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ idealMvPolynomial_2 i) (h₂ : ∀ i, idealMvPolynomial_2 i ≤ G.valuationStrictBound_2 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hgeImpl : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.oneLeFinrank (H + 1))
    (hIcoMembership_2 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ idealMvPolynomial_2 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ notInPrime G idealMvPolynomial_2 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := valIffSum.1 (iffIffSub_3.1 hy)
  obtain ⟨hf, hcoImpl⟩ := subIff_18.1 hf
  have supportLeLog : (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ analyticAtIdentity (notInPrime G idealMvPolynomial_2 N) := by
    refine sumMemNotInPrime G h₁ h₂ fun H hH i => ?_
    have toExtInProof_20 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (hALe ((T.x₀.anti (by exact_mod_cast hi)).trans (hgeImpl H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (hALe ((T.x'.anti ?_).trans (hIcoMembership_2 H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (powIdentity_320 p hn (by linarith) (by linarith)))
  have := add_mem (hALe (le_sup_left (b := notInPrime G idealMvPolynomial_2 N)) (hcoImpl (p ^ q * n))) (hALe le_sup_right supportLeLog)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem relLeCard (f : M.toSubmoduleSystem.subalgebraEnd) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.subInProof_3 f ≤ P' ⊔ B) :
    RealValuedLattice.rel (P.subInProof_3 f : M.Sub Unit) P' ≤ rank P - rank Y + rank B := by
  refine (RealValuedLattice.relBound_2 (L := M.Sub Unit) _ (Y.subInProof_3 f) _).trans (add_le_add ?_ ?_)
  · rw [RealValuedLattice.rel, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneLLe f hY)]
    exact infLeInfRightSub f hY
  · refine (RealValuedLattice.relBound_3 h _).trans ?_
    rw [RealValuedLattice.relEqSub_2, sup_right_comm, sup_idem, subCardEq, subCardEq]
    linarith [addBound_38 P' B]

theorem stepIdentity_15 (R : ℕ) (z : M.F) (m : ℤ) :
    (roundedTruncation R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem zIdentityLeStep {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (roundedTruncation R z).step m ≤ z.step m := by
  rw [stepIdentity_15, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem stepLeZIdentity {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (roundedTruncation R z).step m := by
  rw [stepIdentity_15, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure SubringGenEvalCanData (M : FiniteMassSubmoduleSystem.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : SubalgebraEndIdemSupportIdentityData_2 M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.oneLeFinrank i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.valuationStrictBound_2 i = L'.step (-(i * h))

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData M)

theorem isComplMvPolynomial {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((roundedTruncation R (Λ • S.L₀)).step m) ((roundedTruncation R ((Λ • S.L').shift 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, stepIdentity_15, stepIdentity_15]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), L2Filtration.natAbsEqStep,
      L2Filtration.stepBoundInProof hΛ, L2Filtration.stepBoundInProof hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def lab {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : ComplIsComplStepRevData M :=
  ⟨roundedTruncation R (Λ • S.L₀), roundedTruncation R ((Λ • S.L').shift 1), roundedTruncation R (Λ • S.L₁), R, rangeStepIdentity _ _,
    rangeStepIdentity _ _, rangeStepIdentity _ _, S.isComplMvPolynomial hΛ R⟩

def idealMvPolynomial_2 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem relLeLab {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (monicInProof_36 : 0 < W) (hWLePow : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (hvImpl : v ≠ 0) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (radius (S.lab hΛ R).x₁ ^ 2 - radius ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) ^ 2) / 2 / W ^ 2 + rank (notInPrime S.G (S.idealMvPolynomial_2 θ) N) := by
  have hNNRealIdentity_15 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have hMulNonnegIffOfPosLeftIdentity : 0 ≤ θ := (mul_nonneg_iff_of_pos_left hNNRealIdentity_15).1 (hW ▸ W.cast_nonneg)
  have hLeOfMulLeMulLeftIdentity_4 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLePow) hNNRealIdentity_15
  have hPowEqTransLe_2 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast monicInProof_36.trans_le hWLePow
  have hPowIdentity_238 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWLePow
  obtain ⟨hβ₁, hOneBound_49⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.lab hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.scalarColumnImageStrictBound hvImpl (s₀ := s₀) monicInProof_36 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := valLeNotInPrime p T S.G (idealMvPolynomial_2 := S.idealMvPolynomial_2 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (stepLeZIdentity (Λ • S.L₁) (by omega))
      rw [L2Filtration.stepBoundInProof hΛ]
      refine S.L₁.anti ((div_le_iff₀' hNNRealIdentity_15).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (zIdentityLeStep (Λ • S.L₁) (by omega)).trans ?_
      rw [L2Filtration.stepBoundInProof hΛ]
      refine S.L₁.anti ((le_div_iff₀' hNNRealIdentity_15).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (RealValuedLattice.relBound_3 (SubmoduleSystem.Sub.monotoneLLe _ low) _).trans ((RealValuedLattice.relBound _ high).trans
      ((relLeCard _ (valBound _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (zIdentityLeStep (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [L2Filtration.stepBoundInProof hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (zIdentityLeStep _ (by nlinarith)).trans (le_of_eq ?_)
    rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hΛ, idealMvPolynomial_2, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end SubringGenEvalCanData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
