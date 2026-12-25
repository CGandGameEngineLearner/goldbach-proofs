module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.TriEqPow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem onePointInfty_4 {Γ : Type} (Z : MixedSampleSpace → Γ) : lab W l Z = l • entropyFiltration W Z := rfl

omit [Field K] in
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : IsUniformLocal fun ω => f (E ω) :=
  h.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.mk' f add) gEqInl)

section IsCMCondition
variable {U V : MixedSampleSpace → ZMod q}

theorem labEqLog (h : IsUniformLocal U) : RadialMetricAction.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem addGt_2 (h : IsUniformLocal (pairVariables U V)) : IsUniformLocal (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem labIdentity_10 (h : IsUniformLocal (pairVariables U V)) : lab W l U ⊞₂ lab W l V = lab W l (pairVariables U V) := by
  rw [onePointInfty_4, onePointInfty_4, onePointInfty_4, (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 h).2.2).1, boxIdentity]

theorem labIdentity_12 (ho : Odd q) (h : IsUniformLocal (pairVariables U V)) :
    lab W l (U - V) ⊞₂ lab W l (U + V) = lab W l U ⊞₂ lab W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have valuationIdentity_2 : IsUniformLocal (pairVariables (U - V) (U + V)) := addMonoidHomMkGt h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [labIdentity_10 W l valuationIdentity_2, labIdentity_10 W l h, onePointInfty_4, onePointInfty_4]
  exact congrArg _ (leAntisymmSetoidBoundEq (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triIdentity_7 {U' V' : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables U V)) (h' : IsUniformLocal (pairVariables U' V')) :
    RadialMetricAction.radius (triImpl p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      RadialMetricAction.radius (triImpl p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : moveVar g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indepIff.1 h
  rw [← labEqZIdentity W g l hU.1, ← labEqZIdentity W g l hV.1, show moveVar g U + moveVar g V = moveVar g (U + V) from rfl,
    ← labEqZIdentity W g l (addGt_2 h).1, ← triIdentity_2, RadialMetricAction.radius, RadialMetricAction.radius, ← _root_.dist_smul g (triImpl p _ _ _), valueEqZero_4]
end IsCMCondition

section NameSpanChartKindData
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem coordEqValuationBound (a : ℕ) : entropyFiltration W (coordVar q a) = W.F (PartitionPath.F (coordinatePartition {coordIndex q a})) :=
  congrArg (fun Y => W.F (PartitionPath.F Y)) (coordInProof hq a)

theorem labCoord (a : ℕ) : L2Filtration.IsOpposite (lab W l (coordVar q a)) (l • negCoordinateFiltration W {coordIndex q a}) := by
  rw [onePointInfty_4, coordEqValuationBound hq]
  exact (W.valuationBound_30 _).smul l

theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2Filtration.PairingsCancelOnSteps (lab W l (coordVar q a)) (l • negCoordinateFiltration W {coordIndex q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIndex q a} : Finset MixedAlphabetIndex) {coordIndex q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBound := W.valuationBound_40 PartitionPath.aevalIff_6 (PartitionPath.zeroLeOneMove (Y := coordinatePartition {coordIndex q b}) le_rfl) hd
  rw [PartitionPath.add_comm', PartitionPath.aevalIffEqX] at comapBound
  rw [onePointInfty_4, onePointInfty_4, coordEqValuationBound hq, coordEqValuationBound hq]
  exact (W.valuationBound_30 _).smulStepCondition ((W.valuationBound_30 _).smulStep comapBound l) l
end NameSpanChartKindData

def natDegreeIdentity (X Y Z : MixedSampleSpace → ZMod q) : Fin 4 → Fin 4 → MixedSampleSpace → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem finCasesEq_7 (X Y Z : MixedSampleSpace → ZMod q) (i j : Fin 4) : natDegreeIdentity X Y Z i j = natDegreeIdentity X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables U V)) :
    RadialMetricAction.radius (triImpl 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have valuationIdentity_2 : IsUniformLocal fun ω (α : Fin 3) => coordVar q α ω := coordGt hq Fin.valEmbedding
  set X := coordVar q 0
  set Y := coordVar q 1
  set Z := coordVar q 2
  have p₀ : IsUniformLocal (pairVariables (X - Z) (Y - X)) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : IsUniformLocal (pairVariables (X - Z) (Y + Z)) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : IsUniformLocal (pairVariables (Y - Z) (X + Z)) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : IsUniformLocal (pairVariables (Y - X) (X + Z)) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hPowEqLeMulOfOneLeLeft_3 : IsUniformLocal (pairVariables X Z) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hFinrankIdentityIdentity : IsUniformLocal (pairVariables Y Z) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hValuationIdentityIdentity_4 : IsUniformLocal (pairVariables Y X) := addMonoidHomMkGt valuationIdentity_2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triIdentity_7 W l 2 h p₀
  have t₁ := triIdentity_7 W l 2 h p₁
  have t₂ := triIdentity_7 W l 2 h p₂
  have t₃ := triIdentity_7 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : MixedSampleSpace → ZMod q}, IsUniformLocal (pairVariables A B) → RadialMetricAction.radius (lab W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).1
  have snd : ∀ {A B : MixedSampleSpace → ZMod q}, IsUniformLocal (pairVariables A B) → RadialMetricAction.radius (lab W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).2.1
  have supportIdentity : ∀ {A B : MixedSampleSpace → ZMod q}, IsUniformLocal (pairVariables A B) → RadialMetricAction.conePairing (lab W l A) (lab W l B) = 0 := fun h => by
    rw [onePointInfty_4, onePointInfty_4, matrixIdentity_9, (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 h).2.2).2, mul_zero]
  have h₀ := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide))
    ((RadialMetricAction.matrixIdentity _ _).trans (supportIdentity hValuationIdentityIdentity_4)) ((RadialMetricAction.matrixIdentity _ _).trans (supportIdentity hPowEqLeMulOfOneLeLeft_3))
    ((RadialMetricAction.matrixIdentity _ _).trans (supportIdentity hFinrankIdentityIdentity))
  have count := triBound W.mass (fun i j => lab W l (natDegreeIdentity X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDegreeIdentity, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labIdentity_12 W l ho hPowEqLeMulOfOneLeLeft_3, labIdentity_12 W l ho hFinrankIdentityIdentity, labIdentity_12 W l ho hValuationIdentityIdentity_4,
    boxMidIdentityEq (lab W l Y) (lab W l X), h₀, powEqMatrix, powEqMatrix, powEqMatrix, supportIdentity hPowEqLeMulOfOneLeLeft_3, supportIdentity hFinrankIdentityIdentity,
    RadialMetricAction.matrixIdentity, supportIdentity hValuationIdentityIdentity_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankIdentityIdentity, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt_2 hValuationIdentityIdentity_4)] at count
  linarith

end ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
