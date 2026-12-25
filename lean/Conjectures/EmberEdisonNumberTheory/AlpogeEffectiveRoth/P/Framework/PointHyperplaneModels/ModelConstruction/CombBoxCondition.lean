module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
theorem boxCondition_6 {d : ZModSubAppLeComapData a b} {X Y Z : PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel b} (h : IsBoxSum X Y Z)
    (hX : d.NullCondition X X') (hY : d.NullCondition Y Y') (hZImpl : d.NullCondition Z Z') : IsBoxSum X' Y' Z' := by
  have hc := (hX.topBoxCondition hY h.1).1
  have hb := hX.mprInProof hY h (boxConditionBox hc)
  exact ⟨hc, hZImpl.1.trans hb.1.symm, hZImpl.2.trans hb.2.symm⟩
theorem matrixIdentityTop (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a) (h : conePairing (d.linearMapIff (X.f 0)) (d.linearMapIff (X.h 0)) = -radius (X.f 0) ^ 2) :
    d.DifferentiableOnIccCondition X := by
  refine valueEqZero_68 ?_ ?_
  · rw [ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, (matrixIdentity_21 X.antipodal).1]
  · rw [h, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq]
end Images

inductive SubmoduleSystemSubElimInrDepthData : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty SubmoduleSystemSubElimInrDepthData := ⟨.adj 0⟩
theorem tIdentity_10 : ∃ τ : ℕ → SubmoduleSystemSubElimInrDepthData, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat SubmoduleSystemSubElimInrDepthData
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure mvPolynomialInProof_2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : FamIsClosedIInterData K (eventuallyFixingGL p)
  G : ℕ → PointHyperplaneModel O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)
section Snoc
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G : ℕ → PointHyperplaneModel a} {n : ℕ} {W : PointHyperplaneModel a}
def iteEqLeftIteEqRight (G : ℕ → PointHyperplaneModel a) (n : ℕ) (W : PointHyperplaneModel a) (i : ℕ) : PointHyperplaneModel a := if i ≤ n then G i else W
theorem iteEqLeftIteEqRightEq_4 {i : ℕ} (h : i ≤ n) : iteEqLeftIteEqRight G n W i = G i := ite_eq_left h
theorem addEqW_2 : iteEqLeftIteEqRight G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem unfoldExacts_4 (h : ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)) (hW : ∀ i ≤ n, Compatible (G i) W) (i j : ℕ) :
    Compatible (iteEqLeftIteEqRight G n W i) (iteEqLeftIteEqRight G n W j) := by
  unfold iteEqLeftIteEqRight
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.topConstSmul]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def combBoxCondition {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (G : ℕ → PointHyperplaneModel a) (n : ℕ) : SubmoduleSystemSubElimInrDepthData → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsBoxSum ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → ExpSymCondition (G i) (G (n + 1))
private theorem nullConditionBound {n : ℕ} (S : mvPolynomialInProof_2 K p n) (W : PointHyperplaneModel S.O.a) (hW : ∀ i ≤ n, Compatible (S.G i) W) (t : SubmoduleSystemSubElimInrDepthData)
    (h : combBoxCondition (iteEqLeftIteEqRight S.G n W) n t) :
    ∃ (T : mvPolynomialInProof_2 K p (n + 1)) (d : ZModSubAppLeComapData S.O.a T.O.a), (∀ i ≤ n, d.NullCondition (S.G i) (T.G i)) ∧ combBoxCondition T.G n t :=
  ⟨⟨S.O, iteEqLeftIteEqRight S.G n W, fun i _ j _ => unfoldExacts_4 S.compat hW i j⟩, (SubAppZModLeComapData.reflImpl _).valueNonnegPolynomialLe,
    fun i hi => by simp only [iteEqLeftIteEqRightEq_4 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem mvPolynomialInProof_2.polynomialIdentity_2 {n : ℕ} (S : mvPolynomialInProof_2 K p n) (t : SubmoduleSystemSubElimInrDepthData) :
    ∃ (T : mvPolynomialInProof_2 K p (n + 1)) (d : ZModSubAppLeComapData S.O.a T.O.a), (∀ i ≤ n, d.NullCondition (S.G i) (T.G i)) ∧ combBoxCondition T.G n t := by
  have idle : ∀ i ≤ n, Compatible (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := boxConditionBox ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, Compatible (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [PointHyperplaneModel.xIdentity_5] using (S.compat k hk l hl).smul c 1
      refine nullConditionBound S _ (fun k hk => (hs.topBoxCondition (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [iteEqLeftIteEqRightEq_4 hi, iteEqLeftIteEqRightEq_4 hj, addEqW_2]
    · exact nullConditionBound S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, aevalIff_3, hP, hMem_6⟩ := algebraMapEqIsUnit S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → PointHyperplaneModel O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at aevalIff_3 hP hMem_6
      have hc : ∀ k ≤ n, ∀ l ≤ n, Compatible (G k) (G l) := fun k hk l hl =>
        ((aevalIff_3 ⟨k, hk⟩).topBoxCondition (aevalIff_3 ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', iteEqLeftIteEqRight G n P, fun k _ l _ => unfoldExacts_4 hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [iteEqLeftIteEqRightEq_4 hk]
        exact aevalIff_3 ⟨k, hk⟩
      · change ExpSymCondition (iteEqLeftIteEqRight G n P i) (iteEqLeftIteEqRight G n P (n + 1))
        rwa [iteEqLeftIteEqRightEq_4 h, addEqW_2]
    · exact nullConditionBound S _ idle _ fun hi => absurd hi h

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
