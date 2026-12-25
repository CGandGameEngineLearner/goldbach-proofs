module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.CombBoxCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem valuedLeMultiplicative (S : ∀ n, mvPolynomialInProof_2 K p n) (d : ∀ n, ZModSubAppLeComapData (S n).O.a (S (n + 1)).O.a)
    (aevalIff_3 : ∀ n, ∀ i ≤ n, (d n).NullCondition ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : FamIsClosedIInterData K (eventuallyFixingGL p)) (l : ∀ n, ZModSubAppLeComapData (S n).O.a Ω.a) (Y : ℕ → PointHyperplaneModel Ω.a),
      ∀ n, ∀ i ≤ n, (l n).NullCondition ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := evalEqTotalDegree (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, radius (((S n).G i).f 0) = radius (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(aevalIff_3 n i hn).1, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, ih]
  have comapBound : ∀ i, (l i).DifferentiableOnIccCondition ((S i).G i) := fun i =>
    matrixIdentityTop _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(aevalIff_3 n i hn).1, (aevalIff_3 n i hn).2, by rw [← norm i n hn]; exact (matrixIdentity_21 ((S n).G i).antipodal).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (comapBound i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact nullCondition_6 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (aevalIff_3 n i hn).1, comm], by rw [ih.2, (aevalIff_3 n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem combBoxCondition.nullCondition {n : ℕ} {S : mvPolynomialInProof_2 K p (n + 1)} {t : SubmoduleSystemSubElimInrDepthData} (h : combBoxCondition S.G n t) {Ω : FamIsClosedIInterData K (eventuallyFixingGL p)}
    {l : ZModSubAppLeComapData S.O.a Ω.a} {Y : ℕ → PointHyperplaneModel Ω.a} (hl : ∀ i ≤ n + 1, l.NullCondition (S.G i) (Y i)) : combBoxCondition Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => boxCondition_6 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).nullCondition S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem existsSubgroupZModNullCondition (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) (τ : ℕ → SubmoduleSystemSubElimInrDepthData) :
    ∃ (Ω : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a Ω.a) (Y : ℕ → PointHyperplaneModel Ω.a), d.NullCondition X (Y 0) ∧
      (∀ i j, Compatible (Y i) (Y j)) ∧ ∀ n, combBoxCondition Y n (τ n) := by
  choose next d aevalIff_3 done using fun n (S : mvPolynomialInProof_2 K p n) => S.polynomialIdentity_2 (τ n)
  let S : ∀ n, mvPolynomialInProof_2 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.topConstSmul⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := valuedLeMultiplicative S (fun n => d n (S n)) fun n => aevalIff_3 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).nullCondition (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).topBoxCondition (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory_2
