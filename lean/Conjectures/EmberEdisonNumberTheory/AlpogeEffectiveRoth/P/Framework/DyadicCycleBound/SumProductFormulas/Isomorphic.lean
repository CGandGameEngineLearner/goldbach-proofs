module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {R X ValuationSubringValuationCondition V : Type} [Fintype X] [Fintype ValuationSubringValuationCondition] [Fintype V] {J γ : ℕ}

lemma canonicalHeightsIff_2 {S : ValuationSubringValuationCondition → Prop} {n : ℕ} (h : distBound_5 S ≤ n) (j : ValuationSubringValuationCondition) : S j ↔ ∃ s : Fin n, canonicalHeights_9 S s = some j :=
  ⟨fun a => ⟨⟨_, (cardLtCardEquivFinLt a).trans_le h⟩, canonicalHeightsIff.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (canonicalHeightsIff.1 a).1⟩

lemma iIdentity {S : ValuationSubringValuationCondition → Prop} {i i' : ℕ} {j : ValuationSubringValuationCondition} (h : canonicalHeights_9 S i = some j) (h' : canonicalHeights_9 S i' = some j) : i = i' :=
  (canonicalHeightsIff.1 h).2.symm.trans (canonicalHeightsIff.1 h').2

def MatrixPosCardBitsData (γ : ℕ) (ac : Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) : Prop := ∀ b, distBound_5 (ac b) ≤ 2 ^ j * cond b 1 γ
def MvPolynomialSubringCondition (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) (v : X) : Prop :=
  MatrixPosCardBitsData γ (ac v) j ∧ (j = 0 ∨ ¬ MatrixPosCardBitsData γ (ac v) (j - 1))
def equivFinInProof_2 (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := canonicalHeights_9 (MvPolynomialSubringCondition γ ac p.1) (Fintype.equivFin _ p.2)

lemma MatrixPosCardBitsData.mono {ac : Bool → ValuationSubringValuationCondition → Prop} {i j : ℕ} (H : MatrixPosCardBitsData γ ac i) (h : i ≤ j) : MatrixPosCardBitsData γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (subInProof_7 h))

variable {ac : X → Bool → ValuationSubringValuationCondition → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma MvPolynomialSubringCondition.isomorphicImpl {i j : ℕ} {v : X} (hi : MvPolynomialSubringCondition γ ac i v) (hj : MvPolynomialSubringCondition γ ac j v) : i = j := by
  have k : ∀ i j, MvPolynomialSubringCondition γ ac i v → MvPolynomialSubringCondition γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma existsCardLeUnivLeMulOfPosRight (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), MvPolynomialSubringCondition γ ac j v := by
  have e : MatrixPosCardBitsData γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma MvPolynomialSubringCondition.logBound {j : ℕ} {v : X} (h : MvPolynomialSubringCondition γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * distBound_5 (ac v true))]

lemma distBoundBound_3 (j : ℕ) :
    distBound_5 (MvPolynomialSubringCondition γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) := by
  rw [distBound_5, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.logBound
  · simp

lemma distBoundLeCond {p : Σ j, Pl j} {v : X} (h : equivFinInProof_2 γ ac Pl p = some v) (b : Bool) :
    distBound_5 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (canonicalHeightsIff.1 h).1.1 b

lemma equivFinIdentity_2 (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, equivFinInProof_2 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := existsCardLeUnivLeMulOfPosRight (ac := ac) hγ h1 v
  have hcap : distBound_5 (MvPolynomialSubringCondition γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((distBoundBound_3 j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (cardLtCardEquivFinLt hj).trans_le hcap⟩⟩, canonicalHeightsIff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := canonicalHeightsIff.1 h
  obtain rfl : i = j := Fin.ext (hi.isomorphicImpl hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma submoduleGtEquivFin {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → ValuationSubringValuationCondition → Prop) (polynomialMvPolynomial_3 : (R → F) → X → ValuationSubringValuationCondition → V → F)
    (ha : ∀ v b j, submoduleInProof_4 q fun κ (_ : Unit) => adjoinEqTop (ac κ v b j)) (hvImpl : ∀ v j k, submoduleInProof_4 q fun κ (_ : Unit) => polynomialMvPolynomial_3 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card V ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    submoduleInProof_4 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (equivFinInProof_2 γ (ac κ) Pl y.1).elim 0 fun v => (canonicalHeights_9 (ac κ v y.2.1) y.2.2.1).elim 0 (polynomialMvPolynomial_3 κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (subInProof_7 hj) (by cases b <;> simp [hγ]))
  have hJImpl := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := submoduleInProof_4.submoduleCard_2 (s := q) (g := fun κ (y : X × ValuationSubringValuationCondition × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => adjoinEqTop (ac κ y.1 b y.2.1)) fun o => o.elim 1 (polynomialMvPolynomial_3 κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (submoduleInProof_4.submoduleGt_11 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, hvImpl ..])
  have g2 := g1.comp (submoduleInProof_4.productSubmodules fun y : X × Bool => submoduleInProof_4.submoduleGtAct (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have continuousLinearMapInProof := g2.comp (submoduleInProof_4.submoduleCard_2 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => adjoinEqTop ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact submoduleInProof_4.submoduleGt_11 (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => adjoinEqTop ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (submoduleInProof_4.submoduleGt_11 (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have subgroupInProof_2 := continuousLinearMapInProof.comp (submoduleInProof_4.productSubmodules fun j : Fin (J + 1) => submoduleInProof_4.submoduleGtAct (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have decayLog := subgroupInProof_2.comp (submoduleInProof_4.submoduleCard_2 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => submoduleInProof_4.submoduleGt_11
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine decayLog.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card ValuationSubringValuationCondition ≤ q := by omega
    clear g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((canonicalHeights_9 (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (polynomialMvPolynomial_3 κ v j)) none = 0) =
      (distBound_5 (ac κ v b) ≤ i) := fun v b i => by rw [← canonicalHeightsIffDistBound]; cases canonicalHeights_9 (ac κ v b) i <;> simp
  simp only [canonicalHeightsIdentity_3, Sum.elim_inl, Sum.elim_inr, pIdentity_11, e, Fin.val_castLE]
  change (canonicalHeights_9 (MvPolynomialSubringCondition γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (canonicalHeights_9 (MvPolynomialSubringCondition γ (ac κ) _) _) _ _ _
  cases canonicalHeights_9 (MvPolynomialSubringCondition γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases canonicalHeights_9 (ac κ _ _) _ <;> rfl

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
