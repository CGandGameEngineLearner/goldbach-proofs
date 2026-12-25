import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ArithmeticNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RelMulLeMulOfNonnegRight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RelBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.PowBound

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework E
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)

private theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem sumIdentity_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def submoduleRelativeInequalityAt (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (s : UltrafilterTendstoAtTopRepData) : List (submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)) := T.rules.flatMap fun r =>
  AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) :: (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false f.P, AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}

theorem ruleInProof (h : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) {r : SubmoduleAtomRulesData T.ι T.V}
    (hr : r ∈ T.rules) : (IhCases.t r.z r.T (maxIdentity r.z) : IhCases T.ι T.V).SubringLamCondition T.k :=
  ⟨(show (IhCases.t r.z r.T r.θ : IhCases T.ι T.V).SubringLamCondition T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem forAllDataLeRules (h : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) :
    (∀ x ∈ submoduleRelativeInequalityAt T maxIdentity s, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) ∧ subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) ∧
    ((submoduleRelativeInequalityAt T maxIdentity s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ∈ submoduleRelativeInequalityAt T maxIdentity s ∧
      (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false (r.K T.o)) ∈ submoduleRelativeInequalityAt T maxIdentity s ∧
      ∀ f ∈ r.pl, (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false f.P) ∈ submoduleRelativeInequalityAt T maxIdentity s ∧
        (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ submoduleRelativeInequalityAt T maxIdentity s := by
  have hk : T.k ≤ m := h.k
  have hMaxIdentityIdentity : ∀ r ∈ T.rules, (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)).ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) := fun r hr =>
    (ExplicitBounds.DepSmallCondition.distConditionInr T s m (explicitBounds_69 h) r.z r.T _ (ruleInProof h hl hr)).mono fun _ ha => ha.1
  have hForAllDataIdentity_2 : ∀ r ∈ T.rules, (AtomRulesTheory.up T s false (r.K T.o)).ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) := fun r hr =>
    (ExplicitBounds.DepSmallCondition.distConditionMono T s m (explicitBounds_69 h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataIdentity_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (AtomRulesTheory.up T s false f.P).ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) := fun r hr f hf =>
    (ExplicitBounds.DepSmallCondition.distConditionMono T s m (explicitBounds_69 h) _ ((ExplicitBounds.DepSmallCondition.ruleUnfold_2 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) := fun r hr f hf =>
    (ExplicitBounds.DepSmallCondition.distConditionInr T s m (explicitBounds_69 h) r.z {f.ϖ} r.θ ((ExplicitBounds.DepSmallCondition.ruleHsize T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallImpl : ∀ x ∈ submoduleRelativeInequalityAt T maxIdentity s, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxIdentityIdentity r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hForAllDataIdentity_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hForAllDataIdentity_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupImpl : ∀ (b : Bool) x, subalgebraMvPolynomial_2 (AtomRulesTheory.up T s b x) ≤ c * subalgebraMvPolynomial_2 x := fun b x => ExplicitBounds.DepSmallCondition.cardOneLePow T s m (explicitBounds_69 h) b x
  have hrule : ∀ r ∈ T.rules,
      ((AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) :: (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false f.P, AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          subalgebraMvPolynomial_2).sum ≤ c * (3 * subalgebraMvPolynomial_2 (r.K T.o)) := by
    intro r hr
    have hS1 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) ≤ c := by simpa [srcStrictBound, subalgebraMvPolynomial_2] using hupImpl true (srcStrictBound maxIdentity r)
    have hK := hupImpl false (r.K T.o)
    have hplImpl : ((r.pl.flatMap fun f =>
        [AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false f.P, AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          subalgebraMvPolynomial_2).sum ≤ (r.pl.map fun f => c * (subalgebraMvPolynomial_2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupImpl false f.P
      have h2 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [subalgebraMvPolynomial_2] using hupImpl true (.atom (.t r.z {f.ϖ} r.θ))
      show subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false f.P) +
        (subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have heightLeFinrank := (ExplicitBounds.DepSmallCondition.ruleUnfold_2 T h.wf r hr).1
    have htwo : (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (subalgebraMvPolynomial_2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.oneBound_17 f.P
        omega
    rw [List.sum_map_mul_left] at hplImpl htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * subalgebraMvPolynomial_2 (r.K T.o) = c + c * (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1).sum := by rw [heightLeFinrank]; ring
    have e0 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false (r.K T.o)) =
        subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeffInProof_52 : ((submoduleRelativeInequalityAt T maxIdentity s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ subalgebraMvPolynomial_2 (fun r => c * (3 * subalgebraMvPolynomial_2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * subalgebraMvPolynomial_2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((submoduleRelativeInequalityAt T maxIdentity s).map subalgebraMvPolynomial_2).sum ≤ c * 3 * (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallImpl x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeffInProof_52⟩, coeffInProof_52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) :: (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s false f.P, AtomRulesTheory.up T s true (srcStrictBound maxIdentity r) ⊓ AtomRulesTheory.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ submoduleRelativeInequalityAt T maxIdentity s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AtomRulesTheory.RelativeInequalityAtArithmeticData T s m dp w ε)

theorem maximalIdealIff_3 (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules)
    {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.ixImpl r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (RealValuedLattice.rel S (L.ev T false f.P) +
      RealValuedLattice.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubmodule_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := ExplicitBounds.DepSmallCondition.ruleUnfold_2 T hH.wf r hr
  obtain ⟨hMatrixIdentity_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflIdentity_9 : subalgebraMvPolynomial_2 f.P ≤ T.k := ((ExplicitBounds.DepSmallCondition.ruleHsize T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := ExplicitBounds.DepSmallCondition.distConditionMono T s m (explicitBounds_69 hH) f.P hMatrixIdentity_10
  have hAtomIdentity := ExplicitBounds.DepSmallCondition.distConditionMono T s m (explicitBounds_69 hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have heightLeFinrank : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false f.P) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := ExplicitBounds.DepSmallCondition.cardOneLePow T s m (explicitBounds_69 hH) false f.P
    have h2 := ExplicitBounds.DepSmallCondition.cardOneLePow T s m (explicitBounds_69 hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : subalgebraMvPolynomial_2 (submoduleInProof_6.atom (IhCases.t T.o {f.ϖ} (f.g + r.θ)) : submoduleInProof_6 (IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * subalgebraMvPolynomial_2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflIdentity_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBound_25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBound_2 r hr f hf (P ⊓ O) K
  have hValueIdentity_4 : P ⊓ O ≤ K := (ExplicitBounds.DepSmallCondition.atomLeEval T s L.val r).2 f hf
  rw [show RealValuedLattice.rel (P ⊓ O) K = 0 by simp [RealValuedLattice.rel, inf_eq_left.mpr hValueIdentity_4], mul_zero] at e2
  have e3Impl := L.valuationPrimesLeAdd r hr f hf (AtomRulesTheory.up T s false f.P) (AtomRulesTheory.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBound_25 r hr f hf S aevalMemSubmodule_2 O
  have e5 := L.finBound_2 r hr f hf S P
  have e6 := L.finBound_2 r hr f hf S aevalMemSubmodule_2
  have e7Impl : L.ixImpl r f aevalMemSubmodule_2 O ≤ 7 * w * ε :=
    (explicitBounds_85 L).atomLeMul (explicitBounds_69 hH) hε hw r hr f hf
  have e8 : L.io P O ≤ 3 * w * ε := (explicitBounds_85 L).evalLeMul_3 hε none _ _ hRules hAtomIdentity heightLeFinrank
  change L.ixImpl r f S (P ⊓ O) ≤ L.ixImpl r f S P + L.ixImpl r f S O + L.io P O at e3Impl
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixImpl r f S K ≤ c * (RealValuedLattice.rel S P + RealValuedLattice.rel S aevalMemSubmodule_2) + 10 * w * ε
  rw [mul_add]
  linarith

theorem sumLeRel (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false f.P) +
        RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := ExplicitBounds.DepSmallCondition.ruleHsize T hH.wf T.k le_rfl r hr
  have hN := s.valuePos_7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataIdentity_4 : (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)).ForAllDataInProof (fun a => AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m a ∧ AtomRulesTheory.RelativeInequalityAt.relativeInequalityAt_2 T (some r.z) a) :=
    ExplicitBounds.DepSmallCondition.distConditionInr T s m (explicitBounds_69 hH) r.z r.T _ (ruleInProof hH hl hr)
  have hForAllDataIdentity : (AtomRulesTheory.up T s false (r.K T.o)).ForAllDataInProof (fun a => AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m a ∧ AtomRulesTheory.RelativeInequalityAt.relativeInequalityAt_2 T none a) :=
    ExplicitBounds.DepSmallCondition.distConditionMono T s m (explicitBounds_69 hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) ≤ 7 * m ^ 2 := by
    have h1 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 (srcStrictBound maxIdentity r) :=
      ExplicitBounds.DepSmallCondition.cardOneLePow T s m (explicitBounds_69 hH) true (srcStrictBound maxIdentity r)
    simpa [srcStrictBound, subalgebraMvPolynomial_2] using h1
  have hPowEqBy_9 : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := ExplicitBounds.DepSmallCondition.cardOneLePow T s m (explicitBounds_69 hH) false (r.K T.o)
    have h2 : subalgebraMvPolynomial_2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have heightLeFinrank : subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)).eval L.val ⊔ (AtomRulesTheory.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ) ≤ (AtomRulesTheory.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)).eval L.val ⊓ L.val (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ)) ⊔
        (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T)).eval L.val ≤ (AtomRulesTheory.up T s false (r.K T.o)).eval L.val :=
      (ExplicitBounds.DepSmallCondition.atomLeEval T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ExplicitBounds.DepSmallCondition.evalLeDep T s L.val true (srcStrictBound maxIdentity r)) (ExplicitBounds.DepSmallCondition.evalLeDep T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have sigInProof_8 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixImpl r f (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (srcStrictBound maxIdentity r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataIdentity_4.mono fun _ h => h.1) (hForAllDataIdentity.mono fun _ h => h.1) (hForAllDataIdentity_4.mono fun _ h => h.2)
      (hForAllDataIdentity.mono fun _ h => h.2) heightLeFinrank
      (fun β => (ExplicitBounds.DepSmallCondition.evalLeDep T s L.val true (srcStrictBound maxIdentity r)).trans (ExplicitBounds.DepSmallCondition.depLeSingle T s L.val β)) hCutEqMin
  have hTS : -((3 * (subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (srcStrictBound maxIdentity r)) :=
    (explicitBounds_85 L).mulLeSlope (some r.z) _ hForAllDataIdentity_4 ((Nat.le_add_right _ _).trans heightLeFinrank)
  have hTK : -((3 * (subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (explicitBounds_85 L).mulLeSlope none _ hForAllDataIdentity ((Nat.le_add_left _ _).trans heightLeFinrank)
  have hAddIdentity_67 : (subalgebraMvPolynomial_2 (AtomRulesTheory.up T s true (srcStrictBound maxIdentity r)) : ℝ) + subalgebraMvPolynomial_2 (AtomRulesTheory.up T s false (r.K T.o)) ≤ w := by exact_mod_cast heightLeFinrank
  have equationInProof : -L.Ψ (some r.z) (L.ev T true (srcStrictBound maxIdentity r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddIdentity_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixImpl r f (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false f.P) +
        RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixImpl r f (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false f.P) +
        RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := maximalIdealIff_3 L hH hε hw hr hf (L.ev T true (srcStrictBound maxIdentity r))
        linarith
    rwa [sumIdentity_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumIdentity_193 _ _ _
  rw [hC] at sigInProof_8
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivImpl : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivImpl]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem relLeAdd_2 {𝒲 : List (submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, subalgebraMvPolynomial_2 x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
    (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hRed : L.DepForAllDataCondition_2 T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : submoduleInProof_6 (IhCases T.ι T.V)) (h₁ : AtomRulesTheory.up T s b u ∈ 𝒲) (h₂ : (AtomRulesTheory.up T s b u ⊓ AtomRulesTheory.up T s b' u') ∈ 𝒲) :
    |RealValuedLattice.rel (L.ev T b u) (L.ev T b' u') - RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' u) (G.subInProof_4 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have heightLeFinrank : ∀ x ∈ 𝒲, (subalgebraMvPolynomial_2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (hRed _ h₁) (heightLeFinrank _ h₁)
  have e₂ := le_trans (hRed _ h₂) (heightLeFinrank _ h₂)
  rw [ExplicitBounds.DepSmallCondition.zModIdentity_158 T s p W ζ σ E y' hy b u, ExplicitBounds.DepSmallCondition.zModIdentity_158 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ExplicitBounds.relAbsLe (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem maxIdentity_55 {Q : ℕ} {J : ℝ} (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJ0Impl : 0 ≤ J) (hF : ArithmeticPrimeCondition_3 T s m Q J (submoduleRelativeInequalityAt T maxIdentity s)) : PrimeNeZeroCondition_39 T maxIdentity s m Q J := by
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hqyImpl⟩ := hF M hM hMJ
  have hIdealEqBy : 0 < J := ExplicitBounds.jPos hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := ExplicitBounds.DepSmallCondition.zModEqZero_2 T _ J q y e p y' hT hV hy'
  obtain ⟨hallImpl, -, hmem⟩ := forAllDataLeRules hH hl
  have key := relLeAdd_2 L (by positivity) (fun x hx => (hallImpl x hx).2) ζ σ E y' h0 (hred y' hy')
  have hdpImpl := ExplicitBounds.DepSmallCondition.arithmeticNonneg_3 T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := sumLeRel L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := ExplicitBounds.DepSmallCondition.ruleHsize T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Impl, hC⟩ := ExplicitBounds.sumNonneg_3 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ExplicitBounds.sumBound_127 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false f.P))
    (fun f => RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' (srcStrictBound maxIdentity r)) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' (srcStrictBound maxIdentity r)) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RealValuedLattice.rel (L.ev T true (srcStrictBound maxIdentity r)) (L.ev T false (r.K T.o)))
    (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' (srcStrictBound maxIdentity r)) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) hrule
  have he := ExplicitBounds.DepSmallCondition.powBoundInProof_525 T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Impl hC hValueNonneg_24 hKBound_4
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem preTol {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {S : ExplicitBounds.RootAckPrimesLogSizesData d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3)) (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJ0Impl : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : PrimeNeZeroCondition_39 T maxIdentity s m Q J :=
  have ok := forAllDataLeRules hH hl
  maxIdentity_55 hH hl hJ0Impl (filterVarArithmetic pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end Arithmetic.AbcPolynomialMethod
