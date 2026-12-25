import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.LogBound

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable [CardNatAbsCondition]

namespace LengthFilterLeOfFnEqMapTheory_2

private theorem addIdentity_123 {α : Type} (a b : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (a ⊓ b) = subalgebraMvPolynomial_2 a + subalgebraMvPolynomial_2 b := rfl
private theorem atomEqOne {α : Type} (a : α) : subalgebraMvPolynomial_2 (submoduleInProof_6.atom a) = 1 := rfl
private theorem forAllDataIff {α : Type} (q : α → Prop) (a b : submoduleInProof_6 α) : (a ⊓ b).ForAllDataInProof q ↔ a.ForAllDataInProof q ∧
    b.ForAllDataInProof q := Iff.rfl

private theorem sumIdentity_49 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ l : List (submoduleInProof_6 α), subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = subalgebraMvPolynomial_2 x₀ +
    (l.map subalgebraMvPolynomial_2).sum
  | [] => by simp [submoduleInProof_6.submoduleInProof_45]
  | a :: l => by
    have ih := sumIdentity_49 x₀ l
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

theorem forAllData {α : Type} {q : α → Prop} (x₀ : submoduleInProof_6 α) (h₀ : x₀.ForAllDataInProof q) :
    ∀ l : List (submoduleInProof_6 α), (∀ w ∈ l, w.ForAllDataInProof q) → (submoduleInProof_6.submoduleInProof_45 x₀ l).ForAllDataInProof q
  | [], _ => by simpa [submoduleInProof_6.submoduleInProof_45] using h₀
  | a :: l, h => by
    have ih := forAllData x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, submoduleInProof_6.ForAllDataInProof]
    exact ⟨h a (by simp), ih⟩

private theorem addBound_107 {ι V : Type} (o : V) (r : SubmoduleAtomRulesData ι V) (c : ℕ) (h : ∀ f ∈ r.pl, subalgebraMvPolynomial_2 f.P ≤ c) :
    subalgebraMvPolynomial_2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatrixSubmoduleArithmeticAction ι V), (∀ f ∈ L, subalgebraMvPolynomial_2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ submoduleInProof_6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map subalgebraMvPolynomial_2).sum ≤ L.length *
          (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addIdentity_123, atomEqOne]
      nlinarith
  unfold SubmoduleAtomRulesData.K
  rw [sumIdentity_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1

private theorem forAllData_4 {ι V : Type} (o : V) (r : SubmoduleAtomRulesData ι V) (q : IhCases ι V → Prop) (hc : q
    (IhCases.c r.ω r.γ))
    (hplImpl : ∀ f ∈ r.pl, f.P.ForAllDataInProof q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllDataInProof q := by
  unfold SubmoduleAtomRulesData.K
  refine forAllData (q := q) (submoduleInProof_6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplImpl f hf).1, (hplImpl f hf).2⟩

section logBound_167
variable {k s : ℕ}

private theorem valuePos_28 (hk : 1 ≤ k) : 0 < DepZMODTheory.explicitBounds_16 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_16; positivity

private theorem oneBound_79 (hk : 1 ≤ k) : DepZMODTheory.explicitBounds_16 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_16
  rw [div_le_one (by positivity)]
  nlinarith

private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ DepZMODTheory.explicitBounds_23 k s j := by
  have he := valuePos_28 hk
  unfold DepZMODTheory.explicitBounds_23 DepZMODTheory.explicitBounds_28
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

private theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : DepZMODTheory.explicitBounds_23 k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_23 DepZMODTheory.explicitBounds_28
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ DepZMODTheory.explicitBounds_16 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : DepZMODTheory.explicitBounds_16 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (DepZMODTheory.explicitBounds_16 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ DepZMODTheory.explicitBounds_12 k s := by
  unfold DepZMODTheory.explicitBounds_12
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)

theorem oneBound_35 (hk : 1 ≤ k) : DepZMODTheory.explicitBounds_12 k s ≤ 1 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold DepZMODTheory.explicitBounds_12
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith

private theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ DepZMODTheory.explicitBounds_36 k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)

private theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : DepZMODTheory.explicitBounds_36 k s j ≤ 1 + 2 * k := by
  unfold DepZMODTheory.explicitBounds_36
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - DepZMODTheory.explicitBounds_12 k s)]

private theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : DepZMODTheory.maxInProof_20 k s j G ≤ k :=
    by
  unfold DepZMODTheory.maxInProof_20 DepZMODTheory.explicitBounds_55
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Impl : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBound_2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg hG0Impl
          (by linarith : (0 : ℝ) ≤ 2 * DepZMODTheory.explicitBounds_23 k s
              (j - 1) + 4 * DepZMODTheory.explicitBounds_12 k s),
    mul_le_mul_of_nonneg_left hc hG0Impl]

private theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ DepZMODTheory.explicitBounds_32 k s j
    γ' := by
  unfold DepZMODTheory.explicitBounds_32
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith

private theorem powBoundInProof_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤
    (k : ℝ) ^ 2) :
    DepZMODTheory.explicitBounds_32 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold DepZMODTheory.explicitBounds_32
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith

private theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) *
    (W + G + 3) := by
  nlinarith

end logBound_167


section encodeBound
variable {ι V : Type}
private theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SubringLamCondition R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
private theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SubringLamCondition R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
private theorem subalgebraInProof_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).subalgebraInProof A := trivial
end encodeBound

section pointsFin
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private def elimInProof_51 (ι : Type) (s B : ℕ) : Set (DepZMODTheory.PointsImpl ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}

private def ValuationCondition (ι κ φ : Type) (s B k : ℕ) (a : IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι
    s B)) : Prop :=
  a.SubringLamCondition (CardNatAbsCondition.sz k) ∧ a.subalgebraInProof (elimInProof_51 ι s B)

private theorem inlMemElim (B : ℕ) : (Sum.inl () : DepZMODTheory.PointsImpl ι s B) ∈ elimInProof_51 ι s B :=
    by simp [elimInProof_51]
private theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : DepZMODTheory.PointsImpl ι s B) ∈ elimInProof_51 ι s B := by simp [elimInProof_51]

theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))) : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) ∈ DepZMODTheory.univFilter_5 κ i := by
  simp [DepZMODTheory.univFilter_5]
theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) ∈
    DepZMODTheory.univFilter_29 κ := by
  simp [DepZMODTheory.univFilter_29]

private theorem maxLexBound (hR : 3 ≤ CardNatAbsCondition.sz k) (x : ExplicitBoundsCarrier_5 ι φ s k) (l : ι) :
    2 / (CardNatAbsCondition.sz k : ℝ) ≤ (maxLex x l : ℝ) ∧ (maxLex x l : ℝ) ≤ 1 - 1 / (CardNatAbsCondition.sz k : ℝ) :=
        by
  have hvImpl : (x.1 l : ℕ) < CardNatAbsCondition.sz k := (x.1 l).isLt
  have hm2Impl : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ CardNatAbsCondition.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ CardNatAbsCondition.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxLex x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (CardNatAbsCondition.sz k : ℝ) := by
    rw [maxLex, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by omega)
  have hMaxIdentity_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Impl
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ CardNatAbsCondition.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxIdentity_6 hR0Impl.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Impl]
  exact hMLeR_2

private theorem lexEqOne (x : ExplicitBoundsCarrier_5 ι φ s k) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) : (∃ l',
    lexInProof x l = maxLex x l') ∨ lexInProof x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

private theorem lexBound (hR : 3 ≤ CardNatAbsCondition.sz k) (x : ExplicitBoundsCarrier_5 ι φ s k)
    (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) :
    2 / (CardNatAbsCondition.sz k : ℝ) ≤ (lexInProof x l : ℝ) ∧ (lexInProof x l : ℝ) ≤ 1 := by
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by omega)
  have hR3 : (3 : ℝ) ≤ CardNatAbsCondition.sz k := by exact_mod_cast hR
  rcases lexEqOne x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := maxLexBound hR x l'
    have hp : 0 ≤ 1 / (CardNatAbsCondition.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Impl]; linarith, le_rfl⟩

private theorem lexLeOne (hR : 3 ≤ CardNatAbsCondition.sz k) (x : ExplicitBoundsCarrier_5 ι φ s k)
    (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) : lexInProof x l ≤ 1 := by
  have := (lexBound hR x l).2
  exact_mod_cast this

private theorem powNonneg_18 (hk : 1 ≤ k) (x : ExplicitBoundsCarrier_5 ι φ s k)
    (i : Fin s) : 0 ≤ explicitBounds_43 x i ∧ explicitBounds_43 x i ≤ (k : ℝ) ^ 2 := by
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k :=
      by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have hvImpl : (x.2.1 i : ℕ) ≤ k * k * CardNatAbsCondition.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * CardNatAbsCondition.sz k := by
    rw [sq]; exact_mod_cast hvImpl
  unfold explicitBounds_43
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Impl]; exact hVrEqExp⟩


private theorem elimEqCard_3 (i : Fin s) :
    subalgebraMvPolynomial_2 (submoduleArithmetic κ n i : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s
            (DepZMODTheory.constantTupleConstantFamily ι n s k)))) = 1 +
            (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)
      (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)))),
      (∀ b, subalgebraMvPolynomial_2 (f b) = 1) → ((L.map f).map subalgebraMvPolynomial_2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold submoduleArithmetic
  rw [sumIdentity_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]

private theorem inrIdentity_6 (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) (P : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ
    φ s) (DepZMODTheory.PointsImpl ι s
    (DepZMODTheory.constantTupleConstantFamily ι n s k))))
    {f : MatrixSubmoduleArithmeticAction (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k))} (hf : f ∈
        (pointsInProof_3 κ n x i P).pl) :
    f.P = P ⊓ submoduleArithmetic κ n i ⊓ DepZMODTheory.submoduleArithmetic_2 κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = DepZMODTheory.maxInProof_20 k s j (x.2.2.1
          i f') := by
  simp only [pointsInProof_3, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

private theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s)
    (P : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)))) :
        (pointsInProof_3 κ n x i P).pl.length ≤ k := by
  simp only [pointsInProof_3, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

private theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s)
    (P : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)))) :
    subalgebraMvPolynomial_2 ((pointsInProof_3 κ n x i P).K (.inl ())) ≤ 1 + k * (subalgebraMvPolynomial_2 P + (1 +
            (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (pointsInProof_3 κ n x i P) (subalgebraMvPolynomial_2 P + (1 +
      (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrIdentity_6 x i P hf).1, addIdentity_123, addIdentity_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem submodulePointsIdentity (x : ExplicitBoundsCarrier_5 ι φ s k) (j : ℕ) : submodulePoints_2 κ n x (j + 1) =
    if h : j < s then submodulePoints_2 κ n x j ⊓ submodulePoints κ n x ⟨j, h⟩ else submodulePoints_2 κ n x j := rfl

private theorem submodulePointsLeCard (hφ : Fintype.card φ ≤ k) (x : ExplicitBoundsCarrier_5 ι φ s k) :
    ∀ j : ℕ,
    subalgebraMvPolynomial_2 (submodulePoints_2 κ n x j) + (1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := submodulePointsLeCard hφ x j
    rw [submodulePointsIdentity]
    split_ifs with h
    · rw [addIdentity_123]
      have hK : subalgebraMvPolynomial_2 (submodulePoints κ n x ⟨j, h⟩) ≤
          1 + k * (subalgebraMvPolynomial_2 (submodulePoints_2 κ n x j) + (1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (submodulePoints_2 κ n x j)
      calc subalgebraMvPolynomial_2 (submodulePoints_2 κ n x j) + subalgebraMvPolynomial_2 (submodulePoints κ n x ⟨j, h⟩) + (1 +
             (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (subalgebraMvPolynomial_2 (submodulePoints_2 κ n x j) + (1 +
              (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem submodulePointsEqRange (x : ExplicitBoundsCarrier_5 ι φ s k) : ∀ j : ℕ, subalgebraMvPolynomial_2
    (submodulePoints_2 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then subalgebraMvPolynomial_2 (submodulePoints κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, submodulePointsIdentity]
    split_ifs with h
    · rw [addIdentity_123, submodulePointsEqRange x j]; omega
    · rw [submodulePointsEqRange x j]; omega

private theorem cardLePow (hL : ExpVectorCondition ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : ExplicitBoundsCarrier_5 ι φ s k) : ((List.finRange s).map fun i => subalgebraMvPolynomial_2
        (submodulePoints κ n x i)).sum ≤ CardNatAbsCondition.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, subalgebraMvPolynomial_2 (submodulePoints κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then subalgebraMvPolynomial_2 (submodulePoints κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then subalgebraMvPolynomial_2 (submodulePoints κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := submodulePointsEqRange (κ := κ) (n := n) x s
  have h3 := submodulePointsLeCard (κ := κ) (n := n) hφ x s
  have hB := hL.uniformMordellCountSharpEqRoot
  omega

section valuationLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardNatAbsCondition.sz k) (hR3 : 3 ≤ CardNatAbsCondition.sz k)
include hk hR

private theorem submoduleArithmeticSubmodule : (DepZMODTheory.submoduleArithmetic_2 κ n : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ
    s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)))).ForAllDataInProof
    (ValuationCondition ι κ φ s (DepZMODTheory.constantTupleConstantFamily ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk,
      by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩

private theorem submoduleArithmeticSubmodule_2 (i : Fin s) :
    (submoduleArithmetic κ n i : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι
        n s k)))).ForAllDataInProof (ValuationCondition ι κ φ s
        (DepZMODTheory.constantTupleConstantFamily ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold submoduleArithmetic
  refine forAllData (q := ValuationCondition ι κ φ s (DepZMODTheory.constantTupleConstantFamily ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩

include hs hR3 in
private theorem pointsInl (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) (P : submoduleInProof_6 (IhCases
    (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)
    (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k))))
    (hP : P.ForAllDataInProof (ValuationCondition ι κ φ s (DepZMODTheory.constantTupleConstantFamily ι n s k) k)) :
    ((pointsInProof_3 κ n x i P).K (.inl ())).ForAllDataInProof (ValuationCondition ι κ φ s (DepZMODTheory.constantTupleConstantFamily ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_18 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      subalgebraInProof_56 _ _ _⟩
    · show univFilterLex κ x i l ≤ 1
      unfold univFilterLex
      split_ifs
      exacts [lexLeOne hR3 x l, zero_le_one]
    · show 1 / 2 ≤ univFilterLex κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold univFilterLex
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundInProof_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrIdentity_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, submoduleArithmeticSubmodule_2 hk hR i⟩, submoduleArithmeticSubmodule hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + DepZMODTheory.explicitBounds_12 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + DepZMODTheory.explicitBounds_12 k s ≤ _
        rw [hgf]
        nlinarith

include hs hR3 in
private theorem submodulePointsForAllData_2 (x : ExplicitBoundsCarrier_5 ι φ s k) : ∀ j : ℕ, (submodulePoints_2 κ n x j).ForAllDataInProof
    (ValuationCondition ι κ φ s (DepZMODTheory.constantTupleConstantFamily ι n s k) k)
  | 0 => submoduleArithmeticSubmodule hk hR
  | j + 1 => by
    rw [submodulePointsIdentity]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨submodulePointsForAllData_2 x j, pointsInl hk hs hR hR3 x ⟨j, h⟩ _
        (submodulePointsForAllData_2 x j)⟩
    · exact submodulePointsForAllData_2 x j
end valuationLtOne

end pointsFin

end LengthFilterLeOfFnEqMapTheory_2

theorem cardCondition_38 : CardCondition_53 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardNatAbsCondition.sz k := by
    have := CardNatAbsCondition.factorialBound k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ CardNatAbsCondition.sz k := by nlinarith
  have hR3 : 3 ≤ CardNatAbsCondition.sz k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardNatAbsCondition.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ CardNatAbsCondition.sz k
      by omega), (show 0 < CardNatAbsCondition.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) ≤ CardNatAbsCondition.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < DepZMODTheory.depthInProof_3 ι κ φ n s l ∧ DepZMODTheory.depthInProof_3 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ (lexInProof x l : ℝ) ∧ (lexInProof x l : ℝ) ≤ 2 - 1 /
        ((CardNatAbsCondition.sz k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory_2.lexBound hR3 x l
    have hR0Impl : (1 : ℝ) ≤ CardNatAbsCondition.sz k := by exact_mod_cast (show 1 ≤ CardNatAbsCondition.sz k by omega)
    have : 1 / ((CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Impl
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory_2.inlMemElim _
  · show (((List.finRange s).map fun i => pointsInProof_3 κ n x i (submodulePoints_2 κ n x i)).map
      fun r => subalgebraMvPolynomial_2 (r.K (Sum.inl ()))).sum ≤ CardNatAbsCondition.sz k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory_2.cardLePow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory_2.pointsInl hk hs sqrtCard_3 hR3 x i _
      (LengthFilterLeOfFnEqMapTheory_2.submodulePointsForAllData_2 hk hs sqrtCard_3 hR3 x i),
        ?_⟩
    · show IhCases.SubringLamCondition (CardNatAbsCondition.sz k) (IhCases.t (Sum.inr (Sum.inl i) : DepZMODTheory.PointsImpl ι s
        (DepZMODTheory.constantTupleConstantFamily ι n s k)) (DepZMODTheory.univFilter_5 κ i)
        (DepZMODTheory.explicitBounds_12 k s))
      exact (LengthFilterLeOfFnEqMapTheory_2.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory_2.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory_2.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory_2.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory_2.inrIdentity_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show DepZMODTheory.depthInProof_3 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end ExplicitBounds.AtomDepTheory_2
