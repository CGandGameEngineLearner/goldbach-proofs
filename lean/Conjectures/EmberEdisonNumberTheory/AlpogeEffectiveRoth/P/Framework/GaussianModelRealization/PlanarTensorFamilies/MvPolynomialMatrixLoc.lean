module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Submonoid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
variable {A B : Type}

def Loc (e e' : mvPolynomialMatrix A) : Prop :=
  ∃ K ∈ submonoidInProof_11 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv x'

def CramerGeneratesSolutionsGlobalData (e : mvPolynomialMatrix A) (e' : mvPolynomialMatrix B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem locIff {e e' : mvPolynomialMatrix A} : e.MatrixTranslateIsSymmPhaseCases e' ↔ e.CramerGeneratesSolutionsGlobalData e' ∧ e.Loc e' :=
  and_congr_right fun _ => iffSubmonoid_2 e.T e'.T fun x x' => e.supportLeUniv x ≤ e'.supportLeUniv x'

theorem Loc.evalDistinct {e e' : mvPolynomialMatrix A} (h : e.Loc e') (h' : e.CramerGeneratesSolutionsGlobalData e') : e.ZXCondition e' :=
  Relation.ReflTransGen.single (locIff.2 ⟨h', h⟩)

theorem Loc.locInProof_10 {e e' : mvPolynomialMatrix A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ submonoidInProof_11 e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * aevalIdentity_3 (x' = ψ x), mulMemSubmonoid hf (aevalIdentityMemSubmonoid e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, aevalIdentityIdentity_8]
  · obtain ⟨rEqZero, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := aevalIdentityIffP.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero rEqZero h)

theorem Loc.locInProof_5 {e e' : mvPolynomialMatrix A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, aevalIdentity_3 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ submonoidInProof_11 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), aevalIdentityIdentity_8]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := aevalIdentityIffP.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.reflImpl (e : mvPolynomialMatrix A) : e.Loc e :=
  Loc.locInProof_10 id (fun l _ _ h => h l rfl) (fun _ => 1) (submonoidMembership 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem CramerGeneratesSolutionsGlobalData.reflImpl (e : mvPolynomialMatrix A) : e.CramerGeneratesSolutionsGlobalData e := fun l => Or.inr ⟨l, rfl⟩

theorem MatrixTranslateIsSymmPhaseCases.reflImpl (e : mvPolynomialMatrix A) : e.MatrixTranslateIsSymmPhaseCases e := locIff.2 ⟨CramerGeneratesSolutionsGlobalData.reflImpl e, Loc.reflImpl e⟩

def natDegreeNeEval (e : mvPolynomialMatrix A) [Fintype A] (q : B → A → ℚ) : mvPolynomialMatrix B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.natDegreeNeEval [Fintype A] {e e' : mvPolynomialMatrix A} (h : e.Loc e') (q : B → A → ℚ) : (e.natDegreeNeEval q).Loc (e'.natDegreeNeEval q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.comapSubmodule {e e' : mvPolynomialMatrix A} (h : e.Loc e') (f : B → A) : (e.comapSubmodule f).Loc (e'.comapSubmodule f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem addIdentity_55 (e : mvPolynomialMatrix A) (c : ℝ) (x) : (e.up c).supportLeUniv x = e.supportLeUniv x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : mvPolynomialMatrix A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (addIdentity_55 e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (addIdentity_55 e' c' x').symm)⟩

theorem Loc.matrixGeneralLinearGroup {e e' : mvPolynomialMatrix A} (h : e.Loc e') : e.matrixGeneralLinearGroup.Loc e'.matrixGeneralLinearGroup :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, submonoidMembership_2 hK recInProof_2 id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem evalIffEqMul_5 (e : mvPolynomialMatrix A) (t : ℝ) (x : ∀ l, e.X l) : (e.evalIff t).supportLeUniv x = t * e.supportLeUniv x := by
  rw [show e.supportLeUniv x = ∑ l, e.wt l (x l) + e.finsuppStrictBound from rfl, mul_add, mul_sum]
  rfl

theorem Loc.evalIff {e e' : mvPolynomialMatrix A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).Loc (e'.evalIff t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, submonoidMembership_2 hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (evalIffEqMul_5 e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (evalIffEqMul_5 e' t x').symm)⟩

theorem inlIdentity_4 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (x) :
    (e.mul f).supportLeUniv x = e.supportLeUniv (fun l => x (.inl l)) + f.supportLeUniv fun l => x (.inr l) := by
  refine (congrArg (· + (e.finsuppStrictBound + f.finsuppStrictBound)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem inlEqSum {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    mulMemSubmonoid (submonoidMembership_2 hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (submonoidMembership_2 hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((inlEqSum (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [inlIdentity_4, inlIdentity_4]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem productSubmodulesEqSum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, mvPolynomialMatrix (A p)) (x) :
    (productSubmodules e).supportLeUniv x = ∑ p, (e p).supportLeUniv fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).finsuppStrictBound) (Fintype.sum_sigma fun l => (productSubmodules e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem CramerGeneratesSolutionsGlobalData.mul {A' B' : Type} {e : mvPolynomialMatrix A} {e' : mvPolynomialMatrix A'} {f : mvPolynomialMatrix B} {f' : mvPolynomialMatrix B'} (h : e.CramerGeneratesSolutionsGlobalData e') (h' : f.CramerGeneratesSolutionsGlobalData f') :
    (e.mul f).CramerGeneratesSolutionsGlobalData (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem valueEqZero_258 : recInProof_2 0 = 0 := by
  ext i
  fin_cases i <;> simp [recInProof_2]

theorem pIdentity_17 (p : EuclideanPlane) : recInProof_2 (recInProof_2 p) = p := by
  ext i
  fin_cases i <;> simp [recInProof_2]

theorem eIdentity_4 (e : mvPolynomialMatrix A) : e.matrixGeneralLinearGroup.matrixGeneralLinearGroup = e := by
  simp only [matrixGeneralLinearGroup, pIdentity_17]

theorem ZXCondition.lift {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (Φ : mvPolynomialMatrix A → mvPolynomialMatrix B)
    (hΦ : ∀ e e', e.CramerGeneratesSolutionsGlobalData e' → e.Loc e' → (Φ e).CramerGeneratesSolutionsGlobalData (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).ZXCondition (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => locIff.2 (hΦ _ _ (locIff.1 h).1 (locIff.1 h).2)) _ _ h

end ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
