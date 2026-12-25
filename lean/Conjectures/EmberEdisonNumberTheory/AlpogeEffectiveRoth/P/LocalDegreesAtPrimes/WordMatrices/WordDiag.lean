module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.ExpNonnegHalfPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.FromColsTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem valuePos_42 (u ϑ : ℝ) : 0 < expInProof_19 u ϑ := WordFromColsTheory.expPos_2 u ϑ
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expInProof_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ

structure SubMatrixWordWordData (A : ArithmeticGaussianGeometry) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.IsStepGenerated (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))

namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry WordFromColsTheory
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SubmoduleSystem.Sub.comap (l'.t J - l.t J * g J) ⊥

private theorem cardGt_2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2] using l.rank
private abbrev aevalIdentity_2 (l : SubMatrixWordWordData A σ) : submoduleAddSubmonoid A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt_2⟩
private theorem aevalIdentityIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCondition 0 l'.aevalIdentity_2 l'.t l.aevalIdentity_2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCondition, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SubmoduleSystem.Sub.comapSubmoduleIff]
  simp only [SubmoduleSystem.Sub.xMembership_4, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCondition σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound

theorem Le.reflImpl (l : SubMatrixWordWordData A σ) : Le l l := aevalIdentityIff_2.2 (.reflImpl _ _)
theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalIdentityIff_2.2 ((aevalIdentityIff_2.1 h).trans (aevalIdentityIff_2.1 h'))
instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflImpl
  le_trans _ _ _ := Le.trans

theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLogCondition_2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJImpl k _ => hJImpl k _
def subringLinearMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.IsStepGenerated (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSubspace (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => subInProof_16 _ (word J), rank, existsFilterSubmatrix norm⟩

theorem filterLeMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def intermediateFieldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) : SubMatrixWordWordData A σ :=
  subringLinearMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul_2 σ) (existsFilterMatrix σ)
def o : SubMatrixWordWordData A σ := intermediateFieldGt (fun _ => ⊤) fun _ => subInProof_24

theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (expInProof_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
def mvPolynomialPolynomial_2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expInProof_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
def valuationStrictBound (g : ℕ → renamingGroup MixedAlphabetIndex) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
def WordCondition (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPolynomialPolynomial_2 (-φ) o ≤ l

private theorem aevalIdentityTop_2 (φ : ℝ) :
    MatrixFilterCondition 0 (mvPolynomialPolynomial_2 (-φ) (o : SubMatrixWordWordData A σ)).aevalIdentity_2 (mvPolynomialPolynomial_2 (-φ) o).t (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SubmoduleSystem.Sub.xMemSub _, by
    rw [arithmeticActionIdentity_34]
    exact (actIdentity _ _ x).trans (congrArg _ ((arithmeticActionIdentity_18 _ _ _ x).trans (arithmeticActionEqEval _)))⟩
private theorem topAevalIdentity (φ : ℝ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) (mvPolynomialPolynomial_2 (-φ) (o : SubMatrixWordWordData A σ)).aevalIdentity_2 (mvPolynomialPolynomial_2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SubmoduleSystem.Sub.xMemSub _, arithmeticActionIdentity_10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithmeticActionIdentity_34]
      refine ((actIdentity _ _ _).trans (congrArg _ ((arithmeticActionIdentity_18 _ _ _ _).trans ?_))).symm
      exact arithmeticActionEqEval (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def subInProof_87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  directSumSubspace (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrixInProof_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expInProof_19 (σ.u J) (-φ) • 1)
variable (d : ArakelovDegree A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) / σ.u J
theorem wordInProof_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.IsStepGenerated (subInProof_87 ρ l J) :=
  submoduleSystemDirectSumSubmodules (submoduleSystemSub fun i => comapSubmoduleSub _ ((l i).word J)) subInProof_24

private abbrev integralIdentityAevalIdentity (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  integralIdentity d (matrixGtTop ρ fun i => (l i).aevalIdentity_2) (subInProof φ v fun i => (l i).t)
private theorem matrixIdentity_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) = integralIdentityAevalIdentity d φ v l J := by
  have : subInProof_87 ρ l J = (matrixGtTop ρ fun i => (l i).aevalIdentity_2).S J := by
    refine congrArg (directSumSubspace · ⊤) (iInf_congr fun i => congrArg (SubmoduleSystem.Sub.comap · _) ?_)
    ext a p
    simp [selImpl]
  rw [this]
  rfl
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralIdentityAevalIdentity d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixIdentity_554]
  exact tendstoGtIntegralIdentity_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCondition a (matrixGtTop ρ fun i => (l' i).aevalIdentity_2) (subInProof φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).aevalIdentity_2) (subInProof φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBound d (fullInProof_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]

theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixIdentity_554] using tendstoGtCard_2 d φ v l
theorem actAppGt (g : ℕ → renamingGroup MixedAlphabetIndex) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valuationStrictBound g (l i)) = r d φ v l := by
  have sub : ∀ J, subInProof_87 ρ (fun i => valuationStrictBound g (l i)) J = (A.act.hom (g J)).app _ (subInProof_87 ρ l J) := fun J => by
    rw [subInProof_87, subInProof_87, SubmoduleSystem.Hom.appIdentity_9, SubmoduleSystem.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (directSumSubspace · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actIdentity_9 (g J) (wordInProof_4 l J) _
end Family

theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEntropy (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SubmoduleSubmoduleConditionCondition_2.filterConditionGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJImpl using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_22 _)) hJImpl

private theorem aevalIdentity_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCondition ϑ (mvPolynomialPolynomial_2 ϑ l).aevalIdentity_2 (mvPolynomialPolynomial_2 ϑ l).t l.aevalIdentity_2 l.t :=
  .squareAlt (X := l.aevalIdentity_2) (expGt_9 σ ϑ) fun _ => rfl
private theorem aevalIdentity_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCondition (-ϑ) l.aevalIdentity_2 l.t (mvPolynomialPolynomial_2 ϑ l).aevalIdentity_2 (mvPolynomialPolynomial_2 ϑ l).t :=
  .squareAlt (X := l.aevalIdentity_2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm

variable (d : ArakelovDegree A)
theorem monotoneInProof_6 (ϑ : ℝ) : Monotone (mvPolynomialPolynomial_2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalIdentityIff_2.2 ((aevalIdentityIff_2.1 h).smul _)
theorem addBound_27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype (mvPolynomialPolynomial_2 ϑ l) ≤ mvPolynomialPolynomial_2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPolynomialPolynomial_2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype (mvPolynomialPolynomial_2 ϑ l) :=
  ⟨aevalIdentityIff_2.2 ((((aevalIdentity_293 sumSubtypeAddSumSubtype _).trans' (aevalIdentity_293 ϑ l)).trans' (aevalIdentity_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalIdentityIff_2.2 ((((aevalIdentity_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalIdentity_413 ϑ l)).trans' (aevalIdentity_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
theorem lBound (l : SubMatrixWordWordData A σ) : mvPolynomialPolynomial_2 0 l ≤ l := aevalIdentityIff_2.2 (aevalIdentity_293 0 l)
theorem lBound_2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPolynomialPolynomial_2 ϑ l := aevalIdentityIff_2.2 ((aevalIdentity_413 ϑ l).mono (neg_nonpos.2 h))

private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCondition σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBound d (fullTop φ) (tendstoGtIntegralIdentity_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).aevalIdentity_2) v h (neg_neg φ).le).limBound d (fullInProof_3 φ v) lim
    (tendstoGtIntegralIdentity_2 d _)
  linarith
theorem valueEqZero_86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
theorem matrixEqCard_3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPolynomialPolynomial_2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPolynomialPolynomial_2 (-φ) o) i).aevalIdentity_2)
    (t := fun i => (Sum.elim l (fun _ => mvPolynomialPolynomial_2 (-φ) o) i).t) h v (fun _ => aevalIdentityTop_2 φ) fun _ => topAevalIdentity φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
theorem subIdentity_32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPolynomialPolynomial_2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPolynomialPolynomial_2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalIdentity_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPolynomialPolynomial_2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalIdentity_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem matrixEqAdd_7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralIdentityAevalIdentity d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralIdentityAevalIdentity d φ v l J + integralIdentityAevalIdentity d φ v' l' J := by
    intro J
    refine (integralIdentityIdentity_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.rationalMapDegreeDefect _) ?_)
      (d.matrixEqAdd_5 (submoduleAddSubmonoid.word _ J) (submoduleAddSubmonoid.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
theorem mulBoundInProof_37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalIdentityIff_2.1 (h i i' hq)) (sub_self φ).le)
theorem addLeMatrix_3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triImpl : FilterCondition_4 σ (fun J => integralIdentityAevalIdentity d φ v l J + integralIdentityAevalIdentity d φ v' l' J)
      (integralIdentityAevalIdentity d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralIdentityAevalIdentity, integralIdentityAevalIdentity, integralIdentityAevalIdentity, funext (integralIdentityIdentity_16 d _ φ v w v')]
    exact integralIdentityGt d _ (fullInProof_3 φ v) (fullInProof_3 φ v')
  have := triImpl.limBound (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem mulBoundInProof_36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubMatrixWordWordData A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMatrix_3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBoundInProof_37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterConditionIntegralIdentity d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBound
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBoundInProof_37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matrixEqAdd_7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valueEqZero_86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendstoGtAtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def linearIndependentEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreorderMonotoneMonotoneShiftData (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPolynomialPolynomial_2
  monotoneInProof_6 := monotoneInProof_6
  addBound_27 := addBound_27
  lBound := lBound
  lBound_2 := lBound_2
  r φ := fun v l => r d φ v l
  valueEqZero_86 := valueEqZero_86 d
  matrixEqCard_3 := matrixEqCard_3 d
  subIdentity_32 := subIdentity_32 d
  matrixEqAdd_7 := matrixEqAdd_7 d
  mulBoundInProof_37 := mulBoundInProof_37 d
  mulBoundInProof_36 := mulBoundInProof_36 d
  addLeMatrix_3 := addLeMatrix_3 d
  tendstoGtAtBot := tendstoGtAtBot d

variable {d} (R : (linearIndependentEqInl d σ).Real)
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex), ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l) := by
  refine R.subEqApp valuationStrictBound (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valuationStrictBound, Pi.one_apply, A.act.one]
  · simp only [valuationStrictBound, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [linearIndependentEqInl, valuationStrictBound, o, intermediateFieldGt, subringLinearMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
private theorem WordCondition.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) :
    ∃ φ, mvPolynomialPolynomial_2 (-φ) o ≤ l ∧ MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) l.aevalIdentity_2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalIdentity φ).trans (aevalIdentityIff_2.1 hφ)⟩
theorem WordCondition.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.submoduleMembership_2 (fullTop φ)
theorem WordCondition.U {l : SubMatrixWordWordData A σ} (h : l.WordCondition) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.rationalMapDegreeDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemIdentity : R.C.o ∈ R.C.C Unit := R.unitInProof ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPolynomialPolynomial_2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitInProof]
    exact (R.hEqInProof_6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o :=
    hWord_2 (-c) ▸ R.mono (aevalIdentityIff_2.2 ((hc.topMatrix (X := l.aevalIdentity_2)).trans (topAevalIdentity (-c))))
  have shiftIdentity_13 : R.C.subInProof φ (R.U l) = R.U l := by rwa [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.nIdentity, sup_eq_left]
  refine ⟨shiftIdentity_13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_left _ _) hMemIdentity).trans low,
    high.trans (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg (le_max_right _ _)) hMemIdentity)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SubmoduleSystem.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SubmoduleSystem.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SubmoduleSystem.Sub.matrixEqS (R.U l)
  have one : ∀ J, singleIdentity_2 (X := l.aevalIdentity_2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [singleIdentity_2, v]
  have up := (MatrixFilterCondition.of_eqImpl fun J => (one J).symm).trans
    (singleIdentity_46 (X := fun _ => l.aevalIdentity_2) (t := fun _ => l.t) φ v ())
  have down := matrixGt_10 (X := fun _ => l.aevalIdentity_2) (t := fun _ => l.t) (v := v) (fun _ => .of_eqImpl one) floor
  rw [← shiftIdentity_13, ← span, R.value]
  exact tendstoGt_13 (down.integralIdentity_7 d (fullInProof_3 φ v)) (up.integralIdentity_7 d (floor.submoduleMembership_2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)

end SubMatrixWordWordData
end ArithmeticProofFramework
