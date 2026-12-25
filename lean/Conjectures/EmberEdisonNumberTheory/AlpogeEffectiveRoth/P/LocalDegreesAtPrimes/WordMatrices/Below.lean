module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.WordDiag
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arithmeticActionEqSum, reindexMatrix, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem submoduleSystemSubEq (d : ArakelovDegree A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.IsStepGenerated S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.rationalMapDegreeDefect S' t' = d.rationalMapDegreeDefect S t := by
  have h₁ : S' = reindexSubspace e S := SubmoduleSystem.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatrixIdentity_6 e (Equiv.refl κ) hS]

def NullCondition (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, ArithmeticProofFramework.arithmeticAction A.M.W g x ∈ S.1 ∧ ArithmeticProofFramework.arithmeticAction A.M.W t' x = ArithmeticProofFramework.arithmeticAction A.M.W t (ArithmeticProofFramework.arithmeticAction A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem nullConditionIffSub {g : Matrix ι ι' ℚ} : NullCondition g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥ := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff]
  simp only [NullCondition, SubmoduleSystem.Sub.xMembership_4, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem nullConditionIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullCondition g (reindexSubspace e S') (t'.submatrix id e.symm) S t ↔ NullCondition (g.submatrix id e) S' t' S t := by
  simp only [NullCondition, iffSub, arithmeticActionIdentity_18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem nullConditionIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullCondition g S' t' (reindexSubspace e S) (t.submatrix id e.symm) ↔ NullCondition (g.submatrix e id) S' t' S t := by
  simp only [NullCondition, iffSub, arithmeticActionIdentity_18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section BelowInProof
variable {ι ι' κ κ' : ℕ → Type}

def MatrixDerivationCondition (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (ε * σ.u J))

theorem _root_.ArithmeticProofFramework.UltrafilterFilterAtTopExpNonnegData.atTopInProof (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0

theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatrixDerivationCondition σ g := by
  intro ε hε
  filter_upwards [σ.atTopInProof] with J hJImpl k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem selGt (f : ∀ J, ι J → ι' J) : MatrixDerivationCondition σ fun J => selImpl ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selImpl; split_ifs <;> simp

theorem matrixGt_11 : MatrixDerivationCondition σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp

theorem MatrixDerivationCondition.existsCharZeroIsAlgClosed {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatrixDerivationCondition σ g) : MatrixDerivationCondition σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJImpl k i => by simpa using hJImpl k i

theorem MatrixDerivationCondition.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatrixDerivationCondition σ g)
    (h' : MatrixDerivationCondition σ g') : MatrixDerivationCondition σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJImpl hJ' k i
  cases k with
  | inl k => exact hJImpl k i
  | inr k => exact hJ' k i

theorem MatrixDerivationCondition.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatrixDerivationCondition σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatrixDerivationCondition σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJImpl _ _ => hJImpl _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def BelowInProof (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatrixDerivationCondition σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullCondition (g J) (S' J) (t' J) (S J) (t J)

theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowInProof σ l'.S l'.t l.S l.t := by
  simp only [BelowInProof, nullConditionIffSub]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowInProof σ (fun J => reindexSubspace (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowInProof σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullConditionIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJImpl => (nullConditionIff_2 (e J)).2 ?_⟩
    simpa using hJImpl

theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowInProof σ S' t' (fun J => reindexSubspace (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowInProof σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullConditionIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJImpl => (nullConditionIff_3 (e J)).2 ?_⟩
    simpa using hJImpl

theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : subringLinearMap S t w r n ≤ l ↔ BelowInProof σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)

theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ subringLinearMap S t w r n ↔ BelowInProof σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)

theorem belowIff_4 {w r n w' r' n'} : (subringLinearMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ subringLinearMap S t w r n ↔ BelowInProof σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)

theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPolynomialPolynomial_2 (-φ) o ≤ l ↔
    BelowInProof σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expInProof_19 (σ.u J) (-φ) • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expInProof_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem belowIff_2 {φ : ℝ} {w r n} : mvPolynomialPolynomial_2 (-φ) o ≤ (subringLinearMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowInProof σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expInProof_19 (σ.u J) (-φ) • 1) S t :=
  belowIff.trans (belowIff_9 _)

theorem equivFinEquivEq (d : ArakelovDegree A) {w r n} (J : ℕ) :
    d.rationalMapDegreeDefect ((subringLinearMap S t w r n : SubMatrixWordWordData A σ).S J) ((subringLinearMap S t w r n : SubMatrixWordWordData A σ).t J) = d.rationalMapDegreeDefect (S J) (t J) :=
  d.submatrixIdentity_6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowInProof

section Window
variable {κ : Type} [Fintype κ]

theorem inlIff_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (subInProof_87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [subInProof_87, SubmoduleSystem.Sub.directSumSubmodulesIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SubmoduleSystem.Sub.xMemSub _)]
  refine (SubmoduleSystem.Sub.infIff (M := A.M.toSubmoduleSystem)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.trans ?_
  congr! 1
  funext a
  simp [ArithmeticProofFramework.arithmeticAction]

variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (S J) ⊤) (Matrix.fromCols (t J) (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SubmoduleSystem.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SubmoduleSystem.Sub.matrixEqS (R.U (l i)) ▸ congrArg (SubmoduleSystem.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submoduleSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordInProof_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff_4, SubmoduleSystem.Sub.directSumSubmodulesIffInl, and_iff_left (SubmoduleSystem.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixInProof_418, ht, Matrix.fromCols]

theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (S J) ⊤) (Matrix.fromCols (t J) (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (R.U (subringLinearMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => subringLinearMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (directSumSubspace (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => directSumSubspace (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end SubMatrixWordWordData
end ArithmeticProofFramework
