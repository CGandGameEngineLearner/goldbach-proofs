module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ValCastSuccValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comapSubmoduleIdentity_71 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap t : M.Sub ι) := by
  refine CompleteRankLattice.monotoneDirectedEq (L := M.Sub κ) (L' := M.Sub ι) (f := comap t) (fun _ _ => monotoneSetoid t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, subCardEq, subCardEq, subCardEq, subCardEq, ← relEqSub hxy,
    ← relEqSub (monotoneSetoid t hxy)]
  exact ENNReal.toReal_mono (relDistinct _ _) (M.relBound_8 t x y)

theorem subLeC {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, rank (A j) ≤ c) :
    rank (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteRankLattice.isLUBGt (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive ConsDirectedCases : K[X] → ℕ → Prop
  | one : ConsDirectedCases 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : ConsDirectedCases q m → ConsDirectedCases ((C α * X + C β) * q) (m + 1)

theorem ConsDirectedCases.minpolyBound {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (natDegreeLeOne _ _) ih).trans_eq (add_comm _ _))

theorem ConsDirectedCases.mul {q q' : K[X]} {m m' : ℕ} (h : ConsDirectedCases q m) (h' : ConsDirectedCases q' m') : ConsDirectedCases (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem succProdUnivSucc {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    ConsDirectedCases (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using ConsDirectedCases.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem ConsDirectedCases.prodIdentity_13 {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section CompatPerfectRingTheory_2
variable {a : GradedFamily M}

abbrev directedInProof (K : Type) [Field K] := {x : K[X] × ℕ // ConsDirectedCases x.1 x.2}

instance : Nonempty (directedInProof K) := ⟨⟨(1, 0), .one⟩⟩

def rootIff_2 (a : GradedFamily M) (e : ℕ) (x : directedInProof K) : M.Sub (Fin e) := (a (e + x.1.2)).comap (polyMulMatrix x.1.1 e (e + x.1.2))

theorem rootIffIdentity (a : GradedFamily M) (e : ℕ) : a.famInProof_9 e = ⨆ x, rootIff_2 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (rootIff_2 a e) ⟨(_, m), succProdUnivSucc l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.prodIdentity_13
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [rootIff_2, hx]))

theorem comapSubmoduleBound_2 {q : K[X]} {m e e' : ℕ} (h : ConsDirectedCases q m) (he : e' = e + m) :
    (a e').comap (polyMulMatrix q e e') ≤ a.famInProof_9 e := by
  subst he
  exact rootIffIdentity a e ▸ le_iSup (rootIff_2 a e) ⟨(q, m), h⟩

theorem famBound_2 (a : GradedFamily M) (e : ℕ) : a e ≤ a.famInProof_9 e := by
  simpa [oneIdentity_11] using comapSubmoduleBound_2 (a := a) (e := e) (e' := e) ConsDirectedCases.one rfl

theorem comapSubmoduleLeE (h : a.FamIsSaturatedCondition) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap (polyMulMatrix q e e') ≤ (a e'').comap (polyMulMatrix (q' * q) e e'') := by
  rw [← eIdentity_2 q' hq, ← comapEqV]
  exact monotoneSetoid _ (comapSubmoduleIff.1 (eqZeroOrPosSubsingletonLe h fun j hj => by omega))

theorem directedLeRootIff (h : a.FamIsSaturatedCondition) (e : ℕ) : Directed (· ≤ ·) (rootIff_2 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.minpolyBound
  have d' := hq'.minpolyBound
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, comapSubmoduleLeE h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [rootIff_2, mul_comm q' q] at *
    exact comapSubmoduleLeE h (by omega) (by omega)

theorem isSaturated_5 (h : a.FamIsSaturatedCondition) : a.famInProof_9.IsSaturated := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := natDegreeLeOne α β
    omega
  have lin : ConsDirectedCases (C α * X + C β) 1 := by simpa using ConsDirectedCases.one.cons h₀
  rw [rootIffIdentity a (e + 1), comapSubmoduleIdentity_71 _ (directedLeRootIff h _)]
  simp only [rootIff_2, comapEqV, matrixIdentity_30, eIdentity_2 _ hl]
  refine le_antisymm (iSup_le fun x => comapSubmoduleBound_2 (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [rootIffIdentity]
  refine iSup_mono fun x => ?_
  have d := x.2.minpolyBound
  have := natDegreeLeOne α β
  rw [mul_comm x.1.1]
  exact comapSubmoduleLeE h (by omega) (by omega)

end CompatPerfectRingTheory_2

theorem univSub {J : Type} [Fintype J] (S : M.Sub Unit) : (piSubspace fun _ : J => S) = S.pow J :=
  aEqB fun x => (iffEquivIdentity _ x).trans aevalMemSubmodule_3.symm

theorem famGt_2 (S : M.Sub Unit) : GradedFamily.IsSaturated fun e => piSubspace fun _ : Fin e => S := fun α β e h₀ => by
  simp only [univSub]
  refine le_antisymm ?_ (comapSubmoduleIff.1 (arithmeticActionSumMemLe _ S))
  obtain ⟨s, hs⟩ := matrixEqOne_15
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc comap (linearMulMatrix α β e) (S.pow _) ≤ comap (linearMulMatrix α β e) (comap s (S.pow _)) :=
        monotoneSetoid _ (comapSubmoduleIff.1 (arithmeticActionSumMemLe s S))
    _ = S.pow _ := by rw [comapEqV, hs, SubmoduleSystem.Sub.comapIffValuation_4]

theorem addIdentity_104 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symPowMatrix g (e + 1) * linearMulMatrix α β e =
      linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowPolynomial g 0 + C β * rowPolynomial g 1 := by
    simp only [rowPolynomial, map_add, map_mul]
    ring
  rw [matrixIdentity_30 (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mulIdentity_126 _ (natDegreeLtE g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [supportMonomialEqSucc, symPowMatrix, detNeZero_2, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun p : K[X] => p.coeff i) (by ring)

theorem matrixEqComapSubmodule_2 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap (symPowMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  comapSubmoduleIdentity (by rw [← matrixIdentity_16, Units.inv_mul, matrixEqOne_3])
    (by rw [← matrixIdentity_16, Units.mul_inv, matrixEqOne_3]) A

theorem famGtComapSubmodule (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).comap (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [comapEqV, addIdentity_104, ← comapEqV, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem famGtMatrix (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrixEqComapSubmodule_2] using famGtComapSubmodule γ⁻¹ h

end ValCastSuccValSuccTheory
end BinaryForms
end ArithmeticProofFramework
