module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem elimVAddIdentity (l : OnePoint k) (x y : k[X]) : elimVAdd (l.map φ) (x.map φ) (y.map φ) = (elimVAdd l x y).map φ := by
  cases l <;> simp [elimVAdd]

theorem vAddIdentity_7 (b : OnePoint k) (D : ℕ) (q : k[X]) : vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  cases b
  · simp [vAdd]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem natDegreeMapLePolynomialGt {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : NatDegreeElimVAddCondition n N b l D x y) :
    NatDegreeElimVAddCondition n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v hvImpl => ?_⟩
  simpa only [elimVAddIdentity, vAddIdentity_7, Polynomial.map_eq_zero] using h.2.2 v hvImpl

theorem elimSplitIdentity (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    elimSplit n N (fun v => (b v).map φ) = (elimSplit n N b).map φ := by
  rw [elimSplit, elimSplit, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem mulBoundInProof_186 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaxOrderIndexSet (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    stepBoundOnePoint (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ matrixIdentityOnePoint (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := sumIdentity_46 n N id id (Set.injOn_id _)
  have up : stepBoundOnePoint (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have completionIdentity := mulBoundInProof_33 (Option.map_injective φ.injective).injOn hG (natDegreeMapLePolynomialGt φ s) (natDegreeMapLePolynomialGt φ s')
      ((by simp [← hd] : _ = (elimSplit n N id).map φ).trans (elimSplitIdentity φ n N id).symm) h'
    by_cases hparImpl : f' * y.map φ = g' * x.map φ
    · exact (completionIdentity.1 hparImpl).le
    · exact (completionIdentity.2 hparImpl).trans (by omega)
  obtain ⟨f₀, g₀, powMemO, nonneg⟩ := isMaxOrderIndexSetBound (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ powMemO.1
  have completionIdentity := mulBoundInProof_33 (Set.injOn_id _) hG s s' hd h.1
  rw [← matrixIdentityOnePoint] at completionIdentity
  by_cases hparImpl : f * y = g * x
  · exact up.trans (completionIdentity.1 hparImpl).ge
  · have := completionIdentity.2 hparImpl
    omega

theorem equivFinIdentity_3 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    stepBoundOnePoint (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = stepBoundOnePoint a N b l f g := by
  rw [stepBoundOnePoint, stepBoundOnePoint, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem onePointIdentity_20 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem isCoprimeIdentity {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaxOrderIndexSet (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      stepBoundOnePoint (fun v => 2 * n v) N b (fun v => v.map φ) F G = matrixIdentityOnePoint (fun v => 2 * n v) N f g ∧
      (∀ s, onePoint_4 F G (b s) = (onePoint_4 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        stepBoundOnePoint (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ matrixIdentityOnePoint (fun v => 2 * n v) N f g := by
  obtain ⟨co, completionIdentity, val⟩ := isCoprimeEqRangeCoeff γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨hCompletionIdentityIdentity, val'⟩ := onePointIdentity_22 φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [completionIdentity, hb]
    exact hCompletionIdentityIdentity
  · obtain ⟨optionEquivLeftCoeff, back, -⟩ := isCoprimeEqRangeCoeff γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact mulBoundInProof_186 φ h optionEquivLeftCoeff

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
