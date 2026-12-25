module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ValElim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AddMonoidAlgebraData}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3} {c : J → Option (Bool × Fin τ) → F}

structure SubmoduleMaskElimMaskData (D i : ℕ) (p : AddMonoidAlgebraData) (γ : ℝ) (A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3) : Prop where
  mask : ElimCondition_5 A
  rowCond : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hvImpl a ≤ 1
  triImpl : ∀ y : Bool × Bool × L → F, ConstVarSaturationData D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, adjoinEqTop (InlCondition_2 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeightImpl (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hvImpl a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def logLeFinrank {T : Type} (y : (J × submoduleInProof_25 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma existsTwoInl {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) : ∃ t, ∀ t', InlCondition_2 a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : hvImpl a = 2 := by simp [hvImpl, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases aIdentity_3 (a (.inl false)) with h0 | h0 <;> rcases aIdentity_3 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [InlCondition_2, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [InlCondition_2, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [InlCondition_2, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma SubmoduleMaskElimMaskData.exp (h : SubmoduleMaskElimMaskData D i p γ A) : FilterExpCondition_2 D i p 1 0
    (fun y : Bool × Bool × L → F => adjoinEqTop (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : submoduleInProof_75 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (FilterExpCondition_2.ackMembership h.triImpl).congr (fun _ => rfl) fun y n => ?_
  simp only [inlEqSum (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → submoduleInProof_3) (I : addMonoidAlgebra → submoduleInProof_3),
      ∑ t, I t * ∑ a, adjoinEqTop (InlCondition_2 a t) * S a = ∑ a, (∑ t, I t * adjoinEqTop (InlCondition_2 a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (adjoinEqTop ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := existsTwoInl (h.rowCond _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (adjoinEqTop (_ = t)), sumIdentity_4]
  simp only [(ht t).2 rfl _, pIff]

lemma flatGt {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → submoduleInProof_3} {f' : X → B → submoduleInProof_3} {n : X → B → Bool → ℕ}
    (h : FilterExpCondition_2 D i p u m f f' n) (r : X' → X) :
    FilterExpCondition_2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma condNeInl (h : SubmoduleMaskElimMaskData D i p γ A) (C : submoduleMatrix_23 π) (r : J × Bool) : FilterExpCondition_2 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      adjoinEqTop (∀ b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)))
    (fun X μ => C.mvPolynomialEqAeval A X r μ) fun _ μ b => if C.fderivIdentityInl r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.fderivIdentityInl r = r
  · refine ((FilterExpCondition_2.const (m := 0) (f := fun X : J × Bool → Bool × L → F => adjoinEqTop (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ => oneBound_3 _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [submoduleMatrix_23.mvPolynomialEqAeval, n, ← mul_sum, submoduleEqMul]
  · refine (flatGt h.exp fun X q => X (cond q.1 (C.fderivIdentityInl r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [submoduleMatrix_23.mvPolynomialEqAeval, n, ite_false, Ne, not_false_eq_true, true_and]

lemma inlConditionIff_2 (C : submoduleMatrix_23 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.InlCondition) b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.fderivIdentityInl p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.repIdentity_11 p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.pIdentity_14] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.pIdentity_14] using h (C.fderivIdentityInl r)]

lemma idealEqInl (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J × Bool → submoduleInProof_75 (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c m) b = #{p : J × Bool | C.toPArithmeticAction p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [submoduleMatrix_23.idealInProof, inrEqElim e₁ e₂ e₃ hk, inrIdentity_15 e₁ e₂ e₃ hk, pIff, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.yDistinct t])

lemma idealEqInlCondition (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (μ : C.InlCondition → submoduleInProof_75 (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.InlCondition, if C.fderivIdentityInl r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [idealEqInl e₁ e₂ e₃ hk, card_filter, sum_pair C.conjIdentity]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.repIdentity_7, C.repEqR]
  by_cases n : C.fderivIdentityInl r = r
  · simp [n, r.2]
  · have := (C.iffAevalIffYDistinct (mt (C.iffExtIffConjIdentity _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [submoduleMatrix_23.fderivIdentityInl, this]

theorem inlGtGt (hk : card J ≤ 2 ^ k) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) :
    FilterExpCondition_2 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => inlGt e₁ e₂ e₃ A c x y * PrImpl y) fun _ y => logLeFinrank y := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  refine (((FilterExpCondition_2.inlMemInr fun r : C.InlCondition => condNeInl h C r).comapAlgebraMap (m' := card J * card L) (fun _ _ => 1) matrixInProof_73
    (fun _ _ => SignTypeExactsCondition.ackMembership.epImpl) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prodIdentity, inlConditionIff_2, submoduleEqMatrix_4 C]
  · simp only [idealGtRep e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (idealEqInlCondition e₁ e₂ e₃ hk C _)]

theorem inrLeMul_3 (hk : card J ≤ 2 ^ k) (h : ElimCondition_5 A) (hc : NameSpanChartKindData c π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * logLeFinrank y b := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  obtain ⟨m, hm, rfl⟩ := idealIdentity_22 e₁ e₂ e₃ hk h hc C n
  rw [idealEqInl e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.fderivIdentityInl _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, submoduleMatrix_23.idealInProof, inrEqElim e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := prodIdentityIndep (left_ne_zero_of_mul_eq_one hr)
  rw [oneIdentity_2 ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.toPArithmeticAction r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.fderivIdentityInl r, ⟨(C.iffAevalIffYDistinct ne).2 t, by rw [← hm]; exact hr⟩, C.pIdentity_14 r⟩

theorem inrIdentity_11 (hk : card J ≤ 2 ^ k) (h : ElimCondition_5 A) (hc : NameSpanChartKindData c π) : ∃ ρ : J → Bool → F, ∀ x y,
    inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  refine ⟨fun j s => adjoinEqTop (C.toPArithmeticAction s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := idealIdentity_22 e₁ e₂ e₃ hk h hc C n
  exact inrIdentity_15 e₁ e₂ e₃ hk C ..

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
