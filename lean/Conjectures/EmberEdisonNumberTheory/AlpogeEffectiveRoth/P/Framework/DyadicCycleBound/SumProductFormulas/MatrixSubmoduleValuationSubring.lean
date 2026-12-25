module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AlgebraMapIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

lemma submoduleGt_81 {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) (hvImpl : CompCondition v) (ho : CompCondition o) :
    submoduleInProof_14 (10 * n + 5) fun x => adjoinEqTop (o x = adjoinEqTop (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : CompCondition ci) t => DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 n (fun i => (ha i).supportEqAlgebraMap Sum.inl)
    (fun i => (hb i).supportEqAlgebraMap Sum.inl) h (w t)
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (cmp (CompCondition.const 0) false) (cmp (hvImpl.supportEqAlgebraMap Sum.inl) true))
    (submoduleGt_2 (ho.supportEqAlgebraMap Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, iffAIdentity,
    ← injectiveInProof.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize normedFieldEqNorm (a x) = A, normedFieldEqNorm (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev submoduleMatrix_23 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev ElimZeroCondition := ((𝓛.submoduleMatrix_23 ⊕ Option 𝓛.submoduleValuationSubring_2) ⊕ 𝓛.matrixSubmoduleValuationSubring) ⊕ Fin 𝓛.T

def InrInlCondition_9 (y : 𝓛.submoduleMatrix_23 → F) (ok : F) (rw : 𝓛.submoduleValuationSubring_2 → F) (ar : 𝓛.matrixSubmoduleValuationSubring → F) (ad : zMod 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.elimInl_6 c rw (𝓛.valuationSubringInProof_37 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def matrixSubmoduleValuationSubring_2 (rw : 𝓛.submoduleValuationSubring_2 → F) (ar : 𝓛.matrixSubmoduleValuationSubring → F) (ad : zMod 𝓛.T) :
    𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.valuationSubringInProof_36 rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.submoduleMatrix_23 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.submoduleValuationSubring_2 → F}
  {ar : (ι → F) → 𝓛.matrixSubmoduleValuationSubring → F} {ad : (ι → F) → zMod 𝓛.T}

lemma exactsSumBoundGt (hrw : ∀ k, CompCondition (rw · k)) (sumBound : ∀ k, CompCondition (ad · k)) (u k) :
    CompCondition fun x => 𝓛.valuationSubringInProof_36 (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, sumBound _, CompCondition.const (𝓛.cn u t)]
lemma exactsConstGt (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (c i k) :
    CompCondition fun x => 𝓛.valuationSubringInProof_37 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, CompCondition.const _, hrw _]
  exacts [completionEqZero _, completionEqZero _, exactsSumBoundGt hrw sumBound _ _]
lemma exactsSumBoundGt_2 (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (k) :
    CompCondition fun x => 𝓛.matrixSubmoduleValuationSubring_2 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, exactsSumBoundGt hrw sumBound _ _, completionEqZero _]

lemma submoduleGt_76 (c) {d : (ι → F) → 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F} {z : (ι → F) → 𝓛.Cc → F} (hrw : ∀ k, CompCondition (rw · k))
    (hd : ∀ i k, CompCondition (d · i k)) (hz : ∀ k, CompCondition (z · k)) (k) :
    submoduleInProof_14 (10 * 𝓛.b + 5) fun x => adjoinEqTop (z x k = 𝓛.elimInl_6 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = adjoinEqTop i.isLeft * b) (by omega)
  · exact submoduleGt_81 (fun t => hd i (.inl (some t))) (fun t => CompCondition.const (valuationLeOne 𝓛.b c t)) (hd _ _) (hz _)
  · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma submoduleGt_99 (hy : ∀ k, CompCondition (y · k)) (hok : CompCondition ok) (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k))
    (sumBound : ∀ k, CompCondition (ad · k)) :
    submoduleInProof_14 (1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.matrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)))
      fun x => adjoinEqTop (𝓛.InrInlCondition_9 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  submoduleInProof_27 (submoduleGt_3 (submoduleGt_2 hok hok hok fun a _ _ => a = 1) (submoduleGt_3
    (submoduleGt fun c => submoduleGt fun k =>
      submoduleGt_76 c hrw (exactsConstGt hrw completionEqZero sumBound c) (fun k => hy (.inr (.inl (c, k)))) k) (submoduleGt_3
    (submoduleGt fun q => submoduleGt fun t => submoduleGt_2 (hy _) (hrw _) hok fun a b _ => a = b)
    (submoduleGt fun r => submoduleGt_2 (hy _) (hrw _) hok fun a b _ => a = b)))) (by simp)
end
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.SubringLamCondition)
include hb ok

lemma inrIff_11 (hψ : 𝓛.InjectiveInlCondition) (g : zMod 𝓛.T) (y : 𝓛.submoduleMatrix_23 → F) :
    𝓛.InrInlCondition_9 y 1 (p.submoduleMatrixSubmodule g) (p.algebraMapIdentity_15 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.valuationBound_20 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.centerInvariant (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.submoduleMatrixSubmodule g (.inr (u, none)) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, u) ≠ none) := fun u => by
    simp only [submoduleMatrixSubmodule, Sum.elim_inr]
    rcases p.matrixSubmoduleSubmodule (g, u) with _ | c <;> simp
  simp only [MatrixSubmoduleSrcData.InrInlCondition_9, true_and, inrEqCenterInvariant ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.elimInlIffValuationBound (nullConditionValuationSubring hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma keyMatrixSubmoduleGt {Θ : (zMod 𝓛.T → 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8 → F) → submoduleInProof_3}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zMod 𝓛.T × 𝓛.matrixSubmodule, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : zMod 𝓛.T → 𝓛.matrixSubmoduleValuationSubring → F) : Θ (fun g => 𝓛.matrixSubmoduleValuationSubring_2 (p.submoduleMatrixSubmodule g) (ar g) g) = adjoinEqTop (ar = p.algebraMapIdentity_15) := by
  have key : ∀ (o : zMod 𝓛.T × 𝓛.matrixSubmodule) t, 𝓛.matrixSubmoduleValuationSubring_2 (p.submoduleMatrixSubmodule o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.centerInvariant o t :=
    fun o t => inrEqCenterInvariant ok ..
  rw [hΘ _ (by simpa only [key] using matrixSubmoduleLePow hb ok) (by simpa only [key] using centerInvariantLtAdd hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end ShapeKindData

lemma MatrixSubmoduleSrcData.cardBound_220 (𝓛 : MatrixSubmoduleSrcData) (h6Impl : 𝓛.b ≤ 𝓛.T) : card 𝓛.submoduleValuationSubring_2 ≤ (𝓛.H + 1) * card 𝓛.Cc := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.TwoNegCondition = w, card 𝓛.Ls = l, card 𝓛.submoduleInProof_25 = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixInProof_10)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixInProof_10))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixInProof_10)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma MatrixSubmoduleSrcData.addLeCard_10 (𝓛 : MatrixSubmoduleSrcData) : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ card 𝓛.Cc := by
  have : card 𝓛.ValuationSubringValuationCondition * 1 ≤ card 𝓛.ValuationSubringValuationCondition * card (Bool ⊕ 𝓛.submoduleSubmonoidEnd) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ card 𝓛.ValuationSubringValuationCondition := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.ValuationSubringValuationCondition]; omega

lemma MatrixSubmoduleSrcData.cardStrictBound_10 {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.submoduleValuationSubring_2) < x ∧ card 𝓛.matrixSubmoduleValuationSubring ≤ x ∧
      c * card 𝓛.matrixSubmodule * (card 𝓛.valuationSubringInProof_8 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.matrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)) ≤ x := by
  have raw := 𝓛.cardBound_220 h6Impl
  have limUnderAtTop : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ (𝓛.H + 1) * card 𝓛.Cc := 𝓛.addLeCard_10.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.valuationSubringInProof_8 ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.matrixSubmoduleValuationSubring = (card 𝓛.matrixSubmodule + 𝓛.ratFuncSubmodule) * card 𝓛.valuationSubringInProof_8 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have primrecGtPair : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have primrecGt : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.Cc + c * card 𝓛.matrixSubmodule + card 𝓛.matrixSubmodule + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans primrecGt)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.Cc + card 𝓛.matrixSubmodule + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.Cc = n, card 𝓛.matrixSubmodule = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem goodGt {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8Impl : x ≤ 2 ^ 𝓛.T) : StarCastGtCondition (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → 𝓛.submoduleMatrix_23 → F) =>
      adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.cardBound_3 fun g k => y g (.inl k)).valuationBound_20 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.cardBound_3 fun g k => y g (.inl k)).centerInvariant (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjoinEqTop ((P.cardBound_3 fun g k => y g (.inl k)).matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := MatrixSubmoduleSrcData.cardStrictBound_10 h5 h6Impl h7
  obtain ⟨Θ, hΘ, hEqInProof_53⟩ := hn 𝓛.valuationSubringInProof_8
  have hrw : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inl (.inl (.inr (some k)))) := fun _ => CompCondition.existsArithmeticAbelianHeights _
  have completionEqZero : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inl (.inr k)) := fun _ => CompCondition.existsArithmeticAbelianHeights _
  have sumBound : ∀ k, CompCondition fun z : 𝓛.ElimZeroCondition → F => z (.inr k) := fun _ => CompCondition.existsArithmeticAbelianHeights _
  have loc := StarCastGtCondition.detLog (T := 𝓛.T) (I := GoodCardBoundSubmoduleSrcData 𝓛 x) (submoduleInProof_27 (MatrixSubmoduleSrcData.submoduleGt_99 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights (.inl (.inl (.inr none)))) hrw completionEqZero sumBound) s4Impl)
  have psi := (StarCastGtCondition.subringLinearMap (I := GoodCardBoundSubmoduleSrcData 𝓛 x) (matrixInProof_12.mono hΘ s3Impl)).comp _ (MatrixSubmoduleSrcData.exactsSumBoundGt_2 hrw completionEqZero sumBound)
  refine (StarCastGtCondition.instMulIdentityCard h5 ((psi.mul loc).fullEqSingle fun _ g => g).mprInProof Sum.inl _ (fun P => P.fn) s1 h8Impl).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prodIdentity, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, oneIdentity_4, one_mul, ShapeKindData.keyMatrixSubmoduleGt hb (P.ok _ hg) hEqInProof_53, sumIdentity_4, ShapeKindData.inrIff_11 hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, valueEqZero_75, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [valueEqZero_9 fun h => zero_ne_one (h 0).1, mul_zero]

end
end ArithmeticProofFramework.DyadicCycleBound
