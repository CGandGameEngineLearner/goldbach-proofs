module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.ArithmeticAction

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
variable {J ι α : Type}

lemma cardGt_11 {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, MvPolynomialInlCarrier A (φ k)) :
    MvPolynomialInlCarrier (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def finrankIdentity : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => finrankIdentity r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ finrankIdentity r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ finrankIdentity r ((g r)⁻¹ j))
lemma finrankBound_37 {r r' j} (h : r ≤ r') : finrankIdentity g ty r' j → finrankIdentity g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma powGtFinrankIdentity {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, MvPolynomialInlCarrier 2 (ty · j)) (r j) :
    MvPolynomialInlCarrier (2 * 6 ^ r) fun x => (ty x j, finrankIdentity g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).starIdentity (MvPolynomialInlCarrier.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).starIdentity ((i (g r j)).starIdentity (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def valuationStrictBound (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def FinrankIdentityCondition_2 (y : J) (r : Fin (D + 1)) : Prop := ty ((valuationStrictBound g D r)⁻¹ y) false ∧ finrankIdentity g ty r ((valuationStrictBound g D r)⁻¹ y) ∧ finrankIdentity g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma notFinrankIdentity {y r r'} (h : FinrankIdentityCondition_2 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ finrankIdentity g ty r' y ∧ ¬ finrankIdentity g ty r' ((valuationStrictBound g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [FinrankIdentityCondition_2, valuationStrictBound, n, ite_false] at h ⊢
  exact ⟨fun f => (finrankBound_37 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (finrankBound_37 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma rIdentity_7 {y y' r r'} (h : FinrankIdentityCondition_2 g ty D y r) (h' : FinrankIdentityCondition_2 g ty D y' r')
    (e : y = y' ∨ (valuationStrictBound g D r)⁻¹ y = (valuationStrictBound g D r')⁻¹ y') : r = r' := by
  have := notFinrankIdentity h (r' := r') (l' := r'.is_le); have := notFinrankIdentity h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma existsAbsurdSucc {j r} (l : r ≤ D) (h : ¬ finrankIdentity g ty r j) :
    ∃ s, ty j false ∧ FinrankIdentityCondition_2 g ty D (valuationStrictBound g D s j) s ∨ ty j true ∧ FinrankIdentityCondition_2 g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : finrankIdentity g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [FinrankIdentityCondition_2, valuationStrictBound, (Nat.lt_of_succ_le l).ne, q, finrankIdentity] at h ⊢; grind⟩
    · exact i (by omega) q
end
def selImpl {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : submoduleSubmonoidEnd ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F)

def idealSpan_4 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def mvPowerSeriesDvdDiagonal (y : J) : Prop := ∃ s, FinrankIdentityCondition_2 g (idealSpan_4 c) D y s
def constantCoeffMemSubalgebra (y : J) : J := if h : mvPowerSeriesDvdDiagonal g D c y then (valuationStrictBound g D h.choose)⁻¹ y else y
def finiteDimensionalAdjoin (b : Bool) (y : J) : Prop := cond b (FinrankIdentityCondition_2 g (idealSpan_4 c) D y (.last D)) (idealSpan_4 c y true ∧ ¬ ∃ s, FinrankIdentityCondition_2 g (idealSpan_4 c) D y s)
def degreeEqValuation (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def valuationLtOne_5 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (adjoinEqTop (idealSpan_4 c y true) * v y) (selImpl (FinrankIdentityCondition_2 g (idealSpan_4 c) D y) fun s => v ((valuationStrictBound g D s)⁻¹ y))
def comapIdentity (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (adjoinEqTop (idealSpan_4 c y true ∨ finiteDimensionalAdjoin g D c true y)) fun i => Fin.cases (motive := fun _ => F) (adjoinEqTop (finiteDimensionalAdjoin g D c i.1 y))
    (fun j => if finiteDimensionalAdjoin g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else valuationLtOne_5 g D c (degreeEqValuation e₄ c · j) i.1 y) i.2
def finrankIdentity_2 (n : ℕ) (b : Bool) (y : J) : Fin n → F := valuationLeOne n (finrankLeMinpoly (finiteDimensionalAdjoin g D c b) y)

variable {g D c}
lemma notIdealSpan {y} (a : idealSpan_4 c y false) : ¬ idealSpan_4 c y true := fun b => by simpa using a.2.symm.trans b.2
lemma idealSpan_16 {y} (h : mvPowerSeriesDvdDiagonal g D c y) : idealSpan_4 c (constantCoeffMemSubalgebra g D c y) false := by
  simp only [constantCoeffMemSubalgebra, dif_pos h]; exact h.choose_spec.1
lemma yEqZ_3 {y z} (h : mvPowerSeriesDvdDiagonal g D c y) (h' : mvPowerSeriesDvdDiagonal g D c z) (e : constantCoeffMemSubalgebra g D c y = constantCoeffMemSubalgebra g D c z) : y = z := by
  simp only [constantCoeffMemSubalgebra, dif_pos h, dif_pos h'] at e
  rw [rIdentity_7 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma xIdentity_97 {x} (h : idealSpan_4 c x false) : ∃ y, mvPowerSeriesDvdDiagonal g D c y ∧ constantCoeffMemSubalgebra g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, FinrankIdentityCondition_2 g (idealSpan_4 c) D (valuationStrictBound g D s x) s := by
    by_cases f : finrankIdentity g (idealSpan_4 c) D x
    · exact ⟨.last D, by simp [FinrankIdentityCondition_2, valuationStrictBound, h, f]⟩
    · exact (existsAbsurdSucc le_rfl f).imp fun s k => (k.resolve_right fun k => notIdealSpan h k.1).2
  have k' : mvPowerSeriesDvdDiagonal g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [constantCoeffMemSubalgebra, dif_pos k', rIdentity_7 k'.choose_spec k (.inl rfl)]; simp⟩
lemma ifPosDifPosEq (v : J → F) (y) : valuationLtOne_5 g D c v false y = if mvPowerSeriesDvdDiagonal g D c y then v (constantCoeffMemSubalgebra g D c y) else 0 := by
  by_cases h : mvPowerSeriesDvdDiagonal g D c y
  · rw [if_pos h, constantCoeffMemSubalgebra, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma idealSpanIdentity_11 (v : J → F) (y) : valuationLtOne_5 g D c v true y = if idealSpan_4 c y true then v y else 0 := by
  by_cases t : idealSpan_4 c y true <;> simp [valuationLtOne_5, t]
lemma idealSpanIff_6 (y) : finiteDimensionalAdjoin g D c true y ↔ mvPowerSeriesDvdDiagonal g D c y ∧ ¬ idealSpan_4 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, notIdealSpan (by simpa [valuationStrictBound] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma idealSpanIff_5 (y) : finiteDimensionalAdjoin g D c false y ↔ idealSpan_4 c y true ∧ ¬ mvPowerSeriesDvdDiagonal g D c y := .rfl
lemma comapIdentityIffIdealSpan (ν : Bool → J → Fin n → F) (y) : comapIdentity g D e₄ e₅ c ν y none = 1 ↔ idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y :=
  pIff.trans (by rw [idealSpanIff_6]; tauto)

structure InlRoleUniqGrindData (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) : Prop where
  fderivIdentityInl : ∀ y, c (y, .inl true) = 1 → InlInrCondition (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, InlInrCondition (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma existsGrind (h : rangeRenaming fun j k => c (j, k)) : ∃ μ, InlRoleUniqGrindData c μ := by
  choose! μ m1 prodEqMul maxLeMaxRightMap using h
  exact ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩

namespace InlRoleUniqGrindData
variable {μ : J → J} (h : InlRoleUniqGrindData c μ)
include h
lemma idealSpan_25 {y b} (a : idealSpan_4 c y b) : idealSpan_4 c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.fderivIdentityInl y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma inrIff_4 {y b} (z) (a : idealSpan_4 c y b) (a' : idealSpan_4 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.fderivIdentityInl y a.1).2.2⟩
lemma fderivIdentity {y b} (a : idealSpan_4 c y b) : μ (μ y) = y :=
  ((h.inrIff_4 _ (h.idealSpan_25 a) (by simpa)).1 fun j => ((h.inrIff_4 _ a (h.idealSpan_25 a)).2 rfl j).symm).symm
lemma finrankLeNcard (b) : #{y | idealSpan_4 c y b} ≤ #{y | idealSpan_4 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.idealSpan_25 (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.fderivIdentity (y := y) (b := b) (by simpa using a), e, h.fderivIdentity (b := b) (by simpa using a')]
lemma idealSpanCardBijEq : #{y | finiteDimensionalAdjoin g D c true y} = #{y | finiteDimensionalAdjoin g D c false y} := by
  have a : #{y | mvPowerSeriesDvdDiagonal g D c y} = #{y | idealSpan_4 c y false} := card_bij (fun y _ => constantCoeffMemSubalgebra g D c y)
    (by simpa using fun y => idealSpan_16) (by simpa using fun y h z => yEqZ_3 h) (by simpa using fun y => xIdentity_97)
  have b := card_filter_add_card_filter_not (s := {y | mvPowerSeriesDvdDiagonal g D c y}) (idealSpan_4 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | idealSpan_4 c y true}) (mvPowerSeriesDvdDiagonal g D c)
  have := h.finrankLeNcard true; have := h.finrankLeNcard false
  simp only [filter_filter, idealSpanIff_6, idealSpanIff_5, and_comm (a := mvPowerSeriesDvdDiagonal g D c _) (b := idealSpan_4 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma mvPolynomialLeFinrank {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | finiteDimensionalAdjoin g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.idealSpanCardBijEq ▸ H)
  have a : FinrankIdentityCondition_2 .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [FinrankIdentityCondition_2, valuationStrictBound, Fin.val_last, ite_true] at a
  refine (finrankBound_37 _ _ hi a.2.1).2.1 ⟨a.1, b.1, finrankBound_37 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := existsAbsurdSucc le_rfl f
  exact f.elim (fun f => notIdealSpan f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma comapIdentityLeInl (ν : Bool → J → Fin n → F) :
    2 * wt (comapIdentity g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | finiteDimensionalAdjoin g D c true y} := by
  have a : wt (comapIdentity g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((pIff.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | idealSpan_4 c y true} {y | finiteDimensionalAdjoin g D c true y})
  have b : #{y | idealSpan_4 c y true} + #{y | idealSpan_4 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => notIdealSpan b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.finrankLeNcard true
  simp only [Bool.not_true] at this
  omega

def IdealSpanCardCondition (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) (y z : J) : Prop :=
  mvPowerSeriesDvdDiagonal g D c y ∧ z = μ (constantCoeffMemSubalgebra g D c y) ∨ ¬ mvPowerSeriesDvdDiagonal g D c y ∧ ¬ idealSpan_4 c z true ∧ finrankLeMinpoly (finiteDimensionalAdjoin g D c false) y = finrankLeMinpoly (finiteDimensionalAdjoin g D c true) z
lemma comapIdentityIff_3 (hk : card J < 2 ^ n) {y z} (a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y) (b : idealSpan_4 c z true ∨ mvPowerSeriesDvdDiagonal g D c z) :
    (∀ i, comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n) y (some (false, i)) = comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n) z (some (true, i))) ↔
      IdealSpanCardCondition g D c μ y z := by
  have v : ∀ S j, normedFieldEqNorm (valuationLeOne n (finrankLeMinpoly S j)) = finrankLeMinpoly (J := J) S j := fun S j => kIdentity ((card_le_univ _).trans_lt hk)
  simp only [IdealSpanCardCondition, comapIdentity, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, ifPosDifPosEq, idealSpanIdentity_11,
    idealSpanIff_6, idealSpanIff_5]
  have := fun k : mvPowerSeriesDvdDiagonal g D c y => h.idealSpan_25 (idealSpan_16 k)
  have := fun k : mvPowerSeriesDvdDiagonal g D c y => h.inrIff_4 z (idealSpan_16 k)
  by_cases p : mvPowerSeriesDvdDiagonal g D c y <;> by_cases p' : idealSpan_4 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, degreeEqValuation, extendIff, finrankIdentity_2, ← funext_iff (β := fun _ : Fin n => F), ← injectiveInProof.eq_iff, v] <;> grind

theorem cardLeFactorial (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, NameSpanChartKindData (comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, valuationLtOne_5 g D c v false y = valuationLtOne_5 g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y) =>
    show ∃ z, (idealSpan_4 c z true ∨ mvPowerSeriesDvdDiagonal g D c z) ∧ IdealSpanCardCondition g D c μ y z from by
      by_cases p : mvPowerSeriesDvdDiagonal g D c y
      · exact ⟨_, .inl (h.idealSpan_25 (idealSpan_16 p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := nIdentity_5 (S := finiteDimensionalAdjoin g D c true)
          ((cardLtCardEquivFinLt ((idealSpanIff_5 y).2 ⟨by tauto, p⟩)).trans_eq h.idealSpanCardBijEq.symm)
        exact ⟨z, .inr ((idealSpanIff_6 z).1 b).1, .inr ⟨p, ((idealSpanIff_6 z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : mvPowerSeriesDvdDiagonal g D c y) => h.idealSpan_25 (idealSpan_16 k)
  have t3Impl := fun y (k : mvPowerSeriesDvdDiagonal g D c y) => h.fderivIdentity (idealSpan_16 k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y then π y else y :=
    ⟨.ofBijective (fun y => if idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := yEqZ_3 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := idealSpanIff_5 (g := g) (D := D) (c := c) y; have := idealSpanIff_5 (g := g) (D := D) (c := c) z
        have := t3Impl y; have := t3Impl z; have := iEqJ (S := finiteDimensionalAdjoin g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold IdealSpanCardCondition at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (comapIdentityIffIdealSpan e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [comapIdentityIffIdealSpan] at a b
    have := p1 y a; have := p2 y a; have := iEqJ (S := finiteDimensionalAdjoin g D c true) (i := z) (j := π y)
    have := idealSpanIff_6 (g := g) (D := D) (c := c) z; have := idealSpanIff_6 (g := g) (D := D) (c := c) (π y)
    rw [h.comapIdentityIff_3 e₄ e₅ hk a b, hπ, if_pos a]; unfold IdealSpanCardCondition at *; grind
  simp only [ifPosDifPosEq, idealSpanIdentity_11, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : mvPowerSeriesDvdDiagonal g D c y => H _ _ (h.fderivIdentityInl _ (idealSpan_16 k).1)
    unfold IdealSpanCardCondition at *; grind
  have k : ∀ y, idealSpan_4 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := xIdentity_97 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold IdealSpanCardCondition at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.idealSpan_25 (b := true) ⟨t.1, by simp [b]⟩), h.fderivIdentity (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end InlRoleUniqGrindData

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
