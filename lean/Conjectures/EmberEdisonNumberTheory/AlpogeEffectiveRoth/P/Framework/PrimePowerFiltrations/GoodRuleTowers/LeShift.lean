module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SpanHj

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open RadialMetricAction

section IsCMCondition
variable {ι : Type} {n : ℕ}
def computableGtTail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem addEqRel (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : computableGtTail (A + B) l m = computableGtTail A l m + computableGtTail B l m := by
  simp only [computableGtTail, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem iteEqLeftSingleLeSumLe (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ computableGtTail A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem valueEqZero_370 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    computableGtTail A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem singleIdentity_58 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computableGtTail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computableGtTail, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem singleIdentity_175 {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem cardLePow {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem sizeStrongInductionOn (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computableGtTail A l (m + i) ≤ computableGtTail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := singleIdentity_175 A (l, j) le_rfl
    have lt := (cardLePow h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, addEqRel]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (iteEqLeftSingleLeSumLe A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (valueEqZero_370 none)))
  obtain ⟨A', eA, a₁, a₂⟩ := singleIdentity_175 A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := singleIdentity_175 B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((cardLePow a₁ a₂).2 hq (min_eq_left hle)) (cardLePow b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (cardLePow a₁ a₂).1 ((cardLePow b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, addEqRel, addEqRel, singleIdentity_58, singleIdentity_58] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (valueEqZero_370 fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end IsCMCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def LeShift (κ : ZMod (p ^ n)) (x y : PrimePowerFiltrationRule W n) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem updateGt {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsUniformLocal (pairVariables (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := indepIff.1 hE
  have := ind.mvPolynomialDvdAeval h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact indepIff.2 ⟨this.1, h', this.2⟩
theorem addGt_4 {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (κ : ZMod (p ^ n)) :
    IsUniformLocal (pairVariables (fun ω => E ω + κ * E' ω) E') := by simpa using updateGt hE 1 κ

theorem LeShift.smul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltrationRule W n} (h : LeShift κ x y) (t : ℝ≥0) :
    LeShift κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← boxIdentity, h E E' hE, boxIdentity]
theorem LeShift.mul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltrationRule W n} (h : LeShift κ x y) (χ : ZMod (p ^ n)) : LeShift (κ * χ) x y := by
  have nat : ∀ m : ℕ, LeShift (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (addGt_4 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem LeShift.congr {κ : ZMod (p ^ n)} {x y x' y' : PrimePowerFiltrationRule W n} (h : LeShift κ x y) (hx : ∀ E, IsUniformLocal E → x' E = x E)
    (hy : ∀ E, IsUniformLocal E → y' E = y E) : LeShift κ x' y' := fun E E' hE => by
  rw [hx _ (indepIff.1 (addGt_4 hE κ)).1, hx _ (indepIff.1 hE).1, hy _ (indepIff.1 hE).2.1,
    h E E' hE]
theorem submoduleIff_11 {x y : PrimePowerFiltrationRule W n} : LeShift 1 x y ↔ Le x y := by simp only [LeShift, Le, one_mul]

theorem submoduleZMod_90 {l : ℝ} (T : SubReadSurjReadData D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (submoduleIff_11.2 (T.diffHj j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using LeShift.mul (κ := p) (T.hLtInProof_4 j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, SubReadSurjReadData D n η l) (h : ParDisjointSpanSpanData p η Λ)
include h
omit T in
theorem shiftElimEq {T : ∀ l : Λ, SubReadSurjReadData D n η l} {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) {x x' y y' : W.M.F}
    (hx : x ∈ coneImpl T E) (hx' : x' ∈ coneImpl T E) (hy : y ∈ coneImpl T E') (hy' : y' ∈ coneImpl T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  exact (distIdentity_2 ind (matrixConditionSubmoduleMatrix h₁ h hx).1 (matrixConditionSubmoduleMatrix h₁ h hx').1
    (matrixConditionSubmoduleMatrix h₁ h ((coneInProof_14 T h₁ h).box _ hx _ hx')).1 (matrixConditionSubmoduleMatrix h₁ h hx).2 (matrixConditionSubmoduleMatrix h₁ h hx').2
    (matrixConditionSubmoduleMatrix h₂ h hy).2 (matrixConditionSubmoduleMatrix h₂ h hy').2).2.2.symm

open Classical in
theorem submoduleZMod_70 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, computableGtTail A l (m + i) ≤ computableGtTail B l m) :
    LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (spanUniv_10 T A) (spanUniv_10 T B) := by
  have single : ∀ l j t E, IsUniformLocal E → spanUniv_10 T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [finsuppIdentity_3 T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine sizeStrongInductionOn (P := fun A B => LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (spanUniv_10 T A) (spanUniv_10 T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [combEqZero, combEqZero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have hEImpl := addGt_4 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := addMemIcc T
    rw [addIdentity_7 T (indepIff.1 hEImpl).1 h, addIdentity_7 T (indepIff.1 hE).1 h,
      addIdentity_7 T (indepIff.1 hE).2.1 h, shiftElimEq h hEImpl (m _ _) (m _ _) (m _ _) (m _ _),
      shiftElimEq h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((submoduleZMod_90 (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [combEqZero, (T l).valueEqZero_21, RadialMetricAction.valueEqZero_10]
  · exact ((submoduleZMod_90 (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem spanUniv_22 (a : Λ × Fin n → ℝ≥0) : Le (spanUniv_10 T a) (spanUniv_10 T a) := by
  simpa [submoduleIff_11] using submoduleZMod_70 T h 0 1 (A := a) fun _ _ => le_rfl

private def flatInProof_6 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem spanUnivEqSpan_3 (ϱ : ℝ≥0) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    spanUniv_10 T (flatInProof_6 Λ n ϱ) E = ϱ • boxSum Finset.univ fun l => (T l).G n E := by
  have flat := coneInProof_14 T hE h
  rw [spanUniv_10, flat.spanIdentity_15 fun q => flat.smul _ _ (submoduleMatrix_51 T E q.1 q.2.2), spanIdentity_3]
  refine spanIdentity fun l _ => ?_
  cases n with
  | zero => rw [(T l).valueEqZero_21, RadialMetricAction.valueEqZero_10, Finset.univ_eq_empty, spanEqZero]
  | succ m =>
    rw [flat.spanIdentity_9 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (submoduleMatrix_51 T E l (Fin.last m).2))
      fun j _ e => by rw [flatInProof_6, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), RadialMetricAction.valueEqZero_3]]
    simp [flatInProof_6]

theorem spanUnivGt (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (spanUniv_10 T a) fun E => ϱ • entropyFiltration W E := fun E E' hE => by
  have h₂ := (indepIff.1 hE).2.1
  have top : spanUniv_10 T a (fun ω => E ω + E' ω) ⊞₂ spanUniv_10 T (flatInProof_6 Λ n ϱ) E' =
      spanUniv_10 T a E ⊞₂ spanUniv_10 T (flatInProof_6 Λ n ϱ) E' := by
    refine submoduleIff_11.1 ?_ E E' hE
    simpa using submoduleZMod_70 T h 0 1 (A := a) (B := flatInProof_6 Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (valueEqZero_370 fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := iteEqLeftSingleLeSumLe (flatInProof_6 Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [flatInProof_6, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, IsUniformLocal (pairVariables L E') → spanUniv_10 T a L ⊞₂ ϱ • entropyFiltration W E' =
      (spanUniv_10 T a L ⊞₂ spanUniv_10 T (flatInProof_6 Λ n ϱ) E') ⊞₂ ϱ • spanRangeIndicatorBase_2 D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := indepIff.1 hL
    have mem := matrixConditionSubmoduleMatrix h₁ h (addMemIcc T L a)
    rw [← spanIdentity_56 T h₂ h, boxIdentity, ← spanUnivEqSpan_3 T h ϱ h₂]
    exact (distIdentity_3 ind mem.1 mem.2 (matrixConditionSubmoduleMatrix h₂ h (addMemIcc T E' _)).2
      ((submoduleMatrixIsClosed E').1.smul ϱ _ (submoduleMatrixGt_2 h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using addGt_4 hE 1), top]

end ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
