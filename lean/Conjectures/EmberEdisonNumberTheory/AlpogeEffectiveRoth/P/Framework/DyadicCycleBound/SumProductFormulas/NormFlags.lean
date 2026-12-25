module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Submodule3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.InlEqSum

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (frameInProof : Frame) (h i : ℕ) : ℝ := 2 * (2 * (frameInProof.D * h) + 1) ^ i

section
variable {Z T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype T]
structure EncArrTopEncData (D i c : ℕ) (n : ℝ) (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3) : Prop where
  epImpl : ∀ xl ofRealMulVec z tendstoGtCoeff tr, CoeffSupportCondition 0 i (L xl ofRealMulVec z tendstoGtCoeff tr)
  norm : ∀ xl ofRealMulVec, ∑ z, ∑ tendstoGtCoeff, ∑ tr, idealEqLog D (L xl ofRealMulVec z tendstoGtCoeff tr) ≤ 2 ^ c
  left : idealMvPowerSeries_6 n fun (p : hExpIdentityIdentity × T) (q : EquivPermCondition_4 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : idealMvPowerSeries_6 n fun (p : hExpIdentityIdentity × Z × T) (q : EquivPermCondition_4 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def submoduleInProof_485 (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3) (Φ : Z → T → T → submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) : submoduleInProof_3 :=
  ∑ z, ∑ tendstoGtCoeff, ∑ tr, L xl ofRealMulVec z tendstoGtCoeff tr * Φ z tendstoGtCoeff tr
end

def CondSuccCondition {hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype EquivPermCondition_4] (s h k : ℕ) (r : ℝ) (A B : hExpIdentityIdentity → EquivPermCondition_4 → ℚ) : Prop :=
  ∃ TrdegOverCondition : Matrix hExpIdentityIdentity EquivPermCondition_4 ℚ, (TrdegOverCondition.rank : ℝ) ≤ r ∧ (∀ x y, |TrdegOverCondition x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y + TrdegOverCondition x y)

namespace CondSuccCondition
variable {hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype EquivPermCondition_4] {s h k k' : ℕ} {r r' : ℝ} {A B C : hExpIdentityIdentity → EquivPermCondition_4 → ℚ}
lemma mono (H : CondSuccCondition s h k r A B) (e : r ≤ r') : CondSuccCondition s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma matrixZeroApply (hr : 0 ≤ r) (H : ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y)) : CondSuccCondition s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_eqImpl (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : CondSuccCondition s h k r A B :=
  matrixZeroApply hr fun x y => H x y ▸ CoreCondition.reflImpl (by positivity) _
lemma congr {A' B' : hExpIdentityIdentity → EquivPermCondition_4 → ℚ} (H : CondSuccCondition s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    CondSuccCondition s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : CondSuccCondition s h k r A B) (H' : CondSuccCondition s h k' r' B C) : CondSuccCondition s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast rankBound_5 M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).elimSumSumType _)).mono (le_of_eq ?_)
    push_cast
    ring
end CondSuccCondition

lemma Frame.frameNonneg (frameInProof : Frame) (h i : ℕ) : 0 ≤ frameInProof.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.frameBound (frameInProof : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : frameInProof.ρ h i ≤ frameInProof.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3}
  {Φ : Z → T → T → submoduleInProof_3}
lemma EncArrTopEncData.mono (H : EncArrTopEncData D i c n L) (e : i ≤ i') (e' : c ≤ c') : EncArrTopEncData D i' c' n L :=
  ⟨fun xl ofRealMulVec z a b => (H.epImpl xl ofRealMulVec z a b).mono le_rfl e,
    fun xl ofRealMulVec => (H.norm xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma EncArrTopEncData.valueNonneg_3 (H : EncArrTopEncData D i c n L) : 0 ≤ n := H.left.valueNonneg_3
private lemma EncArrTopEncData.finrankNonneg (H : EncArrTopEncData D i c n L) (frameInProof : Frame) (h j k : ℕ) :
    0 ≤ k * frameInProof.ρ h j * n * card T / 2 ^ frameInProof.Δ := by
  have := H.valueNonneg_3
  have := frameInProof.frameNonneg h j
  positivity
lemma EncArrTopEncData.submoduleInProof_477 (H : EncArrTopEncData D i c n L) (e : i ≤ i') (he : ∀ z a b, CoeffSupportCondition 0 i' (Φ z a b)) (xl ofRealMulVec) :
    CoeffSupportCondition 0 i' (submoduleInProof_485 L Φ xl ofRealMulVec) :=
  CoeffSupportCondition.mprInProof fun z _ => CoeffSupportCondition.mprInProof fun a _ => CoeffSupportCondition.mprInProof fun b _ => ((H.epImpl xl ofRealMulVec z a b).mono le_rfl e).mul (he z a b)
private lemma submoduleEqSum_6 (xl ofRealMulVec) : submoduleInProof_485 L Φ xl ofRealMulVec = ∑ q : Z × T × T, L xl ofRealMulVec q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [submoduleInProof_485, Fintype.sum_prod_type]
private lemma EncArrTopEncData.norm' (H : EncArrTopEncData D i c n L) (xl ofRealMulVec) : ∑ q : Z × T × T, idealEqLog D (L xl ofRealMulVec q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl ofRealMulVec
lemma EncArrTopEncData.submoduleLePow_14 (H : EncArrTopEncData D i c n L) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (xl ofRealMulVec) :
    idealEqLog D (submoduleInProof_485 L Φ xl ofRealMulVec) ≤ 2 ^ (c + m) := by
  rw [submoduleEqSum_6]
  refine (sumBound_2 _ _).trans ?_
  simpa using sumLePow_7 (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl ofRealMulVec) fun q => by
    simpa using hn _ _ _
private lemma submoduleEqSum_4 {Y : Type} [Fintype Y] (M G : Z → T → T → Y → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 L (fun z a b => ∑ y, M z a b y * G z a b y) xl ofRealMulVec = ∑ q : (Z × T × T) × Y,
      L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [submoduleInProof_485, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma EncArrTopEncData.normIdentity_13 {Y : Type} [Fintype Y] (H : EncArrTopEncData D i c n L) {M : Z → T → T → Y → submoduleInProof_3}
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) (xl ofRealMulVec) : ∑ q : (Z × T × T) × Y,
      idealEqLog D (L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sumLePow_7 (L := fun q : Z × T × T => L xl ofRealMulVec q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl ofRealMulVec) fun q => hn q.1 q.2.1 q.2.2
private lemma EncArrTopEncData.submoduleInProof_484 {n' : ℝ} (H : EncArrTopEncData D i c n L) (hl : idealMvPowerSeries_6 n' fun a (q : Z × T) => Φ q.1 a q.2) :
    idealMvPowerSeries_6 (n * n') (submoduleInProof_485 L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).mprInProof.congr fun xl ofRealMulVec => by
    simp only [submoduleInProof_485, Fintype.sum_prod_type]
    exact sum_comm
private lemma EncArrTopEncData.submoduleInProof_470 {n' : ℝ} (H : EncArrTopEncData D i c n L) (hr : idealMvPowerSeries_6 n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    idealMvPowerSeries_6 (n * n') (submoduleInProof_485 L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).mprInProof.congr fun xl ofRealMulVec => by simp only [submoduleInProof_485, Fintype.sum_prod_type]
private lemma EncArrTopEncData.matrixLePow_4 [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : EncArrTopEncData D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : idealMvPowerSeries_6 n' (submoduleInProof_485 L Φ)) :
    ((Matrix.of fun x y => comapBoundZeroLeOneLe H i (submoduleInProof_485 L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |comapBoundZeroLeOneLe H i (submoduleInProof_485 L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : idealEqLog D (submoduleInProof_485 L Φ x y) ≤ 2 ^ h := (hL.submoduleLePow_14 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, comapBoundZeroLeOneLe] using
      matrixLePow_11 (d := D * h) (RangeSubmoduleCondition H i) _ hw (hL.submoduleInProof_477 le_rfl he) fun x y e => finBound hD (hn' x y)
  · exact_mod_cast (subPosCoeffSumLe (H := H) hi (hL.submoduleInProof_477 le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : hExpIdentityIdentity → EquivPermCondition_4 → Z' → T' × T → T' × T → submoduleInProof_3} {M : Z' → T' → T' → A → submoduleInProof_3}
private def submoduleInProof_391 (L : hExpIdentityIdentity → EquivPermCondition_4 → Z' → T' × T → T' × T → submoduleInProof_3) (M : Z' → T' → T' → A → submoduleInProof_3)
    (r : Z' → T' → T' → A → Z) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) (z : Z) (a b : T) : submoduleInProof_3 :=
  submoduleInProof_270 (fun q : (Z' × T' × T') × A => L xl ofRealMulVec q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma submoduleIdentity_133 (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl ofRealMulVec = submoduleInProof_485 (submoduleInProof_391 L M r) Φ xl ofRealMulVec := by
  rw [submoduleEqSum_4, sumIdentity_112, submoduleInProof_485]
  refine Eq.symm ((sumIdentity_163 _).trans ?_)
  simp only [submoduleInProof_391, submoduleEqSum]

private lemma EncArrTopEncData.comapAlgebraMap (H : EncArrTopEncData D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) : EncArrTopEncData D i (c + m) (card T' * n) (submoduleInProof_391 L M r) where
  epImpl xl ofRealMulVec z a b := submoduleInProof_267 (fun _ => (H.epImpl _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl ofRealMulVec := by
    have := H.normIdentity_13 (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl ofRealMulVec
    rw [sumIdentity_112] at this
    rw [sumIdentity_163]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => submoduleLeSum_2 _ _).trans this
  left := (idealMvPowerSeries_6.algebraMapIff fun a' : T' => idealMvPowerSeries_6.xEqInr (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).zXCondition fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * adjoinEqTop (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [submoduleInProof_391, submoduleInProof_270, Fintype.sum_prod_type, mul_comm (adjoinEqTop _), mul_assoc]
    exact sum_comm
  right := (idealMvPowerSeries_6.algebraMapIff fun b' : T' => idealMvPowerSeries_6.xEqInr (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).zXCondition fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * adjoinEqTop (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [submoduleInProof_391, submoduleInProof_270, Fintype.sum_prod_type, mul_comm (adjoinEqTop _), mul_assoc]
    exact (sumIdentity_163 _).symm
end

def SubmoduleSpanCondition_3 (frameInProof : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → submoduleInProof_3) : Prop :=
  ∀ (hExpIdentityIdentity EquivPermCondition_4 : Type) [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] (n : ℝ) (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3), EncArrTopEncData frameInProof.D i c n L →
    CondSuccCondition frameInProof.s h k (k * frameInProof.ρ h (i + k) * n * card T / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L Φ xl ofRealMulVec)) fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + k) (submoduleInProof_485 L Φ' xl ofRealMulVec)

namespace SubmoduleSpanCondition_3
variable {frameInProof : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' hGt_14 : Z → T → T → submoduleInProof_3}
lemma reflImpl (Φ : Z → T → T → submoduleInProof_3) : SubmoduleSpanCondition_3 frameInProof h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eqImpl (hL.finrankNonneg ..) fun _ _ => rfl
lemma mono (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : c' ≤ c) : SubmoduleSpanCondition_3 frameInProof h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ toAffinePoint_50} (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, toAffinePoint_50 z a b = Φ' z a b) :
    SubmoduleSpanCondition_3 frameInProof h i k c Ψ toAffinePoint_50 := by
  rwa [show Ψ = Φ from funext₃ e, show toAffinePoint_50 = Φ' from funext₃ e']
lemma trans (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (H' : SubmoduleSpanCondition_3 frameInProof h (i + k) k' c Φ' hGt_14) : SubmoduleSpanCondition_3 frameInProof h i (k + k') c Φ hGt_14 := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.valueNonneg_3
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact frameInProof.frameBound h (Nat.le_add_right ..)
lemma sumSmallGt {h'} (hF : frameInProof.Flat i (i + k) h') (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eqImpl (hL.finrankNonneg ..) fun xl ofRealMulVec => (frameIdentity_2 hF (hL.submoduleInProof_477 le_rfl he xl ofRealMulVec)).symm
lemma aevalEqEval {m h'} (hF : frameInProof.Flat i (i + 1) h') (hE : ∀ z a b, MatrixFinsuppCondition i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, CoeffSupportCondition 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, idealEqLog frameInProof.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + frameInProof.s ≤ h') :
    SubmoduleSpanCondition_3 frameInProof h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .matrixZeroApply (hL.finrankNonneg ..) fun xl ofRealMulVec => ?_
  have e : comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L Φ xl ofRealMulVec) = comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L Φ' xl ofRealMulVec) := by
    have := (MatrixFinsuppCondition.mprInProof (s := univ) fun z _ => MatrixFinsuppCondition.mprInProof (s := univ) fun a _ => MatrixFinsuppCondition.mprInProof (s := univ) fun b _ =>
      (MatrixFinsuppCondition.reflImpl (L xl ofRealMulVec z a b)).mul (hE z a b)).comapBoundZeroLeOneLe (H := frameInProof.H) 1
    simpa only [one_mul, submoduleInProof_485] using this.symm
  rw [e]
  refine (trunc (s := frameInProof.s) (hL.submoduleInProof_477 i.le_succ he xl ofRealMulVec) (hL.submoduleLePow_14 hn xl ofRealMulVec) ?_).mono ?_
  · exact hc.trans (hF.logPos le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma powerSeriesExpand {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : AddMonoidAlgebraData} (hF : frameInProof.Flat i (i + 1) h')
    (L : Z → T → T → Y → submoduleInProof_3) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → addMonoidAlgebra → submoduleInProof_3)
    (hL : ∀ z a b y, CoeffSupportCondition 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, ConstVarSaturationData frameInProof.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + frameInProof.s ≤ h') (hp : p.SignIdentityWittVectorCondition h' u σ) :
    SubmoduleSpanCondition_3 frameInProof h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, adjoinEqTop (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .matrixZeroApply (hL'.finrankNonneg ..) fun xl ofRealMulVec => ?_
  obtain ⟨h1, h2, h3⟩ := hF.logPos le_rfl i.lt_succ_self
  rw [submoduleEqSum_4, submoduleEqSum_4, Nat.cast_one, mul_one]
  exact sumCongrLeRflMap _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.epImpl _ _ _ _ _).mul (hL _ _ _ _)) (hL'.normIdentity_13 hn xl ofRealMulVec) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {endInProof_3 KillKillData : Z → T → T → submoduleInProof_3} (hF : frameInProof.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + endInProof_3 z a b + KillKillData z a b)
    (he : ∀ z a b, CoeffSupportCondition 0 i (Φ' z a b) ∧ CoeffSupportCondition 0 i (endInProof_3 z a b) ∧ CoeffSupportCondition 0 i (KillKillData z a b))
    (hn : ∀ z a b, idealEqLog frameInProof.D (endInProof_3 z a b) ≤ 2 ^ m ∧ idealEqLog frameInProof.D (KillKillData z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : idealMvPowerSeries_6 (card T / 2 ^ frameInProof.Δ) fun a (q : Z × T) => endInProof_3 q.1 a q.2)
    (hr : idealMvPowerSeries_6 (card T / 2 ^ frameInProof.Δ) fun (q : Z × T) b => KillKillData q.1 q.2 b) : SubmoduleSpanCondition_3 frameInProof h i 1 c Φ Φ' := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.matrixLePow_4 (H := frameInProof.H) frameInProof.valuePos_26 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.submoduleInProof_484 hl)
  obtain ⟨r2, a2⟩ := hL.matrixLePow_4 (H := frameInProof.H) frameInProof.valuePos_26 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.submoduleInProof_470 hr)
  refine ⟨(.of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L endInProof_3 x y)) + .of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L KillKillData x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (rankBound_5 _ _)).trans ?_
    have := hL.valueNonneg_3
    calc _ ≤ frameInProof.ρ h i * n * card T / 2 ^ frameInProof.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact frameInProof.frameBound h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : submoduleInProof_485 L Φ x y = submoduleInProof_485 L Φ' x y + (submoduleInProof_485 L endInProof_3 x y + submoduleInProof_485 L KillKillData x y) := by
      simp only [submoduleInProof_485, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [frameIdentity_2 hF (hL.submoduleInProof_477 le_rfl (fun z a b => (he z a b).1) x y), split, comapBoundZeroLeOneLe, coeffSumIdentity_2, coeffSumIdentity_2]
    exact CoreCondition.reflImpl (by positivity) _
lemma comapAlgebraMap {A : Type} [Fintype A] {m : ℕ} (H : SubmoduleSpanCondition_3 frameInProof h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → submoduleInProof_3)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (M z a b y) ≤ 2 ^ m) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  refine ((H _ _ _ _ (hL.comapAlgebraMap r he hn)).congr (fun xl ofRealMulVec => ?_) fun xl ofRealMulVec => ?_).mono (le_of_eq ?_)
  · rw [submoduleIdentity_133]
  · rw [submoduleIdentity_133]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma frameGt (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : T' ≃ T) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  have hp (Ψ : Z → T → T → submoduleInProof_3) xl ofRealMulVec : submoduleInProof_485 L (fun z a b => Ψ z (e a) (e b)) xl ofRealMulVec =
      submoduleInProof_485 (fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b)) Ψ xl ofRealMulVec := by
    simp only [submoduleInProof_485, ← e.sum_comp, e.symm_apply_apply]
  have hL' : EncArrTopEncData frameInProof.D i c n fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.epImpl _ _ _ _ _, fun xl ofRealMulVec => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl ofRealMulVec,
    hL.left.comp (fun p : hExpIdentityIdentity × T => (p.1, e.symm p.2)) fun q : EquivPermCondition_4 × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : hExpIdentityIdentity × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : EquivPermCondition_4 × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl ofRealMulVec => by rw [hp]) fun xl ofRealMulVec => by rw [hp]
end SubmoduleSpanCondition_3

def aevalNeIdeal {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] {B : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (subalgebraMatrix : Fin B → Γ × O × O → T → T → submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) : submoduleInProof_3 :=
  ∑ γ, ∑ sg : Fin (B + 1) → subringMvPolynomial, Ll γ xl (sg 0) * Lr γ ofRealMulVec (sg (.last B)) *
    ∏ c, subalgebraMatrix c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype T]
private def oneLeValuation (e : subringMvPolynomial ≃ O × T) (C : Γ × O × O → T → T → submoduleInProof_3) (γ : Γ) (s s' : subringMvPolynomial) : submoduleInProof_3 :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def submoduleInProof_447 (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (R : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4)
    (z : Γ × O × O) (a b : T) : submoduleInProof_3 := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 ofRealMulVec (e.symm (z.2.2, b))

private lemma sumIdentity_373 {K : Type} [AddCommMonoid K] (e : subringMvPolynomial ≃ O × T) (G : Γ → subringMvPolynomial → subringMvPolynomial → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma submoduleEqSum_2 (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (R : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3)
    (C : Γ × O × O → T → T → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 (submoduleInProof_447 e Ll R) C xl ofRealMulVec = ∑ γ, ∑ s', (∑ s, Ll γ xl s * oneLeValuation e C γ s s') * R γ ofRealMulVec s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sumIdentity_373 e]
  simp only [submoduleInProof_485, submoduleInProof_447, oneLeValuation, e.apply_symm_apply, mul_right_comm]

private lemma cardSubmodule_7 {D i g a b : ℕ} (e : subringMvPolynomial ≃ O × T) {Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3} {R : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3}
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (R γ x s)) (n1 : ∀ γ x s, idealEqLog D (Ll γ x s) ≤ 2 ^ a)
    (n2Impl : ∀ γ x s, idealEqLog D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) :
    EncArrTopEncData D i (g + g + g + (a + b)) (card (Γ × O)) (submoduleInProof_447 e Ll R) where
  epImpl _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl ofRealMulVec := by
    refine (sumIdentity_373 e fun γ s s' => idealEqLog D (Ll γ xl s * R γ ofRealMulVec s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sumLePow_2 ?_ fun q => mulLePow_9 (n1 _ _ _) (n2Impl _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := idealMvPowerSeries_6.index (fun (j : Γ × O) (p : hExpIdentityIdentity × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : EquivPermCondition_4 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (idealMvPowerSeries_6.index (fun (j : Γ × O) (q : EquivPermCondition_4 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : hExpIdentityIdentity × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma frameGt_20 {frameInProof : Frame} [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] {B h i k c l m g : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (subalgebraMatrix submoduleSubalgebraMatrix_2 : Fin B → Γ × O × O → T → T → submoduleInProof_3)
    (H : ∀ j, SubmoduleSpanCondition_3 frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrix_2 j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ l) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundInProof_3 : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (subalgebraMatrix j) γ) (Lr γ ofRealMulVec) s))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (submoduleSubalgebraMatrix_2 j) γ) (Lr γ ofRealMulVec) s) := by
  induction B generalizing i l Ll with
  | zero => exact .of_eqImpl (by simp) fun xl ofRealMulVec => by simp [submoduleInProof_251]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((cardSubmodule_7 (e 0)
      (R := fun γ ofRealMulVec => submoduleInProof_251 (fun j : Fin B => oneLeValuation (e j.succ) (subalgebraMatrix j.succ) γ) (Lr γ ofRealMulVec)) e1
      (fun γ x s => submoduleMatrix_94 (fun _ _ _ => e3Impl _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => submoduleLePow_6 hS (fun _ _ _ => toNNRealSubmodule _ _ _ _) (n2Impl γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have sumMemSubmodule_2 := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * oneLeValuation (e 0) (submoduleSubalgebraMatrix_2 0) γ s s') (fun j => subalgebraMatrix j.succ) (fun j => submoduleSubalgebraMatrix_2 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => CoeffSupportCondition.mprInProof fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((e4 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (e3Impl _ z a b).mono le_rfl hk)
      (fun j z a b => (e4 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (sumBound_2 _ _).trans
        (sumLePow_2 hS fun s => mulLePow_9 (n1 _ _ _) (powBoundInProof_3 0 _ _ _)))
      (fun j => toNNRealSubmodule j.succ) (fun j => powBoundInProof_3 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [submoduleEqSum_2, Fin.val_zero, zero_mul, add_zero] at first
    simp only [submoduleEqMatrix_3]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans sumMemSubmodule_2).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := frameInProof.frameBound h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * frameInProof.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ frameInProof.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem frameGt_6 {frameInProof : Frame} {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype T] [Fintype hExpIdentityIdentity]
    [Fintype EquivPermCondition_4] {B h i k c m g : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T)) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3)
    (subalgebraMatrix submoduleSubalgebraMatrix_2 : Fin B → Γ × O × O → T → T → submoduleInProof_3) (H : ∀ j, SubmoduleSpanCondition_3 frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrix_2 j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ m) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundInProof_3 : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k) (aevalNeIdeal e Ll Lr submoduleSubalgebraMatrix_2 xl ofRealMulVec) := by
  have hl (C : Fin B → Γ × O × O → T → T → submoduleInProof_3) xl ofRealMulVec : aevalNeIdeal e Ll Lr C xl ofRealMulVec =
      ∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (C j) γ) (Lr γ ofRealMulVec) s :=
    sum_congr rfl fun γ _ => lastEqSubmodule (Ll γ xl) (fun j => oneLeValuation (e j) (C j) γ) (Lr γ ofRealMulVec)
  simp only [hl]
  exact frameGt_20 e Ll Lr subalgebraMatrix submoduleSubalgebraMatrix_2 H e1 e2 e3Impl e4 n1 n2Impl toNNRealSubmodule powBoundInProof_3 hΓ hS (by rw [add_mul] at hc; omega)

def logLeFinrank {R : Type} [Fintype R] (lab : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | lab r = some j ∧ κ r = 1}

structure FrameFrameNormData where
  frameInProof : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def DepSubmoduleSubgroupEquivDepData (p : FrameFrameNormData) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → submoduleInProof_3) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → X → submoduleInProof_3) : Prop :=
  (∀ r j, lab r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → submoduleInProof_3, (∀ x, CoeffSupportCondition 0 p.i₀ (L x)) →
    ∑ x, idealEqLog p.frameInProof.D (L x) ≤ 2 ^ p.c →
    CoreCondition (2 * k / 2 ^ p.frameInProof.s) (comapBoundZeroLeOneLe p.frameInProof.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (comapBoundZeroLeOneLe p.frameInProof.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace DepSubmoduleSubgroupEquivDepData
variable {p : FrameFrameNormData} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → submoduleInProof_3}
  {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → submoduleInProof_3}
lemma reflImpl (f : X → submoduleInProof_3) : DepSubmoduleSubgroupEquivDepData p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, oneIdentity_2 (by simp [logLeFinrank]),
      one_mul]
  simp only [e]
  exact CoreCondition.reflImpl (by simp) _
lemma sumSmallGt (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, CoeffSupportCondition 0 (p.i₀ + k) (V κ x)) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) f lab V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, addIdentity_139 h1 (CoeffSupportCondition.mprInProof fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (CoeffSupportCondition.mprInProof fun κ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma elimEqLab {U B : Type} [Fintype U] [Fintype B] (lab : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      logLeFinrank lab (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [logLeFinrank, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma elimIffLab {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, lab r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, logLeFinrank lab (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have toLexIdentity q c : logLeFinrank lab (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [elimEqLab, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [toLexIdentity] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, toLexIdentity] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem polynomialIdentity_2 (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : AddMonoidAlgebraData}
    (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → submoduleInProof_3) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → addMonoidAlgebra → submoduleInProof_3) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → submoduleInProof_3)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, adjoinEqTop (I κ x a u))
    (hM : ∀ κ x a, CoeffSupportCondition 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, idealEqLog p.frameInProof.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, ConstVarSaturationData p.frameInProof.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.frameInProof.s ≤ p.h) (ht : t.SignIdentityWittVectorCondition p.h (p.Q * u) p.σ) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : submoduleInProof_3 :=
    adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, idealEqLog p.frameInProof.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (prodLePow_2 hQ fun q => hn (x q))
    exact mulLeCard.trans ((mul_le_of_le_one_left (valueNonneg _ _) (oneBound_3 _)).trans (prodBound _ _))
  have sumBound_38 := sumCongrLeRflMap (H := p.frameInProof.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sumLePow_7 (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (CoreCondition.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.frameInProof.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert sumBound_38 using 2
  · simp only [hV, N, ← sumIdentity_8, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := inlLeProd p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, elimIffLab fun r j e => (H.1 r j e).2]
    refine (inlEqSum_3 fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      adjoinEqTop ((∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sumIdentity_8, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← mulIdentity_11]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → submoduleInProof_3) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, CoeffSupportCondition 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog p.frameInProof.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    SubmoduleSpanCondition_3 p.frameInProof h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .matrixZeroApply (hL.finrankNonneg ..) fun xl ofRealMulVec => ?_
  have := H.2 Q hQ (submoduleInProof_270 (fun q : (Z × T × T) × Y => L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (submoduleInProof_267 (fun _ => (hL.epImpl _ _ _ _ _).mul (he _ _ _ _)) _)
    ((submoduleLeSum_2 _ _).trans ((hL.normIdentity_13 hn xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [submoduleEqSum, submoduleEqSum] at this
  rwa [submoduleEqSum_4, submoduleEqSum_4]
end DepSubmoduleSubgroupEquivDepData

end
end ArithmeticProofFramework.DyadicCycleBound
