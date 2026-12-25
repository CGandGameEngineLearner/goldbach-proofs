module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.MulLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.HiSumFilterNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem inlIdentity_17 (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : inlInProof_12 s I E j = fun v a => inlInProof_20 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem valueNeZero_125 [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) {j : ℕ} (hj : #I ≤ j) :
    tendstoGtElimDistinct s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := UniformDyadicSample.nonempty_of_isPushforward hj
  refine Function.ne_iff.2 ⟨inlLab s I E j r i ω, ?_⟩
  simp [inlLabIdentity, hi]

theorem integralInProof_8 (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : Integral (tendstoGtElimDistinct s I E j) := iocEqExp

theorem inlInrIdentity_3 {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ} (h : moveCarrier s I E j n τ ≠ 0) :
    ∑ i, inlInr_17 τ i = n ∧ ∑ r, inlInr_15 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := existsCMFieldProperties h
  exact ⟨ho.scalarColumnImage ▸ sumEqN i, ho.row ▸ sumEqN r⟩

private def dimCondition (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem valueNonneg_288 (E : Finset ℝ) : 0 ≤ dimCondition E := sum_nonneg fun _ _ => abs_nonneg _

private theorem eBound_2 {e : ℝ} (he : e ∈ E) : e ≤ dimCondition E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem flatBound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.Vleft (inlInr_8 E j L) ∧ Flat.Vleft (inlInr_8 E j L) ≤ L + K * derivMemW j := by
  refine ⟨Real.pi * dimCondition E, fun j L hL => ?_⟩
  have hd : dist (0 : EuclideanPlane) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (inlInr_8 E j L)).isBounded
  have hδ : 0 ≤ dimCondition E * derivMemW j := mul_nonneg (valueNonneg_288 E) (valuePos_10 j).le
  rw [vleftEqRange]
  refine ⟨hd.ge.trans (distBound_47 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := addBound_43 (K := Set.range (inlInr_8 E j L)) (Set.finite_range ![(0 : EuclideanPlane), !₂[0, L]]).isBounded hδ ?_
  · rwa [← vleftEqRange ![(0 : EuclideanPlane), !₂[0, L]], vleftEqDist, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [inlInr_8] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [inlInr_8] using hδ⟩
  · have he : 0 ≤ e * derivMemW j := mul_nonneg (hE e e.2).le (valuePos_10 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (eBound_2 e.2) (valuePos_10 j).le)⟩
    simp [inlInr_8, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section normLeEval
variable {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

private theorem subgroupEquivGt_2 (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (dimCondition E * derivMemW j)
      (subgroupEquiv_14 (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := cMFieldProperties_9 hn h
  exact subgroupEquivGt (fun c => (hs.1 c).2.1.mono) (valueNonneg_288 E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, eBound_2 he⟩) h

private theorem logBound_413 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) : logInProof_26 (moveCarrier s I E j n τ) (.inl false) ≤
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (logBound_179 hn h).trans (add_le_add_left (mulLeLog_5 h) _)

private def logCard_14 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  dimCondition E ^ 2 * (2 * (Real.log (Fintype.card (MatrixAckData I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem logCardNonneg : 0 ≤ logCard_14 ρ κ I E := by
  unfold logCard_14
  positivity

private theorem logLeLogCard (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (b : Bool) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl b) * (dimCondition E * derivMemW j) ^ 2 ≤ logCard_14 ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : logInProof_26 (moveCarrier s I E j n τ) (.inl b) ≤
      n * (submoduleRatFunc I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [logBound_179 hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [logBound_189 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (submoduleRatFunc I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * derivMemW j ^ 2 ≤
      2 * (Real.log (Fintype.card (MatrixAckData I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [powLeLog_6 I j, mul_le_mul_of_nonneg_left (powBoundInProof_307 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (dimCondition E)))
  rw [logCard_14]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (dimCondition E * derivMemW j))]

private theorem ioiLogLeInlInr (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) ≤
      ∑ c, inlInr_17 τ c * ioiLogUniv (s.x c) I j + dimCondition E * Real.log (Fintype.card κ) * n :=
  mulLeLog_4 (fun c => (hs.1 c).2.1) (valueNonneg_288 E) (fun _ => eBound_2) hn h

private theorem logDistinct_3 (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
    n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j - D ≤ f →
    SecNilIsNilpotentSecData (moveCarrier s I E j n τ) (inlInr_8 E j L) (f - 1)
      (logInProof_26 (moveCarrier s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have hMc : 0 ≤ dimCondition E * c := mul_nonneg (valueNonneg_288 E) hc
  have hq := logCardNonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (dimCondition E * c + c + logCard_14 ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have intermediateFieldAdjoin_53 := (subgroupEquivGt_2 hs hn h).maximalIdealIdentity (D := D + dimCondition E * c * n + 1) hL (by positivity) (by positivity)
    (logBound_413 hn h) (logLeLogCard hn h)
  rw [← inlInrIdentity_4] at intermediateFieldAdjoin_53
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (logBound_189 hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (vleftNonneg k)) _)
    (intermediateFieldAdjoin_53 G (by linarith [ioiLogLeInlInr hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg hMc hc) hq)]

end normLeEval

theorem polynomialDistinct {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 →
    G.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) ≤
      n * L * (submoduleRatFunc I j + ∑ r, Real.negMulLog (inlInr_15 τ r / n)) +
        ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + dimCondition E * Real.log (Fintype.card κ) + logCard_14 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [inlInrIdentity_4]
  linarith [(subgroupEquivGt_2 hs hn h).polynomialLeInl G hL, logBound_413 hn h, ioiLogLeInlInr hs hn h,
    logLeLogCard hn h false, mul_le_mul_of_nonneg_left (logLeNegMulLog hn h) (zero_le_one.trans hL)]

open Classical in
private theorem logLeAdd_23 (C : LiouvilleFlatCertificate) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.Vleft y) (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - 1) (logInProof_26 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft y) T y) ≤ h + j :=
  logLeAdd_5 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy intermediateFieldAdjoin_53 (fun a => hh a _ (by simp)) S hS

theorem inlInrIdentity_2 (C : LiouvilleFlatCertificate) {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
      n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j - D ≤
        C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = inlInr_15 τ r) ∧
        (∀ i, ∑ r, π r i = inlInr_17 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) -
          sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) (moveCarrier s I E j n τ) (inlInr_8 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (inlInr_15 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, intermediateFieldAdjoin_53⟩ := logDistinct_3 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, mulLeAdd⟩ := inlLeExp_2 hn h
  have hν (a : ρ) : ∑ c, valuationLtOne_7 r i a c = inlInr_15 τ a := (sumIdentity_81 r i a).trans (congrFun ho.row a)
  refine ⟨valuationLtOne_7 r i, fun a c h0 => bDistinct.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sumIdentity_82 r i c).trans (congrFun ho.scalarColumnImage c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := cMFieldProperties_9 hn h
  obtain ⟨_, hV⟩ := flatBound (hs.1 c).2.2.1
  have hL0Impl : 0 < L := by linarith
  have hA := logLeAdd_23 C integralInProof_14 h (by positivity) (hL0Impl.trans_le (hV j L hL0Impl.le).1)
    (intermediateFieldAdjoin_53 j n L D _ τ hL hn hD h hf) mulLeAdd S hS
  have differentiableOnEqExp : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have hrestImpl : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [logNegMulLog_2, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end ArithmeticProofFramework.FlatRealization
