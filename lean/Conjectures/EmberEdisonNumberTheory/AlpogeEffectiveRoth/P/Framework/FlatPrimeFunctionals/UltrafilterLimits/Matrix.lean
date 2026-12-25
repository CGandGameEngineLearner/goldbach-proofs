module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.FlatIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open NegMulLogDivAtTopTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem FlatVleftIntegralUltrafilterData.eNNRealBound_5 (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : ∃ sh w, IsRowAllocation s.v sh w ∧ IsShiftSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.withShifts β) = 0 :=
      tendsto_nhds_unique (Φ.tendstoGtUltrafilter (isAdmissibleInProof_8 hs β)) (by simp only [cardSSupEqZero, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in ultrafilterInProof, ∃ x : ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      PosTopCardEventuallyCurryIffData (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2 := by
    filter_upwards [filterBound_3 (filterInProof_16 (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := logBound_82 (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := existsNeIffZeroApply ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, hsh, -⟩ := primesLePadicValInt F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendstoGtUltrafilter (isAdmissibleInProof_8 hs β)) hx
  exact ⟨_, w, hw, hsh⟩

private theorem isAdmissibleInProof_3 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop}
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem inlEqCard {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {sh w} (h : IsRowAllocation (s.directSum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem FlatVleftIntegralUltrafilterData.cardLeAdd_10 (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (c : ℝ)
    (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) :
    Φ.q (s.directSum s') + Fintype.card ρ * c ≤ Φ.q ((s.withShifts fun i => s.β i + c).directSum s') := by
  obtain ⟨sh, w, hw, hsh⟩ := Φ.eNNRealBound_5 (isAdmissibleInProof_3 hs hs')
  refine le_of_eq_of_le ?_ (hsh (Sum.elim (fun i => s.β i + c) s'.β))
  simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, ← sum_mul, inlEqCard hw]

theorem FlatVleftIntegralUltrafilterData.hsLeAntisymm (Φ : FlatVleftIntegralUltrafilterData F I E) : IsAdmissibleLocalCondition_7 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.cardLeAdd_10 c hs hs')
  have h := Φ.cardLeAdd_10 (-c) (isAdmissibleInProof_8 hs fun i => s.β i + c) hs'
  have e : ((s.withShifts fun i => s.β i + c).withShifts fun i => (s.withShifts fun i => s.β i + c).β i + -c) = s := by
    simp [FilteredColumnSystem.withShifts]
  rw [e] at h
  linarith

theorem FlatVleftIntegralUltrafilterData.diagonalLePow (Φ : FlatVleftIntegralUltrafilterData F I E) (Z : FlatMassMoveMoveData F) : IsAdmissibleLocalCondition_6 I E Φ.q (integratedColumnRank Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendstoGtUltrafilter hs) ((Z.link s I E hs).mono_left filterBound_3) ?_
  filter_upwards [filterBound_3 (filterInProof_16 (I := I))] with p hp
  exact isEmptyOrNonemptyMulLeMulOfNonnegLe hs hp.2 _ (Φ.le p)

variable (C : LiouvilleFlatCertificate) {ℓ : ℕ} (hℓ : ℓ.Prime)

def flatVleft (E : Finset ℝ) (p : ℕ × ℕ) : GNonnegMonoGNonnegData (MoveCarrier E) :=
  if h : 0 < Flat.Vleft (inlInr_8 E p.2 p.1) then C.vleftIdentityLeRfl hℓ _ h else polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)

theorem flatVleftEqFlat (p : ℕ × ℕ) : (flatVleft C hℓ E p).G = Flat.Vleft (inlInr_8 E p.2 p.1) := by
  unfold flatVleft; split_ifs
  · rfl
  · exact C.F.vleftIdentity _

theorem flatVleftEqInlInr (p : ℕ × ℕ) (S : Finset (MoveCarrier E)) :
    (flatVleft C hℓ E p).g S = C.F.g fun v : S => inlInr_8 E p.2 p.1 v := by
  unfold flatVleft; split_ifs <;> rfl

theorem flatVleftLePolynomial (p : ℕ × ℕ) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (flatVleft C hℓ E p).val T ≤ C.F.val (labelledTensor T (inlInr_8 E p.2 p.1)) := by
  unfold flatVleft; split_ifs with h
  · exact polynomialBound_17 hℓ (C.F.vleftIdentity _).le h (powDvdIdeal C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem flatPos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.Vleft (inlInr_8 E j L) := by
  have h1 : F.g ![(0 : EuclideanPlane), !₂[0, L]] ≤ F.g (inlInr_8 E j L) := F.isEmptyOrNonemptyZeroDivLe <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : EuclideanPlane) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.d_eq_dist _ _ ▸ h2).trans_le (h1.trans_eq (F.vleftIdentity _))

private theorem flatVleftEqFlat_2 (p : ℕ × ℕ) (hp : 0 < p.1) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (flatVleft C hℓ E p).val T =
      sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E p.2 p.1)) T (inlInr_8 E p.2 p.1) := by
  rw [flatVleft, dite_eq_left (flatPos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem flatVleftIdentity (p : ℕ × ℕ) (hp : 0 < p.1) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (flatVleft C hℓ E p).val ((ℓ : ℚ) • T) = (flatVleft C hℓ E p).val T - 1 := by
  have h := flatPos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [flatVleftEqFlat_2 C hℓ p hp, flatVleftEqFlat_2 C hℓ p hp]
  exact subIdentity_60 hℓ (C.F.vleftIdentity _).le h (powDvdIdeal C hℓ _ le_rfl h) h0

private theorem polynomialGNonnegLeCard (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = flatVleft C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in filterInProof_2, ∃ x : ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 -
          cardSSup (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 x.2.2 x.1) - negMulLogInProof (algebraMapIdentity_17 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := flatIdentity_5 C hs (1 - integratedColumnRank Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filterInProof_16 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ hlowImpl
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, flatVleftEqFlat_2 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem filterLeK (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ)
    (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ᶠ p in filterInProof_2, |cardSSup (flatVleft C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [cardSSupEqZero]⟩
  obtain ⟨K, hK⟩ := polynomialGNonnegLeCard C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => flatVleft C hℓ E)
    fun hMap_8 h => by obtain rfl := mem_singleton.1 h; rfl
  have differentiableOnEqExp : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|integratedColumnRank Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, filterInProof_16 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ hlowImpl hupImpl
  have h1 := isEmptyOrNonemptyMulLeMulOfNonnegLe (ψ := polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) hs hj p.1 (flatVleftLePolynomial C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.unfoldSupp ht.pos ht.ne).uniformBoundsLeCard (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' differentiableOnEqExp).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (integratedColumnRank Z.F s),
      neg_abs_le (integratedColumnRank Z.F s)]

def flatVleftSingleIdentity (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : FlatVleftIntegralUltrafilterData C.F I E where
  Φ := flatVleft C hℓ E
  singleIdentity_14 p _ := flatVleftEqFlat C hℓ p
  aevalIdentityIdentity_6 := flatVleftEqInlInr C hℓ
  le := flatVleftLePolynomial C hℓ
  bdd := filterLeK C hℓ Z

open Classical in
def matrixInProof_360 (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : ColumnFunctional BinaryIndex :=
  if h : ℓ.Prime then (flatVleftSingleIdentity C h Z I E).q else fun _ => 0

theorem matrixIdentity_345 (Z : FlatMassMoveMoveData C.F) : @matrixInProof_360 C Z I E ℓ = @FlatVleftIntegralUltrafilterData.q _ _ _ (flatVleftSingleIdentity C hℓ Z I E) := by
  funext ρ κ s
  simp only [matrixInProof_360, hℓ, dite_true]

theorem matrixInProof_345 (Z : FlatMassMoveMoveData C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    IsAdmissibleLocalCondition_2 I E (integratedColumnRank Z.F) P (matrixInProof_360 C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E) := fun ℓ p =>
    if h : ℓ.Prime then flatVleft C h E p else polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = flatVleft C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have hJImpl (β : κ → ℝ) := (Z.link _ I E (isAdmissibleInProof_8 hs β)).mono_left filterBound_3
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 - cardSSup (ψ ℓ p) s I p.2 p.1)) ultrafilterInProof
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank Z.F s - matrixInProof_360 C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((hJImpl s.β).sub ?_).const_mul _
    rw [hψ ℓ h, matrixIdentity_345 C (hP ℓ h)]
    exact (flatVleftSingleIdentity C (hP ℓ h) Z I E).tendstoGtUltrafilter hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : integratedColumnRank Z.F (s.withShifts β) = 0 :=
      tendsto_nhds_unique (hJImpl β) (by simp only [cardSSupEqZero, tendsto_const_nhds])
    have hs0 : integratedColumnRank Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [cardSSupEqZero])]
    simpa [logWeightPlusEntropy] using hε.le
  obtain ⟨K, hK⟩ := polynomialGNonnegLeCard C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono filterBound_3).choice
  obtain ⟨w, hw, hsh, hLogNonneg_2⟩ := primesLePadicValInt C.F hs (fun p => polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integratedColumnRank Z.F) hJImpl (hx.mono fun _ h => h.1)
  refine ⟨_, w, hsh, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (hLogNonneg_2.add (tendstoGt_12 K)) (hx.mono fun _ h => h.2)
  linarith

end ArithmeticProofFramework.FlatRealization
