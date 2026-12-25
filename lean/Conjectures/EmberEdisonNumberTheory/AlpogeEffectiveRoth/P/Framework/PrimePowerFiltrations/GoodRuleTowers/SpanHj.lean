module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Span

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPositionImpl (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPositionImpl T E ((T l).G j E) (digitFiltration D n (indicatorBaseLow η l j) E)
  | sumMemSubmodule_2 : GeneralPositionImpl T E (spanRangeIndicatorBase_2 D n η Λ E) (spanRangeIndicatorBase_2 D n η Λ E)
  | top : GeneralPositionImpl T E (entropyFiltration W E) (entropyFiltration W E)
def coneImpl (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (GeneralPositionImpl T E) x y}
structure ParDisjointSpanSpanData (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, IsAdmissibleWindow p η l
  disjointSpan : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l'

variable (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n))
theorem submoduleMatrix_51 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ coneImpl T E := ⟨_, .gen (.supportMemIdeal l hj)⟩
theorem coneInProof_10 : entropyFiltration W E ∈ coneImpl T E := ⟨_, .gen .top⟩
theorem spanGtAdd (a : Λ × Fin n → ℝ≥0) : Span (GeneralPositionImpl T E) (spanUniv_10 T a E)
    (boxSum Finset.univ fun q => a q • digitFiltration D n (indicatorBaseLow η q.1 (q.2 + 1)) E) :=
  Span.spanInProof fun q _ => .smul _ (.gen (.supportMemIdeal q.1 q.2.2))
theorem addMemIcc (a : Λ × Fin n → ℝ≥0) : spanUniv_10 T a E ∈ coneImpl T E := ⟨_, spanGtAdd T E a⟩

variable [W.IsDense] {E} (hE : IsUniformLocal E)
include hE
omit T in
theorem submoduleMatrixGt_2 : IsFixedByStabilizer E (spanRangeIndicatorBase_2 D n η Λ E) := (spanRange_5 fun _ => indicatorBase_3).eqv.aevalEqU hE
theorem GeneralPositionImpl.aevalEqU {T : ∀ l : Λ, SubReadSurjReadData D n η l} {x y : W.M.F} (h : GeneralPositionImpl T E x y) : IsFixedByStabilizer E x := by
  cases h with
  | supportMemIdeal l hj => exact ((T l).eqvReflSubmoduleMatrix _ hj).eqv.aevalEqU hE
  | sumMemSubmodule_2 => exact submoduleMatrixGt_2 hE
  | top => exact submoduleMatrix_3 hE.1

theorem matrixNonneg_4 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : IsFixedByStabilizer E u) : 0 ≤ conePairing ((T l).G j E) u :=
  matrixNonneg ((T l).eqvReflSubmoduleMatrix j hj) ((T l).diffHj j j le_rfl hj) hE (hu.impMono hE.1)
theorem mulLeMatrix_12 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * windowMass η ≤ conePairing ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := powLeMatrix (ϱ := 1) ((T l).eqvReflSubmoduleMatrix j hn) (by simpa using (T l).lamGt_2 j hn) hE.1 (f := id) hE
    (((T l).eqvReflSubmoduleMatrix j' hj').eqv.aevalEqU hE) (iffHEIndepIff.1 (valuationIffComap.1 ((T l).diffHj j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).matrixEqMul_2 j hn E hE).2] at this

variable {T} (h : ParDisjointSpanSpanData p η Λ)
include h
private theorem matrixBound_37 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPositionImpl T E x y) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) y ≤ conePairing ((T l).G j E) x := by
  have fix := hx.aevalEqU hE
  cases hx with
  | sumMemSubmodule_2 => exact (matrixEqZero_25 hE l.2 hj).trans_le (matrixNonneg_4 T hE l hj fix)
  | top => rw [matrixEqMul_9 hE (h.par l l.2) hj, matrixIdentity, ((T l).matrixEqMul_2 j hj E hE).1]
  | @supportMemIdeal l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with hjj | hjj
      · exact (matrixEqMul_23 hE (h.par l l.2) hjj hj').trans_le (mulLeMatrix_12 T hE l hjj hj')
      · rw [matrixIdentity, matrixIdentity ((T l).G j E)]
        exact (matrixEqMul_23 hE (h.par l l.2) hjj hj).trans_le (mulLeMatrix_12 T hE l hjj hj)
    · exact (matrixEqMin_3 hE h.disjointSpan l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (matrixNonneg_4 T hE l hj fix)

private theorem matrixBound_42 {x y x' y' : W.M.F} (hx : GeneralPositionImpl T E x y) (hx' : GeneralPositionImpl T E x' y') : conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | supportMemIdeal l hj => exact matrixBound_37 hE h l hj hx'
  | sumMemSubmodule_2 =>
    cases hx' with
    | supportMemIdeal l hj => rw [matrixIdentity, matrixIdentity (spanRangeIndicatorBase_2 D n η Λ E)]; exact matrixBound_37 hE h l hj .sumMemSubmodule_2
    | sumMemSubmodule_2 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | supportMemIdeal l hj => rw [matrixIdentity, matrixIdentity (entropyFiltration W E)]; exact matrixBound_37 hE h l hj .top
    | sumMemSubmodule_2 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim : ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (spanRange_7 D E) (GeneralPositionImpl T E) ∧
    ∀ u : W.M.F, IsRenamingInvariant u → L2Filtration.PairingsCancelOnSteps (truncEntropySum W n E) hyInProof_2 u ∧ conePairing (truncEntropySum W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨topInProof, xiImpl, hIsIntegralEqIsIntegralAlgHomIff_2, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨spanRange_15 W n B E, ⟨topInProof, spanRange_9 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => matrixBound_42 hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact comapBound γ hγ
  · cases hx with
    | supportMemIdeal l hj => exact ⟨_, lowInProof_2 l _, rfl⟩
    | sumMemSubmodule_2 => exact ⟨_, fun _ => indicatorBase_3, rfl⟩
    | top => exact ⟨_, fun _ => constIndicatorBase, (spanRangeIdentity_2 hE).symm⟩
  · cases hx with
    | supportMemIdeal l hj => exact (T l).matrixGt_6 _ hj E hE
    | sumMemSubmodule_2 => exact IsAsymptotic.reflImpl _ _
    | top => exact IsAsymptotic.reflImpl _ _
  · have := matrixIdentity_97 topInProof ⟨xiImpl.1, xiImpl.2.monoSubsetUnionLeft hE.1⟩ ⟨hIsIntegralEqIsIntegralAlgHomIff_2.1, hIsIntegralEqIsIntegralAlgHomIff_2.2.monoSubsetUnionLeft⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem coneInProof_14 : SmulBoxMatrixInfixlData (coneImpl T E) :=
  let ⟨_, G, _⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  G.spanInProof_5

theorem matrixConditionSubmoduleMatrix {x : W.M.F} (hx : x ∈ coneImpl T E) : IsPolarToInvariants x ∧ IsFixedByStabilizer E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  refine ⟨?_, hx.isIntegralGtPow_2 (submoduleMatrixIsClosed E).1 fun _ _ hS => hS.aevalEqU hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.submoduleSystemMembership hx
  simpa using (G.genRefl hx).topInProof_2 G.topInProof (G.comapBound _ (G.submoduleSystemMembership hx)) ((spanRange_5 hγ).isCentered E hE) inv 0

variable (T)
theorem matrixEqMin_4 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    conePairing ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * windowMass η else 0 := by
  obtain ⟨_, G, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  rw [G.leAntisymmComapBoundEq (.gen (.supportMemIdeal l hj)) (.gen (.supportMemIdeal l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hjj | hjj
    · rw [matrixEqMul_23 hE (h.par l l.2) hjj hj', min_eq_left hjj]
    · rw [matrixIdentity, matrixEqMul_23 hE (h.par l l.2) hjj hj, min_eq_right hjj]
  · exact matrixEqMin_3 hE h.disjointSpan l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem spanIdentity_56 : boxSum Finset.univ (fun l => (T l).G n E) ⊞₂ spanRangeIndicatorBase_2 D n η Λ E = entropyFiltration W E := by
  obtain ⟨_, G, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  refine G.xIdentity_23 ?_ (.gen .top)
  rw [← spanIdentity_53 (D := D) hE h.disjointSpan]
  exact .box (Span.spanInProof fun l _ => .gen (.supportMemIdeal l le_rfl)) (.gen .sumMemSubmodule_2)

theorem matrixGtIndicatorBase_2 (a : Λ × Fin n → ℝ≥0) : IsAsymptotic (truncEntropySum W n E) (spanUniv_10 T a E)
    (digitFiltration D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowIndicator η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  have := G.genRefl (spanGtAdd T E a)
  simp only [← spanRangeIdentity_10 hE (lowInProof_2 _ _)] at this
  rw [spanEqSpanRange hE _ (γ := fun q : Λ × Fin n => a q • indicatorBaseLow η q.1 (q.2 + 1)) fun q i =>
    (lowInProof_2 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, indicatorBaseLow, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem wittVectorMemAdd (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ coneImpl T E :=
  (coneInProof_14 T hE h).smul _ _ (submoduleMatrix_51 T E q.1 q.2.2)
theorem addIdentity_7 (a b : Λ × Fin n → ℝ≥0) : spanUniv_10 T (a + b) E = spanUniv_10 T a E ⊞₂ spanUniv_10 T b E := by
  rw [spanUniv_10, spanUniv_10, spanUniv_10,
    ← (coneInProof_14 T hE h).spanIdentity_5 (fun q _ => wittVectorMemAdd T hE h a q) fun q _ => wittVectorMemAdd T hE h b q]
  exact spanIdentity fun q _ => (addIdentity_5 _ _ _).symm
theorem finsuppIdentity_3 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    spanUniv_10 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (coneInProof_14 T hE h).spanIdentity_9 (Finset.mem_univ q) (wittVectorMemAdd T hE h a q) fun q' _ e => by
    rw [ha q' e, RadialMetricAction.valueEqZero_3]
theorem matrixIdentity_95 {z : W.M.F} (hz : z ∈ coneImpl T E) (a : Λ × Fin n → ℝ≥0) :
    conePairing z (spanUniv_10 T a E) = ∑ l, ∑ j, a (l, j) * conePairing z ((T l).G (j + 1) E) := by
  rw [spanUniv_10, (coneInProof_14 T hE h).matrixBound_2 hz fun q _ => wittVectorMemAdd T hE h a q, Fintype.sum_prod_type]
  simp only [matrixIdentity_2]
theorem matrixEqMin_6 (a b : Λ × Fin n → ℝ≥0) : conePairing (spanUniv_10 T a E) (spanUniv_10 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η := by
  rw [matrixIdentity, matrixIdentity_95 T hE h (addMemIcc T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matrixIdentity, matrixIdentity_95 T hE h (submoduleMatrix_51 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [matrixEqMin_4 T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [matrixEqMin_4 T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem matrixEqSum_4 (a : Λ × Fin n → ℝ≥0) :
    conePairing (spanUniv_10 T a E) (entropyFiltration W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * windowMass η := by
  rw [matrixIdentity, matrixIdentity_95 T hE h (coneInProof_10 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).matrixEqMul_2 _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem eqvSpanIdentity (a : Λ × Fin n → ℝ≥0) : IsCenteredEquivariant (spanUniv_10 T a) where
  eqv g E hE := by
    rw [spanUniv_10, spanIdentity_2]
    exact spanIdentity fun q _ => by rw [smul_comm, ((T q.1).eqvReflSubmoduleMatrix _ q.2.2).eqv g E hE]
  isCentered E hE := (matrixConditionSubmoduleMatrix hE h (addMemIcc T E a)).1

omit [W.IsDense] hE h
theorem combEqZero (E : MixedSampleSpace → ZMod (p ^ n)) : spanUniv_10 T 0 E = 0 := spanEqZero_3 fun _ _ => RadialMetricAction.valueEqZero_3 _
theorem spanIdentityEq (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) : spanUniv_10 T (t • a) E = t • spanUniv_10 T a E := by
  rw [spanUniv_10, spanUniv_10, spanIdentity_3]
  exact spanIdentity fun q _ => mul_smul _ _ _
theorem mulIdentity_97 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    spanUniv_10 T a (fun ω => β * E ω) = spanUniv_10 T a E :=
  spanIdentity fun q _ => by rw [(T q.1).mulIdentity_30 _ q.2.2 β E hE]
theorem spanIdentityEqOrNeEq (a : Λ × Fin n → ℝ≥0) {E E' : MixedSampleSpace → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    spanUniv_10 T a E = spanUniv_10 T a E' :=
  spanIdentity fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
    · rw [(T q.1).zMod_24 _ q.2.2 E E' (e q.1 q.2 h0)]

end ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
