module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MulActionElimCondition

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def valuationBound_32 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then logInProof_26 T (.inr e) else 0

theorem logNonneg_9 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logInProof_26 T v := Real.log_natCast_nonneg _

private theorem valuationBoundNonneg (s : ℝ) : 0 ≤ valuationBound_32 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [logNonneg_9 T _, le_rfl]

private theorem antitoneValuationBound : Antitone (valuationBound_32 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, logNonneg_9 T _, le_rfl]

private theorem logLeValuationBound {s : ℝ} {e : E} (h : s ≤ ξ e) : logInProof_26 T (.inr e) ≤ valuationBound_32 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then logInProof_26 T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem valuationBoundBound_10 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) + (ξ e - m) * logInProof_26 T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, valuationBound_32 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (antitoneValuationBound (T := T) (ξ := ξ)).intervalIntegrable fun s hs => logLeValuationBound hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) antitoneValuationBound.intervalIntegrable
    antitoneValuationBound.intervalIntegrable]
  linarith

private theorem valuationBoundLeIoiLog (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) / 2 ≤ ioiLog T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), valuationBound_32 T ξ s = ∫ s in (0 : ℝ)..Y, valuationBound_32 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [valuationBound_32, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, valuationBound_32 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => valuationBoundNonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) antitoneValuationBound.intervalIntegrable
    antitoneValuationBound.intervalIntegrable] at h1
  have h3 : ioiLog T ξ = (∫ s in Set.Ioi (0 : ℝ), valuationBound_32 T ξ s) / 2 := rfl
  linarith

theorem vleftEqPow_2 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    Vleft ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [vleftEqDist_2]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem convexHullMembership {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  have e : (!₂[m, 0] : EuclideanPlane) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def setoidElimCondition (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (ElimCondition T)
  | .inl false => setoidInProof T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then setoidInProof T (.inr e) else ⊤

private theorem evalIdentityLeLog_2 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T ∅) ≤ logInProof_26 T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (ElimCondition T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := valueNonpos_9 G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := integralIdentityBound_2 G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := κ) (σ := setoidInProof T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have locInProof_2 := inrLe G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := setoidInProof_8 κ {.inl false} (setoidInProof T (.inl false)))
    (κ' := setoidElimCondition T ∅) (by rintro ((_ | _) | e) <;> simp [setoidInProof_8, κ, setoidElimCondition])
  have h1 : integralIdentity (inlInr_23 ξ L) ({.inl false} ∪ {.inl true}) ≤ Vleft ![0, !₂[0, L], !₂[0, 0]] :=
    integralIdentityLeVleft fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ integralIdentity (inlInr_23 ξ L) {.inl true} := vleftEqIntegralIdentity _ _ ▸ vleftNonneg _
  rw [vleftEqPow_2 hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← logEqSubmoduleCard] at tell
  nlinarith [logNonneg_9 T (.inl false)]

private theorem evalIdentityBound_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : inlInr_23 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hInrBound : setoidElimCondition T D u ≤ setoidInProof T (.inr e)) :
    polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T (insert e D)) ≤ polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logInProof_26 T (.inr e) := by
  have tell := integralIdentityBound_2 G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := setoidElimCondition T D) (σ := setoidInProof T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [setoidBound_5 h e, bot_le, hInrBound]) {.inr e}
  have locInProof_2 := inrLe G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := setoidInProof_8 (setoidElimCondition T D) {.inr e} (setoidInProof T (.inr e)))
    (κ' := setoidElimCondition T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [setoidInProof_8, setoidElimCondition]
      · simp [setoidInProof_8, setoidElimCondition]
      · by_cases he : e' = e <;> simp [setoidInProof_8, setoidElimCondition, he]
  have h1 : integralIdentity (inlInr_23 ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ Vleft ![0, !₂[0, L], !₂[ξ e, 0]] :=
    integralIdentityLeVleft fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ convexHullMembership h0 hm]
  have h2 : Vleft ![0, !₂[0, L], !₂[m, 0]] ≤ integralIdentity (inlInr_23 ξ L) {.inl false, .inl true, u} :=
    vleftLeIntegralIdentity fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [vleftEqPow_2 hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [vleftEqPow_2 hL, abs_of_nonneg h0] at h2
  rw [← logEqSubmoduleCard] at tell
  nlinarith [logNonneg_9 T (.inr e)]

theorem logBound_497 (h : EquivPermRangeChainData T ξ Y Γ ρ) (e : E) : logInProof_26 T (.inr e) ≤ logInProof_26 T (.inl false) := by
  rw [logEqSubmoduleCard, logEqSubmoduleCard]
  exact submoduleCardBound (setoidBound_5 h e)

private theorem mLeSetoid (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), inlInr_23 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ setoidElimCondition T D u ≤ setoidInProof T (.inr e)) ∧
      polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T D) ≤
        logInProof_26 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.valueNonneg_42,
      fun e _ => ⟨(h.range e).1, setoidBound_5 h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [evalIdentityLeLog_2 (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, hInrBound⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' heImpl => ?_, ?_⟩
    · have hee' := heImpl e (mem_insert_self ..)
      exact ⟨hee', by simpa [setoidElimCondition] using setoidBound_4 h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [evalIdentityBound_4 h G hL D e hu h0 hm hInrBound, valuationBoundBound_10 (T := T) hm,
        mul_le_mul_of_nonneg_left (logBound_497 h e) (sub_nonneg.2 hs)]

theorem polynomialLeLog_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤
      L * logInProof_26 T (.inl false) + ioiLog T ξ + logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := mLeSetoid h G hL.le univ
  have locInProof_2 := inrLe G (evalIdentity_2 T) (inlInr_23 ξ L) (κ := setoidElimCondition T univ) (κ' := setoidInProof T)
    (by rintro ((_ | _) | e) <;> simp [setoidElimCondition])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (powBoundInProof_105 hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (logNonneg_9 T (.inl false))
  have e : logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) = logInProof_26 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [polynomialEqEvalIdentity, e]
  linarith [valuationBoundLeIoiLog (T := T) (fun e => (h.range e).2) h0 hY]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
