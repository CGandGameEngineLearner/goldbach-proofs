import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.CubeDecoupleSome
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.MultiTimeLimit
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Result
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Finish
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Result
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylPath
import Conjectures.EdgePublic.FerroPressureDifferentiability.FieldSlope

noncomputable section
namespace FCCC.Asm

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock
open FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.CB7 FCCC.MB FCCC.MT FCCC.CD
open scoped Classical Topology

-- ============================================================================
-- Section 1: Exact bridge between `av'` at `(β, 0)` and `FTOD.av`, plus shifts
-- ============================================================================

lemma raw'_one_pos {l : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < raw' l a b (fun _ => 1) :=
  raw'_one_pos_cd ha.le b

lemma av'_eq_zero_of_bound {l : ℕ} {a : ℝ} (_ha : 0 < a) (b : ℝ) {G : W' l → ℝ}
    (hG : ∀ w, G w = 0) : av' l a b G = 0 := by
  have h0 : G = fun _ => 0 := funext hG
  rw [h0]
  dsimp [av', raw']
  simp

private lemma perm_conj_pow {α : Type*} (ρ p : Equiv.Perm α) (k : ℕ) :
    (ρ⁻¹ * p * ρ) ^ k = ρ⁻¹ * p ^ k * ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext y
    simp [Equiv.Perm.mul_apply]

private lemma minimalPeriod_perm_conj {α : Type*} (ρ p : Equiv.Perm α) (y : α) :
    Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y = Function.minimalPeriod (⇑p) (ρ y) := by
  have hiff (k : ℕ) : Function.IsPeriodicPt (⇑(ρ⁻¹ * p * ρ)) k y ↔
      Function.IsPeriodicPt (⇑p) k (ρ y) := by
    change ((ρ⁻¹ * p * ρ) ^ k) y = y ↔ (p ^ k) (ρ y) = ρ y
    rw [perm_conj_pow]
    simp only [Equiv.Perm.mul_apply]
    constructor
    · intro h; have := congrArg ρ h; simpa using this
    · intro h; have := congrArg (⇑ρ⁻¹) h; simpa using this
  have hle1 : Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y ≤ Function.minimalPeriod (⇑p) (ρ y) := by
    by_cases hp : Function.minimalPeriod (⇑p) (ρ y) = 0
    · by_contra hgt
      have hpos : 0 < Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y := Nat.pos_of_ne_zero (by omega)
      have hpt : Function.IsPeriodicPt (⇑p) (Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y) (ρ y) :=
        (hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)
      have := Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨_, hpos, hpt⟩
      omega
    · exact Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hp)
        ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _))
  have hle2 : Function.minimalPeriod (⇑p) (ρ y) ≤ Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y := by
    by_cases hq : Function.minimalPeriod (⇑(ρ⁻¹ * p * ρ)) y = 0
    · by_contra hgt
      have hpos : 0 < Function.minimalPeriod (⇑p) (ρ y) := Nat.pos_of_ne_zero (by omega)
      have hpt : Function.IsPeriodicPt (⇑(ρ⁻¹ * p * ρ)) (Function.minimalPeriod (⇑p) (ρ y)) y :=
        (hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)
      have := Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨_, hpos, hpt⟩
      omega
    · exact Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hq)
        ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _))
  exact le_antisymm hle1 hle2

private lemma raw'_one_eq_part (l : ℕ) {β : ℝ} (hβ : 0 < β) :
    raw' l β 0 (fun _ => 1) = FTOD.part l β 0 := by
  have h1 := raw'_slices_eq_net l 1 zero_lt_one hβ.le 0 (fun _ => 1)
  rw [h1]
  let eIdx : FTOD.FixedClock.T 0 ≃ Fin 1 := finCongr rfl
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => W l) eIdx.symm) _ _ fun q => ?_).trans
    (by simpa only [FTOD.part, FTOD.total] using FTOD.FLC.sum_law (D := 0) (l := l) β (FTOD.weight 0))
  have hdt : β / (2 * ((1 : ℕ) : ℝ)) = FTOD.FLC.dt β 0 := by dsimp [FTOD.FLC.dt]; ring
  have hlaw : (∏ j : Fin 1, ker l (β / (2 * ((1 : ℕ) : ℝ))) (q j)) =
      FTOD.FLC.law β (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    rw [hdt]; dsimp [FTOD.FLC.law]; rw [← eIdx.prod_comp]
    refine Finset.prod_congr rfl fun i _ => by simp [Equiv.piCongrLeft_apply_eq_cast]
  have hnet : FTOD.Clock.joined (fun j => (q j).1) =
      FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    dsimp [FTOD.FixedClock.net, FTOD.Clock.joined]
    congr 1
  rw [hlaw, hnet, mul_one]

private lemma raw'_perm_eq_total (l : ℕ) {β : ℝ} (hβ : 0 < β) (f : Equiv.Perm (X' l) → ℝ) :
    raw' l β 0 (fun w => f (perm' w)) = FTOD.total l β (fun σ => FTOD.weight 0 σ * f σ) := by
  have hae : raw' l β 0 (fun w => f (perm' w)) =
      raw' l β 0 (fun w => f (sliceW 1 w 0).1) := by
    dsimp [raw']; refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    have hnull : (volume : Measure (Fin n → ℝ)) {t | ∃ i : Fin n, t i = 1} = 0 := by
      have : {t : Fin n → ℝ | ∃ i : Fin n, t i = 1} = ⋃ i : Fin n, {t | t i = 1} := by ext; simp
      rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i 1
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem => ?_
    have hwin : winW 0 1 (clock' e t) = clock' e t := by
      funext a; ext u; simp only [winW, Finset.mem_filter, and_iff_left_iff_imp]
      intro hu
      simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact ⟨hmem.1 i, lt_of_le_of_ne (hmem.2 i) fun h => ht ⟨i, h⟩⟩
    have hsl : (sliceW 1 (clock' e t) 0).1 = perm' (clock' e t) := by
      change (toW (winW ((0 : ℝ) / (1 : ℝ)) (((0 + 1 : ℕ) : ℝ) / (1 : ℝ)) (clock' e t))).1 = _
      norm_num; rw [hwin]; rfl
    rw [hsl]
  rw [hae, raw'_slices_eq_net l 1 zero_lt_one hβ.le 0 (fun q => f (q 0).1)]
  let eIdx : FTOD.FixedClock.T 0 ≃ Fin 1 := finCongr rfl
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => W l) eIdx.symm) _ _ fun q => ?_).trans
    (FTOD.FLC.sum_law (D := 0) (l := l) β (fun σ => FTOD.weight 0 σ * f σ))
  have hdt : β / (2 * ((1 : ℕ) : ℝ)) = FTOD.FLC.dt β 0 := by dsimp [FTOD.FLC.dt]; ring
  have hlaw : (∏ j : Fin 1, ker l (β / (2 * ((1 : ℕ) : ℝ))) (q j)) =
      FTOD.FLC.law β (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    rw [hdt]; dsimp [FTOD.FLC.law]; rw [← eIdx.prod_comp]
    refine Finset.prod_congr rfl fun i _ => by simp [Equiv.piCongrLeft_apply_eq_cast]
  have hnet : FTOD.Clock.joined (fun j => (q j).1) =
      FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    dsimp [FTOD.FixedClock.net, FTOD.Clock.joined]
    congr 1
  have hq0 : q (Fin.rev 0) = q 0 := by congr 1
  have hnet0 : FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) = (q 0).1 := by
    rw [← hnet]; simp [FTOD.Clock.joined, List.finRange_succ]
  dsimp only
  rw [hlaw, hnet, hq0, hnet0]; ring

private lemma av'_perm_eq_av (l : ℕ) {β : ℝ} (hβ : 0 < β) (f : Equiv.Perm (X' l) → ℝ) :
    av' l β 0 (fun w => f (perm' w)) = FTOD.av l β f := by
  dsimp [av', FTOD.av]; rw [raw'_perm_eq_total l hβ f, raw'_one_eq_part l hβ]

private lemma long_iff_alive {l : ℕ} (w : W' l) (x : X' l) (k : ℕ) :
    k < len' w x ↔ FTOD.Alive (perm' w) x k := by
  rw [len'_eq_period]
  constructor
  · intro hlt j hj1 hj2 heq'
    have := Function.IsPeriodicPt.minimalPeriod_le (f := perm' w) (x := x) hj1 heq'
    omega
  · intro hal; by_contra hle; push Not at hle
    exact hal (Function.minimalPeriod (perm' w) x) (FTOD.per_pos (perm' w) x) hle
      (Function.isPeriodicPt_minimalPeriod (perm' w) x)

private lemma av'_long_eq_longProb (l : ℕ) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    av' l β 0 (fun w => if k < len' w 0 then (1 : ℝ) else 0) = FTOD.longProb l β k := by
  have heq : (fun w : W' l => if k < len' w 0 then (1 : ℝ) else 0) =
      fun w => if FTOD.Alive (perm' w) 0 k then (1 : ℝ) else 0 :=
    funext fun w => if_congr (long_iff_alive w 0 k) rfl rfl
  rw [heq, av'_perm_eq_av l hβ (fun σ => if FTOD.Alive σ 0 k then (1 : ℝ) else 0)]; rfl

private lemma perm'_shift_of_inj {l n : ℕ} (x : X' l) (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) :
    let ρ : Equiv.Perm (X' l) := Equiv.addRight x
    let s : E' l ≃ E' l := ρ.prodCongr (Equiv.refl _)
    perm' (fun e' => clock' e t (s e')) = ρ⁻¹ * perm' (clock' e t) * ρ := by
  intro ρ s
  let reps : List (Fin n) := (List.finRange n).mergeSort fun i j => decide (t i ≤ t j)
  have hrep_pw : (reps.map fun i => (e i, t i)).Pairwise fun a b => a.2 < b.2 := by
    have hp := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t i ≤ t j))
      (by intro (a : Fin n) b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro (a : Fin n) b; simpa [decide_eq_true_eq] using le_total (t a) (t b)) (List.finRange n)
    have hnd : reps.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)
    rw [List.pairwise_map]; refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hle : t reps[i] ≤ t reps[j] := by simpa using List.pairwise_iff_getElem.mp hp i j hi hj hij
    have hne : t reps[i] ≠ t reps[j] := fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp (hinj h))
    exact lt_of_le_of_ne hle hne
  have hrep_pw' : (reps.map fun i => (s.symm (e i), t i)).Pairwise fun a b => a.2 < b.2 := by
    rw [List.pairwise_map] at hrep_pw ⊢; exact hrep_pw
  have hmem : ∀ z : E' l × ℝ, z ∈ reps.map (fun i => (e i, t i)) ↔ z.2 ∈ clock' e t z.1 := by
    intro z; simp only [List.mem_map, reps, (List.mergeSort_perm _ _).mem_iff, List.mem_finRange, true_and,
      clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl, rfl⟩
    · rintro ⟨i, he, ht⟩; exact ⟨i, Prod.ext he ht⟩
  have hmem' : ∀ z : E' l × ℝ, z ∈ reps.map (fun i => (s.symm (e i), t i)) ↔ z.2 ∈ clock' e t (s z.1) := by
    intro z; simp only [List.mem_map, reps, (List.mergeSort_perm _ _).mem_iff, List.mem_finRange, true_and,
      clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp, rfl⟩
    · rintro ⟨i, he, ht⟩; exact ⟨i, Prod.ext (by rw [he]; simp) ht⟩
  rw [perm'_eq_of_strict_list _ _ hrep_pw hmem, perm'_eq_of_strict_list _ _ hrep_pw' hmem']
  have hfold (L : List (Fin n)) (p : Equiv.Perm (X' l)) :
      (L.map fun i => (s.symm (e i), t i)).foldl (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) (ρ⁻¹ * p * ρ) =
      ρ⁻¹ * ((L.map fun i => (e i, t i)).foldl (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) p) * ρ := by
    induction L generalizing p with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.foldl_cons]
      have htip : tip' (s.symm (e i)) = ρ⁻¹ (tip' (e i)) := by
        have hinv : ∀ y : X' l, ρ⁻¹ y = y - x := fun y => ρ.injective (by simp [ρ])
        have h1 : (s.symm (e i)).1 = (e i).1 - x := hinv (e i).1
        have h2 : (s.symm (e i)).2 = (e i).2 := rfl
        rw [hinv (tip' (e i))]
        funext d
        dsimp [tip']
        rw [h1, h2]
        change (e i).1 d - x d + (if d = (e i).2 then 1 else 0) =
          (e i).1 d + (if d = (e i).2 then 1 else 0) - x d
        ring
      have hsw : Equiv.swap (s.symm (e i)).1 (tip' (s.symm (e i))) = ρ⁻¹ * Equiv.swap (e i).1 (tip' (e i)) * ρ := by
        rw [htip]; change Equiv.swap (ρ⁻¹ (e i).1) (ρ⁻¹ (tip' (e i))) = _
        ext y
        by_cases h1 : ρ y = (e i).1
        · have hy : y = ρ⁻¹ (e i).1 := by rw [← h1]; simp
          rw [hy, Equiv.swap_apply_left]; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        · by_cases h2 : ρ y = tip' (e i)
          · have hy : y = ρ⁻¹ (tip' (e i)) := by rw [← h2]; simp
            rw [hy, Equiv.swap_apply_right]; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          · have h1' : y ≠ ρ⁻¹ (e i).1 := fun h => h1 (by rw [h]; simp)
            have h2' : y ≠ ρ⁻¹ (tip' (e i)) := fun h => h2 (by rw [h]; simp)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hstep : (ρ⁻¹ * p * ρ).trans (Equiv.swap (s.symm (e i)).1 (tip' (s.symm (e i)))) =
          ρ⁻¹ * (p.trans (Equiv.swap (e i).1 (tip' (e i)))) * ρ := by
        rw [hsw]; ext y; simp [Equiv.trans_apply, Equiv.Perm.mul_apply]
      rw [hstep]; exact ih _
  simpa using hfold reps 1

private lemma volume_no_tie_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {t | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 := by
  have hEq : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by ext; simp
  rw [hEq]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => volume_diag_zero hij

private lemma weight_perm_conj {l : ℕ} (b : ℝ) (ρ p0 : Equiv.Perm (X' l)) :
    FTOD.weight b p0 = FTOD.weight b (ρ⁻¹ * p0 * ρ) := by
  dsimp [FTOD.weight]
  refine (Fintype.prod_equiv ρ _ _ fun y => ?_).symm
  have hper : Function.minimalPeriod (⇑(ρ⁻¹ * p0 * ρ)) y =
      Function.minimalPeriod (⇑p0) (ρ y) :=
    minimalPeriod_perm_conj ρ p0 y
  have hfn : (⇑(ρ.symm) ∘ ⇑p0) ∘ ⇑ρ = ⇑(ρ⁻¹ * p0 * ρ) := funext fun _ => rfl
  change (2 * Real.cosh (b * (Function.minimalPeriod ((⇑(ρ.symm) ∘ ⇑p0) ∘ ⇑ρ) y : ℝ) / 2)) ^
      ((1 : ℝ) / (Function.minimalPeriod ((⇑(ρ.symm) ∘ ⇑p0) ∘ ⇑ρ) y : ℝ)) =
    (2 * Real.cosh (b * (Function.minimalPeriod (⇑p0) (ρ y) : ℝ) / 2)) ^
      ((1 : ℝ) / (Function.minimalPeriod (⇑p0) (ρ y) : ℝ))
  rw [hfn, hper]

private lemma shift_term_pt {l n : ℕ} (b : ℝ) (x : X' l) (G : W' l → ℝ)
    (e : Fin n → E' l) (t : Fin n → ℝ) (hinj : Function.Injective t) :
    let s : E' l ≃ E' l := (Equiv.addRight x).prodCongr (Equiv.refl _)
    wt' b (clock' (fun i => s (e i)) t) * G (fun e' => clock' (fun i => s (e i)) t (e'.1 + x, e'.2)) =
      wt' b (clock' e t) * G (clock' e t) := by
  intro s
  have hse : ∀ e' : E' l, (e'.1 + x, e'.2) = s e' := fun _ => Prod.ext rfl rfl
  have hclk : (fun e' => clock' (fun i => s (e i)) t (s e')) = clock' e t := by
    funext e'; dsimp [clock']
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s.injective.eq_iff]
  have hclk' : (fun e' => clock' (fun i => s (e i)) t (e'.1 + x, e'.2)) = clock' e t :=
    (funext fun e' => congrArg (clock' (fun i => s (e i)) t) (hse e')).trans hclk
  have hperm : perm' (fun e' => clock' (fun i => s (e i)) t (s e')) =
      (Equiv.addRight x)⁻¹ * perm' (clock' (fun i => s (e i)) t) * Equiv.addRight x :=
    perm'_shift_of_inj x (fun i => s (e i)) t hinj
  have hwt : wt' b (clock' (fun i => s (e i)) t) = wt' b (clock' e t) := by
    rw [wt'_eq_weight, wt'_eq_weight, congrArg perm' hclk.symm, hperm]
    exact weight_perm_conj b (Equiv.addRight x) (perm' (clock' (fun i => s (e i)) t))
  exact congrArg₂ (· * ·) hwt (congrArg G hclk')

private lemma raw'_shift {l : ℕ} (a b : ℝ) (x : X' l) (G : W' l → ℝ) :
    raw' l a b (fun w => G (fun e => w (e.1 + x, e.2))) = raw' l a b G := by
  let s : E' l ≃ E' l := (Equiv.addRight x).prodCongr (Equiv.refl _)
  dsimp [raw']
  refine tsum_congr fun n => congrArg ((a / 2) ^ n / (n.factorial : ℝ) * ·) ?_
  let eσ : (Fin n → E' l) ≃ (Fin n → E' l) := Equiv.piCongrRight fun _ => s
  refine (Fintype.sum_equiv eσ _ _ fun e => ?_).symm
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (volume_no_tie_zero n)) fun t ht _ => ?_
  have hinj : Function.Injective t := fun i j h => by by_contra hne; exact ht ⟨i, j, hne, h⟩
  exact (shift_term_pt b x G e t hinj).symm

private lemma len'_shift_pt {l n : ℕ} (x : X' l) (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) :
    len' (fun e' => clock' e t (e'.1 + x, e'.2)) 0 = len' (clock' e t) x := by
  let ρ : Equiv.Perm (X' l) := Equiv.addRight x
  let s : E' l ≃ E' l := ρ.prodCongr (Equiv.refl _)
  have hfun : (fun e' => clock' e t (e'.1 + x, e'.2)) = fun e' => clock' e t (s e') :=
    funext fun _ => congrArg (clock' e t) (Prod.ext rfl rfl)
  rw [hfun, len'_eq_period, len'_eq_period, perm'_shift_of_inj x e t hinj]
  have h0 := minimalPeriod_perm_conj ρ (perm' (clock' e t)) 0
  rw [h0]
  exact congrArg (Function.minimalPeriod (⇑(perm' (clock' e t)))) (zero_add x)

lemma av'_read_shift (S : Finset EI') (o : Option ℕ) (F : ViewC S → ℝ)
    (l : ℕ) (a b : ℝ) (x : X' l) :
    av' l a b (read' S o F l x) = av' l a b (read' S o F l 0) := by
  refine congrArg (· / raw' l a b (fun _ => 1)) ?_
  rw [← raw'_shift a b x (read' S o F l 0)]
  dsimp [raw']; refine tsum_congr fun n => congrArg ((a / 2) ^ n / (n.factorial : ℝ) * ·)
    (Finset.sum_congr rfl fun e _ => ?_)
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (volume_no_tie_zero n)) fun t ht _ => ?_
  have hinj : Function.Injective t := fun i j h => by by_contra hne; exact ht ⟨i, j, hne, h⟩
  refine congrArg (wt' b (clock' e t) * ·) ?_
  cases o with
  | none =>
    refine congrArg F (funext fun e0 => ?_)
    dsimp [FCCC.CB.view']
    exact congrArg (clock' e t) (Prod.ext (funext fun i => by simp [add_comm]) rfl)
  | some k =>
    exact congrArg (fun m : ℕ => if k < m then (1 : ℝ) else 0) (len'_shift_pt x e t hinj).symm

private lemma av'_missClockW_shift {l D : ℕ} (U : Fin D → Finset EI') (a b : ℝ) (x : X' l) :
    av' l a b (missClockW U x) = av' l a b (missClockW U 0) := by
  refine congrArg (· / raw' l a b (fun _ => 1)) ?_
  rw [← raw'_shift a b x (missClockW U 0)]
  refine congrArg (raw' l a b) (funext fun w => ?_)
  have hsh : ∀ j e0,
      (FCCC.DSP.shiftEdge (l := l) x e0 ∉ (sliceW D w j).2) ↔
      (FCCC.DSP.shiftEdge (l := l) 0 e0 ∉ (sliceW D (fun e => w (e.1 + x, e.2)) j).2) := by
    intro j e0
    refine not_congr ?_
    rw [mem_sliceW_iff_nonempty, mem_sliceW_iff_nonempty]
    have hpair : ((FCCC.DSP.shiftEdge (l := l) 0 e0).1 + x, (FCCC.DSP.shiftEdge (l := l) 0 e0).2) =
        FCCC.DSP.shiftEdge (l := l) x e0 :=
      Prod.ext (funext fun i => by simp [FCCC.DSP.shiftEdge, FTOD.md, add_comm]) rfl
    have hsr : sliceRaw D (fun e => w (e.1 + x, e.2)) j (FCCC.DSP.shiftEdge (l := l) 0 e0) =
        sliceRaw D w j (FCCC.DSP.shiftEdge (l := l) x e0) :=
      congrArg (sliceRaw D w j) hpair
    rw [hsr]
  dsimp [missClockW]
  exact if_congr (forall_congr' fun j => forall_congr' fun e0 => imp_congr_right fun _ => hsh j e0) rfl rfl

-- ============================================================================
-- Section 2: `missClockW` and `none` limits (uniform in `F`!)
-- ============================================================================

private def eiToPair (e : EI') : Z × Z :=
  (e.1, fun i => e.1 i + if i = e.2 then 1 else 0)

private lemma eiToPair_injective : Function.Injective eiToPair := by
  intro e1 e2 h
  dsimp [eiToPair] at h
  have h1 : e1.1 = e2.1 := congrArg (fun p : Z × Z => p.1) h
  have h2 : (fun i => e1.1 i + if i = e1.2 then 1 else 0) =
      (fun i => e2.1 i + if i = e2.2 then 1 else 0) := congrArg (fun p : Z × Z => p.2) h
  have hdir : e1.2 = e2.2 := by
    by_contra hne
    have hi := congrFun h2 e1.2
    rw [h1, ite_eq_left rfl, ite_eq_right hne, add_zero] at hi
    omega
  exact Prod.ext h1 hdir

private lemma tau_shiftEdge_eq_perm (l : ℕ) (e : EI') :
    FTOD.tau l (FCCC.DSP.shiftEdge 0 e) = FTOD.CD.perm l [eiToPair e] := by
  dsimp [FTOD.tau, FSM.tau, FCCC.DSP.shiftEdge, FTOD.CD.perm, eiToPair]
  simp only [List.map_singleton, List.prod_singleton, zero_add]
  congr 1; funext i
  simp only [FSM.tip, FTOD.md, FSM.md, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]

private lemma missClockW_tendsto {β : ℝ} (hβ : 0 < β) (D : ℕ) (hD : 48 * β ≤ (D + 1 : ℝ))
    (U : Fin (D + 1) → Finset EI') :
    ∃ L : ℝ, Tendsto (fun l => av' l β 0 (missClockW U 0)) atTop (𝓝 L) := by
  let U' : Fin (D + 1) → Finset (Z × Z) := fun j => (U (Fin.rev j)).image eiToPair
  obtain ⟨L, hL⟩ := FCCC.MT.missProd_trace_limit β hβ D hD U'
  refine ⟨L, hL.congr' ?_⟩
  let allE : Finset EI' := Finset.univ.biUnion U
  let R : ℕ := allE.sup fun e => Finset.univ.sup fun i : Fin 3 => (e.1 i).natAbs
  filter_upwards [eventually_ge_atTop (2 * R + 1)] with l hl
  have hsh_inj (j : Fin (D + 1)) : Set.InjOn (FCCC.DSP.shiftEdge (l := l) 0) (U (Fin.rev j)) := by
    intro e1 h1 e2 h2 heq
    have hfst : FTOD.md l e1.1 = FTOD.md l e2.1 := by simpa [FCCC.DSP.shiftEdge] using congrArg Prod.fst heq
    have hsnd : e1.2 = e2.2 := by dsimp [FCCC.DSP.shiftEdge] at heq; exact congrArg (fun p : X' l × Fin 3 => p.2) heq
    have h1' : e1 ∈ allE := Finset.mem_biUnion.mpr ⟨Fin.rev j, Finset.mem_univ _, h1⟩
    have h2' : e2 ∈ allE := Finset.mem_biUnion.mpr ⟨Fin.rev j, Finset.mem_univ _, h2⟩
    refine Prod.ext (funext fun i => ?_) hsnd
    have ha1 : (e1.1 i).natAbs ≤ R :=
      (Finset.le_sup (f := fun i : Fin 3 => (e1.1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun e => Finset.univ.sup fun i : Fin 3 => (e.1 i).natAbs) h1')
    have ha2 : (e2.1 i).natAbs ≤ R :=
      (Finset.le_sup (f := fun i : Fin 3 => (e2.1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun e => Finset.univ.sup fun i : Fin 3 => (e.1 i).natAbs) h2')
    have hz : ((e1.1 i - e2.1 i : ℤ) : ZMod (l + 3)) = 0 := by
      have hi := congrFun hfst i
      simp only [FTOD.md, FSM.md] at hi
      rw [Int.cast_sub, sub_eq_zero]
      exact hi
    have hdvd : ((l + 3 : ℕ) : ℤ) ∣ (e1.1 i - e2.1 i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hbd : |e1.1 i - e2.1 i| < ((l + 3 : ℕ) : ℤ) := by
      have htri : |e1.1 i - e2.1 i| ≤ |e1.1 i| + |e2.1 i| := abs_sub _ _
      have hb1 : |e1.1 i| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha1
      have hb2 : |e2.1 i| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha2
      omega
    have heq0 : e1.1 i - e2.1 i = 0 := by
      by_contra hne
      rcases hdvd with ⟨q, hq⟩
      have hqne : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
      have hge : ((l + 3 : ℕ) : ℤ) ≤ |e1.1 i - e2.1 i| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hq1
      omega
    omega
  dsimp [av']; rw [raw'_missProd_trace (Nat.succ_pos D) U β hβ, raw'_one_eq_part l hβ]
  congr 1; congr 1; congr 1; apply List.map_congr_left; intro j _
  dsimp only
  congr 2; congr 1
  rw [Finset.sum_image (hsh_inj j), Finset.sum_image fun e1 _ e2 _ h => eiToPair_injective h]
  exact congrArg ((β / 2) • ·) (Finset.sum_congr rfl fun e _ => congrArg FSM.T (tau_shiftEdge_eq_perm l e).symm)


lemma av'_read_none_lim {S : Finset EI'} {β : ℝ} (hβ : 0 < β)
    {F : ViewC S → ℝ} {M : ℝ} (hM : 0 < M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M) :
    Tendsto (fun l => av' l β 0 (fun w => F (FCCC.CB7.view' S 0 w))) atTop
      (𝓝 (Filter.limsup (fun l => av' l β 0 (fun w => F (FCCC.CB7.view' S 0 w))) atTop)) := by
  have hcauchy : CauchySeq (fun l => av' l β 0 (fun w => F (FCCC.CB7.view' S 0 w))) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let Cbias : ℝ := 2 * M * Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2
    let d : ℕ := max ⌈48 * β⌉₊ ⌈4 * Cbias / ε⌉₊
    let D : ℕ := d + 1
    have hD_pos : 0 < D := Nat.succ_pos d
    have hD_48 : 48 * β ≤ (D : ℝ) := by
      have h0 : 48 * β ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left ⌈48 * β⌉₊ ⌈4 * Cbias / ε⌉₊)
      have h1 : (D : ℝ) = (d : ℝ) + 1 := by dsimp [D]; push_cast; rfl
      linarith
    have hbias_le : Cbias / (D : ℝ) ≤ ε / 4 := by
      have h0 : 4 * Cbias / ε ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right ⌈48 * β⌉₊ ⌈4 * Cbias / ε⌉₊)
      have h1 : 4 * Cbias / ε ≤ (D : ℝ) := by
        have hd : (D : ℝ) = (d : ℝ) + 1 := by dsimp [D]; push_cast; rfl
        linarith
      rw [div_le_iff₀ (by exact_mod_cast hD_pos)]
      have := (div_le_iff₀ hε).mp h1
      linarith
    have hlim_U (s : Sig S D) (T : Finset (Fin D)) :
        ∃ L : ℝ, Tendsto (fun l => av' l β 0 (missClockW (ieSet S D s T) 0)) atTop (𝓝 L) :=
      missClockW_tendsto hβ d (by have : (D : ℝ) = (d : ℝ) + 1 := by dsimp [D]; push_cast; rfl
                                  linarith) (ieSet S D s T)
    choose L_U hL_U using hlim_U
    have hlim_sig (s : Sig S D) :
        Tendsto (fun l => av' l β 0 (missSig S D s 0)) atTop
          (𝓝 (∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * L_U s T)) := by
      have heq (l : ℕ) : av' l β 0 (missSig S D s 0) =
          ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * av' l β 0 (missClockW (ieSet S D s T) 0) := by
        dsimp [av']
        rw [show raw' l β 0 (missSig S D s 0) =
            ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * raw' l β 0 (missClockW (ieSet S D s T) 0) by
          have hlin (S' : Finset (Finset (Fin D))) :
              raw' l β 0 (fun w => ∑ T ∈ S', (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) 0 w) =
              ∑ T ∈ S', (-1 : ℝ) ^ T.card * raw' l β 0 (missClockW (ieSet S D s T) 0) := by
            induction S' using Finset.induction with
            | empty => simp [raw'_eq_poisEW_wtA, poisEW]
            | insert T S'' hT ih =>
              rw [raw'_eq_poisEW_wtA]
              have hS''_bd : PoisBd (fun w : W' l => ∑ T' ∈ S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') 0 w) := by
                clear ih hT T
                induction S'' using Finset.induction with
                | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
                | insert T' S''' hT' ih' =>
                  rw [show (fun w => ∑ U' ∈ insert T' S''', (-1 : ℝ) ^ U'.card * missClockW (ieSet S D s U') 0 w) =
                      fun w => (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') 0 w +
                        ∑ U' ∈ S''', (-1 : ℝ) ^ U'.card * missClockW (ieSet S D s U') 0 w from
                      funext fun w => Finset.sum_insert hT']
                  exact poisBd_add (poisBd_const_mul _ (poisBd_missClockW _ 0)) ih'
              rw [show (fun w : W' l => wtA 0 w * ∑ T' ∈ insert T S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') 0 w) =
                  fun w => (-1 : ℝ) ^ T.card * (wtA 0 w * missClockW (ieSet S D s T) 0 w) +
                    wtA 0 w * ∑ T' ∈ S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') 0 w from
                  funext fun w => by rw [Finset.sum_insert hT]; ring]
              rw [poisEW_add Finset.univ zero_le_one
                    (poisBd_const_mul _ (poisBd_mul (poisBd_wtA 0) (poisBd_missClockW _ 0)))
                    (poisBd_mul (poisBd_wtA 0) hS''_bd),
                  poisEW_mul_const, ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ih, Finset.sum_insert hT]
          rw [show missSig S D s 0 = fun w => ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) 0 w
            from funext fun w => missSig_eq_ie S D s 0 w]
          exact hlin _]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..
      simp_rw [heq]
      exact tendsto_finsetSum _ fun T _ => (hL_U s T).const_mul _
    have hlim_sum : Tendsto (fun l => ∑ s : Sig S D, condMean S D F s * av' l β 0 (missSig S D s 0)) atTop
        (𝓝 (∑ s : Sig S D, condMean S D F s * ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * L_U s T)) :=
      tendsto_finsetSum _ fun s _ => (hlim_sig s).const_mul _
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hlim_sum.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨max (2 * radOf S) N1, fun l1 hl1 l2 hl2 => ?_⟩
    have hb1 := condMean_bias_le S hD_pos (l := l1) (by have := (le_max_left (2 * radOf S) N1).trans hl1; omega) hM.le hβ hFm hF 0
    have hb2 := condMean_bias_le S hD_pos (l := l2) (by have := (le_max_left (2 * radOf S) N1).trans hl2; omega) hM.le hβ hFm hF 0
    have hd := hN1 l1 ((le_max_right (2 * radOf S) N1).trans hl1) l2 ((le_max_right (2 * radOf S) N1).trans hl2)
    rw [Real.dist_eq] at hd ⊢
    calc |av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - av' l2 β 0 (fun w => F (FCCC.CB7.view' S 0 w))|
        ≤ |av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0)| +
          |∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0)| +
          |∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0) - av' l2 β 0 (fun w => F (FCCC.CB7.view' S 0 w))| := by
            have := abs_add_le
              (av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0))
              (∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0))
            have h2 := abs_add_le
              (av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0))
              (∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0) - av' l2 β 0 (fun w => F (FCCC.CB7.view' S 0 w)))
            rw [show (av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0)) +
                (∑ s, condMean S D F s * av' l1 β 0 (missSig S D s 0) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0)) =
              av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0) by ring] at this
            rw [show (av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0)) +
                (∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0) - av' l2 β 0 (fun w => F (FCCC.CB7.view' S 0 w))) =
              av' l1 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) - av' l2 β 0 (fun w => F (FCCC.CB7.view' S 0 w)) by ring] at h2
            linarith
      _ < ε := by
            rw [abs_sub_comm (∑ s, condMean S D F s * av' l2 β 0 (missSig S D s 0))]
            linarith [show Cbias / (D : ℝ) = 2 * M * Real.exp (2 * β * ((nbhd S).card : ℝ)) *
              (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) from rfl]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [hL.limsup_eq]

lemma av'_read_zero_tendsto (S : Finset EI') {β : ℝ} (hβ : 0 < β)
    (o : Option ℕ) (F : ViewC S → ℝ) (hFm : Measurable[msViewC S] F)
    {M : ℝ} (hM : 0 < M) (hF : ∀ z, |F z| ≤ M) :
    Tendsto (fun l => av' l β 0 (read' S o F l 0)) atTop
      (𝓝 (Filter.limsup (fun l => av' l β 0 (read' S o F l 0)) atTop)) := by
  cases o with
  | none => exact av'_read_none_lim hβ hM hFm hF
  | some k =>
    have heq : (fun l => av' l β 0 (read' S (some k) F l 0)) = fun l => FTOD.longProb l β k :=
      funext fun l => av'_long_eq_longProb l hβ k
    have hs : FTOD.CD.Static β := FTOD.CD.static_limit hβ (FTOD.Press.has_mag hβ)
    obtain ⟨L, hL⟩ := FTOD.CD.long_limit hβ hs k
    have hL' : Tendsto (fun l => av' l β 0 (read' S (some k) F l 0)) atTop (𝓝 L) := by
      rwa [heq]
    rwa [hL'.limsup_eq]

private lemma raw'_missSig_eq_sum (S : Finset EI') (D l : ℕ) (β : ℝ) (s : Sig S D) (x : X' l) :
    av' l β 0 (missSig S D s x) =
      ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * av' l β 0 (missClockW (ieSet S D s T) x) := by
  dsimp [av']
  have hlin (S' : Finset (Finset (Fin D))) :
      raw' l β 0 (fun w => ∑ T ∈ S', (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) x w) =
      ∑ T ∈ S', (-1 : ℝ) ^ T.card * raw' l β 0 (missClockW (ieSet S D s T) x) := by
    induction S' using Finset.induction with
    | empty => simp [raw'_eq_poisEW_wtA, poisEW]
    | insert T S'' hT ih =>
      rw [raw'_eq_poisEW_wtA]
      have hS''_bd : PoisBd (fun w : W' l => ∑ T' ∈ S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') x w) := by
        clear ih hT T
        induction S'' using Finset.induction with
        | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
        | insert T' S''' hT' ih' =>
          rw [show (fun w => ∑ U' ∈ insert T' S''', (-1 : ℝ) ^ U'.card * missClockW (ieSet S D s U') x w) =
              fun w => (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') x w +
                ∑ U' ∈ S''', (-1 : ℝ) ^ U'.card * missClockW (ieSet S D s U') x w from
              funext fun w => Finset.sum_insert hT']
          exact poisBd_add (poisBd_const_mul _ (poisBd_missClockW _ x)) ih'
      rw [show (fun w : W' l => wtA 0 w * ∑ T' ∈ insert T S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') x w) =
          fun w => (-1 : ℝ) ^ T.card * (wtA 0 w * missClockW (ieSet S D s T) x w) +
            wtA 0 w * ∑ T' ∈ S'', (-1 : ℝ) ^ T'.card * missClockW (ieSet S D s T') x w from
          funext fun w => by rw [Finset.sum_insert hT]; ring]
      rw [poisEW_add Finset.univ zero_le_one
            (poisBd_const_mul _ (poisBd_mul (poisBd_wtA 0) (poisBd_missClockW _ x)))
            (poisBd_mul (poisBd_wtA 0) hS''_bd),
          poisEW_mul_const, ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ih, Finset.sum_insert hT]
  rw [show missSig S D s x = fun w => ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) x w
    from funext fun w => missSig_eq_ie S D s x w, hlin, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..

private lemma av'_missSig_shift (S : Finset EI') (D l : ℕ) (β : ℝ) (s : Sig S D) (x : X' l) :
    av' l β 0 (missSig S D s x) = av' l β 0 (missSig S D s 0) := by
  rw [raw'_missSig_eq_sum, raw'_missSig_eq_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [av'_missClockW_shift]

-- ============================================================================
-- Section 3: Full-volume concentration at `(β, 0)` for a single `kind`
-- ============================================================================

lemma raw'_finset_sum {ι : Type*} {l : ℕ} {β : ℝ} (_hβ : 0 ≤ β)
    (S : Finset ι) (f : ι → W' l → ℝ) (hf : ∀ i ∈ S, PoisBd (f i)) :
    raw' l β 0 (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, raw' l β 0 (f i) := by
  induction S using Finset.induction with
  | empty => simp [raw'_eq_poisEW_wtA, poisEW]
  | insert i S' hi ih =>
    have hS'_bd : PoisBd (fun w => ∑ j ∈ S', f j w) := by
      have hf' : ∀ j ∈ S', PoisBd (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      clear ih hi hf i
      induction S' using Finset.induction with
      | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
      | insert j S'' hj ih' =>
        rw [show (fun w => ∑ k ∈ insert j S'', f k w) = fun w => f j w + ∑ k ∈ S'', f k w from
          funext fun w => Finset.sum_insert hj]
        exact poisBd_add (hf' j (Finset.mem_insert_self _ _))
          (ih' fun k hk => hf' k (Finset.mem_insert_of_mem hk))
    rw [raw'_eq_poisEW_wtA]
    rw [show (fun w => wtA 0 w * ∑ j ∈ insert i S', f j w) =
        fun w => wtA 0 w * f i w + wtA 0 w * ∑ j ∈ S', f j w from
        funext fun w => by rw [Finset.sum_insert hi]; ring]
    rw [poisEW_add Finset.univ zero_le_one
          (poisBd_mul (poisBd_wtA 0) (hf i (Finset.mem_insert_self _ _)))
          (poisBd_mul (poisBd_wtA 0) hS'_bd),
        ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma none_sum_decomp {S : Finset EI'} {D l : ℕ} {β : ℝ}
    (F : X' l → ViewC S → ℝ) (coeff : X' l → ℝ)
    (L₀ : ℕ) (hL0 : 0 < L₀)
    (cen : X' l → ℝ) (w : W' l) :
    let Ccol (col : Fin 3 → Fin (2 * L₀)) : Finset (X' l) :=
      Finset.univ.filter fun x : X' l => colorMod L₀ l hL0 x = col
    let TA := ∑ col, ∑ x ∈ Ccol col, Yfun S D (F x) (coeff x) x w
    let TB := ∑ x : X' l, if BadD S (D := D) x w then
      coeff x * (F x (FCCC.CB7.view' S x w) - ∑ s : Sig S D, condMean S D (F x) s * missSig S D s x w) else 0
    let TC := ∑ p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset},
      (-1 : ℝ) ^ p.2.1.card * ∑ x : X' l, (coeff x * condMean S D (F x) p.1) *
        (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))
    let TD := ∑ x : X' l, coeff x * (∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0) - cen x)
    ∑ x : X' l, coeff x * (F x (FCCC.CB7.view' S x w) - cen x) = TA + TB + TC + TD := by
  intro Ccol TA TB TC TD
  have hTA_eq : TA = ∑ x : X' l, Yfun S D (F x) (coeff x) x w := by
    dsimp [TA]; rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp [Ccol]
    · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hTC_eq : TC = ∑ x : X' l, coeff x *
      ∑ s : Sig S D, condMean S D (F x) s * (missSig S D s x w - av' l β 0 (missSig S D s 0)) := by
    dsimp [TC]
    rw [Fintype.sum_sigma]
    have hswap (s : Sig S D) :
        ∑ T : {T : Finset (Fin D) // T ∈ (actOf s).powerset},
          (-1 : ℝ) ^ T.1.card * ∑ x : X' l, (coeff x * condMean S D (F x) s) *
            (missClockW (ieSet S D s T.1) x w - av' l β 0 (missClockW (ieSet S D s T.1) 0)) =
        ∑ x : X' l, coeff x * (condMean S D (F x) s * (missSig S D s x w - av' l β 0 (missSig S D s 0))) := by
      have h1 (T : {T : Finset (Fin D) // T ∈ (actOf s).powerset}) :
          (-1 : ℝ) ^ T.1.card * ∑ x : X' l, (coeff x * condMean S D (F x) s) *
            (missClockW (ieSet S D s T.1) x w - av' l β 0 (missClockW (ieSet S D s T.1) 0)) =
          ∑ x : X' l, (-1 : ℝ) ^ T.1.card * ((coeff x * condMean S D (F x) s) *
            (missClockW (ieSet S D s T.1) x w - av' l β 0 (missClockW (ieSet S D s T.1) 0))) :=
        Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_coe_sort (actOf s).powerset
        (fun T => (-1 : ℝ) ^ T.card * ((coeff x * condMean S D (F x) s) *
          (missClockW (ieSet S D s T) x w - av' l β 0 (missClockW (ieSet S D s T) 0))))]
      rw [missSig_eq_ie, raw'_missSig_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hTA_eq, hTC_eq]
  dsimp [TB, TD]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs_eq : ∑ s : Sig S D, condMean S D (F x) s * (missSig S D s x w - av' l β 0 (missSig S D s 0)) =
      (∑ s : Sig S D, condMean S D (F x) s * missSig S D s x w) -
      (∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp [Yfun]; split_ifs
  · rw [hs_eq]; ring
  · rw [hs_eq]; ring

private lemma none_pt_le {S : Finset EI'} {D l : ℕ} {β M ε : ℝ}
    (hD_pos : 0 < D) (hM : 0 < M) (hε : 0 < ε)
    (L₀ : ℕ) (hL0 : 0 < L₀)
    (F : X' l → ViewC S → ℝ) (hF : ∀ x, Measurable[msViewC S] (F x) ∧ ∀ z, |F x z| ≤ M)
    (coeff : X' l → ℝ) (hcoeff : ∀ x, |coeff x| ≤ 1)
    (cen : X' l → ℝ)
    (hcen_approx : ∀ x : X' l,
      |∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0) - cen x| ≤ ε / 4)
    (w : W' l) :
    let K_col : ℕ := (2 * L₀) ^ 3
    let η_bad : ℝ := ε / (8 * M)
    let K_ie : ℕ := ∑ s : Sig S D, (actOf s).powerset.card
    let ε_miss : ℝ := ε / (4 * M * (K_ie : ℝ))
    let Ccol (col : Fin 3 → Fin (2 * L₀)) : Finset (X' l) :=
      Finset.univ.filter fun x : X' l => colorMod L₀ l hL0 x = col
    let Icol (col : Fin 3 → Fin (2 * L₀)) : ℝ :=
      if (ε / (4 * (K_col : ℝ))) * (V' l : ℝ) < |∑ x ∈ Ccol col, Yfun S D (F x) (coeff x) x w| then 1 else 0
    let Ibad : ℝ :=
      if η_bad * (V' l : ℝ) ≤ ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ) then 1 else 0
    let Iie (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) : ℝ :=
      if ε_miss * (V' l : ℝ) < |∑ x : X' l, (coeff x * condMean S D (F x) p.1 / M) *
          (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))|
      then 1 else 0
    (if ε * (V' l : ℝ) < |∑ x : X' l, coeff x * (F x (FCCC.CB7.view' S x w) - cen x)| then (1 : ℝ) else 0) ≤
      (∑ col, Icol col) + Ibad + ∑ p, Iie p := by
  intro K_col η_bad K_ie ε_miss Ccol Icol Ibad Iie
  have hK_pos : (0 : ℝ) < (K_col : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < 2 * L₀) 3)
  have hK_ie_pos : 0 < K_ie := by
    let s0 : Sig S D := fun _ => none
    exact (Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩).trans_le
      (Finset.single_le_sum (f := fun s : Sig S D => (actOf s).powerset.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s0))
  have hK_ie_posR : (0 : ℝ) < (K_ie : ℝ) := by exact_mod_cast hK_ie_pos
  have hIcol_nn (c : Fin 3 → Fin (2 * L₀)) : 0 ≤ Icol c := by dsimp [Icol]; split_ifs <;> norm_num
  have hIbad_nn : 0 ≤ Ibad := by dsimp [Ibad]; split_ifs <;> norm_num
  have hIie_nn (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) : 0 ≤ Iie p := by
    dsimp [Iie]; split_ifs <;> norm_num
  by_cases ht : ε * (V' l : ℝ) < |∑ x : X' l, coeff x * (F x (FCCC.CB7.view' S x w) - cen x)|
  · rw [ite_eq_left ht]
    by_contra hlt; push Not at hlt
    have hcol0 (col : Fin 3 → Fin (2 * L₀)) :
        |∑ x ∈ Ccol col, Yfun S D (F x) (coeff x) x w| ≤ (ε / (4 * (K_col : ℝ))) * (V' l : ℝ) := by
      by_contra hg; push Not at hg
      have h1 : Icol col = 1 := ite_eq_left hg
      have hge1 : 1 ≤ ∑ c, Icol c := h1.symm.trans_le
        (Finset.single_le_sum (f := Icol) (fun c _ => hIcol_nn c) (Finset.mem_univ col))
      linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hIie_nn p]
    have hbad0 : ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ) < η_bad * (V' l : ℝ) := by
      by_contra hg; push Not at hg
      have h1 : Ibad = 1 := ite_eq_left hg
      linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hIcol_nn c,
        Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hIie_nn p]
    have hie0 (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) :
        |∑ x : X' l, (coeff x * condMean S D (F x) p.1 / M) *
          (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))| ≤
        ε_miss * (V' l : ℝ) := by
      by_contra hg; push Not at hg
      have h1 : Iie p = 1 := ite_eq_left hg
      have hge1 : 1 ≤ ∑ p', Iie p' := h1.symm.trans_le
        (Finset.single_le_sum (f := Iie) (fun p' _ => hIie_nn p') (Finset.mem_univ p))
      linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hIcol_nn c]
    let TA := ∑ col, ∑ x ∈ Ccol col, Yfun S D (F x) (coeff x) x w
    let TB := ∑ x : X' l, if BadD S (D := D) x w then
      coeff x * (F x (FCCC.CB7.view' S x w) - ∑ s : Sig S D, condMean S D (F x) s * missSig S D s x w) else 0
    let TC := ∑ p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset},
      (-1 : ℝ) ^ p.2.1.card * ∑ x : X' l, (coeff x * condMean S D (F x) p.1) *
        (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))
    let TD := ∑ x : X' l, coeff x * (∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0) - cen x)
    have hdecomp : ∑ x : X' l, coeff x * (F x (FCCC.CB7.view' S x w) - cen x) = TA + TB + TC + TD :=
      none_sum_decomp F coeff L₀ hL0 cen w
    have hTA_bd : |TA| ≤ ε / 4 * (V' l : ℝ) := by
      calc |TA| ≤ ∑ col : Fin 3 → Fin (2 * L₀), (ε / (4 * (K_col : ℝ))) * (V' l : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun col _ => hcol0 col)
        _ = (K_col : ℝ) * ((ε / (4 * (K_col : ℝ))) * (V' l : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [K_col]
        _ = ε / 4 * (V' l : ℝ) := by field_simp [hK_pos.ne']
    have hTB_bd : |TB| ≤ ε / 4 * (V' l : ℝ) := by
      have h1 : |TB| ≤ ∑ x : X' l, if BadD S (D := D) x w then 2 * M else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        split_ifs
        · rw [abs_mul]
          calc |coeff x| * |F x (FCCC.CB7.view' S x w) - ∑ s : Sig S D, condMean S D (F x) s * missSig S D s x w|
              ≤ 1 * (|F x (FCCC.CB7.view' S x w)| + ∑ s : Sig S D, |condMean S D (F x) s * missSig S D s x w|) :=
                mul_le_mul (hcoeff x) ((abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
                  (abs_nonneg _) zero_le_one
            _ ≤ M + M * ∑ s : Sig S D, missSig S D s x w := by
                rw [one_mul]; refine add_le_add ((hF x).2 _) ?_
                rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
                have hnn : 0 ≤ missSig S D s x w := by dsimp [missSig]; split_ifs <;> norm_num
                rw [abs_mul, abs_of_nonneg hnn]
                exact mul_le_mul_of_nonneg_right (abs_condMean_le hD_pos hM.le (hF x).1 (hF x).2 s) hnn
            _ ≤ 2 * M := by linarith [mul_le_mul_of_nonneg_left (sum_missSig_le_one S D x w).2 hM.le]
        · simp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at h1
      have h2 : 2 * M * ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ) ≤
          2 * M * (η_bad * (V' l : ℝ)) := mul_le_mul_of_nonneg_left hbad0.le (mul_pos (by norm_num) hM).le
      have h3 : 2 * M * (η_bad * (V' l : ℝ)) = ε / 4 * (V' l : ℝ) := by dsimp [η_bad]; field_simp [hM.ne']; ring
      linarith
    have hTC_bd : |TC| ≤ ε / 4 * (V' l : ℝ) := by
      calc |TC| ≤ ∑ _p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}, M * (ε_miss * (V' l : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hsc : ∑ x : X' l, (coeff x * condMean S D (F x) p.1) *
                (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0)) =
                M * ∑ x : X' l, (coeff x * condMean S D (F x) p.1 / M) *
                (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by field_simp [hM.ne']
            rw [hsc, abs_mul, abs_of_pos hM]
            exact mul_le_mul_of_nonneg_left (hie0 p) hM.le
        _ = (K_ie : ℝ) * (M * (ε_miss * (V' l : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1; exact_mod_cast (by
              rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun s _ => by rw [Fintype.card_coe])
        _ = ε / 4 * (V' l : ℝ) := by dsimp [ε_miss]; field_simp [hM.ne', hK_ie_posR.ne']
    have hTD_bd : |TD| ≤ ε / 4 * (V' l : ℝ) := by
      calc |TD| ≤ ∑ x : X' l, |coeff x| * |∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0) - cen x| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [abs_mul])
        _ ≤ ∑ _ : X' l, (1 : ℝ) * (ε / 4) :=
            Finset.sum_le_sum fun x _ => mul_le_mul (hcoeff x) (hcen_approx x) (abs_nonneg _) zero_le_one
        _ = ε / 4 * (V' l : ℝ) := by simp [V', mul_comm]
    rw [hdecomp] at ht
    linarith [abs_add_le (TA + TB + TC) TD, abs_add_le (TA + TB) TC, abs_add_le TA TB]
  · rw [ite_eq_right ht]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun c _ => hIcol_nn c) hIbad_nn)
      (Finset.sum_nonneg fun p _ => hIie_nn p)

private lemma none_cen_approx {S : Finset EI'} {D l : ℕ} {β M ε : ℝ}
    (hβ : 0 < β) (hM : 0 < M) (hε : 0 < ε) (hD_pos : 0 < D)
    (_hl_rad : 2 * radOf S < l + 3)
    (Cbias : ℝ) (hCbias : Cbias = 2 * M * Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2)
    (hbias_le : Cbias / (D : ℝ) ≤ ε / 16)
    (L_U : Sig S D → Finset (Fin D) → ℝ)
    (N_ie : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset} → ℕ)
    (hN_ie_bd : ∀ p, ∀ l' ≥ N_ie p, |av' l' β 0 (missClockW (ieSet S D p.1 p.2.1) 0) - L_U p.1 p.2.1| ≤ ε / (16 * M * ((∑ s : Sig S D, (actOf s).powerset.card : ℕ) : ℝ)))
    (hl_Nie : ∀ p, N_ie p ≤ l)
    (Fx : ViewC S → ℝ) (hFx1 : Measurable[msViewC S] Fx) (hFx2 : ∀ z, |Fx z| ≤ M) :
    |∑ s : Sig S D, condMean S D Fx s * av' l β 0 (missSig S D s 0) -
      Filter.limsup (fun l' => av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w))) atTop| ≤ ε / 4 := by
  let K_ie : ℕ := ∑ s : Sig S D, (actOf s).powerset.card
  have hK_ie_pos : 0 < K_ie := by
    let s0 : Sig S D := fun _ => none
    exact (Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩).trans_le
      (Finset.single_le_sum (f := fun s : Sig S D => (actOf s).powerset.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s0))
  have hK_ie_posR : (0 : ℝ) < (K_ie : ℝ) := by exact_mod_cast hK_ie_pos
  let ε_ie : ℝ := ε / (16 * M * (K_ie : ℝ))
  have hlim_x := av'_read_none_lim hβ hM hFx1 hFx2
  let LD : ℝ := ∑ s : Sig S D, condMean S D Fx s * ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * L_U s T
  have hdist_l (l' : ℕ) (hl'_ie : ∀ p, N_ie p ≤ l') :
      |∑ s : Sig S D, condMean S D Fx s * av' l' β 0 (missSig S D s 0) - LD| ≤ ε / 16 := by
    calc |∑ s : Sig S D, condMean S D Fx s * av' l' β 0 (missSig S D s 0) - LD|
        = |∑ s : Sig S D, condMean S D Fx s * ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card *
            (av' l' β 0 (missClockW (ieSet S D s T) 0) - L_U s T)| := by
          congr 1; dsimp [LD]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [raw'_missSig_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun T _ => by ring
      _ ≤ ∑ s : Sig S D, M * ∑ T ∈ (actOf s).powerset, ε_ie := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [abs_mul]
          refine mul_le_mul (abs_condMean_le hD_pos hM.le hFx1 hFx2 s) ?_ (abs_nonneg _) hM.le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hN_ie_bd ⟨s, ⟨T, hT⟩⟩ l' (hl'_ie ⟨s, ⟨T, hT⟩⟩)
      _ = M * (K_ie : ℝ) * ε_ie := by
          rw [← Finset.mul_sum]; dsimp [K_ie]
          rw [Finset.sum_congr rfl fun s _ => Finset.sum_const (ε_ie)]
          simp_rw [nsmul_eq_mul]; rw [← Finset.sum_mul]; push_cast; ring
      _ = ε / 16 := by dsimp [ε_ie]; field_simp [hM.ne', hK_ie_posR.ne']
  have hLD_lim : |Filter.limsup (fun l' => av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w))) atTop - LD| ≤
      ε / 16 + ε / 16 := by
    let N_ev : ℕ := max (2 * radOf S) (Finset.univ.sup N_ie)
    have hle_ev : ∀ᶠ l' in atTop,
        |av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w)) - LD| ≤ Cbias / (D : ℝ) + ε / 16 := by
      filter_upwards [eventually_ge_atTop N_ev] with l' hl'
      have hl'_rad : 2 * radOf S < l' + 3 := by
        have := (le_max_left (2 * radOf S) (Finset.univ.sup N_ie)).trans hl'; omega
      have hl'_ie : ∀ p, N_ie p ≤ l' := fun p =>
        (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_right (2 * radOf S) _).trans hl')
      have h1 := condMean_bias_le S hD_pos (l := l') hl'_rad hM.le hβ hFx1 hFx2 0
      rw [← hCbias] at h1
      have h2 := hdist_l l' hl'_ie
      have htri := abs_add_le
        (av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D Fx s * av' l' β 0 (missSig S D s 0))
        (∑ s, condMean S D Fx s * av' l' β 0 (missSig S D s 0) - LD)
      rw [show (av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w)) - ∑ s, condMean S D Fx s * av' l' β 0 (missSig S D s 0)) +
          (∑ s, condMean S D Fx s * av' l' β 0 (missSig S D s 0) - LD) =
        av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w)) - LD by ring] at htri
      exact htri.trans (add_le_add h1 h2)
    have hlim_abs := le_of_tendsto ((hlim_x.sub_const LD).abs) hle_ev
    linarith
  have h1 := hdist_l l hl_Nie
  have htri := abs_add_le
    (∑ s, condMean S D Fx s * av' l β 0 (missSig S D s 0) - LD)
    (LD - Filter.limsup (fun l' => av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w))) atTop)
  rw [show (∑ s, condMean S D Fx s * av' l β 0 (missSig S D s 0) - LD) +
      (LD - Filter.limsup (fun l' => av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w))) atTop) =
    ∑ s, condMean S D Fx s * av' l β 0 (missSig S D s 0) -
      Filter.limsup (fun l' => av' l' β 0 (fun w => Fx (FCCC.CB7.view' S 0 w))) atTop by ring] at htri
  rw [abs_sub_comm LD] at htri
  linarith

lemma single_kind_tail_b0 (S : Finset EI') (o : Option ℕ)
    {β M ε : ℝ} (hβ : 0 < β) (hM : 0 < M) (hε : 0 < ε) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N,
      ∀ F : X' l → ViewC S → ℝ,
      (∀ x, Measurable[msViewC S] (F x) ∧ ∀ z, |F x z| ≤ M) →
      ∀ coeff : X' l → ℝ, (∀ x, |coeff x| ≤ 1) →
      av' l β 0 (fun w =>
        if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
            (read' S o (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S o (F x) l' 0)) atTop)|
        then 1 else 0) ≤ Real.exp (-c * (V' l : ℝ)) := by
  cases o with
  | some k =>
    cases k with
    | zero =>
      refine ⟨1, 0, zero_lt_one, fun l _ F _ coeff _ => ?_⟩
      have hzero : (fun w : W' l =>
          if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (read' S (some 0) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some 0) (F x) l' 0)) atTop)|
          then (1 : ℝ) else 0) = fun _ => 0 := funext fun w => by
        have hsum0 : ∑ x : X' l, coeff x *
            (read' S (some 0) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some 0) (F x) l' 0)) atTop) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have h1 : read' S (some 0) (F x) l x w = 1 := ite_eq_left (len'_pos w x)
            have hc : Filter.limsup (fun l' => av' l' β 0 (read' S (some 0) (F x) l' 0)) atTop = 1 := by
              have heq (l' : ℕ) : av' l' β 0 (read' S (some 0) (F x) l' 0) = 1 := by
                have : read' S (some 0) (F x) l' 0 = fun _ => 1 := funext fun w' => ite_eq_left (len'_pos w' 0)
                rw [this, av'_one hβ 0]
              simp_rw [heq]; exact tendsto_const_nhds.limsup_eq
            rw [h1, hc, sub_self, mul_zero]
        rw [hsum0, abs_zero, ite_eq_right (not_lt.mpr (mul_nonneg hε.le (Nat.cast_nonneg _)))]
      rw [hzero, av'_eq_zero_of_bound hβ 0 (fun _ => rfl)]
      exact (Real.exp_pos _).le
    | succ k' =>
      obtain ⟨c, N1, hc, hres⟩ := FTOD.FLC.result (k' + 1) (FTOD.FLC.cost_done (k' + 1)) hβ (half_pos hε)
      have hs : FTOD.CD.Static β := FTOD.CD.static_limit hβ (FTOD.Press.has_mag hβ)
      obtain ⟨L, hL⟩ := FTOD.CD.long_limit hβ hs (k' + 1)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
      refine ⟨c, max N1 N2, hc, fun l hl F _ coeff hcoeff => ?_⟩
      have hc_eq (x : X' l) :
          Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop = L := by
        have : (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) = fun l' => FTOD.longProb l' β (k' + 1) :=
          funext fun l' => av'_long_eq_longProb l' hβ (k' + 1)
        rw [this]; exact hL.limsup_eq
      have hp_eq : FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0) = FTOD.longProb l β (k' + 1) := rfl
      have hp_diff : |FTOD.longProb l β (k' + 1) - L| ≤ ε / 2 := by
        have h := hN2 l ((le_max_right N1 N2).trans hl)
        rw [Real.dist_eq] at h; exact h.le
      have hdom (w : W' l) :
          (if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop)|
            then (1 : ℝ) else 0) ≤
          (if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0))|
            then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; push Not at h2
          have hsum_eq : ∑ x : X' l, coeff x *
              (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop) =
            (∑ x : X' l, coeff x * (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.longProb l β (k' + 1))) +
            (∑ x : X' l, coeff x * (FTOD.longProb l β (k' + 1) - L)) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [hc_eq x]; dsimp [read', FTOD.FLC.long]
            rw [if_congr (long_iff_alive w x (k' + 1)) rfl rfl]; ring
          have hrem : |∑ x : X' l, coeff x * (FTOD.longProb l β (k' + 1) - L)| ≤ ε / 2 * (V' l : ℝ) := by
            calc _ ≤ ∑ x : X' l, |coeff x| * |FTOD.longProb l β (k' + 1) - L| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [abs_mul])
              _ ≤ ∑ _ : X' l, (1 : ℝ) * (ε / 2) :=
                  Finset.sum_le_sum fun x _ => mul_le_mul (hcoeff x) hp_diff (abs_nonneg _) zero_le_one
              _ = ε / 2 * (V' l : ℝ) := by simp [V', mul_comm]
          rw [hsum_eq] at h1; rw [hp_eq] at h2
          linarith [abs_add_le
            (∑ x : X' l, coeff x * (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.longProb l β (k' + 1)))
            (∑ x : X' l, coeff x * (FTOD.longProb l β (k' + 1) - L))]
        · norm_num
        · exact le_rfl
      have hle_raw : raw' l β 0 (fun w =>
            if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop)|
              then (1 : ℝ) else 0) ≤
          raw' l β 0 (fun w =>
            if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0))|
              then 1 else 0) := by
        dsimp [raw']
        have hs1 := raw'_term_summable l β 0 hβ.le zero_le_one
          (F := fun w => if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop)|
            then (1 : ℝ) else 0)
          (fun _ => by split_ifs <;> norm_num)
        have hs2 := raw'_term_summable l β 0 hβ.le zero_le_one
          (F := fun w => if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0))|
            then 1 else 0)
          (fun _ => by split_ifs <;> norm_num)
        refine hs1.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)) hs2
        have hbad := volume_no_tie_zero n
        have hmeas_perm (G : Equiv.Perm (X' l) → ℝ) :
            AEMeasurable (fun t : Fin n → ℝ => wt' 0 (clock' e t) * G (perm' (clock' e t)))
              (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => 1))) := by
          let ord (t : Fin n → ℝ) : Fin n × Fin n → Bool := fun q => decide (t q.1 ≤ t q.2)
          have hord_m : Measurable ord := measurable_pi_iff.mpr fun q => measurable_to_countable' fun c => by
            cases c
            · rw [show (fun t : Fin n → ℝ => decide (t q.1 ≤ t q.2)) ⁻¹' {false} = {t | t q.2 < t q.1} by ext; simp [not_le]]
              exact measurableSet_lt (measurable_pi_apply q.2) (measurable_pi_apply q.1)
            · rw [show (fun t : Fin n → ℝ => decide (t q.1 ≤ t q.2)) ⁻¹' {true} = {t | t q.1 ≤ t q.2} by ext; simp]
              exact measurableSet_le (measurable_pi_apply q.1) (measurable_pi_apply q.2)
          let pick (o : Fin n × Fin n → Bool) : ℝ :=
            if h : ∃ t : Fin n → ℝ, Function.Injective t ∧ ord t = o
            then wt' 0 (clock' e h.choose) * G (perm' (clock' e h.choose)) else 0
          refine ((measurable_of_finite pick).comp hord_m).aemeasurable.congr ?_
          refine ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht => ?_)
          have hinj : Function.Injective t := fun i j h => by by_contra hne; exact ht ⟨i, j, hne, h⟩
          dsimp [Function.comp_apply, pick]
          have hex : ∃ t' : Fin n → ℝ, Function.Injective t' ∧ ord t' = ord t := ⟨t, hinj, rfl⟩
          rw [dite_eq_left hex]
          have hpeq : perm' (clock' e hex.choose) = perm' (clock' e t) := by
            let reps : List (Fin n) := (List.finRange n).mergeSort fun i j => decide (t i ≤ t j)
            have hpw (t' : Fin n → ℝ) (hi' : Function.Injective t') (ho : ∀ i j, t i ≤ t j ↔ t' i ≤ t' j) :
                (reps.map fun i => (e i, t' i)).Pairwise fun a b => a.2 < b.2 := by
              have hp := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t i ≤ t j))
                (by intro (a : Fin n) b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
                (by intro (a : Fin n) b; simpa [decide_eq_true_eq] using le_total (t a) (t b)) (List.finRange n)
              have hnd : reps.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)
              rw [List.pairwise_map]; refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
              have hle1 : t reps[i] ≤ t reps[j] := by simpa using List.pairwise_iff_getElem.mp hp i j hi hj hij
              have hne1 : t reps[i] ≠ t reps[j] := fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp (hinj h))
              exact not_le.mp fun h => (not_le.mpr (lt_of_le_of_ne hle1 hne1)) ((ho _ _).mpr h)
            have hmem (t' : Fin n → ℝ) (z : E' l × ℝ) :
                z ∈ reps.map (fun i => (e i, t' i)) ↔ z.2 ∈ clock' e t' z.1 := by
              simp only [List.mem_map, reps, (List.mergeSort_perm _ _).mem_iff, List.mem_finRange, true_and,
                clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
              constructor
              · rintro ⟨i, rfl⟩; exact ⟨i, rfl, rfl⟩
              · rintro ⟨i, hei, hti⟩; exact ⟨i, Prod.ext hei hti⟩
            rw [perm'_eq_of_strict_list _ _ (hpw hex.choose hex.choose_spec.1 fun i j => by
                have h := congrFun hex.choose_spec.2 (i, j)
                dsimp [ord] at h
                exact (decide_eq_decide.mp h).symm) (hmem hex.choose),
                perm'_eq_of_strict_list _ _ (hpw t hinj fun _ _ => Iff.rfl) (hmem t)]
            simp only [List.foldl_map]
          simp only [wt'_eq_weight, hpeq]
        have hbd_perm (G : Equiv.Perm (X' l) → ℝ) (hG : ∀ σ, |G σ| ≤ 1) :
            IntegrableOn (fun t : Fin n → ℝ => wt' 0 (clock' e t) * G (perm' (clock' e t)))
              (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) volume :=
          IntegrableOn.of_bound (by rw [Real.volume_Icc_pi]; simp)
            (hmeas_perm G).aestronglyMeasurable ((2 : ℝ) ^ V' l)
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt'_pos 0 _)]
              have hw : wt' 0 (clock' e t) ≤ (2 : ℝ) ^ V' l := by
                have := wt'_le_bound 0 (clock' e t); simpa [Real.cosh_zero] using this
              calc wt' 0 (clock' e t) * |G _| ≤ (2 : ℝ) ^ V' l * 1 := mul_le_mul hw (hG _) (abs_nonneg _) (by positivity)
                _ = (2 : ℝ) ^ V' l := mul_one _)
        have hfeq1 (w : W' l) :
            (if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop)|
              then (1 : ℝ) else 0) =
            (if ε * (V' l : ℝ) < |∑ x : X' l, coeff x * (FTOD.FLC.long (k' + 1) (perm' w) x - L)|
              then (1 : ℝ) else 0) :=
          if_congr (iff_of_eq (congrArg (fun r : ℝ => ε * (V' l : ℝ) < |r|) (Finset.sum_congr rfl fun x _ => by
            rw [hc_eq x]; dsimp [read', FTOD.FLC.long]
            rw [if_congr (long_iff_alive w x (k' + 1)) rfl rfl]))) rfl rfl
        simp_rw [hfeq1]
        exact MeasureTheory.setIntegral_mono_on
          (hbd_perm (fun σ => if ε * (V' l : ℝ) < |∑ x : X' l, coeff x * (FTOD.FLC.long (k' + 1) σ x - L)| then 1 else 0)
            (fun _ => by split_ifs <;> norm_num))
          (hbd_perm (fun σ => if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x * (FTOD.FLC.long (k' + 1) σ x - FTOD.av l β (fun τ => FTOD.FLC.long (k' + 1) τ 0))| then 1 else 0)
            (fun _ => by split_ifs <;> norm_num))
          measurableSet_Icc fun t _ => mul_le_mul_of_nonneg_left (by rw [← hfeq1]; exact hdom _) (wt'_pos 0 _).le
      have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := raw'_one_pos hβ 0
      have hstep1 : av' l β 0 (fun w =>
            if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (read' S (some (k' + 1)) (F x) l x w - Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) (F x) l' 0)) atTop)|
              then 1 else 0) ≤
          av' l β 0 (fun w =>
            if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0))|
              then 1 else 0) := div_le_div_of_nonneg_right hle_raw hZ_pos.le
      have hstep2 : av' l β 0 (fun w =>
            if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (FTOD.FLC.long (k' + 1) (perm' w) x - FTOD.av l β (fun σ => FTOD.FLC.long (k' + 1) σ 0))|
              then 1 else 0) =
          FTOD.av l β (fun σ =>
            if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
                (FTOD.FLC.long (k' + 1) σ x - FTOD.av l β (fun τ => FTOD.FLC.long (k' + 1) τ 0))|
              then 1 else 0) :=
        av'_perm_eq_av l hβ (fun σ =>
          if ε / 2 * (V' l : ℝ) < |∑ x : X' l, coeff x *
              (FTOD.FLC.long (k' + 1) σ x - FTOD.av l β (fun τ => FTOD.FLC.long (k' + 1) τ 0))|
            then 1 else 0)
      exact hstep1.trans (hstep2.le.trans (hres l ((le_max_left N1 N2).trans hl) coeff hcoeff))
  | none =>
    let L₀ : ℕ := 2 * radOf S + 2
    let K_col : ℕ := (2 * L₀) ^ 3
    have hK_pos : (0 : ℝ) < (K_col : ℝ) := by
      exact_mod_cast (pow_pos (by dsimp [L₀]; omega : 0 < 2 * L₀) 3)
    let BS : ℕ := (nbhd S).card
    let η_bad : ℝ := ε / (8 * M)
    have hη_bad : 0 < η_bad := div_pos hε (mul_pos (by norm_num) hM)
    let lam_bad : ℝ := 2 * (K_col : ℝ) * (2 * β * (BS : ℝ) + 1) / η_bad
    let Cbias : ℝ := 2 * M * Real.exp (2 * β * (BS : ℝ)) * (2 * β * (BS : ℝ)) ^ 2
    let a1 : ℕ := ⌈48 * β⌉₊
    let a2 : ℕ := ⌈16 * Cbias / ε⌉₊
    let a3 : ℕ := ⌈Real.exp lam_bad * (2 * β * (BS : ℝ)) ^ 2⌉₊
    let d : ℕ := max (max a1 a2) a3
    let D : ℕ := d + 1
    have hD_pos : 0 < D := Nat.succ_pos d
    have hD_eq : (D : ℝ) = (d : ℝ) + 1 := by dsimp [D]; push_cast; rfl
    have hD_48 : 48 * β ≤ (D : ℝ) := by
      have h0 : 48 * β ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left a1 a2).trans (le_max_left (max a1 a2) a3))
      linarith
    have hD_bad : Real.exp lam_bad * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hD_pos)]
      have h0 : Real.exp lam_bad * (2 * β * (BS : ℝ)) ^ 2 ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max a1 a2) a3)
      linarith
    have hbias_le : Cbias / (D : ℝ) ≤ ε / 16 := by
      have h0 : 16 * Cbias / ε ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right a1 a2).trans (le_max_left (max a1 a2) a3))
      have h1 : 16 * Cbias / ε ≤ (D : ℝ) := by linarith
      rw [div_le_iff₀ (by exact_mod_cast hD_pos)]
      linarith [(div_le_iff₀ hε).mp h1]
    have hlim_U (s : Sig S D) (T : Finset (Fin D)) :
        ∃ L : ℝ, Tendsto (fun l => av' l β 0 (missClockW (ieSet S D s T) 0)) atTop (𝓝 L) :=
      missClockW_tendsto hβ d (by linarith : 48 * β ≤ (d : ℝ) + 1) (ieSet S D s T)
    choose L_U hL_U using hlim_U
    let K_ie : ℕ := ∑ s : Sig S D, (actOf s).powerset.card
    have hK_ie_pos : 0 < K_ie := by
      let s0 : Sig S D := fun _ => none
      exact (Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩).trans_le
        (Finset.single_le_sum (f := fun s : Sig S D => (actOf s).powerset.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s0))
    have hK_ie_posR : (0 : ℝ) < (K_ie : ℝ) := by exact_mod_cast hK_ie_pos
    let ε_ie : ℝ := ε / (16 * M * (K_ie : ℝ))
    have hε_ie : 0 < ε_ie := div_pos hε (mul_pos (mul_pos (by norm_num) hM) hK_ie_posR)
    have hN_ie (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) :
        ∃ Np : ℕ, ∀ l ≥ Np, |av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0) - L_U p.1 p.2.1| ≤ ε_ie := by
      obtain ⟨Np, hNp⟩ := Metric.tendsto_atTop.mp (hL_U p.1 p.2.1) ε_ie hε_ie
      refine ⟨Np, fun l hl => ?_⟩
      have h := hNp l hl
      rw [Real.dist_eq] at h; exact h.le
    choose N_ie hN_ie_bd using hN_ie
    let ε_miss : ℝ := ε / (4 * M * (K_ie : ℝ))
    have hε_miss : 0 < ε_miss := div_pos hε (mul_pos (mul_pos (by norm_num) hM) hK_ie_posR)
    have htail_ie (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) :
        ∃ (cp : ℝ) (Np : ℕ), 0 < cp ∧ ∀ l ≥ Np, ∀ a : X' l → ℝ, (∀ x, |a x| ≤ 1) →
          av' l β 0 (fun w =>
            if ε_miss * (V' l : ℝ) < |∑ x : X' l, a x * (missClockW (ieSet S D p.1 p.2.1) x w -
                av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))|
            then 1 else 0) ≤ Real.exp (-cp * (V' l : ℝ)) :=
      FCCC.MB.missClockW_tail hD_pos (ieSet S D p.1 p.2.1) hβ hε_miss
    choose c_ie N_tie hc_ie htail_ie_bd using htail_ie
    let c_hoeff : ℝ := min ((ε / (4 * (K_col : ℝ))) ^ 2 / (16 * M ^ 2)) ((ε / (4 * (K_col : ℝ))) / (4 * M))
    have hc_hoeff : 0 < c_hoeff :=
      lt_min (div_pos (pow_pos (div_pos hε (mul_pos (show (0 : ℝ) < 4 by norm_num) hK_pos)) 2) (mul_pos (by norm_num) (pow_pos hM 2)))
        (div_pos (div_pos hε (mul_pos (show (0 : ℝ) < 4 by norm_num) hK_pos)) (mul_pos (by norm_num) hM))
    let p0 : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset} :=
      ⟨fun _ => none, ⟨∅, Finset.empty_mem_powerset _⟩⟩
    have hp_ne : (Finset.univ : Finset ((s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset})).Nonempty :=
      ⟨p0, Finset.mem_univ p0⟩
    let c_min : ℝ := min (min c_hoeff 1) (Finset.univ.inf' hp_ne c_ie)
    have hc_min : 0 < c_min := by
      refine lt_min (lt_min hc_hoeff zero_lt_one) ?_
      rw [Finset.lt_inf'_iff hp_ne]; intro p _; exact hc_ie p
    let C_tot : ℝ := 2 * (K_col : ℝ) + (K_col : ℝ) + (K_ie : ℝ)
    have hC_tot : 0 < C_tot := add_pos (add_pos (mul_pos (by norm_num) hK_pos) hK_pos) hK_ie_posR
    let N_abs : ℕ := ⌈(Real.log C_tot) / (c_min / 2)⌉₊ + 1
    let N_all : ℕ := max (max L₀ N_abs) (max (Finset.univ.sup N_ie) (Finset.univ.sup N_tie))
    refine ⟨c_min / 2, N_all, half_pos hc_min, fun l hl F hF coeff hcoeff => ?_⟩
    have hl_L0 : L₀ ≤ l + 3 := by have := (le_max_left _ _).trans ((le_max_left _ _).trans hl); omega
    have hl_rad : 2 * radOf S < l + 3 := by dsimp [L₀] at hl_L0; omega
    have hl_abs : N_abs ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
    have hl_Nie : ∀ p, N_ie p ≤ l := fun p =>
      (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hl))
    have hl_Ntie : ∀ p, N_tie p ≤ l := fun p =>
      (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
    have hcen_approx (x : X' l) :
        |∑ s : Sig S D, condMean S D (F x) s * av' l β 0 (missSig S D s 0) -
          Filter.limsup (fun l' => av' l' β 0 (fun w => F x (FCCC.CB7.view' S 0 w))) atTop| ≤ ε / 4 :=
      none_cen_approx hβ hM hε hD_pos hl_rad Cbias rfl hbias_le L_U N_ie hN_ie_bd hl_Nie (F x) (hF x).1 (hF x).2
    have hL0_pos : 0 < L₀ := by dsimp [L₀]; omega
    let Ccol (col : Fin 3 → Fin (2 * L₀)) : Finset (X' l) :=
      Finset.univ.filter fun x : X' l => colorMod L₀ l hL0_pos x = col
    let Icol (col : Fin 3 → Fin (2 * L₀)) (w : W' l) : ℝ :=
      if (ε / (4 * (K_col : ℝ))) * (V' l : ℝ) < |∑ x ∈ Ccol col, Yfun S D (F x) (coeff x) x w| then 1 else 0
    let Ibad (w : W' l) : ℝ :=
      if η_bad * (V' l : ℝ) ≤ ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ) then 1 else 0
    let Iie (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) (w : W' l) : ℝ :=
      if ε_miss * (V' l : ℝ) < |∑ x : X' l, (coeff x * condMean S D (F x) p.1 / M) *
          (missClockW (ieSet S D p.1 p.2.1) x w - av' l β 0 (missClockW (ieSet S D p.1 p.2.1) 0))|
      then 1 else 0
    let Itgt (w : W' l) : ℝ :=
      if ε * (V' l : ℝ) < |∑ x : X' l, coeff x *
          (F x (FCCC.CB7.view' S x w) - Filter.limsup (fun l' => av' l' β 0 (fun w' => F x (FCCC.CB7.view' S 0 w'))) atTop)|
      then 1 else 0
    have hpt (w : W' l) : Itgt w ≤ (∑ col, Icol col w) + Ibad w + ∑ p, Iie p w :=
      none_pt_le hD_pos hM hε L₀ hL0_pos F hF coeff hcoeff
        (fun x => Filter.limsup (fun l' => av' l' β 0 (fun w' => F x (FCCC.CB7.view' S 0 w'))) atTop)
        hcen_approx w
    -- Measurability / PoisBd of every indicator
    have hIcol_bd (col : Fin 3 → Fin (2 * L₀)) : PoisBd (Icol col) :=
      poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Icol]; split_ifs <;> norm_num) fun n e =>
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun x _ => (poisBd_Yfun S hD_pos hM.le (hF x).1 (hF x).2 (hcoeff x) x).2 n e)))
          measurable_const measurable_const
    have hIbad_bd : PoisBd Ibad :=
      poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Ibad]; split_ifs <;> norm_num) fun n e => by
        have heq : (fun t : Fin n → ℝ => ((Finset.univ.filter fun x : X' l => BadD S (D := D) x (clock' e t)).card : ℝ)) =
            fun t => ∑ x : X' l, if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0 := by
          funext t; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Measurable.ite (measurableSet_le measurable_const (heq ▸ Finset.measurable_sum _ fun x _ =>
          (poisBd_badD_ind S (D := D) x).2 n e)) measurable_const measurable_const
    have hIie_bd (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) : PoisBd (Iie p) :=
      poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Iie]; split_ifs <;> norm_num) fun n e =>
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun x _ => measurable_const.mul
            (((poisBd_missClockW (ieSet S D p.1 p.2.1) x).2 n e).sub measurable_const))))
          measurable_const measurable_const
    have hItgt_bd : PoisBd Itgt :=
      poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Itgt]; split_ifs <;> norm_num) fun n e =>
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun x _ => measurable_const.mul
            (((hF x).1.comp (measurable_view'_clock S x e)).sub measurable_const))))
          measurable_const measurable_const
    have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := raw'_one_pos hβ 0
    have hsum_bd : PoisBd (fun w => (∑ col, Icol col w) + Ibad w + ∑ p, Iie p w) := by
      have hs1 : PoisBd (fun w => ∑ col, Icol col w) :=
        poisBd_of_bdd (K_col : ℝ) hK_pos.le (fun w => by
          calc _ ≤ ∑ _ : Fin 3 → Fin (2 * L₀), (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => by dsimp [Icol]; split_ifs <;> norm_num)
            _ = (K_col : ℝ) := by simp [K_col])
          (fun n e => Finset.measurable_sum _ fun col _ => (hIcol_bd col).2 n e)
      have hs2 : PoisBd (fun w => ∑ p, Iie p w) :=
        poisBd_of_bdd (K_ie : ℝ) hK_ie_posR.le (fun w => by
          calc _ ≤ ∑ _ : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}, (1 : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by dsimp [Iie]; split_ifs <;> norm_num)
            _ = (K_ie : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact_mod_cast (by rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun s _ => by rw [Fintype.card_coe]) )
          (fun n e => Finset.measurable_sum _ fun p _ => (hIie_bd p).2 n e)
      exact poisBd_add (poisBd_add hs1 hIbad_bd) hs2
    have hmono : av' l β 0 Itgt ≤ (∑ col, av' l β 0 (Icol col)) + av' l β 0 Ibad + ∑ p, av' l β 0 (Iie p) := by
      dsimp [av']
      have h1 : raw' l β 0 Itgt ≤ raw' l β 0 (fun w => (∑ col, Icol col w) + Ibad w + ∑ p, Iie p w) := by
        rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
        exact poisEW_mono (A := Finset.univ) zero_le_one hβ.le
          (poisBd_mul (poisBd_wtA 0) hItgt_bd) (poisBd_mul (poisBd_wtA 0) hsum_bd)
          fun w => mul_le_mul_of_nonneg_left (hpt w) (wtA_pos 0 w).le
      have h2 := raw'_finset_sum hβ.le Finset.univ Icol fun col _ => hIcol_bd col
      have h3 := raw'_finset_sum hβ.le Finset.univ Iie fun p _ => hIie_bd p
      have hs1_bd : PoisBd (fun w => ∑ col, Icol col w) :=
        poisBd_of_bdd (K_col : ℝ) hK_pos.le (fun w => by
          calc _ ≤ ∑ _ : Fin 3 → Fin (2 * L₀), (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => by dsimp [Icol]; split_ifs <;> norm_num)
            _ = (K_col : ℝ) := by simp [K_col])
          (fun n e => Finset.measurable_sum _ fun col _ => (hIcol_bd col).2 n e)
      have hs2_bd : PoisBd (fun w => ∑ p, Iie p w) :=
        poisBd_of_bdd (K_ie : ℝ) hK_ie_posR.le (fun w => by
          calc _ ≤ ∑ _ : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}, (1 : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by dsimp [Iie]; split_ifs <;> norm_num)
            _ = (K_ie : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact_mod_cast (by rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun s _ => by rw [Fintype.card_coe]))
          (fun n e => Finset.measurable_sum _ fun p _ => (hIie_bd p).2 n e)
      have hsplit : raw' l β 0 (fun w => (∑ col, Icol col w) + Ibad w + ∑ p, Iie p w) =
          (∑ col, raw' l β 0 (Icol col)) + raw' l β 0 Ibad + ∑ p, raw' l β 0 (Iie p) := by
        rw [raw'_eq_poisEW_wtA]
        rw [show (fun w => wtA 0 w * ((∑ col, Icol col w) + Ibad w + ∑ p, Iie p w)) =
            fun w => (wtA 0 w * ∑ col, Icol col w + wtA 0 w * Ibad w) + wtA 0 w * ∑ p, Iie p w
            from funext fun w => by ring]
        rw [poisEW_add Finset.univ zero_le_one
              (poisBd_add (poisBd_mul (poisBd_wtA 0) hs1_bd) (poisBd_mul (poisBd_wtA 0) hIbad_bd))
              (poisBd_mul (poisBd_wtA 0) hs2_bd),
            poisEW_add Finset.univ zero_le_one
              (poisBd_mul (poisBd_wtA 0) hs1_bd) (poisBd_mul (poisBd_wtA 0) hIbad_bd),
            ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, h2, h3]
      rw [hsplit] at h1
      calc _ ≤ ((∑ col, raw' l β 0 (Icol col)) + raw' l β 0 Ibad + ∑ p, raw' l β 0 (Iie p)) / raw' l β 0 (fun _ => 1) :=
            div_le_div_of_nonneg_right h1 hZ_pos.le
        _ = _ := by rw [add_div, add_div, Finset.sum_div, Finset.sum_div]
    -- Bound each term by `C_i * exp(-c_min * V' l)`
    have hcol_le (col : Fin 3 → Fin (2 * L₀)) : av' l β 0 (Icol col) ≤ 2 * Real.exp (-c_min * (V' l : ℝ)) := by
      have hdisj_c : ((Ccol col : Finset (X' l)) : Set (X' l)).PairwiseDisjoint fun x => (nbhd S).image (shiftE x) := by
        intro x1 h1 x2 h2 hne
        exact colorMod_disjoint_nbhd S L₀ rfl hl_L0 hne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      have h1 := hoeffding_color_tail S hD_pos hl_L0 (Ccol col) hdisj_c hM hβ (div_pos hε (mul_pos (show (0 : ℝ) < 4 by norm_num) hK_pos))
        (V := (V' l : ℝ))
        (by exact_mod_cast (Finset.card_le_univ (Ccol col)).trans_eq (by simp [X', V', ZMod.card]))
        (fun x => (hF x).1) (fun x z => (hF x).2 z) coeff hcoeff
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) (Nat.cast_nonneg _))) (by norm_num))
    have hbad_le : av' l β 0 Ibad ≤ (K_col : ℝ) * Real.exp (-c_min * (V' l : ℝ)) := by
      have h1 := bad_sum_tail S hβ hη_bad D hD_pos hD_bad l hl_L0
      have hmin1 : c_min ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hVnn : (0 : ℝ) ≤ (V' l : ℝ) := Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_right hmin1 hVnn])) hK_pos.le)
    have hie_le (p : (s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) :
        av' l β 0 (Iie p) ≤ Real.exp (-c_min * (V' l : ℝ)) := by
      have hcoef_bd (x : X' l) : |coeff x * condMean S D (F x) p.1 / M| ≤ 1 := by
        rw [abs_div, abs_of_pos hM, abs_mul, div_le_one hM]
        calc _ ≤ 1 * M := mul_le_mul (hcoeff x) (abs_condMean_le hD_pos hM.le (hF x).1 (hF x).2 p.1) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      have h1 := htail_ie_bd p l (hl_Ntie p) (fun x => coeff x * condMean S D (F x) p.1 / M) hcoef_bd
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg ((min_le_right _ _).trans (Finset.inf'_le c_ie (Finset.mem_univ p)))) (Nat.cast_nonneg _)))
    have hsum_le : (∑ col, av' l β 0 (Icol col)) + av' l β 0 Ibad + ∑ p, av' l β 0 (Iie p) ≤
        C_tot * Real.exp (-c_min * (V' l : ℝ)) := by
      have h1 := Finset.sum_le_sum fun col (_ : col ∈ Finset.univ) => hcol_le col
      have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hie_le p
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h3
      have hc1 : ((Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).card : ℝ) = (K_col : ℝ) := by simp [K_col]
      have hc3 : ((Finset.univ : Finset ((s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset})).card : ℝ) =
          (K_ie : ℝ) := by
        exact_mod_cast (by rw [Finset.card_univ, Fintype.card_sigma]; exact Finset.sum_congr rfl fun s _ => by rw [Fintype.card_coe])
      dsimp [C_tot]; rw [show ((Fintype.card (Fin 3 → Fin (2 * L₀)) : ℕ) : ℝ) = (K_col : ℝ) from by simp [K_col]] at h1
      rw [show ((Fintype.card ((s : Sig S D) × {T : Finset (Fin D) // T ∈ (actOf s).powerset}) : ℕ) : ℝ) = (K_ie : ℝ) from hc3] at h3
      linarith
    have habs_exp : C_tot ≤ Real.exp ((c_min / 2) * (V' l : ℝ)) := by
      have hlog : Real.log C_tot / (c_min / 2) ≤ (l : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.log C_tot / (c_min / 2)⌉₊ ≤ l))
      have hl_V : (l : ℝ) ≤ (V' l : ℝ) := by
        exact_mod_cast (calc l ≤ l + 3 := by omega
          _ ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) (l + 3))
      have h1 : Real.log C_tot ≤ (c_min / 2) * (V' l : ℝ) := by
        have h0 := (div_le_iff₀ (half_pos hc_min)).mp hlog
        rw [mul_comm] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left hl_V (half_pos hc_min).le)
      rw [← Real.exp_log hC_tot]; exact Real.exp_le_exp.mpr h1
    calc av' l β 0 Itgt ≤ C_tot * Real.exp (-c_min * (V' l : ℝ)) := hmono.trans hsum_le
      _ ≤ Real.exp ((c_min / 2) * (V' l : ℝ)) * Real.exp (-c_min * (V' l : ℝ)) :=
          mul_le_mul_of_nonneg_right habs_exp (Real.exp_pos _).le
      _ = Real.exp (-(c_min / 2) * (V' l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

-- ============================================================================
-- Section 4: Full theorem (all 3 conjuncts) at `(a l, b l)`
-- ============================================================================


end FCCC.Asm
end
