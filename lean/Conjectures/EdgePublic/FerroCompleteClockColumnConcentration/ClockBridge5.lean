import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge4

noncomputable section
namespace FCCC.CB5

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4
open scoped Classical Topology

private lemma vol_Icc_const {n : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
    (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) =
      ENNReal.ofReal ((hi - lo) ^ n) := by
  rw [Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr h)]

private lemma vol_bad_times_general (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by
    ext t; simp
  rw [h]
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => volume_diag_zero hij

private lemma vol_eq_const_zero (n : ℕ) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = ⋃ i : Fin n, {t : Fin n → ℝ | t i = c} := by
    ext t; simp
  rw [h]; exact measure_iUnion_null fun i => volume_hyperplane_zero i c

-- ============================================================================
-- Section 1: Exact-measurable version of wt' on collision-free clocks
-- ============================================================================

def noEdgeTie {l : ℕ} (w : W' l) : Prop :=
  ∀ e1 e2 : E' l, ∀ t1 ∈ w e1, ∀ t2 ∈ w e2, t1 = t2 → e1 = e2

def wtA {l : ℕ} (b : ℝ) (w : W' l) : ℝ :=
  if noEdgeTie w then wt' b w else 1

lemma noEdgeTie_clock'_of_inj {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) : noEdgeTie (clock' e t) := by
  intro e1 e2 t1 ht1 t2 ht2 heq
  simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  obtain ⟨i1, hi1, rfl⟩ := ht1
  obtain ⟨i2, hi2, rfl⟩ := ht2
  have := hinj heq; subst this; rw [← hi1, hi2]

lemma wtA_eq_wt'_of_inj {l n : ℕ} (b : ℝ) (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) : wtA b (clock' e t) = wt' b (clock' e t) :=
  ite_eq_left (noEdgeTie_clock'_of_inj e t hinj)

lemma wtA_pos {l : ℕ} (b : ℝ) (w : W' l) : 0 < wtA b w := by
  dsimp [wtA]; split_ifs
  · exact wt'_pos b w
  · norm_num

lemma wtA_le_bound {l : ℕ} (b : ℝ) (w : W' l) :
    wtA b w ≤ (2 * Real.exp (|b| / 2)) ^ V' l := by
  dsimp [wtA]; split_ifs
  · exact wt'_le_bound b w
  · have h1 : (1 : ℝ) ≤ 2 * Real.exp (|b| / 2) := by
      have := Real.one_le_exp (show 0 ≤ |b| / 2 by positivity); linarith
    exact one_le_pow₀ h1

lemma raw'_eq_poisEW_wtA {l : ℕ} (a b : ℝ) (F : W' l → ℝ) :
    raw' l a b F = poisEW Finset.univ 0 1 a (fun w => wtA b w * F w) := by
  dsimp [raw', poisEW]
  refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  have hvac : ∀ i : Fin n, e i ∈ (Finset.univ : Finset (E' l)) := fun _ => Finset.mem_univ _
  rw [show (if ∀ i : Fin n, e i ∈ (Finset.univ : Finset (E' l)) then
      ∫ t in Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1), wtA b (clock' e t) * F (clock' e t)
      else 0) =
    ∫ t in Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1), wtA b (clock' e t) * F (clock' e t) from by
      simp only [Finset.mem_univ, implies_true, ↓reduceIte]]
  refine MeasureTheory.integral_congr_ae (ae_restrict_of_ae
    (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht => ?_))
  have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
  dsimp only
  rw [wtA_eq_wt'_of_inj b e t hinj]

private lemma list_eq_of_sorted_nodup_eq_set {α : Type*} (key : α → ℝ) {L1 L2 : List α}
    (hs1 : L1.Pairwise fun a b => key a < key b)
    (hs2 : L2.Pairwise fun a b => key a < key b)
    (hmem : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b bs => have := (hmem b).mpr (List.mem_cons_self ..); simp at this
  | cons a as ih =>
    cases L2 with
    | nil => have := (hmem a).mp (List.mem_cons_self ..); simp at this
    | cons b bs =>
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb1 : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha2 with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb_as
          · rfl
          · have h1 : key b < key a := List.rel_of_pairwise_cons hs2 ha_bs
            have h2 : key a < key b := List.rel_of_pairwise_cons hs1 hb_as
            linarith
      subst hab
      refine congrArg (a :: ·) (ih hs1.of_cons hs2.of_cons fun x => ?_)
      constructor
      · intro hx
        have := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp this with rfl | h
        · exfalso; have := List.rel_of_pairwise_cons hs1 hx; linarith
        · exact h
      · intro hx
        have := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp this with rfl | h
        · exfalso; have := List.rel_of_pairwise_cons hs2 hx; linarith
        · exact h

private lemma perm'_eq_of_strict_list {l : ℕ} (w : W' l) (L : List (E' l × ℝ))
    (hs : L.Pairwise fun a b => a.2 < b.2)
    (hmem : ∀ z : E' l × ℝ, z ∈ L ↔ z.2 ∈ w z.1) :
    perm' w = L.foldl (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1 := by
  dsimp [perm']
  let A := (Finset.univ : Finset (E' l)).biUnion fun e => (w e).image fun t => (e, t)
  have hL_eq : A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)) = L := by
    refine list_eq_of_sorted_nodup_eq_set Prod.snd ?_ hs ?_
    · have hp := List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A.toList
      have hnd : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))).Nodup :=
        (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList A)
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      have hle : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[i].2 ≤
          (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[j].2 := by
        have := List.pairwise_iff_getElem.mp hp i j hi hj hij
        simpa using this
      have hne : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[i] ≠
          (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[j] :=
        fun he => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp he)
      refine lt_of_le_of_ne hle fun he2 => hne ?_
      have hm1 : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[i] ∈ L := by
        have h1 : _ ∈ A.toList := (List.mergeSort_perm _ _).subset (List.getElem_mem hi)
        obtain ⟨e', _, he'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp h1)
        obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp he'
        rw [hmem, ← heq]; exact ht'
      have hm2 : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)))[j] ∈ L := by
        have h2 : _ ∈ A.toList := (List.mergeSort_perm _ _).subset (List.getElem_mem hj)
        obtain ⟨e', _, he'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp h2)
        obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp he'
        rw [hmem, ← heq]; exact ht'
      obtain ⟨i1, hi1, h1eq⟩ := List.getElem_of_mem hm1
      obtain ⟨i2, hi2, h2eq⟩ := List.getElem_of_mem hm2
      have hi_eq : i1 = i2 := by
        rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
        · exfalso; have := List.pairwise_iff_getElem.mp hs i1 i2 hi1 hi2 hlt
          rw [h1eq, h2eq] at this; linarith
        · rfl
        · exfalso; have := List.pairwise_iff_getElem.mp hs i2 i1 hi2 hi1 hgt
          rw [h1eq, h2eq] at this; linarith
      subst hi_eq; rw [← h1eq, h2eq]
    · intro z
      rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, hmem]
      simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e', t', ht', rfl⟩; exact ht'
      · intro ht'; exact ⟨z.1, z.2, ht', rfl⟩
  exact congrArg (fun M : List (E' l × ℝ) =>
    M.foldl (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1) hL_eq

lemma poisBd_wtA {l : ℕ} (b : ℝ) : PoisBd (wtA (l := l) b) := by
  refine ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w => by
    rw [one_pow, mul_one, abs_of_pos (wtA_pos b w)]; exact wtA_le_bound b w⟩, fun n e => ?_⟩
  let ord (t : Fin n → ℝ) : Fin n × Fin n → Bool := fun p => decide (t p.1 ≤ t p.2)
  have hord_m : Measurable ord := by
    refine measurable_pi_iff.mpr fun p => ?_
    refine measurable_to_countable' fun c => ?_
    cases c
    · have : (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {false} = {t | t p.2 < t p.1} := by
        ext t; simp [not_le]
      rw [this]; exact measurableSet_lt (measurable_pi_apply p.2) (measurable_pi_apply p.1)
    · have : (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {true} = {t | t p.1 ≤ t p.2} := by
        ext t; simp
      rw [this]; exact measurableSet_le (measurable_pi_apply p.1) (measurable_pi_apply p.2)
  have hfac : ∀ t1 t2 : Fin n → ℝ, ord t1 = ord t2 → wtA b (clock' e t1) = wtA b (clock' e t2) := by
    intro t1 t2 ho
    have hle (i j : Fin n) : t1 i ≤ t1 j ↔ t2 i ≤ t2 j := by
      have := congrFun ho (i, j); simpa [ord] using this
    have heq (i j : Fin n) : t1 i = t1 j ↔ t2 i = t2 j := by
      rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
    have hlt (i j : Fin n) : t1 i < t1 j ↔ t2 i < t2 j := by
      rw [← not_le, ← not_le, hle]
    have hnt : noEdgeTie (clock' e t1) ↔ noEdgeTie (clock' e t2) := by
      constructor
      · intro h e1 e2 u1 hu1 u2 hu2 hu
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
        exact h e1 e2 (t1 i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
          (t1 i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
          ((heq i1 i2).mpr hu)
      · intro h e1 e2 u1 hu1 u2 hu2 hu
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
        exact h e1 e2 (t2 i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
          (t2 i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
          ((heq i1 i2).mp hu)
    dsimp [wtA]
    by_cases h1 : noEdgeTie (clock' e t1)
    · rw [ite_eq_left h1, ite_eq_left (hnt.mp h1)]
      -- Build strictly increasing representative index list from Fin n sorted by t1
      let reps : List (Fin n) :=
        ((List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j)).mergeSort
          (fun i j => decide (t1 i ≤ t1 j))
      have hrep_pw (t : Fin n → ℝ) (ht : ∀ i j, t1 i ≤ t1 j ↔ t i ≤ t j) :
          (reps.map fun i => (e i, t i)).Pairwise fun a b => a.2 < b.2 := by
        have hp := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t1 i ≤ t1 j))
          (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
          (by intro a b; simpa [decide_eq_true_eq] using le_total (t1 a) (t1 b))
          ((List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j))
        have hnd : reps.Nodup :=
          (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
        rw [List.pairwise_map]
        refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
        have hle1 : t1 reps[a] ≤ t1 reps[b] := by
          have := List.pairwise_iff_getElem.mp hp a b ha hb hab
          simpa using this
        have hne_idx : reps[a] ≠ reps[b] :=
          fun he => (Nat.ne_of_lt hab) ((List.Nodup.getElem_inj_iff hnd).mp he)
        have hmin_a : ∀ j, t1 j = t1 reps[a] → reps[a] ≤ j := by
          have hm : reps[a] ∈ (List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j) :=
            (List.mergeSort_perm _ _).subset (List.getElem_mem ha)
          simpa using (List.mem_filter.mp hm).2
        have hmin_b : ∀ j, t1 j = t1 reps[b] → reps[b] ≤ j := by
          have hm : reps[b] ∈ (List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j) :=
            (List.mergeSort_perm _ _).subset (List.getElem_mem hb)
          simpa using (List.mem_filter.mp hm).2
        have hne_t : t1 reps[a] ≠ t1 reps[b] := fun he =>
          hne_idx (le_antisymm (hmin_a _ he.symm) (hmin_b _ he))
        have hlt1 : t1 reps[a] < t1 reps[b] := lt_of_le_of_ne hle1 hne_t
        exact not_le.mp (fun h => (not_le.mpr hlt1) ((ht _ _).mpr h))
      have hrep_mem (t : Fin n → ℝ) (ht : ∀ i j, t1 i = t1 j ↔ t i = t j)
          (hnt' : noEdgeTie (clock' e t)) (z : E' l × ℝ) :
          z ∈ reps.map (fun i => (e i, t i)) ↔ z.2 ∈ clock' e t z.1 := by
        simp only [List.mem_map, clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl, rfl⟩
        · rintro ⟨i, hei, hti⟩
          let S := Finset.univ.filter fun j : Fin n => t1 j = t1 i
          have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let i0 := S.min' hSne
          have hi0_eq : t1 i0 = t1 i := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hi0_min : ∀ j, t1 j = t1 i0 → i0 ≤ j := fun j hj =>
            Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hi0_eq⟩)
          have hi0_mem : i0 ∈ reps := by
            rw [(List.mergeSort_perm _ _).mem_iff]
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact hi0_min
          have hti0 : t i0 = z.2 := ((ht i0 i).mp hi0_eq).trans hti
          have hei0 : e i0 = z.1 := hnt' (e i0) z.1 (t i0)
            (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i0, rfl, rfl⟩)
            z.2 (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hei, hti⟩)
            hti0
          exact ⟨i0, hi0_mem, Prod.ext hei0 hti0⟩
      have hp1 := perm'_eq_of_strict_list (clock' e t1) (reps.map fun i => (e i, t1 i))
        (hrep_pw t1 fun _ _ => Iff.rfl) (hrep_mem t1 (fun _ _ => Iff.rfl) h1)
      have hp2 := perm'_eq_of_strict_list (clock' e t2) (reps.map fun i => (e i, t2 i))
        (hrep_pw t2 hle) (hrep_mem t2 heq (hnt.mp h1))
      have hpeq : perm' (clock' e t1) = perm' (clock' e t2) := by
        rw [hp1, hp2]; simp only [List.foldl_map]
      rw [wt'_eq_weight, wt'_eq_weight, hpeq]
    · rw [ite_eq_right h1, ite_eq_right (mt hnt.mpr h1)]
  let pick (o : Fin n × Fin n → Bool) : ℝ :=
    if h : ∃ t : Fin n → ℝ, ord t = o then wtA b (clock' e h.choose) else 1
  have hcomp : (fun t : Fin n → ℝ => wtA b (clock' e t)) = pick ∘ ord := by
    funext t; dsimp [Function.comp_apply, pick]
    have hex : ∃ t' : Fin n → ℝ, ord t' = ord t := ⟨t, rfl⟩
    rw [dif_pos hex]
    exact hfac t hex.choose hex.choose_spec.symm
  rw [hcomp]
  exact (measurable_of_finite pick).comp hord_m

-- ============================================================================
-- Section 2: `poisEW` time-window splitting, product over disjoint sets/slices
-- ============================================================================

lemma poisEW_split_time {l : ℕ} (A : Finset (E' l)) {lo mid hi a : ℝ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (ha : 0 ≤ a) {G : W' l → ℝ} (hG : PoisBd G) :
    poisEW A lo hi a G =
      poisEW A lo mid a (fun w1 => poisEW A mid hi a (fun w2 => G (mergeW w1 w2))) := by
  let f (n1 n2 : ℕ) : ℝ :=
    ((a / 2) ^ n1 / (n1.factorial : ℝ)) * ((a / 2) ^ n2 / (n2.factorial : ℝ)) *
      ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2))
        else 0
  have hlo : lo ≤ hi := h1.trans h2
  have hbd_box {n1 n2 : ℕ} {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 1 ≤ C)
      (hbd : ∀ w, |G w| ≤ B₀ * C ^ tickCount Finset.univ w)
      (hmeas : ∀ m (e : Fin m → E' l), Measurable (fun t => G (clock' e t)))
      (e1 : Fin n1 → E' l) (e2 : Fin n2 → E' l) :
      |∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
        ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
          G (mergeW (clock' e1 t1) (clock' e2 t2))| ≤
      B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2 := by
    have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid)) ≠ ⊤ := by
      rw [vol_Icc_const h1]; exact ENNReal.ofReal_ne_top
    have hfin2 : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi)) ≠ ⊤ := by
      rw [vol_Icc_const h2]; exact ENNReal.ofReal_ne_top
    have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
        G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
      have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
          fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
        funext fun p => by rw [clock'_append]
      rw [this]
      exact (hmeas _ _).comp (continuous_pi fun i => by
        induction i using Fin.addCases with
        | left j =>
          have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
              fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
          rw [hf]; exact (continuous_apply j).comp continuous_fst
        | right j =>
          have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
              fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
          rw [hf]; exact (continuous_apply j).comp continuous_snd).measurable
    have hae1 : ∀ᵐ t1 ∂volume.restrict (Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid)),
        ‖∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
          G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ B₀ * C ^ n1 * C ^ n2 * (hi - mid) ^ n2 :=
      ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => by
        have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
        have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
          ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
            refine (hbd _).trans ?_
            have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
              rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
            rw [mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
           fun m e2' => by
             have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                 fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
               funext fun t2 => by rw [clock'_append]
             rw [this]
             exact (hmeas _ _).comp (continuous_pi fun i => by
               induction i using Fin.addCases with
               | left i0 =>
                 have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.castAdd m i0)) = fun _ => t1 i0 :=
                   funext fun t2 => Fin.append_left t1 t2 i0
                 rw [hf]; exact continuous_const
               | right j =>
                 have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j)) = fun t2 => t2 j :=
                   funext fun t2 => Fin.append_right t1 t2 j
                 rw [hf]; exact continuous_apply j).measurable⟩
        exact (MeasureTheory.norm_integral_le_integral_norm _).trans
          ((MeasureTheory.integral_mono_ae (integrable_pois_term (A := A) h2 hG2 (e := e2)).norm
            (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) hfin2)
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
              have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
              have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
              change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
              rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))).trans_eq (by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              vol_Icc_const h2, ENNReal.toReal_ofReal (by positivity)]; ring)))
    have hint1 := (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - mid) ^ n2) hfin1).mono'
      hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable hae1
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_ae hint1.norm
        (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - mid) ^ n2) hfin1)
        (hae1.mono fun _ ht => ht))).trans_eq (by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        vol_Icc_const h1, ENNReal.toReal_ofReal (by positivity)]; ring)
  have hf_sum : Summable (Function.uncurry f) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
    have hm1 := Real.summable_pow_div_factorial (|a| / 2 * C * (A.card : ℝ) * (mid - lo))
    have hm2 := Real.summable_pow_div_factorial (|a| / 2 * C * (A.card : ℝ) * (hi - mid))
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
      B₀ * ((|a| / 2 * C * (A.card : ℝ) * (mid - lo)) ^ p.1 / (p.1.factorial : ℝ)) *
           ((|a| / 2 * C * (A.card : ℝ) * (hi - mid)) ^ p.2 / (p.2.factorial : ℝ)))
      (by simpa [mul_assoc] using (hm1.mul_of_nonneg hm2 (fun _ => by positivity) (fun _ => by positivity)).mul_left B₀)
      fun ⟨n1, n2⟩ => ?_
    dsimp [Function.uncurry, f]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, show |(2 : ℝ)| = 2 by norm_num, Nat.abs_cast]
    have hcard (m : ℕ) : (Finset.univ.filter fun e : Fin m → E' l => ∀ i, e i ∈ A).card = A.card ^ m := by
      let e' : {e : Fin m → E' l // ∀ i, e i ∈ A} ≃ (Fin m → {x : E' l // x ∈ A}) :=
        { toFun := fun f i => ⟨f.val i, f.property i⟩, invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hsum_bd : |∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0| ≤
        (A.card : ℝ) ^ n1 * (A.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2) := by
      calc _ ≤ ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
              if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
                B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2 else 0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e1 _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e2 _ => ?_)
            split_ifs
            · exact hbd_box hB₀ hC hbd hmeas e1 e2
            · simp
        _ = ∑ e1 ∈ Finset.univ.filter (fun e1 : Fin n1 → E' l => ∀ i, e1 i ∈ A),
            ∑ e2 ∈ Finset.univ.filter (fun e2 : Fin n2 → E' l => ∀ j, e2 j ∈ A),
              B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e1 _ => ?_
            by_cases he1 : ∀ i, e1 i ∈ A
            · rw [ite_eq_left he1, Finset.sum_filter]
              exact Finset.sum_congr rfl fun e2 _ => by simp [he1]
            · rw [ite_eq_right he1]; simp [he1]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring
    calc ((|a| / 2) ^ n1 / (n1.factorial : ℝ)) * ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) * |∑ e1, ∑ e2, _|
        ≤ ((|a| / 2) ^ n1 / (n1.factorial : ℝ)) * ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) *
            ((A.card : ℝ) ^ n1 * (A.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  have hlhs : poisEW A lo hi a G = ∑' n : ℕ, ∑ n1 ∈ Finset.range (n + 1), f n1 (n - n1) := by
    dsimp [poisEW]; refine tsum_congr fun n => ?_
    have hint_box (e : Fin n → E' l) (he : ∀ i, e i ∈ A) :
        ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) =
        ∑ S : Finset (Fin n),
          ∫ t in (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin]))) ⁻¹'
            (Set.Icc (fun _ : Fin S.card => lo) (fun _ => mid) ×ˢ
             Set.Icc (fun _ : Fin (n - S.card) => mid) (fun _ => hi)), G (clock' e t) := by
      let box (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
        (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin]))) ⁻¹'
          (Set.Icc (fun _ : Fin S.card => lo) (fun _ => mid) ×ˢ
           Set.Icc (fun _ : Fin (n - S.card) => mid) (fun _ => hi))
      have hbox_eq (S : Finset (Fin n)) :
          box S = {t : Fin n → ℝ | (∀ i ∈ S, lo ≤ t i ∧ t i ≤ mid) ∧ (∀ i ∉ S, mid ≤ t i ∧ t i ≤ hi)} := by
        let eS := splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin])
        have hSc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        have heS_inl (i : Fin S.card) : eS.symm (Sum.inl i) ∈ S := by
          have h := eS.apply_symm_apply (Sum.inl i); by_contra hns
          have h2 : eS (eS.symm (Sum.inl i)) = Sum.inr ((Fintype.equivFinOfCardEq
            (show Fintype.card {a : Fin n // a ∉ S} = n - S.card by
              rw [card_subtype_not_mem, ← hSc, Finset.card_compl, Fintype.card_fin]))
            ⟨eS.symm (Sum.inl i), hns⟩) := by
            change eS ((Equiv.sumCompl (· ∈ S)) (Sum.inr ⟨eS.symm (Sum.inl i), hns⟩)) = _
            simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
          rw [h2] at h; cases h
        have heS_inr (j : Fin (n - S.card)) : eS.symm (Sum.inr j) ∉ S := by
          have h := eS.apply_symm_apply (Sum.inr j); intro hs
          have h2 : eS (eS.symm (Sum.inr j)) = Sum.inl ((Fintype.equivFinOfCardEq
            (show Fintype.card {a : Fin n // a ∈ S} = S.card by rw [Fintype.card_coe]))
            ⟨eS.symm (Sum.inr j), hs⟩) := by
            change eS ((Equiv.sumCompl (· ∈ S)) (Sum.inl ⟨eS.symm (Sum.inr j), hs⟩)) = _
            simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
          rw [h2] at h; cases h
        have hmem_inl (k : Fin n) (hk : k ∈ S) : ∃ i, eS k = Sum.inl i := by
          refine ⟨(Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∈ S} = S.card by
            rw [Fintype.card_coe])) ⟨k, hk⟩, ?_⟩
          change eS ((Equiv.sumCompl (· ∈ S)) (Sum.inl ⟨k, hk⟩)) = _
          simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
        have hmem_inr (k : Fin n) (hk : k ∉ S) : ∃ j, eS k = Sum.inr j := by
          refine ⟨(Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∉ S} = n - S.card by
            rw [card_subtype_not_mem, ← hSc, Finset.card_compl, Fintype.card_fin])) ⟨k, hk⟩, ?_⟩
          change eS ((Equiv.sumCompl (· ∈ S)) (Sum.inr ⟨k, hk⟩)) = _
          simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
        have ht1 (t : Fin n → ℝ) (i : Fin S.card) : (splitTimeEquiv eS t).1 i = t (eS.symm (Sum.inl i)) := by
          change Equiv.piCongrLeft (fun _ : Fin S.card ⊕ Fin (n - S.card) => ℝ) eS t (Sum.inl i) = _
          rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
        have ht2 (t : Fin n → ℝ) (j : Fin (n - S.card)) : (splitTimeEquiv eS t).2 j = t (eS.symm (Sum.inr j)) := by
          change Equiv.piCongrLeft (fun _ : Fin S.card ⊕ Fin (n - S.card) => ℝ) eS t (Sum.inr j) = _
          rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
        ext t; simp only [box, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def,
          Set.mem_ofPred_eq]
        simp only [show ∀ i : Fin S.card, (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin])) t).1 i =
            t (eS.symm (Sum.inl i)) from ht1 t,
          show ∀ j : Fin (n - S.card), (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin])) t).2 j =
            t (eS.symm (Sum.inr j)) from ht2 t]
        constructor
        · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
          exact ⟨fun k hk => by obtain ⟨i, hi⟩ := hmem_inl k hk
                                have := congrArg eS.symm hi; rw [Equiv.symm_apply_apply] at this
                                rw [this]; exact ⟨a1 i, a2 i⟩,
                 fun k hk => by obtain ⟨j, hj⟩ := hmem_inr k hk
                                have := congrArg eS.symm hj; rw [Equiv.symm_apply_apply] at this
                                rw [this]; exact ⟨b1 j, b2 j⟩⟩
        · rintro ⟨ha1, hb1⟩
          exact ⟨⟨fun i => (ha1 _ (heS_inl i)).1, fun i => (ha1 _ (heS_inl i)).2⟩,
                 ⟨fun j => (hb1 _ (heS_inr j)).1, fun j => (hb1 _ (heS_inr j)).2⟩⟩
      let box' (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
        {t : Fin n → ℝ | (∀ i ∈ S, lo ≤ t i ∧ t i < mid) ∧ (∀ i ∉ S, mid < t i ∧ t i ≤ hi)}
      have hdisj : Pairwise fun S1 S2 : Finset (Fin n) => Disjoint (box' S1) (box' S2) := by
        intro S1 S2 hne; rw [Set.disjoint_left]; intro t ht1 ht2
        apply hne; ext i; constructor
        · intro hi; by_contra hi2; linarith [(ht1.1 i hi).2, (ht2.2 i hi2).1]
        · intro hi; by_contra hi1; linarith [(ht2.1 i hi).2, (ht1.2 i hi1).1]
      have hmeas_b' (S : Finset (Fin n)) : MeasurableSet (box' S) := by
        have : box' S = (⋂ i ∈ S, {t | lo ≤ t i ∧ t i < mid}) ∩ (⋂ i ∈ Sᶜ, {t | mid < t i ∧ t i ≤ hi}) := by
          ext t; simp [box']
        rw [this]
        exact (Finset.measurableSet_biInter _ fun i _ =>
            (measurableSet_le measurable_const (measurable_pi_apply i)).inter
              (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter
          (Finset.measurableSet_biInter _ fun i _ =>
            (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
              (measurableSet_le (measurable_pi_apply i) measurable_const))
      have hae_b (S : Finset (Fin n)) : box S =ᵐ[volume] box' S := by
        refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_eq_const_zero n mid)) fun t ht => ?_
        have hnm (i : Fin n) : t i ≠ mid := fun h => ht ⟨i, h⟩
        rw [hbox_eq]; simp only [box', eq_iff_iff, Set.mem_setOf_eq]
        exact ⟨fun ⟨a1, b1⟩ => ⟨fun i hi => ⟨(a1 i hi).1, lt_of_le_of_ne (a1 i hi).2 (hnm i)⟩,
                                fun i hi => ⟨lt_of_le_of_ne (b1 i hi).1 (hnm i).symm, (b1 i hi).2⟩⟩,
               fun ⟨a1, b1⟩ => ⟨fun i hi => ⟨(a1 i hi).1, (a1 i hi).2.le⟩,
                                fun i hi => ⟨(b1 i hi).1.le, (b1 i hi).2⟩⟩⟩
      have hunion : Set.Icc (fun _ : Fin n => lo) (fun _ => hi) =ᵐ[volume] ⋃ S : Finset (Fin n), box' S := by
        refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_eq_const_zero n mid)) fun t ht => ?_
        have hnm (i : Fin n) : t i ≠ mid := fun h => ht ⟨i, h⟩
        simp only [eq_iff_iff, Set.mem_Icc, Pi.le_def, Set.mem_iUnion, box', Set.mem_setOf_eq]
        constructor
        · intro ⟨hlo', hhi'⟩
          refine ⟨Finset.univ.filter fun i => t i < mid, fun i hi => ?_, fun i hi => ?_⟩
          · exact ⟨hlo' i, (Finset.mem_filter.mp hi).2⟩
          · have hge : mid ≤ t i := not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact ⟨lt_of_le_of_ne hge (hnm i).symm, hhi' i⟩
        · rintro ⟨S, ha1, hb1⟩
          exact ⟨fun i => if hi : i ∈ S then (ha1 i hi).1 else h1.trans (hb1 i hi).1.le,
                 fun i => if hi : i ∈ S then (ha1 i hi).2.le.trans h2 else (hb1 i hi).2⟩
      have hint_full := integrable_pois_term (A := A) hlo hG (e := e)
      rw [MeasureTheory.setIntegral_congr_set hunion,
          MeasureTheory.integral_iUnion_fintype hmeas_b' hdisj
            (fun S => hint_full.mono_set (fun t ht =>
              ⟨fun i => if hi : i ∈ S then (ht.1 i hi).1 else h1.trans (ht.2 i hi).1.le,
               fun i => if hi : i ∈ S then (ht.1 i hi).2.le.trans h2 else (ht.2 i hi).2⟩))]
      exact Finset.sum_congr rfl fun S _ => MeasureTheory.setIntegral_congr_set (hae_b S).symm
    have hbyS (S : Finset (Fin n)) :
        ∑ e : Fin n → E' l, (if ∀ i, e i ∈ A then
          ∫ t in (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin]))) ⁻¹'
            (Set.Icc (fun _ : Fin S.card => lo) (fun _ => mid) ×ˢ
             Set.Icc (fun _ : Fin (n - S.card) => mid) (fun _ => hi)), G (clock' e t) else 0) =
        ∑ e1 : Fin S.card → E' l, ∑ e2 : Fin (n - S.card) → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
            ∫ t1 in Set.Icc (fun _ : Fin S.card => lo) (fun _ => mid),
              ∫ t2 in Set.Icc (fun _ : Fin (n - S.card) => mid) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      let eS := splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin])
      let eF : (Fin n → E' l) ≃ (Fin S.card → E' l) × (Fin (n - S.card) → E' l) :=
        { toFun := fun e => (fun i => e (eS.symm (Sum.inl i)), fun j => e (eS.symm (Sum.inr j)))
          invFun := fun p k => match eS k with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
          left_inv := fun e => funext fun k => by
            dsimp only
            cases hek : eS k with
            | inl i =>
              have := congrArg eS.symm hek; rw [Equiv.symm_apply_apply] at this; exact congrArg e this.symm
            | inr j =>
              have := congrArg eS.symm hek; rw [Equiv.symm_apply_apply] at this; exact congrArg e this.symm
          right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp) }
      rw [← eF.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
      have hcond : (∀ k, eF.symm (e1, e2) k ∈ A) ↔ (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) := by
        constructor
        · intro h; exact ⟨fun i => by simpa [eF] using h (eS.symm (Sum.inl i)),
                          fun j => by simpa [eF] using h (eS.symm (Sum.inr j))⟩
        · rintro ⟨ha1, hb1⟩ k; dsimp [eF]; cases eS k with
          | inl i => exact ha1 i
          | inr j => exact hb1 j
      by_cases hc : (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A)
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
        have hsp := split_integral_box eS (eF.symm (e1, e2)) h1 h2 hG
        refine hsp.trans ?_
        have hfe1 : (fun i => eF.symm (e1, e2) (eS.symm (Sum.inl i))) = e1 := funext fun _ => by simp [eF]
        have hfe2 : (fun j => eF.symm (e1, e2) (eS.symm (Sum.inr j))) = e2 := funext fun _ => by simp [eF]
        simp_rw [hfe1, hfe2]
      · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
    have hsum_eq : (∑ e : Fin n → E' l, if ∀ i, e i ∈ A then
        ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) =
      ∑ S : Finset (Fin n), ∑ e : Fin n → E' l, if ∀ i, e i ∈ A then
        ∫ t in (splitTimeEquiv (splitFinEquiv S rfl (by rw [Finset.card_compl, Fintype.card_fin]))) ⁻¹'
          (Set.Icc (fun _ : Fin S.card => lo) (fun _ => mid) ×ˢ
           Set.Icc (fun _ : Fin (n - S.card) => mid) (fun _ => hi)), G (clock' e t) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : ∀ i, e i ∈ A
      · simp_rw [ite_eq_left he]; exact hint_box e he
      · simp_rw [ite_eq_right he, Finset.sum_const_zero]
    rw [hsum_eq]; simp_rw [hbyS]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n1 hn1 => ?_
    have hn1_le : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    have hcard_fib : (Finset.univ.filter fun S : Finset (Fin n) => S.card = n1).card = n.choose n1 := by
      have : (Finset.univ.filter fun S : Finset (Fin n) => S.card = n1) =
          (Finset.univ : Finset (Fin n)).powersetCard n1 := by ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let term (m : ℕ) : ℝ :=
      ∑ e1 : Fin m → E' l, ∑ e2 : Fin (n - m) → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
          ∫ t1 in Set.Icc (fun _ : Fin m => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin (n - m) => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0
    have hfib : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1), term S.card =
        (n.choose n1 : ℝ) * term n1 := by
      calc _ = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1), term n1 :=
              Finset.sum_congr rfl fun S hS => congrArg term (Finset.mem_filter.mp hS).2
        _ = (n.choose n1 : ℝ) * term n1 := by rw [Finset.sum_const, nsmul_eq_mul, hcard_fib]
    change (a / 2) ^ n / (n.factorial : ℝ) *
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1), term S.card) = f n1 (n - n1)
    rw [hfib]; dsimp [f, term]
    have hch : (a / 2) ^ n / (n.factorial : ℝ) * (n.choose n1 : ℝ) =
        ((a / 2) ^ n1 / (n1.factorial : ℝ)) * ((a / 2) ^ (n - n1) / ((n - n1).factorial : ℝ)) := by
      have hbinR : (n.choose n1 : ℝ) * (n1.factorial : ℝ) * ((n - n1).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn1_le
      have hp : (a / 2) ^ n = (a / 2) ^ n1 * (a / 2) ^ (n - n1) := by
        rw [← pow_add, Nat.add_sub_cancel' hn1_le]
      have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((n - n1).factorial : ℝ) ≠ 0 := by positivity
      rw [hp]; field_simp [hf0, hf1, hf2]
      linear_combination ((a / 2) ^ n1 * (a / 2) ^ (n - n1)) * hbinR
    rw [← mul_assoc, hch]
  have hrhs : poisEW A lo mid a (fun w1 => poisEW A mid hi a (fun w2 => G (mergeW w1 w2))) =
      ∑' n1 : ℕ, ∑' n2 : ℕ, f n1 n2 := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
    dsimp [poisEW]; refine tsum_congr fun n1 => ?_
    have hpull (e1 : Fin n1 → E' l) :
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
          (∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ A then ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0) =
        ∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
          if ∀ j, e2 j ∈ A then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid)) ≠ ⊤ := by
        rw [vol_Icc_const h1]; exact ENNReal.ofReal_ne_top
      have hfin2 (n2 : ℕ) : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi)) ≠ ⊤ := by
        rw [vol_Icc_const h2]; exact ENNReal.ofReal_ne_top
      have he2_int (n2 : ℕ) (e2 : Fin n2 → E' l) :
          IntegrableOn (fun t1 : Fin n1 → ℝ => ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
            G (mergeW (clock' e1 t1) (clock' e2 t2))) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid)) := by
        have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
            G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
          have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
              fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
            funext fun p => by rw [clock'_append]
          rw [this]
          exact (hmeas _ _).comp (continuous_pi fun i => by
            induction i using Fin.addCases with
            | left j =>
              have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                  fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
              rw [hf]; exact (continuous_apply j).comp continuous_fst
            | right j =>
              have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                  fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
              rw [hf]; exact (continuous_apply j).comp continuous_snd).measurable
        refine (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - mid) ^ n2) hfin1).mono'
          hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => ?_))
        have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
        have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
          ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
            refine (hbd _).trans ?_
            have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
              rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
            rw [mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
           fun m e2' => by
             have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                 fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
               funext fun t2 => by rw [clock'_append]
             rw [this]
             exact (hmeas _ _).comp (continuous_pi fun i => by
               induction i using Fin.addCases with
               | left i0 =>
                 have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.castAdd m i0)) = fun _ => t1 i0 :=
                   funext fun t2 => Fin.append_left t1 t2 i0
                 rw [hf]; exact continuous_const
               | right j =>
                 have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j)) = fun t2 => t2 j :=
                   funext fun t2 => Fin.append_right t1 t2 j
                 rw [hf]; exact continuous_apply j).measurable⟩
        exact (MeasureTheory.norm_integral_le_integral_norm _).trans
          ((MeasureTheory.integral_mono_ae (integrable_pois_term (A := A) h2 hG2 (e := e2)).norm
            (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) (hfin2 n2))
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
              have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
              have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
              change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
              rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))).trans_eq (by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              vol_Icc_const h2, ENNReal.toReal_ofReal (by positivity)]; ring))
      have hterm_int (n2 : ℕ) : IntegrableOn (fun t1 : Fin n1 → ℝ =>
          (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ A then ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0)
          (Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid)) :=
        Integrable.const_mul (int_fsum _ _ fun e2 _ => by
          by_cases he2 : ∀ j, e2 j ∈ A
          · simp_rw [ite_eq_left he2]; exact he2_int n2 e2
          · simp_rw [ite_eq_right he2]; exact integrableOn_zero) _
      have hsum_int : Summable fun n2 : ℕ => ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
          ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ A then ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖ := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
          (fun n2 => ?_)
          (by simpa [mul_div_assoc] using (Real.summable_pow_div_factorial
            (|a| / 2 * C * (A.card : ℝ) * (hi - mid))).mul_left (B₀ * C ^ n1 * (mid - lo) ^ n1))
        exact (MeasureTheory.integral_mono_ae (hterm_int n2).norm
          (integrableOn_const (C := B₀ * C ^ n1 * (|a| / 2 * C * (A.card : ℝ) * (hi - mid)) ^ n2 / (n2.factorial : ℝ)) hfin1)
          (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => by
            have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
            exact poisEW_term_norm_le (n := n2) (A := A) (a := a) h2 (B₀ := B₀ * C ^ n1) (C := C) (by positivity) hC
              (G := fun w2 => G (mergeW (clock' e1 t1) w2))
              (fun w2 => by
                refine (hbd _).trans ?_
                have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                  rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                rw [mul_assoc, ← pow_add]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀)
              (fun m e2' => by
                have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                    fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                  funext fun t2 => by rw [clock'_append]
                rw [this]
                exact (hmeas _ _).comp (continuous_pi fun i => by
                  induction i using Fin.addCases with
                  | left i0 =>
                    have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.castAdd m i0)) = fun _ => t1 i0 :=
                      funext fun t2 => Fin.append_left t1 t2 i0
                    rw [hf]; exact continuous_const
                  | right j =>
                    have hf : (fun t2 : Fin m → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j)) = fun t2 => t2 j :=
                      funext fun t2 => Fin.append_right t1 t2 j
                    rw [hf]; exact continuous_apply j).measurable)))).trans_eq (by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            vol_Icc_const h1, ENNReal.toReal_ofReal (by positivity)]; ring)
      rw [MeasureTheory.integral_tsum (fun n2 => (hterm_int n2).aestronglyMeasurable) (by
        have hconv : (fun n2 => ∫⁻ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
              if ∀ j, e2 j ∈ A then ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖ₑ) =
            fun n2 => ENNReal.ofReal (∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
              ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
                if ∀ j, e2 j ∈ A then ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
                  G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖) :=
          funext fun n2 => (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n2)).symm
        rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) hsum_int]
        exact ENNReal.ofReal_ne_top)]
      refine tsum_congr fun n2 => ?_
      rw [MeasureTheory.integral_const_mul]; congr 1
      rw [integral_fsum _ _ fun e2 _ => by
        by_cases he2 : ∀ j, e2 j ∈ A
        · simp_rw [ite_eq_left he2]; exact he2_int n2 e2
        · simp_rw [ite_eq_right he2]; exact integrableOn_zero]
      exact Finset.sum_congr rfl fun e2 _ => by split_ifs <;> simp
    have hs_e1 (e1 : Fin n1 → E' l) : Summable fun n2 : ℕ =>
        if ∀ i, e1 i ∈ A then (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
          if ∀ j, e2 j ∈ A then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 else 0 := by
      by_cases he1 : ∀ i, e1 i ∈ A
      · simp_rw [ite_eq_left he1]
        have hcardA (m : ℕ) : (Finset.univ.filter fun e : Fin m → E' l => ∀ i, e i ∈ A).card = A.card ^ m := by
          let e' : {e : Fin m → E' l // ∀ i, e i ∈ A} ≃ (Fin m → {x : E' l // x ∈ A}) :=
            { toFun := fun f i => ⟨f.val i, f.property i⟩, invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        refine Summable.of_norm_bounded (g := fun n2 =>
          B₀ * C ^ n1 * (mid - lo) ^ n1 * ((|a| / 2 * C * (A.card : ℝ) * (hi - mid)) ^ n2 / (n2.factorial : ℝ)))
          (by simpa [mul_div_assoc] using (Real.summable_pow_div_factorial
            (|a| / 2 * C * (A.card : ℝ) * (hi - mid))).mul_left (B₀ * C ^ n1 * (mid - lo) ^ n1)) fun n2 => ?_
        rw [norm_mul, norm_div, norm_pow]; simp only [Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num, Nat.abs_cast]
        have hsb : |∑ e2 : Fin n2 → E' l, if ∀ j, e2 j ∈ A then
            ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
              ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0| ≤
            (A.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2) := by
          calc _ ≤ ∑ e2 : Fin n2 → E' l, if ∀ j, e2 j ∈ A then
                  B₀ * C ^ n1 * C ^ n2 * (mid - lo) ^ n1 * (hi - mid) ^ n2 else 0 := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e2 _ => ?_)
                split_ifs
                · exact hbd_box hB₀ hC hbd hmeas e1 e2
                · simp
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardA]; push_cast; rfl
        exact (mul_le_mul_of_nonneg_left hsb (by positivity)).trans_eq (by simp only [mul_pow]; ring)
      · simp_rw [ite_eq_right he1]; exact summable_zero
    have hstep1 : (∑ e1 : Fin n1 → E' l, if ∀ i, e1 i ∈ A then
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
          poisEW A mid hi a (fun w2 => G (mergeW (clock' e1 t1) w2)) else 0) =
      ∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ A) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      calc _ = ∑ e1 : Fin n1 → E' l, ∑' n2 : ℕ,
              if ∀ i, e1 i ∈ A then (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
                if ∀ j, e2 j ∈ A then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
                  ∫ t2 in Set.Icc (fun _ : Fin n2 => mid) (fun _ => hi),
                    G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 else 0 :=
            Finset.sum_congr rfl fun e1 _ => by
              by_cases he1 : ∀ i, e1 i ∈ A
              · simp_rw [ite_eq_left he1]; exact hpull e1
              · simp [he1]
        _ = ∑' n2 : ℕ, ∑ e1 : Fin n1 → E' l, _ := (Summable.tsum_finsetSum fun e1 _ => hs_e1 e1).symm
        _ = _ := tsum_congr fun n2 => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e1 _ => ?_
            by_cases he1 : ∀ i, e1 i ∈ A <;> simp [he1]
    change (a / 2) ^ n1 / (n1.factorial : ℝ) *
      (∑ e1 : Fin n1 → E' l, if ∀ i, e1 i ∈ A then
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => mid),
          poisEW A mid hi a (fun w2 => G (mergeW (clock' e1 t1) w2)) else 0) = _
    rw [hstep1, ← tsum_mul_left]; refine tsum_congr fun n2 => by dsimp [f]; ring
  rw [hlhs, hrhs, tsum_antidiag_eq_tsum_prod f hf_sum]

lemma poisEW_biUnion_prod {ι : Type*} [DecidableEq ι] {l : ℕ}
    (I : Finset ι) (S : ι → Finset (E' l)) (hdisj : (I : Set ι).PairwiseDisjoint S)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a)
    (H : ι → W' l → ℝ) (hH : ∀ i ∈ I, PoisBd (H i)) :
    poisEW (I.biUnion S) lo hi a (fun w => ∏ i ∈ I, H i (restrictW (S i) w)) =
      ∏ i ∈ I, poisEW (S i) lo hi a (H i) := by
  induction I using Finset.induction with
  | empty => simp [poisEW_empty hlo]
  | insert x I hx ih =>
    have hdisj_x : Disjoint (S x) (I.biUnion S) :=
      Finset.disjoint_left.mpr fun e he1 he2 => by
        obtain ⟨y, hy, hye⟩ := Finset.mem_biUnion.mp he2
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_insert_self x I) (Finset.mem_insert_of_mem hy) (fun he => hx (he ▸ hy)))
          he1 hye
    have hdisj_I : (I : Set ι).PairwiseDisjoint S :=
      hdisj.subset (by intro y hy; exact Finset.mem_insert_of_mem hy)
    have hbd_res (i : ι) (hi : i ∈ insert x I) : PoisBd (fun w => H i (restrictW (S i) w)) := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hH i hi
      refine ⟨⟨B₀, C, hB₀, hC, fun w => (hbd _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hC (Finset.sum_le_sum fun e _ => by dsimp [restrictW]; split_ifs <;> simp)) hB₀)⟩,
        fun n e => ?_⟩
      -- restrictW (S i) (clock' e t) equals clock' (e restricted to i) (t restricted to i)
      let B' := Finset.univ.filter fun k : Fin n => e k ∈ S i
      let eB : {k : Fin n // k ∉ B'ᶜ} ≃ Fin B'.card := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
      let esub : Fin B'.card → E' l := fun r => e (eB.symm r).val
      have hres (t : Fin n → ℝ) : restrictW (S i) (clock' e t) = clock' esub (fun r => t (eB.symm r).val) := by
        funext a; ext u
        dsimp only [restrictW]
        by_cases ha : a ∈ S i
        · rw [ite_eq_left ha]
          simp only [clock', esub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩
            have hmem : k ∉ B'ᶜ := by simp [B', hk, ha]
            exact ⟨eB ⟨k, hmem⟩, by simp [hk], by simp⟩
          · rintro ⟨r, hr, rfl⟩; exact ⟨(eB.symm r).val, hr, rfl⟩
        · rw [ite_eq_right ha]
          simp only [clock', esub, Finset.notMem_empty, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, false_iff, not_exists, not_and]
          intro r hr
          have hmem : (eB.symm r).val ∈ B' := by simpa [B'] using (eB.symm r).property
          have := (Finset.mem_filter.mp hmem).2; rw [hr] at this; exact (ha this).elim
      have heq : (fun t : Fin n → ℝ => H i (restrictW (S i) (clock' e t))) =
          fun t => H i (clock' esub (fun r => t (eB.symm r).val)) := funext fun t => by rw [hres]
      rw [heq]
      exact (hmeas B'.card esub).comp (continuous_pi fun r => continuous_apply (eB.symm r).val).measurable
    have hbd_prod (T : Finset ι) (hT : T ⊆ insert x I) :
        PoisBd (fun w => ∏ i ∈ T, H i (restrictW (S i) w)) := by
      induction T using Finset.induction with
      | empty => exact poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)
      | insert y T hy ihT =>
        have h := poisBd_mul (hbd_res y (hT (Finset.mem_insert_self y T)))
          (ihT (Finset.Subset.trans (Finset.subset_insert y T) hT))
        have heq : (fun w => ∏ i ∈ insert y T, H i (restrictW (S i) w)) =
            fun w => H y (restrictW (S y) w) * ∏ i ∈ T, H i (restrictW (S i) w) :=
          funext fun w => Finset.prod_insert hy
        rwa [heq]
    rw [Finset.biUnion_insert, poisEW_union_edge hdisj_x hlo ha (hbd_prod _ (Finset.Subset.refl _))]
    have hinner : poisEW (S x) lo hi a (fun w1 => poisEW (I.biUnion S) lo hi a
        (fun w2 => ∏ i ∈ insert x I, H i (restrictW (S i) (mergeW w1 w2)))) =
      poisEW (S x) lo hi a (fun w1 => H x w1 * ∏ i ∈ I, poisEW (S i) lo hi a (H i)) := by
      refine poisEW_congr_supp fun w1 hw1 => ?_
      have hcongr := poisEW_congr_supp (A := I.biUnion S) (lo := lo) (hi := hi) (a := a)
        (G1 := fun w2 => ∏ i ∈ insert x I, H i (restrictW (S i) (mergeW w1 w2)))
        (G2 := fun w2 => H x w1 * ∏ i ∈ I, H i (restrictW (S i) w2))
        (fun w2 hw2 => by
          rw [Finset.prod_insert hx]
          congr 1
          · rw [restrictW_mergeW_disjoint hdisj_x hw1 hw2]
          · refine Finset.prod_congr rfl fun y hy => congrArg (H y) ?_
            funext e; dsimp [restrictW, mergeW]
            by_cases he : e ∈ S y
            · rw [ite_eq_left he, ite_eq_left he]
              have : e ∉ S x := fun hx' => Finset.disjoint_left.mp
                (hdisj (Finset.mem_insert_self x I) (Finset.mem_insert_of_mem hy) (fun h => hx (h ▸ hy))) hx' he
              rw [hw1 e this, Finset.empty_union]
            · rw [ite_eq_right he, ite_eq_right he])
      rw [hcongr, poisEW_mul_const, ih hdisj_I (fun i hi => hH i (Finset.mem_insert_of_mem hi))]
    rw [hinner, Finset.prod_insert hx]
    have := poisEW_mul_const (A := S x) (lo := lo) (hi := hi) (a := a)
      (c := ∏ i ∈ I, poisEW (S i) lo hi a (H i)) (H x)
    calc poisEW (S x) lo hi a (fun w1 => H x w1 * ∏ i ∈ I, poisEW (S i) lo hi a (H i))
        = poisEW (S x) lo hi a (fun w1 => (∏ i ∈ I, poisEW (S i) lo hi a (H i)) * H x w1) :=
          poisEW_congr_supp fun _ _ => mul_comm _ _
      _ = (∏ i ∈ I, poisEW (S i) lo hi a (H i)) * poisEW (S x) lo hi a (H x) := this
      _ = poisEW (S x) lo hi a (H x) * ∏ i ∈ I, poisEW (S i) lo hi a (H i) := mul_comm _ _

end FCCC.CB5
end
