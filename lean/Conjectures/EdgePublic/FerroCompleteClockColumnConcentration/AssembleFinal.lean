import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.Assemble

noncomputable section
namespace FCCC.Asm

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock
open FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.CB7 FCCC.MB FCCC.MT FCCC.CD
open scoped Classical Topology

private lemma volume_no_tie_zero_af (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {t | ∃ i1 i2 : Fin n, i1 ≠ i2 ∧ t i1 = t i2} = 0 := by
  have hEq : {t : Fin n → ℝ | ∃ i1 i2 : Fin n, i1 ≠ i2 ∧ t i1 = t i2} =
      ⋃ i1 : Fin n, ⋃ i2 : Fin n, ⋃ (_ : i1 ≠ i2), {t : Fin n → ℝ | t i1 = t i2} := by ext; simp
  rw [hEq]; exact measure_iUnion_null fun i1 => measure_iUnion_null fun i2 =>
    measure_iUnion_null fun hij => volume_diag_zero hij

private lemma raw'_eq_nt_af {l : ℕ} (a b : ℝ) (G : W' l → ℝ) :
    raw' l a b G = raw' l a b (fun w => if noEdgeTie w then G w else 0) := by
  dsimp [raw']
  refine tsum_congr fun n => congrArg ((a / 2) ^ n / (n.factorial : ℝ) * ·)
    (Finset.sum_congr rfl fun e _ => ?_)
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (volume_no_tie_zero_af n)) fun t ht _ => ?_
  have hinj : Function.Injective t := fun i1 i2 h => by by_contra hne; exact ht ⟨i1, i2, hne, h⟩
  exact congrArg (wt' b (clock' e t) * ·) (ite_eq_left (noEdgeTie_clock'_of_inj e t hinj)).symm

private lemma av'_param_transfer_ae {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min 1 (β / 2) ∧
      ∀ (l : ℕ) (a b : ℝ) (E : W' l → ℝ), 0 < a → |a - β| ≤ δ → |b| ≤ δ →
      (∀ w, 0 ≤ E w ∧ E w ≤ 1) →
      (∀ n (e : Fin n → E' l), Measurable (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then E (clock' e t) else 0)) →
      av' l a b E ≤ Real.exp (η * (V' l : ℝ)) * av' l β 0 E + Real.exp (-2 * (V' l : ℝ)) := by
  obtain ⟨δ, hδ_pos, hδ_min, htr⟩ := FCCC.CB.param_transfer_le hβ hη
  refine ⟨δ, hδ_pos, hδ_min, fun l a b E ha hab hbb hE hm => ?_⟩
  let EN (w : W' l) : ℝ := if noEdgeTie w then E w else 0
  have heq (a' b' : ℝ) : av' l a' b' E = av' l a' b' EN :=
    congrArg (· / raw' l a' b' (fun _ => 1)) (raw'_eq_nt_af a' b' E)
  rw [heq a b, heq β 0]
  exact htr l a b EN ha hab hbb (fun w => by dsimp [EN]; split_ifs; exact hE w; exact ⟨le_rfl, zero_le_one⟩) hm

private lemma meas_ord_af {n : ℕ} :
    Measurable (fun (t : Fin n → ℝ) (p : Fin n × Fin n) => decide (t p.1 ≤ t p.2)) :=
  measurable_pi_iff.mpr fun p => measurable_to_countable' fun c => by
    cases c
    · rw [show (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {false} = {t | t p.2 < t p.1} by ext; simp [not_le]]
      exact measurableSet_lt (measurable_pi_apply p.2) (measurable_pi_apply p.1)
    · rw [show (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {true} = {t | t p.1 ≤ t p.2} by ext; simp]
      exact measurableSet_le (measurable_pi_apply p.1) (measurable_pi_apply p.2)

private lemma perm_eq_of_same_ord {l n : ℕ} (e : Fin n → E' l) (t t' : Fin n → ℝ)
    (hle : ∀ i1 i2 : Fin n, t i1 ≤ t i2 ↔ t' i1 ≤ t' i2)
    (h1 : noEdgeTie (clock' e t)) (h2 : noEdgeTie (clock' e t')) :
    perm' (clock' e t) = perm' (clock' e t') := by
  have heq_t (i1 i2 : Fin n) : t i1 = t i2 ↔ t' i1 = t' i2 := by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  let reps : List (Fin n) :=
    ((List.finRange n).filter fun i => decide (∀ j' : Fin n, t j' = t i → i ≤ j')).mergeSort
      (fun i1 i2 => decide (t i1 ≤ t i2))
  have hrep_pw (u : Fin n → ℝ) (hu : ∀ i1 i2, t i1 ≤ t i2 ↔ u i1 ≤ u i2) :
      (reps.map fun i => (e i, u i)).Pairwise fun a b => a.2 < b.2 := by
    have hp := List.pairwise_mergeSort (le := fun i1 i2 : Fin n => decide (t i1 ≤ t i2))
      (by intro (a : Fin n) b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro (a : Fin n) b; simpa [decide_eq_true_eq] using le_total (t a) (t b))
      ((List.finRange n).filter fun i => decide (∀ j' : Fin n, t j' = t i → i ≤ j'))
    have hnd : reps.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
    rw [List.pairwise_map]; refine List.pairwise_iff_getElem.mpr fun i1 i2 hi1 hi2 hij => ?_
    have hle1 : t reps[i1] ≤ t reps[i2] := by simpa using List.pairwise_iff_getElem.mp hp i1 i2 hi1 hi2 hij
    have hne_i : reps[i1] ≠ reps[i2] := fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hma : ∀ j', t j' = t reps[i1] → reps[i1] ≤ j' := by
      simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hi1))).2
    have hmb : ∀ j', t j' = t reps[i2] → reps[i2] ≤ j' := by
      simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hi2))).2
    exact not_le.mp fun h => (not_le.mpr (lt_of_le_of_ne hle1 fun he' =>
      hne_i (le_antisymm (hma _ he'.symm) (hmb _ he')))) ((hu _ _).mpr h)
  have hrep_mem (u : Fin n → ℝ) (hu : ∀ i1 i2, t i1 = t i2 ↔ u i1 = u i2)
      (hnt' : noEdgeTie (clock' e u)) (z : E' l × ℝ) :
      z ∈ reps.map (fun i => (e i, u i)) ↔ z.2 ∈ clock' e u z.1 := by
    simp only [List.mem_map, clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl, rfl⟩
    · rintro ⟨i, hei, hti⟩
      let S0 := Finset.univ.filter fun j' : Fin n => t j' = t i
      have hSne : S0.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let i0 := S0.min' hSne
      have hi0_eq : t i0 = t i := (Finset.mem_filter.mp (Finset.min'_mem S0 hSne)).2
      have hi0_mem : i0 ∈ reps := by
        rw [(List.mergeSort_perm _ _).mem_iff]
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact fun j' hj' => Finset.min'_le S0 j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.trans hi0_eq⟩)
      have hti0 : u i0 = z.2 := ((hu i0 i).mp hi0_eq).trans hti
      have hei0 : e i0 = z.1 := hnt' (e i0) z.1 (u i0)
        (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i0, rfl, rfl⟩)
        z.2 (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hei, hti⟩) hti0
      exact ⟨i0, hi0_mem, Prod.ext hei0 hti0⟩
  rw [perm'_eq_of_strict_list _ _ (hrep_pw t fun _ _ => Iff.rfl) (hrep_mem t (fun _ _ => Iff.rfl) h1),
      perm'_eq_of_strict_list _ _ (hrep_pw t' hle) (hrep_mem t' heq_t h2)]
  simp only [List.foldl_map]

private lemma noEdgeTie_iff_of_same_ord {l n : ℕ} (e : Fin n → E' l) (t t' : Fin n → ℝ)
    (hle : ∀ i1 i2 : Fin n, t i1 ≤ t i2 ↔ t' i1 ≤ t' i2) :
    noEdgeTie (clock' e t) ↔ noEdgeTie (clock' e t') := by
  have heq_t (i1 i2 : Fin n) : t i1 = t i2 ↔ t' i1 = t' i2 := by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  constructor
  · intro h e1 e2 u1 hu1 u2 hu2 hu
    simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
    exact h e1 e2 (t i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
      (t i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
      ((heq_t i1 i2).mpr hu)
  · intro h e1 e2 u1 hu1 u2 hu2 hu
    simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
    exact h e1 e2 (t' i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
      (t' i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
      ((heq_t i1 i2).mp hu)

private lemma meas_nt_read_clock (S : Finset EI') {l : ℕ} (o : Option ℕ) (F : ViewC S → ℝ)
    (hFm : Measurable[msViewC S] F) (x : X' l) (n : ℕ) (e : Fin n → E' l) :
    Measurable (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then read' S o F l x (clock' e t) else 0) := by
  let ord (t : Fin n → ℝ) : Fin n × Fin n → Bool := fun p => decide (t p.1 ≤ t p.2)
  have hord_m : Measurable ord := meas_ord_af
  have hnt_m : Measurable (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then (1 : ℝ) else 0) := by
    let pick (o' : Fin n × Fin n → Bool) : ℝ :=
      if h : ∃ t : Fin n → ℝ, ord t = o' then if noEdgeTie (clock' e h.choose) then 1 else 0 else 0
    have heq : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then (1 : ℝ) else 0) = pick ∘ ord := funext fun t => by
      dsimp [Function.comp_apply, pick]; have hex : ∃ t', ord t' = ord t := ⟨t, rfl⟩; rw [dite_eq_left hex]
      have hle (a b : Fin n) : t a ≤ t b ↔ hex.choose a ≤ hex.choose b := by
        have h := congrFun hex.choose_spec (a, b); dsimp [ord] at h; exact (decide_eq_decide.mp h).symm
      exact if_congr (noEdgeTie_iff_of_same_ord e t hex.choose hle) rfl rfl
    rw [heq]; exact (measurable_of_finite pick).comp hord_m
  cases o with
  | none =>
    have heq : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then read' S none F l x (clock' e t) else 0) =
        fun t => (if noEdgeTie (clock' e t) then (1 : ℝ) else 0) * F (FCCC.CB.view' S x (clock' e t)) :=
      funext fun t => by dsimp [read']; split_ifs <;> simp
    rw [heq]; exact hnt_m.mul (hFm.comp (measurable_view'_clock S x e))
  | some k =>
    let pick (o' : Fin n × Fin n → Bool) : ℝ :=
      if h : ∃ t : Fin n → ℝ, ord t = o' then
        if noEdgeTie (clock' e h.choose) then (if k < len' (clock' e h.choose) x then 1 else 0) else 0
      else 0
    have heq : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then read' S (some k) F l x (clock' e t) else 0) =
        pick ∘ ord := funext fun t => by
      dsimp [Function.comp_apply, pick, read']
      have hex : ∃ t', ord t' = ord t := ⟨t, rfl⟩; rw [dite_eq_left hex]
      have hle (i1 i2 : Fin n) : t i1 ≤ t i2 ↔ hex.choose i1 ≤ hex.choose i2 := by
        have h := congrFun hex.choose_spec (i1, i2); dsimp [ord] at h; exact (decide_eq_decide.mp h).symm
      have hnt_iff := noEdgeTie_iff_of_same_ord e t hex.choose hle
      by_cases h1 : noEdgeTie (clock' e t)
      · rw [ite_eq_left h1, ite_eq_left (hnt_iff.mp h1)]
        have hpeq := perm_eq_of_same_ord e t hex.choose hle h1 (hnt_iff.mp h1)
        exact congrArg (fun m : ℕ => if k < m then (1 : ℝ) else 0)
          (by rw [len'_eq_period, len'_eq_period, hpeq])
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hnt_iff.mpr h)]
    rw [heq]; exact (measurable_of_finite pick).comp hord_m

private lemma meas_nt_ind (n : ℕ) {l : ℕ} (e : Fin n → E' l) :
    Measurable (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then (1 : ℝ) else 0) := by
  let ord (t : Fin n → ℝ) : Fin n × Fin n → Bool := fun p => decide (t p.1 ≤ t p.2)
  let pick (o' : Fin n × Fin n → Bool) : ℝ :=
    if h : ∃ t : Fin n → ℝ, ord t = o' then if noEdgeTie (clock' e h.choose) then 1 else 0 else 0
  have heq : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then (1 : ℝ) else 0) = pick ∘ ord := funext fun t => by
    dsimp [Function.comp_apply, pick]; have hex : ∃ t', ord t' = ord t := ⟨t, rfl⟩; rw [dite_eq_left hex]
    have hle (a b : Fin n) : t a ≤ t b ↔ hex.choose a ≤ hex.choose b := by
      have h := congrFun hex.choose_spec (a, b); dsimp [ord] at h; exact (decide_eq_decide.mp h).symm
    exact if_congr (noEdgeTie_iff_of_same_ord e t hex.choose hle) rfl rfl
  rw [heq]; exact (measurable_of_finite pick).comp meas_ord_af

private lemma meas_read_nt (S : Finset EI') {q l : ℕ} (kind : Fin q → Option ℕ)
    (F : X' l → Fin q → ViewC S → ℝ) (hFm : ∀ x j, Measurable[msViewC S] (F x j))
    (coeff : X' l → Fin q → ℝ) (cval : X' l → Fin q → ℝ) (ε : ℝ) :
    ∀ n (e : Fin n → E' l), Measurable (fun t : Fin n → ℝ =>
      if noEdgeTie (clock' e t) then
        if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j *
            (read' S (kind j) (F x j) l x (clock' e t) - cval x j)| then (1 : ℝ) else 0
      else 0) := by
  intro n e
  have hwrap : (fun t : Fin n → ℝ =>
      if noEdgeTie (clock' e t) then
        if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j *
            (read' S (kind j) (F x j) l x (clock' e t) - cval x j)| then (1 : ℝ) else 0
      else 0) =
      fun t => (if noEdgeTie (clock' e t) then (1 : ℝ) else 0) *
        (if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j *
          ((if noEdgeTie (clock' e t) then read' S (kind j) (F x j) l x (clock' e t) else 0) - cval x j)| then 1 else 0) :=
    funext fun t => by by_cases hnt : noEdgeTie (clock' e t) <;> simp [hnt]
  rw [hwrap]
  exact (meas_nt_ind n e).mul (Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((meas_nt_read_clock S (kind j) (F x j) (hFm x j) x n e).sub measurable_const))))
    measurable_const measurable_const)

private lemma conjunct2 (β : ℝ) (hβ : 0 < β) (a b : ℕ → ℝ)
    (ha : ∀ l, 0 < a l) (ha_lim : Tendsto a atTop (𝓝 β)) (hb_lim : Tendsto b atTop (𝓝 0))
    (S : Finset EI') :
    ∀ q : ℕ, ∀ kind : Fin q → Option ℕ, ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ l ≥ N,
      ∀ F : X' l → Fin q → ViewC S → ℝ,
      (∀ x j, Measurable[msViewC S] (F x j) ∧ ∀ z, |F x j z| ≤ M) →
      ∀ coeff : X' l → Fin q → ℝ, (∀ x j, |coeff x j| ≤ 1) →
      av' l (a l) (b l) (fun w =>
        if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j *
            (read' S (kind j) (F x j) l x w -
              Filter.limsup (fun l' => av' l' β 0 (read' S (kind j) (F x j) l' 0)) atTop)|
        then 1 else 0) ≤ Real.exp (-c * (V' l : ℝ)) := by
  intro q kind M ε hM hε
  by_cases hq : q = 0
  · subst hq
    refine ⟨1, zero_lt_one, 0, fun l _ F _ coeff _ => ?_⟩
    have hz : (fun w : W' l =>
        if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin 0, coeff x j *
          (read' S (kind j) (F x j) l x w -
            Filter.limsup (fun l' => av' l' β 0 (read' S (kind j) (F x j) l' 0)) atTop)| then (1 : ℝ) else 0) = fun _ => 0 := 
      funext fun _ => by
        simp only [Fin.sum_univ_zero, Finset.sum_const_zero, abs_zero]
        exact ite_eq_right (not_lt.mpr (mul_nonneg hε.le (Nat.cast_nonneg _)))
    rw [hz, av'_eq_zero_of_bound (ha l) (b l) fun _ => rfl]
    exact (Real.exp_pos _).le
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hsingle (j : Fin q) := single_kind_tail_b0 S (kind j) hβ hM (show 0 < ε / (q : ℝ) by positivity)
  choose cj Nj hcj htailj using hsingle
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hq⟩, Finset.mem_univ _⟩
  let c0 : ℝ := min (Finset.univ.inf' hne cj) 4
  have hc0 : 0 < c0 := lt_min ((Finset.lt_inf'_iff hne).mpr fun j _ => hcj j) (by norm_num)
  have hc0_le4 : c0 ≤ 4 := min_le_right _ _
  obtain ⟨δ, hδ_pos, _, htrans⟩ := av'_param_transfer_ae hβ (show 0 < c0 / 4 by positivity)
  obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_lim δ hδ_pos
  obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb_lim δ hδ_pos
  let N_abs : ℕ := ⌈Real.log (q : ℝ) / (c0 / 4)⌉₊ + 1
  let N_abs2 : ℕ := ⌈Real.log 2 / (c0 / 8)⌉₊ + 1
  let N : ℕ := max (max (max Na Nb) (Finset.univ.sup Nj)) (max N_abs N_abs2)
  refine ⟨c0 / 8, by positivity, N, fun l hl F hF coeff hcoeff => ?_⟩
  let cval (x : X' l) (j : Fin q) : ℝ :=
    Filter.limsup (fun l' => av' l' β 0 (read' S (kind j) (F x j) l' 0)) atTop
  let Itgt (w : W' l) : ℝ :=
    if ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j * (read' S (kind j) (F x j) l x w - cval x j)|
    then 1 else 0
  let Ij (j : Fin q) (w : W' l) : ℝ :=
    if (ε / (q : ℝ)) * (V' l : ℝ) < |∑ x : X' l, coeff x j * (read' S (kind j) (F x j) l x w - cval x j)|
    then 1 else 0
  have hZ_b0_pos : 0 < raw' l β 0 (fun _ => 1) := raw'_one_pos hβ 0
  have hpt (w : W' l) : Itgt w ≤ ∑ j : Fin q, Ij j w := by
    by_cases ht : ε * (V' l : ℝ) < |∑ x : X' l, ∑ j : Fin q, coeff x j * (read' S (kind j) (F x j) l x w - cval x j)|
    · rw [show Itgt w = 1 from ite_eq_left ht]
      by_contra hlt; push Not at hlt
      have hj0 (j : Fin q) : |∑ x : X' l, coeff x j * (read' S (kind j) (F x j) l x w - cval x j)| ≤
          (ε / (q : ℝ)) * (V' l : ℝ) := by
        by_contra hg; push Not at hg
        have hge : 1 ≤ ∑ j', Ij j' w := (show Ij j w = 1 from ite_eq_left hg).symm.trans_le
          (Finset.single_le_sum (f := fun j' => Ij j' w) (fun _ _ => by dsimp [Ij]; split_ifs <;> norm_num) (Finset.mem_univ j))
        linarith
      rw [Finset.sum_comm] at ht
      have hsum_le : |∑ j : Fin q, ∑ x : X' l, coeff x j * (read' S (kind j) (F x j) l x w - cval x j)| ≤
          ε * (V' l : ℝ) := calc
        _ ≤ ∑ _ : Fin q, (ε / (q : ℝ)) * (V' l : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj0 j)
        _ = (q : ℝ) * ((ε / (q : ℝ)) * (V' l : ℝ)) := by simp
        _ = ε * (V' l : ℝ) := by field_simp [hqp.ne']
      linarith
    · rw [show Itgt w = 0 from ite_eq_right ht]
      exact Finset.sum_nonneg fun _ _ => by dsimp [Ij]; split_ifs <;> norm_num
  have hItgtN_bd : PoisBd (fun w => if noEdgeTie w then Itgt w else 0) :=
    poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Itgt]; split_ifs <;> norm_num)
      (meas_read_nt S kind F (fun x j => (hF x j).1) coeff cval ε)
  have hIjN_bd (j : Fin q) : PoisBd (fun w => if noEdgeTie w then Ij j w else 0) :=
    poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Ij]; split_ifs <;> norm_num) fun n e => by
      have := meas_read_nt S (fun _ : Fin 1 => kind j) (fun x _ => F x j) (fun x _ => (hF x j).1)
        (fun x _ => coeff x j) (fun x _ => cval x j) (ε / (q : ℝ)) n e
      simpa only [Fin.sum_univ_one] using this
  have hraw_eq_nt (G : W' l → ℝ) : raw' l β 0 G = raw' l β 0 (fun w => if noEdgeTie w then G w else 0) := by
    dsimp [raw']; refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    have hbad : (volume : Measure (Fin n → ℝ)) {t | ∃ i1 i2 : Fin n, i1 ≠ i2 ∧ t i1 = t i2} = 0 := by
      have : {t : Fin n → ℝ | ∃ i1 i2 : Fin n, i1 ≠ i2 ∧ t i1 = t i2} =
          ⋃ i1 : Fin n, ⋃ i2 : Fin n, ⋃ (_ : i1 ≠ i2), {t : Fin n → ℝ | t i1 = t i2} := by ext; simp
      rw [this]; exact measure_iUnion_null fun i1 => measure_iUnion_null fun i2 =>
        measure_iUnion_null fun hij => volume_diag_zero hij
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht _ => ?_
    have hinj : Function.Injective t := fun i1 i2 h => by by_contra hne; exact ht ⟨i1, i2, hne, h⟩
    rw [ite_eq_left (noEdgeTie_clock'_of_inj e t hinj)]
  have hb0_le : av' l β 0 Itgt ≤ Real.exp (-(c0 / 2) * (V' l : ℝ)) := by
    have hsum_bd : PoisBd (fun w => ∑ j : Fin q, if noEdgeTie w then Ij j w else 0) :=
      poisBd_of_bdd (q : ℝ) hqp.le (fun w => by
        calc _ ≤ ∑ _ : Fin q, (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => by by_cases hnt : noEdgeTie w <;> simp [hnt, Ij]; split_ifs <;> norm_num)
          _ = (q : ℝ) := by simp)
        (fun n e => Finset.measurable_sum _ fun j _ => (hIjN_bd j).2 n e)
    have h1 : raw' l β 0 Itgt ≤ ∑ j : Fin q, raw' l β 0 (Ij j) := by
      rw [hraw_eq_nt Itgt]
      calc _ ≤ raw' l β 0 (fun w => ∑ j : Fin q, if noEdgeTie w then Ij j w else 0) := by
            rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
            exact poisEW_mono (A := Finset.univ) zero_le_one hβ.le
              (poisBd_mul (poisBd_wtA 0) hItgtN_bd) (poisBd_mul (poisBd_wtA 0) hsum_bd) fun w =>
              mul_le_mul_of_nonneg_left (by by_cases hnt : noEdgeTie w <;> simp [hnt, hpt w])
                (wtA_pos 0 w).le
        _ = ∑ j : Fin q, raw' l β 0 (fun w => if noEdgeTie w then Ij j w else 0) :=
            raw'_finset_sum hβ.le Finset.univ _ fun j _ => hIjN_bd j
        _ = ∑ j : Fin q, raw' l β 0 (Ij j) := Finset.sum_congr rfl fun j _ => (hraw_eq_nt (Ij j)).symm
    have h2 : av' l β 0 Itgt ≤ ∑ j : Fin q, av' l β 0 (Ij j) := by
      dsimp [av']; rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right h1 hZ_b0_pos.le
    have h3 : ∑ j : Fin q, av' l β 0 (Ij j) ≤ (q : ℝ) * Real.exp (-c0 * (V' l : ℝ)) := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hj_l : Nj j ≤ l := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hl))
      exact (htailj j l hj_l (fun x => F x j) (fun x => hF x j) (fun x => coeff x j) (fun x => hcoeff x j)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg ((min_le_left _ _).trans (Finset.inf'_le cj (Finset.mem_univ j)))) (Nat.cast_nonneg _)))
    have hq_exp : (q : ℝ) ≤ Real.exp ((c0 / 4) * (V' l : ℝ)) := by
      have hN1 : N_abs ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
      have hlog : Real.log (q : ℝ) / (c0 / 4) ≤ (V' l : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (calc ⌈Real.log (q : ℝ) / (c0 / 4)⌉₊ ≤ l := by dsimp [N_abs] at hN1; omega
            _ ≤ l + 3 := by omega
            _ ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) (l + 3)))
      rw [← Real.exp_log hqp]
      have hmul := (div_le_iff₀ (show (0 : ℝ) < c0 / 4 by linarith)).mp hlog
      rw [mul_comm] at hmul
      exact Real.exp_le_exp.mpr hmul
    calc av' l β 0 Itgt ≤ (q : ℝ) * Real.exp (-c0 * (V' l : ℝ)) := h2.trans h3
      _ ≤ Real.exp ((c0 / 4) * (V' l : ℝ)) * Real.exp (-c0 * (V' l : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_exp (Real.exp_pos _).le
      _ ≤ Real.exp (-(c0 / 2) * (V' l : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
            have hVnn : (0 : ℝ) ≤ (V' l : ℝ) := Nat.cast_nonneg _
            linarith [mul_le_mul_of_nonneg_right hc0.le hVnn])
  have hab : |a l - β| ≤ δ := by
    have h := hNa l ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hl)))
    rw [Real.dist_eq] at h; exact h.le
  have hbb : |b l| ≤ δ := by
    have h := hNb l ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hl)))
    rw [Real.dist_eq, sub_zero] at h; exact h.le
  have htr_l := htrans l (a l) (b l) Itgt (ha l) hab hbb
    (fun _ => by dsimp [Itgt]; split_ifs <;> norm_num)
    (meas_read_nt S kind F (fun x j => (hF x j).1) coeff cval ε)
  have h2_exp : (2 : ℝ) ≤ Real.exp ((c0 / 8) * (V' l : ℝ)) := by
    have hN2 : N_abs2 ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
    have hlog : Real.log 2 / (c0 / 8) ≤ (V' l : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (calc ⌈Real.log 2 / (c0 / 8)⌉₊ ≤ l := by dsimp [N_abs2] at hN2; omega
          _ ≤ l + 3 := by omega
          _ ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) (l + 3)))
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hmul := (div_le_iff₀ (show (0 : ℝ) < c0 / 8 by linarith)).mp hlog
    rw [mul_comm] at hmul
    exact Real.exp_le_exp.mpr hmul
  calc av' l (a l) (b l) Itgt
      ≤ Real.exp ((c0 / 4) * (V' l : ℝ)) * Real.exp (-(c0 / 2) * (V' l : ℝ)) + Real.exp (-2 * (V' l : ℝ)) :=
        htr_l.trans (add_le_add (mul_le_mul_of_nonneg_left hb0_le (Real.exp_pos _).le) le_rfl)
    _ = Real.exp (-(c0 / 4) * (V' l : ℝ)) + Real.exp (-2 * (V' l : ℝ)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-(c0 / 4) * (V' l : ℝ)) := by
        have h2 : Real.exp (-2 * (V' l : ℝ)) ≤ Real.exp (-(c0 / 4) * (V' l : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have hVnn : (0 : ℝ) ≤ (V' l : ℝ) := Nat.cast_nonneg _
            linarith [mul_le_mul_of_nonneg_right hc0_le4 hVnn])
        linarith
    _ ≤ Real.exp ((c0 / 8) * (V' l : ℝ)) * Real.exp (-(c0 / 4) * (V' l : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos _).le
    _ = Real.exp (-(c0 / 8) * (V' l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

private lemma abs_av'_read_le (S : Finset EI') (o : Option ℕ) (F : ViewC S → ℝ)
    (hFm : Measurable[msViewC S] F) {M : ℝ} (hM : 1 ≤ M) (hF : ∀ z, |F z| ≤ M)
    (l : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) (x : X' l) :
    |av' l a b (read' S o F l x)| ≤ M := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hZ : 0 < raw' l a b (fun _ => 1) := raw'_one_pos ha b
  have hbd_r (w : W' l) : |read' S o F l x w| ≤ M := by
    cases o with
    | none => exact hF _
    | some k => dsimp [read']; by_cases h : k < len' w x <;> simp [h, abs_one, abs_zero, hM, hM0.le]
  have hrN_bd : PoisBd (fun w : W' l => if noEdgeTie w then read' S o F l x w else 0) :=
    poisBd_of_bdd M hM0.le (fun w => by split_ifs; exact hbd_r w; simp [hM0.le])
      (fun n e => meas_nt_read_clock S o F hFm x n e)
  have hc_bd (c : ℝ) : PoisBd (fun _ : W' l => c) :=
    poisBd_of_bdd |c| (abs_nonneg _) (fun _ => le_rfl) (fun _ _ => measurable_const)
  dsimp [av']; rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, abs_le]; constructor
  · rw [raw'_eq_nt_af a b (read' S o F l x)]
    have h1 := poisEW_mono (A := Finset.univ) zero_le_one ha.le
      (poisBd_mul (poisBd_wtA b) (hc_bd (-M))) (poisBd_mul (poisBd_wtA b) hrN_bd)
      (fun w => mul_le_mul_of_nonneg_left (by split_ifs; exact (abs_le.mp (hbd_r w)).1; linarith) (wtA_pos b w).le)
    rw [← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA] at h1
    rw [show (fun _ : W' l => -M) = fun w => (-M) * (1 : ℝ) from funext fun _ => by ring, raw'_mul_const, neg_mul] at h1
    exact h1
  · rw [raw'_eq_nt_af a b (read' S o F l x)]
    have h1 := poisEW_mono (A := Finset.univ) zero_le_one ha.le
      (poisBd_mul (poisBd_wtA b) hrN_bd) (poisBd_mul (poisBd_wtA b) (hc_bd M))
      (fun w => mul_le_mul_of_nonneg_left (by split_ifs; exact (abs_le.mp (hbd_r w)).2; linarith) (wtA_pos b w).le)
    rw [← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA] at h1
    rw [show (fun _ : W' l => M) = fun w => M * (1 : ℝ) from funext fun _ => by ring, raw'_mul_const] at h1
    exact h1

theorem full_theorem :
    ∀ β : ℝ, 0 < β → ∀ a b : ℕ → ℝ,
    (∀ l, 0 < a l) → Filter.Tendsto a Filter.atTop (nhds β) →
    Filter.Tendsto b Filter.atTop (nhds 0) →
    ∀ S : Finset EI',
    let C := ViewC S
    letI : MeasurableSpace C := msViewC S
    let read := read' S
    let center := fun (o : Option ℕ) (F : C → ℝ) =>
      Filter.limsup (fun l => av' l β 0 (read o F l 0)) Filter.atTop
    (∀ (o : Option ℕ) (F : C → ℝ), Measurable F →
      (∃ M : ℝ, ∀ z, |F z| ≤ M) →
      Filter.Tendsto (fun l => av' l (a l) (b l) (read o F l 0))
        Filter.atTop (nhds (center o F))) ∧
    (∀ q : ℕ, ∀ kind : Fin q → Option ℕ, ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ l ≥ N,
      ∀ F : X' l → Fin q → C → ℝ,
      (∀ x j, Measurable (F x j) ∧ ∀ z, |F x j z| ≤ M) →
      ∀ coeff : X' l → Fin q → ℝ, (∀ x j, |coeff x j| ≤ 1) →
      av' l (a l) (b l) (fun w =>
        if |∑ x : X' l, ∑ j : Fin q, coeff x j *
            (read (kind j) (F x j) l x w - center (kind j) (F x j))| > ε * (V' l : ℝ)
        then 1 else 0) ≤ Real.exp (-c * (V' l : ℝ))) ∧
    ∀ (o : Option ℕ) (F : C → ℝ), Measurable F →
    (∃ M : ℝ, ∀ z, |F z| ≤ M) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ N : ℕ, ∀ l ≥ N, ∀ r : ℕ,
    r₀ ≤ r → 0 < r → r ≤ l + 3 → ∀ n : ℕ, ∀ p : Fin n → X' l,
    let B := fun j : Fin n => cubeSet (p j) r
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    av' l (a l) (b l) (fun w =>
      if ∀ j : Fin n,
        |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, read o F l x w) - center o F| > ε
      then 1 else 0) ≤ Real.exp (-c * (n : ℝ) * (r : ℝ) ^ 3) := by
  intro β hβ a b ha ha_lim hb_lim S
  have hc2 := conjunct2 β hβ a b ha ha_lim hb_lim S
  refine ⟨?_, hc2, ?_⟩
  · -- Conjunct 1: from Conjunct 2 (q = 1, coeff = 1) + translation invariance!
    intro o F hFm ⟨M0, hF0⟩
    let M : ℝ := max M0 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hF : ∀ z, |F z| ≤ M := fun z => (hF0 z).trans (le_max_left _ _)
    have hread_bd (l : ℕ) (x : X' l) (w : W' l) : |read' S o F l x w| ≤ M := by
      cases o with
      | none => exact hF _
      | some k =>
        dsimp [read']
        by_cases h : k < len' w x
        · simp [h]; exact le_max_right M0 1
        · simp [h, hM.le]
    have hcen_bd : |Filter.limsup (fun l' => av' l' β 0 (read' S o F l' 0)) atTop| ≤ M := by
      have hlim := av'_read_zero_tendsto S hβ o F hFm hM hF
      have hread_bd (l : ℕ) : |av' l β 0 (read' S o F l 0)| ≤ M :=
        abs_av'_read_le S o F hFm (le_max_right M0 1) (fun z => hF z) l hβ 0 0
      exact le_of_tendsto hlim.abs (Filter.Eventually.of_forall hread_bd)
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨c, hc, N1, htail⟩ := hc2 1 (fun _ => o) M (ε / 2) hM (half_pos hε)
    let N2 : ℕ := ⌈Real.log (4 * M / ε) / c⌉₊ + 1
    refine ⟨max N1 N2, fun l hl => ?_⟩
    have hZ : 0 < raw' l (a l) (b l) (fun _ => 1) := raw'_one_pos (ha l) (b l)
    have hVp : (0 : ℝ) < (V' l : ℝ) := by dsimp [V']; positivity
    let cen := Filter.limsup (fun l' => av' l' β 0 (read' S o F l' 0)) atTop
    let Itgt (w : W' l) : ℝ :=
      if ε / 2 * (V' l : ℝ) < |∑ x : X' l, (read' S o F l x w - cen)| then 1 else 0
    have hbd_x (x : X' l) : PoisBd (fun w : W' l => if noEdgeTie w then read' S o F l x w - cen else 0) :=
      poisBd_of_bdd (2 * M) (by linarith) (fun w => by
        split_ifs
        · calc |read' S o F l x w - cen| ≤ |read' S o F l x w| + |cen| := abs_sub _ _
            _ ≤ M + M := add_le_add (hread_bd l x w) hcen_bd
            _ = 2 * M := by ring
        · simp [show 0 ≤ 2 * M by linarith]) fun n e => by
        have heq_x : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then read' S o F l x (clock' e t) - cen else 0) =
            fun t => (if noEdgeTie (clock' e t) then read' S o F l x (clock' e t) else 0) -
              cen * (if noEdgeTie (clock' e t) then (1 : ℝ) else 0) :=
          funext fun t => by split_ifs <;> ring
        rw [heq_x]
        exact (meas_nt_read_clock S o F hFm x n e).sub (measurable_const.mul (meas_nt_ind n e))
    have havg : av' l (a l) (b l) (read' S o F l 0) - cen =
        (V' l : ℝ)⁻¹ * av' l (a l) (b l) (fun w => ∑ x : X' l, (read' S o F l x w - cen)) := by
      have hlin (T : Finset (X' l)) :
          raw' l (a l) (b l) (fun w => ∑ x ∈ T, if noEdgeTie w then read' S o F l x w - cen else 0) =
          ∑ x ∈ T, raw' l (a l) (b l) (fun w => if noEdgeTie w then read' S o F l x w - cen else 0) := by
        induction T using Finset.induction with
        | empty => simp [raw'_eq_poisEW_wtA, poisEW]
        | insert x T hx ih =>
          have hT_bd : PoisBd (fun w => ∑ y ∈ T, if noEdgeTie w then read' S o F l y w - cen else 0) := by
            clear ih hx x
            induction T using Finset.induction with
            | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
            | insert y T' hy ih' =>
              rw [show (fun w => ∑ z ∈ insert y T', if noEdgeTie w then read' S o F l z w - cen else 0) =
                  fun w => (if noEdgeTie w then read' S o F l y w - cen else 0) +
                    ∑ z ∈ T', if noEdgeTie w then read' S o F l z w - cen else 0 from
                  funext fun w => Finset.sum_insert hy]
              exact poisBd_add (hbd_x y) ih'
          rw [raw'_eq_poisEW_wtA]
          rw [show (fun w => wtA (b l) w * ∑ y ∈ insert x T, if noEdgeTie w then read' S o F l y w - cen else 0) =
              fun w => wtA (b l) w * (if noEdgeTie w then read' S o F l x w - cen else 0) +
                wtA (b l) w * ∑ y ∈ T, if noEdgeTie w then read' S o F l y w - cen else 0 from
              funext fun w => by rw [Finset.sum_insert hx]; ring]
          rw [poisEW_add Finset.univ zero_le_one (poisBd_mul (poisBd_wtA (b l)) (hbd_x x))
                (poisBd_mul (poisBd_wtA (b l)) hT_bd),
              ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ih, Finset.sum_insert hx]
      have hsum_eq : raw' l (a l) (b l) (fun w => ∑ x : X' l, (read' S o F l x w - cen)) =
          ∑ x : X' l, (raw' l (a l) (b l) (read' S o F l x) - cen * raw' l (a l) (b l) (fun _ => 1)) := by
        rw [raw'_eq_nt_af (a l) (b l)]
        rw [show (fun w : W' l => if noEdgeTie w then ∑ x : X' l, (read' S o F l x w - cen) else 0) =
            fun w => ∑ x : X' l, if noEdgeTie w then read' S o F l x w - cen else 0 from
            funext fun w => by split_ifs <;> simp, hlin Finset.univ]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hadd_x := poisEW_add Finset.univ (a := a l) zero_le_one
          (poisBd_mul (poisBd_wtA (b l)) (hbd_x x))
          (poisBd_mul (poisBd_wtA (b l)) (poisBd_of_bdd |cen| (abs_nonneg _) (fun _ => le_rfl) (fun _ _ => measurable_const)))
        rw [show (fun w => wtA (b l) w * (if noEdgeTie w then read' S o F l x w - cen else 0) + wtA (b l) w * cen) =
            fun w => wtA (b l) w * ((if noEdgeTie w then read' S o F l x w - cen else 0) + cen) from
            funext fun _ => by ring] at hadd_x
        rw [← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA] at hadd_x
        have h1 : raw' l (a l) (b l) (fun w => (if noEdgeTie w then read' S o F l x w - cen else 0) + cen) =
            raw' l (a l) (b l) (read' S o F l x) := by
          rw [raw'_eq_nt_af (a l) (b l) (fun w => (if noEdgeTie w then read' S o F l x w - cen else 0) + cen),
              raw'_eq_nt_af (a l) (b l) (read' S o F l x)]
          exact congrArg (raw' l (a l) (b l)) (funext fun w => by split_ifs <;> ring)
        rw [h1, show (fun _ : W' l => cen) = fun w => cen * (1 : ℝ) from funext fun _ => by ring, raw'_mul_const] at hadd_x
        linarith
      dsimp [av']; rw [hsum_eq, Finset.sum_div]
      have hterm (x : X' l) : (raw' l (a l) (b l) (read' S o F l x) - cen * raw' l (a l) (b l) (fun _ => 1)) /
          raw' l (a l) (b l) (fun _ => 1) = av' l (a l) (b l) (read' S o F l 0) - cen := by
        rw [sub_div, mul_div_cancel_right₀ _ hZ.ne']; exact congrArg (· - cen) (av'_read_shift S o F l (a l) (b l) x)
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show ((Fintype.card (X' l) : ℕ) : ℝ) = (V' l : ℝ) by simp [X', V', ZMod.card]]
      exact (inv_mul_cancel_left₀ hVp.ne' _).symm
    have hpt_bd (w : W' l) : |∑ x : X' l, (read' S o F l x w - cen)| ≤
        ε / 2 * (V' l : ℝ) + (2 * M * (V' l : ℝ)) * Itgt w := by
      dsimp [Itgt]; split_ifs with hgt
      · rw [mul_one]
        have h1 : |∑ x : X' l, (read' S o F l x w - cen)| ≤ 2 * M * (V' l : ℝ) := calc
          _ ≤ ∑ x : X' l, (|read' S o F l x w| + |cen|) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_sub _ _)
          _ ≤ ∑ _ : X' l, (2 * M) := Finset.sum_le_sum fun x _ => by linarith [hread_bd l x w]
          _ = 2 * M * (V' l : ℝ) := by simp [X', V', ZMod.card, mul_comm]
        linarith [mul_nonneg (half_pos hε).le hVp.le]
      · rw [mul_zero, add_zero]; exact le_of_not_gt hgt
    have habs_le : |av' l (a l) (b l) (read' S o F l 0) - cen| ≤
        ε / 2 + 2 * M * av' l (a l) (b l) Itgt := by
      rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hVp)]
      have hItgtN_bd : PoisBd (fun w => if noEdgeTie w then Itgt w else 0) :=
        poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Itgt]; split_ifs <;> norm_num) fun n e => by
          have := meas_read_nt S (fun _ : Fin 1 => o) (fun _ _ => F) (fun _ _ => hFm)
            (fun _ _ => 1) (fun _ _ => cen) (ε / 2) n e
          simpa only [Fin.sum_univ_one, one_mul] using this
      have hS_bd : PoisBd (fun w => if noEdgeTie w then ∑ x : X' l, (read' S o F l x w - cen) else 0) :=
        poisBd_of_bdd (2 * M * (V' l : ℝ)) (by positivity) (fun w => by
          split_ifs
          · calc _ ≤ ∑ x : X' l, (|read' S o F l x w| + |cen|) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_sub _ _)
              _ ≤ ∑ _ : X' l, (2 * M) := Finset.sum_le_sum fun x _ => by linarith [hread_bd l x w]
              _ = 2 * M * (V' l : ℝ) := by simp [X', V', ZMod.card, mul_comm]
          · positivity)
          fun n e => by
            have heq_s : (fun t : Fin n → ℝ => if noEdgeTie (clock' e t) then ∑ x : X' l, (read' S o F l x (clock' e t) - cen) else 0) =
                fun t => ∑ x : X' l, if noEdgeTie (clock' e t) then read' S o F l x (clock' e t) - cen else 0 :=
              funext fun t => by split_ifs <;> simp
            rw [heq_s]; exact Finset.measurable_sum _ fun x _ => (hbd_x x).2 n e
      have hRHS_bd : PoisBd (fun w => ε / 2 * (V' l : ℝ) + 2 * M * (V' l : ℝ) * (if noEdgeTie w then Itgt w else 0)) :=
        poisBd_add (poisBd_of_bdd _ (by positivity) (fun _ => le_of_eq (abs_of_nonneg (by positivity))) (fun _ _ => measurable_const))
          (poisBd_const_mul _ hItgtN_bd)
      have hlin_r : poisEW Finset.univ 0 1 (a l) (fun w => wtA (b l) w *
          (ε / 2 * (V' l : ℝ) + 2 * M * (V' l : ℝ) * (if noEdgeTie w then Itgt w else 0))) =
          ε / 2 * (V' l : ℝ) * raw' l (a l) (b l) (fun _ => 1) +
          2 * M * (V' l : ℝ) * raw' l (a l) (b l) (fun w => if noEdgeTie w then Itgt w else 0) := by
        rw [show (fun w => wtA (b l) w * (ε / 2 * (V' l : ℝ) + 2 * M * (V' l : ℝ) * (if noEdgeTie w then Itgt w else 0))) =
            fun w => ε / 2 * (V' l : ℝ) * (wtA (b l) w * 1) +
              2 * M * (V' l : ℝ) * (wtA (b l) w * if noEdgeTie w then Itgt w else 0) from funext fun _ => by ring]
        rw [poisEW_add Finset.univ zero_le_one
              (poisBd_const_mul _ (poisBd_mul (poisBd_wtA (b l)) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))))
              (poisBd_const_mul _ (poisBd_mul (poisBd_wtA (b l)) hItgtN_bd)),
            poisEW_mul_const, poisEW_mul_const, ← raw'_eq_poisEW_wtA (F := fun _ => 1), ← raw'_eq_poisEW_wtA]
      have hraw_bd : |raw' l (a l) (b l) (fun w => ∑ x : X' l, (read' S o F l x w - cen))| ≤
          ε / 2 * (V' l : ℝ) * raw' l (a l) (b l) (fun _ => 1) +
          (2 * M * (V' l : ℝ)) * raw' l (a l) (b l) Itgt := by
        rw [raw'_eq_nt_af (a l) (b l), raw'_eq_nt_af (a l) (b l) Itgt, abs_le]; constructor
        · rw [raw'_eq_poisEW_wtA]
          have h1 := poisEW_mono (A := Finset.univ) zero_le_one (ha l).le
            (poisBd_mul (poisBd_wtA (b l)) (poisBd_const_mul (-1) hRHS_bd))
            (poisBd_mul (poisBd_wtA (b l)) hS_bd) fun w =>
              mul_le_mul_of_nonneg_left (by
                split_ifs with hnt
                · linarith [(abs_le.mp (hpt_bd w)).1]
                · simp; positivity) (wtA_pos (b l) w).le
          rw [show (fun w => wtA (b l) w * (-1 * (ε / 2 * (V' l : ℝ) + 2 * M * (V' l : ℝ) * if noEdgeTie w then Itgt w else 0))) =
              fun w => (-1) * (wtA (b l) w * (ε / 2 * (V' l : ℝ) + 2 * M * (V' l : ℝ) * if noEdgeTie w then Itgt w else 0))
              from funext fun _ => by ring, poisEW_mul_const, hlin_r] at h1
          rw [← raw'_eq_poisEW_wtA] at h1
          rw [raw'_eq_poisEW_wtA (F := fun _ => 1)] at h1
          linarith
        · rw [raw'_eq_poisEW_wtA]
          have h1 := poisEW_mono (A := Finset.univ) zero_le_one (ha l).le
            (poisBd_mul (poisBd_wtA (b l)) hS_bd)
            (poisBd_mul (poisBd_wtA (b l)) hRHS_bd) fun w =>
              mul_le_mul_of_nonneg_left (by
                split_ifs with hnt
                · linarith [(abs_le.mp (hpt_bd w)).2]
                · simp; positivity) (wtA_pos (b l) w).le
          rw [hlin_r] at h1; exact h1
      dsimp [av']; rw [abs_div, abs_of_pos hZ]
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hraw_bd hZ.le) (inv_nonneg.mpr hVp.le)
      refine h1.trans_eq ?_
      rw [add_div, mul_div_cancel_right₀ _ hZ.ne', mul_div_assoc]; field_simp [hVp.ne']
    have htl := htail l ((le_max_left _ _).trans hl) (fun _ _ => F) (fun _ _ => ⟨hFm, hF⟩) (fun _ _ => 1) (fun _ _ => by norm_num)
    simp only [Fin.sum_univ_one, one_mul] at htl
    have hexp_lt : 2 * M * Real.exp (-c * (V' l : ℝ)) < ε / 2 := by
      have hN2 : N2 ≤ l := (le_max_right _ _).trans hl
      have hlog : Real.log (4 * M / ε) / c < (V' l : ℝ) := by
        have h1 : ⌈Real.log (4 * M / ε) / c⌉₊ < l := by omega
        have h2 : (⌈Real.log (4 * M / ε) / c⌉₊ : ℝ) < (V' l : ℝ) := by
          exact_mod_cast h1.trans_le (calc l ≤ l + 3 := by omega
            _ ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) (l + 3))
        exact (Nat.le_ceil _).trans_lt h2
      have hlt1 : Real.log (4 * M / ε) < c * (V' l : ℝ) := by
        have h := (div_lt_iff₀ hc).mp hlog; rwa [mul_comm (V' l : ℝ) c] at h
      have hlt2 : 4 * M / ε < Real.exp (c * (V' l : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * M / ε)]; exact Real.exp_lt_exp.mpr hlt1
      have hlt3 : Real.exp (-c * (V' l : ℝ)) < ε / (4 * M) := by
        rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]; exact hlt2
      have := mul_lt_mul_of_pos_left hlt3 (by positivity : (0 : ℝ) < 2 * M)
      calc _ < 2 * M * (ε / (4 * M)) := this
        _ = ε / 2 := by field_simp [hM.ne']; ring
    rw [Real.dist_eq]
    change |av' l (a l) (b l) (read' S o F l 0) - cen| < ε
    have htl' : av' l (a l) (b l) Itgt ≤ Real.exp (-c * (V' l : ℝ)) := htl
    linarith [mul_le_mul_of_nonneg_left htl' (mul_pos (show (0 : ℝ) < 2 by norm_num) hM).le]
  · -- Conjunct 3: `cube_decouple_none` / `cube_decouple_some` / trivial `some 0`
    intro o F hFm ⟨M0, hF0⟩ ε hε
    let M : ℝ := max M0 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hF : ∀ z, |F z| ≤ M := fun z => (hF0 z).trans (le_max_left _ _)
    cases o with
    | none =>
      let μ := Filter.limsup (fun l' => av' l' β 0 (fun w => F (FCCC.CB7.view' S 0 w))) atTop
      have hμ : |μ| ≤ M := by
        have hlim := av'_read_none_lim hβ hM hFm hF
        exact le_of_tendsto hlim.abs (Filter.Eventually.of_forall fun l =>
          abs_av'_read_le S none F hFm (le_max_right M0 1) hF l hβ 0 0)
      obtain ⟨c_t, N_t, hc_t, h_tor⟩ := single_kind_tail_b0 S none hβ hM (half_pos hε)
      obtain ⟨c, hc, r₀, δ, hδ_pos, _, hdec⟩ := cube_decouple_none S hβ F hFm hM hF μ hμ hε hc_t
        (fun l' hl' coeff hcoeff => h_tor l' hl' (fun _ => F) (fun _ => ⟨hFm, hF⟩) coeff hcoeff)
      obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_lim δ hδ_pos
      obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb_lim δ hδ_pos
      exact ⟨c, hc, r₀, max Na Nb, fun l hl r hr0 hrp hrl n p hdisj =>
        hdec l (a l) (b l) (ha l)
          (by have h := hNa l ((le_max_left _ _).trans hl); rw [Real.dist_eq] at h; exact h.le)
          (by have h := hNb l ((le_max_right _ _).trans hl); rw [Real.dist_eq, sub_zero] at h; exact h.le)
          r hr0 hrp hrl n p hdisj⟩
    | some k =>
      cases k with
      | zero =>
        refine ⟨1, zero_lt_one, 1, 0, fun l _ r _ hrp _ n p hdisj => ?_⟩
        by_cases hn : n = 0
        · subst hn; rw [show (fun w : W' l => if ∀ j : Fin 0, _ then (1 : ℝ) else 0) = fun _ => 1 from funext fun _ => by simp, av'_one (ha l) (b l)]; simp
        · have hcen : Filter.limsup (fun l' => av' l' β 0 (read' S (some 0) F l' 0)) atTop = 1 := by
            have heq (l' : ℕ) : av' l' β 0 (read' S (some 0) F l' 0) = 1 := by
              have : read' S (some 0) F l' 0 = fun _ => 1 := funext fun w => ite_eq_left (len'_pos w 0)
              rw [this, av'_one hβ 0]
            simp_rw [heq]; exact tendsto_const_nhds.limsup_eq
          have hz : (fun w : W' l =>
              if ∀ j : Fin n, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, read' S (some 0) F l x w) -
                  Filter.limsup (fun l' => av' l' β 0 (read' S (some 0) F l' 0)) atTop|
              then (1 : ℝ) else 0) = fun _ => 0 := funext fun w => by
            refine ite_eq_right fun hall => ?_
            have hj := hall ⟨0, Nat.pos_of_ne_zero hn⟩
            have hne : (cubeSet (p ⟨0, Nat.pos_of_ne_zero hn⟩) r).Nonempty := by
              refine ⟨p ⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_image.mpr ⟨fun _ => ⟨0, hrp⟩, Finset.mem_univ _, by simp⟩⟩
            have hsum : ∑ x ∈ cubeSet (p ⟨0, Nat.pos_of_ne_zero hn⟩) r, read' S (some 0) F l x w =
                ((cubeSet (p ⟨0, Nat.pos_of_ne_zero hn⟩) r).card : ℝ) := by
              dsimp [read']; rw [Finset.sum_congr rfl fun x _ => ite_eq_left (len'_pos w x)]; simp
            rw [hsum, hcen, inv_mul_cancel₀ (by exact_mod_cast hne.card_pos.ne'), sub_self, abs_zero] at hj
            linarith
          rw [hz, av'_eq_zero_of_bound (ha l) (b l) fun _ => rfl]
          exact (Real.exp_pos _).le
      | succ k' =>
        let p_lim := Filter.limsup (fun l' => av' l' β 0 (read' S (some (k' + 1)) F l' 0)) atTop
        obtain ⟨c_t, N_t, hc_t, h_tor⟩ := single_kind_tail_b0 S (some (k' + 1)) hβ hM (show 0 < ε / 4 by positivity)
        obtain ⟨c, hc, r₀, δ, hδ_pos, _, hdec⟩ := cube_decouple_some (k' + 1) (Nat.succ_pos k') hβ p_lim hε hc_t
          (fun l' hl' => by simpa [read', one_mul] using h_tor l' hl' (fun _ => F) (fun _ => ⟨hFm, hF⟩) (fun _ => 1) (fun _ => by norm_num))
        obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_lim δ hδ_pos
        obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb_lim δ hδ_pos
        exact ⟨c, hc, r₀, max Na Nb, fun l hl r hr0 hrp hrl n p hdisj =>
          hdec l (a l) (b l) (ha l)
            (by have h := hNa l ((le_max_left _ _).trans hl); rw [Real.dist_eq] at h; exact h.le)
            (by have h := hNb l ((le_max_right _ _).trans hl); rw [Real.dist_eq, sub_zero] at h; exact h.le)
            r hr0 hrp hrl n p hdisj⟩

end FCCC.Asm
end
