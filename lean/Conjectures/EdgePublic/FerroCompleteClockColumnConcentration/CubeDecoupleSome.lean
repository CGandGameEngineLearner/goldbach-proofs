import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.CubeDecouple

noncomputable section
namespace FCCC.CD

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.CB7
open scoped Classical Topology


private lemma poisBd_of_len'_inv {l : ℕ} (P : (X' l → ℕ) → Prop) :
    PoisBd (fun w : W' l => if noEdgeTie w ∧ P (len' w) then (1 : ℝ) else 0) := by
  refine poisBd_of_bdd 1 zero_le_one (fun _ => by split_ifs <;> norm_num) fun m e => ?_
  let ord (t : Fin m → ℝ) : Fin m × Fin m → Bool := fun q => decide (t q.1 ≤ t q.2)
  have hord_m : Measurable ord := measurable_pi_iff.mpr fun q => measurable_to_countable' fun c => by
    cases c
    · rw [show (fun t : Fin m → ℝ => decide (t q.1 ≤ t q.2)) ⁻¹' {false} = {t | t q.2 < t q.1} by
        ext; simp [not_le]]
      exact measurableSet_lt (measurable_pi_apply q.2) (measurable_pi_apply q.1)
    · rw [show (fun t : Fin m → ℝ => decide (t q.1 ≤ t q.2)) ⁻¹' {true} = {t | t q.1 ≤ t q.2} by
        ext; simp]
      exact measurableSet_le (measurable_pi_apply q.1) (measurable_pi_apply q.2)
  have hfac (t1 t2 : Fin m → ℝ) (ho : ord t1 = ord t2) :
      (if noEdgeTie (clock' e t1) ∧ P (len' (clock' e t1)) then (1 : ℝ) else 0) =
      (if noEdgeTie (clock' e t2) ∧ P (len' (clock' e t2)) then (1 : ℝ) else 0) := by
    have hle (i j : Fin m) : t1 i ≤ t1 j ↔ t2 i ≤ t2 j := by simpa [ord] using congrFun ho (i, j)
    have heq (i j : Fin m) : t1 i = t1 j ↔ t2 i = t2 j := by rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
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
    by_cases h1 : noEdgeTie (clock' e t1)
    · let reps : List (Fin m) :=
        ((List.finRange m).filter fun i => decide (∀ j : Fin m, t1 j = t1 i → i ≤ j)).mergeSort
          (fun i j => decide (t1 i ≤ t1 j))
      have hrep_pw (t : Fin m → ℝ) (ht : ∀ i j, t1 i ≤ t1 j ↔ t i ≤ t j) :
          (reps.map fun i => (e i, t i)).Pairwise fun a b => a.2 < b.2 := by
        have hp := List.pairwise_mergeSort (le := fun i j : Fin m => decide (t1 i ≤ t1 j))
          (by intro (a : Fin m) b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
          (by intro (a : Fin m) b; simpa [decide_eq_true_eq] using le_total (t1 a) (t1 b))
          ((List.finRange m).filter fun i => decide (∀ j : Fin m, t1 j = t1 i → i ≤ j))
        have hnd : reps.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange m).filter _)
        rw [List.pairwise_map]; refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hle1 : t1 reps[i] ≤ t1 reps[j] := by simpa using List.pairwise_iff_getElem.mp hp i j hi hj hij
        have hne_idx : reps[i] ≠ reps[j] := fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp h)
        have hmin_a : ∀ j', t1 j' = t1 reps[i] → reps[i] ≤ j' := by
          simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hi))).2
        have hmin_b : ∀ j', t1 j' = t1 reps[j] → reps[j] ≤ j' := by
          simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hj))).2
        exact not_le.mp fun h => (not_le.mpr (lt_of_le_of_ne hle1 fun he' =>
          hne_idx (le_antisymm (hmin_a _ he'.symm) (hmin_b _ he')))) ((ht _ _).mpr h)
      have hrep_mem (t : Fin m → ℝ) (ht : ∀ i j, t1 i = t1 j ↔ t i = t j)
          (hnt' : noEdgeTie (clock' e t)) (z : E' l × ℝ) :
          z ∈ reps.map (fun i => (e i, t i)) ↔ z.2 ∈ clock' e t z.1 := by
        simp only [List.mem_map, clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl, rfl⟩
        · rintro ⟨i, hei, hti⟩
          let S := Finset.univ.filter fun j : Fin m => t1 j = t1 i
          have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let i0 := S.min' hSne
          have hi0_eq : t1 i0 = t1 i := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hi0_mem : i0 ∈ reps := by
            rw [(List.mergeSort_perm _ _).mem_iff]
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact fun j hj => Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hi0_eq⟩)
          have hti0 : t i0 = z.2 := ((ht i0 i).mp hi0_eq).trans hti
          have hei0 : e i0 = z.1 := hnt' (e i0) z.1 (t i0)
            (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i0, rfl, rfl⟩)
            z.2 (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hei, hti⟩) hti0
          exact ⟨i0, hi0_mem, Prod.ext hei0 hti0⟩
      have hpeq : perm' (clock' e t1) = perm' (clock' e t2) := by
        rw [perm'_eq_of_strict_list _ _ (hrep_pw t1 fun _ _ => Iff.rfl) (hrep_mem t1 (fun _ _ => Iff.rfl) h1),
            perm'_eq_of_strict_list _ _ (hrep_pw t2 hle) (hrep_mem t2 heq (hnt.mp h1))]
        simp only [List.foldl_map]
      have hlen_eq : len' (clock' e t1) = len' (clock' e t2) := funext fun z => by simp only [len', hpeq]
      exact if_congr (and_congr hnt (by rw [hlen_eq])) rfl rfl
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 (hnt.mpr h.1))]
  let pick (o : Fin m × Fin m → Bool) : ℝ :=
    if h : ∃ t : Fin m → ℝ, ord t = o then
      (if noEdgeTie (clock' e h.choose) ∧ P (len' (clock' e h.choose)) then 1 else 0) else 0
  have hcomp : (fun t : Fin m → ℝ => if noEdgeTie (clock' e t) ∧ P (len' (clock' e t)) then (1 : ℝ) else 0) = pick ∘ ord :=
    funext fun t => by
      dsimp [Function.comp_apply, pick]
      have hex : ∃ t' : Fin m → ℝ, ord t' = ord t := ⟨t, rfl⟩
      rw [dite_eq_left hex]; exact hfac t hex.choose hex.choose_spec.symm
  rw [hcomp]; exact (measurable_of_finite pick).comp hord_m

private lemma poisBd_long_bad {l : ℕ} (k : ℕ) (p_lim thresh : ℝ) :
    PoisBd (fun w : W' l =>
      if noEdgeTie w ∧ thresh < |∑ z : X' l, ((if k < len' w z then (1 : ℝ) else 0) - p_lim)|
      then (1 : ℝ) else 0) :=
  poisBd_of_len'_inv fun f => thresh < |∑ z : X' l, ((if k < f z then (1 : ℝ) else 0) - p_lim)|

private lemma poisEW_wrap_tail_le {r k : ℕ} (hr3 : 3 ≤ r) (hk : 0 < k) {β ε : ℝ} (hβ : 0 < β) :
    let c0 : ℝ := ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3
    let E_wrap (w : W' (r - 3)) : ℝ := if c0 < (tickCount (wrapE r) w : ℝ) then 1 else 0
    av' (r - 3) β 0 E_wrap ≤ Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) := by
  intro c0 E_wrap
  have hZ_b0_pos : 0 < raw' (r - 3) β 0 (fun _ => 1) := raw'_one_pos_cd hβ.le 0
  have hEwrap_bd : PoisBd E_wrap := poisBd_ind_tick_ge (wrapE r) c0
  dsimp [av']; rw [div_le_iff₀ hZ_b0_pos, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
  have hdisj_iw : Disjoint (intE r) (wrapE r) := disjoint_compl_left
  have hunion_iw : intE r ∪ wrapE r = (Finset.univ : Finset (E' (r - 3))) := by ext e; simp [intE]
  have hmg := poisEW_wtA_merge_prod_le hdisj_iw zero_le_one hβ.le 0
    (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
    hEwrap_bd (fun _ => zero_le_one) (fun _ => by dsimp [E_wrap]; split_ifs <;> norm_num)
  have hew (w : W' (r - 3)) : E_wrap (restrictW (wrapE r) w) = E_wrap w := by
    dsimp [E_wrap]; refine if_congr (by
      have : tickCount (wrapE r) (restrictW (wrapE r) w) = tickCount (wrapE r) w :=
        Finset.sum_congr rfl fun e he => by simp [restrictW, he]
      rw [this]) rfl rfl
  simp_rw [one_mul, mul_one, hew] at hmg; rw [hunion_iw] at hmg
  have hK_pt (w2 : W' (r - 3)) :
      (4 : ℝ) ^ tickCount (wrapE r) w2 * E_wrap w2 ≤
      Real.exp (-c0) * (4 * Real.exp 1) ^ tickCount (wrapE r) w2 := by
    dsimp [E_wrap]
    split_ifs with hgt
    · rw [mul_one, mul_pow, mul_left_comm]
      refine le_mul_of_one_le_right (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _) ?_
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · rw [mul_zero]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)
  have h4e : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hK_pois := poisEW_mono (A := wrapE r) zero_le_one hβ.le
    (poisBd_mul (poisBd_pow_tick (wrapE r) (by norm_num : (1 : ℝ) ≤ 4)) hEwrap_bd)
    (poisBd_const_mul (Real.exp (-c0)) (poisBd_pow_tick (wrapE r) h4e)) hK_pt
  rw [poisEW_mul_const, poisEW_pow_tick_eq (wrapE r) zero_le_one h4e, sub_zero, mul_one,
      wrapE_card hr3] at hK_pois
  have hZ_sub : poisEW (intE r) 0 1 β (wtA 0) ≤
      poisEW (Finset.univ : Finset (E' (r - 3))) 0 1 β (wtA 0) := by
    have h := poisEW_wtA_ge_subset hdisj_iw zero_le_one hβ.le 0
      (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
      (fun _ => zero_le_one)
    simp_rw [mul_one] at h; rw [hunion_iw] at h; exact h
  have he_le3 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hK_exp : Real.exp (-c0) * Real.exp (β / 2 * (4 * Real.exp 1) * ((3 * r ^ 2 : ℕ) : ℝ)) ≤
      Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    push_cast; dsimp [c0]
    have hmul := mul_le_mul_of_nonneg_right
      (show 6 * β * Real.exp 1 ≤ 18 * β by linarith [mul_le_mul_of_nonneg_left he_le3 hβ.le]) (sq_nonneg (r : ℝ))
    linarith
  have hZ_in_nn : 0 ≤ poisEW (intE r) 0 1 β (wtA 0) :=
    poisEW_nonneg zero_le_one hβ.le fun w => (wtA_pos 0 w).le
  have _ := hk
  calc poisEW (Finset.univ : Finset (E' (r - 3))) 0 1 β (fun w => wtA 0 w * E_wrap w)
      ≤ poisEW (intE r) 0 1 β (wtA 0) * poisEW (wrapE r) 0 1 β (fun w2 => (4 : ℝ) ^ tickCount (wrapE r) w2 * E_wrap w2) := hmg
    _ ≤ poisEW (intE r) 0 1 β (wtA 0) * (Real.exp (-c0) * Real.exp (β / 2 * (4 * Real.exp 1) * ((3 * r ^ 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hK_pois hZ_in_nn
    _ ≤ poisEW (Finset.univ : Finset (E' (r - 3))) 0 1 β (wtA 0) *
          Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) :=
        mul_le_mul hZ_sub hK_exp
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (poisEW_nonneg zero_le_one hβ.le fun w => (wtA_pos 0 w).le)
    _ = Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) *
          poisEW (Finset.univ : Finset (E' (r - 3))) 0 1 β (fun w => wtA 0 w * 1) := by
        simp_rw [mul_one]; ring

private lemma raw'_long_bad_eq {l : ℕ} (k : ℕ) (p_lim thresh a b : ℝ) :
    raw' l a b (fun w =>
      if noEdgeTie w ∧ thresh < |∑ z : X' l, ((if k < len' w z then (1 : ℝ) else 0) - p_lim)|
      then (1 : ℝ) else 0) =
    raw' l a b (fun w =>
      if thresh < |∑ z : X' l, ((if k < len' w z then (1 : ℝ) else 0) - p_lim)|
      then (1 : ℝ) else 0) := by
  dsimp [raw']; refine tsum_congr fun m => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  have hbad : (volume : Measure (Fin m → ℝ)) {t | ∃ i j : Fin m, i ≠ j ∧ t i = t j} = 0 := by
    have : {t : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ t i = t j} =
        ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {t : Fin m → ℝ | t i = t j} := by ext; simp
    rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => volume_diag_zero hij
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht _ => ?_
  have hinj : Function.Injective t := fun i j h => by
    by_contra hne; exact ht ⟨i, j, hne, h⟩
  simp [noEdgeTie_clock'_of_inj e t hinj]


private lemma cube_some_fac_bd {l r k : ℕ} (hk : 0 < k) (hr3 : 3 ≤ r) (hr_lt : r < l + 3)
    (pj : X' l) {β a b p_lim ε c_t η c1 : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hc_t : 0 < c_t) (ha : 0 < a) (ha_ub : a ≤ β + 1)
    {δ : ℝ} (hab : |a - β| ≤ δ) (hbb : |b| ≤ δ)
    (hη_ct : η ≤ c_t / 4) (hη_e : η ≤ ε / (16 * (k : ℝ)))
    (hc1_ct : c1 ≤ c_t / 2) (hc1_2 : c1 ≤ 2) (hc1_e : c1 ≤ ε / (16 * (k : ℝ)))
    (htrans : ∀ (l' : ℕ) (a' b' : ℝ) (E : W' l' → ℝ),
      0 < a' → |a' - β| ≤ δ → |b'| ≤ δ → (∀ w, 0 ≤ E w ∧ E w ≤ 1) →
      (∀ m (e : Fin m → E' l'), Measurable fun t => E (clock' e t)) →
      av' l' a' b' E ≤ Real.exp (η * (V' l' : ℝ)) * av' l' β 0 E + Real.exp (-2 * (V' l' : ℝ)))
    (htor_r : av' (r - 3) β 0 (fun w =>
      if ε / 4 * (V' (r - 3) : ℝ) < |∑ x : X' (r - 3), ((if k < len' w x then (1 : ℝ) else 0) - p_lim)|
      then 1 else 0) ≤ Real.exp (-c_t * (V' (r - 3) : ℝ))) :
    let B := cubeSet pj r
    let GtorN (w' : W' (r - 3)) : ℝ :=
      if noEdgeTie w' ∧ ε / 2 * (V' (r - 3) : ℝ) <
        |∑ z : X' (r - 3), ((if k < len' w' z then (1 : ℝ) else 0) - p_lim)| then 1 else 0
    poisEW (intEdges B) 0 1 a (fun wj => wtAOn B b wj * GtorN (fun e' => if e' ∈ intE r then wj (torEmbE pj r e') else ∅)) /
      poisEW (intEdges B) 0 1 a (wtAOn B b) ≤
    3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
  intro B GtorN
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hV_eq : V' (r - 3) = r ^ 3 := by dsimp [V']; rw [Nat.sub_add_cancel hr3]
  have hVr : (V' (r - 3) : ℝ) = (r : ℝ) ^ 3 := by exact_mod_cast hV_eq
  let c0 : ℝ := ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3
  have hGtorN_bd : PoisBd GtorN := poisBd_long_bad k p_lim (ε / 2 * (V' (r - 3) : ℝ))
  have hnum := poisEW_pushE_eq hr3 hr_lt pj a b GtorN
  have hden := poisEW_pushE_eq hr3 hr_lt pj a b (fun _ => 1)
  simp_rw [mul_one] at hden
  rw [hnum, hden]
  have htor1 := poisEW_intE_av_le_torus hr3 ha.le b hGtorN_bd (fun _ => by dsimp [GtorN]; split_ifs <;> norm_num)
  have hres_bd : PoisBd (fun w => GtorN (restrictW (intE r) w)) := poisBd_restrictW_cd (intE r) hGtorN_bd
  have htr := htrans (r - 3) a b (fun w => GtorN (restrictW (intE r) w)) ha hab hbb
    (fun _ => by dsimp [GtorN]; split_ifs <;> norm_num) hres_bd.2
  let E_longN (w : W' (r - 3)) : ℝ :=
    if noEdgeTie w ∧ ε / 4 * (V' (r - 3) : ℝ) <
      |∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - p_lim)|
    then 1 else 0
  let E_wrap (w : W' (r - 3)) : ℝ := if c0 < (tickCount (wrapE r) w : ℝ) then 1 else 0
  have hElong_bd : PoisBd E_longN := poisBd_long_bad k p_lim (ε / 4 * (V' (r - 3) : ℝ))
  have hEwrap_bd : PoisBd E_wrap := poisBd_ind_tick_ge (wrapE r) c0
  have hsum_bd : PoisBd (fun w => E_longN w + E_wrap w) := poisBd_add hElong_bd hEwrap_bd
  have hZ_b0_pos : 0 < raw' (r - 3) β 0 (fun _ => 1) := raw'_one_pos_cd hβ.le 0
  have hle_b0 : raw' (r - 3) β 0 (fun w => GtorN (restrictW (intE r) w)) ≤
      raw' (r - 3) β 0 E_longN + raw' (r - 3) β 0 E_wrap := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    have h1 := poisEW_le_of_ae (A := Finset.univ) (lo := 0) (hi := 1) (a := β) zero_le_one hβ.le
      (poisBd_mul (poisBd_wtA 0) hres_bd) (poisBd_mul (poisBd_wtA 0) hsum_bd)
      fun m e _ => Filter.Eventually.of_forall fun t _ hinj => by
        refine mul_le_mul_of_nonneg_left ?_ (wtA_pos 0 _).le
        have hnt_full : noEdgeTie (clock' e t) := noEdgeTie_clock'_of_inj e t hinj
        set w := clock' e t
        by_cases hg : noEdgeTie (restrictW (intE r) w) ∧
            ε / 2 * (V' (r - 3) : ℝ) < |∑ z : X' (r - 3), ((if k < len' (restrictW (intE r) w) z then (1 : ℝ) else 0) - p_lim)|
        · rw [show GtorN (restrictW (intE r) w) = 1 from ite_eq_left hg]
          by_cases hwr : c0 < (tickCount (wrapE r) w : ℝ)
          · have hEw1 : E_wrap w = 1 := ite_eq_left hwr
            have hEl0 : 0 ≤ E_longN w := by dsimp [E_longN]; split_ifs <;> norm_num
            rw [hEw1]; exact le_add_of_nonneg_left hEl0
          · push Not at hwr
            let w1 := restrictW (intE r) w; let w2 := restrictW (wrapE r) w
            have hw_eq : w = mergeW w1 w2 := funext fun e' => by
              dsimp [mergeW, w1, w2, restrictW]; by_cases h : e' ∈ wrapE r <;> simp [intE, h]
            have hdiff := long_sum_diff_le_tickCount (disjoint_compl_left (a := wrapE r)) (hw_eq ▸ hnt_full)
              (fun e' he' => by dsimp [w1, restrictW, intE]; rw [ite_eq_right he'])
              (fun e' he' => by dsimp [w2, restrictW]; rw [ite_eq_right he'])
              (fun e1 e2 u1 u2 hu1 hu2 hu => by
                dsimp [w1, w2, restrictW] at hu1 hu2
                split_ifs at hu1 with h1'
                · split_ifs at hu2 with h2'
                  · exact absurd (hnt_full e1 e2 u1 hu1 u2 hu2 hu ▸ h2') (Finset.mem_compl.mp h1')
                  · exact absurd hu2 (Finset.notMem_empty _)
                · exact absurd hu1 (Finset.notMem_empty _))
              Finset.univ k
            rw [← hw_eq] at hdiff
            have htc_w2 : tickCount (wrapE r) w2 = tickCount (wrapE r) w :=
              Finset.sum_congr rfl fun e' he' => by simp [w2, restrictW, he']
            rw [htc_w2] at hdiff
            have hdiff_bd : |∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) -
                (if k < len' w1 z then (1 : ℝ) else 0))| ≤ ε / 4 * (V' (r - 3) : ℝ) := by
              rw [hVr]
              calc |∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - (if k < len' w1 z then (1 : ℝ) else 0))|
                  ≤ 2 * (k : ℝ) * (tickCount (wrapE r) w : ℝ) := hdiff
                _ ≤ 2 * (k : ℝ) * c0 := mul_le_mul_of_nonneg_left hwr (mul_nonneg (by norm_num) hkp.le)
                _ = ε / 4 * (r : ℝ) ^ 3 := by dsimp [c0]; field_simp [hkp.ne']; ring
            have htri : |∑ z : X' (r - 3), ((if k < len' w1 z then (1 : ℝ) else 0) - p_lim)| ≤
                |∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - (if k < len' w1 z then (1 : ℝ) else 0))| +
                |∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - p_lim)| := by
              rw [show ∑ z : X' (r - 3), ((if k < len' w1 z then (1 : ℝ) else 0) - p_lim) =
                  -(∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - (if k < len' w1 z then (1 : ℝ) else 0))) +
                  ∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - p_lim) by
                rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by ring]
              have ha' := abs_add_le
                (-(∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - (if k < len' w1 z then (1 : ℝ) else 0))))
                (∑ z : X' (r - 3), ((if k < len' w z then (1 : ℝ) else 0) - p_lim))
              rwa [abs_neg] at ha'
            have hlong1 : E_longN w = 1 := ite_eq_left ⟨hnt_full, by linarith [hg.2]⟩
            have hwrap0 : 0 ≤ E_wrap w := by dsimp [E_wrap]; split_ifs <;> norm_num
            rw [hlong1]; exact le_add_of_nonneg_right hwrap0
        · rw [show GtorN (restrictW (intE r) w) = 0 from ite_eq_right hg]
          exact add_nonneg (by dsimp [E_longN]; split_ifs <;> norm_num) (by dsimp [E_wrap]; split_ifs <;> norm_num)
    refine h1.trans_eq ?_
    rw [show (fun w => wtA 0 w * (E_longN w + E_wrap w)) =
        fun w => wtA 0 w * E_longN w + wtA 0 w * E_wrap w from funext fun _ => mul_add _ _ _]
    exact poisEW_add Finset.univ zero_le_one
      (poisBd_mul (poisBd_wtA 0) hElong_bd) (poisBd_mul (poisBd_wtA 0) hEwrap_bd)
  have hlong_av : av' (r - 3) β 0 E_longN ≤ Real.exp (-c_t * (r : ℝ) ^ 3) := by
    dsimp [av']; rw [raw'_long_bad_eq, ← hVr]; exact htor_r
  have hwrap_av : av' (r - 3) β 0 E_wrap ≤ Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) :=
    poisEW_wrap_tail_le hr3 hk hβ
  have hav_b0 : av' (r - 3) β 0 (fun w => GtorN (restrictW (intE r) w)) ≤
      Real.exp (-c_t * (r : ℝ) ^ 3) + Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) := by
    have h1 : av' (r - 3) β 0 (fun w => GtorN (restrictW (intE r) w)) ≤
        av' (r - 3) β 0 E_longN + av' (r - 3) β 0 E_wrap := by
      dsimp [av']; rw [← add_div]; exact div_le_div_of_nonneg_right hle_b0 hZ_b0_pos.le
    exact h1.trans (add_le_add hlong_av hwrap_av)
  have htr2 : av' (r - 3) a b (fun w => GtorN (restrictW (intE r) w)) ≤
      3 * Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
    have hr3_nn : (0 : ℝ) ≤ (r : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg r) 3
    have hb_nn : (0 : ℝ) ≤ 18 * (β + 1) * (r : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hA_le : Real.exp (η * (r : ℝ) ^ 3) * Real.exp (-c_t * (r : ℝ) ^ 3) ≤
        Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hc' := mul_le_mul_of_nonneg_right (show η + -c_t ≤ -c1 by linarith) hr3_nn
      linarith
    have hB_le : Real.exp (η * (r : ℝ) ^ 3) *
        Real.exp (18 * β * (r : ℝ) ^ 2 - ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3) ≤
        Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hr2_nn : (0 : ℝ) ≤ 18 * (r : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have h2e : ε / (8 * (k : ℝ)) = 2 * (ε / (16 * (k : ℝ))) := by ring
      have hc' := mul_le_mul_of_nonneg_right (show η - ε / (8 * (k : ℝ)) ≤ -c1 by linarith) hr3_nn
      linarith
    have hC_le : Real.exp (-2 * (r : ℝ) ^ 3) ≤
        Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
      refine Real.exp_le_exp.mpr ?_
      have hc' := mul_le_mul_of_nonneg_right (show (-2 : ℝ) ≤ -c1 by linarith) hr3_nn
      linarith
    rw [hVr] at htr
    have hstep := htr.trans (add_le_add (mul_le_mul_of_nonneg_left hav_b0 (Real.exp_pos _).le) le_rfl)
    rw [mul_add] at hstep
    linarith
  calc poisEW (intE r) 0 1 a (fun w' => wtA b w' * GtorN w') / poisEW (intE r) 0 1 a (wtA b)
      ≤ Real.exp (6 * a * (r : ℝ) ^ 2) * (3 * Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) :=
        htor1.trans (mul_le_mul_of_nonneg_left htr2 (Real.exp_pos _).le)
    _ ≤ Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (3 * Real.exp (18 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = 3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring


private lemma poisEW_bdry_prod_tail_le {l n r : ℕ} (B : Fin n → Finset (X' l))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (I : Finset (Fin n)) {a β c0 : ℝ} (ha : 0 ≤ a) (ha_ub : a ≤ β + 1) (hβ : 0 < β)
    (hBbd_card : ((Finset.univ.biUnion fun j => bdryEdges (B j)).card : ℝ) ≤ 6 * (n : ℝ) * (r : ℝ) ^ 2) :
    let Bbd := Finset.univ.biUnion fun j => bdryEdges (B j)
    let KI (w : W' l) : ℝ := ∏ j ∈ Iᶜ, if c0 < (tickCount (bdryEdges (B j)) w : ℝ) then (1 : ℝ) else 0
    poisEW Bbd 0 1 a (fun w2 => (4 : ℝ) ^ tickCount Bbd w2 * KI w2) ≤
      Real.exp (-c0 * (Iᶜ.card : ℝ)) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) := by
  intro Bbd KI
  let Kj (j : Fin n) (w : W' l) : ℝ := if c0 < (tickCount (bdryEdges (B j)) w : ℝ) then 1 else 0
  have hKI_bd : PoisBd KI := poisBd_finset_prod Iᶜ _ fun j _ => poisBd_ind_tick_ge (bdryEdges (B j)) c0
  have hK_pt (w2 : W' l) :
      (4 : ℝ) ^ tickCount Bbd w2 * KI w2 ≤
      Real.exp (-c0 * (Iᶜ.card : ℝ)) * (36 : ℝ) ^ tickCount Bbd w2 := by
    have hprod_K : KI w2 ≤ Real.exp (-c0 * (Iᶜ.card : ℝ)) * (Real.exp 1) ^ (∑ j ∈ Iᶜ, tickCount (bdryEdges (B j)) w2) := by
      calc KI w2 ≤ ∏ j ∈ Iᶜ, (Real.exp (-c0) * (Real.exp 1) ^ tickCount (bdryEdges (B j)) w2) := by
            refine finset_prod_le_prod' (fun _ _ => by split_ifs <;> norm_num) fun j _ => ?_
            split_ifs with hgt
            · rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
            · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)
        _ = (∏ _ ∈ Iᶜ, Real.exp (-c0)) * ∏ j ∈ Iᶜ, (Real.exp 1) ^ tickCount (bdryEdges (B j)) w2 :=
            Finset.prod_mul_distrib
        _ = Real.exp (-c0 * (Iᶜ.card : ℝ)) * (Real.exp 1) ^ (∑ j ∈ Iᶜ, tickCount (bdryEdges (B j)) w2) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum]; congr 2; ring
    have hsum_le : ∑ j ∈ Iᶜ, tickCount (bdryEdges (B j)) w2 ≤ 2 * tickCount Bbd w2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (bdry_sum_le_twice B hdisj w2)
    have hpow_le : (Real.exp 1) ^ (∑ j ∈ Iᶜ, tickCount (bdryEdges (B j)) w2) ≤ (9 : ℝ) ^ tickCount Bbd w2 := by
      calc (Real.exp 1) ^ (∑ j ∈ Iᶜ, tickCount (bdryEdges (B j)) w2)
          ≤ (Real.exp 1) ^ (2 * tickCount Bbd w2) := pow_le_pow_right₀ (Real.one_le_exp zero_le_one) hsum_le
        _ = (Real.exp 2) ^ tickCount Bbd w2 := by rw [pow_mul, ← Real.exp_nat_mul]; norm_num
        _ ≤ (9 : ℝ) ^ tickCount Bbd w2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_two_le_nine _
    calc (4 : ℝ) ^ tickCount Bbd w2 * KI w2
        ≤ (4 : ℝ) ^ tickCount Bbd w2 * (Real.exp (-c0 * (Iᶜ.card : ℝ)) * (9 : ℝ) ^ tickCount Bbd w2) :=
          mul_le_mul_of_nonneg_left (hprod_K.trans (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      _ = Real.exp (-c0 * (Iᶜ.card : ℝ)) * (4 * 9 : ℝ) ^ tickCount Bbd w2 := by rw [mul_pow]; ring
      _ = Real.exp (-c0 * (Iᶜ.card : ℝ)) * (36 : ℝ) ^ tickCount Bbd w2 := by norm_num
  have hm := poisEW_mono (A := Bbd) zero_le_one ha
    (poisBd_mul (poisBd_pow_tick Bbd (by norm_num : (1 : ℝ) ≤ 4)) hKI_bd)
    (poisBd_const_mul (Real.exp (-c0 * (Iᶜ.card : ℝ))) (poisBd_pow_tick Bbd (by norm_num : (1 : ℝ) ≤ 36)))
    hK_pt
  rw [poisEW_mul_const, poisEW_pow_tick_eq Bbd zero_le_one (by norm_num : (1 : ℝ) ≤ 36),
      sub_zero, mul_one] at hm
  have h18_exp : a / 2 * 36 * (Bbd.card : ℝ) ≤ 108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2 := by
    have h18a : 18 * a ≤ 18 * (β + 1) := by linarith
    have h18nn : 0 ≤ 18 * (β + 1) := by linarith
    have hBnn : 0 ≤ (Bbd.card : ℝ) := Nat.cast_nonneg _
    calc a / 2 * 36 * (Bbd.card : ℝ) = 18 * a * (Bbd.card : ℝ) := by ring
      _ ≤ 18 * (β + 1) * (6 * (n : ℝ) * (r : ℝ) ^ 2) := mul_le_mul h18a hBbd_card hBnn h18nn
      _ = 108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2 := by ring
  exact hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h18_exp) (Real.exp_pos _).le)


private lemma hpow_comb_le {n r k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) {β ε c1 : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hc1_e : c1 ≤ ε / (16 * (k : ℝ))) :
    let c0 : ℝ := ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3
    (∏ _ ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) *
      Real.exp (-c0 * (Iᶜ.card : ℝ)) ≤
    (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n := by
  intro c0
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsingle : Real.exp (-c0) ≤ 3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
    have h1 : Real.exp (-c0) ≤ Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) := by
      refine Real.exp_le_exp.mpr ?_
      have hr3_nn : (0 : ℝ) ≤ (r : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg r) 3
      have hb_nn : (0 : ℝ) ≤ 24 * (β + 1) * (r : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h2e : ε / (8 * (k : ℝ)) = 2 * (ε / (16 * (k : ℝ))) := by ring
      have hpos_e : 0 < ε / (16 * (k : ℝ)) := div_pos hε (mul_pos (by norm_num) hkp)
      have hc' := mul_le_mul_of_nonneg_right (show -(ε / (8 * (k : ℝ))) ≤ -c1 by linarith) hr3_nn
      dsimp [c0]; linarith
    linarith [Real.exp_pos (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)]
  rw [Finset.prod_const, show Real.exp (-c0 * (Iᶜ.card : ℝ)) = Real.exp (-c0) ^ Iᶜ.card by
    rw [← Real.exp_nat_mul, mul_comm]]
  calc (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ I.card * Real.exp (-c0) ^ Iᶜ.card
      ≤ (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ I.card *
          (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ Iᶜ.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hsingle _)
          (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)
    _ = (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ (I.card + Iᶜ.card) := by rw [← pow_add]
    _ = (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]

private lemma cube_some_r_eq {l r k n : ℕ} (hr_eq : r = l + 3) (_hr3 : 3 ≤ r)
    {β a b p_lim ε c_t η c1 δ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (ha : 0 < a) (hab : |a - β| ≤ δ) (hbb : |b| ≤ δ)
    (hc1 : 0 < c1) (hη_ct : η ≤ c_t / 4) (hc1_ct : c1 ≤ c_t / 2) (hc1_2 : c1 ≤ 2)
    (hr_exp : (132 * (β + 1) + 4) / (c1 / 2) ≤ (r : ℝ))
    (htrans : ∀ (l' : ℕ) (a' b' : ℝ) (E : W' l' → ℝ),
      0 < a' → |a' - β| ≤ δ → |b'| ≤ δ → (∀ w, 0 ≤ E w ∧ E w ≤ 1) →
      (∀ m (e : Fin m → E' l'), Measurable fun t => E (clock' e t)) →
      av' l' a' b' E ≤ Real.exp (η * (V' l' : ℝ)) * av' l' β 0 E + Real.exp (-2 * (V' l' : ℝ)))
    (htor_l : av' l β 0 (fun w =>
      if ε / 4 * (V' l : ℝ) < |∑ x : X' l, ((if k < len' w x then (1 : ℝ) else 0) - p_lim)|
      then 1 else 0) ≤ Real.exp (-c_t * (V' l : ℝ)))
    (p : Fin n → X' l) (hdisj : ∀ i j, i ≠ j → Disjoint (cubeSet (p i) r) (cubeSet (p j) r)) :
    av' l a b (fun w =>
      if ∀ j : Fin n, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
        (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim|
      then 1 else 0) ≤ Real.exp (-(c1 / 2) * (n : ℝ) * (r : ℝ) ^ 3) := by
  have hZ_pos : 0 < raw' l a b (fun _ => 1) := raw'_one_pos_cd ha.le b
  have hcube_univ (j : Fin n) : cubeSet (p j) r = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [cubeSet_card hr_eq.le (p j), hr_eq]; simp [X'])
  match n with
  | 0 =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, IsEmpty.forall_iff, ↓reduceIte]
    dsimp [av']; rw [div_le_one hZ_pos]
  | 1 =>
    have hV_l : V' l = r ^ 3 := by dsimp [V']; rw [hr_eq]
    let E1 (w : W' l) : ℝ :=
      if noEdgeTie w ∧ ε / 4 * (V' l : ℝ) < |∑ x : X' l, ((if k < len' w x then (1 : ℝ) else 0) - p_lim)| then 1 else 0
    have hE1_bd : PoisBd E1 := poisBd_long_bad k p_lim (ε / 4 * (V' l : ℝ))
    have hL_eq : raw' l a b (fun w =>
        if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
          (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim| then 1 else 0) ≤
        raw' l a b E1 := by
      have hVp : (0 : ℝ) < (V' l : ℝ) := by dsimp [V']; positivity
      have hc : ((Finset.univ : Finset (X' l)).card : ℝ) = (V' l : ℝ) := by simp [X', V']
      have hrew : (fun w : W' l =>
          if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
            (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim| then (1 : ℝ) else 0) =
          fun w => if ε * (V' l : ℝ) < |∑ x : X' l, ((if k < len' w x then (1 : ℝ) else 0) - p_lim)|
            then 1 else 0 := by
        funext w; refine if_congr ?_ rfl rfl
        rw [show (∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
            (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim|) ↔
          ε < |((Finset.univ : Finset (X' l)).card : ℝ)⁻¹ *
            (∑ x : X' l, if k < len' w x then (1 : ℝ) else 0) - p_lim| from
          ⟨fun h => by simpa [hcube_univ 0] using h 0, fun h j => by fin_cases j; simpa [hcube_univ 0] using h⟩, hc]
        rw [show ∑ x : X' l, ((if k < len' w x then (1 : ℝ) else 0) - p_lim) =
            ((V' l : ℝ)⁻¹ * (∑ x : X' l, if k < len' w x then (1 : ℝ) else 0) - p_lim) * (V' l : ℝ) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc,
              sub_mul, mul_right_comm, inv_mul_cancel₀ hVp.ne', one_mul, mul_comm],
          abs_mul, abs_of_pos hVp]
        exact ⟨fun h => mul_lt_mul_of_pos_right h hVp, fun h => lt_of_mul_lt_mul_right h hVp.le⟩
      rw [hrew, ← raw'_long_bad_eq k p_lim (ε * (V' l : ℝ)) a b, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
      exact poisEW_mono (A := Finset.univ) zero_le_one ha.le
        (poisBd_mul (poisBd_wtA b) (poisBd_long_bad k p_lim (ε * (V' l : ℝ))))
        (poisBd_mul (poisBd_wtA b) hE1_bd)
        fun w => mul_le_mul_of_nonneg_left (by
          dsimp [E1]; split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨h1.1, by have hp' : 0 < ε * (V' l : ℝ) := mul_pos hε hVp; linarith [h1.2]⟩ h2
          · exact zero_le_one
          · exact le_rfl) (wtA_pos b w).le
    have hmono : av' l a b (fun w => if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
          (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim| then 1 else 0) ≤ av' l a b E1 :=
      div_le_div_of_nonneg_right hL_eq hZ_pos.le
    have htr := htrans l a b E1 ha hab hbb (fun _ => by dsimp [E1]; split_ifs <;> norm_num) hE1_bd.2
    have ht : av' l β 0 E1 ≤ Real.exp (-c_t * (V' l : ℝ)) := by
      dsimp [av']; rw [raw'_long_bad_eq k p_lim (ε / 4 * (V' l : ℝ)) β 0]; exact htor_l
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hstep : 4 ≤ (c1 / 2) * (r : ℝ) := by
      have := (div_le_iff₀ (div_pos hc1 (by norm_num))).mp hr_exp; rw [mul_comm (c1 / 2)]; linarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ (r : ℝ))
    calc _ ≤ Real.exp (η * (V' l : ℝ)) * Real.exp (-c_t * (V' l : ℝ)) + Real.exp (-2 * (V' l : ℝ)) :=
          hmono.trans (htr.trans (add_le_add (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) le_rfl))
      _ ≤ Real.exp (-c1 * (r : ℝ) ^ 3) + Real.exp (-c1 * (r : ℝ) ^ 3) := by
          rw [← Real.exp_add, show (V' l : ℝ) = (r : ℝ) ^ 3 by exact_mod_cast hV_l]
          refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
          · have hc' := mul_le_mul_of_nonneg_right (show η + -c_t ≤ -c1 by linarith) (pow_nonneg (Nat.cast_nonneg r) 3)
            linarith
          · exact mul_le_mul_of_nonneg_right (show (-2 : ℝ) ≤ -c1 by linarith) (pow_nonneg (Nat.cast_nonneg r) 3)
      _ = 2 * Real.exp (-c1 * (r : ℝ) ^ 3) := by ring
      _ ≤ Real.exp 1 * Real.exp (-c1 * (r : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
      _ ≤ Real.exp (-(c1 / 2) * (1 : ℝ) * (r : ℝ) ^ 3) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hstep (sq_nonneg (r : ℝ)); nlinarith
  | n' + 2 =>
    exfalso
    have h0 : (0 : X' l) ∈ cubeSet (p ⟨0, by omega⟩) r := by rw [hcube_univ]; exact Finset.mem_univ _
    have h1 : (0 : X' l) ∈ cubeSet (p ⟨1, by omega⟩) r := by rw [hcube_univ]; exact Finset.mem_univ _
    exact Finset.disjoint_left.mp (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩
      (fun h => by have h01 : (0 : ℕ) = 1 := congrArg Fin.val h; norm_num at h01)) h0 h1

theorem cube_decouple_some (k : ℕ) (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    (p_lim : ℝ) {ε : ℝ} (hε : 0 < ε)
    {c_t : ℝ} (hc_t : 0 < c_t) {N_t : ℕ}
    (h_tor : ∀ l' ≥ N_t,
      av' l' β 0 (fun w =>
        if ε / 4 * (V' l' : ℝ) < |∑ x : X' l', ((if k < len' w x then (1 : ℝ) else 0) - p_lim)|
        then 1 else 0) ≤ Real.exp (-c_t * (V' l' : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ min 1 (β / 2) ∧
      ∀ (l : ℕ) (a b : ℝ), 0 < a → |a - β| ≤ δ → |b| ≤ δ →
      ∀ r : ℕ, r₀ ≤ r → 0 < r → r ≤ l + 3 →
      ∀ n : ℕ, ∀ p : Fin n → X' l,
      (∀ i j, i ≠ j → Disjoint (cubeSet (p i) r) (cubeSet (p j) r)) →
      av' l a b (fun w =>
        if ∀ j : Fin n,
          ε < |((cubeSet (p j) r).card : ℝ)⁻¹ *
            (∑ x ∈ cubeSet (p j) r, if k < len' w x then (1 : ℝ) else 0) - p_lim|
        then 1 else 0) ≤ Real.exp (-c * (n : ℝ) * (r : ℝ) ^ 3) := by
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let η : ℝ := min (c_t / 4) (ε / (16 * (k : ℝ)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_min, htrans⟩ := param_transfer_le hβ hη
  let c1 : ℝ := min (min (c_t / 2) 2) (ε / (16 * (k : ℝ)))
  have hc1 : 0 < c1 := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  let r₀ : ℕ := max (N_t + 3) (⌈(132 * (β + 1) + 4) / (c1 / 2)⌉₊ + 1)
  refine ⟨c1 / 2, by positivity, r₀, δ, hδ_pos, hδ_min, ?_⟩
  intro l a b ha hab hbb r hr0 _ hr_le n p hdisj
  have hr_Nt : N_t ≤ r - 3 := by have := (le_max_left _ _).trans hr0; omega
  have hr3 : 3 ≤ r := by omega
  have hr_exp : (132 * (β + 1) + 4) / (c1 / 2) ≤ (r : ℝ) := by
    have h1 : (⌈(132 * (β + 1) + 4) / (c1 / 2)⌉₊ : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hr0)
    exact (Nat.le_ceil _).trans h1
  have ha_ub : a ≤ β + 1 := by linarith [(abs_le.mp hab).2, min_le_left (1 : ℝ) (β / 2)]
  have hZ_pos : 0 < raw' l a b (fun _ => 1) := raw'_one_pos_cd ha.le b
  have hV_eq : V' (r - 3) = r ^ 3 := by dsimp [V']; rw [Nat.sub_add_cancel hr3]
  by_cases hr_lt : r < l + 3
  swap
  · exact cube_some_r_eq (by omega) hr3 hβ hε ha hab hbb hc1 (min_le_left _ _)
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      hr_exp htrans (h_tor l (by omega)) p hdisj
  let B : Fin n → Finset (X' l) := fun j => cubeSet (p j) r
  let R : Finset (X' l) := (Finset.univ.biUnion B)ᶜ
  let A : Finset (E' l) := (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R
  let Bbd : Finset (E' l) := Finset.univ.biUnion fun j => bdryEdges (B j)
  have ⟨hAB, hAuni⟩ := union_intEdges_bdry_disj B hdisj
  let c0 : ℝ := ε / (8 * (k : ℝ)) * (r : ℝ) ^ 3
  let GtorN (w' : W' (r - 3)) : ℝ :=
    if noEdgeTie w' ∧ ε / 2 * (V' (r - 3) : ℝ) <
      |∑ z : X' (r - 3), ((if k < len' w' z then (1 : ℝ) else 0) - p_lim)|
    then 1 else 0
  have hGtorN_bd : PoisBd GtorN := poisBd_long_bad k p_lim (ε / 2 * (V' (r - 3) : ℝ))
  let Gj (j : Fin n) (w : W' l) : ℝ :=
    GtorN (fun e' => if e' ∈ intE r then w (torEmbE (p j) r e') else ∅)
  have hGj_bd (j : Fin n) : PoisBd (Gj j) := by
    refine poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Gj, GtorN]; split_ifs <;> norm_num) fun m e => ?_
    let B' := Finset.univ.filter fun i : Fin m => e i ∈ intEdges (B j)
    let eB : {i : Fin m // i ∈ B'} ≃ Fin B'.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    let eVec : Fin B'.card → E' (r - 3) := fun s =>
      (Finset.mem_image.mp (by
        have h := (Finset.mem_filter.mp (eB.symm s).2).2
        rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose
    have hpull (t : Fin m → ℝ) :
        (fun e' => if e' ∈ intE r then clock' e t (torEmbE (p j) r e') else ∅) =
        clock' eVec (fun s => t (eB.symm s).val) := by
      funext e'; ext u
      by_cases he' : e' ∈ intE r
      · rw [ite_eq_left he']; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hiB : i ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hi, ← torEmbE_image_intE hr3 hr_lt (p j)]; exact Finset.mem_image_of_mem _ he'⟩
          refine ⟨eB ⟨i, hiB⟩, ?_, by simp⟩; dsimp [eVec]
          have hspec := (Finset.mem_image.mp (by
            have h := (Finset.mem_filter.mp (eB.symm (eB ⟨i, hiB⟩)).2).2
            rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.2
          simp only [Equiv.symm_apply_apply] at hspec ⊢
          exact torEmbE_injective hr3 hr_le (p j) (hspec.trans hi)
        · rintro ⟨s, hs, rfl⟩
          refine ⟨(eB.symm s).val, ?_, rfl⟩
          have hspec := (Finset.mem_image.mp (by
            have h := (Finset.mem_filter.mp (eB.symm s).2).2
            rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.2
          rw [← hs]; exact hspec.symm
      · rw [ite_eq_right he']; simp only [clock', Finset.notMem_empty, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, false_iff, not_exists, not_and]
        intro s hs _; apply he'
        have hspec := (Finset.mem_image.mp (by
          have h := (Finset.mem_filter.mp (eB.symm s).2).2
          rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.1
        rwa [← hs]
    rw [show (fun t => Gj j (clock' e t)) = fun t => GtorN (clock' eVec (fun s => t (eB.symm s).val)) from
      funext fun t => congrArg GtorN (hpull t)]
    exact (hGtorN_bd.2 B'.card eVec).comp (continuous_pi fun s => continuous_apply (eB.symm s).val).measurable
  let Kj (j : Fin n) (w : W' l) : ℝ :=
    if c0 < (tickCount (bdryEdges (B j)) w : ℝ) then 1 else 0
  have hKj_bd (j : Fin n) : PoisBd (Kj j) := poisBd_ind_tick_ge (bdryEdges (B j)) c0
  -- Pointwise domination under `noEdgeTie w`
  have hpt_nt (w : W' l) (hnt : noEdgeTie w) :
      (if ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim|
        then (1 : ℝ) else 0) ≤
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) *
        (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w)) := by
    have h1 : (if ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim|
        then (1 : ℝ) else 0) ≤
        ∏ j : Fin n, (Gj j (restrictW (intEdges (B j)) w) + Kj j (restrictW Bbd w)) := by
      by_cases hall : ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim|
      · rw [ite_eq_left hall]
        refine one_le_finset_prod Finset.univ fun j _ => ?_
        by_cases hK : c0 < (tickCount (bdryEdges (B j)) (restrictW Bbd w) : ℝ)
        · have : Kj j (restrictW Bbd w) = 1 := ite_eq_left hK
          have : 0 ≤ Gj j (restrictW (intEdges (B j)) w) := by dsimp [Gj, GtorN]; split_ifs <;> norm_num
          linarith
        · push Not at hK
          have hKj0 : Kj j (restrictW Bbd w) = 0 := ite_eq_right (not_lt.mpr hK)
          let U_in := Finset.univ \ bdryEdges (B j)
          let w1 := restrictW U_in w
          let w2 := restrictW (bdryEdges (B j)) w
          have hw_eq2 : w = mergeW w1 w2 := funext fun e => by
            dsimp [mergeW, w1, w2, restrictW]; by_cases h : e ∈ bdryEdges (B j) <;> simp [h, U_in]
          have hdiff := long_sum_diff_le_tickCount (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2) (hw_eq2 ▸ hnt)
            (fun e he => by dsimp [w1, restrictW]; rw [ite_eq_right he])
            (fun e he => by dsimp [w2, restrictW]; rw [ite_eq_right he])
            (fun e1 e2 u1 u2 hu1 hu2 hu => by
              dsimp [w1, w2, restrictW] at hu1 hu2
              split_ifs at hu1 with h1'
              · split_ifs at hu2 with h2'
                · exact absurd (hnt e1 e2 u1 hu1 u2 hu2 hu ▸ h2') (Finset.mem_sdiff.mp h1').2
                · exact absurd hu2 (Finset.notMem_empty _)
              · exact absurd hu1 (Finset.notMem_empty _))
            (B j) k
          rw [← hw_eq2] at hdiff
          have hdiff_bd : |∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) -
              (if k < len' w1 x then (1 : ℝ) else 0))| ≤ ε / 2 * (r : ℝ) ^ 3 := by
            calc |∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) -
                    (if k < len' w1 x then (1 : ℝ) else 0))|
                  ≤ 2 * (k : ℝ) * (tickCount (bdryEdges (B j)) w2 : ℝ) := hdiff
              _ = 2 * (k : ℝ) * (tickCount (bdryEdges (B j)) (restrictW Bbd w) : ℝ) := by
                  congr 2; exact Finset.sum_congr rfl fun e he => by
                    have hBbd : e ∈ Bbd := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩
                    simp [w2, restrictW, he, hBbd]
              _ ≤ 2 * (k : ℝ) * c0 := mul_le_mul_of_nonneg_left hK (by positivity)
              _ = ε / 4 * (r : ℝ) ^ 3 := by dsimp [c0]; field_simp [hkp.ne']; ring
              _ ≤ ε / 2 * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg r) 3)
          have hlen_in : ∀ x ∈ B j, len' w1 x = len' (restrictW (intEdges (B j)) w) x := by
            let wi := restrictW (intEdges (B j)) w
            let wo := restrictW (U_in \ intEdges (B j)) w
            have hw1_eq : w1 = mergeW wi wo := funext fun e => by
              dsimp [mergeW, wi, wo, w1, restrictW]
              by_cases hb : e ∈ bdryEdges (B j)
              · have hni : e ∉ intEdges (B j) := fun hc => by
                  have ⟨ha', hb'⟩ := (Finset.mem_filter.mp hc).2
                  rcases (Finset.mem_filter.mp hb).2 with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact h2 hb'
                  · exact h1 ha'
                simp [U_in, hb, hni]
              · by_cases hi : e ∈ intEdges (B j) <;> simp [U_in, hb, hi]
            have h1' : ∀ e, e ∉ intEdges (B j) → wi e = ∅ := fun e he => by dsimp [wi, restrictW]; rw [ite_eq_right he]
            have h2' : ∀ e, (e.1 ∈ B j ∨ tip' e ∈ B j) → wo e = ∅ := fun e he => by
              dsimp [wo, restrictW]
              split_ifs with hm
              · exfalso
                have ⟨hnb, hni⟩ := Finset.mem_sdiff.mp hm; have hnb' := (Finset.mem_sdiff.mp hnb).2
                apply hnb'; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases he with h1 | h2
                · exact Or.inl ⟨h1, fun h2 => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩
                · exact Or.inr ⟨fun h1 => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩), h2⟩
              · rfl
            have hag : ∀ x ∈ B j, perm' w1 x = perm' wi x := fun x hx => by
              have hnt_w1 : noEdgeTie (mergeW wi wo) := by
                rw [← hw1_eq]; intro e1 e2 u1 hu1 u2 hu2 hu
                dsimp [w1, restrictW] at hu1 hu2
                split_ifs at hu1 with h1a
                · split_ifs at hu2 with h2a
                  · exact hnt e1 e2 u1 hu1 u2 hu2 hu
                  · exact absurd hu2 (Finset.notMem_empty _)
                · exact absurd hu1 (Finset.notMem_empty _)
              rw [hw1_eq]; exact perm'_apply_of_disjoint_supp hnt_w1 h1' h2' x hx
            have hst : ∀ x ∈ B j, perm' w1 x ∈ B j := fun x hx => by
              rw [hag x hx]; exact (perm'_stab_of_intEdges h1').1 x hx
            exact fun x hx => len'_eq_of_stabilize hag hst hx
          let wp : W' (r - 3) := fun e' => if e' ∈ intE r then restrictW (intEdges (B j)) w (torEmbE (p j) r e') else ∅
          have hpush_wp : pushE (p j) wp = restrictW (intEdges (B j)) w := by
            funext e; by_cases he : e ∈ intEdges (B j)
            · rw [← torEmbE_image_intE hr3 hr_lt (p j)] at he
              obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
              rw [pushE_apply_torEmbE hr3 hr_le (p j) wp he']; dsimp [wp]; rw [ite_eq_left he']
            · rw [pushE_support (p j) wp hr3 hr_lt e he]; dsimp [restrictW]; rw [ite_eq_right he]
          have hnt_wp : noEdgeTie wp := by
            intro e1 e2 u1 hu1 u2 hu2 hu
            dsimp [wp] at hu1 hu2
            split_ifs at hu1 with h1'
            · split_ifs at hu2 with h2'
              · dsimp [restrictW] at hu1 hu2
                split_ifs at hu1 with h1''
                · split_ifs at hu2 with h2''
                  · exact torEmbE_injective hr3 hr_le (p j) (hnt _ _ u1 hu1 u2 hu2 hu)
                  · exact absurd hu2 (Finset.notMem_empty _)
                · exact absurd hu1 (Finset.notMem_empty _)
              · exact absurd hu2 (Finset.notMem_empty _)
            · exact absurd hu1 (Finset.notMem_empty _)
          have hsum_wp : ∑ z : X' (r - 3), ((if k < len' wp z then (1 : ℝ) else 0) - p_lim) =
              ∑ x ∈ B j, ((if k < len' w1 x then (1 : ℝ) else 0) - p_lim) := by
            rw [show B j = Finset.univ.image (torEmb (p j) r) from (torEmb_range hr3 (p j)).symm,
                Finset.sum_image (fun x _ y _ h => torEmb_injective hr3 hr_le (p j) h)]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hmemB : torEmb (p j) r z ∈ B j := by
              rw [show B j = Finset.univ.image (torEmb (p j) r) from (torEmb_range hr3 (p j)).symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rw [hlen_in _ hmemB, ← hpush_wp,
                len'_pushE_eq hr3 hr_le (p j) wp hnt_wp (fun e' he' => by dsimp [wp]; rw [ite_eq_right he']) z]
          have hgt_w : ε * (r : ℝ) ^ 3 < |∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) - p_lim)| := by
            have hj := hall j; have hcB : ((B j).card : ℝ) = (r : ℝ) ^ 3 := by exact_mod_cast cubeSet_card hr_le (p j)
            rw [hcB] at hj; have hrp : (0 : ℝ) < (r : ℝ) ^ 3 := by positivity
            have hm : ε * (r : ℝ) ^ 3 < |(((r : ℝ) ^ 3)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim) * (r : ℝ) ^ 3| := by
              rw [abs_mul, abs_of_pos hrp]; exact mul_lt_mul_of_pos_right hj hrp
            rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hrp.ne', one_mul, mul_comm p_lim] at hm
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcB]
            exact hm
          have hgt_wp : ε / 2 * (V' (r - 3) : ℝ) < |∑ z : X' (r - 3), ((if k < len' wp z then (1 : ℝ) else 0) - p_lim)| := by
            rw [hV_eq]; push_cast; rw [hsum_wp]
            have htri : |∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) - p_lim)| ≤
                |∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) - (if k < len' w1 x then (1 : ℝ) else 0))| +
                |∑ x ∈ B j, ((if k < len' w1 x then (1 : ℝ) else 0) - p_lim)| := by
              rw [show ∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) - p_lim) =
                  ∑ x ∈ B j, ((if k < len' w x then (1 : ℝ) else 0) - (if k < len' w1 x then (1 : ℝ) else 0)) +
                  ∑ x ∈ B j, ((if k < len' w1 x then (1 : ℝ) else 0) - p_lim) by
                rw [← Finset.sum_add_distrib]; congr 1; funext x; ring]
              exact abs_add_le _ _
            linarith
          have hGj1 : Gj j (restrictW (intEdges (B j)) w) = 1 := ite_eq_left ⟨hnt_wp, hgt_wp⟩
          linarith
      · rw [ite_eq_right hall]
        exact Finset.prod_nonneg fun _ _ => add_nonneg (by dsimp [Gj, GtorN]; split_ifs <;> norm_num)
          (by dsimp [Kj]; split_ifs <;> norm_num)
    refine h1.trans_eq ?_
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => congrArg _ (Finset.prod_congr (by ext j; simp) fun _ _ => rfl)
  -- Bound each cube factor via `poisEW_intE_av_le_torus` + `param_transfer_le` + `E_longN` + `E_wrap`
  have hfac_bd (j : Fin n) :
      poisEW (intEdges (B j)) 0 1 a (fun wj => wtAOn (B j) b wj * Gj j wj) /
        poisEW (intEdges (B j)) 0 1 a (wtAOn (B j) b) ≤
      3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) :=
    cube_some_fac_bd hk hr3 hr_lt (p j) hβ hε hc_t ha ha_ub hab hbb
      (min_le_left _ _) (min_le_right _ _)
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _) htrans (h_tor (r - 3) hr_Nt)
  have hBbd_card : (Bbd.card : ℝ) ≤ 6 * (n : ℝ) * (r : ℝ) ^ 2 := by
    have h1 : Bbd.card ≤ ∑ j : Fin n, (bdryEdges (B j)).card := Finset.card_biUnion_le
    have h2 : ∑ j : Fin n, (bdryEdges (B j)).card ≤ ∑ _ : Fin n, (6 * r ^ 2) :=
      Finset.sum_le_sum fun j _ => bdryEdges_cube_card_le hr3 hr_le (p j)
    have h3 : Bbd.card ≤ n * (6 * r ^ 2) := h1.trans (h2.trans_eq (by simp))
    have h4 : (Bbd.card : ℝ) ≤ ((n * (6 * r ^ 2) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4; linarith
  have hR_pos : 0 < poisEW (intEdges R) 0 1 a (wtAOn R b) := by
    have h0 := poisEW_zero_term_le (A := intEdges R) (lo := 0) (hi := 1) (a := a) zero_le_one ha.le
      (poisBd_wtAOn R b) (fun w => (wtAOn_pos R b w).le)
    linarith [wtAOn_pos R b (fun _ => ∅)]
  have hBj_pos (j : Fin n) : 0 < poisEW (intEdges (B j)) 0 1 a (wtAOn (B j) b) := by
    have h0 := poisEW_zero_term_le (A := intEdges (B j)) (lo := 0) (hi := 1) (a := a) zero_le_one ha.le
      (poisBd_wtAOn (B j) b) (fun w => (wtAOn_pos (B j) b w).le)
    linarith [wtAOn_pos (B j) b (fun _ => ∅)]
  have hterm_bd (I : Finset (Fin n)) :
      poisEW Finset.univ 0 1 a (fun w => wtA b w *
        ((∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w)))) ≤
      raw' l a b (fun _ => 1) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
        (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n := by
    let GI (w : W' l) : ℝ := ∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)
    let KI (w : W' l) : ℝ := ∏ j ∈ Iᶜ, Kj j w
    have hGI_bd : PoisBd GI := poisBd_finset_prod I _ fun j _ => poisBd_restrictW_cd _ (hGj_bd j)
    have hKI_bd : PoisBd KI := poisBd_finset_prod Iᶜ _ fun j _ => hKj_bd j
    have hGI_res (w : W' l) : GI w = GI (restrictW A w) :=
      Finset.prod_congr rfl fun j _ => congrArg (Gj j) (funext fun e => by
        dsimp [restrictW]; by_cases he : e ∈ intEdges (B j)
        · have heA : e ∈ A := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩)
          simp [he, heA]
        · simp [he])
    rw [show (fun w => wtA b w * ((∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) *
          (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w)))) =
        fun w => wtA b w * (GI (restrictW A w) * KI (restrictW Bbd w)) from
        funext fun w => congrArg (wtA b w * ·) (congrArg (· * KI (restrictW Bbd w)) (hGI_res w)), ← hAuni]
    have hmg := poisEW_wtA_merge_prod_le hAB zero_le_one ha.le b hGI_bd hKI_bd
      (fun _ => Finset.prod_nonneg fun _ _ => by dsimp [Gj, GtorN]; split_ifs <;> norm_num)
      (fun _ => Finset.prod_nonneg fun _ _ => by dsimp [Kj]; split_ifs <;> norm_num)
    -- Bound first factor using poisEW_intEdges_prod
    let G' (j : Fin n) (w : W' l) : ℝ := if j ∈ I then Gj j w else 1
    have hG'_bd (j : Fin n) : PoisBd (G' j) := by
      by_cases hj : j ∈ I
      · simp_rw [G', ite_eq_left hj]; exact hGj_bd j
      · simp_rw [G', ite_eq_right hj]
        exact poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)
    have hGI_eq' (w : W' l) : GI w = ∏ j : Fin n, G' j (restrictW (intEdges (B j)) w) := by
      dsimp [GI, G']; symm
      rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin n => j ∈ I) = I by ext; simp]
    have hfact1 : poisEW A 0 1 a (fun w => wtA b w * GI w) ≤
        poisEW A 0 1 a (wtA b) * ∏ j ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) := by
      simp_rw [hGI_eq']
      rw [poisEW_intEdges_prod B hdisj ha.le b G' hG'_bd]
      have hden := poisEW_intEdges_prod B hdisj ha.le b (fun _ _ => 1)
        (fun _ => poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
      simp_rw [Finset.prod_const_one, mul_one] at hden
      rw [hden, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
      rw [show (∏ j ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) =
          ∏ j : Fin n, (if j ∈ I then 3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) else 1) by
        rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin n => j ∈ I) = I by ext; simp],
        ← Finset.prod_mul_distrib]
      refine finset_prod_le_prod' (fun j _ => poisEW_nonneg zero_le_one ha.le fun w =>
        mul_nonneg (wtAOn_pos _ _ _).le (by dsimp [G']; split_ifs <;> (try dsimp [Gj, GtorN]; split_ifs) <;> norm_num))
        fun j _ => ?_
      by_cases hj : j ∈ I
      · simp only [G', ite_eq_left hj]; exact ((div_le_iff₀ (hBj_pos j)).mp (hfac_bd j)).trans_eq (mul_comm _ _)
      · simp only [G', ite_eq_right hj, mul_one, le_rfl]
    have hfact2 : poisEW Bbd 0 1 a (fun w2 => (4 : ℝ) ^ tickCount Bbd w2 * KI w2) ≤
        Real.exp (-c0 * (Iᶜ.card : ℝ)) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) :=
      poisEW_bdry_prod_tail_le B hdisj I ha.le ha_ub hβ hBbd_card
    have hZA_le : poisEW A 0 1 a (wtA b) ≤ raw' l a b (fun _ => 1) := by
      rw [raw'_eq_poisEW_wtA]; simp_rw [mul_one]
      have h := poisEW_wtA_ge_subset hAB zero_le_one ha.le b
        (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
        (fun _ => zero_le_one)
      simp_rw [mul_one] at h; rw [hAuni] at h; exact h
    have hpow_comb : (∏ _ ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) *
        Real.exp (-c0 * (Iᶜ.card : ℝ)) ≤
        (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n :=
      hpow_comb_le hk I hβ hε (min_le_right _ _)
    have hK_nn : 0 ≤ poisEW Bbd 0 1 a (fun w2 => (4 : ℝ) ^ tickCount Bbd w2 * KI w2) :=
      poisEW_nonneg zero_le_one ha.le fun w2 => mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
        (Finset.prod_nonneg fun _ _ => by dsimp [Kj]; split_ifs <;> norm_num)
    have hstep_mg : poisEW (A ∪ Bbd) 0 1 a (fun w => wtA b w * (GI (restrictW A w) * KI (restrictW Bbd w))) ≤
        (poisEW A 0 1 a (wtA b) * ∏ _ ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) *
          (Real.exp (-c0 * (Iᶜ.card : ℝ)) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2)) :=
      hmg.trans (mul_le_mul hfact1 hfact2 hK_nn
        (mul_nonneg (poisEW_nonneg zero_le_one ha.le fun w => (wtA_pos b w).le)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Real.exp_pos _).le)))
    calc poisEW (A ∪ Bbd) 0 1 a (fun w => wtA b w * (GI (restrictW A w) * KI (restrictW Bbd w)))
        ≤ (poisEW A 0 1 a (wtA b) * ∏ _ ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) *
              (Real.exp (-c0 * (Iᶜ.card : ℝ)) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2)) := hstep_mg
      _ = poisEW A 0 1 a (wtA b) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
            ((∏ _ ∈ I, (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) *
              Real.exp (-c0 * (Iᶜ.card : ℝ))) := by ring
      _ ≤ raw' l a b (fun _ => 1) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
            (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hZA_le (Real.exp_pos _).le) hpow_comb (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le)
              (mul_nonneg hZ_pos.le (Real.exp_pos _).le)
  -- Sum over all I ∈ powerset univ
  have hsum_bd : PoisBd (fun w => ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w))) := by
    let term (I : Finset (Fin n)) (w : W' l) : ℝ :=
      (∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w))
    have ht_bd (I : Finset (Fin n)) : PoisBd (term I) :=
      poisBd_mul (poisBd_finset_prod I _ fun j _ => poisBd_restrictW_cd _ (hGj_bd j))
        (poisBd_finset_prod Iᶜ _ fun j _ => poisBd_restrictW_cd _ (hKj_bd j))
    have haux (S : Finset (Finset (Fin n))) : PoisBd (fun w => ∑ I ∈ S, term I w) := by
      induction S using Finset.induction with
      | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
      | insert I S' hI ih =>
        simp_rw [Finset.sum_insert hI]
        exact poisBd_add (ht_bd I) ih
    exact haux _
  have hraw_add_sum (S : Finset (Finset (Fin n))) :
      poisEW Finset.univ 0 1 a (fun w => wtA b w * ∑ I ∈ S,
        (∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w))) =
      ∑ I ∈ S, poisEW Finset.univ 0 1 a (fun w => wtA b w *
        ((∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w)))) := by
    let term (I : Finset (Fin n)) (w : W' l) : ℝ :=
      (∏ j ∈ I, Gj j (restrictW (intEdges (B j)) w)) * (∏ j ∈ Iᶜ, Kj j (restrictW Bbd w))
    have ht_bd (I : Finset (Fin n)) : PoisBd (term I) :=
      poisBd_mul (poisBd_finset_prod I _ fun j _ => poisBd_restrictW_cd _ (hGj_bd j))
        (poisBd_finset_prod Iᶜ _ fun j _ => poisBd_restrictW_cd _ (hKj_bd j))
    induction S using Finset.induction with
    | empty => simp [poisEW]
    | insert I S' hI ih =>
      simp_rw [Finset.sum_insert hI, mul_add]
      have hS'_bd : PoisBd (fun w => ∑ I' ∈ S', term I' w) := by
        clear ih hI I
        induction S' using Finset.induction with
        | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
        | insert I' S'' hI' ih' => simp_rw [Finset.sum_insert hI']; exact poisBd_add (ht_bd I') ih'
      rw [poisEW_add Finset.univ zero_le_one
        (poisBd_mul (poisBd_wtA b) (ht_bd I)) (poisBd_mul (poisBd_wtA b) hS'_bd), ih]
  -- Replace target indicator with its `noEdgeTie`-guarded version (equal a.e.!)
  let indFull (w : W' l) : ℝ :=
    if ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim|
    then 1 else 0
  let indFullN (w : W' l) : ℝ := if noEdgeTie w then indFull w else 0
  have hindFullN_bd : PoisBd indFullN := by
    have heq_f : indFullN = fun w : W' l =>
        if noEdgeTie w ∧ ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < len' w x then (1 : ℝ) else 0) - p_lim|
        then (1 : ℝ) else 0 := by
      funext w; dsimp [indFullN, indFull]
      by_cases h1 : noEdgeTie w <;> simp [h1]
    rw [heq_f]
    convert poisBd_of_len'_inv fun f =>
      ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, if k < f x then (1 : ℝ) else 0) - p_lim|
  have hraw_eq : raw' l a b indFull = raw' l a b indFullN := by
    dsimp [raw']; refine tsum_congr fun m => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    have hbad : (volume : Measure (Fin m → ℝ)) {t | ∃ i j : Fin m, i ≠ j ∧ t i = t j} = 0 := by
      have : {t : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ t i = t j} =
          ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {t : Fin m → ℝ | t i = t j} := by ext; simp
      rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_diag_zero hij
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht _ => ?_
    have hinj : Function.Injective t := fun i j h => by by_contra hne; exact ht ⟨i, j, hne, h⟩
    dsimp [indFullN]; rw [ite_eq_left (noEdgeTie_clock'_of_inj e t hinj)]
  have hraw_le : raw' l a b indFull ≤
      (2 : ℝ) ^ n * (raw' l a b (fun _ => 1) * Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
        (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n) := by
    rw [hraw_eq, raw'_eq_poisEW_wtA]
    have hle := poisEW_mono (A := Finset.univ) zero_le_one ha.le
      (poisBd_mul (poisBd_wtA b) hindFullN_bd) (poisBd_mul (poisBd_wtA b) hsum_bd) fun w => by
        refine mul_le_mul_of_nonneg_left ?_ (wtA_pos b w).le
        dsimp [indFullN]
        by_cases hnt : noEdgeTie w
        · rw [ite_eq_left hnt]; exact hpt_nt w hnt
        · rw [ite_eq_right hnt]
          exact Finset.sum_nonneg fun _ _ => mul_nonneg
            (Finset.prod_nonneg fun _ _ => by dsimp [Gj, GtorN]; split_ifs <;> norm_num)
            (Finset.prod_nonneg fun _ _ => by dsimp [Kj]; split_ifs <;> norm_num)
    rw [hraw_add_sum] at hle
    refine hle.trans ((Finset.sum_le_sum fun I _ => hterm_bd I).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  dsimp [av']; rw [div_le_iff₀ hZ_pos]
  calc raw' l a b indFull
      ≤ ((6 * Real.exp (132 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n) * raw' l a b (fun _ => 1) := by
        refine hraw_le.trans_eq ?_
        rw [show (Real.exp (108 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2)) =
            (Real.exp (108 * (β + 1) * (r : ℝ) ^ 2)) ^ n by rw [← Real.exp_nat_mul]; congr 1; ring]
        rw [show (2 : ℝ) ^ n * (raw' l a b (fun _ => 1) * (Real.exp (108 * (β + 1) * (r : ℝ) ^ 2)) ^ n *
              (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n) =
            (2 * Real.exp (108 * (β + 1) * (r : ℝ) ^ 2) *
              (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3))) ^ n * raw' l a b (fun _ => 1) by
          rw [mul_pow, mul_pow]; ring]
        congr 2; rw [show 2 * Real.exp (108 * (β + 1) * (r : ℝ) ^ 2) *
              (3 * Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) =
            6 * (Real.exp (108 * (β + 1) * (r : ℝ) ^ 2) *
              Real.exp (24 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) by ring, ← Real.exp_add]
        congr 2; ring
    _ ≤ Real.exp (-(c1 / 2) * (n : ℝ) * (r : ℝ) ^ 3) * raw' l a b (fun _ => 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hZ_pos.le
        have h6_le : (6 : ℝ) ≤ Real.exp 3 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        calc (6 * Real.exp (132 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n
            ≤ (Real.exp 3 * Real.exp (132 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n :=
              pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le) (mul_le_mul_of_nonneg_right h6_le (Real.exp_pos _).le) n
          _ = Real.exp ((132 * (β + 1) * (r : ℝ) ^ 2 + 3 - c1 * (r : ℝ) ^ 3) * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(c1 / 2) * (n : ℝ) * (r : ℝ) ^ 3) := by
              refine Real.exp_le_exp.mpr ?_
              have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
                nlinarith
              have hstep : 132 * (β + 1) + 4 ≤ (c1 / 2) * (r : ℝ) := by
                rw [mul_comm (c1 / 2)]; exact (div_le_iff₀ (div_pos hc1 (by norm_num))).mp hr_exp
              have hstep2 : (132 * (β + 1) + 3) * (r : ℝ) ^ 2 ≤ (c1 / 2) * (r : ℝ) ^ 3 := by
                calc (132 * (β + 1) + 3) * (r : ℝ) ^ 2 ≤ (132 * (β + 1) + 4) * (r : ℝ) ^ 2 := by nlinarith
                  _ ≤ ((c1 / 2) * (r : ℝ)) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
                  _ = (c1 / 2) * (r : ℝ) ^ 3 := by ring
              have hcoef : 132 * (β + 1) * (r : ℝ) ^ 2 + 3 - c1 * (r : ℝ) ^ 3 ≤ -(c1 / 2) * (r : ℝ) ^ 3 := by linarith
              have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)
              linarith

end FCCC.CD
end
