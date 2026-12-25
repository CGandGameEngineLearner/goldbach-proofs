import Mathlib
import Conjectures.Collatz.ImageThreeReads
import Conjectures.Collatz.ImageFirstDrop

private def Tv (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def Vrun : ℕ → ℕ → ℕ := fun k x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => Tv y) k

private def Jcnt : ℕ → ℕ → ℕ := fun t x =>
  ((Finset.range t).filter (fun i => Vrun i x % 2 = 1)).card

private def Pp : ℕ → ℕ → ℕ × ℕ := fun t x => (Vrun t x, Jcnt t x)

private def Iwin : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n)

private noncomputable def dP (j x : ℕ) : ℝ := (3 : ℝ) ^ (Jcnt j x) / 2 ^ j

private noncomputable def muP (A x : ℕ) : ℝ :=
  (Finset.range (A + 1)).inf' (by simp) (fun j => dP j x)

private noncomputable def Kpred : ℝ → ℝ → Prop := fun δ M =>
  ∃ r z G f ℓ : ℕ → ℝ, r 0 = M ∧ z 0 = M ∧ G 0 = 0 ∧
    (∀ i : ℕ, 0 ≤ r i ∧ 0 ≤ z i ∧ 0 ≤ G i ∧ 0 ≤ f i ∧ 0 ≤ ℓ i) ∧
    (let W : ℕ → ℝ := fun i => 1 - M + r i;
     let U : ℕ → ℝ := fun i => if i = 0 then δ else δ - 1.32 * M + 1.417 * r i + 0.268 * z i - 0.0019696 * G i;
     0 ≤ U 2 ∧ ∀ i : ℕ, i < 2 →
       (W i - G i - f i) / 8 ≤ G (i + 1) ∧ G (i + 1) ≤ ℓ i + 0.128 * W i ∧
       0.0014 * f i + 0.000490 * ℓ i + 0.138 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i ∧
       ((G (i + 1) ≤ 0.21 ∧ 0.26 < 0.375 * W i - r i / 2 - ℓ i ∧ z i + 0.022 * W i + 0.585 * f i < 0.10) →
         0.0014 * f i + 0.000490 * ℓ i + 0.2464 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i))

private lemma dP_zero (x : ℕ) : dP 0 x = 1 := by
  simp only [dP, Jcnt, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  norm_num

private lemma dP_pos (j x : ℕ) : 0 < dP j x := by
  unfold dP Jcnt
  positivity

private lemma muP_pos (A x : ℕ) : 0 < muP A x := by
  unfold muP
  rw [Finset.lt_inf'_iff]
  intro j hj
  exact dP_pos j x

private lemma muP_le (A x j : ℕ) (hj : j ≤ A) : muP A x ≤ dP j x := by
  unfold muP
  exact Finset.inf'_le (fun j => dP j x) (Finset.mem_range.mpr (by omega))

private lemma muP_le_one (A x : ℕ) : muP A x ≤ 1 := by
  have h0 : muP A x ≤ dP 0 x := muP_le A x 0 (Nat.zero_le A)
  rw [dP_zero] at h0
  exact h0

private lemma muP_achieved (A x : ℕ) : ∃ j ≤ A, muP A x = dP j x := by
  unfold muP
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' (by simp : (Finset.range (A + 1)).Nonempty) (fun j => dP j x)
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), heq⟩

private lemma Vrun_succ (k x : ℕ) : Vrun (k + 1) x = Tv (Vrun k x) := rfl

private lemma Vrun_add (a b x : ℕ) : Vrun (a + b) x = Vrun b (Vrun a x) := by
  induction b with
  | zero => simp [Vrun]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, Vrun_succ, Vrun_succ, ih]

private lemma Jcnt_succ (k x : ℕ) : Jcnt (k + 1) x = Jcnt k x + (if Vrun k x % 2 = 1 then 1 else 0) := by
  simp only [Jcnt, Finset.card_filter, Finset.sum_range_succ]

private lemma Jcnt_add (a b x : ℕ) : Jcnt (a + b) x = Jcnt a x + Jcnt b (Vrun a x) := by
  induction b with
  | zero => rw [Nat.add_zero]; simp [Jcnt]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, Jcnt_succ, ih, Jcnt_succ, Vrun_add a b x]
    omega

private lemma muP_step_forward (A b x1 x2 : ℕ) (hb : b ≤ A)
    (hV : Vrun b x1 = Vrun b x2) (hJ : Jcnt b x1 = Jcnt b x2) :
    Vrun A x1 = Vrun A x2 ∧ Jcnt A x1 = Jcnt A x2 := by
  have hA : b + (A - b) = A := by omega
  constructor
  · rw [← hA, Vrun_add b (A - b) x1, Vrun_add b (A - b) x2, hV]
  · rw [← hA, Jcnt_add b (A - b) x1, Jcnt_add b (A - b) x2, hJ, hV]

private lemma deep_group_card (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (n b A t : ℕ) (X : Finset ℕ) (hXsub : X ⊆ Iwin n b)
    (hinj : Set.InjOn (Pp A) (↑X : Set ℕ)) (hp1 : t ≤ A)
    (S : Finset ℕ) (hSsub : S ⊆ X)
    (hS : ∀ x ∈ S, dP t x < z ∧ (∀ i < t, z ≤ dP i x)) :
    (S.card : ℝ) ≤ z * (2 : ℝ) ^ n + (t : ℝ) / 3 + 1 := by
  have hfd := Conjectures.Collatz.ImageFirstDrop
  dsimp only at hfd
  have hJ_same : ∀ x ∈ S, ∀ y ∈ S, Jcnt t x = Jcnt t y := by
    intro x hx y hy
    have hxF : dP t x < z ∧ ∀ i < t, z ≤ dP i x := hS x hx
    have hyF : dP t y < z ∧ ∀ i < t, z ≤ dP i y := hS y hy
    exact (hfd z hz0 hz1 t x y hxF hyF).1
  have hval_inj : Set.InjOn (fun x => Vrun t x) (↑S : Set ℕ) := by
    intro x hx y hy hEqV
    have hxX : x ∈ X := hSsub hx
    have hyX : y ∈ X := hSsub hy
    have hJxy := hJ_same x hx y hy
    have hstep := muP_step_forward A t x y hp1 hEqV hJxy
    have hPX : Pp A x = Pp A y := by
      unfold Pp
      rw [hstep.1, hstep.2]
    exact hinj hxX hyX hPX
  by_cases hSne : S.Nonempty
  · let Vimg : Finset ℕ := S.image (fun x => Vrun t x)
    have hVne : Vimg.Nonempty := Finset.image_nonempty.mpr hSne
    let vmin := Vimg.min' hVne
    let vmax := Vimg.max' hVne
    have hvmin_mem : vmin ∈ Vimg := Finset.min'_mem Vimg hVne
    have hvmax_mem : vmax ∈ Vimg := Finset.max'_mem Vimg hVne
    obtain ⟨xmin, hxminS, hxmin_eq⟩ := Finset.mem_image.mp hvmin_mem
    obtain ⟨xmax, hxmaxS, hxmax_eq⟩ := Finset.mem_image.mp hvmax_mem
    have hrange_sub : Vimg ⊆ Finset.Icc vmin vmax := by
      intro v hv
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hle := Finset.min'_le Vimg v hv
        exact hle
      · have hle := Finset.le_max' Vimg v hv
        exact hle
    have hcard_le : S.card ≤ vmax - vmin + 1 := by
      have h1 : S.card = Vimg.card := (Finset.card_image_of_injOn hval_inj).symm
      rw [h1]
      have h2 := Finset.card_le_card hrange_sub
      rw [Nat.card_Icc] at h2
      have hvlt : vmin ≤ vmax := Finset.min'_le Vimg vmax hvmax_mem
      omega
    have hxminF := hS xmin hxminS
    have hxmaxF := hS xmax hxmaxS
    have hfd_min := hfd z hz0 hz1 t xmin xmin hxminF hxminF
    have hfd_max := hfd z hz0 hz1 t xmax xmax hxmaxF hxmaxF
    have hvle : vmin ≤ vmax := Finset.min'_le Vimg vmax hvmax_mem
    have h1 : dP t xmin * (xmin : ℝ) ≤ (vmin : ℝ) := by
      have hm : dP t xmin * (xmin : ℝ) ≤ (Vrun t xmin : ℝ) := hfd_min.2.2.1
      rw [hxmin_eq] at hm
      exact hm
    have h2 : (vmax : ℝ) ≤ dP t xmax * (xmax : ℝ) + (t : ℝ) / 3 := by
      have hm : (Vrun t xmax : ℝ) ≤ dP t xmax * (xmax : ℝ) + (t : ℝ) / 3 := hfd_max.2.2.2
      rw [hxmax_eq] at hm
      exact hm
    have hdpJ : Jcnt t xmax = Jcnt t xmin := hJ_same xmax hxmaxS xmin hxminS
    have hd_eq : dP t xmax = dP t xmin := by
      unfold dP
      rw [hdpJ]
    rw [hd_eq] at h2
    have hxdiff : (xmax : ℝ) - (xmin : ℝ) ≤ (2 : ℝ) ^ n := by
      have hxmin_sub := hXsub (hSsub hxminS)
      have hxmax_sub := hXsub (hSsub hxmaxS)
      simp only [Iwin, Finset.mem_Ico] at hxmin_sub hxmax_sub
      have hcast1 : (b : ℝ) ≤ (xmin : ℝ) := by exact_mod_cast hxmin_sub.1
      have hcast2 : (xmax : ℝ) < ((b + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hxmax_sub.2
      push_cast at hcast2
      linarith
    have hprod_le : dP t xmin * ((xmax : ℝ) - (xmin : ℝ)) ≤ dP t xmin * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hxdiff (le_of_lt (dP_pos t xmin))
    have hz_lt : dP t xmin * (2 : ℝ) ^ n ≤ z * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (le_of_lt hxminF.1) (le_of_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n))
    have hsubR : ((vmax - vmin : ℕ) : ℝ) = (vmax : ℝ) - (vmin : ℝ) := by
      rw [Nat.cast_sub hvle]
    have hgapR : ((vmax - vmin : ℕ) : ℝ) ≤ z * (2 : ℝ) ^ n + (t : ℝ) / 3 := by
      rw [hsubR]
      nlinarith [h1, h2, hprod_le, hz_lt]
    have hcardR : (S.card : ℝ) ≤ ((vmax - vmin : ℕ) : ℝ) + 1 := by
      have hnat : S.card ≤ (vmax - vmin) + 1 := hcard_le
      have hc : (S.card : ℝ) ≤ (((vmax - vmin) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      exact hc
    linarith
  · have hSc : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
    rw [hSc]
    simp only [Nat.cast_zero]
    have h1 : 0 ≤ z * (2 : ℝ) ^ n := by positivity
    have h2 : 0 ≤ (t : ℝ) / 3 := by positivity
    linarith


private lemma Jcnt_le_all (j x : ℕ) : Jcnt j x ≤ j := by
  unfold Jcnt
  simpa using Finset.card_filter_le (Finset.range j) (fun i => Vrun i x % 2 = 1)

private lemma rpow_c_mul_n (c : ℝ) (n : ℕ) (p : ℝ) :
    ((2 : ℝ) ^ (c * (n : ℝ))) ^ p = (2 : ℝ) ^ ((c * p) * (n : ℝ)) := by
  have h1 : ((2 : ℝ) ^ (c * (n : ℝ))) ^ p = (2 : ℝ) ^ ((c * (n : ℝ)) * p) := by
    exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (c * (n : ℝ)) p).symm
  rw [h1]
  congr 1
  ring

private lemma rpow_add_split (c d θ : ℝ) (n : ℕ) :
    (2 : ℝ) ^ ((c + d) * (n : ℝ)) = (2 : ℝ) ^ (((c + d) - θ) * (n : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ)) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma two_rpow_c_mul_n_eq_pow (c : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (c * (n : ℝ)) = ((2 : ℝ) ^ c) ^ n := by
  have h : (2 : ℝ) ^ (c * (n : ℝ)) = ((2 : ℝ) ^ c) ^ (n : ℝ) := by
    exact Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) c (n : ℝ)
  rw [h, Real.rpow_natCast]

private lemma eq_two_rpow_of_log_pos (μ : ℝ) (hμ : 0 < μ) :
    (2 : ℝ) ^ (Real.log μ / Real.log 2) = μ := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : Real.log 2 * (Real.log μ / Real.log 2) = Real.log μ := by
    field_simp
  rw [he, Real.exp_log hμ]

private lemma log_two_rpow (c : ℝ) (n : ℕ) :
    Real.log ((2 : ℝ) ^ (c * (n : ℝ))) = c * n * Real.log 2 := by
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

private lemma one_le_two_rpow_nonneg (t : ℝ) (ht : 0 ≤ t) : (1 : ℝ) ≤ (2 : ℝ) ^ t := by
  have h : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ t :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
  simpa using h

private lemma tendsto_p2_geor (c2 c1 c0 r : ℝ) (hr : |r| < 1) :
    Filter.Tendsto (fun n : ℕ => (c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0) * r ^ n)
      Filter.atTop (nhds 0) := by
  have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have h := ((h2.const_mul c2).add (h1.const_mul c1)).add (h0.const_mul c0)
  rw [show (c2 * 0 + c1 * 0 + c0 * 0 : ℝ) = 0 by ring] at h
  apply Filter.Tendsto.congr (fun n => ?_) h
  ring

private lemma tendsto_p3_geor (c3 c2 c1 c0 r : ℝ) (hr : |r| < 1) :
    Filter.Tendsto (fun n : ℕ => (c3 * (n : ℝ) ^ 3 + c2 * (n : ℝ) ^ 2 + c1 * (n : ℝ) + c0) * r ^ n)
      Filter.atTop (nhds 0) := by
  have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  have h3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hr
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have h := (((h3.const_mul c3).add (h2.const_mul c2)).add (h1.const_mul c1)).add (h0.const_mul c0)
  rw [show (c3 * 0 + c2 * 0 + c1 * 0 + c0 * 0 : ℝ) = 0 by ring] at h
  apply Filter.Tendsto.congr (fun n => ?_) h
  ring


private noncomputable def jOf (A x : ℕ) : ℕ := Classical.choose (muP_achieved A x)

private lemma jOf_spec (A x : ℕ) : jOf A x ≤ A ∧ muP A x = dP (jOf A x) x :=
  Classical.choose_spec (muP_achieved A x)

private noncomputable def sKey (A x : ℕ) : ℕ × ℕ :=
  (jOf A x, Jcnt (jOf A x) x)

private lemma mu_eq_of_sKey_eq (A x y : ℕ) (h : sKey A x = sKey A y) :
    muP A x = muP A y := by
  have h1 : jOf A x = jOf A y := congrArg Prod.fst h
  have h2 : Jcnt (jOf A x) x = Jcnt (jOf A y) y := congrArg Prod.snd h
  rw [h1] at h2
  rw [(jOf_spec A x).2, (jOf_spec A y).2]
  unfold dP
  rw [h1]
  exact congrArg (fun z => 3 ^ z / (2 : ℝ) ^ jOf A y) h2

private lemma log_two_rpow_val (u : ℝ) : Real.log ((2 : ℝ) ^ u) = u * Real.log 2 := by
  exact Real.log_rpow (by norm_num : (0 : ℝ) < 2) u

private lemma tendsto_p2_geor_clean (r : ℝ) (hr : |r| < 1) :
    Filter.Tendsto (fun n : ℕ => ((5 * (n : ℝ) + 1) ^ 2) * r ^ n) Filter.atTop (nhds 0) := by
  have h := tendsto_p2_geor 25 10 1 r hr
  apply Filter.Tendsto.congr (fun n => ?_) h
  ring

private lemma tendsto_p3_geor_clean (r : ℝ) (hr : |r| < 1) :
    Filter.Tendsto (fun n : ℕ => ((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * r ^ n)
      Filter.atTop (nhds 0) := by
  have h := tendsto_p3_geor (125 / 3 : ℝ) (125 / 3 : ℝ) (35 / 3 : ℝ) 1 r hr
  apply Filter.Tendsto.congr (fun n => ?_) h
  ring

private lemma first_min_bounds_all (x t : ℕ) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hlt : dP t x < z) (hpre : ∀ i < t, z ≤ dP i x) :
    dP t x * (x : ℝ) ≤ (Vrun t x : ℝ) ∧
      (Vrun t x : ℝ) ≤ dP t x * (x : ℝ) + (t : ℝ) / 3 := by
  have hfd := Conjectures.Collatz.ImageFirstDrop
  dsimp only at hfd
  have hF : dP t x < z ∧ ∀ i < t, z ≤ dP i x := ⟨hlt, hpre⟩
  have h := hfd z hz0 hz1 t x x hF hF
  exact ⟨h.2.2.1, h.2.2.2⟩


set_option maxHeartbeats 2400000 in
theorem Conjectures.Collatz.ImageSliceLift : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); let R : (ℕ → ℕ) → ℝ → ℝ → Prop := fun A a θ => ∃ B : ℝ, 0 < B ∧ ∀ n b : ℕ, ∀ X ⊆ I n b, Set.InjOn (P (A n)) (↑X : Set ℕ) → (∑ x ∈ X, (μ (A n) x) ^ a) ≤ B * (2 : ℝ) ^ (θ * n); let K : ℝ → ℝ → Prop := fun δ M => ∃ r z G f ℓ : ℕ → ℝ, r 0 = M ∧ z 0 = M ∧ G 0 = 0 ∧ (∀ i : ℕ, 0 ≤ r i ∧ 0 ≤ z i ∧ 0 ≤ G i ∧ 0 ≤ f i ∧ 0 ≤ ℓ i) ∧ (let W : ℕ → ℝ := fun i => 1 - M + r i; let U : ℕ → ℝ := fun i => if i = 0 then δ else δ - 1.32 * M + 1.417 * r i + 0.268 * z i - 0.0019696 * G i; 0 ≤ U 2 ∧ ∀ i : ℕ, i < 2 → (W i - G i - f i) / 8 ≤ G (i + 1) ∧ G (i + 1) ≤ ℓ i + 0.128 * W i ∧ 0.0014 * f i + 0.000490 * ℓ i + 0.138 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i ∧ ((G (i + 1) ≤ 0.21 ∧ 0.26 < 0.375 * W i - r i / 2 - ℓ i ∧ z i + 0.022 * W i + 0.585 * f i < 0.10) → 0.0014 * f i + 0.000490 * ℓ i + 0.2464 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i)); (∃ n₀ : ℕ, ∀ n b : ℕ, n₀ ≤ n → 0 < n → ∀ X ⊆ I n b, X.Nonempty → Set.InjOn (P (5 * n)) (↑X : Set ℕ) → ∀ M : ℝ, 0 ≤ M → M ≤ 1 / 20 → (∀ x ∈ X, μ (5 * n) x = (2 : ℝ) ^ (-M * n)) → K (0.93165597 + 0.396 * M - Real.log (X.card : ℝ) / (Real.log 2 * n)) M) → R (fun n => 5 * n) (396 / 1000) (9316198 / 10000000))) := by
  classical
  change ((∃ n₀ : ℕ, ∀ n b : ℕ, n₀ ≤ n → 0 < n → ∀ X ⊆ Iwin n b, X.Nonempty →
      Set.InjOn (fun x => (Vrun (5 * n) x, Jcnt (5 * n) x)) (↑X : Set ℕ) →
      ∀ M : ℝ, 0 ≤ M → M ≤ 1 / 20 → (∀ x ∈ X, muP (5 * n) x = (2 : ℝ) ^ (-M * n)) →
        Kpred (0.93165597 + 0.396 * M - Real.log (X.card : ℝ) / (Real.log 2 * n)) M) →
    ∃ B : ℝ, 0 < B ∧ ∀ n b : ℕ, ∀ X ⊆ Iwin n b,
      Set.InjOn (fun x => (Vrun (5 * n) x, Jcnt (5 * n) x)) (↑X : Set ℕ) →
        (∑ x ∈ X, (muP (5 * n) x) ^ (396 / 1000 : ℝ)) ≤
          B * (2 : ℝ) ^ ((9316198 / 10000000 : ℝ) * n))
  intro hK
  obtain ⟨n₀, hn₀⟩ := hK
  have hTR := Conjectures.Collatz.ImageThreeReads
  dsimp only at hTR
  let θ : ℝ := 9316198 / 10000000
  let aExp : ℝ := 396 / 1000
  have hθpos : 0 < θ := by norm_num [θ]
  have ha_pos : 0 < aExp := by norm_num [aExp]
  have haEq0396 : aExp = (0.396 : ℝ) := by norm_num [aExp]
  have haEq_r : aExp = (396 / 1000 : ℝ) := rfl
  have hLpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let aSh : ℝ := 0.93161977
  let rSh : ℝ := (2 : ℝ) ^ (aSh - θ)
  have hrSh0 : 0 < rSh := by positivity
  have hrSh1 : rSh < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by dsimp only [aSh, θ]; norm_num)
  have habSh : |rSh| < 1 := by rw [abs_of_pos hrSh0]; exact hrSh1
  have hlim_sh := tendsto_p2_geor_clean rSh habSh
  have hsh_ev : ∀ᶠ n : ℕ in Filter.atTop, ((5 * (n : ℝ) + 1) ^ 2) * rSh ^ n < 1 / 2 :=
    hlim_sh.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨nSh, hnSh⟩ := Filter.eventually_atTop.mp hsh_ev
  let q1 : ℝ := (2 : ℝ) ^ ((0.95 : ℝ) - (0.0198 : ℝ) - θ)
  have hq1_pos : 0 < q1 := by positivity
  have hq1_lt1 : q1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp only [θ]; norm_num)
  have habq1 : |q1| < 1 := by rw [abs_of_pos hq1_pos]; exact hq1_lt1
  let q2 : ℝ := (2 : ℝ) ^ (-(0.0198 : ℝ) - θ)
  have hq2_pos : 0 < q2 := by positivity
  have hq2_lt1 : q2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp only [θ]; norm_num)
  have habq2 : |q2| < 1 := by rw [abs_of_pos hq2_pos]; exact hq2_lt1
  have hlim_d1 := tendsto_p2_geor_clean q1 habq1
  have hlim_d2 := tendsto_p3_geor_clean q2 habq2
  have hd1_ev : ∀ᶠ n : ℕ in Filter.atTop, ((5 * (n : ℝ) + 1) ^ 2) * q1 ^ n < 1 / 4 :=
    hlim_d1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  have hd2_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * q2 ^ n < 1 / 4 :=
    hlim_d2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨nD1, hnD1⟩ := Filter.eventually_atTop.mp hd1_ev
  obtain ⟨nD2, hnD2⟩ := Filter.eventually_atTop.mp hd2_ev
  let Nbig : ℕ := max (max n₀ (max nSh 1)) (max nD1 nD2)
  have hNb1 : 1 ≤ Nbig := by simp only [Nbig]; omega
  have hNb_n0 : n₀ ≤ Nbig := by simp only [Nbig]; omega
  have hNb_nSh : nSh ≤ Nbig := by simp only [Nbig]; omega
  have hNb_nD1 : nD1 ≤ Nbig := by simp only [Nbig]; omega
  have hNb_nD2 : nD2 ≤ Nbig := by simp only [Nbig]; omega
  refine ⟨3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ), by positivity, ?_⟩
  intro n b X hXsub hinj
  by_cases hn : Nbig ≤ n
  · -- LARGE n CASE
    have hn_ge1 : 1 ≤ n := le_trans hNb1 hn
    have hn_n0 : n₀ ≤ n := le_trans hNb_n0 hn
    have hn_nSh : nSh ≤ n := le_trans hNb_nSh hn
    have hn_nD1 : nD1 ≤ n := le_trans hNb_nD1 hn
    have hn_nD2 : nD2 ≤ n := le_trans hNb_nD2 hn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL2n_pos : (0 : ℝ) < Real.log 2 * (n : ℝ) := mul_pos hLpos hnR_pos
    have hD_th_pos : (0 : ℝ) < (2 : ℝ) ^ (θ * (n : ℝ)) := by positivity
    have hApos : 0 < 5 * n := by omega
    let A : ℕ := 5 * n
    let zD : ℝ := (2 : ℝ) ^ (-(0.05 : ℝ) * (n : ℝ))
    have hzD_pos : 0 < zD := by positivity
    have hzD_le1 : zD ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show -(0.05 : ℝ) * (n : ℝ) ≤ 0 by nlinarith [hnR_pos.le])
      dsimp only [zD]
      simpa using h
    have hzD_pow : zD ^ aExp = (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by
      dsimp only [zD]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [haEq0396]
      ring
    let Xdeep : Finset ℕ := X.filter (fun x => muP A x < zD)
    let Xsh : Finset ℕ := X.filter (fun x => ¬ muP A x < zD)
    have hsplit_sum : ∑ x ∈ Xdeep, (muP (5 * n) x) ^ aExp + ∑ x ∈ Xsh, (muP (5 * n) x) ^ aExp
        = ∑ x ∈ X, (muP (5 * n) x) ^ aExp := by
      dsimp only [Xdeep, Xsh]
      exact Finset.sum_filter_add_sum_filter_not X (fun x => muP A x < zD) (fun x => (muP A x) ^ aExp)
    -- SHALLOW
    have hsh_bound : (∑ x ∈ Xsh, (muP (5 * n) x) ^ aExp) ≤ (2 : ℝ) ^ (θ * (n : ℝ)) / 2 := by
      let Pairs : Finset (ℕ × ℕ) := (Finset.range (A + 1)) ×ˢ (Finset.range (A + 1))
      have hmaps : ∀ x ∈ Xsh, sKey A x ∈ Pairs := by
        intro x hx
        have hjle : jOf A x ≤ A := (jOf_spec A x).1
        have hJle : Jcnt (jOf A x) x ≤ jOf A x := Jcnt_le_all (jOf A x) x
        simp only [Pairs, sKey, Finset.mem_product, Finset.mem_range]
        omega
      have hpair_bound : ∀ p ∈ Pairs,
          (∑ x ∈ (Xsh.filter (fun x => sKey A x = p)), (muP (5 * n) x) ^ aExp)
            ≤ (2 : ℝ) ^ (aSh * (n : ℝ)) := by
        intro p hp
        let S := Xsh.filter (fun x => sKey A x = p)
        by_cases hSne : S.Nonempty
        · have hSne' := hSne
          obtain ⟨x0, hx0S⟩ := hSne'
          have hx0all : ∀ x ∈ S, x ∈ Xsh ∧ sKey A x = sKey A x0 := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxsh, hskeq⟩
            have hx0s' := (Finset.mem_filter.mp hx0S)
            exact ⟨hxsh, hskeq.trans hx0s'.2.symm⟩
          have hmu_const : ∀ x ∈ S, muP (5 * n) x = muP A x0 := by
            intro x hx
            exact mu_eq_of_sKey_eq A x x0 (hx0all x hx).2
          have hx0_mu_le1 : muP A x0 ≤ 1 := muP_le_one A x0
          let M : ℝ := -Real.log (muP A x0) / (Real.log 2 * (n : ℝ))
          have hM_eq : (2 : ℝ) ^ (-M * (n : ℝ)) = muP A x0 := by
            have he : -M * (n : ℝ) = Real.log (muP A x0) / Real.log 2 := by
              dsimp only [M]
              field_simp
            rw [he]
            exact eq_two_rpow_of_log_pos (muP A x0) (muP_pos A x0)
          have hM0 : 0 ≤ M := by
            have hlog_le : Real.log (muP A x0) ≤ 0 := Real.log_nonpos (le_of_lt (muP_pos A x0)) hx0_mu_le1
            dsimp only [M]
            apply div_nonneg _ (le_of_lt hL2n_pos)
            linarith
          have hx0_Xsh : x0 ∈ Xsh := (hx0all x0 hx0S).1
          have hx0_not_lt : ¬ muP A x0 < zD := (Finset.mem_filter.mp hx0_Xsh).2
          have hzD_le_mu : zD ≤ muP A x0 := le_of_not_gt hx0_not_lt
          have hlog_zD_le : Real.log zD ≤ Real.log (muP A x0) :=
            Real.log_le_log hzD_pos hzD_le_mu
          have hlog_zD : Real.log zD = (-(0.05 : ℝ) * (n : ℝ)) * Real.log 2 := by
            simp only [zD]
            exact log_two_rpow_val _
          rw [hlog_zD] at hlog_zD_le
          have hMdef : -M * (n : ℝ) * Real.log 2 = Real.log (muP A x0) := by
            have hM_pow_log : Real.log ((2 : ℝ) ^ (-M * (n : ℝ))) = Real.log (muP A x0) := by
              rw [hM_eq]
            rwa [log_two_rpow_val] at hM_pow_log
          have hM005 : M ≤ (0.05 : ℝ) := by
            have hpos : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos hnR_pos hLpos
            have h3 : (-(0.05 : ℝ)) * ((n : ℝ) * Real.log 2) ≤ (-M) * ((n : ℝ) * Real.log 2) := by
              nlinarith [hlog_zD_le, hMdef]
            nlinarith
          have hM120 : M ≤ (1 / 20 : ℝ) := by linarith
          have hS_sub_I : S ⊆ Iwin n b := by
            intro x hx
            exact hXsub ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
          have hS_inj : Set.InjOn (fun x => (Vrun (5 * n) x, Jcnt (5 * n) x)) (↑S : Set ℕ) := by
            intro x hx y hy hxy
            have hxX : x ∈ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hyX : y ∈ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
            exact hinj hxX hyX hxy
          have hS_mu_eq : ∀ x ∈ S, muP (5 * n) x = (2 : ℝ) ^ (-M * (n : ℝ)) := by
            intro x hx
            rw [hmu_const x hx, hM_eq]
          have hKpred := hn₀ n b (le_trans hNb_n0 hn) (by omega : 0 < n) S hS_sub_I hSne hS_inj M hM0 hM120 hS_mu_eq
          have hδ_low := hTR _ M hM0 hM120 hKpred
          have hδ_bound : Real.log (S.card : ℝ) < (0.93161977 + (0.396 : ℝ) * M) * ((n : ℝ) * Real.log 2) := by
            have hstep : Real.log (S.card : ℝ) / (Real.log 2 * (n : ℝ))
                < 0.93165597 + 0.396 * M - 0.00003620 := by
              linarith
            rw [div_lt_iff₀ hL2n_pos] at hstep
            have heq : (0.93165597 + 0.396 * M - 0.00003620) * (Real.log 2 * (n : ℝ))
                = (0.93161977 + 0.396 * M) * ((n : ℝ) * Real.log 2) := by ring
            rwa [heq] at hstep
          have hsum_S : (∑ x ∈ S, (muP (5 * n) x) ^ aExp)
              = (S.card : ℝ) * (muP A x0) ^ aExp := by
            have hstep1 : (∑ x ∈ S, (muP (5 * n) x) ^ aExp) = ∑ x ∈ S, (muP A x0) ^ aExp :=
              Finset.sum_congr rfl (fun x hx => by rw [hmu_const x hx])
            rw [hstep1, Finset.sum_const, nsmul_eq_mul]
          change (∑ x ∈ S, (muP (5 * n) x) ^ aExp) ≤ (2 : ℝ) ^ (aSh * (n : ℝ))
          rw [hsum_S]
          have hpow_mu : (muP A x0) ^ aExp = (2 : ℝ) ^ ((-(0.396 : ℝ) * M) * (n : ℝ)) := by
            rw [← hM_eq, haEq0396, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
          rw [hpow_mu]
          have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hSne)
          have hSc_eq : (S.card : ℝ) = (2 : ℝ) ^ (Real.log (S.card : ℝ) / Real.log 2) :=
            (eq_two_rpow_of_log_pos (S.card : ℝ) hSc_pos).symm
          rw [hSc_eq]
          have hprod_rpow : (2 : ℝ) ^ (Real.log (S.card : ℝ) / Real.log 2) * (2 : ℝ) ^ ((-(0.396 : ℝ) * M) * (n : ℝ))
              = (2 : ℝ) ^ (Real.log (S.card : ℝ) / Real.log 2 + (-(0.396 : ℝ) * M) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [hprod_rpow]
          apply le_of_lt
          apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          have hdiv_lt : Real.log (S.card : ℝ) / Real.log 2
              < (0.93161977 + (0.396 : ℝ) * M) * (n : ℝ) := by
            rw [div_lt_iff₀ hLpos]
            have h := hδ_bound
            have heq2 : (0.93161977 + (0.396 : ℝ) * M) * ((n : ℝ) * Real.log 2)
                = (0.93161977 + (0.396 : ℝ) * M) * (n : ℝ) * Real.log 2 := by ring
            rwa [heq2] at h
          nlinarith [hdiv_lt]
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          change (∑ x ∈ S, (muP (5 * n) x) ^ aExp) ≤ (2 : ℝ) ^ (aSh * (n : ℝ))
          rw [hSe, Finset.sum_empty]
          positivity
      have hsum_fib := Finset.sum_fiberwise_of_maps_to (s := Xsh) (t := Pairs) (g := fun x => sKey A x) hmaps
        (f := fun x => (muP (5 * n) x) ^ aExp)
      have hle1 : (∑ x ∈ Xsh, (muP (5 * n) x) ^ aExp)
          ≤ ((A + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (aSh * (n : ℝ)) := by
        calc
          (∑ x ∈ Xsh, (muP (5 * n) x) ^ aExp)
              = ∑ p ∈ Pairs, ∑ x ∈ Xsh with sKey A x = p, (muP (5 * n) x) ^ aExp := hsum_fib.symm
          _ ≤ ∑ _p ∈ Pairs, (2 : ℝ) ^ (aSh * (n : ℝ)) := Finset.sum_le_sum hpair_bound
          _ = ((A + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (aSh * (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp only [Pairs, Finset.card_product, Finset.card_range]
              push_cast
              ring
      have hsh_mult : ((5 * (n : ℝ) + 1) ^ 2) * rSh ^ n < 1 / 2 := hnSh n hn_nSh
      have hrSh_pow : rSh ^ n = (2 : ℝ) ^ ((aSh - θ) * (n : ℝ)) := (two_rpow_c_mul_n_eq_pow (aSh - θ) n).symm
      rw [hrSh_pow] at hsh_mult
      have hmul_sh := mul_lt_mul_of_pos_right hsh_mult hD_th_pos
      have hprod_eq : (((5 * (n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ ((aSh - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ))
          = ((5 * (n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (aSh * (n : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring
      rw [hprod_eq] at hmul_sh
      have hcard_eq : ((A + 1 : ℕ) : ℝ) ^ 2 = ((5 * (n : ℝ) + 1) ^ 2) := by
        simp only [A]
        push_cast
        ring
      rw [hcard_eq] at hle1
      refine le_trans hle1 (le_of_lt ?_)
      calc ((5 * (n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (aSh * (n : ℝ))
          < 1 / 2 * (2 : ℝ) ^ (θ * (n : ℝ)) := hmul_sh
        _ = (2 : ℝ) ^ (θ * (n : ℝ)) / 2 := by ring
    -- DEEP
    have hdeep_bound : (∑ x ∈ Xdeep, (muP (5 * n) x) ^ aExp) ≤ (2 : ℝ) ^ (θ * (n : ℝ)) / 2 := by
      have hexC : ∀ x ∈ Xdeep, ∃ j, j ≤ A ∧ dP j x < zD := by
        intro x hxD
        have hxmu : muP A x < zD := (Finset.mem_filter.mp hxD).2
        have hjle := (jOf_spec A x).1
        have hjeq := (jOf_spec A x).2
        exact ⟨jOf A x, hjle, by rw [← hjeq]; exact hxmu⟩
      let tOf : ℕ → ℕ := fun x =>
        if h : ∃ j, j ≤ A ∧ dP j x < zD then Nat.find h else 0
      have htOf_spec : ∀ x ∈ Xdeep, tOf x ≤ A ∧ dP (tOf x) x < zD ∧
          ∀ i < tOf x, zD ≤ dP i x := by
        intro x hxD
        have h : ∃ j, j ≤ A ∧ dP j x < zD := hexC x hxD
        have heq : tOf x = Nat.find h := by
          dsimp only [tOf]
          exact dite_eq_left h
        rw [heq]
        obtain ⟨h1, h2⟩ := Nat.find_spec h
        refine ⟨h1, h2, ?_⟩
        intro i hi
        have hmin := Nat.find_min h hi
        by_contra hcon
        exact hmin ⟨le_trans (le_of_lt hi) h1, lt_of_not_ge hcon⟩
      let Pairs : Finset (ℕ × ℕ) := (Finset.range (A + 1)) ×ˢ (Finset.range (A + 1))
      let keyD : ℕ → ℕ × ℕ := fun x => (tOf x, Jcnt (tOf x) x)
      have hmapsD : ∀ x ∈ Xdeep, keyD x ∈ Pairs := by
        intro x hxD
        have hts := htOf_spec x hxD
        have hJle : Jcnt (tOf x) x ≤ tOf x := Jcnt_le_all (tOf x) x
        simp only [keyD, Pairs, Finset.mem_product, Finset.mem_range]
        omega
      -- Group bound by t and Jcnt t
      have hgroup_bound : ∀ p ∈ Pairs,
          (∑ x ∈ (Xdeep.filter (fun x => keyD x = p)), (muP (5 * n) x) ^ aExp)
            ≤ (zD * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by
        intro p hp
        let S := Xdeep.filter (fun x => keyD x = p)
        by_cases hSne : S.Nonempty
        · have hSne' := hSne
          obtain ⟨x0, hx0S⟩ := hSne'
          have hx_of_S : ∀ x ∈ S, x ∈ Xdeep ∧ keyD x = p := by
            intro x hx
            exact Finset.mem_filter.mp hx
          have ht_of_S : ∀ x ∈ S, tOf x = p.1 := by
            intro x hx
            exact congrArg Prod.fst (hx_of_S x hx).2
          have hx0D : x0 ∈ Xdeep := (hx_of_S x0 hx0S).1
          have ht_le : p.1 ≤ A := by
            rw [← ht_of_S x0 hx0S]
            exact (htOf_spec x0 hx0D).1
          have hSsub_X : S ⊆ X := by
            intro x hx
            exact (Finset.mem_filter.mp (hx_of_S x hx).1).1
          have hS_cond : ∀ x ∈ S, dP p.1 x < zD ∧ (∀ i < p.1, zD ≤ dP i x) := by
            intro x hx
            have hsp := htOf_spec x (hx_of_S x hx).1
            rw [← ht_of_S x hx]
            exact ⟨hsp.2.1, hsp.2.2⟩
          have hmu_le : ∀ x ∈ S, (muP (5 * n) x) ^ aExp ≤ (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by
            intro x hx
            have hxmu_lt : muP (5 * n) x < zD := by
              have hA_eq : (5 * n : ℕ) = A := rfl
              have hmle : muP (5 * n) x ≤ dP p.1 x := muP_le (5 * n) x p.1 (by rw [hA_eq]; exact ht_le)
              linarith [(hS_cond x hx).1]
            have h1 := Real.rpow_le_rpow (le_of_lt (muP_pos (5 * n) x)) (le_of_lt hxmu_lt) (le_of_lt ha_pos)
            rw [hzD_pow] at h1
            exact h1
          have hcard := deep_group_card zD hzD_pos hzD_le1 n b A p.1 X hXsub hinj ht_le S hSsub_X hS_cond
          have hcard_le' : (S.card : ℝ) ≤ zD * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1 := by
            have hpr : (p.1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast ht_le
            linarith [hcard]
          have hsum_le : (∑ x ∈ S, (muP (5 * n) x) ^ aExp) ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by
            have h := Finset.sum_le_sum hmu_le
            simpa [Finset.sum_const, nsmul_eq_mul] using h
          have hw_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by positivity
          change (∑ x ∈ S, (muP (5 * n) x) ^ aExp) ≤
            (zD * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))
          exact le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_le' hw_nn)
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          change (∑ x ∈ S, (muP (5 * n) x) ^ aExp) ≤ _
          rw [hSe, Finset.sum_empty]
          positivity
      have hsum_fib := Finset.sum_fiberwise_of_maps_to (s := Xdeep) (t := Pairs) (g := keyD) hmapsD
        (f := fun x => (muP (5 * n) x) ^ aExp)
      have hle2 : (∑ x ∈ Xdeep, (muP (5 * n) x) ^ aExp)
          ≤ (5 * (n : ℝ) + 1) ^ 2 * ((zD * (2 : ℝ) ^ n + 5 * (n : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))) := by
        calc
          (∑ x ∈ Xdeep, (muP (5 * n) x) ^ aExp)
              = ∑ p ∈ Pairs, ∑ x ∈ Xdeep with keyD x = p, (muP (5 * n) x) ^ aExp := hsum_fib.symm
          _ ≤ ∑ _p ∈ Pairs, (zD * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) :=
                Finset.sum_le_sum hgroup_bound
          _ = ((A + 1 : ℕ) : ℝ) ^ 2 * ((zD * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp only [Pairs, Finset.card_product, Finset.card_range]
              push_cast
              ring
          _ = _ := by
              have hA_cast : ((A + 1 : ℕ) : ℝ) ^ 2 = ((5 * (n : ℝ) + 1) ^ 2) := by
                simp only [A]; push_cast; ring
              have hA_div3 : (A : ℝ) / 3 = 5 * (n : ℝ) / 3 := by simp only [A]; push_cast; ring
              rw [hA_cast, hA_div3]
      refine le_trans hle2 ?_
      have hq1_pow : q1 ^ n = (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ)) := (two_rpow_c_mul_n_eq_pow (0.95 - 0.0198 - θ) n).symm
      have hq2_pow : q2 ^ n = (2 : ℝ) ^ ((-(0.0198 : ℝ) - θ) * (n : ℝ)) := (two_rpow_c_mul_n_eq_pow (-(0.0198 : ℝ) - θ) n).symm
      have hd1m : ((5 * (n : ℝ) + 1) ^ 2) * q1 ^ n < 1 / 4 := hnD1 n hn_nD1
      have hd2m : ((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * q2 ^ n < 1 / 4 := hnD2 n hn_nD2
      rw [hq1_pow] at hd1m
      rw [hq2_pow] at hd2m
      have hzD_exp : zD * (2 : ℝ) ^ n = (2 : ℝ) ^ ((0.95 : ℝ) * (n : ℝ)) := by
        dsimp only [zD]
        have h2n_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ ((1 : ℝ) * (n : ℝ)) := by
          rw [one_mul, Real.rpow_natCast]
        rw [h2n_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have hpowL : zD * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))
          = (2 : ℝ) ^ ((0.95 - 0.0198) * (n : ℝ)) := by
        rw [hzD_exp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have hpowR1 : (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ))
          = (2 : ℝ) ^ ((0.95 - 0.0198) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have heqA : ((5 * (n : ℝ) + 1) ^ 2 * ((zD * (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))))
          = ((5 * (n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ)) := by
        have h1 : zD * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ))
            = (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ)) := by
          rw [hpowL, ← hpowR1]
        rw [h1]
        ring
      have hpowR2 : (2 : ℝ) ^ ((-(0.0198 : ℝ) - θ) * (n : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ))
          = (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have heqB : ((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)))
          = (((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * (2 : ℝ) ^ ((-(0.0198 : ℝ) - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ)) := by
        rw [← hpowR2]
        ring
      have hmul1 := mul_lt_mul_of_pos_right hd1m hD_th_pos
      have hmul2 := mul_lt_mul_of_pos_right hd2m hD_th_pos
      have hD1_lhs : ((5 * (n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ)) < (2 : ℝ) ^ (θ * (n : ℝ)) / 4 := by
        calc ((5 * (n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((0.95 - 0.0198 - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ))
            < 1 / 4 * (2 : ℝ) ^ (θ * (n : ℝ)) := hmul1
          _ = (2 : ℝ) ^ (θ * (n : ℝ)) / 4 := by ring
      have hD2_lhs : (((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * (2 : ℝ) ^ ((-(0.0198 : ℝ) - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ)) < (2 : ℝ) ^ (θ * (n : ℝ)) / 4 := by
        calc (((5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1)) * (2 : ℝ) ^ ((-(0.0198 : ℝ) - θ) * (n : ℝ))) * (2 : ℝ) ^ (θ * (n : ℝ))
            < 1 / 4 * (2 : ℝ) ^ (θ * (n : ℝ)) := hmul2
          _ = (2 : ℝ) ^ (θ * (n : ℝ)) / 4 := by ring
      have hsplit_final : ((5 * (n : ℝ) + 1) ^ 2) * ((zD * (2 : ℝ) ^ n + 5 * (n : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)))
          = (5 * (n : ℝ) + 1) ^ 2 * ((zD * (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)))
            + (5 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) / 3 + 1) * (2 : ℝ) ^ (-(0.0198 : ℝ) * (n : ℝ)) := by ring
      rw [hsplit_final, heqA, heqB]
      linarith [hD1_lhs, hD2_lhs]
    -- Combine shallow + deep
    have htotal_le : (∑ x ∈ X, (muP (5 * n) x) ^ aExp) ≤ (2 : ℝ) ^ (θ * (n : ℝ)) := by
      have hadd := add_le_add hdeep_bound hsh_bound
      calc (∑ x ∈ X, (muP (5 * n) x) ^ aExp)
          = (∑ x ∈ Xdeep, (muP (5 * n) x) ^ aExp) + (∑ x ∈ Xsh, (muP (5 * n) x) ^ aExp) := hsplit_sum.symm
        _ ≤ (2 : ℝ) ^ (θ * (n : ℝ)) / 2 + (2 : ℝ) ^ (θ * (n : ℝ)) / 2 := hadd
        _ = (2 : ℝ) ^ (θ * (n : ℝ)) := by ring
    change (∑ x ∈ X, (muP (5 * n) x) ^ aExp) ≤
      (3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ))
    have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ (θ * (Nbig : ℝ)) :=
      one_le_two_rpow_nonneg _ (by positivity)
    have hB2 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nbig : ℝ) :=
      one_le_two_rpow_nonneg _ (by positivity)
    have hB_ge1 : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ) := by
      linarith
    refine le_trans htotal_le ?_
    calc (2 : ℝ) ^ (θ * (n : ℝ)) = 1 * (2 : ℝ) ^ (θ * (n : ℝ)) := (one_mul _).symm
      _ ≤ (3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ)) * (2 : ℝ) ^ (θ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_ge1 (le_of_lt hD_th_pos)
  · -- SMALL n CASE (Nbig > n)
    have hn_lt : n < Nbig := lt_of_not_ge hn
    have hpow_le : (2 : ℕ) ^ n ≤ 2 ^ Nbig := Nat.pow_le_pow_right (by norm_num) (le_of_lt hn_lt)
    have hsub : X.card ≤ (2 : ℕ) ^ n := by
      have hc := Finset.card_le_card hXsub
      have hIw : (Iwin n b).card = (2 : ℕ) ^ n := by
        simp only [Iwin, Nat.card_Ico]
        exact Nat.add_sub_cancel_left b ((2 : ℕ) ^ n)
      rwa [hIw] at hc
    have hXn : X.card ≤ (2 : ℕ) ^ Nbig := le_trans hsub hpow_le
    have hXcardR : (X.card : ℝ) ≤ (2 : ℝ) ^ (Nbig : ℝ) := by
      have hc : (X.card : ℝ) ≤ ((2 : ℝ) ^ Nbig) := by exact_mod_cast hXn
      rwa [← Real.rpow_natCast (2 : ℝ) Nbig] at hc
    have hmu1 : ∀ x ∈ X, (muP (5 * n) x) ^ (396 / 1000 : ℝ) ≤ 1 := by
      intro x hx
      apply Real.rpow_le_one (le_of_lt (muP_pos (5 * n) x)) (muP_le_one (5 * n) x) (by norm_num)
    have hsum_le_card : (∑ x ∈ X, (muP (5 * n) x) ^ (396 / 1000 : ℝ)) ≤ (X.card : ℝ) := by
      have h := Finset.sum_le_sum hmu1
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hRge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((9316198 / 10000000 : ℝ) * (n : ℝ)) :=
      one_le_two_rpow_nonneg _ (by positivity)
    have h2Npos : (0 : ℝ) < (2 : ℝ) ^ (Nbig : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hRge1 (le_of_lt h2Npos)
    rw [mul_one] at hmul
    have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nbig : ℝ) := one_le_two_rpow_nonneg (Nbig : ℝ) (by positivity)
    have hB1s : (1 : ℝ) ≤ (2 : ℝ) ^ (θ * (Nbig : ℝ)) := one_le_two_rpow_nonneg (θ * (Nbig : ℝ)) (by positivity)
    have hB_ge2N : (2 : ℝ) ^ (Nbig : ℝ) ≤ 3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ) := by
      linarith
    have hB_nn : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ) := by linarith
    have hprod_ge : (2 : ℝ) ^ (Nbig : ℝ) ≤
        (3 * (2 : ℝ) ^ (θ * (Nbig : ℝ)) + 2 * (2 : ℝ) ^ (Nbig : ℝ)) * (2 : ℝ) ^ ((9316198 / 10000000 : ℝ) * (n : ℝ)) := by
      have hm := mul_le_mul hB_ge2N hRge1 (by norm_num : (0 : ℝ) ≤ 1) hB_nn
      simpa only [mul_one] using hm
    exact le_trans (le_trans hsum_le_card hXcardR) hprod_ge
