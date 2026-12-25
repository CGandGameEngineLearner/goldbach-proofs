import Mathlib

theorem Conjectures.Goldbach.TmUniformStripTurnCost : (by
  exact
    ∀ m k r N : ℕ, 2 ≤ m → 4*k + m ≤ N →
      ((∃ (f : Fin k → Fin k) (s : Fin k) (right : Fin k → Bool)
          (report : Bool → Fin k → Bool),
        let q := fun t : ℕ => Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) t
        let R := fun t : ℕ => Nat.rec (motive := fun _ => ℕ) 0
          (fun i a => a + (if right (q i) then 1 else 0)) t
        let pos := fun (x t : ℕ) => (Int.ofNat x) + 2 * (Int.ofNat (R t)) - (Int.ofNat t)
        (∃ a p : ℕ, 0 < p ∧ a+p ≤ k ∧ q (a+p) = q a ∧
          (∀ i j : ℕ, i < j → j < a+p → q i ≠ q j) ∧
          R a + r ≤ R (a+p) ∧ R (a+p) + r ≤ R a + p) ∧
        (∀ x : ℕ, 1 ≤ x → x ≤ N → ∃ t : ℕ,
          (∀ i : ℕ, i < t → 1 ≤ pos x i ∧ pos x i ≤ (Int.ofNat N)) ∧
          (pos x t = 0 ∨ pos x t = (Int.ofNat N) + 1) ∧
          report (decide (pos x t = 0)) (q t) = decide (m ∣ x))) ↔
      m + 2*r ≤ k)) := by
  intro m k r N hm hN
  constructor
  · rintro ⟨f, s, right, report, hcyc, hesc⟩
    dsimp only at hcyc hesc ⊢
    set q : ℕ → Fin k := fun t => Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) t
    set R : ℕ → ℕ := fun t => Nat.rec (motive := fun _ => ℕ) 0
      (fun i a => a + (if right (q i) then 1 else 0)) t
    set pos : ℕ → ℕ → ℤ := fun x t => (Int.ofNat x) + 2 * (Int.ofNat (R t)) - (Int.ofNat t)
    rcases hcyc with ⟨a, p, hp, hap, hqa, _huniq, hRr1, hRr2⟩
    have hqa' : q (a + p) = q a := hqa
    have hRr1' : R a + r ≤ R (a + p) := hRr1
    have hRr2' : R (a + p) + r ≤ R a + p := hRr2
    have hesc' : ∀ x : ℕ, 1 ≤ x → x ≤ N → ∃ t : ℕ,
        (∀ i : ℕ, i < t → 1 ≤ pos x i ∧ pos x i ≤ (N : ℤ)) ∧
        (pos x t = 0 ∨ pos x t = (N : ℤ) + 1) ∧
        report (decide (pos x t = 0)) (q t) = decide (m ∣ x) := hesc
    have hq_succ : ∀ t, q (t + 1) = f (q t) := fun t => rfl
    have hR_succ : ∀ t, R (t + 1) = R t + (if right (q t) then 1 else 0) := fun t => rfl
    have hq_per : ∀ t, a ≤ t → q (t + p) = q t := by
      intro t ht
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction j with
      | zero => simpa using hqa'
      | succ j ih =>
        rw [show a + (j + 1) + p = (a + j + p) + 1 by omega,
            show a + (j + 1) = (a + j) + 1 by omega, hq_succ, hq_succ, ih (by omega)]
    have hq_per_mul : ∀ t j, a ≤ t → q (t + j * p) = q t := by
      intro t j ht
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show t + (j + 1) * p = (t + j * p) + p by ring, hq_per _ (by omega), ih]
    set c : ℕ := R (a + p) - R a with hc_def
    have hc_le : R a + c = R (a + p) := by
      rw [hc_def]; omega
    have hR_diff : ∀ t, a ≤ t → R (t + p) - R t = c := by
      intro t ht
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction j with
      | zero => simp [hc_def]
      | succ j ih =>
        have h1 : R (a + j + p) ≥ R (a + j) := by
          have : ∀ n d, R n ≤ R (n + d) := by
            intro n d; induction d with
            | zero => simp
            | succ d ihd => rw [show n + (d + 1) = (n + d) + 1 by omega, hR_succ]; omega
          exact this _ _
        have hqeq : q (a + j + p) = q (a + j) := hq_per (a + j) (by omega)
        rw [show a + (j + 1) + p = (a + j + p) + 1 by omega,
            show a + (j + 1) = (a + j) + 1 by omega, hR_succ, hR_succ, hqeq]
        have := ih (by omega)
        omega
    have hR_mono : ∀ t1 t2, t1 ≤ t2 → R t1 ≤ R t2 ∧ R t2 - R t1 ≤ t2 - t1 := by
      intro t1 t2 hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show t1 + (d + 1) = (t1 + d) + 1 by omega, hR_succ]
        split_ifs <;> omega
    have hR_per : ∀ t, a ≤ t → R (t + p) = R t + c := by
      intro t ht
      have h1 := (hR_mono t (t + p) (by omega)).1
      have h2 := hR_diff t ht
      omega
    have hpos_add : ∀ x t, pos (x + 0) t = pos x t := by intro x t; simp
    set Δ : ℤ := 2 * (c : ℤ) - (p : ℤ) with hΔ_def
    have hpos_per : ∀ x t, a ≤ t → pos x (t + p) = pos x t + Δ := by
      intro x t ht
      simp only [pos, Int.ofNat_eq_natCast, hΔ_def, hR_per t ht]
      push_cast
      ring
    have hpos_per_mul : ∀ x t j, a ≤ t → pos x (t + j * p) = pos x t + (j : ℤ) * Δ := by
      intro x t j ht
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show t + (j + 1) * p = (t + j * p) + p by ring, hpos_per _ _ (by omega), ih]
        push_cast; ring
    have hpos_shift : ∀ x d t, pos (x + d) t = pos x t + (d : ℤ) := by
      intro x d t
      simp only [pos, Int.ofNat_eq_natCast]
      push_cast; ring
    have hpos_bound : ∀ (x t : ℕ), (x : ℤ) - (t : ℤ) ≤ pos x t ∧ pos x t ≤ (x : ℤ) + (t : ℤ) := by
      intro x t
      have ⟨_, hRle⟩ := hR_mono 0 t (Nat.zero_le t)
      have hR0 : R 0 = 0 := rfl
      simp only [pos, Int.ofNat_eq_natCast]
      omega
    have hc_bounds : r ≤ c ∧ c + r ≤ p := by omega
    have hΔ_abs_le : Δ.natAbs ≤ p := by omega
    have hΔ_ne : Δ ≠ 0 := by
      intro hΔ0
      obtain ⟨t, hstay, hexit, _⟩ := hesc' (k + 1) (by omega) (by omega)
      have hok : ∀ i, 1 ≤ pos (k + 1) i ∧ pos (k + 1) i ≤ (N : ℤ) := by
        intro i
        by_cases hi : i < a + p
        · have hb := hpos_bound (k + 1) i
          omega
        · have hge : a ≤ i := by omega
          set j := (i - a) / p
          set u := (i - a) % p
          have hdecomp : i = (a + u) + j * p := by
            have hd := Nat.div_add_mod (i - a) p
            change p * j + u = i - a at hd
            have hmul : p * j = j * p := mul_comm p j
            omega
          have hu_lt : u < p := Nat.mod_lt _ hp
          rw [hdecomp, hpos_per_mul (k + 1) (a + u) j (by omega), hΔ0]
          simp only [mul_zero, Int.add_zero]
          have hb := hpos_bound (k + 1) (a + u)
          omega
      have := hok t
      omega
    have hpick : ∃ x : ℕ, k + 1 ≤ x ∧ x ≤ k + m ∧ m ∣ x := by
      refine ⟨m * ((k + m) / m), ?_, ?_, dvd_mul_right m _⟩
      · have h1 := Nat.div_add_mod (k + m) m
        have h2 := Nat.mod_lt (k + m) (by omega : 0 < m)
        omega
      · exact Nat.mul_div_le (k + m) m
    obtain ⟨x0, hx0_lo, hx0_hi, hx0_dvd⟩ := hpick
    have hmd_le : m ≤ Δ.natAbs := by
      by_cases hneg : Δ < 0
      · set d : ℕ := Δ.natAbs
        have hd_eq : (d : ℤ) = -Δ := by omega
        have hd_pos : 0 < d := by omega
        have hx0_le : x0 + d + k ≤ N := by omega
        have hno_right : ∀ x, k + 1 ≤ x → x + k ≤ N → ∀ i, pos x i ≤ (N : ℤ) := by
          intro x hx1 hx2 i
          by_cases hi : i < a + p
          · have hb := hpos_bound x i; omega
          · set j := (i - a) / p
            set u := (i - a) % p
            have hdecomp : i = (a + u) + j * p := by
              have hd := Nat.div_add_mod (i - a) p
              change p * j + u = i - a at hd
              have hmul : p * j = j * p := mul_comm p j
              omega
            have hu_lt : u < p := Nat.mod_lt _ hp
            rw [hdecomp, hpos_per_mul x (a + u) j (by omega)]
            have hb := hpos_bound x (a + u)
            have hjΔ : (j : ℤ) * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (le_of_lt hneg)
            omega
        obtain ⟨t, hstay, hexit, hrep0⟩ := hesc' x0 (by omega) (by omega)
        have hexit0 : pos x0 t = 0 := by
          have := hno_right x0 hx0_lo (by omega) t
          omega
        have ht_ge : a + p ≤ t := by
          by_contra hlt
          have hb := hpos_bound x0 t
          omega
        obtain ⟨t', hstay', hexit', hrep'⟩ := hesc' (x0 + d) (by omega) (by omega)
        have hpos_eq : ∀ i, a ≤ i → pos (x0 + d) (i + p) = pos x0 i := by
          intro i hi
          rw [hpos_shift, hpos_per x0 i hi, hd_eq]; omega
        have hlt_stay : ∀ i, i < t + p → 1 ≤ pos (x0 + d) i ∧ pos (x0 + d) i ≤ (N : ℤ) := by
          intro i hi
          by_cases hia : i < a + p
          · have hb := hpos_bound (x0 + d) i; omega
          · have hsub : a ≤ i - p := by omega
            have heq : i = (i - p) + p := by omega
            rw [heq, hpos_eq (i - p) hsub]
            exact hstay (i - p) (by omega)
        have hat_tp : pos (x0 + d) (t + p) = 0 := by
          rw [hpos_eq t (by omega), hexit0]
        have ht'_eq : t' = t + p := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hlt_stay t' hlt
            omega
          · have h1 := hstay' (t + p) hgt
            omega
        rw [ht'_eq, hat_tp, hq_per t (by omega)] at hrep'
        rw [hexit0] at hrep0
        have hdec_eq : decide (m ∣ x0 + d) = decide (m ∣ x0) := by
          rw [← hrep', hrep0]
        have hdvd_sum : m ∣ x0 + d := by
          simpa [hx0_dvd] using hdec_eq
        have hdvd_d : m ∣ d := (Nat.dvd_add_right hx0_dvd).mp hdvd_sum
        exact Nat.le_of_dvd hd_pos hdvd_d
      · have hneg' : 0 ≤ Δ := not_lt.mp hneg
        have hposΔ : 0 < Δ := lt_of_le_of_ne hneg' (Ne.symm hΔ_ne)
        set d : ℕ := Δ.natAbs
        have hd_eq : (d : ℤ) = Δ := by omega
        have hd_pos : 0 < d := by omega
        have hno_left : ∀ x, k + 1 ≤ x → ∀ i, 1 ≤ pos x i := by
          intro x hx1 i
          by_cases hi : i < a + p
          · have hb := hpos_bound x i; omega
          · set j := (i - a) / p
            set u := (i - a) % p
            have hdecomp : i = (a + u) + j * p := by
              have hd := Nat.div_add_mod (i - a) p
              change p * j + u = i - a at hd
              have hmul : p * j = j * p := mul_comm p j
              omega
            have hu_lt : u < p := Nat.mod_lt _ hp
            rw [hdecomp, hpos_per_mul x (a + u) j (by omega)]
            have hb := hpos_bound x (a + u)
            have hjΔ : 0 ≤ (j : ℤ) * Δ := mul_nonneg (Nat.cast_nonneg j) (le_of_lt hposΔ)
            omega
        obtain ⟨t, hstay, hexit, hrep1⟩ := hesc' (x0 + d) (by omega) (by omega)
        have hexitN : pos (x0 + d) t = (N : ℤ) + 1 := by
          have := hno_left (x0 + d) (by omega) t
          omega
        have ht_ge : a + p ≤ t := by
          by_contra hlt
          have hb := hpos_bound (x0 + d) t
          omega
        obtain ⟨t', hstay', hexit', hrep'⟩ := hesc' x0 (by omega) (by omega)
        have hpos_eq : ∀ i, a ≤ i → pos x0 (i + p) = pos (x0 + d) i := by
          intro i hi
          rw [hpos_shift, hpos_per x0 i hi, hd_eq]
        have hlt_stay : ∀ i, i < t + p → 1 ≤ pos x0 i ∧ pos x0 i ≤ (N : ℤ) := by
          intro i hi
          by_cases hia : i < a + p
          · have hb := hpos_bound x0 i; omega
          · have hsub : a ≤ i - p := by omega
            have heq : i = (i - p) + p := by omega
            rw [heq, hpos_eq (i - p) hsub]
            exact hstay (i - p) (by omega)
        have hat_tp : pos x0 (t + p) = (N : ℤ) + 1 := by
          rw [hpos_eq t (by omega), hexitN]
        have ht'_eq : t' = t + p := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hlt_stay t' hlt
            omega
          · have h1 := hstay' (t + p) hgt
            omega
        rw [ht'_eq, hat_tp, hq_per t (by omega)] at hrep'
        rw [hexitN] at hrep1
        have hdec_eq : decide (m ∣ x0) = decide (m ∣ x0 + d) := by
          rw [← hrep', hrep1]
        have hdvd_sum : m ∣ x0 + d := by
          simpa [hx0_dvd] using hdec_eq.symm
        have hdvd_d : m ∣ d := (Nat.dvd_add_right hx0_dvd).mp hdvd_sum
        exact Nat.le_of_dvd hd_pos hdvd_d
    omega
  · intro hk
    set p : ℕ := m + 2 * r with hp_def
    have hp_pos : 0 < p := by omega
    have hk_pos : 0 < k := by omega
    let f : Fin k → Fin k := fun i =>
      if h : i.val < p then ⟨(i.val + 1) % p, by
        have := Nat.mod_lt (i.val + 1) hp_pos; omega⟩ else i
    let s : Fin k := ⟨0, hk_pos⟩
    let right : Fin k → Bool := fun i => decide (i.val < r)
    let report : Bool → Fin k → Bool := fun isLeft u =>
      if isLeft then
        decide ((m : ℤ) ∣ ((u.val : ℤ) - 2 * (min u.val r : ℤ)))
      else
        decide (m ∣ (N + 1 - u.val))
    refine ⟨f, s, right, report, ?_, ?_⟩
    · dsimp only
      set q : ℕ → Fin k := fun t => Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) t
      set R : ℕ → ℕ := fun t => Nat.rec (motive := fun _ => ℕ) 0
        (fun i a => a + (if right (q i) then 1 else 0)) t
      have hq_val : ∀ t, (q t).val = t % p := by
        intro t
        induction t with
        | zero => simp [q, s]
        | succ t ih =>
          change (f (q t)).val = (t + 1) % p
          have hlt : (q t).val < p := by rw [ih]; exact Nat.mod_lt t hp_pos
          simp only [f, dite_eq_left hlt, ih, Nat.mod_add_mod]
      have hR_eq : ∀ t, R t = (t / p) * r + min (t % p) r := by
        intro t
        induction t with
        | zero => simp [R]
        | succ t ih =>
          change R t + (if right (q t) then 1 else 0) = ((t + 1) / p) * r + min ((t + 1) % p) r
          rw [ih]
          simp only [right, hq_val t, decide_eq_true_eq]
          have hmod_lt : t % p < p := Nat.mod_lt t hp_pos
          by_cases hlast : t % p + 1 = p
          · have hdiv_succ : (t + 1) / p = t / p + 1 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = (t / p + 1) * p := by nlinarith
              rw [h2, Nat.mul_div_cancel _ hp_pos]
            have hmod_succ : (t + 1) % p = 0 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p + 1) := by nlinarith
              rw [h2, Nat.mul_mod_right]
            rw [hdiv_succ, hmod_succ]
            have hnr : ¬(t % p < r) := by omega
            simp only [ite_eq_right hnr]
            have hmin_eq : min (t % p) r = r := by omega
            rw [hmin_eq, min_eq_left (Nat.zero_le _), Nat.add_mul, Nat.one_mul]
          · have hlt' : t % p + 1 < p := by omega
            have hdiv_succ : (t + 1) / p = t / p := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p) + (t % p + 1) := by omega
              rw [h2, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt', Nat.add_zero]
            have hmod_succ : (t + 1) % p = t % p + 1 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p) + (t % p + 1) := by omega
              rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
            rw [hdiv_succ, hmod_succ]
            split_ifs <;> omega
      refine ⟨0, p, hp_pos, by omega, ?_, ?_, ?_, ?_⟩
      · change q (0 + p) = q 0
        apply Fin.ext; simp [hq_val]
      · intro i j hij hj
        change q i ≠ q j
        intro heq
        have := congrArg Fin.val heq
        simp only [hq_val] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      · change R 0 + r ≤ R (0 + p)
        simp [hR_eq, Nat.div_self hp_pos]
      · change R (0 + p) + r ≤ R 0 + p
        simp [hR_eq, Nat.div_self hp_pos]; omega
    · dsimp only
      set q : ℕ → Fin k := fun t => Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) t
      set R : ℕ → ℕ := fun t => Nat.rec (motive := fun _ => ℕ) 0
        (fun i a => a + (if right (q i) then 1 else 0)) t
      set pos : ℕ → ℕ → ℤ := fun x t => (Int.ofNat x) + 2 * (Int.ofNat (R t)) - (Int.ofNat t)
      have hq_val : ∀ t, (q t).val = t % p := by
        intro t
        induction t with
        | zero => simp [q, s]
        | succ t ih =>
          change (f (q t)).val = (t + 1) % p
          have hlt : (q t).val < p := by rw [ih]; exact Nat.mod_lt t hp_pos
          simp only [f, dite_eq_left hlt, ih, Nat.mod_add_mod]
      have hR_eq : ∀ t, R t = (t / p) * r + min (t % p) r := by
        intro t
        induction t with
        | zero => simp [R]
        | succ t ih =>
          change R t + (if right (q t) then 1 else 0) = ((t + 1) / p) * r + min ((t + 1) % p) r
          rw [ih]
          simp only [right, hq_val t, decide_eq_true_eq]
          have hmod_lt : t % p < p := Nat.mod_lt t hp_pos
          by_cases hlast : t % p + 1 = p
          · have hdiv_succ : (t + 1) / p = t / p + 1 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = (t / p + 1) * p := by nlinarith
              rw [h2, Nat.mul_div_cancel _ hp_pos]
            have hmod_succ : (t + 1) % p = 0 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p + 1) := by nlinarith
              rw [h2, Nat.mul_mod_right]
            rw [hdiv_succ, hmod_succ]
            have hnr : ¬(t % p < r) := by omega
            simp only [ite_eq_right hnr]
            have hmin_eq : min (t % p) r = r := by omega
            rw [hmin_eq, min_eq_left (Nat.zero_le _), Nat.add_mul, Nat.one_mul]
          · have hlt' : t % p + 1 < p := by omega
            have hdiv_succ : (t + 1) / p = t / p := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p) + (t % p + 1) := by omega
              rw [h2, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt', Nat.add_zero]
            have hmod_succ : (t + 1) % p = t % p + 1 := by
              have h1 := Nat.div_add_mod t p
              have h2 : t + 1 = p * (t / p) + (t % p + 1) := by omega
              rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
            rw [hdiv_succ, hmod_succ]
            split_ifs <;> omega
      intro x hx1 hxN
      by_cases hx_hi : N < x + r
      · set t := N + 1 - x
        have ht_le_r : t ≤ r := by omega
        have ht_lt_p : t < p := by omega
        have hpos_tN : pos x t = (N : ℤ) + 1 := by
          have hRt : R t = t := by
            rw [hR_eq, Nat.div_eq_of_lt ht_lt_p, Nat.mod_eq_of_lt ht_lt_p]
            omega
          simp only [pos, hRt, Int.ofNat_eq_natCast]
          omega
        refine ⟨t, ?_, Or.inr hpos_tN, ?_⟩
        · intro i hi
          change 1 ≤ pos x i ∧ pos x i ≤ (N : ℤ)
          have hi_lt_p : i < p := by omega
          have hRi : R i = i := by
            rw [hR_eq, Nat.div_eq_of_lt hi_lt_p, Nat.mod_eq_of_lt hi_lt_p]
            omega
          simp only [pos, hRi, Int.ofNat_eq_natCast]
          omega
        · change report (decide (pos x t = 0)) (q t) = decide (m ∣ x)
          have hne0 : ¬(pos x t = 0) := by rw [hpos_tN]; omega
          simp only [decide_eq_false hne0, report, Bool.false_eq_true, ↓reduceIte,
            hq_val t, Nat.mod_eq_of_lt ht_lt_p]
          have hsub : N + 1 - t = x := by omega
          rw [hsub]
      · have hx_hi' : x + r ≤ N := not_lt.mp hx_hi
        have hex : ∃ t : ℕ, pos x t ≤ 0 := by
          refine ⟨x * p, ?_⟩
          have hRx : R (x * p) = x * r := by
            rw [hR_eq, Nat.mul_div_cancel _ hp_pos, Nat.mul_mod_left, min_eq_left (Nat.zero_le _),
              Nat.add_zero]
          change (x : ℤ) + 2 * (R (x * p) : ℤ) - ((x * p : ℕ) : ℤ) ≤ 0
          rw [hRx, hp_def]
          push_cast
          nlinarith
        classical
        set t := Nat.find hex
        have hpos_le : pos x t ≤ 0 := Nat.find_spec hex
        have ht_pos : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0] at hpos_le
          have hR0 : R 0 = 0 := rfl
          simp only [pos, hR0, Int.ofNat_eq_natCast] at hpos_le
          omega
        have hpos_lt_stay : ∀ i, i < t → 1 ≤ pos x i ∧ pos x i ≤ (N : ℤ) := by
          intro i hi
          have h1 : 0 < pos x i := by
            have := Nat.find_min hex hi
            omega
          have h2 : pos x i ≤ (N : ℤ) := by
            have hRi := hR_eq i
            have hdiv := Nat.div_add_mod i p
            have hmul : (i / p) * (m + 2 * r) = (i / p) * m + 2 * ((i / p) * r) := by ring
            have hdiv' : (i / p) * (m + 2 * r) + i % p = i := by
              have hmul_comm : p * (i / p) = (i / p) * (m + 2 * r) := by rw [hp_def, mul_comm]
              omega
            have hmin_le : min (i % p) r ≤ r := Nat.min_le_right _ _
            have hmin_le' : min (i % p) r ≤ i % p := Nat.min_le_left _ _
            have hi_le : 2 * R i ≤ i + 2 * r := by
              rw [hRi]; omega
            simp only [pos, Int.ofNat_eq_natCast]
            omega
          exact ⟨by omega, h2⟩
        have hpos_t0 : pos x t = 0 := by
          have hprev := (hpos_lt_stay (t - 1) (by omega)).1
          have hRstep : R t = R (t - 1) + (if right (q (t - 1)) then 1 else 0) := by
            cases ht_eq : t with
            | zero => omega
            | succ n => rfl
          simp only [pos, hRstep, Int.ofNat_eq_natCast] at hprev hpos_le ⊢
          split_ifs at hpos_le ⊢ <;> omega
        refine ⟨t, hpos_lt_stay, Or.inl hpos_t0, ?_⟩
        change report (decide (pos x t = 0)) (q t) = decide (m ∣ x)
        simp only [hpos_t0, decide_true, report, ↓reduceIte, hq_val t]
        have hRt := hR_eq t
        have hxeq : (x : ℤ) = ((t / p : ℕ) : ℤ) * (m : ℤ) +
            (((t % p : ℕ) : ℤ) - 2 * ((min (t % p) r : ℕ) : ℤ)) := by
          simp only [pos, hRt, Int.ofNat_eq_natCast] at hpos_t0
          have hdiv_z : (t : ℤ) = ((t / p : ℕ) : ℤ) * ((m : ℤ) + 2 * (r : ℤ)) + ((t % p : ℕ) : ℤ) := by
            have hd := Nat.div_add_mod t p
            have : t = (t / p) * (m + 2 * r) + t % p := by
              rw [hp_def, mul_comm] at hd; exact hd.symm
            exact_mod_cast this
          rw [hdiv_z] at hpos_t0
          have h1 : (((t / p) * r + min (t % p) r : ℕ) : ℤ) =
              ((t / p : ℕ) : ℤ) * (r : ℤ) + ((min (t % p) r : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
          rw [h1] at hpos_t0
          linarith
        have hiff : ((m : ℤ) ∣ (((t % p : ℕ) : ℤ) - 2 * ((min (t % p) r : ℕ) : ℤ))) ↔ m ∣ x := by
          rw [← Int.natCast_dvd_natCast, hxeq]
          constructor
          · intro h; exact dvd_add (dvd_mul_left _ _) h
          · intro h
            have h1 : (m : ℤ) ∣ ((t / p : ℕ) : ℤ) * (m : ℤ) := dvd_mul_left _ _
            exact (dvd_add_right h1).mp h
        rw [← Nat.cast_min]
        exact decide_eq_decide.mpr hiff
