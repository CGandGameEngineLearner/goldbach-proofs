import Mathlib

theorem Conjectures.Collatz.BasinClockDefect : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); ∀ t x y u v p h : ℕ, 0 < t → 0 < x → 0 < y → fstHit x t u → fstHit y t v → per t p → 0 < p → Tn (h + p) t = Tn h t → (let w := q p (Tn h t); let g := Nat.gcd p w; ∀ b c : ℤ, b * (p : ℤ) + c * (w : ℤ) = (g : ℤ) → ((∃ k : ℕ, Tn k x = Tn k y ∧ q k x = q k y) ↔ ((w : ℤ) * (u : ℤ) - (p : ℤ) * (q u x : ℤ) = (w : ℤ) * (v : ℤ) - (p : ℤ) * (q v y : ℤ) ∧ (b * (u : ℤ) + c * (q u x : ℤ)) % (g : ℤ) = (b * (v : ℤ) + c * (q v y : ℤ)) % (g : ℤ)))))) := by
  classical
  intro T Tn cnt q fstHit ret per t x y u v p h _ht _hx _hy hu hv hper hp hcyc w g b c hbez
  have hTn_succ : ∀ k z, Tn (k + 1) z = T (Tn k z) := fun _ _ => rfl
  have hTn_add : ∀ a b z, Tn (a + b) z = Tn b (Tn a z) := by
    intro a b z
    induction b with
    | zero => rfl
    | succ b ih => rw [← Nat.add_assoc, hTn_succ, ih, hTn_succ]
  have hq_succ : ∀ k z, q (k + 1) z = q k z + Tn k z % 2 := by
    intro k z
    simp [q, Finset.sum_range_succ]
  have hq_add : ∀ a b z, q (a + b) z = q a z + q b (Tn a z) := by
    intro a b z
    induction b with
    | zero => simp [q]
    | succ b ih =>
      rw [← Nat.add_assoc, hq_succ, ih, hTn_add, hq_succ, Nat.add_assoc]
  have hTn_add_p : ∀ a, h ≤ a → Tn (a + p) t = Tn a t := by
    intro a ha
    have : a + p = h + p + (a - h) := by omega
    have ha' : a = h + (a - h) := by omega
    rw [this, hTn_add, hcyc, ← hTn_add, ← ha']
  have hTn_add_mul : ∀ m a, h ≤ a → Tn (a + m * p) t = Tn a t := by
    intro m a ha
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hTn_add_p _ (by omega), ih]
  have hq_p_step : ∀ a, h ≤ a → q p (Tn (a + 1) t) = q p (Tn a t) := by
    intro a ha
    have h1 := hq_add 1 p (Tn a t)
    have h2 := hq_add p 1 (Tn a t)
    rw [Nat.add_comm 1 p] at h1
    rw [← hTn_add] at h1 h2
    have heq : q 1 (Tn (a + p) t) = q 1 (Tn a t) := by rw [hTn_add_p a ha]
    have hadd : q 1 (Tn a t) + q p (Tn (a + 1) t) = q p (Tn a t) + q 1 (Tn (a + p) t) := by
      omega
    omega
  have hq_p_eq : ∀ a, h ≤ a → q p (Tn a t) = w := by
    intro a ha
    have haux : ∀ d, q p (Tn (h + d) t) = q p (Tn h t) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, hq_p_step (h + d) (by omega), ih]
    have ha' : a = h + (a - h) := by omega
    rw [ha', haux (a - h)]
  have hq_add_mul : ∀ m a, h ≤ a → q (a + m * p) t = q a t + m * w := by
    intro m a ha
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hq_add, ih, hTn_add_mul m a ha, hq_p_eq a ha,
        Nat.succ_mul]
      omega
  have hmin : ∀ d, d < p → ¬ ret t d := by
    rcases hper with ⟨hp0, _⟩ | ⟨_, hmin⟩
    · omega
    · exact hmin
  have hdiff_dvd : ∀ a₁ a₂, h ≤ a₁ → h ≤ a₂ → Tn a₁ t = Tn a₂ t →
      ∃ m : ℤ, (a₁ : ℤ) - (a₂ : ℤ) = m * (p : ℤ) := by
    intro a₁ a₂ ha₁ ha₂ hEq
    set r₁ := (a₁ - h) % p
    set r₂ := (a₂ - h) % p
    set q₁ := (a₁ - h) / p
    set q₂ := (a₂ - h) / p
    have hd₁ : a₁ = (h + r₁) + q₁ * p := by
      have := Nat.div_add_mod (a₁ - h) p
      rw [Nat.mul_comm] at this
      dsimp only [r₁, q₁]; omega
    have hd₂ : a₂ = (h + r₂) + q₂ * p := by
      have := Nat.div_add_mod (a₂ - h) p
      rw [Nat.mul_comm] at this
      dsimp only [r₂, q₂]; omega
    have hr₁ : r₁ < p := Nat.mod_lt _ hp
    have hr₂ : r₂ < p := Nat.mod_lt _ hp
    have hT₁ : Tn a₁ t = Tn (h + r₁) t := by
      rw [hd₁, hTn_add_mul q₁ (h + r₁) (by omega)]
    have hT₂ : Tn a₂ t = Tn (h + r₂) t := by
      rw [hd₂, hTn_add_mul q₂ (h + r₂) (by omega)]
    have hr : Tn (h + r₁) t = Tn (h + r₂) t := by rw [← hT₁, ← hT₂, hEq]
    have hreq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hmin (r₂ - r₁) (by omega)
        refine ⟨by omega, h + r₁, ?_⟩
        have : h + r₁ + (r₂ - r₁) = h + r₂ := by omega
        rw [this, hr]
      · apply hmin (r₁ - r₂) (by omega)
        refine ⟨by omega, h + r₂, ?_⟩
        have : h + r₂ + (r₁ - r₂) = h + r₁ := by omega
        rw [this, hr]
    refine ⟨(q₁ : ℤ) - (q₂ : ℤ), ?_⟩
    have : (a₁ : ℤ) - (a₂ : ℤ) = ((q₁ : ℤ) - (q₂ : ℤ)) * (p : ℤ) := by
      have h1 : (a₁ : ℤ) = (h : ℤ) + (r₁ : ℤ) + (q₁ : ℤ) * (p : ℤ) := by exact_mod_cast hd₁
      have h2 : (a₂ : ℤ) = (h : ℤ) + (r₂ : ℤ) + (q₂ : ℤ) * (p : ℤ) := by exact_mod_cast hd₂
      rw [hreq] at h1
      linarith
    exact this
  have hq_diff : ∀ a₁ a₂ (m : ℤ), h ≤ a₁ → h ≤ a₂ → (a₁ : ℤ) - (a₂ : ℤ) = m * (p : ℤ) →
      (q a₁ t : ℤ) - (q a₂ t : ℤ) = m * (w : ℤ) := by
    intro a₁ a₂ m ha₁ ha₂ hm
    by_cases hpos : 0 ≤ m
    · set n := m.toNat
      have hmn : (n : ℤ) = m := Int.toNat_of_nonneg hpos
      have ha : a₁ = a₂ + n * p := by
        have : (a₁ : ℤ) = (a₂ : ℤ) + (n : ℤ) * (p : ℤ) := by rw [hmn]; linarith
        exact_mod_cast this
      have hq' := hq_add_mul n a₂ ha₂
      rw [← ha] at hq'
      have hqZ : (q a₁ t : ℤ) = (q a₂ t : ℤ) + (n : ℤ) * (w : ℤ) := by exact_mod_cast hq'
      rw [hmn] at hqZ
      linarith
    · set n := (-m).toNat
      have hmn : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hb : a₂ = a₁ + n * p := by
        have : (a₂ : ℤ) = (a₁ : ℤ) + (n : ℤ) * (p : ℤ) := by rw [hmn]; linarith
        exact_mod_cast this
      have hq' := hq_add_mul n a₁ ha₁
      rw [← hb] at hq'
      have hqZ : (q a₂ t : ℤ) = (q a₁ t : ℤ) + (n : ℤ) * (w : ℤ) := by exact_mod_cast hq'
      rw [hmn] at hqZ
      linarith
  constructor
  · rintro ⟨k, hTk, hqk⟩
    set M := u + v + h
    set K := k + M
    have hTK : Tn K x = Tn K y := by
      show Tn (k + M) x = Tn (k + M) y
      rw [hTn_add, hTk, ← hTn_add]
    have hqK : q K x = q K y := by
      show q (k + M) x = q (k + M) y
      rw [hq_add, hqk, hTk, ← hq_add]
    set a₁ := K - u
    set a₂ := K - v
    have hKu : K = u + a₁ := by omega
    have hKv : K = v + a₂ := by omega
    have hTa : Tn a₁ t = Tn a₂ t := by
      calc Tn a₁ t = Tn a₁ (Tn u x) := by rw [hu.1]
        _ = Tn (u + a₁) x := by rw [← hTn_add]
        _ = Tn K x := by rw [← hKu]
        _ = Tn K y := hTK
        _ = Tn (v + a₂) y := by rw [← hKv]
        _ = Tn a₂ (Tn v y) := by rw [hTn_add]
        _ = Tn a₂ t := by rw [hv.1]
    obtain ⟨m, hm⟩ := hdiff_dvd a₁ a₂ (by omega) (by omega) hTa
    have hqm := hq_diff a₁ a₂ m (by omega) (by omega) hm
    have hv_sub : (v : ℤ) - (u : ℤ) = m * (p : ℤ) := by
      have : (a₁ : ℤ) - (a₂ : ℤ) = (v : ℤ) - (u : ℤ) := by omega
      linarith
    have hq_sub : (q v y : ℤ) - (q u x : ℤ) = m * (w : ℤ) := by
      have h1 : q u x + q a₁ t = q K x := by rw [← hu.1, ← hq_add, ← hKu]
      have h2 : q v y + q a₂ t = q K y := by rw [← hv.1, ← hq_add, ← hKv]
      have h12 : (q u x : ℤ) + (q a₁ t : ℤ) = (q v y : ℤ) + (q a₂ t : ℤ) := by
        exact_mod_cast (h1.trans (hqK.trans h2.symm))
      linarith
    constructor
    · linear_combination -(w : ℤ) * hv_sub + (p : ℤ) * hq_sub
    · refine (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ?_
      have hsub : (b * (u : ℤ) + c * (q u x : ℤ)) - (b * (v : ℤ) + c * (q v y : ℤ)) =
          (-m) * (g : ℤ) := by
        linear_combination -b * hv_sub - c * hq_sub + (-m) * hbez
      rw [hsub]
      exact Int.mul_emod_left (-m) (g : ℤ)
  · rintro ⟨h1, h2⟩
    set du : ℤ := (v : ℤ) - (u : ℤ)
    set dq : ℤ := (q v y : ℤ) - (q u x : ℤ)
    have hwdu : (w : ℤ) * du = (p : ℤ) * dq := by
      dsimp only [du, dq]; linarith
    have hdvd : (g : ℤ) ∣ b * du + c * dq := by
      have hzero : ((b * (v : ℤ) + c * (q v y : ℤ)) - (b * (u : ℤ) + c * (q u x : ℤ))) % (g : ℤ) = 0 :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2.symm
      have heq : (b * (v : ℤ) + c * (q v y : ℤ)) - (b * (u : ℤ) + c * (q u x : ℤ)) = b * du + c * dq := by
        dsimp only [du, dq]; ring
      rw [heq] at hzero
      exact Int.dvd_of_emod_eq_zero hzero
    obtain ⟨m, hm⟩ := hdvd
    have hg_pos : (0 : ℤ) < (g : ℤ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left w hp
    have hdu_eq : du = m * (p : ℤ) := by
      have hmul : (g : ℤ) * du = (g : ℤ) * (m * (p : ℤ)) := by
        calc (g : ℤ) * du = (b * (p : ℤ) + c * (w : ℤ)) * du := by rw [hbez]
          _ = b * (p : ℤ) * du + c * ((w : ℤ) * du) := by ring
          _ = b * (p : ℤ) * du + c * ((p : ℤ) * dq) := by rw [hwdu]
          _ = (p : ℤ) * (b * du + c * dq) := by ring
          _ = (p : ℤ) * ((g : ℤ) * m) := by rw [hm]
          _ = (g : ℤ) * (m * (p : ℤ)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
    have hdq_eq : dq = m * (w : ℤ) := by
      have hmul : (g : ℤ) * dq = (g : ℤ) * (m * (w : ℤ)) := by
        calc (g : ℤ) * dq = (b * (p : ℤ) + c * (w : ℤ)) * dq := by rw [hbez]
          _ = b * ((p : ℤ) * dq) + c * (w : ℤ) * dq := by ring
          _ = b * ((w : ℤ) * du) + c * (w : ℤ) * dq := by rw [← hwdu]
          _ = (w : ℤ) * (b * du + c * dq) := by ring
          _ = (w : ℤ) * ((g : ℤ) * m) := by rw [hm]
          _ = (g : ℤ) * (m * (w : ℤ)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
    set K := u + v + h
    set a₁ := K - u
    set a₂ := K - v
    have hKu : K = u + a₁ := by omega
    have hKv : K = v + a₂ := by omega
    have ha_sub : (a₁ : ℤ) - (a₂ : ℤ) = m * (p : ℤ) := by
      have : (a₁ : ℤ) - (a₂ : ℤ) = du := by dsimp only [du]; omega
      linarith
    have hTa : Tn a₁ t = Tn a₂ t := by
      by_cases hpos : 0 ≤ m
      · set n := m.toNat
        have hmn : (n : ℤ) = m := Int.toNat_of_nonneg hpos
        have ha : a₁ = a₂ + n * p := by
          have : (a₁ : ℤ) = (a₂ : ℤ) + (n : ℤ) * (p : ℤ) := by rw [hmn]; linarith
          exact_mod_cast this
        rw [ha, hTn_add_mul n a₂ (by omega)]
      · set n := (-m).toNat
        have hmn : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have hb : a₂ = a₁ + n * p := by
          have : (a₂ : ℤ) = (a₁ : ℤ) + (n : ℤ) * (p : ℤ) := by rw [hmn]; linarith
          exact_mod_cast this
        rw [hb, hTn_add_mul n a₁ (by omega)]
    have hqm := hq_diff a₁ a₂ m (by omega) (by omega) ha_sub
    refine ⟨K, ?_, ?_⟩
    · calc Tn K x = Tn (u + a₁) x := by rw [← hKu]
        _ = Tn a₁ (Tn u x) := by rw [hTn_add]
        _ = Tn a₁ t := by rw [hu.1]
        _ = Tn a₂ t := hTa
        _ = Tn a₂ (Tn v y) := by rw [hv.1]
        _ = Tn (v + a₂) y := by rw [← hTn_add]
        _ = Tn K y := by rw [← hKv]
    · have h1q : q K x = q u x + q a₁ t := by rw [hKu, hq_add, hu.1]
      have h2q : q K y = q v y + q a₂ t := by rw [hKv, hq_add, hv.1]
      have hZ : (q K x : ℤ) = (q K y : ℤ) := by
        have h1Z : (q K x : ℤ) = (q u x : ℤ) + (q a₁ t : ℤ) := by exact_mod_cast h1q
        have h2Z : (q K y : ℤ) = (q v y : ℤ) + (q a₂ t : ℤ) := by exact_mod_cast h2q
        dsimp only [dq] at hdq_eq
        linarith
      exact_mod_cast hZ
