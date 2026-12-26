import Mathlib

lemma pw_bound (n : ℕ) (hn : 9 ≤ n) : 13 * 3^n ≤ 4^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ, pow_succ]; omega

lemma pw_mono (a j n : ℕ) (haj : a ≤ j) (hjn : j ≤ n) : 3^j * 4^(n-j) ≤ 3^a * 4^(n-a) := by
  have h1 : 3^j = 3^a * 3^(j-a) := by rw [← pow_add]; congr 1; omega
  have h2 : 4^(n-a) = 4^(j-a) * 4^(n-j) := by rw [← pow_add]; congr 1; omega
  have h3 : 3^(j-a) ≤ 4^(j-a) := Nat.pow_le_pow_left (by norm_num) _
  rw [h1, h2]
  calc 3^a * 3^(j-a) * 4^(n-j) = 3^a * (3^(j-a) * 4^(n-j)) := by ring
    _ ≤ 3^a * (4^(j-a) * 4^(n-j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = 3^a * (4^(j-a) * 4^(n-j)) := rfl

lemma pw_pairs (f : ℕ → ℕ) : ∀ m, ∑ i ∈ Finset.range (2*m), f i = ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma pw_geo : ∀ n, (∑ j ∈ Finset.range n, 3^j * 4^(n-1-j)) + 3^n = 4^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : ∑ j ∈ Finset.range n, 3^j * 4^(n+1-1-j) = 4 * ∑ j ∈ Finset.range n, 3^j * 4^(n-1-j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show n+1-1-j = (n-1-j) + 1 by omega, pow_succ]; ring
    rw [this, show n+1-1-n = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]
    omega

lemma pw_lt4min (Q a b : ℕ) : Q < 4 * min a b ↔ Q < 4*a ∧ Q < 4*b := by
  rw [Nat.min_def]; split_ifs <;> omega

theorem Conjectures.Collatz.BridgePhaseWindow : (by
  classical
  exact (∀ n : ℕ, 9 ≤ n → let Q := 2 * 4 ^ n - 3 ^ n; let s : ℕ → ℕ := fun i => if i < 2 * n ∧ i % 2 = 0 then 1 else 0; ∃ u : ℕ → ℕ, u (2 * n + 1) = u 0 ∧ (∀ i ≤ 2 * n, 0 < u i ∧ u i % Q ≠ 0 ∧ 2 * u (i + 1) = 3 ^ s i * u i + s i * Q) ∧ let d : ℕ → ℕ := fun i => min (u i % Q) (Q - u i % Q); ((Finset.range (2 * n + 1)).filter (fun i => Q < 4 * d i)).card = 6 ∧ (∑ i ∈ Finset.range (2 * n + 1), d i) ≤ 6 * Q ∧ (∀ i b : ℕ, 8 ≤ i → i + b ≤ 2 * n → let z := 1 + i % 2; u i % (2 ^ b) = (Q * z) % (2 ^ b) ∧ 4 * Nat.dist (u i) (Q * z) < Q))) := by
  intro n hn Q s
  have hP := pw_bound n hn
  have hQ : Q = 2 * 4^n - 3^n := rfl
  have hP0 : 0 < 3^n := by positivity
  set F := 4^(n-4) with hFdef
  have hF : ∀ t, t ≤ 4 → 4^(n-t) = 4^(4-t) * F := by
    intro t ht; rw [hFdef, ← pow_add]; congr 1; omega
  have h4n : 4^n = 256 * F := by have := hF 0 (by omega); simpa using this
  set w : ℕ → ℕ := fun i => if i % 2 = 0 then 3^(i/2) * 4^(n - i/2) else 6 * (3^(i/2) * 4^(n - i/2 - 1)) with hw
  have hwe : ∀ j, w (2*j) = 3^j * 4^(n-j) := by
    intro j
    show (if (2*j) % 2 = 0 then 3^((2*j)/2) * 4^(n - (2*j)/2) else 6 * (3^((2*j)/2) * 4^(n - (2*j)/2 - 1))) = _
    rw [if_pos (by omega), show (2*j)/2 = j by omega]
  have hwo : ∀ j, w (2*j+1) = 6 * (3^j * 4^(n-1-j)) := by
    intro j
    show (if (2*j+1) % 2 = 0 then 3^((2*j+1)/2) * 4^(n - (2*j+1)/2) else 6 * (3^((2*j+1)/2) * 4^(n - (2*j+1)/2 - 1))) = _
    rw [if_neg (by omega), show (2*j+1)/2 = j by omega, show n - j - 1 = n - 1 - j by omega]
  -- bounds on w
  have hwb : ∀ i, i ≤ 2*n → 0 < w i ∧ w i < Q := by
    intro i hi
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
    · subst hj
      rw [hwe]
      have := pw_mono 0 j n (by omega) (by omega)
      simp only [pow_zero, one_mul, Nat.sub_zero] at this
      exact ⟨by positivity, by omega⟩
    · subst hj
      rw [hwo]
      have := pw_mono 0 j (n-1) (by omega) (by omega)
      simp only [pow_zero, one_mul, Nat.sub_zero] at this
      have h4 : 4^n = 4 * 4^(n-1) := by rw [← pow_succ']; congr 1; omega
      exact ⟨by positivity, by omega⟩
  -- big indices
  have hwbig : ∀ i, 8 ≤ i → i ≤ 2*n → 4 * w i < Q := by
    intro i hi8 hi
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
    · subst hj
      rw [hwe]
      have := pw_mono 4 j n (by omega) (by omega)
      rw [← hFdef] at this
      omega
    · subst hj
      rw [hwo]
      have := pw_mono 4 j (n-1) (by omega) (by omega)
      have h5 : F = 4 * 4^(n-1-4) := by rw [hFdef, ← pow_succ']; congr 1; omega
      omega
  set u : ℕ → ℕ := fun i => if 2*n < i then 4^n - 3^n else (1 + i % 2) * Q - w i with hu
  have huv : ∀ i, i ≤ 2*n → u i + w i = (1 + i % 2) * Q := by
    intro i hi
    have hb := hwb i hi
    show (if 2*n < i then 4^n - 3^n else (1 + i % 2) * Q - w i) + w i = _
    rw [if_neg (by omega)]
    have : Q ≤ (1 + i % 2) * Q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmod : ∀ i, i ≤ 2*n → u i % Q = Q - w i := by
    intro i hi
    have hb := hwb i hi
    have h := huv i hi
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [h2] at h
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h2] at h
      have : u i = (Q - w i) + Q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨u, ?_, ?_, ?_⟩
  · show (if 2*n < 2*n+1 then 4^n - 3^n else _) = (if 2*n < 0 then 4^n - 3^n else (1 + 0 % 2) * Q - w 0)
    rw [if_pos (by omega), if_neg (by omega)]
    have := hwe 0
    simp only [Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero] at this
    rw [this]; omega
  · intro i hi
    have hb := hwb i hi
    refine ⟨?_, ?_, ?_⟩
    · have := huv i hi
      have : Q ≤ (1 + i % 2) * Q := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [hmod i hi]; omega
    · obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
      · rcases Nat.lt_or_ge i (2*n) with hlt | hge
        · -- s i = 1
          have hs : s i = 1 := by
            show (if i < 2 * n ∧ i % 2 = 0 then 1 else 0) = 1
            rw [if_pos ⟨hlt, by omega⟩]
          rw [hs]
          subst hj
          have e1 := huv (2*j) hi
          have e2 := huv (2*j+1) (by omega)
          rw [hwe] at e1
          rw [hwo] at e2
          have h4 : 4^(n-j) = 4 * 4^(n-1-j) := by rw [← pow_succ']; congr 1; omega
          rw [h4] at e1
          have m1 : (2*j) % 2 = 0 := by omega
          have m2 : (2*j+1) % 2 = 1 := by omega
          rw [m1] at e1; rw [m2] at e2
          have e1' : u (2*j) + 4*(3^j * 4^(n-1-j)) = Q := by linarith
          have e2' : u (2*j+1) + 6*(3^j * 4^(n-1-j)) = 2*Q := by linarith
          clear e1 e2
          generalize 3^j * 4^(n-1-j) = A at e1' e2'
          simp only [pow_one, one_mul]
          omega
        · have hi2 : i = 2*n := by omega
          have hs : s i = 0 := by
            show (if i < 2 * n ∧ i % 2 = 0 then 1 else 0) = 0
            rw [if_neg (by omega)]
          rw [hs, hi2]
          have e1 := huv (2*n) (le_refl _)
          rw [hwe, Nat.sub_self, pow_zero, mul_one, show (2*n) % 2 = 0 by omega] at e1
          show 2 * (if 2*n < 2*n+1 then 4^n - 3^n else _) = _
          rw [if_pos (by omega)]
          simp only [pow_zero, one_mul, zero_mul, add_zero]
          omega
      · have hs : s i = 0 := by
          show (if i < 2 * n ∧ i % 2 = 0 then 1 else 0) = 0
          rw [if_neg (by omega)]
        rw [hs]
        subst hj
        have e1 := huv (2*j+1) hi
        have e2 := huv (2*(j+1)) (by omega)
        rw [hwo] at e1
        rw [hwe] at e2
        have h3 : 3^(j+1) * 4^(n-(j+1)) = 3 * (3^j * 4^(n-1-j)) := by
          rw [pow_succ, show n-(j+1) = n-1-j by omega]; ring
        rw [h3] at e2
        have m1 : (2*j+1) % 2 = 1 := by omega
        have m2 : (2*(j+1)) % 2 = 0 := by omega
        rw [m1] at e1; rw [m2] at e2
        rw [show 2*j+1+1 = 2*(j+1) by ring]
        have e1' : u (2*j+1) + 6*(3^j * 4^(n-1-j)) = 2*Q := by linarith
        have e2' : u (2*(j+1)) + 3*(3^j * 4^(n-1-j)) = Q := by linarith
        clear e1 e2
        generalize 3^j * 4^(n-1-j) = A at e1' e2'
        simp only [pow_zero, one_mul, zero_mul, add_zero]
        omega
  · intro d
    have hd : ∀ i, i ≤ 2*n → d i = min (Q - w i) (w i) := by
      intro i hi
      have hb := hwb i hi
      show min (u i % Q) (Q - u i % Q) = _
      rw [hmod i hi, show Q - (Q - w i) = w i by omega]
    refine ⟨?_, ?_, ?_⟩
    · -- count
      have w0 : w 0 = 256 * F := by
        have h := hwe 0; rw [show n - 0 = n - 0 by rfl, hF 0 (by omega)] at h; norm_num at h; omega
      have w1 : w 1 = 384 * F := by
        have h := hwo 0; rw [show n-1-0 = n-1 by omega, hF 1 (by omega)] at h; norm_num at h; omega
      have w2 : w 2 = 192 * F := by
        have h := hwe 1; rw [hF 1 (by omega)] at h; norm_num at h; omega
      have w3 : w 3 = 288 * F := by
        have h := hwo 1; rw [show n-1-1 = n-2 by omega, hF 2 (by omega)] at h; norm_num at h; omega
      have w4 : w 4 = 144 * F := by
        have h := hwe 2; rw [hF 2 (by omega)] at h; norm_num at h; omega
      have w5 : w 5 = 216 * F := by
        have h := hwo 2; rw [show n-1-2 = n-3 by omega, hF 3 (by omega)] at h; norm_num at h; omega
      have w6 : w 6 = 108 * F := by
        have h := hwe 3; rw [hF 3 (by omega)] at h; norm_num at h; omega
      have w7 : w 7 = 162 * F := by
        have h := hwo 3; rw [show n-1-3 = n-4 by omega, hF 4 (by omega)] at h; norm_num at h; omega
      have hQv : Q + 3^n = 512 * F := by omega
      clear_value d u w F Q
      have key : ∀ i ∈ Finset.range (2*n+1), (Q < 4 * d i ↔ i ∈ ({0,2,3,4,5,7} : Finset ℕ)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hb := hwb i (by omega)
        rw [hd i (by omega), pw_lt4min]
        have hsplit : (Q - w i) + w i = Q := Nat.sub_add_cancel hb.2.le
        generalize Q - w i = a at hsplit ⊢
        by_cases h8 : 8 ≤ i
        · have := hwbig i h8 (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · interval_cases i <;> first
            | exact ⟨fun _ => by decide, fun _ => by omega⟩
            | exact ⟨fun h => absurd h (by omega), fun h => absurd h (by decide)⟩
      rw [Finset.filter_congr key, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (by intro i; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]; omega)]
      rfl
    · -- sum
      have hle : ∑ i ∈ Finset.range (2*n+1), d i ≤ ∑ i ∈ Finset.range (2*n+1), w i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [hd i (by omega)]; exact min_le_right _ _
      have hsum : ∑ i ∈ Finset.range (2*n+1), w i = 10 * (∑ j ∈ Finset.range n, 3^j * 4^(n-1-j)) + 3^n := by
        rw [Finset.sum_range_succ, pw_pairs, Finset.mul_sum, hwe, Nat.sub_self, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hwe, hwo, show 4^(n-j) = 4 * 4^(n-1-j) by rw [← pow_succ']; congr 1; omega]
        ring
      have hg := pw_geo n
      omega
    · intro i b hi8 hib
      have hi : i ≤ 2*n := by omega
      have hb := hwb i hi
      have hbig := hwbig i hi8 hi
      have e := huv i hi
      intro z
      have hz : Q * z = (1 + i % 2) * Q := by show Q * (1 + i % 2) = _; ring
      have hdvd : 2^b ∣ w i := by
        obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
        · subst hj
          rw [hwe]
          apply Dvd.dvd.mul_left
          rw [show (4:ℕ)^(n-j) = 2^(2*(n-j)) by rw [pow_mul]; norm_num]
          exact pow_dvd_pow 2 (by omega)
        · subst hj
          rw [hwo, show 6 * (3^j * 4^(n-1-j)) = 3^(j+1) * 2^(2*(n-1-j)+1) by
            rw [pow_succ, pow_succ, pow_mul]; norm_num; ring]
          apply Dvd.dvd.mul_left
          exact pow_dvd_pow 2 (by omega)
      constructor
      · rw [hz, ← e]
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, Nat.add_mul_mod_self_left]
      · rw [hz, Nat.dist]
        omega
