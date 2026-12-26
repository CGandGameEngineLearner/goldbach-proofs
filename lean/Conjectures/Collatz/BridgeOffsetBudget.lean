import Mathlib

lemma obud_L1 (g : ℕ → ℕ) (hg : ∀ t, g (t+1) = if g t % 2 = 0 then g t / 2 else (3 * g t + 1) / 2)
    (h N : ℕ) (hh : 0 < h) (hge : ∀ t < N, h ≤ g t) (hx : g 0 < 2 * h)
    (ho : ∀ t < N, (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) ≤ h) :
    ∀ t ≤ N, ∃ c, 2 ^ t * g t = 3 ^ (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) * g 0 + c ∧
      c ≤ (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) *
        3 ^ (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨c, hc, hcb⟩ := ih (by omega)
    have hgt := hge t (by omega)
    have hot := ho t (by omega)
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) = o at hc hcb hot ⊢
    rcases Nat.mod_two_eq_zero_or_one (g t) with he | hodd
    · have h1 : g (t+1) = g t / 2 := by rw [hg]; simp [he]
      have h2 : 2 * g (t+1) = g t := by rw [h1]; omega
      refine ⟨c, ?_, ?_⟩
      · rw [if_neg (by omega), add_zero, pow_succ]
        calc 2 ^ t * 2 * g (t+1) = 2 ^ t * (2 * g (t+1)) := by ring
          _ = _ := by rw [h2, hc]
      · rw [if_neg (by omega), add_zero]; exact hcb
    · have h1 : g (t+1) = (3 * g t + 1) / 2 := by rw [hg]; simp [hodd]
      have h2 : 2 * g (t+1) = 3 * g t + 1 := by rw [h1]; omega
      refine ⟨3 * c + 2 ^ t, ?_, ?_⟩
      · rw [if_pos hodd, pow_succ, pow_succ]
        calc 2 ^ t * 2 * g (t+1) = 2 ^ t * (2 * g (t+1)) := by ring
          _ = 3 * (2 ^ t * g t) + 2 ^ t := by rw [h2]; ring
          _ = _ := by rw [hc]; ring
      · rw [if_pos hodd, pow_succ]
        have key0 := Nat.mul_le_mul_left (2 ^ t) hgt
        rw [hc] at key0
        have a1 : h * c ≤ h * (o * 3 ^ o) := Nat.mul_le_mul_left h hcb
        have a2 : 3 ^ o * g 0 ≤ 3 ^ o * (2 * h) := Nat.mul_le_mul_left _ hx.le
        have a3 : o * 3 ^ o ≤ h * 3 ^ o := Nat.mul_le_mul_right _ hot
        have : h * (3 * c + 2 ^ t) ≤ h * ((o + 1) * (3 ^ o * 3)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hh

lemma obud_L2 (g : ℕ → ℕ) (hg : ∀ t, g (t+1) = if g t % 2 = 0 then g t / 2 else (3 * g t + 1) / 2)
    (h N : ℕ) (hh : 0 < h) (hge : ∀ t < N, h ≤ g t)
    (ho : ∀ t < N, g t % 2 = 1 →
      9 * g 0 + 6 * (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) ≤ 18 * h) :
    ∀ t ≤ N, ∃ c, 2 ^ t * g t = 3 ^ (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) * g 0 + c ∧
      3 * c ≤ 2 * (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) *
        3 ^ (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨c, hc, hcb⟩ := ih (by omega)
    have hgt := hge t (by omega)
    have hot := ho t (by omega)
    rw [Finset.sum_range_succ]
    generalize (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0) = o at hc hcb hot ⊢
    rcases Nat.mod_two_eq_zero_or_one (g t) with he | hodd
    · have h1 : g (t+1) = g t / 2 := by rw [hg]; simp [he]
      have h2 : 2 * g (t+1) = g t := by rw [h1]; omega
      refine ⟨c, ?_, ?_⟩
      · rw [if_neg (by omega), add_zero, pow_succ]
        calc 2 ^ t * 2 * g (t+1) = 2 ^ t * (2 * g (t+1)) := by ring
          _ = _ := by rw [h2, hc]
      · rw [if_neg (by omega), add_zero]; exact hcb
    · have h1 : g (t+1) = (3 * g t + 1) / 2 := by rw [hg]; simp [hodd]
      have h2 : 2 * g (t+1) = 3 * g t + 1 := by rw [h1]; omega
      have hot' := hot hodd
      refine ⟨3 * c + 2 ^ t, ?_, ?_⟩
      · rw [if_pos hodd, pow_succ, pow_succ]
        calc 2 ^ t * 2 * g (t+1) = 2 ^ t * (2 * g (t+1)) := by ring
          _ = 3 * (2 ^ t * g t) + 2 ^ t := by rw [h2]; ring
          _ = _ := by rw [hc]; ring
      · rw [if_pos hodd, pow_succ]
        have key0 := Nat.mul_le_mul_left (2 ^ t) hgt
        rw [hc] at key0
        have a1 : h * (3 * c) ≤ h * (2 * o * 3 ^ o) := Nat.mul_le_mul_left h hcb
        have a2 : 3 ^ o * (9 * g 0 + 6 * o) ≤ 3 ^ o * (18 * h) := Nat.mul_le_mul_left _ hot'
        have : h * (3 * (3 * c + 2 ^ t)) ≤ h * (2 * (o + 1) * (3 ^ o * 3)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hh

theorem Conjectures.Collatz.BridgeOffsetBudget : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → let k := (O x n).card; h ≤ (k + 2 * D h x) * 3 ^ k ∧ (3 ^ k < 2 ^ (n+1) → 3 * ((3 * h + 1) / 2) < 3 * x + 2 * k))) := by
  intro T X Arc O D h x n h3 h4 hA k
  obtain ⟨hxl, hxu, hxo, hn, hXn, hlt⟩ := hA
  have hk : k = ∑ i ∈ Finset.range (n+1), if X i x % 2 = 1 then 1 else 0 := Finset.card_filter _ _
  have hV : X (n+1) x = (3 * h + 1) / 2 := by
    show T (X n x) = _
    rw [hXn]
    show (if h % 2 = 0 then h / 2 else (3 * h + 1) / 2) = _
    rw [if_neg (by omega)]
  have hoddn : X n x % 2 = 1 := by rw [hXn]; omega
  have hon : (∑ i ∈ Finset.range (n+1), if X i x % 2 = 1 then 1 else 0)
      = (∑ i ∈ Finset.range n, if X i x % 2 = 1 then 1 else 0) + 1 := by
    rw [Finset.sum_range_succ, if_pos hoddn]
  have mono : ∀ t ≤ n, (∑ i ∈ Finset.range t, if X i x % 2 = 1 then 1 else 0)
      ≤ (∑ i ∈ Finset.range n, if X i x % 2 = 1 then 1 else 0) := fun t ht =>
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  have hge : ∀ t < n + 1, h ≤ (fun t => X t x) t := by
    intro t ht
    rcases Nat.lt_or_ge t n with h1 | h1
    · exact (hlt t h1).le
    · have : t = n := by omega
      subst this; show h ≤ X t x; rw [hXn]
  have hDdef : D h x = Nat.dist ((3 * h + 1) / 2) x := rfl
  obtain ⟨V, hVdef⟩ : ∃ V, V = (3 * h + 1) / 2 := ⟨_, rfl⟩
  rw [← hVdef] at hV hDdef ⊢
  have h2V : 2 * V = 3 * h + 1 := by omega
  have hD1 : x ≤ V + D h x := by rw [hDdef]; unfold Nat.dist; omega
  have hD2 : V ≤ x + D h x := by rw [hDdef]; unfold Nat.dist; omega
  generalize D h x = E at hD1 hD2 ⊢
  have hP2 : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hQ2 : 2 ^ (n+1) % 2 = 0 := by rw [pow_succ, Nat.mul_mod_left]
  have hPpos : 0 < 3 ^ k := by positivity
  constructor
  · by_cases hkh : k ≤ h
    · obtain ⟨c, hc, hcb⟩ := obud_L1 (fun t => X t x) (fun t => rfl) h (n+1) (by omega) hge
        (show x < 2 * h from hxu)
        (fun t ht => le_trans (le_trans (mono t (by omega)) (by omega)) (hk ▸ hkh)) (n+1) le_rfl
      have hc' : 2 ^ (n+1) * V = 3 ^ k * x + c := by rw [← hV, hk]; exact hc
      have hcb' : c ≤ k * 3 ^ k := by rw [hk]; exact hcb
      rcases Nat.lt_or_ge (3 ^ k) (2 ^ (n+1)) with hlt' | hge'
      · have m1 : (3 ^ k + 1) * V ≤ 2 ^ (n+1) * V := Nat.mul_le_mul_right V hlt'
        have m2 : 3 ^ k * x ≤ 3 ^ k * (V + E) := Nat.mul_le_mul_left _ hD1
        nlinarith
      · have hlt'' : 2 ^ (n+1) + 1 ≤ 3 ^ k := by omega
        have m1 : (2 ^ (n+1) + 1) * V ≤ 3 ^ k * V := Nat.mul_le_mul_right V hlt''
        have m2 : 3 ^ k * V ≤ 3 ^ k * (x + E) := Nat.mul_le_mul_left _ hD2
        nlinarith
    · push_neg at hkh
      have : k ≤ (k + 2 * E) * 3 ^ k := by nlinarith
      omega
  · intro hQ
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc, hcb⟩ := obud_L2 (fun t => X t x) (fun t => rfl) h (n+1) (by omega) hge
      (fun t ht _ => by
        have := mono t (by omega)
        show 9 * x + 6 * _ ≤ 18 * h
        omega) (n+1) le_rfl
    have hc' : 2 ^ (n+1) * V = 3 ^ k * x + c := by rw [← hV, hk]; exact hc
    have hcb' : 3 * c ≤ 2 * k * 3 ^ k := by rw [hk]; exact hcb
    have m1 : (3 ^ k + 1) * V ≤ 2 ^ (n+1) * V := Nat.mul_le_mul_right V hQ
    have m2 : 3 ^ k * (3 * x + 2 * k) ≤ 3 ^ k * (3 * V) := Nat.mul_le_mul_left _ hcon
    nlinarith
