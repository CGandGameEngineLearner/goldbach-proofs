import Mathlib

lemma opair_L1 (g : ℕ → ℕ) (hg : ∀ t, g (t+1) = if g t % 2 = 0 then g t / 2 else (3 * g t + 1) / 2)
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

lemma opair_core (g : ℕ → ℕ) (hg : ∀ t, g (t+1) = if g t % 2 = 0 then g t / 2 else (3 * g t + 1) / 2)
    (h n : ℕ) (h3 : 3 ≤ h) (h4 : h % 4 = 3) (hxu : g 0 < 2 * h) (hXn : g n = h)
    (hlt : ∀ i < n, h < g i)
    (hkh : (∑ i ∈ Finset.range (n+1), if g i % 2 = 1 then 1 else 0) ≤ h) :
    ∃ c, 2 ^ (n+1) * ((3 * h + 1) / 2) =
      3 ^ (∑ i ∈ Finset.range (n+1), if g i % 2 = 1 then 1 else 0) * g 0 + c ∧
      c ≤ (∑ i ∈ Finset.range (n+1), if g i % 2 = 1 then 1 else 0) *
        3 ^ (∑ i ∈ Finset.range (n+1), if g i % 2 = 1 then 1 else 0) := by
  have hV : g (n+1) = (3 * h + 1) / 2 := by rw [hg, hXn, if_neg (by omega)]
  have mono : ∀ t ≤ n + 1, (∑ i ∈ Finset.range t, if g i % 2 = 1 then 1 else 0)
      ≤ (∑ i ∈ Finset.range (n+1), if g i % 2 = 1 then 1 else 0) := fun t ht =>
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  have hge : ∀ t < n + 1, h ≤ g t := by
    intro t ht
    rcases Nat.lt_or_ge t n with h1 | h1
    · exact (hlt t h1).le
    · have : t = n := by omega
      subst this; rw [hXn]
  obtain ⟨c, hc, hcb⟩ := opair_L1 g hg h (n+1) (by omega) hge hxu
    (fun t ht => le_trans (mono t (by omega)) hkh) (n+1) le_rfl
  exact ⟨c, by rw [← hV]; exact hc, hcb⟩

lemma opair_le (n m V : ℕ) (hnm : n ≤ m) : 2 ^ (n+1) * V ≤ 2 ^ (m+1) * V :=
  Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma opair_dbl (n m V : ℕ) (hnm : n < m) : 2 * (2 ^ (n+1) * V) ≤ 2 ^ (m+1) * V := by
  have : 2 ^ (n+2) * V ≤ 2 ^ (m+1) * V :=
    Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [pow_succ] at this; linarith

theorem Conjectures.Collatz.BridgeOffsetPair : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → ∀ y m R : ℕ, Arc h y m → (x ≠ y ∨ n ≠ m) → D h x ≤ 2 * R → D h y ≤ 2 * R → let k := (O x n).card; let l := (O y m).card; k + l + 8 * R < h → (k = l → n = m) ∧ (l < k → m < n ∧ h ≤ (k + l + 8 * R) * 3 ^ (k - l)))) := by
  intro T X Arc O D h x n h3 h4 hAx y m R hAy hne hDx hDy k l hsum
  obtain ⟨hxl, hxu, hxo, hn, hXn, hlt⟩ := hAx
  obtain ⟨hyl, hyu, hyo, hm, hYm, hlt'⟩ := hAy
  have hk : k = ∑ i ∈ Finset.range (n+1), if X i x % 2 = 1 then 1 else 0 := Finset.card_filter _ _
  have hl : l = ∑ i ∈ Finset.range (m+1), if X i y % 2 = 1 then 1 else 0 := Finset.card_filter _ _
  obtain ⟨c, hc, hcb⟩ := opair_core (fun t => X t x) (fun t => rfl) h n h3 h4 hxu hXn hlt
    (by show (∑ i ∈ Finset.range (n+1), if X i x % 2 = 1 then 1 else 0) ≤ h; omega)
  obtain ⟨d, hd, hdb⟩ := opair_core (fun t => X t y) (fun t => rfl) h m h3 h4 hyu hYm hlt'
    (by show (∑ i ∈ Finset.range (m+1), if X i y % 2 = 1 then 1 else 0) ≤ h; omega)
  have hc' : 2 ^ (n+1) * ((3 * h + 1) / 2) = 3 ^ k * x + c := by rw [hk]; exact hc
  have hcb' : c ≤ k * 3 ^ k := by rw [hk]; exact hcb
  have hd' : 2 ^ (m+1) * ((3 * h + 1) / 2) = 3 ^ l * y + d := by rw [hl]; exact hd
  have hdb' : d ≤ l * 3 ^ l := by rw [hl]; exact hdb
  clear hc hcb hd hdb
  have hDx' : Nat.dist ((3 * h + 1) / 2) x ≤ 2 * R := hDx
  have hDy' : Nat.dist ((3 * h + 1) / 2) y ≤ 2 * R := hDy
  obtain ⟨V, hVdef⟩ : ∃ V, V = (3 * h + 1) / 2 := ⟨_, rfl⟩
  rw [← hVdef] at hc' hd' hDx' hDy'
  have h2V : 2 * V = 3 * h + 1 := by omega
  unfold Nat.dist at hDx' hDy'
  have hx1 : x ≤ V + 2 * R := by omega
  have hx2 : V ≤ x + 2 * R := by omega
  have hy1 : y ≤ V + 2 * R := by omega
  have hy2 : V ≤ y + 2 * R := by omega
  clear hDx hDy hDx' hDy'
  constructor
  · intro hkl
    rw [← hkl] at hd' hdb'
    have hP : 0 < 3 ^ k := by positivity
    by_contra hnm
    rcases Nat.lt_or_gt_of_ne hnm with h1 | h1
    · have := opair_dbl n m V h1
      have : 3 ^ k * (2 * x) ≤ 3 ^ k * (y + k) := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hP
      omega
    · have := opair_dbl m n V h1
      have : 3 ^ k * (2 * y) ≤ 3 ^ k * (x + k) := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hP
      omega
  · intro hlk
    have hsplit : 3 ^ k = 3 ^ l * 3 ^ (k - l) := by rw [← pow_add]; congr 1; omega
    have hE : 3 ≤ 3 ^ (k - l) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k - l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hE2 : 3 ^ (k - l) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [hsplit] at hc' hcb'
    generalize 3 ^ (k - l) = E at hE hE2 hc' hcb' ⊢
    have hP : 0 < 3 ^ l := by positivity
    generalize 3 ^ l = P at hP hc' hcb' hd' hdb' ⊢
    have hmn : m < n := by
      by_contra hmn
      have h1 : 2 ^ (n+1) * V ≤ 2 ^ (m+1) * V := opair_le n m V (by omega)
      rw [hc', hd'] at h1
      have h2 : P * (E * x) ≤ P * (y + l) := by
        have : P * (E * x) = P * E * x := by ring
        have : P * (y + l) = P * y + l * P := by ring
        linarith
      have h3' := Nat.le_of_mul_le_mul_left h2 hP
      have : 3 * x ≤ E * x := Nat.mul_le_mul_right x hE
      omega
    refine ⟨hmn, ?_⟩
    obtain ⟨e, he⟩ : ∃ e, n = m + e := ⟨n - m, by omega⟩
    have hF : 2 ^ (n+1) = 2 ^ (m+1) * 2 ^ e := by rw [he, ← pow_add]; congr 1; omega
    have hF2 : 2 ^ e % 2 = 0 := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod_left]
    rw [hF, mul_comm (2 ^ (m+1)), mul_assoc, hd'] at hc'
    generalize 2 ^ e = F at hF2 hc'
    have hyh : P * h ≤ P * y := Nat.mul_le_mul_left P hyl.le
    have key : P * h ≤ P * (E * (4 * R + k + l)) := by
      rcases Nat.lt_or_gt_of_ne (show F ≠ E by omega) with h1 | h1
      · have m1 : (F + 1) * (P * y + d) ≤ E * (P * y + d) :=
          Nat.mul_le_mul_right _ (show F + 1 ≤ E by omega)
        have m2 : P * E * y ≤ P * E * (x + 4 * R) := Nat.mul_le_mul_left _ (by omega)
        have m3 : E * d ≤ E * (l * P) := Nat.mul_le_mul_left _ hdb'
        have z1 := Nat.zero_le (P * E * k)
        have z2 := Nat.zero_le (F * (P * y + d))
        have hyh' : P * h ≤ P * y := hyh
        ring_nf at hc' m1 m2 m3 hyh' z1 z2 ⊢
        linarith
      · have m1 : (E + 1) * (P * y + d) ≤ F * (P * y + d) :=
          Nat.mul_le_mul_right _ (show E + 1 ≤ F by omega)
        have m2 : P * E * x ≤ P * E * (y + 4 * R) := Nat.mul_le_mul_left _ (by omega)
        have m3 : c ≤ k * (P * E) := hcb'
        have z1 := Nat.zero_le (P * E * l)
        have z2 := Nat.zero_le (E * d)
        have hyh' : P * h ≤ P * y := hyh
        ring_nf at hc' m1 m2 m3 hyh' z1 z2 ⊢
        linarith
    have := Nat.le_of_mul_le_mul_left key hP
    have : E * (4 * R + k + l) ≤ (k + l + 8 * R) * E := by
      rw [mul_comm]; exact Nat.mul_le_mul_right E (by omega)
    omega
