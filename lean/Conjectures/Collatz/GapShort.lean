import Mathlib

private def AfnB (h z b : ℕ) : Bool :=
  decide (0 < b) && decide (2 ^ b * z % 3 = 1) && (decide (h = 0) || decide (2 ^ b * z % 9 ≠ 1))

private abbrev Afn (h z b : ℕ) : Prop := AfnB h z b = true

private lemma Afn_iff (h z b : ℕ) :
    Afn h z b ↔ 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1) := by
  simp only [Afn, AfnB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

private def Dfn (z b : ℕ) : ℕ := (2 ^ b * z - 1) / 3

private def Gfn : ℕ → ℕ → ℕ → ℕ := fun k n z =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
    (fun h g m w => (Finset.Icc 1 m).sum (fun b => if Afn h w b then g (m - b) (Dfn w b) else 0)) k n z

private def Hfn : ℕ → ℕ → ℕ → ℕ := fun k n z =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
    (fun h g m w => (Finset.Icc 1 m).sum (fun b => if Afn 1 w b then g (m - b) (Dfn w b) else 0)) k n z

private def okG : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, z =>
    (List.range n).any (fun i =>
      let b := i + 1
      AfnB k z b && okG k (n - b) (Dfn z b))

private def okH : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, z =>
    (List.range n).any (fun i =>
      let b := i + 1
      AfnB 1 z b && okH k (n - b) (Dfn z b))

private lemma sum_pos_iff_exists {α : Type*} (s : Finset α) (f : α → ℕ) :
    0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s, 0 < f x := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h0 : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero (fun x hx => by
      have hle : f x ≤ 0 := hne x hx
      omega)
    omega
  · rintro ⟨x, hx, hfx⟩
    exact lt_of_lt_of_le hfx (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)

private lemma G_pos_iff : ∀ k n z, 0 < Gfn k n z ↔ okG k n z = true := by
  intro k
  induction k with
  | zero =>
    intro n z
    simp [Gfn, okG]
  | succ k ih =>
    intro n z
    have hG : Gfn (k + 1) n z =
        ∑ b ∈ Finset.Icc 1 n, (if Afn k z b then Gfn k (n - b) (Dfn z b) else 0) := rfl
    rw [hG, sum_pos_iff_exists]
    simp only [okG, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨b, hb, hpos⟩
      by_cases hA : Afn k z b
      · rw [if_pos hA] at hpos
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, by omega, ?_⟩
        have hb1 : b - 1 + 1 = b := by omega
        rw [hb1]
        exact ⟨hA, (ih (n - b) (Dfn z b)).mp hpos⟩
      · rw [if_neg hA] at hpos
        omega
    · rintro ⟨i, hi, hA, hpos⟩
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hA' : Afn k z (i + 1) := hA
      rw [if_pos hA']
      exact (ih (n - (i + 1)) (Dfn z (i + 1))).mpr hpos

private lemma H_pos_iff : ∀ k n z, 0 < Hfn k n z ↔ okH k n z = true := by
  intro k
  induction k with
  | zero =>
    intro n z
    simp [Hfn, okH]
  | succ k ih =>
    intro n z
    have hH : Hfn (k + 1) n z =
        ∑ b ∈ Finset.Icc 1 n, (if Afn 1 z b then Hfn k (n - b) (Dfn z b) else 0) := rfl
    rw [hH, sum_pos_iff_exists]
    simp only [okH, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨b, hb, hpos⟩
      by_cases hA : Afn 1 z b
      · rw [if_pos hA] at hpos
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, by omega, ?_⟩
        have hb1 : b - 1 + 1 = b := by omega
        rw [hb1]
        exact ⟨hA, (ih (n - b) (Dfn z b)).mp hpos⟩
      · rw [if_neg hA] at hpos
        omega
    · rintro ⟨i, hi, hA, hpos⟩
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hA' : Afn 1 z (i + 1) := hA
      rw [if_pos hA']
      exact (ih (n - (i + 1)) (Dfn z (i + 1))).mpr hpos

private lemma A0_mod3 {z1 z2 b : ℕ} (hz : z1 % 3 = z2 % 3) : AfnB 0 z1 b = AfnB 0 z2 b := by
  have hmul : (2 ^ b * z1) % 3 = (2 ^ b * z2) % 3 := by
    simp only [Nat.mul_mod, Nat.mod_mod, hz]
  simp [AfnB, hmul]

private lemma A_mod9 {h z1 z2 b : ℕ} (hz : z1 % 9 = z2 % 9) : AfnB h z1 b = AfnB h z2 b := by
  have h3 : z1 % 3 = z2 % 3 := by omega
  have hmul3 : (2 ^ b * z1) % 3 = (2 ^ b * z2) % 3 := by
    simp only [Nat.mul_mod, Nat.mod_mod, h3]
  have hmul9 : (2 ^ b * z1) % 9 = (2 ^ b * z2) % 9 := by
    simp only [Nat.mul_mod, Nat.mod_mod, hz]
  simp only [AfnB, hmul3, hmul9]

private lemma D_mod {z1 z2 b M : ℕ} (hM : 0 < M) (hz : z1 % (3 * M) = z2 % (3 * M))
    (hA : 2 ^ b * z2 % 3 = 1) : Dfn z1 b % M = Dfn z2 b % M := by
  have hmul : (2 ^ b * z1) % (3 * M) = (2 ^ b * z2) % (3 * M) := by
    simp only [Nat.mul_mod, Nat.mod_mod, hz]
  let r := (2 ^ b * z2) % (3 * M)
  have hr_eq : (2 ^ b * z1) % (3 * M) = r := hmul
  have hr_mod3 : r % 3 = 1 := by
    have h1 : (2 ^ b * z2) % 3 = ((2 ^ b * z2) % (3 * M)) % 3 :=
      (Nat.mod_mod_of_dvd _ (by omega : 3 ∣ 3 * M)).symm
    rw [hA] at h1
    exact h1.symm
  have hr_lt : r < 3 * M := Nat.mod_lt _ (by omega)
  have hdiv_eq : ∀ z : ℕ, (2 ^ b * z) % (3 * M) = r → Dfn z b % M = r / 3 := by
    intro z hzmod
    have hz3 : (2 ^ b * z) % 3 = 1 := by
      have h1 : (2 ^ b * z) % 3 = ((2 ^ b * z) % (3 * M)) % 3 :=
        (Nat.mod_mod_of_dvd _ (by omega : 3 ∣ 3 * M)).symm
      rw [hzmod, hr_mod3] at h1
      exact h1
    have hdm : (2 ^ b * z) / (3 * M) * (3 * M) + r = 2 ^ b * z := by
      rw [← hzmod, mul_comm]
      exact Nat.div_add_mod _ _
    have hr3 : r = 3 * (r / 3) + 1 := by
      have := Nat.div_add_mod r 3
      omega
    have h1 : 2 ^ b * z = 3 * ((2 ^ b * z / (3 * M)) * M + r / 3) + 1 := by
      have h2 : (2 ^ b * z / (3 * M)) * (3 * M) + (3 * (r / 3) + 1) = 2 ^ b * z := by
        rw [← hr3]
        exact hdm
      calc 2 ^ b * z = (2 ^ b * z / (3 * M)) * (3 * M) + (3 * (r / 3) + 1) := h2.symm
        _ = 3 * ((2 ^ b * z / (3 * M)) * M + r / 3) + 1 := by ring
    have hzm1 : 2 ^ b * z - 1 = 3 * ((2 ^ b * z / (3 * M)) * M + r / 3) := by omega
    have hD : Dfn z b = (2 ^ b * z / (3 * M)) * M + r / 3 := by
      simp only [Dfn]
      rw [hzm1, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    have hmod : ((2 ^ b * z / (3 * M)) * M + r / 3) % M = (r / 3) % M := by
      rw [mul_comm (2 ^ b * z / (3 * M)) M, add_comm, Nat.add_mul_mod_self_left]
    rw [hD, hmod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hdiv_eq z1 hr_eq, hdiv_eq z2 rfl]

private lemma list_any_range_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    (List.range n).any f = (List.range n).any g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ]
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma okG_mod : ∀ k n z1 z2, 1 ≤ k → z1 % 3 ^ k = z2 % 3 ^ k → okG k n z1 = okG k n z2 := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k ih =>
    intro n z1 z2 hk hz
    cases k with
    | zero =>
      have h3 : z1 % 3 = z2 % 3 := by simpa using hz
      change (List.range n).any (fun i => AfnB 0 z1 (i + 1) && true) =
          (List.range n).any (fun i => AfnB 0 z2 (i + 1) && true)
      apply list_any_range_congr
      intro i hi
      rw [A0_mod3 (b := i + 1) h3]
    | succ k' =>
      have h9 : z1 % 9 = z2 % 9 := by
        have hdiv : 9 ∣ 3 ^ (k' + 2) := by
          have : 3 ^ 2 = 9 := by norm_num
          rw [← this, pow_add]
          exact ⟨3 ^ k', by ring⟩
        have h1 := congrArg (fun x => x % 9) hz
        rwa [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at h1
      change (List.range n).any (fun i => AfnB (k' + 1) z1 (i + 1) && okG (k' + 1) (n - (i + 1)) (Dfn z1 (i + 1))) =
          (List.range n).any (fun i => AfnB (k' + 1) z2 (i + 1) && okG (k' + 1) (n - (i + 1)) (Dfn z2 (i + 1)))
      apply list_any_range_congr
      intro i hi
      have hA := A_mod9 (h := k' + 1) (b := i + 1) h9
      by_cases h : Afn (k' + 1) z2 (i + 1)
      · have h1 : Afn (k' + 1) z1 (i + 1) := hA.trans h
        have hA3 : 2 ^ (i + 1) * z2 % 3 = 1 := by
          rw [Afn_iff] at h
          exact h.2.1
        have hD : Dfn z1 (i + 1) % 3 ^ (k' + 1) = Dfn z2 (i + 1) % 3 ^ (k' + 1) := by
          apply D_mod (M := 3 ^ (k' + 1)) (by positivity) _ hA3
          have hpow : 3 * 3 ^ (k' + 1) = 3 ^ (k' + 2) := by rw [← pow_succ']
          rw [hpow]
          exact hz
        have hih := ih (n - (i + 1)) (Dfn z1 (i + 1)) (Dfn z2 (i + 1)) (by omega) hD
        rw [hA, hih]
      · have h1 : ¬ Afn (k' + 1) z1 (i + 1) := fun h' => h (hA.symm.trans h')
        have hA1 : AfnB (k' + 1) z1 (i + 1) = false := Bool.eq_false_iff.mpr (by simpa [Afn] using h1)
        have hA2 : AfnB (k' + 1) z2 (i + 1) = false := Bool.eq_false_iff.mpr (by simpa [Afn] using h)
        rw [hA1, hA2]
        simp

private lemma okH_mod : ∀ k n z1 z2, z1 % 3 ^ (k + 1) = z2 % 3 ^ (k + 1) → okH k n z1 = okH k n z2 := by
  intro k
  induction k with
  | zero => intro n z1 z2 _; rfl
  | succ k ih =>
    intro n z1 z2 hz
    have h9 : z1 % 9 = z2 % 9 := by
      have hdiv : 9 ∣ 3 ^ (k + 2) := by
        have : 3 ^ 2 = 9 := by norm_num
        rw [← this, pow_add]
        exact ⟨3 ^ k, by ring⟩
      have h1 := congrArg (fun x => x % 9) hz
      rwa [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at h1
    change (List.range n).any (fun i => AfnB 1 z1 (i + 1) && okH k (n - (i + 1)) (Dfn z1 (i + 1))) =
        (List.range n).any (fun i => AfnB 1 z2 (i + 1) && okH k (n - (i + 1)) (Dfn z2 (i + 1)))
    apply list_any_range_congr
    intro i hi
    have hA := A_mod9 (h := 1) (b := i + 1) h9
    by_cases h : Afn 1 z2 (i + 1)
    · have h1 : Afn 1 z1 (i + 1) := hA.trans h
      have hA3 : 2 ^ (i + 1) * z2 % 3 = 1 := by
        rw [Afn_iff] at h
        exact h.2.1
      have hD : Dfn z1 (i + 1) % 3 ^ (k + 1) = Dfn z2 (i + 1) % 3 ^ (k + 1) := by
        apply D_mod (M := 3 ^ (k + 1)) (by positivity) _ hA3
        have hpow : 3 * 3 ^ (k + 1) = 3 ^ (k + 2) := by rw [← pow_succ']
        rw [hpow]
        exact hz
      have hih := ih (n - (i + 1)) (Dfn z1 (i + 1)) (Dfn z2 (i + 1)) hD
      rw [hA, hih]
    · have h1 : ¬ Afn 1 z1 (i + 1) := fun h' => h (hA.symm.trans h')
      have hA1 : AfnB 1 z1 (i + 1) = false := Bool.eq_false_iff.mpr (by simpa [Afn] using h1)
      have hA2 : AfnB 1 z2 (i + 1) = false := Bool.eq_false_iff.mpr (by simpa [Afn] using h)
      rw [hA1, hA2]
      simp

private lemma test_okG_2_5_7 : okG 2 5 7 = false := by decide
private lemma test_okH_5_13_79 : okH 5 13 79 = false := by decide

private lemma test_G_okG : ∀ r < 81, r % 3 ≠ 0 → okG 4 11 r = true := by decide

private lemma test_H_okH_0 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 r = true := by decide
private lemma test_H_okH_1 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (81 + r) = true := by decide
private lemma test_H_okH_2 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (162 + r) = true := by decide
private lemma test_H_okH_3 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (243 + r) = true := by decide
private lemma test_H_okH_4 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (324 + r) = true := by decide
private lemma test_H_okH_5 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (405 + r) = true := by decide
private lemma test_H_okH_6 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (486 + r) = true := by decide
private lemma test_H_okH_7 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (567 + r) = true := by decide
private lemma test_H_okH_8 : ∀ r < 81, r % 3 ≠ 0 → okH 5 14 (648 + r) = true := by decide

theorem Conjectures.Collatz.GapShort : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let D : ℕ → ℕ → ℕ := fun z b => (2 ^ b * z - 1) / 3; let G : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if A h w b then g (m - b) (D w b) else 0)) k n z; let H : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if A 1 w b then g (m - b) (D w b) else 0)) k n z; (∀ z : ℕ, z % 3 ≠ 0 → 0 < G 1 2 z ∧ 0 < G 2 6 z ∧ 0 < G 3 9 z ∧ 0 < G 4 11 z ∧ 0 < H 5 14 z) ∧ G 2 5 7 = 0 ∧ H 5 13 79 = 0)) := by
  dsimp only
  let Acl : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)
  let Gcl : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if Acl h w b then g (m - b) (Dfn w b) else 0)) k n z
  let Hcl : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if Acl 1 w b then g (m - b) (Dfn w b) else 0)) k n z
  change (∀ z : ℕ, z % 3 ≠ 0 → 0 < Gcl 1 2 z ∧ 0 < Gcl 2 6 z ∧ 0 < Gcl 3 9 z ∧ 0 < Gcl 4 11 z ∧ 0 < Hcl 5 14 z) ∧ Gcl 2 5 7 = 0 ∧ Hcl 5 13 79 = 0
  have hG_eq : ∀ k n z, Gcl k n z = Gfn k n z := by
    intro k
    induction k with
    | zero => intro n z; rfl
    | succ k ih =>
      intro n z
      change (∑ b ∈ Finset.Icc 1 n, if Acl k z b then Gcl k (n - b) (Dfn z b) else 0) =
             (∑ b ∈ Finset.Icc 1 n, if Afn k z b then Gfn k (n - b) (Dfn z b) else 0)
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hA : Acl k z b
      · have hAf : Afn k z b := (Afn_iff k z b).mpr hA
        rw [if_pos hA, if_pos hAf, ih]
      · have hAf : ¬ Afn k z b := fun h' => hA ((Afn_iff k z b).mp h')
        rw [if_neg hA, if_neg hAf]
  have hH_eq : ∀ k n z, Hcl k n z = Hfn k n z := by
    intro k
    induction k with
    | zero => intro n z; rfl
    | succ k ih =>
      intro n z
      change (∑ b ∈ Finset.Icc 1 n, if Acl 1 z b then Hcl k (n - b) (Dfn z b) else 0) =
             (∑ b ∈ Finset.Icc 1 n, if Afn 1 z b then Hfn k (n - b) (Dfn z b) else 0)
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hA : Acl 1 z b
      · have hAf : Afn 1 z b := (Afn_iff 1 z b).mpr hA
        rw [if_pos hA, if_pos hAf, ih]
      · have hAf : ¬ Afn 1 z b := fun h' => hA ((Afn_iff 1 z b).mp h')
        rw [if_neg hA, if_neg hAf]
  have hG_zero : ∀ k n z, Gfn k n z = 0 ↔ okG k n z = false := by
    intro k n z
    have h1 := G_pos_iff k n z
    constructor
    · intro hz
      have hnot : ¬ (0 < Gfn k n z) := by omega
      have hnot' : okG k n z ≠ true := fun ht => hnot (h1.mpr ht)
      cases h : okG k n z with
      | false => rfl
      | true => exact absurd h hnot'
    · intro hf
      have hnot' : okG k n z ≠ true := by rw [hf]; decide
      have hnot : ¬ (0 < Gfn k n z) := fun hp => hnot' (h1.mp hp)
      omega
  have hH_zero : ∀ k n z, Hfn k n z = 0 ↔ okH k n z = false := by
    intro k n z
    have h1 := H_pos_iff k n z
    constructor
    · intro hz
      have hnot : ¬ (0 < Hfn k n z) := by omega
      have hnot' : okH k n z ≠ true := fun ht => hnot (h1.mpr ht)
      cases h : okH k n z with
      | false => rfl
      | true => exact absurd h hnot'
    · intro hf
      have hnot' : okH k n z ≠ true := by rw [hf]; decide
      have hnot : ¬ (0 < Hfn k n z) := fun hp => hnot' (h1.mp hp)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro z hz3
    rw [hG_eq, hG_eq, hG_eq, hG_eq, hH_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [G_pos_iff]
      rw [okG_mod 1 2 z (z % 3) (by omega) (by simpa using (Nat.mod_mod z 3).symm)]
      have hlt : z % 3 < 3 := Nat.mod_lt _ (by omega)
      interval_cases z % 3 <;> first | decide | omega
    · rw [G_pos_iff]
      rw [okG_mod 2 6 z (z % 9) (by omega) (by simpa using (Nat.mod_mod z 9).symm)]
      have htab : ∀ r < 9, r % 3 ≠ 0 → okG 2 6 r = true := by decide
      exact htab (z % 9) (Nat.mod_lt _ (by omega)) (by
        have := Nat.mod_mod_of_dvd z (show 3 ∣ 9 from by norm_num)
        omega)
    · rw [G_pos_iff]
      rw [okG_mod 3 9 z (z % 27) (by omega) (by simpa using (Nat.mod_mod z 27).symm)]
      have htab : ∀ r < 27, r % 3 ≠ 0 → okG 3 9 r = true := by decide
      exact htab (z % 27) (Nat.mod_lt _ (by omega)) (by
        have := Nat.mod_mod_of_dvd z (show 3 ∣ 27 from by norm_num)
        omega)
    · rw [G_pos_iff]
      rw [okG_mod 4 11 z (z % 81) (by omega) (by simpa using (Nat.mod_mod z 81).symm)]
      exact test_G_okG (z % 81) (Nat.mod_lt _ (by omega)) (by
        have := Nat.mod_mod_of_dvd z (show 3 ∣ 81 from by norm_num)
        omega)
    · rw [H_pos_iff]
      rw [okH_mod 5 14 z (z % 729) (by simp)]
      have hr_lt : z % 729 < 729 := Nat.mod_lt _ (by omega)
      have hsplit : ∃ k t : ℕ, k < 9 ∧ t < 81 ∧ z % 729 = 81 * k + t ∧ t % 3 ≠ 0 := by
        refine ⟨(z % 729) / 81, (z % 729) % 81, by omega, by omega, by omega, ?_⟩
        have hz3' : (z % 729) % 3 ≠ 0 := by
          have hmod := Nat.mod_mod_of_dvd z (show 3 ∣ 729 from by norm_num)
          omega
        have h81 : 3 ∣ 81 := by norm_num
        have hmod81 := Nat.mod_mod_of_dvd ((z % 729) % 81) h81
        omega
      obtain ⟨k, t, hk, ht, hr_eq, ht3⟩ := hsplit
      rw [hr_eq]
      interval_cases k
      · rw [show (81 * 0 + t : ℕ) = t from by omega]
        exact test_H_okH_0 t ht ht3
      · rw [show (81 * 1 + t : ℕ) = 81 + t from by omega]
        exact test_H_okH_1 t ht ht3
      · rw [show (81 * 2 + t : ℕ) = 162 + t from by omega]
        exact test_H_okH_2 t ht ht3
      · rw [show (81 * 3 + t : ℕ) = 243 + t from by omega]
        exact test_H_okH_3 t ht ht3
      · rw [show (81 * 4 + t : ℕ) = 324 + t from by omega]
        exact test_H_okH_4 t ht ht3
      · rw [show (81 * 5 + t : ℕ) = 405 + t from by omega]
        exact test_H_okH_5 t ht ht3
      · rw [show (81 * 6 + t : ℕ) = 486 + t from by omega]
        exact test_H_okH_6 t ht ht3
      · rw [show (81 * 7 + t : ℕ) = 567 + t from by omega]
        exact test_H_okH_7 t ht ht3
      · rw [show (81 * 8 + t : ℕ) = 648 + t from by omega]
        exact test_H_okH_8 t ht ht3
  · rw [hG_eq, hG_zero]
    exact test_okG_2_5_7
  · rw [hH_eq, hH_zero]
    exact test_okH_5_13_79
