import Mathlib

-- Peak bound argument from verified Conjectures.Collatz.PeakBoundedK (45d3e56d8b, Apache-2.0),
-- inlined as a private theorem; final application uses the least positive return.

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x % 2 = 1)
private def colW (t x : ℕ) : ℕ := (colO t x).card

private lemma colT_pos {y : ℕ} (hy : 1 ≤ y) : 1 ≤ colT y := by
  unfold colT; split <;> omega

private lemma colTn_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ colTn t x
  | 0 => hx
  | t + 1 => colT_pos (colTn_pos hx t)

private lemma peak_len_ind (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, 2 ^ t * colTn t x ≤ 4 ^ (colW t x) * x
  | 0 => by
    have h0 : colO 0 x = ∅ := by simp [colO]
    simp [colW, h0, colTn]
  | t + 1 => by
    have ih := peak_len_ind x hx t
    have hpos : 1 ≤ colTn t x := colTn_pos hx t
    have hnotmem : t ∉ colO t x := by simp [colO]
    have hOsucc : colO (t + 1) x = if colTn t x % 2 = 1 then insert t (colO t x) else colO t x := by
      unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
    change 2 ^ (t + 1) * colT (colTn t x) ≤ 4 ^ (colW (t + 1) x) * x
    unfold colT
    by_cases hev : colTn t x % 2 = 0
    · have hW : colW (t + 1) x = colW t x := by unfold colW; rw [hOsucc, if_neg (by omega)]
      rw [hW, if_pos hev]
      have hstep : 2 * (colTn t x / 2) = colTn t x := by omega
      calc
        2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * (2 * (colTn t x / 2)) := by ring
        _ = 2 ^ t * colTn t x := by rw [hstep]
        _ ≤ 4 ^ colW t x * x := ih
    · have hW : colW (t + 1) x = colW t x + 1 := by
        unfold colW; rw [hOsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hW, if_neg hev]
      have hstep : 2 * ((3 * colTn t x + 1) / 2) ≤ 4 * colTn t x := by omega
      calc
        2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 2 ^ t * (2 * ((3 * colTn t x + 1) / 2)) := by ring
        _ ≤ 2 ^ t * (4 * colTn t x) := Nat.mul_le_mul_left _ hstep
        _ = 4 * (2 ^ t * colTn t x) := by ring
        _ ≤ 4 * (4 ^ colW t x * x) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (colW t x + 1) * x := by ring

private lemma peak_arc_aux (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, 2 ^ t * colTn t x ≤ 3 ^ (colW t x) * (x + 2 ^ t - 1) ∧
      3 ^ (colW t x) * x ≤ 2 ^ t * colTn t x ∧
      (0 < colW t x → 3 ^ (colW t x) * x < 2 ^ t * colTn t x)
  | 0 => by
    have h0 : colO 0 x = ∅ := by simp [colO]
    simp [colW, h0, colTn]
  | t + 1 => by
    obtain ⟨hup, hlo, hstr⟩ := peak_arc_aux x hx t
    have hnotmem : t ∉ colO t x := by simp [colO]
    have hOsucc : colO (t + 1) x = if colTn t x % 2 = 1 then insert t (colO t x) else colO t x := by
      unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
    have h2pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    change 2 ^ (t + 1) * colT (colTn t x) ≤ 3 ^ colW (t + 1) x * (x + 2 ^ (t + 1) - 1) ∧
      3 ^ colW (t + 1) x * x ≤ 2 ^ (t + 1) * colT (colTn t x) ∧
      (0 < colW (t + 1) x → 3 ^ colW (t + 1) x * x < 2 ^ (t + 1) * colT (colTn t x))
    unfold colT
    by_cases hev : colTn t x % 2 = 0
    · have hW : colW (t + 1) x = colW t x := by unfold colW; rw [hOsucc, if_neg (by omega)]
      rw [hW, if_pos hev]
      have hstep : 2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * colTn t x := by
        have h2 : 2 * (colTn t x / 2) = colTn t x := by omega
        calc
          2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * (2 * (colTn t x / 2)) := by ring
          _ = 2 ^ t * colTn t x := by rw [h2]
      rw [hstep]
      refine ⟨hup.trans (Nat.mul_le_mul_left _ (by
        have : 2 ^ t ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
        omega)), hlo, hstr⟩
    · have hW : colW (t + 1) x = colW t x + 1 := by
        unfold colW; rw [hOsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hW, if_neg hev]
      have hstep : 2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h2 : 2 * ((3 * colTn t x + 1) / 2) = 3 * colTn t x + 1 := by omega
        calc
          2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 2 ^ t * (2 * ((3 * colTn t x + 1) / 2)) := by ring
          _ = 2 ^ t * (3 * colTn t x + 1) := by rw [h2]
          _ = 3 * (2 ^ t * colTn t x) + 2 ^ t := by ring
      rw [hstep]
      have hup1 : 3 * (2 ^ t * colTn t x) + 2 ^ t ≤ 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
        have h1 : 3 * (2 ^ t * colTn t x) ≤ 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) := Nat.mul_le_mul_left 3 hup
        have h2 : 2 ^ t ≤ 3 ^ (colW t x + 1) * 2 ^ t :=
          Nat.le_mul_of_pos_left (2 ^ t) (Nat.pow_pos (by decide))
        have h3 : 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t =
            3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
          have ha : x + 2 ^ t - 1 + 2 ^ t = x + 2 ^ (t + 1) - 1 := by
            have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
            omega
          calc
            3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t
                = 3 ^ (colW t x + 1) * ((x + 2 ^ t - 1) + 2 ^ t) := by ring
            _ = 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by rw [ha]
        omega
      have hstr1 : 3 ^ (colW t x + 1) * x < 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h1 : 3 ^ (colW t x + 1) * x = 3 * (3 ^ colW t x * x) := by ring
        rw [h1]
        have h2 : 3 * (3 ^ colW t x * x) ≤ 3 * (2 ^ t * colTn t x) := Nat.mul_le_mul_left 3 hlo
        omega
      exact ⟨hup1, hstr1.le, fun _ => hstr1⟩

private theorem peakBoundAux : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∀ x A : ℕ, x ≥ 1 → A > 0 → Tn A x = x → x ≤ 12 ^ (W A x))) := by
  dsimp only
  intro x A hx hA0 hret
  change colTn A x = x at hret
  change x ≤ 12 ^ (colW A x)
  have hlen := peak_len_ind x hx A
  rw [hret] at hlen
  have h2le4 : 2 ^ A ≤ 4 ^ colW A x := Nat.le_of_mul_le_mul_right hlen (by omega)
  have hKpos : 0 < colW A x := by
    by_contra h0
    have hW0 : colW A x = 0 := by omega
    rw [hW0, pow_zero] at h2le4
    have : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA0
    omega
  obtain ⟨hup, _, hstr⟩ := peak_arc_aux x hx A
  rw [hret] at hup hstr
  have hlt : 3 ^ colW A x * x < 2 ^ A * x := hstr hKpos
  have h3lt2 : 3 ^ colW A x < 2 ^ A := Nat.lt_of_mul_lt_mul_right hlt
  have h2pos : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have hup2 : 2 ^ A * x ≤ 3 ^ colW A x * x + 3 ^ colW A x * (2 ^ A - 1) := by
    have hsplit : x + 2 ^ A - 1 = x + (2 ^ A - 1) := by omega
    rw [hsplit, mul_add] at hup
    exact hup
  have hdiff : (2 ^ A - 3 ^ colW A x) * x ≤ 3 ^ colW A x * (2 ^ A - 1) := by
    rw [Nat.sub_mul]
    omega
  have hxle : x ≤ 3 ^ colW A x * (2 ^ A - 1) := by
    have h1 : 1 * x ≤ (2 ^ A - 3 ^ colW A x) * x := Nat.mul_le_mul_right x (by omega)
    omega
  calc
    x ≤ 3 ^ colW A x * (2 ^ A - 1) := hxle
    _ ≤ 3 ^ colW A x * 2 ^ A := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ 3 ^ colW A x * 4 ^ colW A x := Nat.mul_le_mul_left _ h2le4
    _ = (3 * 4) ^ colW A x := (mul_pow 3 4 _).symm
    _ = 12 ^ colW A x := by norm_num

theorem Conjectures.Collatz.PeakToF3 : (by
  classical
  exact ((let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ Tn A x = x ∧ (∀ j : ℕ, 0 < j → j < A → Tn j x ≠ x); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => Tn i x); ∃ P B : ℕ, ∀ x A : ℕ, C x A → B < W A x → M A x ≤ (W A x) ^ P) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ Tn A x = x ∧ (∀ j : ℕ, 0 < j → j < A → Tn j x ≠ x); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => Tn i x); ∀ P : ℕ, ∃ B : ℕ, ∀ x A : ℕ, C x A → M A x ≤ (W A x) ^ P → W A x ≤ B) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M))) := by
  classical
  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let f : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
  let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => f i x % 2 = 1)).card
  let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ f A x = x ∧
    (∀ j : ℕ, 0 < j → j < A → f j x ≠ x)
  let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => f i x)
  change (∃ P B : ℕ, ∀ x A : ℕ, C x A → B < W A x → M A x ≤ (W A x)^P) →
    (∀ P : ℕ, ∃ B : ℕ, ∀ x A : ℕ, C x A → M A x ≤ (W A x)^P → W A x ≤ B) →
    ∃ N : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → f k x = x → x ≤ N
  rintro ⟨P, B₀, hP⟩ hbounded
  obtain ⟨B, hB⟩ := hbounded P
  refine ⟨12^(max B₀ B), ?_⟩
  intro x k hx hk hr
  have hp : ∃ a : ℕ, 0 < a ∧ f a x = x := ⟨k, hk, hr⟩
  let A := Nat.find hp
  have hA : 0 < A ∧ f A x = x := Nat.find_spec hp
  have hC : C x A := by
    refine ⟨hx, hA.1, hA.2, ?_⟩
    intro j hj hja he
    have hmin : A ≤ j := Nat.find_min' hp ⟨hj, he⟩
    omega
  have hw : W A x ≤ max B₀ B := by
    by_cases h : W A x ≤ B₀
    · exact h.trans (le_max_left _ _)
    · exact (hB x A hC (hP x A hC (by omega))).trans (le_max_right _ _)
  exact (peakBoundAux x A hx hA.1 hA.2).trans (Nat.pow_le_pow_right (by decide) hw)
