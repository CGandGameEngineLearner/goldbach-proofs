import Mathlib



theorem Conjectures.Collatz.ScaleEnvelope : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let D : ℕ → ℕ := fun r => Nat.log 3 (4 * H r); ∀ r : ℕ, (∀ x : ℕ, 2 < x → P r x = true → x ≤ H r) ∧ (0 < H r → 2 < H r ∧ P r (H r) = true) ∧ D r ≤ 2 * r)) := by
  classical
  intro T U P H D r
  have cap (x : ℕ) (h : P r x = true) : 0 < r ∧ x < 3^r := by
    obtain ⟨hx,ht⟩ := of_decide_eq_true h
    obtain ⟨p,hp⟩ := Finset.card_pos.mp ht
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hr⟩ := Finset.mem_Icc.mp ha
    have bound (n : ℕ) : ∃ m : ℕ, m % 2 = 1 ∧ m*x ≤ 2^n*U n x ∧
        2^n*U n x + 2^n ≤ m*x + 3^n := by
      induction n with
      | zero => exact ⟨1,rfl,by simp [U],by simp [U]⟩
      | succ n ih =>
        obtain ⟨m,hm,hl,hu⟩ := ih
        have eq : 2^(n+1)*U (n+1) x = 2^n*(2*T (U n x)) := by rw [pow_succ,mul_assoc]
        by_cases hb : U n x % 2 = 0
        · refine ⟨m,hm,?_⟩
          have step : 2*T (U n x) = U n x := by dsimp [T]; rw [if_pos hb]; omega
          rw [eq,step,pow_succ,pow_succ]
          exact ⟨hl,by linarith only [hu, Nat.zero_le (3^n), Nat.pow_le_pow_left (by decide : 2 ≤ 3) n]⟩
        · refine ⟨3*m,by omega,?_⟩
          have step : 2*T (U n x) = 3*U n x+1 := by dsimp [T]; rw [if_neg hb]; omega
          rw [eq,step,pow_succ,pow_succ]
          constructor <;> linarith only [hl,hu,Nat.zero_le (2^n)]
    obtain ⟨m,hm,hl,hu⟩ := bound p
    change U p x = x at he
    rw [he] at hl hu
    have le := Nat.le_of_mul_le_mul_right hl hx
    have ev := Nat.even_pow.mpr (show Even 2 ∧ p ≠ 0 from ⟨by decide, by omega⟩)
    rw [Nat.even_iff] at ev
    have low := Nat.mul_le_mul_right x (show m+1 ≤ 2^p by omega)
    rw [add_mul,one_mul] at low
    have pos : 0 < 2^p := by positivity
    exact ⟨by omega,lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hr)⟩
  have attained (h : 0 < H r) : 2 < H r ∧ P r (H r) = true := by
    let s := (Finset.Icc 3 (6^r)).filter (fun z => P r z = true)
    have hs : s.Nonempty := by
      by_contra e
      change 0 < s.sup (fun z => z) at h
      simp [Finset.not_nonempty_iff_eq_empty.mp e] at h
    obtain ⟨u,hu,e⟩ := Finset.exists_mem_eq_sup s hs (fun z => z)
    change H r = u at e
    rw [e]
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,(Finset.mem_filter.mp hu).2⟩
  refine ⟨?_,attained,?_⟩
  · intro x hx h
    have h6 := Nat.pow_le_pow_left (by decide : 3 ≤ 6) r
    exact Finset.le_sup (f := fun z => z) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx,le_trans (cap x h).2.le h6⟩,h⟩)
  · change Nat.log 3 (4*H r) ≤ 2*r
    by_cases h : 0 < H r
    · have ⟨hr,hu⟩ := cap _ (attained h).2
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by positivity)
      calc
        _ < 9*3^r := by omega
        _ = 3^(2+r) := (pow_add 3 2 r).symm
        _ ≤ 3^(2*r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    · simp [Nat.eq_zero_of_not_pos h]
