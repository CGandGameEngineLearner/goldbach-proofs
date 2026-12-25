import Mathlib

-- Mathematical references: verified Conjectures.Collatz.BasinGateFamily (97c5fa520a) and BasinTimeOrder; the arguments below are proved inline.

theorem Conjectures.Collatz.BasinGateChoice : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let g : ℕ → ℕ := fun i => (4 ^ (3 * i + 2) - 1) / 3; ∀ k : ℕ, ∀ S : Finset ℕ, S.card ≤ k → (∀ s ∈ S, 1 < s ∧ s % 2 = 1) → ∃ i : ℕ, i ≤ k ∧ ∀ x : ℕ, R x (g i) → R x 1 ∧ ∀ s ∈ S, ¬ R x s)) := by
  classical
  intro T f R g k S hS hodd
  have hf (n x : ℕ) : f (n+1) x = T (f n x) := rfl
  have hadd (a b x : ℕ) : f (a+b) x = f b (f a x) := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Nat.add_succ, hf, hf, ih]
  have htrans (x y z : ℕ) : R x y → R y z → R x z := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [hadd, ha, hb]⟩
  have horder (x y z : ℕ) : R x y → R x z → R y z ∨ R z y := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a ≤ b
    · exact Or.inl ⟨b-a, by rw [← ha, ← hadd, Nat.add_sub_of_le hab, hb]⟩
    · exact Or.inr ⟨a-b, by rw [← hb, ← hadd, Nat.add_sub_of_le (by omega : b ≤ a), ha]⟩
  have gprop (i : ℕ) : 3*g i+1 = 4^(3*i+2) ∧ 1 < g i ∧ g i % 2 = 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hp : 4^(3*(i+1)+2) = 4^(3*i+2)*64 := by
        rw [show 3*(i+1)+2 = (3*i+2)+3 by omega, pow_add]
        norm_num
      have he : g (i+1) = (4^(3*(i+1)+2)-1)/3 := rfl
      omega
  have ginj : Function.Injective g := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    have h₁ := (gprop i).1
    have h₂ := (gprop (i+1)).1
    rw [show 3*(i+1)+2 = (3*i+2)+3 by omega, pow_add] at h₂
    norm_num at h₂
    omega
  have hhalve (m : ℕ) : T (2^(m+1)) = 2^m := by
    dsimp [T]
    rw [pow_succ]
    split <;> omega
  have hfirst (i : ℕ) : f 1 (g i) = 2^(6*i+3) := by
    change T (g i) = _
    dsimp [T]
    rw [if_neg (by have h := (gprop i).2.2; omega : g i % 2 ≠ 0), (gprop i).1,
        show (4 : ℕ) = 2^2 by decide, ← pow_mul,
        show 2*(3*i+2) = (6*i+3)+1 by omega, pow_succ]
    omega
  have hfinish (m : ℕ) : f m (2^m) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      calc
        f (m+1) (2^(m+1)) = f (1+m) (2^(m+1)) := by rw [Nat.add_comm m 1]
        _ = f m (f 1 (2^(m+1))) := hadd 1 m _
        _ = f m (2^m) := congrArg (f m) (hhalve m)
        _ = 1 := ih
  have hpowers (m n : ℕ) : ∃ j : ℕ, f n (2^m) = 2^j := by
    induction n with
    | zero => exact ⟨m, rfl⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      rw [hf, hj]
      cases j with
      | zero => exact ⟨1, rfl⟩
      | succ j => exact ⟨j, hhalve j⟩
  have hhit (i : ℕ) : R (g i) 1 := by
    refine ⟨1+(6*i+3), ?_⟩
    rw [hadd, hfirst]
    exact hfinish (6*i+3)
  have hgate (i s : ℕ) (hs : 1 < s) (ho : s % 2 = 1) : R (g i) s → s = g i := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.symm
    | succ n =>
      rw [show n+1 = 1+n by omega, hadd, hfirst] at hn
      obtain ⟨j, hj⟩ := hpowers (6*i+3) n
      rw [hn] at hj
      cases j with
      | zero => simp at hj; omega
      | succ j => rw [pow_succ] at hj; omega
  have hunique (x i j : ℕ) (hi : R x (g i)) (hj : R x (g j)) : i = j := by
    rcases horder _ _ _ hi hj with h | h
    · exact ginj (hgate i (g j) (gprop j).2.1 (gprop j).2.2 h).symm
    · exact ginj (hgate j (g i) (gprop i).2.1 (gprop i).2.2 h)
  have hex : ∃ i : Fin (k+1), ∀ s ∈ S, ¬ R s (g i) := by
    by_contra! hb
    choose a haS haR using hb
    let e : Fin (k+1) → S := fun i => ⟨a i, haS i⟩
    have he : Function.Injective e := by
      intro i j h
      apply Fin.ext
      have hval : a i = a j := congrArg Subtype.val h
      exact hunique (a i) i j (haR i) (by simpa only [hval] using haR j)
    have hc := Fintype.card_le_of_injective e he
    simp at hc
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, by omega, ?_⟩
  intro x hx
  refine ⟨htrans _ _ _ hx (hhit i), ?_⟩
  intro s hs hxs
  rcases horder _ _ _ hx hxs with h | h
  · have hEq : s = g i := hgate i s (hodd s hs).1 (hodd s hs).2 h
    exact hi s hs ⟨0, hEq⟩
  · exact hi s hs h
