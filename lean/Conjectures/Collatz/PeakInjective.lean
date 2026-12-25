import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k

private lemma colTn_add (a : ℕ) : ∀ b x : ℕ, colTn (a + b) x = colTn b (colTn a x)
  | 0, _ => rfl
  | b + 1, x => by
    change colT (colTn (a + b) x) = colT (colTn b (colTn a x))
    rw [colTn_add a b x]

private lemma colTn_mul {k x : ℕ} (hk : colTn k x = x) : ∀ m : ℕ, colTn (m * k) x = x
  | 0 => by simp [colTn]
  | m + 1 => by
    rw [Nat.succ_mul, colTn_add, colTn_mul hk m, hk]

theorem Conjectures.Collatz.PeakInjective : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∀ t x y : ℕ, per x → per y → Tn t x = Tn t y → x = y)) := by
  dsimp only
  intro t x y ⟨k, hk0, hkx⟩ ⟨l, hl0, hly⟩ hxy
  let L := (t + 1) * k * l
  have hkl : 1 ≤ k * l := Nat.mul_pos hk0 hl0
  have htL : t ≤ L := by
    have : t + 1 ≤ (t + 1) * (k * l) := Nat.le_mul_of_pos_right (t + 1) hkl
    have hL : L = (t + 1) * (k * l) := by ring
    omega
  have hxL : colTn L x = x := by
    have hL : L = ((t + 1) * l) * k := by ring
    rw [hL]
    exact colTn_mul hkx ((t + 1) * l)
  have hyL : colTn L y = y := by
    have hL : L = ((t + 1) * k) * l := by ring
    rw [hL]
    exact colTn_mul hly ((t + 1) * k)
  have hsum : t + (L - t) = L := Nat.add_sub_of_le htL
  calc
    x = colTn L x := hxL.symm
    _ = colTn (t + (L - t)) x := by rw [hsum]
    _ = colTn (L - t) (colTn t x) := colTn_add t (L - t) x
    _ = colTn (L - t) (colTn t y) := congrArg (colTn (L - t)) hxy
    _ = colTn (t + (L - t)) y := (colTn_add t (L - t) y).symm
    _ = colTn L y := by rw [hsum]
    _ = y := hyL
