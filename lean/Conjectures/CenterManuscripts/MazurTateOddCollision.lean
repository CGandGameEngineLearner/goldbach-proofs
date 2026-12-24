import Mathlib
open WeierstrassCurve.Affine

private def coords {W : WeierstrassCurve.Affine ℚ} : W.Point → ℚ × ℚ
  | .zero => (0,0)
  | .some x y _ => (x,y)

private lemma twoWays {W : WeierstrassCurve.Affine ℚ} {P Q : W.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : (coords P).1 = (coords Q).1) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some u v hu => exact (Point.X_eq_iff (h₁ := hx) (h₂ := hu)).mp h

private lemma coord_neg {W : WeierstrassCurve.Affine ℚ} (P : W.Point) :
    (coords (-P)).1 = (coords P).1 := by
  cases P <;> rfl

theorem Conjectures.CenterManuscripts.MazurTateOddCollision : (by
  classical
  exact ∀ (k : ℕ) (b c : ℚ), let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩; b ≠ 0 → W.Δ ≠ 0 → (∃ h : W.toAffine.Nonsingular 0 0, addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 h : W.toAffine.Point) = 2*k+5) → let step : ℚ × ℚ → ℚ × ℚ := fun p => let m := p.2 / p.1; let x := m^2 + (1-c)*m + b - p.1; (x,b-(m+1-c)*x); let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1; (∀ i : ℕ, i ≤ k → X i ≠ 0) ∧ X k = X (k+1)) := by

  classical
  intro k b c W hb _ hOrd step X
  obtain ⟨h, ho⟩ := hOrd
  let P : W.toAffine.Point := .some 0 0 h
  change addOrderOf P = 2*k+5 at ho
  have notZero : ∀ n : ℕ, 0 < n → n < 2*k+5 → n • P ≠ 0 := by
    intro n hn hn' he
    have hdiv : addOrderOf P ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    rw [ho] at hdiv
    exact (Nat.not_le.mpr hn') (Nat.le_of_dvd hn hdiv)
  have nz (i : ℕ) (hi : i ≤ k) : (coords ((i+2) • P)).1 ≠ 0 := by
    intro h0
    rcases twoWays (notZero (i+2) (by omega) (by omega)) (Point.some_ne_zero h) h0 with e | e
    · apply notZero (i+1) (by omega) (by omega)
      exact add_right_cancel (show (i+1) • P + P = 0 + P by rw [← succ_nsmul,zero_add];exact e)
    · apply notZero (i+3) (by omega) (by omega)
      rw [show i+3 = (i+2)+1 by rfl,succ_nsmul,e]
      exact neg_add_cancel P
  have start : coords (2 • P) = (b,b*c) := by
    have hy : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by simpa [W,negY] using hb.symm
    rw [two_nsmul]
    unfold P
    rw [Point.add_self_of_Y_ne hy]
    simp only [coords,slope_of_Y_ne rfl hy,addY,negAddY,addX,negY]
    simp [W] <;> ring
  have advance (Q : W.toAffine.Point) (hne : (coords Q).1 ≠ 0) :
      coords (Q + P) = step (coords Q) := by
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y hs =>
      change x ≠ 0 at hne
      rw [add_comm]
      unfold P
      rw [Point.add_of_X_ne hne.symm]
      simp only [coords,slope_of_X_ne hne.symm,addY,negAddY,addX,negY]
      simp [W,step] <;> ring
  have rep (i : ℕ) (hi : i ≤ k+1) : step^[i] (b,b*c) = coords ((i+2) • P) := by
    induction i with
    | zero => exact start.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega),← advance _ (nz j (by omega))]
      rw [← succ_nsmul]
  constructor
  · intro i hi
    unfold X
    rw [rep i (by omega)]
    exact nz i hi
  · have eq : (k+2) • P = -((k+1+2) • P) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← add_nsmul,show k+2+(k+1+2) = addOrderOf P by omega]
      exact addOrderOf_nsmul_eq_zero P
    unfold X
    rw [rep k (by omega),rep (k+1) le_rfl,eq,coord_neg]
