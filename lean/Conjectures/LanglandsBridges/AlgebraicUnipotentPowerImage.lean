import Mathlib

theorem Conjectures.LanglandsBridges.AlgebraicUnipotentPowerImage : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (m n : ℕ)
      (A : Matrix (Fin m) (Fin m) k) (B : Matrix (Fin n) (Fin n) k)
      (P : Fin n → Fin n → MvPolynomial (Fin m × Fin m) k),
      IsNilpotent (A - 1) →
      (∀ (r : ℕ) i j, (B ^ r) i j = MvPolynomial.eval
        (fun s => (A ^ r) s.1 s.2) (P i j)) →
      IsNilpotent (B - 1)) := by
  classical
  intro k _ _ m n A B P hA hB
  let D := fwdDiff 1 (M := ℕ) (G := k)
  have hz (r : ℕ) : D^[r] 0 = 0 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      exact sub_self (0 : k)
  have up (f : ℕ → k) (a : ℕ) (ha : D^[a] f = 0) (r : ℕ) (hr : a ≤ r) :
      D^[r] f = 0 := by
    rw [← Nat.sub_add_cancel hr, Function.iterate_add_apply, ha, hz]
  have prod (r a b : ℕ) (f g : ℕ → k) (ha : D^[a] f = 0) (hb : D^[b] g = 0)
      (h : a+b ≤ r) : D^[r] (f*g) = 0 := by
    induction r generalizing a b f g with
    | zero =>
      have : a = 0 := by omega
      subst a
      change f = 0 at ha
      rw [ha, zero_mul, hz]
    | succ r ih =>
      cases a with
      | zero =>
        change f = 0 at ha
        rw [ha, zero_mul, hz]
      | succ a =>
        cases b with
        | zero =>
          change g = 0 at hb
          rw [hb, mul_zero, hz]
        | succ b =>
          have hdf : D (f*g) = D f * g + f * D g + D f * D g := by
            funext x
            simp only [D, fwdDiff, Pi.mul_apply, Pi.add_apply]
            ring
          have hf := ha
          have hg := hb
          rw [Function.iterate_succ_apply] at hf hg
          rw [Function.iterate_succ_apply, hdf]
          unfold D at *
          rw [fwdDiff_iter_add, fwdDiff_iter_add, ih _ _ _ _ hf hb (by omega),
            ih _ _ _ _ ha hg (by omega), ih _ _ _ _ hf hg (by omega), add_zero, add_zero]
  have mat {l : ℕ} (M : Matrix (Fin l) (Fin l) k) (i j : Fin l) (r t : ℕ) :
      D^[r] (fun s : ℕ => (M^s) i j) t = (M^t * (M-1)^r) i j := by
    induction r generalizing t with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      change D^[r] _ (t+1) - D^[r] _ t = _
      rw [ih, ih, ← Matrix.sub_apply, ← sub_mul, pow_succ, pow_succ' (M-1),
        ← mul_assoc, mul_sub, mul_one]
  obtain ⟨d,hd⟩ := hA
  let F (p : MvPolynomial (Fin m × Fin m) k) (s : ℕ) :=
    MvPolynomial.eval (fun j => (A^s) j.1 j.2) p
  have poly (p) : ∃ r, D^[r] (F p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨1, ?_⟩
      funext t
      simp [D, fwdDiff, F]
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      refine ⟨a+b, ?_⟩
      rw [show F (p+q) = F p + F q by funext t; simp [F]]
      unfold D at *
      rw [fwdDiff_iter_add, up _ a ha _ (by omega), up _ b hb _ (by omega), add_zero]
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hp
      refine ⟨a+d, ?_⟩
      rw [show F (p * MvPolynomial.X i) = F p * (fun s : ℕ => (A^s) i.1 i.2) by
        funext t; simp [F]]
      apply prod _ _ d _ _ ha _ le_rfl
      funext s
      rw [mat, hd, mul_zero]
      rfl
  have all : ∀ᶠ r : ℕ in Filter.atTop, ∀ i j, D^[r] (F (P i j)) = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    obtain ⟨a,ha⟩ := poly (P i j)
    exact Filter.eventually_atTop.mpr ⟨a,up _ a ha⟩
  obtain ⟨r,hr⟩ := all.exists
  refine ⟨r, ?_⟩
  ext i j
  have hh := congrFun (hr i j) 0
  rw [show F (P i j) = (fun s : ℕ => (B^s) i j) from funext fun s => (hB s i j).symm,
    mat, pow_zero, one_mul] at hh
  exact hh

