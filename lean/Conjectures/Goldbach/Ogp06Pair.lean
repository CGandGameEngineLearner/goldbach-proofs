import Mathlib
import Conjectures.Goldbach.Ogp06Pair.ZGroup005

theorem Conjectures.Goldbach.Ogp06Pair : (by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    ¬ cm a → let F := fun n => ‖coef k a n‖^2
    ∀ h : ℤ, h ≠ 0 →
    let mean := fun W : ℕ → ℝ => Filter.limUnder Filter.atTop (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, W n)/(X : ℝ))
    let localF := fun (W : ℕ → ℝ) (p : ℕ) => (1-1/(p : ℝ)) * ∑' j : ℕ, W (p^j)/(p : ℝ)^j
    let δ := (1-3*Real.sqrt 3/(2*Real.pi))/50
    ∀ (M l : ℕ) (ψ : DirichletCharacter ℂ M) (b : ℕ → ℂ), 0 < M → 2 ≤ l → cusp M l ψ b →
    let G := fun n => ‖coef l b n‖^2
    ¬ cm b →
    let J := fun p : ℕ => ∑' u : ℕ × ℕ,
      let q := p^(max u.1 u.2 + 1)
      let exactV := fun (n : ℤ) (i : ℕ) => (p : ℤ)^i ∣ n ∧ ¬ (p : ℤ)^(i+1) ∣ n
      F (p^u.1)*G (p^u.2)*(((Finset.range q).filter (fun n : ℕ => exactV n u.1 ∧ exactV ((n : ℤ)+h) u.2)).card : ℝ)/q
    let R := fun p : ℕ => if p.Prime then J p/(localF F p * localF G p) else 1
    Summable (fun p => |R p-1|) ∧ ∀ ε : ℝ, 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    |(∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => 0 < (n : ℤ)+h), F n * G ((n : ℤ)+h).toNat) -
    X * mean F * mean G * Filter.limUnder Filter.atTop (fun m : ℕ => ∏ p ∈ Finset.range m, R p)| ≤ K*X*Real.log X ^ (-δ+ε)) := by
  intro cusp cm coef N k χ a hN hk ha hn F h hh mean localF δ M l ψ b hM hl hb G hn' J R
  obtain ⟨a0,a1,sa,ba,ma,ca⟩ := ha
  obtain ⟨b0,b1,sb,bb,mb,cb⟩ := hb
  have f : OGP.Form N k χ a := ⟨hN,hk,a0,a1,sa,ba,ma,ca⟩
  have g : OGP.Form M l ψ b := ⟨hM,hl,b0,b1,sb,bb,mb,cb⟩
  have hr : R = DM.Duo.ratio F G h := by
    funext p
    rw [DM.Duo.ratio,DM.Duo.joint_actual]
    rfl
  rw [hr]
  exact DM.Duo.completed f hn hh g hn'
