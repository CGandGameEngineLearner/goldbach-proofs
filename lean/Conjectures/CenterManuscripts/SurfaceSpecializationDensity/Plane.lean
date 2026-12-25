import Mathlib

/-!
# Density lemmas over the rationals

* `plane_zero` : a polynomial in two variables vanishing on a set containing,
  for infinitely many `y`, infinitely many points `(x, y)` is zero.
* `cubic_reduce` : on the Markov type cubic, every polynomial agrees with
  `r1(q1,q2) * q0 + r0(q1,q2)`.
* `markov_dense` : a polynomial vanishing on such a set of points of the cubic
  vanishes on all rational points of the cubic. The discriminant in `q0` is
  negative on an open region, which rules out a rational root of the quadratic.
-/

namespace SurfaceSpecializationDensity

open MvPolynomial

/-- The Markov type cubic, same body as `SurfaceCore.cub`. -/
def mk {R : Type*} [CommRing R] (K a b c : R) (p : Fin 3 → R) : R :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - K * p 0 * p 1 * p 2 - a * p 0 - b * p 1 - c * p 2

theorem plane_zero (r : MvPolynomial (Fin 2) ℚ) (Y : Set ℚ) (hY : Y.Infinite)
    (h : ∀ y ∈ Y, {x : ℚ | eval ![x, y] r = 0}.Infinite) : r = 0 := by
  apply (finSuccEquiv ℚ 1).injective
  rw [map_zero]
  refine Polynomial.ext (fun k => ?_)
  rw [Polynomial.coeff_zero]
  apply funext_set (fun _ => Y) (fun _ => hY)
  intro z hz
  have hz0 : z 0 ∈ Y := hz 0 (Set.mem_univ _)
  have hpoly : Polynomial.map (eval z) (finSuccEquiv ℚ 1 r) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (h (z 0) hz0).mono
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [← eval_eq_eval_mv_eval']
    have hc : (Fin.cons x z : Fin 2 → ℚ) = ![x, z 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hc]
    exact hx
  have := congrArg (fun P : Polynomial ℚ => P.coeff k) hpoly
  simpa [Polynomial.coeff_map] using this

/-- `K q1 q2 + a` in the variables `q1, q2`. -/
noncomputable def polyB (K a : ℚ) : MvPolynomial (Fin 2) ℚ := C K * X 0 * X 1 + C a

/-- `q1^2 + q2^2 - b q1 - c q2 - κ` in the variables `q1, q2`. -/
noncomputable def polyC (b c κ : ℚ) : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 2 + X 1 ^ 2 - C b * X 0 - C c * X 1 - C κ

/-- The cubic minus `κ` as a monic quadratic in `q0`. -/
noncomputable def quadQ (K a b c κ : ℚ) : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.X ^ 2 + (-(Polynomial.C (polyB K a)) * Polynomial.X + Polynomial.C (polyC b c κ))

theorem quadQ_low (K a b c κ : ℚ) :
    (-(Polynomial.C (polyB K a)) * Polynomial.X + Polynomial.C (polyC b c κ)).degree < 2 := by
  have h1 : (-(Polynomial.C (polyB K a)) * Polynomial.X + Polynomial.C (polyC b c κ)).degree ≤ 1 := by
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · rw [← Polynomial.C_neg]
      exact Polynomial.degree_C_mul_X_le _
    · exact Polynomial.degree_C_le.trans (by norm_num)
  exact h1.trans_lt (by norm_num)

theorem quadQ_monic (K a b c κ : ℚ) : (quadQ K a b c κ).Monic :=
  Polynomial.monic_X_pow_add (quadQ_low K a b c κ)

theorem quadQ_natDegree (K a b c κ : ℚ) : (quadQ K a b c κ).natDegree = 2 := by
  unfold quadQ
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [Polynomial.degree_X_pow]
    exact quadQ_low K a b c κ

theorem eval_quadQ (K a b c κ x : ℚ) (s : Fin 2 → ℚ) :
    Polynomial.eval x (Polynomial.map (eval s) (quadQ K a b c κ)) =
      x ^ 2 - (K * s 0 * s 1 + a) * x + (s 0 ^ 2 + s 1 ^ 2 - b * s 0 - c * s 1 - κ) := by
  simp [quadQ, polyB, polyC]
  ring

theorem eval_split (g : MvPolynomial (Fin 3) ℚ) (q : Fin 3 → ℚ) :
    eval q g = Polynomial.eval (q 0) (Polynomial.map (eval ![q 1, q 2]) (finSuccEquiv ℚ 2 g)) := by
  rw [← eval_eq_eval_mv_eval']
  refine congrArg (fun v => eval v g) ?_
  funext i
  fin_cases i <;> rfl

theorem cubic_reduce (g : MvPolynomial (Fin 3) ℚ) (K a b c κ : ℚ) :
    ∃ r0 r1 : MvPolynomial (Fin 2) ℚ, ∀ q : Fin 3 → ℚ, mk K a b c q = κ →
      eval q g = eval ![q 1, q 2] r1 * q 0 + eval ![q 1, q 2] r0 := by
  set G := finSuccEquiv ℚ 2 g with hG
  set Q := quadQ K a b c κ with hQdef
  have hQ : Q.Monic := quadQ_monic K a b c κ
  have hQ1 : Q ≠ 1 := by
    intro h1
    have := quadQ_natDegree K a b c κ
    rw [← hQdef, h1, Polynomial.natDegree_one] at this
    exact absurd this (by norm_num)
  set R := Polynomial.modByMonic G Q with hRdef
  have hR : R.natDegree ≤ 1 := by
    have h1 : R.natDegree < Q.natDegree := Polynomial.natDegree_modByMonic_lt G hQ hQ1
    have h2 : Q.natDegree = 2 := quadQ_natDegree K a b c κ
    omega
  refine ⟨R.coeff 0, R.coeff 1, fun q hq => ?_⟩
  have hsplit : G = R + Q * Polynomial.divByMonic G Q := (Polynomial.modByMonic_add_div G Q).symm
  have hRform := Polynomial.eq_X_add_C_of_natDegree_le_one hR
  have hQev : Polynomial.eval (q 0) (Polynomial.map (eval ![q 1, q 2]) Q) = 0 := by
    rw [hQdef, eval_quadQ]
    unfold mk at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hq
  rw [eval_split, ← hG, hsplit, Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul,
    Polynomial.eval_mul, hQev, zero_mul, add_zero, hRform]
  simp

/-- A quadratic with leading coefficient at least one is positive far to the right. -/
theorem quad_pos (A B C x : ℚ) (hA : 1 ≤ A) (hx : |B| + |C| + 1 ≤ x) :
    0 < A * x ^ 2 + B * x + C := by
  have hx1 : 1 ≤ x := by linarith [abs_nonneg B, abs_nonneg C]
  have h1 : 0 ≤ (A - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h2 : 0 ≤ (B + |B|) * x := mul_nonneg (by linarith [neg_abs_le B]) (by linarith)
  have h3 : 0 ≤ |C| * (x - 1) := mul_nonneg (abs_nonneg C) (by linarith)
  have h4 : 0 ≤ C + |C| := by linarith [neg_abs_le C]
  have h5 : 0 < x * (x - |B| - |C|) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Away from a bounded region the discriminant is negative, so both remainders vanish. -/
theorem rem_zero_of_disc (r0 r1 B C : ℚ) (hneg : 0 < 4 * C - B ^ 2)
    (h : r0 ^ 2 + B * r0 * r1 + C * r1 ^ 2 = 0) : r1 = 0 ∧ r0 = 0 := by
  have h4 : (2 * r0 + B * r1) ^ 2 + (4 * C - B ^ 2) * r1 ^ 2 = 0 := by linear_combination 4 * h
  have ha : 0 ≤ (2 * r0 + B * r1) ^ 2 := sq_nonneg _
  have hb : 0 ≤ (4 * C - B ^ 2) * r1 ^ 2 := mul_nonneg hneg.le (sq_nonneg _)
  have hb0 : (4 * C - B ^ 2) * r1 ^ 2 = 0 := by linarith
  have hr1 : r1 = 0 := by
    rcases mul_eq_zero.1 hb0 with h0 | h0
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.1 h0
  refine ⟨hr1, ?_⟩
  subst hr1
  have : (2 * r0) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

theorem markov_dense (g : MvPolynomial (Fin 3) ℚ) (K a b c κ : ℚ)
    (Dset : Set (Fin 3 → ℚ)) (hD : ∀ q ∈ Dset, mk K a b c q = κ ∧ eval q g = 0)
    (Y : Set ℚ) (hY : Y.Infinite)
    (hX : ∀ y ∈ Y, {x : ℚ | ∃ q ∈ Dset, q 1 = x ∧ q 2 = y}.Infinite) :
    ∀ q : Fin 3 → ℚ, mk K a b c q = κ → eval q g = 0 := by
  obtain ⟨r0, r1, hr⟩ := cubic_reduce g K a b c κ
  set Ψ : MvPolynomial (Fin 2) ℚ := r0 ^ 2 + polyB K a * r0 * r1 + polyC b c κ * r1 ^ 2 with hΨdef
  have hΨev : ∀ x y : ℚ, eval ![x, y] Ψ =
      eval ![x, y] r0 ^ 2 + (K * x * y + a) * eval ![x, y] r0 * eval ![x, y] r1
        + (x ^ 2 + y ^ 2 - b * x - c * y - κ) * eval ![x, y] r1 ^ 2 := by
    intro x y
    simp [hΨdef, polyB, polyC]
  have hΨ : Ψ = 0 := by
    apply plane_zero Ψ Y hY
    intro y hy
    apply (hX y hy).mono
    rintro x ⟨q, hq, rfl, rfl⟩
    obtain ⟨hm, hg⟩ := hD q hq
    have e1 := hr q hm
    rw [hg] at e1
    show eval ![q 1, q 2] Ψ = 0
    rw [hΨev]
    unfold mk at hm
    linear_combination (eval ![q 1, q 2] r0 - eval ![q 1, q 2] r1 * q 0
      + (K * q 1 * q 2 + a) * eval ![q 1, q 2] r1) * (-e1) + (eval ![q 1, q 2] r1) ^ 2 * hm
  have hreg : ∀ y ∈ Set.Ioo (0 : ℚ) (1 / (|K| + 1)), ∀ x : ℚ,
      |-(4 * b + 2 * K * a * y)| + |4 * y ^ 2 - 4 * c * y - 4 * κ - a ^ 2| + 1 ≤ x →
      eval ![x, y] r1 = 0 ∧ eval ![x, y] r0 = 0 := by
    intro y hy x hx
    have hK1 : 0 < |K| + 1 := by positivity
    have hyK : y * (|K| + 1) < 1 := (lt_div_iff₀ hK1).1 hy.2
    have hKy : |K| * y < 1 := by nlinarith [hy.1]
    have hKy0 : 0 ≤ |K| * y := mul_nonneg (abs_nonneg K) hy.1.le
    have hK2 : K ^ 2 * y ^ 2 < 1 := by
      have : K ^ 2 * y ^ 2 = (|K| * y) ^ 2 := by rw [mul_pow, sq_abs]
      rw [this]; nlinarith
    have hpos := quad_pos (4 - K ^ 2 * y ^ 2) (-(4 * b + 2 * K * a * y))
      (4 * y ^ 2 - 4 * c * y - 4 * κ - a ^ 2) x (by linarith) hx
    have h0 : eval ![x, y] Ψ = 0 := by rw [hΨ, map_zero]
    rw [hΨev] at h0
    apply rem_zero_of_disc _ _ (K * x * y + a) (x ^ 2 + y ^ 2 - b * x - c * y - κ)
    · nlinarith [hpos]
    · linear_combination h0
  have hr1 : r1 = 0 := by
    apply plane_zero r1 _ (Set.Ioo_infinite (by positivity : (0 : ℚ) < 1 / (|K| + 1)))
    intro y hy
    apply (Set.Ioi_infinite (|-(4 * b + 2 * K * a * y)| + |4 * y ^ 2 - 4 * c * y - 4 * κ - a ^ 2| + 1)).mono
    intro x hx
    exact (hreg y hy x (le_of_lt hx)).1
  have hr0 : r0 = 0 := by
    apply plane_zero r0 _ (Set.Ioo_infinite (by positivity : (0 : ℚ) < 1 / (|K| + 1)))
    intro y hy
    apply (Set.Ioi_infinite (|-(4 * b + 2 * K * a * y)| + |4 * y ^ 2 - 4 * c * y - 4 * κ - a ^ 2| + 1)).mono
    intro x hx
    exact (hreg y hy x (le_of_lt hx)).2
  intro q hq
  rw [hr q hq, hr1, hr0]
  simp

end SurfaceSpecializationDensity
