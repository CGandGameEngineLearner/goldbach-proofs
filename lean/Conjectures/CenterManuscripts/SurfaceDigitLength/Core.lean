import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Target
import Conjectures.CenterManuscripts.SurfaceDigitLength.Digits

/-!
Assembly of the task from an abstract integer-point interface `DigitCore`.

`DigitCore W` packages what the manuscript (Zhu, Cubic surfaces, section 3:
Lemma orbit25, Lemma lift25, Lemma growth25 and the shear (shear25)) proves about the
sheared cubic `P(T, e; x, y, z)` with coefficients in `ℤ[T, e]`:

* `sound` : every integer zero at an integer `T ≥ T0` has `z ≥ 1`, and either `W e`, or the
  orbit word has some length `n` with `T ≤ C (1 + e + n) ^ r` (the word is not exact, Lemma
  lift25) and `T ^ n ≤ T ^ C2 * z ^ C2` (the growth bound (n25)).
* `complete` : for `W e`, exact words of any length give integer families in `T` with
  `z ≥ T ^ M`, `z` nondecreasing in `T` on integers `≥ T0`, and `z` polynomially bounded.

The substitution `T = b + C' (1 + e + t ^ 2) ^ r` replaces the manuscript choice
`T = (C4 + e + b + t ^ 2) ^ A`; it is triangular in `b`, which makes the coefficient map
visibly injective, and it still dominates `C (1 + e + n) ^ r` along `n ≤ C2 (1 + |t|)`.
-/

namespace SurfaceDigitLength

open MvPolynomial

/-- Evaluation of a cubic with coefficients in `ℤ[T, e]` (`X 0 = T`, `X 1 = e`). -/
noncomputable def evP (P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)) (T e x y z : ℤ) : ℤ :=
  MvPolynomial.eval₂ (MvPolynomial.eval ![T, e]) ![x, y, z] P

/-- Abstract output of section 3 of the manuscript, for one r.e. complete set `W`. -/
def DigitCore (W : ℕ → Prop) : Prop :=
  ∃ (P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)) (T0 C r C2 : ℕ),
    P.totalDegree = 3 ∧ 2 ≤ T0 ∧
    (∀ (e : ℕ) (T x y z : ℤ), (T0 : ℤ) ≤ T → evP P T e x y z = 0 →
      1 ≤ z ∧ (W e ∨ ∃ n : ℕ, T ≤ (C : ℤ) * (1 + e + n) ^ r ∧ T ^ n ≤ T ^ C2 * z ^ C2)) ∧
    (∀ e : ℕ, W e → ∀ M : ℕ, ∃ (X Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
      evP P T e (X T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
        Z T ≤ (c : ℤ) * T ^ k)

/-- The value of `T` at `(e, b, t)`. -/
def Tv (C' r : ℕ) (e b : ℕ) (t : ℤ) : ℤ := (b : ℤ) + (C' : ℤ) * (1 + (e : ℤ) + t ^ 2) ^ r

/-- The polynomial `T = b + C' (1 + e + t ^ 2) ^ r` in the variables `(e, b, t)`. -/
noncomputable def Tpoly (C' r : ℕ) : MvPolynomial (Fin 3) ℤ :=
  X 1 + MvPolynomial.C (C' : ℤ) * (1 + X 0 + X 2 ^ 2) ^ r

/-- Coefficient map `ℤ[T, e] → ℤ[e, b, t]`. -/
noncomputable def phi (C' r : ℕ) : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![Tpoly C' r, X 0]

/-- A left inverse of `phi`. -/
noncomputable def psi (C' r : ℕ) : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![X 1, X 0 - MvPolynomial.C (C' : ℤ) * (1 + X 1) ^ r, 0]

lemma psi_comp_phi (C' r : ℕ) : (psi C' r).comp (phi C' r) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [psi, phi]
  · intro i
    fin_cases i
    · simp [psi, phi, Tpoly]
    · simp [psi, phi]

lemma phi_injective (C' r : ℕ) : Function.Injective (phi C' r) := by
  intro p q h
  have h2 := congrArg (psi C' r) h
  have e1 : ∀ s, (psi C' r) (phi C' r s) = s := fun s => by
    rw [← RingHom.comp_apply, psi_comp_phi]
    rfl
  rwa [e1, e1] at h2

lemma totalDegree_map_phi (C' r : ℕ) (P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)) :
    (MvPolynomial.map (phi C' r) P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (phi_injective C' r)]

lemma eval_comp_phi (C' r e b : ℕ) (t : ℤ) :
    (MvPolynomial.eval ![(e : ℤ), (b : ℤ), t]).comp (phi C' r) =
      MvPolynomial.eval ![Tv C' r e b t, (e : ℤ)] := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [phi]
  · intro i
    fin_cases i
    · simp [phi, Tpoly, Tv]
    · simp [phi]

lemma eval_map_phi (C' r e b : ℕ) (P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ))
    (t x y z : ℤ) :
    MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), t]) ![x, y, z]
        (MvPolynomial.map (phi C' r) P) = evP P (Tv C' r e b t) e x y z := by
  rw [MvPolynomial.eval₂_map, eval_comp_phi]
  rfl

lemma Tv_ge (C' r e b : ℕ) (t : ℤ) : (b : ℤ) + C' ≤ Tv C' r e b t := by
  unfold Tv
  have h1 : (1 : ℤ) ≤ 1 + (e : ℤ) + t ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : (1 : ℤ) ≤ (1 + (e : ℤ) + t ^ 2) ^ r := one_le_pow₀ h1
  have h3 : (0 : ℤ) ≤ (C' : ℤ) := by positivity
  nlinarith

lemma natAbs_le_sq (t : ℤ) : (t.natAbs : ℤ) ≤ t ^ 2 := by
  have h : t ^ 2 = ((t.natAbs : ℤ)) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  rw [h]
  have : (t.natAbs : ℤ) ≤ (t.natAbs : ℤ) ^ 2 := by
    rcases Nat.eq_zero_or_pos t.natAbs with h0 | h0
    · rw [h0]; norm_num
    · have : (1 : ℤ) ≤ (t.natAbs : ℤ) := by exact_mod_cast h0
      nlinarith
  exact this

/-- Soundness of the digit test: a zero with `dig b z ≤ |t|` forces `W e`. -/
lemma sound_digit {W : ℕ → Prop} {P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)}
    {T0 C r C2 : ℕ}
    (hsound : ∀ (e : ℕ) (T x y z : ℤ), (T0 : ℤ) ≤ T → evP P T e x y z = 0 →
      1 ≤ z ∧ (W e ∨ ∃ n : ℕ, T ≤ (C : ℤ) * (1 + e + n) ^ r ∧ T ^ n ≤ T ^ C2 * z ^ C2))
    (hT0 : 2 ≤ T0) (e b : ℕ) (hb : 2 ≤ b) (t x y z : ℤ)
    (hdz : dig b z ≤ t.natAbs)
    (hev : evP P (Tv (C * (C2 + 1) ^ r + T0) r e b t) e x y z = 0) : W e := by
  set C' := C * (C2 + 1) ^ r + T0 with hC'
  set T := Tv C' r e b t with hT
  have hTge := Tv_ge C' r e b t
  have hT0le : (T0 : ℤ) ≤ T := by
    have : (T0 : ℤ) ≤ (C' : ℤ) := by rw [hC']; push_cast; nlinarith [Nat.zero_le (C * (C2 + 1) ^ r)]
    have : (0 : ℤ) ≤ (b : ℤ) := by positivity
    linarith
  obtain ⟨hz1, hW | ⟨n, hn1, hn2⟩⟩ := hsound e T x y z hT0le hev
  · exact hW
  exfalso
  have hbT : (b : ℤ) ≤ T := by
    have : (0 : ℤ) ≤ (C' : ℤ) := by positivity
    linarith
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hT1 : (1 : ℤ) < T := by
    have : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    linarith
  have hzlt : z < (b : ℤ) ^ dig b z := lt_pow_dig hb (by omega)
  have hzle : z ≤ T ^ t.natAbs := by
    have h1 : (b : ℤ) ^ dig b z ≤ (b : ℤ) ^ t.natAbs := pow_le_pow_right₀ hb1 hdz
    have h2 : (b : ℤ) ^ t.natAbs ≤ T ^ t.natAbs := pow_le_pow_left₀ (by positivity) hbT _
    linarith
  have hpow : T ^ n ≤ T ^ (C2 + t.natAbs * C2) := by
    have h1 : z ^ C2 ≤ (T ^ t.natAbs) ^ C2 := pow_le_pow_left₀ (by omega) hzle _
    have h2 : (0 : ℤ) ≤ T ^ C2 := by positivity
    calc T ^ n ≤ T ^ C2 * z ^ C2 := hn2
      _ ≤ T ^ C2 * (T ^ t.natAbs) ^ C2 := mul_le_mul_of_nonneg_left h1 h2
      _ = T ^ (C2 + t.natAbs * C2) := by rw [← pow_mul, ← pow_add]
  have hn : n ≤ C2 + t.natAbs * C2 := (pow_le_pow_iff_right₀ hT1).mp hpow
  set u : ℤ := 1 + (e : ℤ) + t ^ 2 with hu
  have hu1 : (1 : ℤ) ≤ u := by rw [hu]; nlinarith [sq_nonneg t]
  have habs := natAbs_le_sq t
  have hlin : (1 + (e : ℤ) + n) ≤ ((C2 : ℤ) + 1) * u := by
    have : (n : ℤ) ≤ C2 + t.natAbs * C2 := by exact_mod_cast hn
    have hC2 : (0 : ℤ) ≤ C2 := by positivity
    have he : (0 : ℤ) ≤ e := by positivity
    rw [hu]
    nlinarith
  have hpowr : (1 + (e : ℤ) + n) ^ r ≤ (((C2 : ℤ) + 1) * u) ^ r :=
    pow_le_pow_left₀ (by positivity) hlin _
  have hur : (0 : ℤ) ≤ u ^ r := by positivity
  have hTval : T = (b : ℤ) + (C' : ℤ) * u ^ r := by rw [hT, Tv]
  have hC'v : (C' : ℤ) = (C : ℤ) * ((C2 : ℤ) + 1) ^ r + T0 := by rw [hC']; push_cast; ring
  have hCnn : (0 : ℤ) ≤ C := by positivity
  have key : T ≤ (C : ℤ) * ((C2 : ℤ) + 1) ^ r * u ^ r := by
    calc T ≤ (C : ℤ) * (1 + e + n) ^ r := hn1
      _ ≤ (C : ℤ) * (((C2 : ℤ) + 1) * u) ^ r := mul_le_mul_of_nonneg_left hpowr hCnn
      _ = (C : ℤ) * ((C2 : ℤ) + 1) ^ r * u ^ r := by rw [mul_pow]; ring
  have hT0pos : (2 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hbpos : (0 : ℤ) ≤ (b : ℤ) := by positivity
  rw [hTval, hC'v] at key
  nlinarith

end SurfaceDigitLength
