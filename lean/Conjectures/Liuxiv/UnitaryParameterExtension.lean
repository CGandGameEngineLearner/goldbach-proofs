module

public import Mathlib

/-!
# Unitary parameter extension across an index-two subgroup

Source: Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1, Theorem 6.4(1), pp. 115–117, especially the extension
and sign argument on p. 116. Project task T000014 was proposed by wanyank
in GitHub PR #15788.

The formulas use zero-based matrix indices and right coset representatives
`h * s`. The conjugacy proof uses polynomial square roots in the centralizer.
It does not assume irreducibility or semisimplicity.

## From a representative to an extension

Choose `D : CosetData H` with `CosetData.ofRepresentative`. For a fixed
restriction `r`, the forward map of `extensionEquiv D r` sends `P` to
the matrix `(P(s) J)⁻¹`. Its inverse sends `B` to the extension with value
`r(h) B⁻¹ J⁻¹` on `h * s`. The type `Extension r` is independent of `D`.
For the representative `h₀ * s`, `pairing_shift` gives `B r(h₀)⁻¹`.

## Conjugacy for a fixed restriction

By `intertwines_iff`, the change of basis must commute with every `r(h)`
and carry the pairing of the second extension to that of the first.
For pairings `B` and `C`, the ratio `T = C⁻¹ B` commutes with the restriction
and satisfies `Tᵀ C = C T`. A polynomial square root of `T` has the same two
properties, so it supplies the required isometry even for repeated roots.
Use `exists_conjugacy` for existence and `stabilizer_iff` for the case of
a single extension.

The continuity, coefficient and ramification results are separate
consequences for any extension. They require no choice of an isometry.
-/

public section

namespace Liuxiv.UnitaryParameterExtension

open scoped Matrix

/-- The coefficient matrices, indexed starting at zero. -/
abbrev M (k : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) k

variable {k Γ : Type*} [Field k] [Group Γ] {n : ℕ} {H : Subgroup Γ}

private theorem inv_mul_mat {A : M k n} (h : IsUnit A) : A⁻¹ * A = 1 :=
  A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp h)

private theorem mul_inv_mat {A : M k n} (h : IsUnit A) : A * A⁻¹ = 1 :=
  A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp h)

private theorem inv_inv_mat {A : M k n} (h : IsUnit A) : A⁻¹⁻¹ = A :=
  Matrix.inv_eq_right_inv (inv_mul_mat h)

private theorem inv_unit {A : M k n} (h : IsUnit A) : IsUnit A⁻¹ :=
  Matrix.isUnit_nonsing_inv_iff.mpr h

private theorem trans_unit {A : M k n} (h : IsUnit A) : IsUnit Aᵀ :=
  A.isUnit_transpose.mpr h

section SquareRoots

open Polynomial

variable [CharZero k] [IsAlgClosed k]

/- Lift a square root modulo f across one more linear factor. At a repeated
root the correction is linear with nonzero coefficient 2 * p(a). -/
private theorem correction {a b c d : k} (ha : a ≠ 0) (h : b ^ 2 - a = c * d) :
    ∃ q : k, d + 2 * b * q + c * q ^ 2 = 0 := by
  by_cases hc : c = 0
  · have hb : b ≠ 0 := by
      intro hb
      simp [hb, hc, ha] at h
    refine ⟨-d / (2 * b), ?_⟩
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hb), hc, zero_mul, add_zero, add_neg_cancel]
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
    let q := (z - b) / c
    have hq : c * q = z - b := mul_div_cancel₀ _ hc
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ hc
    calc
      c * (d + 2 * b * q + c * q ^ 2) = c * d + 2 * b * (c * q) + (c * q) ^ 2 := by ring
      _ = c * 0 := by rw [← h, hq, ← hz]; ring

private theorem lift_root (a : k) (ha : a ≠ 0) (f : k[X]) (p : k[X])
    (hp : f ∣ p ^ 2 - X) : ∃ p' : k[X], (X - C a) * f ∣ p' ^ 2 - X := by
  obtain ⟨g, hg⟩ := hp
  have h : (p.eval a) ^ 2 - a = f.eval a * g.eval a := by
    simpa only [eval_sub, eval_pow, eval_X, eval_mul] using congrArg (eval a) hg
  obtain ⟨q, hq⟩ := correction ha h
  have hd : X - C a ∣ g + 2 * p * C q + f * C q ^ 2 := by
    apply dvd_iff_isRoot.mpr
    simpa [IsRoot] using hq
  obtain ⟨u, hu⟩ := hd
  refine ⟨p + f * C q, u, ?_⟩
  calc
    (p + f * C q) ^ 2 - X =
        (p ^ 2 - X) + f * (2 * p * C q + f * C q ^ 2) := by ring
    _ = f * (g + 2 * p * C q + f * C q ^ 2) := by rw [hg]; ring
    _ = (X - C a) * f * u := by rw [hu]; ring

private theorem root_mod_product (s : Multiset k)
    (hs : ((s.map fun a => X - C a).prod).eval 0 ≠ 0) :
    ∃ p : k[X], (s.map fun a => X - C a).prod ∣ p ^ 2 - X := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hs ⊢
    rw [eval_mul, eval_sub, eval_X, eval_C] at hs
    obtain ⟨p, hp⟩ := ih (right_ne_zero_of_mul hs)
    exact lift_root a (by simpa using left_ne_zero_of_mul hs) _ p hp

/-- An invertible matrix has a square root obtained by evaluating a polynomial.
Repeated eigenvalues are allowed. -/
theorem polynomial_square_root (D : M k n) (hD : IsUnit D) :
    ∃ p : k[X], (aeval D p) ^ 2 = D := by
  have hf : D.charpoly.eval 0 ≠ 0 := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (D.isUnit_iff_isUnit_det.mp hD).ne_zero
  have hp : ∃ p : k[X], D.charpoly ∣ p ^ 2 - X := by
    rw [(IsAlgClosed.splits D.charpoly).eq_prod_roots_of_monic D.charpoly_monic] at hf ⊢
    exact root_mod_product _ hf
  obtain ⟨p, u, hu⟩ := hp
  refine ⟨p, sub_eq_zero.mp ?_⟩
  simpa only [map_sub, map_pow, aeval_X, map_mul, Matrix.aeval_self_charpoly, zero_mul]
    using congrArg (aeval D) hu

end SquareRoots

section PolynomialIdentities

open Polynomial

private theorem eval_selfadjoint (D B : M k n) (h : Dᵀ * B = B * D) (p : k[X]) :
    (aeval D p)ᵀ * B = B * aeval D p := by
  rw [aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_smul, Matrix.transpose_pow, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun X => p.coeff i • X)
    (((show SemiconjBy B D Dᵀ from h.symm).pow_right i).symm)

private theorem eval_commutes (D A : M k n) (h : D * A = A * D) (p : k[X]) :
    aeval D p * A = A * aeval D p := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun X => p.coeff i • X) ((show Commute D A from h).pow_left i).eq

end PolynomialIdentities

/-- The sign in the unitary involution. -/
abbrev ε (k : Type*) [Field k] (n : ℕ) : k := (-1 : k) ^ (n - 1)

/-- The antidiagonal form in zero-based indexing. -/
abbrev J (k : Type*) [Field k] (n : ℕ) : M k n :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then (-1 : k) ^ i.val else 0

theorem J_apply (i j : Fin n) :
    J k n i j = if i.val + j.val + 1 = n then (-1 : k) ^ i.val else 0 := rfl

theorem ε_mul_self (k : Type*) [Field k] (n : ℕ) : ε k n * ε k n = 1 := by
  rw [ε, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem transpose_J (k : Type*) [Field k] (n : ℕ) :
    (J k n)ᵀ = ε k n • J k n := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, J_apply, J_apply]
  by_cases h : i.val + j.val + 1 = n
  · rw [ite_eq_left h, ite_eq_left (show j.val + i.val + 1 = n by omega), ε,
      show n - 1 = j.val + i.val by omega, pow_add, mul_assoc, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, mul_one]
  · rw [ite_eq_right h, ite_eq_right (show j.val + i.val + 1 ≠ n by omega), mul_zero]

theorem J_mul_J (k : Type*) [Field k] (n : ℕ) :
    J k n * J k n = ε k n • (1 : M k n) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Finset.sum_eq_single i.rev]
  · have h : i.val + i.rev.val + 1 = n := by rw [Fin.val_rev]; omega
    rw [J_apply, J_apply, ite_eq_left h]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (show i.rev.val + i.val + 1 = n by omega), ite_eq_left rfl, mul_one,
        ← pow_add, ε, show i.val + i.rev.val = n - 1 by omega]
    · rw [ite_eq_right (show i.rev.val + j.val + 1 ≠ n by omega), ite_eq_right hij,
        mul_zero, mul_zero]
  · intro l _ hl
    rw [J_apply, ite_eq_right (show i.val + l.val + 1 ≠ n by
      intro h
      apply hl
      ext
      rw [Fin.val_rev]
      omega), zero_mul]
  · simp

theorem J_mul_transpose (k : Type*) [Field k] (n : ℕ) : J k n * (J k n)ᵀ = 1 := by
  rw [transpose_J, Matrix.mul_smul, J_mul_J, smul_smul, ε_mul_self, one_smul]

theorem J_isUnit (k : Type*) [Field k] (n : ℕ) : IsUnit (J k n) :=
  (J k n).isUnit_iff_isUnit_det.mpr
    (Matrix.isUnit_det_of_right_inverse (J_mul_transpose k n))

theorem inv_J (k : Type*) [Field k] (n : ℕ) : (J k n)⁻¹ = (J k n)ᵀ :=
  Matrix.inv_eq_right_inv (J_mul_transpose k n)

/-- The involution is stated only on units, even though the formula is total. -/
noncomputable abbrev theta (A : M k n) : M k n := J k n * A⁻¹ᵀ * (J k n)⁻¹

theorem theta_isUnit {A : M k n} (h : IsUnit A) : IsUnit (theta A) :=
  ((J_isUnit k n).mul (trans_unit (inv_unit h))).mul (inv_unit (J_isUnit k n))

theorem theta_one : theta (1 : M k n) = 1 := by
  rw [theta, Matrix.inv_eq_right_inv (one_mul (1 : M k n)), Matrix.transpose_one,
    mul_one, mul_inv_mat (J_isUnit k n)]

theorem theta_mul (A B : M k n) : theta (A * B) = theta A * theta B := by
  unfold theta
  rw [Matrix.mul_inv_rev, Matrix.transpose_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_assoc (_ * _) (J k n)⁻¹ (J k n), inv_mul_mat (J_isUnit k n), mul_one]

theorem theta_theta {A : M k n} (h : IsUnit A) : theta (theta A) = A := by
  unfold theta
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_mat (J_isUnit k n),
    Matrix.transpose_nonsing_inv A, inv_inv_mat (trans_unit h), Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, inv_J, Matrix.transpose_transpose,
    ← mul_assoc, ← mul_assoc, J_mul_J, Matrix.smul_mul, one_mul,
    Matrix.smul_mul, transpose_J, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
    ε_mul_self, one_smul, mul_assoc, J_mul_J, Matrix.mul_smul, mul_one,
    smul_smul, ε_mul_self, one_smul]

/-- The multiplicative automorphism of the group of invertible matrices. -/
noncomputable abbrev thetaAut (k : Type*) [Field k] (n : ℕ) : MulAut (M k n)ˣ where
  toFun X := (theta_isUnit X.isUnit).unit
  invFun X := (theta_isUnit X.isUnit).unit
  left_inv X := Units.ext (theta_theta X.isUnit)
  right_inv X := Units.ext (theta_theta X.isUnit)
  map_mul' X Y := Units.ext (theta_mul (X : M k n) (Y : M k n))

theorem thetaAut_apply (X : (M k n)ˣ) :
    (thetaAut k n X : M k n) = theta (X : M k n) := rfl

theorem thetaAut_involutive (k : Type*) [Field k] (n : ℕ) :
    Function.Involutive (thetaAut k n) :=
  fun X => Units.ext (theta_theta X.isUnit)

/-- Coset data with both structure constants fixed by their values in Γ.
The constructor `CosetData.ofRepresentative` recovers them from the cover. -/
structure CosetData (H : Subgroup Γ) where
  s : Γ
  outside : s ∉ H
  cover : ∀ γ : Γ, γ ∈ H ∨ γ * s⁻¹ ∈ H
  τ : H →* H
  u : H
  coe_τ : ∀ h : H, (τ h : Γ) = s * h * s⁻¹
  coe_u : (u : Γ) = s ^ 2

namespace CosetData

theorem mul_outside {s : Γ} (hs : s ∉ H) (h : H) : (h : Γ) * s ∉ H := by
  intro hmem
  exact hs (by simpa using H.mul_mem (H.inv_mem h.property) hmem)

theorem conj_mem {s : Γ} (hs : s ∉ H) (hc : ∀ γ : Γ, γ ∈ H ∨ γ * s⁻¹ ∈ H)
    (h : H) : s * h * s⁻¹ ∈ H := by
  apply (hc (s * h)).resolve_left
  intro hmem
  exact hs (by simpa using H.mul_mem hmem (H.inv_mem h.property))

/-- No extra normality, action or square data are needed as hypotheses. -/
abbrev ofRepresentative (H : Subgroup Γ) (s : Γ) (hs : s ∉ H)
    (hc : ∀ γ : Γ, γ ∈ H ∨ γ * s⁻¹ ∈ H) : CosetData H where
  s := s
  outside := hs
  cover := hc
  τ :=
    { toFun := fun h => ⟨s * h * s⁻¹, conj_mem hs hc h⟩
      map_one' := Subtype.ext (by change s * (1 : Γ) * s⁻¹ = 1; simp)
      map_mul' := fun h h' => Subtype.ext (by
        change s * ((h : Γ) * h') * s⁻¹ = s * h * s⁻¹ * (s * h' * s⁻¹)
        group) }
  u := ⟨s ^ 2, (hc (s ^ 2)).resolve_right (by simpa [sq] using hs)⟩
  coe_τ _ := rfl
  coe_u := rfl

variable (D : CosetData H)

theorem cases {C : Γ → Prop} (inside : ∀ h : H, C h) (outside : ∀ h : H, C (h * D.s))
    (γ : Γ) : C γ := by
  rcases D.cover γ with h | h
  · exact inside ⟨γ, h⟩
  · simpa using outside ⟨γ * D.s⁻¹, h⟩

theorem mul_s_left (h : H) : D.s * (h : Γ) = D.τ h * D.s := by rw [D.coe_τ]; group

theorem mul_coset_mem (h l : H) :
    ((h : Γ) * D.s) * l = ↑(h * D.τ l) * D.s := by
  rw [mul_assoc, D.mul_s_left, Subgroup.coe_mul, mul_assoc]

theorem mul_coset_coset (h l : H) :
    ((h : Γ) * D.s) * (l * D.s) = ↑(h * D.τ l * D.u) := by
  rw [← mul_assoc, D.mul_coset_mem, Subgroup.coe_mul _ (h * D.τ l) D.u, D.coe_u, sq, mul_assoc]

/-- Replace s by h₀s. Both the conjugation and the square are recomputed. -/
abbrev shift (h₀ : H) : CosetData H :=
  ofRepresentative H (h₀ * D.s) (mul_outside D.outside h₀) fun γ => by
    rcases D.cover γ with h | h
    · exact Or.inl h
    · right
      rw [mul_inv_rev, ← mul_assoc]
      exact H.mul_mem h (H.inv_mem h₀.property)

theorem shift_s (h₀ : H) : (D.shift h₀).s = h₀ * D.s := rfl

theorem shift_τ (h₀ h : H) : (D.shift h₀).τ h = h₀ * D.τ h * h₀⁻¹ := by
  apply Subtype.ext
  rw [(D.shift h₀).coe_τ, D.shift_s, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    D.coe_τ]
  group

theorem shift_u (h₀ : H) : (D.shift h₀).u = h₀ * D.τ h₀ * D.u := by
  apply Subtype.ext
  rw [(D.shift h₀).coe_u, D.shift_s, sq, D.mul_coset_coset]

end CosetData

/-- Action on coefficients of a parameter, trivial on H. -/
noncomputable abbrev act (H : Subgroup Γ) (γ : Γ) (A : M k n) : M k n := by
  classical
  exact if γ ∈ H then A else theta A

theorem act_mem {γ : Γ} (h : γ ∈ H) (A : M k n) : act H γ A = A := by
  classical
  exact ite_eq_left h

theorem act_outside {γ : Γ} (h : γ ∉ H) (A : M k n) : act H γ A = theta A := by
  classical
  exact ite_eq_right h

theorem act_isUnit (H : Subgroup Γ) (γ : Γ) {A : M k n} (h : IsUnit A) :
    IsUnit (act H γ A) := by
  by_cases hγ : γ ∈ H
  · rwa [act_mem hγ]
  · rw [act_outside hγ]
    exact theta_isUnit h

theorem act_mul (H : Subgroup Γ) (γ : Γ) (A B : M k n) :
    act H γ (A * B) = act H γ A * act H γ B := by
  by_cases hγ : γ ∈ H
  · simp only [act_mem hγ]
  · simp only [act_outside hγ, theta_mul]

theorem mul_act (D : CosetData H) (γ δ : Γ) {A : M k n} (h : IsUnit A) :
    act H (γ * δ) A = act H γ (act H δ A) := by
  induction γ using D.cases with
  | inside l =>
    rw [act_mem l.property]
    by_cases hδ : δ ∈ H
    · rw [act_mem hδ, act_mem (H.mul_mem l.property hδ)]
    · have hld : (l : Γ) * δ ∉ H := CosetData.mul_outside hδ l
      rw [act_outside hδ, act_outside hld]
  | outside l =>
    rw [act_outside (CosetData.mul_outside D.outside l)]
    induction δ using D.cases with
    | inside m =>
      rw [act_mem m.property, D.mul_coset_mem, act_outside (CosetData.mul_outside D.outside _)]
    | outside m =>
      rw [act_outside (CosetData.mul_outside D.outside m), theta_theta h, D.mul_coset_coset,
        act_mem (h := (l * D.τ m * D.u).property)]

theorem one_act (H : Subgroup Γ) (A : M k n) : act H 1 A = A :=
  act_mem H.one_mem A

theorem act_one (H : Subgroup Γ) (γ : Γ) : act H γ (1 : M k n) = 1 := by
  by_cases h : γ ∈ H
  · exact act_mem h _
  · rw [act_outside h, theta_one]

/-- The coset rule acts through automorphisms of the unit group. -/
noncomputable abbrev actionHom (D : CosetData H) (k : Type*) [Field k] (n : ℕ) :
    Γ →* MulAut (M k n)ˣ where
  toFun γ :=
    { toFun := fun X => (act_isUnit H γ X.isUnit).unit
      invFun := fun X => (act_isUnit H γ⁻¹ X.isUnit).unit
      left_inv := fun X => Units.ext (by
        change act H γ⁻¹ (act H γ (X : M k n)) = (X : M k n)
        rw [← mul_act D _ _ X.isUnit, inv_mul_cancel, one_act])
      right_inv := fun X => Units.ext (by
        change act H γ (act H γ⁻¹ (X : M k n)) = (X : M k n)
        rw [← mul_act D _ _ X.isUnit, mul_inv_cancel, one_act])
      map_mul' := fun X Y => Units.ext (act_mul H γ (X : M k n) (Y : M k n)) }
  map_one' := MulEquiv.ext (fun X => Units.ext (one_act H (X : M k n)))
  map_mul' γ δ := MulEquiv.ext (fun X => Units.ext (mul_act D γ δ X.isUnit))

theorem actionHom_apply (D : CosetData H) (γ : Γ) (X : (M k n)ˣ) :
    (actionHom D k n γ X : M k n) = act H γ (X : M k n) := rfl

/-- Convert a matrix identity on the nontrivial coset into a pairing identity.
The two specializations are invariance (q = g) and isometry (X = Y). -/
theorem theta_relation_iff {q g X : M k n} (hq : IsUnit q) (hg : IsUnit g) (hX : IsUnit X)
    (Y : M k n) :
    q * theta X = Y * g ↔ Xᵀ * (q * J k n)⁻¹ * Y = (g * J k n)⁻¹ := by
  have hl : Xᵀ * (q * J k n)⁻¹ * (q * theta X) = (J k n)⁻¹ := by
    have ht : q * theta X = q * J k n * X⁻¹ᵀ * (J k n)⁻¹ := by
      rw [theta, ← mul_assoc, ← mul_assoc]
    rw [ht, ← mul_assoc, ← mul_assoc, mul_assoc Xᵀ _ (q * J k n),
      inv_mul_mat (hq.mul (J_isUnit k n)), mul_one, Matrix.transpose_nonsing_inv,
      mul_inv_mat (trans_unit hX), one_mul]
  have hr : (g * J k n)⁻¹ * g = (J k n)⁻¹ := by
    rw [Matrix.mul_inv_rev, mul_assoc, inv_mul_mat hg, mul_one]
  constructor
  · intro h
    apply hg.mul_right_cancel
    rw [mul_assoc (Xᵀ * _) Y g, ← h, hl, hr]
  · intro h
    apply ((trans_unit hX).mul (inv_unit (hq.mul (J_isUnit k n)))).mul_left_cancel
    rw [hl, ← mul_assoc (Xᵀ * _) Y g, h, hr]

/-- The relation at s² is exactly the transpose sign of the pairing. -/
theorem theta_square_iff {g : M k n} (hg : IsUnit g) (Y : M k n) :
    g * theta g = Y ↔
      ((g * J k n)⁻¹)ᵀ = ε k n • (g * J k n)⁻¹ * Y := by
  have hl : ((g * J k n)⁻¹)ᵀ = g⁻¹ᵀ * J k n := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul, inv_J, Matrix.transpose_transpose]
  have ht : g * theta g = g * J k n * g⁻¹ᵀ * (J k n)⁻¹ := by
    rw [theta, ← mul_assoc, ← mul_assoc]
  have h : ((g * J k n)⁻¹)ᵀ = ε k n • ((g * J k n)⁻¹ * (g * theta g)) := by
    rw [hl, ht, ← mul_assoc, ← mul_assoc, inv_mul_mat (hg.mul (J_isUnit k n)),
      one_mul, inv_J, transpose_J, Matrix.mul_smul, smul_smul, ε_mul_self, one_smul]
  rw [h, Matrix.smul_mul]
  constructor
  · intro hY
    rw [hY]
  · intro hY
    apply (inv_unit (hg.mul (J_isUnit k n))).mul_left_cancel
    simpa only [smul_smul, ε_mul_self, one_smul] using
      congrArg (fun Z : M k n => ε k n • Z) hY

/-- The first coordinate of a crossed homomorphism with prescribed restriction. -/
abbrev Extension (r : H →* M k n) :=
  {P : Γ → M k n // (∀ γ, IsUnit (P γ)) ∧ (∀ h : H, P h = r h) ∧
    ∀ γ δ : Γ, P (γ * δ) = P γ * act H γ (P δ)}

/-- Invariant nondegenerate pairings with the prescribed transpose sign. -/
abbrev Pairing (D : CosetData H) (r : H →* M k n) :=
  {B : M k n // IsUnit B ∧ (∀ h, (r h)ᵀ * B * r (D.τ h) = B) ∧
    Bᵀ = ε k n • B * r D.u}

variable {r : H →* M k n} {D : CosetData H}

theorem restriction_isUnit (r : H →* M k n) (h : H) : IsUnit (r h) :=
  (Group.isUnit h).map r

namespace Extension

theorem isUnit (P : Extension r) (γ : Γ) : IsUnit (P.val γ) := P.property.1 γ

theorem restriction (P : Extension r) (h : H) : P.val h = r h := P.property.2.1 h

theorem cocycle (P : Extension r) (γ δ : Γ) :
    P.val (γ * δ) = P.val γ * act H γ (P.val δ) := P.property.2.2 γ δ

theorem mul_mem (P : Extension r) (h : H) (δ : Γ) :
    P.val (h * δ) = r h * P.val δ := by
  rw [P.cocycle, P.restriction h, act_mem h.property]

theorem intertwines_tau (P : Extension r) (D : CosetData H) (h : H) :
    P.val D.s * theta (r h) = r (D.τ h) * P.val D.s := by
  rw [← P.mul_mem, ← D.mul_s_left, P.cocycle, P.restriction, act_outside D.outside]

theorem square (P : Extension r) (D : CosetData H) :
    P.val D.s * theta (P.val D.s) = r D.u := by
  rw [← P.restriction D.u, D.coe_u, sq, P.cocycle, act_outside D.outside]

/-- The pairing attached to P is the inverse of P(s)J, in that order. -/
noncomputable abbrev toPairing (P : Extension r) (D : CosetData H) : Pairing D r :=
  ⟨(P.val D.s * J k n)⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr ((P.isUnit D.s).mul (J_isUnit k n)),
    fun h => (theta_relation_iff (P.isUnit D.s) (P.isUnit D.s) (restriction_isUnit r h)
      (r (D.τ h))).mp (P.intertwines_tau D h),
    (theta_square_iff (P.isUnit D.s) (r D.u)).mp (P.square D)⟩

theorem toPairing_val (P : Extension r) (D : CosetData H) :
    (P.toPairing D).val = (P.val D.s * J k n)⁻¹ := rfl

end Extension

namespace Pairing

theorem isUnit (B : Pairing D r) : IsUnit B.val := B.property.1

theorem invariant (B : Pairing D r) (h : H) :
    (r h)ᵀ * B.val * r (D.τ h) = B.val := B.property.2.1 h

theorem sign (B : Pairing D r) : B.valᵀ = ε k n • B.val * r D.u := B.property.2.2

/-- The only possible value of the extension at s. -/
noncomputable abbrev atRep (B : Pairing D r) : M k n := B.val⁻¹ * (J k n)⁻¹

theorem atRep_isUnit (B : Pairing D r) : IsUnit B.atRep :=
  (inv_unit B.isUnit).mul (inv_unit (J_isUnit k n))

theorem atRep_pairing (B : Pairing D r) : (B.atRep * J k n)⁻¹ = B.val := by
  rw [atRep, mul_assoc, inv_mul_mat (J_isUnit k n), mul_one, inv_inv_mat B.isUnit]

theorem intertwines_tau (B : Pairing D r) (h : H) :
    B.atRep * theta (r h) = r (D.τ h) * B.atRep := by
  rw [theta_relation_iff B.atRep_isUnit B.atRep_isUnit (restriction_isUnit r h),
    B.atRep_pairing]
  exact B.invariant h

theorem square (B : Pairing D r) : B.atRep * theta B.atRep = r D.u := by
  rw [theta_square_iff B.atRep_isUnit, B.atRep_pairing]
  exact B.sign

/-- Evaluate the reconstructed parameter by the two disjoint cosets. -/
noncomputable abbrev extend (B : Pairing D r) (γ : Γ) : M k n := by
  classical
  exact if h : γ ∈ H then r ⟨γ, h⟩ else r ⟨γ * D.s⁻¹, (D.cover γ).resolve_left h⟩ * B.atRep

theorem extend_mem (B : Pairing D r) (h : H) : B.extend h = r h := by
  classical
  unfold extend
  rw [dite_eq_left h.property]

theorem extend_coset (B : Pairing D r) (h : H) : B.extend (h * D.s) = r h * B.atRep := by
  classical
  unfold extend
  rw [dite_eq_right (CosetData.mul_outside D.outside h)]
  congr 2
  apply Subtype.ext
  exact mul_inv_cancel_right _ _

theorem extend_isUnit (B : Pairing D r) (γ : Γ) : IsUnit (B.extend γ) := by
  induction γ using D.cases with
  | inside h => rw [B.extend_mem]; exact restriction_isUnit r h
  | outside h => rw [B.extend_coset]; exact (restriction_isUnit r h).mul B.atRep_isUnit

theorem extend_cocycle (B : Pairing D r) (γ δ : Γ) :
    B.extend (γ * δ) = B.extend γ * act H γ (B.extend δ) := by
  induction γ using D.cases with
  | inside h =>
    rw [B.extend_mem, act_mem h.property]
    induction δ using D.cases with
    | inside l =>
      rw [← Subgroup.coe_mul, B.extend_mem, B.extend_mem, map_mul]
    | outside l =>
      rw [← mul_assoc, ← Subgroup.coe_mul, B.extend_coset, B.extend_coset, map_mul, mul_assoc]
  | outside h =>
    rw [B.extend_coset, act_outside (CosetData.mul_outside D.outside h)]
    induction δ using D.cases with
    | inside l =>
      rw [D.mul_coset_mem, B.extend_coset, B.extend_mem, map_mul, mul_assoc, mul_assoc,
        B.intertwines_tau]
    | outside l =>
      rw [D.mul_coset_coset, B.extend_mem, B.extend_coset, map_mul, map_mul, theta_mul,
        ← mul_assoc, mul_assoc _ B.atRep, B.intertwines_tau,
        ← mul_assoc (r h) (r (D.τ l)) B.atRep,
        mul_assoc _ B.atRep, B.square]

/-- A signed invariant pairing determines an extension of r. -/
noncomputable abbrev toExtension (B : Pairing D r) : Extension r :=
  ⟨B.extend, B.extend_isUnit, B.extend_mem, B.extend_cocycle⟩

theorem toExtension_coset (B : Pairing D r) (h : H) :
    B.toExtension.val (h * D.s) = r h * B.val⁻¹ * (J k n)⁻¹ := by
  rw [mul_assoc]
  exact B.extend_coset h

theorem toExtension_at_s (B : Pairing D r) : B.toExtension.val D.s = B.atRep := by
  change B.extend D.s = B.atRep
  simpa only [Subgroup.coe_one, one_mul, map_one] using B.extend_coset 1

theorem toPairing_toExtension (B : Pairing D r) : B.toExtension.toPairing D = B := by
  apply Subtype.ext
  rw [Extension.toPairing_val, B.toExtension_at_s, B.atRep_pairing]

end Pairing

theorem Extension.toExtension_toPairing (P : Extension r) (D : CosetData H) :
    (P.toPairing D).toExtension = P := by
  apply Subtype.ext
  funext γ
  induction γ using D.cases with
  | inside h => rw [Extension.restriction, Extension.restriction]
  | outside h =>
    rw [Pairing.toExtension_coset, P.toPairing_val,
      inv_inv_mat ((P.isUnit D.s).mul (J_isUnit k n)), mul_assoc,
      mul_assoc, mul_inv_mat (J_isUnit k n), mul_one, P.mul_mem]

/-- Extension–pairing equivalence with the restriction r fixed. -/
noncomputable abbrev extensionEquiv (D : CosetData H) (r : H →* M k n) :
    Extension r ≃ Pairing D r where
  toFun P := P.toPairing D
  invFun B := B.toExtension
  left_inv P := P.toExtension_toPairing D
  right_inv B := B.toPairing_toExtension

theorem extensionEquiv_apply (D : CosetData H) (P : Extension r) :
    (extensionEquiv D r P).val = (P.val D.s * J k n)⁻¹ := rfl

theorem extensionEquiv_symm_coset (B : Pairing D r) (h : H) :
    ((extensionEquiv D r).symm B).val (h * D.s) = r h * B.val⁻¹ * (J k n)⁻¹ :=
  B.toExtension_coset h

/-- Changing the representative changes B by right multiplication. -/
theorem pairing_shift (D : CosetData H) (P : Extension r) (h₀ : H) :
    (P.toPairing (D.shift h₀)).val = (P.toPairing D).val * (r h₀)⁻¹ := by
  rw [Extension.toPairing_val, D.shift_s, P.mul_mem, mul_assoc, Matrix.mul_inv_rev,
    Extension.toPairing_val]

theorem pairing_shift_invariant (D : CosetData H) (P : Extension r) (h₀ h : H) :
    (r h)ᵀ * ((P.toPairing D).val * (r h₀)⁻¹) * r (h₀ * D.τ h * h₀⁻¹) =
      (P.toPairing D).val * (r h₀)⁻¹ := by
  rw [← pairing_shift, ← D.shift_τ]
  exact (P.toPairing (D.shift h₀)).invariant h

theorem pairing_shift_sign (D : CosetData H) (P : Extension r) (h₀ : H) :
    ((P.toPairing D).val * (r h₀)⁻¹)ᵀ =
      ε k n • ((P.toPairing D).val * (r h₀)⁻¹) * r (h₀ * D.τ h₀ * D.u) := by
  rw [← pairing_shift, ← D.shift_u]
  exact (P.toPairing (D.shift h₀)).sign

/-- An intertwiner is an r-equivariant isometry from the pairing for P
to the pairing for Q. -/
theorem intertwines_iff (D : CosetData H) (P Q : Extension r) {x : M k n} (hx : IsUnit x) :
    (∀ γ : Γ, x * P.val γ = Q.val γ * act H γ x) ↔
    (∀ h : H, x * r h = r h * x) ∧
      xᵀ * (Q.toPairing D).val * x = (P.toPairing D).val := by
  have hs : Q.val D.s * theta x = x * P.val D.s ↔
      xᵀ * (Q.toPairing D).val * x = (P.toPairing D).val :=
    theta_relation_iff (Q.isUnit D.s) (P.isUnit D.s) hx x
  constructor
  · intro h
    constructor
    · intro l
      rw [← P.restriction l, h, Q.restriction, P.restriction, act_mem l.property]
    · apply hs.mp
      rw [h D.s, act_outside D.outside]
  · rintro ⟨hc, hi⟩ γ
    induction γ using D.cases with
    | inside l => rw [P.restriction, Q.restriction, act_mem l.property, hc]
    | outside l =>
      rw [P.mul_mem, Q.mul_mem, act_outside (CosetData.mul_outside D.outside l),
        ← mul_assoc, hc, mul_assoc, ← hs.mpr hi, mul_assoc]

/-- The stabilizer is the centralizer of r intersected with the isometry group. -/
theorem stabilizer_iff (D : CosetData H) (P : Extension r) {x : M k n} (hx : IsUnit x) :
    (∀ γ : Γ, x * P.val γ = P.val γ * act H γ x) ↔
    (∀ h : H, x * r h = r h * x) ∧
      xᵀ * (P.toPairing D).val * x = (P.toPairing D).val :=
  intertwines_iff D P P hx

namespace Pairing

private theorem ratio_selfadjoint (B C : Pairing D r) {T : M k n} (ht : C.val * T = B.val) :
    Tᵀ * C.val = B.val := by
  have hs : Tᵀ * C.valᵀ = B.valᵀ := by rw [← Matrix.transpose_mul, ht]
  rw [C.sign, B.sign, ← mul_assoc, Matrix.mul_smul] at hs
  have h := (restriction_isUnit r D.u).mul_right_cancel hs
  simpa only [smul_smul, ε_mul_self, one_smul] using
    congrArg (fun Z : M k n => ε k n • Z) h

private theorem ratio_commutes (B C : Pairing D r) {T : M k n} (ht : Tᵀ * C.val = B.val)
    (h : H) : T * r h = r h * T := by
  have he : Tᵀ * (r h)ᵀ = (r h)ᵀ * Tᵀ := by
    apply C.isUnit.mul_right_cancel
    apply (restriction_isUnit r (D.τ h)).mul_right_cancel
    rw [mul_assoc Tᵀ, mul_assoc Tᵀ, C.invariant, ht, mul_assoc (r h)ᵀ Tᵀ, ht, B.invariant]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose he.symm

/-- Every two pairings for the same restriction are equivariantly isometric.
Use a polynomial square root of C⁻¹B. The sign gives self-adjointness and
invariance gives equivariance. No decomposition of the representation is used. -/
theorem exists_isometry [CharZero k] [IsAlgClosed k] (B C : Pairing D r) :
    ∃ x : M k n, IsUnit x ∧ (∀ h : H, x * r h = r h * x) ∧ xᵀ * C.val * x = B.val := by
  let T := C.val⁻¹ * B.val
  have hu : IsUnit T := (inv_unit C.isUnit).mul B.isUnit
  have ht : C.val * T = B.val := by
    unfold T
    rw [← mul_assoc, mul_inv_mat C.isUnit, one_mul]
  have hs := ratio_selfadjoint B C ht
  obtain ⟨p, hp⟩ := polynomial_square_root T hu
  refine ⟨Polynomial.aeval T p, (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hp.symm ▸ hu),
    fun h => eval_commutes T (r h) (ratio_commutes B C hs h) p, ?_⟩
  rw [eval_selfadjoint T C.val (hs.trans ht.symm), mul_assoc, ← sq, hp, ht]

end Pairing

/-- Conjugacy of extensions with fixed restriction, in the first
coordinates of the semidirect product. -/
theorem exists_intertwiner [CharZero k] [IsAlgClosed k] (D : CosetData H) (P Q : Extension r) :
    ∃ x : M k n, IsUnit x ∧ ∀ γ : Γ, x * P.val γ = Q.val γ * act H γ x := by
  obtain ⟨x, hx, hc, he⟩ := Pairing.exists_isometry (P.toPairing D) (Q.toPairing D)
  exact ⟨x, hx, (intertwines_iff D P Q hx).mpr ⟨hc, he⟩⟩

/-- In particular the two extensions are conjugate, with the inverse acting
on the right after the coset action. -/
theorem exists_conjugacy [CharZero k] [IsAlgClosed k] (D : CosetData H) (P Q : Extension r) :
    ∃ x : M k n, IsUnit x ∧ (∀ h : H, x * r h = r h * x) ∧
      ∀ γ : Γ, Q.val γ = x * P.val γ * (act H γ x)⁻¹ := by
  obtain ⟨x, hx, he⟩ := exists_intertwiner D P Q
  refine ⟨x, hx, ((intertwines_iff D P Q hx).mp he).1, fun γ => ?_⟩
  rw [he, mul_assoc, mul_inv_mat (act_isUnit H γ hx), mul_one]

namespace Extension

open Filter Topology

/-- On a neighborhood of γ we have P(y) = r(yγ⁻¹)P(γ). Only the continuity
of multiplication is needed, not a topology on the inverse of the field. -/
theorem continuous_entries [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace k] [IsTopologicalRing k] (P : Extension r)
    (hH : IsOpen (H : Set Γ)) (hr : ∀ i j, Continuous (fun h : H => r h i j))
    (i j : Fin n) : Continuous (fun γ : Γ => P.val γ i j) := by
  classical
  rw [continuous_iff_continuousAt]
  intro γ
  have ht : ContinuousAt (fun y : Γ => y * γ⁻¹) γ :=
    (continuous_id.mul continuous_const).continuousAt
  have hn : ∀ᶠ y in 𝓝 γ, y * γ⁻¹ ∈ H :=
    ht.eventually (hH.eventually_mem (show γ * γ⁻¹ ∈ H by simp))
  let f : Γ → H := fun y => if hy : y * γ⁻¹ ∈ H then ⟨y * γ⁻¹, hy⟩ else 1
  have hf : ContinuousAt f γ := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ht.congr
    filter_upwards [hn] with y hy
    simp only [Function.comp_apply, f, dite_eq_left hy]
  have hg : Continuous (fun h : H => (r h * P.val γ) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ (fun l _ => (hr i l).mul continuous_const)
  apply (hg.continuousAt.comp hf).congr
  filter_upwards [hn] with y hy
  have he : (f y : Γ) * γ = y := by
    simp only [f, dite_eq_left hy, inv_mul_cancel_right]
  change (r (f y) * P.val γ) i j = P.val y i j
  rw [← P.mul_mem (f y) γ, he]

/-- Adjoin the entries of a single matrix P(s) to the original coefficient
algebra. All other values on the second coset are products with r(h). -/
theorem finite_coefficients {K : Type*} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (P : Extension r) (D : CosetData H) (A : Subalgebra K k) [FiniteDimensional K A]
    (hr : ∀ h : H, ∀ i j, r h i j ∈ A) :
    ∃ B : Subalgebra K k, FiniteDimensional K B ∧ A ≤ B ∧
      ∀ γ : Γ, ∀ i j, P.val γ i j ∈ B := by
  let T := Set.range fun p : Fin n × Fin n => P.val D.s p.1 p.2
  let C := Algebra.adjoin K T
  have : Algebra.IsIntegral K k := Algebra.IsAlgebraic.isIntegral
  have : Module.Finite K C :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  let B := A ⊔ C
  have hA : A ≤ B := le_sup_left
  have hC : C ≤ B := le_sup_right
  refine ⟨B, Subalgebra.finite_sup A C, hA, ?_⟩
  intro γ i j
  induction γ using D.cases with
  | inside h =>
    rw [P.restriction]
    exact hA (hr h i j)
  | outside h =>
    rw [P.mul_mem, Matrix.mul_apply]
    apply B.sum_mem
    intro l _
    exact B.mul_mem (hA (hr h i l)) (hC (Algebra.subset_adjoin ⟨(l, j), rfl⟩))

/-- Inertia indices for the extension form exactly the union of the two
exceptional sets in the restriction criterion. -/
theorem exceptional_eq {ι : Type*} (P : Extension r) (I : ι → Subgroup Γ) :
    {i | ∃ γ : Γ, γ ∈ I i ∧ (γ ∉ H ∨ P.val γ ≠ 1)} =
      {i | ¬ I i ≤ H} ∪ {i | ∃ h : H, (h : Γ) ∈ I i ∧ r h ≠ 1} := by
  ext i
  constructor
  · rintro ⟨γ, hγ, hp⟩
    by_cases h : γ ∈ H
    · right
      refine ⟨⟨γ, h⟩, hγ, ?_⟩
      rw [← P.restriction]
      exact hp.resolve_left (not_not.mpr h)
    · exact Or.inl (fun hle => h (hle hγ))
  · rintro (h | ⟨l, hl, hr⟩)
    · change ¬ I i ≤ H at h
      have hex : ∃ γ : Γ, γ ∈ I i ∧ γ ∉ H := by
        by_contra! h'
        exact h (fun {_} hγ => h' _ hγ)
      obtain ⟨γ, hi, hγ⟩ := hex
      exact ⟨γ, hi, Or.inl hγ⟩
    · refine ⟨l, hl, Or.inr ?_⟩
      rwa [P.restriction]

theorem finite_ramification {ι : Type*} (P : Extension r) (I : ι → Subgroup Γ)
    (hI : {i | ¬ I i ≤ H}.Finite)
    (hr : {i | ∃ h : H, (h : Γ) ∈ I i ∧ r h ≠ 1}.Finite) :
    {i | ∃ γ : Γ, γ ∈ I i ∧ (γ ∉ H ∨ P.val γ ≠ 1)}.Finite := by
  rw [P.exceptional_eq I]
  exact hI.union hr

end Extension


end Liuxiv.UnitaryParameterExtension
