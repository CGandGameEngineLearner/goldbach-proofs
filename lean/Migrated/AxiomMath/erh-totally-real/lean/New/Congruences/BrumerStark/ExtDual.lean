import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# Functionals on a subgroup of finite exponent index, modulo restrictions, are the dual of the quotient

Node M6 (algebraic part) of `erh/designs/brumer-stark-dependency-map-erh-11.md`, for
`ERH.DasguptaKakdeOddInput`: the step "`Ext¹(C, ℤ)` is the Pontryagin dual of a finite group `C`"
behind the sequence `0 → Cl^{Σ′}(H)^∨ → Sel_{S_∞}^{Σ′}(H) → Hom(𝒪^×, ℤ) → 0` (Burns, quoted in the
proof of Lemma 3.1 of Dasgupta–Kakde), in an explicit form.

Let `P` be a subgroup of an abelian group `D` with `n • D ⊆ P`, `n > 0` (in the application `D` is
the group of divisors prime to `Σ′`, `P` the principal divisors of `H_{Σ′}^×`, `D / P` the ray
class group `Cl^{Σ′}(H)` and `n` its exponent).

* `New.BrumerStark.extChar P hn φ : D →+ ZMod n`, `d ↦ φ (n • d) mod n`, for `φ : P →+ ℤ`: it
  vanishes on `P` (`extChar_apply_of_mem`), so it is a character of `D / P` with values in
  `ℤ / n = (1/n)ℤ/ℤ`;
* `extChar_eq_zero_iff`: it is zero exactly when `φ` is the restriction of a functional on `D`;
* `exists_extChar_eq`: if `D` is free, every character of `D` with values in `ZMod n` vanishing on
  `P` is an `extChar`.

So `Hom(P, ℤ) / res Hom(D, ℤ) ≅ Hom(D / P, ℤ / n)`.
-/

namespace New.BrumerStark

variable {D : Type*} [AddCommGroup D] (P : AddSubgroup D) {n : ℕ} (hn : ∀ d : D, n • d ∈ P)

/-- The character `d ↦ φ (n • d) mod n` of `D` attached to a functional `φ` on `P ⊇ n • D`. -/
def extChar (φ : P →+ ℤ) : D →+ ZMod n where
  toFun d := ((φ ⟨n • d, hn d⟩ : ℤ) : ZMod n)
  map_zero' := by
    have : (⟨n • (0 : D), hn 0⟩ : P) = 0 := Subtype.ext (smul_zero n)
    rw [this, map_zero, Int.cast_zero]
  map_add' d e := by
    have : (⟨n • (d + e), hn (d + e)⟩ : P) = ⟨n • d, hn d⟩ + ⟨n • e, hn e⟩ :=
      Subtype.ext (smul_add n d e)
    rw [this, map_add, Int.cast_add]

lemma extChar_apply (φ : P →+ ℤ) (d : D) :
    extChar P hn φ d = ((φ ⟨n • d, hn d⟩ : ℤ) : ZMod n) := rfl

/-- The character vanishes on `P`. -/
lemma extChar_apply_of_mem (φ : P →+ ℤ) {d : D} (hd : d ∈ P) : extChar P hn φ d = 0 := by
  have : (⟨n • d, hn d⟩ : P) = n • (⟨d, hd⟩ : P) := Subtype.ext rfl
  rw [extChar_apply, this, map_nsmul, nsmul_eq_mul]
  push_cast
  rw [ZMod.natCast_self, zero_mul]

/-- **The character is zero exactly when the functional extends to `D`.** -/
theorem extChar_eq_zero_iff (hn0 : 0 < n) (φ : P →+ ℤ) :
    extChar P hn φ = 0 ↔ ∃ ψ : D →+ ℤ, ∀ p : P, ψ p = φ p := by
  constructor
  · intro h
    have hdvd : ∀ d : D, (n : ℤ) ∣ φ ⟨n • d, hn d⟩ := fun d ↦ by
      have := congrArg (fun χ : D →+ ZMod n ↦ χ d) h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 this
    have hn0' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn0.ne'
    refine ⟨{ toFun := fun d ↦ φ ⟨n • d, hn d⟩ / n
              map_zero' := by
                have : (⟨n • (0 : D), hn 0⟩ : P) = 0 := Subtype.ext (smul_zero n)
                rw [this, map_zero, Int.zero_ediv]
              map_add' := fun d e ↦ by
                have : (⟨n • (d + e), hn (d + e)⟩ : P) = ⟨n • d, hn d⟩ + ⟨n • e, hn e⟩ :=
                  Subtype.ext (smul_add n d e)
                rw [this, map_add, Int.add_ediv_of_dvd_left (hdvd d)] }, fun p ↦ ?_⟩
    have : (⟨n • (p : D), hn p⟩ : P) = n • p := Subtype.ext rfl
    change φ ⟨n • (p : D), hn p⟩ / n = φ p
    rw [this, map_nsmul, nsmul_eq_mul, Int.mul_ediv_cancel_left _ hn0']
  · rintro ⟨ψ, hψ⟩
    refine AddMonoidHom.ext fun d ↦ ?_
    rw [extChar_apply, ← hψ ⟨n • d, hn d⟩]
    change ((ψ (n • d) : ℤ) : ZMod n) = 0
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_self, zero_mul]

/-- The character is additive in the functional. -/
lemma extChar_sub (φ φ' : P →+ ℤ) :
    extChar P hn (φ - φ') = extChar P hn φ - extChar P hn φ' := by
  refine AddMonoidHom.ext fun d ↦ ?_
  simp [extChar_apply]

/-- **A character of `D` vanishing on `P` that has an integral lift comes from a functional on
`P`.** -/
theorem exists_extChar_eq_of_lift (hn0 : 0 < n) (χ : D →+ ZMod n) (hχ : ∀ p ∈ P, χ p = 0)
    (ψ : D →+ ℤ) (hψ : ∀ d : D, ((ψ d : ℤ) : ZMod n) = χ d) :
    ∃ φ : P →+ ℤ, extChar P hn φ = χ := by
  have hdvd : ∀ p : P, (n : ℤ) ∣ ψ p := fun p ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ((hψ p).trans (hχ p p.2))
  have hn0' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn0.ne'
  refine ⟨{ toFun := fun p ↦ ψ p / n
            map_zero' := by simp
            map_add' := fun p q ↦ by
              change ψ ((p : D) + (q : D)) / n = _
              rw [map_add, Int.add_ediv_of_dvd_left (hdvd p)] }, AddMonoidHom.ext fun d ↦ ?_⟩
  rw [extChar_apply]
  change ((ψ (n • d) / n : ℤ) : ZMod n) = χ d
  rw [map_nsmul, nsmul_eq_mul, Int.mul_ediv_cancel_left _ hn0', hψ]

/-- **Every character of a free `D` vanishing on `P` comes from a functional on `P`.** -/
theorem exists_extChar_eq {ι : Type*} (b : Module.Basis ι ℤ D) (hn0 : 0 < n) (χ : D →+ ZMod n)
    (hχ : ∀ p ∈ P, χ p = 0) : ∃ φ : P →+ ℤ, extChar P hn φ = χ := by
  have : NeZero n := ⟨hn0.ne'⟩
  let ψ : D →ₗ[ℤ] ℤ := b.constr ℤ fun i ↦ ((χ (b i)).val : ℤ)
  have hψ : ∀ d : D, ((ψ d : ℤ) : ZMod n) = χ d := by
    have h : ((Int.castAddHom (ZMod n)).toIntLinearMap.comp ψ) = χ.toIntLinearMap := by
      refine b.ext fun i ↦ ?_
      simp [ψ]
    exact fun d ↦ congrArg (fun f : D →ₗ[ℤ] ZMod n ↦ f d) h
  exact exists_extChar_eq_of_lift P hn hn0 χ hχ ψ.toAddMonoidHom hψ

end New.BrumerStark
