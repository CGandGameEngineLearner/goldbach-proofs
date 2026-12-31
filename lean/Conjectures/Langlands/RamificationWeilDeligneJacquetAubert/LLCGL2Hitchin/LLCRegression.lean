
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCExamples
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCResidueConverse
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCTwistConductor
import Mathlib.NumberTheory.GaussSum
import Mathlib.FieldTheory.Finite.GaloisField


/-! Complex-valued regression tests on quadratic residue extensions. -/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
open Fintype Algebra Polynomial

variable {k E K : Type*} [Field k] [Field E] [Field K] [Fintype k] [Fintype E]
  [Algebra k E] [CharZero K] {g : Eˣ}

theorem extension_nonzero (h₂ : Module.finrank k E = 2) (hg : Converse.Generates g)
    {ψ : AddChar k K} (hψ : ψ ≠ 1) (o : Orbit (card k) K) :
    (Converse.residueData h₂ hg ψ).extension o ≠ 0 := by
  obtain ⟨χ, hχ⟩ := Converse.realize_orbit h₂ hg o
  rw [Converse.residue_extension h₂ hg ψ hχ]
  let ψE := ψ.compAddMonoidHom (trace k E).toAddMonoidHom
  have hn : ψE ≠ 1 := by
    intro he
    apply hψ
    ext x
    obtain ⟨y, rfl⟩ := trace_surjective k E x
    exact DFunLike.congr_fun he y
  have hr : χ⁻¹ ≠ 1 := by
    rw [Ne, inv_eq_one]
    obtain ⟨x, hx⟩ := Converse.regular_of_pair hχ
    rintro rfl
    apply hx
    by_cases h : x = 0
    · rw [h, zero_pow Fintype.card_ne_zero]
    simp [MulChar.one_apply, isUnit_iff_ne_zero, h]
  exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    hr (AddChar.IsPrimitive.of_ne_one hn)

/-- Actual primitive additive character of the prime residue field. -/
def primePsi (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p (NeZero.ne _)).pow_eq_one

theorem primePsi_ne (p : ℕ) [Fact p.Prime] : primePsi p ≠ 1 := by
  have h : (primePsi p).IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root p (Complex.isPrimitiveRoot_exp p (NeZero.ne _))
  simpa using h one_ne_zero

omit [CharZero K] in
/-- In this normalization, using the kernel eigenvalue in the correction
instead of the Frobenius eigenvalue on the quotient changes the result. -/
theorem wrong_monodromy {q : ℕ} (b : Scale q K) (G : GaussData q K) (hg : G.wild = 0) :
    monodromy b G 1 ≠ -C (b.t⁻¹).val * X := by
  have hc : conductor G 1 = 0 := by simp [conductor, hg]
  intro h
  change (if conductor G 1 = 0 then -C (1 * b.t.val) * X else 1) = _ at h
  rw [ite_eq_left hc, one_mul] at h
  have he := congrArg (eval (1 : K)) h
  have he' : b.t = b.t⁻¹ := Units.ext (by simpa using he)
  have ht : b.t ^ 2 = 1 := by
    calc
      _ = b.t * b.t⁻¹ := by rw [sq, ← he']
      _ = 1 := mul_inv_cancel b.t
  exact b.sep (by rw [ht, one_mul])

omit [CharZero K] in
/-- Removing character labels loses the trivial representation's parameter. -/
theorem missing_character {q : ℕ} (b : Scale q K) (π : Label b)
    (h : ∀ χ, π ≠ .character χ) : correspond π ≠ .split (boundary b 1) :=
  fun he => h 1 (correspond_injective he)

/-- A single check includes inverse correspondence, all tame twists,
both formula identities, and nonvanishing of the cuspidal Gauss term. -/
def primeCheck (p : ℕ) [Fact p.Prime] : Prop := by
  letI := Fintype.ofFinite (GaloisField p 2)
  let q := card (ZMod p)
  have hq : 1 < q := Fintype.one_lt_card
  let b := scale q hq
  let o := primitiveOrbit q hq
  exact ∃ g : (GaloisField p 2)ˣ, ∃ hg : Converse.Generates g,
    let G := Converse.residueData (GaloisField.finrank p (by decide : 2 ≠ 0)) hg (primePsi p)
    G.extension o ≠ 0 ∧
    labelLInv G (.principal (equalPrincipal b)) = (1 - X) ^ 2 ∧
    labelEpsilon G (.principal (equalPrincipal b)) = 1 ∧
    labelLInv G (.steinberg (b := b) 1) = 1 - C (b.t⁻¹).val * X ∧
    labelEpsilon G (.steinberg (b := b) 1) = -C b.t.val * X ∧
    labelLInv G (.cuspidal (b := b) (1, o)) = 1 ∧
    labelEpsilon G (.cuspidal (b := b) (1, o)) = -C (G.extension o) * X ^ 2 ∧
    (∀ π : Label b, ∀ σ : Parameter q ℂ, correspond π = σ ↔
      central π = determinant σ ∧ ∀ a,
      labelLInv G (π.twist a) = arithmeticLInv b G (σ.twist a) ∧
      labelEpsilon G (π.twist a) = arithmeticEpsilon b G (σ.twist a)) ∧
    ∀ π : Label b, ∀ a : Tame q ℂ,
      (parameterEquiv b).symm ((correspond π).twist a) = π.twist a ∧
      central (π.twist a) = determinant ((correspond π).twist a) ∧
      labelLInv G (π.twist a) = arithmeticLInv b G ((correspond π).twist a) ∧
      labelEpsilon G (π.twist a) = arithmeticEpsilon b G ((correspond π).twist a)

theorem primeCheck_valid (p : ℕ) [Fact p.Prime] : primeCheck p := by
  let := Fintype.ofFinite (GaloisField p 2)
  let q := card (ZMod p)
  have hq : 1 < q := Fintype.one_lt_card
  let b := scale q hq
  let o := primitiveOrbit q hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have h₂ := GaloisField.finrank p (by decide : 2 ≠ 0)
  let G := Converse.residueData h₂ hg (primePsi p)
  obtain ⟨h₁, h₂', h₃, h₄, h₅, h₆⟩ := formulas b G rfl o
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩, inferInstance⟩
  exact ⟨g, hg, extension_nonzero h₂ hg (primePsi_ne p) o,
    h₁, h₂', h₃, h₄, h₅, h₆, characterize h₂ hg (primePsi_ne p), allFamilies b G⟩

theorem regression_three : primeCheck 3 := primeCheck_valid 3
theorem regression_five : @primeCheck 5 ⟨by decide⟩ := @primeCheck_valid 5 ⟨by decide⟩

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
