import New.BrumerStark.HilbertHeckeFinite
import DedekindZetaZeroFree.Adeles.Lattices.TraceIdealDuality
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# The Hecke operator `T_q` on Hilbert modular forms of a totally real number field

For a totally real number field `F`, the embeddings are those of the real places
(`realEmb F`), the sum of the embeddings is the trace (`embTrace_realEmb`), and the dual of the
ring of integers for the trace form is `FractionalIdeal.dual ℤ ℚ 1`, the inverse different
(`mem_dual_mul_inv_iff`). With these the Hecke theorem `IsHilbertForm.heckeOp` has no hypothesis
left on the setting:

* `IsHilbertForm.heckeOp_numberField`: for a nonzero prime `q` of `𝓞 F` and a form `Φ` of weight
  `k` and central character `χ` with `χ(q) ≠ 0`, `T_q Φ` is a form of the same weight and
  character, with Fourier coefficients `c(q 𝔪) + μ c(𝔪 q⁻¹)` and constant terms
  `c₀(𝔞 q⁻¹) + μ c₀(q 𝔞)`, `μ = (χ(q) N(q))⁻¹`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal NumberField NumberField.InfinitePlace
open DedekindZetaZeroFree.AbelianQuotient.Theta

namespace New.BrumerStark

variable (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]

/-- The real embeddings of a totally real field, indexed by its (real) places. -/
def realEmb (v : {v : InfinitePlace F // v.IsReal}) : F →+* ℝ := embedding_of_isReal v.2

instance : Nonempty {v : InfinitePlace F // v.IsReal} :=
  ⟨⟨Classical.arbitrary (InfinitePlace F), IsTotallyReal.isReal _⟩⟩

/-- The sum of the real embeddings of a totally real field is the trace. -/
theorem embTrace_realEmb (x : F) : embTrace (realEmb F) x = ((Algebra.trace ℚ F x : ℚ) : ℝ) := by
  have hempty : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal v.1)) v.2⟩
  have h := mixedTracePairing_mixedEmbedding F x 1
  rw [mul_one] at h
  rw [← h]
  simp [mixedTracePairing, embTrace, realEmb]

/-- The frequencies of `D 𝔟⁻¹`, `D` the inverse different, are those with integral trace against
`𝔟`. -/
theorem mem_dual_mul_inv_iff {𝔟 : FractionalIdeal (𝓞 F)⁰ F} (h𝔟 : 𝔟 ≠ 0) (ξ : F) :
    ξ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) * 𝔟⁻¹ ↔
      ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace (realEmb F) (ξ * b) = n := by
  rw [← FractionalIdeal.dual_eq_mul_inv, FractionalIdeal.mem_dual h𝔟]
  refine forall₂_congr fun b _ ↦ ?_
  rw [Algebra.traceForm_apply, embTrace_realEmb]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← hn]
    simp
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((n : ℚ) : ℝ) = ((Algebra.trace ℚ F (ξ * b) : ℚ) : ℝ) := by
      rw [hn]
      simp
    exact_mod_cast h1

/-- The Hecke operator `T_q` on the Hilbert modular forms of a totally real field: it maps forms
to forms and acts on the Fourier coefficients by `c(𝔪) ↦ c(q 𝔪) + μ c(𝔪 q⁻¹)`, on the constant
terms by `c₀(𝔞) ↦ c₀(𝔞 q⁻¹) + μ c₀(q 𝔞)`, with `μ = (χ(q) N(q))⁻¹`. -/
theorem IsHilbertForm.heckeOp_numberField {k : ℤ} {χ : FractionalIdeal (𝓞 F)⁰ F → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → ℂ} {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}
    (h : IsHilbertForm (realEmb F) (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      Φ c c₀)
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hq : q ≠ ⊥)
    (hχ : χ (q : FractionalIdeal (𝓞 F)⁰ F) ≠ 0) :
    IsHilbertForm (realEmb F) (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      (New.BrumerStark.heckeOp (realEmb F)
        (χ (q : FractionalIdeal (𝓞 F)⁰ F) * (Ideal.absNorm q : ℕ))⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal (𝓞 F)⁰ F) * 𝔪) +
        (χ (q : FractionalIdeal (𝓞 F)⁰ F) * (Ideal.absNorm q : ℕ))⁻¹ *
          if 𝔪 ≤ (q : FractionalIdeal (𝓞 F)⁰ F) then
            c (𝔪 * (q : FractionalIdeal (𝓞 F)⁰ F)⁻¹) else 0)
      (fun 𝔞 ↦ c₀ (𝔞 * (q : FractionalIdeal (𝓞 F)⁰ F)⁻¹) +
        (χ (q : FractionalIdeal (𝓞 F)⁰ F) * (Ideal.absNorm q : ℕ))⁻¹ *
          c₀ ((q : FractionalIdeal (𝓞 F)⁰ F) * 𝔞)) := by
  have hfin : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  have hN : Ideal.absNorm q = Nat.card (𝓞 F ⧸ q) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hN0 : (Ideal.absNorm q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h0 ↦ hq (Ideal.absNorm_eq_zero_iff.1 h0)
  rw [hN] at hN0 ⊢
  exact h.heckeOp_of_finite (realEmb F) q hq (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ) (mul_ne_zero hχ hN0)

end New.BrumerStark
