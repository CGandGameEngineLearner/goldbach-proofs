import New.BrumerStark.HilbertHeckeLevelOperators
import New.BrumerStark.HilbertHeckeNumberField

/-!
# `T_q` and `U_q` on the Hilbert modular forms of level `n` of a totally real number field

`IsLevelForm.heckeT` and `IsLevelForm.heckeU` for a totally real number field `F`, with the real
embeddings `realEmb F`, the inverse different `FractionalIdeal.dual ℤ ℚ 1` and `N(q)` the absolute
norm. No hypothesis on the setting remains:

* `IsLevelForm.heckeT_numberField`: for a nonzero prime `q` not dividing `n`, `T_q Φ` is a form of
  level `n` with `c(𝔪) ↦ c(q 𝔪) + χ(q) N(q)⁻¹ c(𝔪 q⁻¹)`, `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞) + χ(q) N(q)⁻¹ c₀(q 𝔞)`.
* `IsLevelForm.heckeU_numberField`: for a nonzero prime `q` dividing `n`, `U_q Φ` is a form of
  level `n` with `c(𝔪) ↦ c(q 𝔪)`, `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞)`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal NumberField NumberField.InfinitePlace

namespace New.BrumerStark

variable (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]

/-- `T_q` on the forms of level `n` of a totally real field, for a prime `q` not dividing `n`. -/
theorem IsLevelForm.heckeT_numberField {n : Ideal (𝓞 F)} {k : ℤ} {χ : Ideal (𝓞 F) → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}
    (h : IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      Φ c c₀)
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hq : q ≠ ⊥) (hqn : q ⊔ n = ⊤) :
    IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      (New.BrumerStark.heckeT (realEmb F) ((Ideal.absNorm q : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal (𝓞 F)⁰ F) * 𝔪) +
        χ q * ((Ideal.absNorm q : ℕ) : ℂ)⁻¹ *
          if 𝔪 ≤ (q : FractionalIdeal (𝓞 F)⁰ F) then
            c (𝔪 * (q : FractionalIdeal (𝓞 F)⁰ F)⁻¹) else 0)
      (fun 𝔞 ↦ c₀ ((q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 𝔞) +
        χ q * ((Ideal.absNorm q : ℕ) : ℂ)⁻¹ * c₀ ((q : FractionalIdeal (𝓞 F)⁰ F) * 𝔞)) := by
  have hfin : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  have hN : Ideal.absNorm q = Nat.card (𝓞 F ⧸ q) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hN]
  exact h.heckeT (realEmb F) q hq hqn (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ)

/-- `U_q` on the forms of level `n` of a totally real field, for a prime `q` dividing `n`. -/
theorem IsLevelForm.heckeU_numberField {n : Ideal (𝓞 F)} {k : ℤ} {χ : Ideal (𝓞 F) → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}
    (h : IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      Φ c c₀)
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hq : q ≠ ⊥) (hnq : n ≤ q) :
    IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      (New.BrumerStark.heckeU (realEmb F) ((Ideal.absNorm q : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal (𝓞 F)⁰ F) * 𝔪))
      (fun 𝔞 ↦ c₀ ((q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 𝔞)) := by
  have hfin : Finite (𝓞 F ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq
  have hN : Ideal.absNorm q = Nat.card (𝓞 F ⧸ q) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hN]
  exact h.heckeU (realEmb F) q hq hnq (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ)

end New.BrumerStark
