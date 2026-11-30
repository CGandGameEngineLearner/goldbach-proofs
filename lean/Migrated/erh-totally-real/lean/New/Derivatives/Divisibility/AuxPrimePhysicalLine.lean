import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Derivatives.Vacuum.Divisibility

/-!
# The normal form of the physical line at the distinguished prime, from its blocks

At the prime `P.d` below the ramified prime `(δ)` of `F = k(√−δ)` the places split into blocks: the
block above `(δ)`, where the local extension is ramified (`e_w = 2`), and the unramified blocks.
The theta series of the physical line is the product of its block factors. For a block `b` the
factor has the exponential form `W_b * exp (c_b κ Ξ_b)`, with the common constant
`κ = auxPrimeCommonKappa` and the class factor `c_b = auxPrimeClassScale` (a square root of `p` on
the ramified block, `1` on the others), and its exponent `Ξ_b` is known modulo the local modulus
`auxPrimeLocalMod` (a square root of `p`, respectively `p`): it is the source-labelled coupling sum
of the sources of the block.

This file puts the blocks together: the product has the source-labelled normal form
`New.HasPatternForm` with the common constant `κ` and coefficients `auxPrimeClassScale * l`, which
is the form of the physical line that `ERH.AuxPrimeMarked.translated_forms` and
`ERH.AuxPrimeMarked.weightedPatternCountContract` take.

## Main results

* `New.HasPatternForm.of_scale_mul`, `New.hasPatternForm_one`, `New.HasPatternForm.prod`: change of
  the exponent constant by an integral factor, the series `1`, and finite products.
* `ERH.hasPatternForm_classScaled_of_blocks`: the normal form of a product of block factors.
* `ERH.AuxPrimeMarked.physicalLine_hasPatternForm_of_blocks`: the same at `P.d` for the exit sets
  and partners of the endpoint, with the class of a block read off from
  `‖ιₚ (Φ τ (P.rE s))‖ < 1`.
-/

noncomputable section

open Finset MvPowerSeries New NumberField
open scoped Classical

namespace New

section PatternFormProducts

variable {p : ℕ} [Fact p.Prime] {Φ c L : Type} [Fintype Φ] [Fintype c] [Fintype L]
  {𝔔 : CouplingPattern L Φ} {ϖp : Φ → ℂ_[p]} {κ : ℂ_[p]} {lp : L → ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

omit [Fintype Φ] in
/-- If `F` has the pattern normal form with exponent constant `κw = cw * κ` for an integral factor
`cw`, it has the pattern normal form with the constant `κ` and coefficients `cw * lp r e j`. -/
lemma HasPatternForm.of_scale_mul {κw : ℂ_[p]} (hF : HasPatternForm 𝔔 ϖp κw lp F)
    (cw : valRingCp p) (hcw : κw = (cw : ℂ_[p]) * κ) :
    HasPatternForm 𝔔 ϖp κ (fun r e j ↦ cw * lp r e j) F :=
  hasPairForm_toPair_iff.1 ((hasPairForm_toPair_iff.2 hF).of_scale_mul cw hcw)

omit [Fintype Φ] in
/-- The series `1` has the pattern normal form with all coefficients zero. -/
lemma hasPatternForm_one :
    HasPatternForm 𝔔 ϖp κ (fun _ _ _ ↦ 0) (1 : MvPowerSeries (Φ × c) ℂ_[p]) := by
  refine hasPairForm_toPair_iff.1 ⟨1, ?_⟩
  have h0 : ((𝔔.toPair (p := p)).couplingSum (fun _ _ _ ↦ (0 : valRingCp p)) :
      MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
    have h := PairPattern.couplingSum_mul_left (𝔓 := 𝔔.toPair (p := p)) (c := c)
      (l := fun _ _ _ ↦ (0 : valRingCp p)) (0 : valRingCp p)
    simpa using h
  have h_exp : expSubst (0 : MvPowerSeries (Φ × c) ℂ_[p]) = 1 := by
    simpa using expSubst_sum (t := (∅ : Finset Unit))
      (a := fun _ ↦ (0 : MvPowerSeries (Φ × c) ℂ_[p])) (fun _ ↦ by simp)
  rw [h0, map_one, map_one, map_zero, smul_zero, h_exp, mul_one]

omit [Fintype Φ] in
/-- A finite product of series with the pattern normal form on the same pattern, scales and
constant has it, with the sum of the coefficients. -/
lemma HasPatternForm.prod {B : Type} (T : Finset B) {lb : B → L → ℕ → ℕ → valRingCp p}
    {Fb : B → MvPowerSeries (Φ × c) ℂ_[p]}
    (h : ∀ b ∈ T, HasPatternForm 𝔔 ϖp κ (lb b) (Fb b)) :
    HasPatternForm 𝔔 ϖp κ (fun r e j ↦ ∑ b ∈ T, lb b r e j) (∏ b ∈ T, Fb b) := by
  induction T using Finset.induction_on with
  | empty => simpa using hasPatternForm_one (𝔔 := 𝔔) (ϖp := ϖp) (κ := κ) (c := c)
  | insert a T ha ih =>
    have h1 := (h a (mem_insert_self a T)).mul (ih fun b hb ↦ h b (mem_insert_of_mem hb))
    simpa only [prod_insert ha, sum_insert ha] using h1

end PatternFormProducts

end New

namespace ERH

/-- **The normal form of a product of block factors with their class factors.** Let the places
`Φ` be divided into blocks by `blockOf`, with a class `ram b` for each block (`true` on a ramified
block). Let `F b` have the exponential form `W_b * exp ((c_b * κ) Ξ_b)` at the scales `t`, where
`κ = auxPrimeCommonKappa p` and `c_b = auxPrimeClassScale p (ram b)`, and let `Ξ_b` be congruent
modulo `auxPrimeLocalMod p (ram b)` to the source-labelled coupling sum of the sources of the
block `b`, with coefficients `l`. Then `∏ b, F b` has the source-labelled pattern normal form with
the constant `κ` and the coefficients `auxPrimeClassScale p (ram (blockOf τ)) * l τ e j`. -/
theorem hasPatternForm_classScaled_of_blocks {p : ℕ} [Fact p.Prime] {Φ c B : Type} [Fintype Φ]
    [Fintype c] [Fintype B] (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) (t : Φ → ℂ_[p]) (blockOf : Φ → B)
    (ram : B → Bool) (F : B → MvPowerSeries (Φ × c) ℂ_[p])
    (W Ξ : B → MvPowerSeries (Φ × c) (valRingCp p)) (l : Φ → ℕ → ℕ → valRingCp p)
    (hΞ0 : ∀ b, constantCoeff (Ξ b) = 0)
    (hF : ∀ b, (F b).rescale (fun x : Φ × c ↦ t x.1) =
      seriesToCp (W b) * expSubst (((auxPrimeClassScale p (ram b) : ℂ_[p]) *
        auxPrimeCommonKappa p) • seriesToCp (Ξ b)))
    (hΞ : ∀ b, C (auxPrimeLocalMod p (ram b)) ∣
      Ξ b - (CouplingPattern.ofSourceExits S pr).couplingSum
        (fun τ e j ↦ if blockOf τ = b then l τ e j else 0)) :
    HasPatternForm (CouplingPattern.ofSourceExits S pr) t (auxPrimeCommonKappa p)
      (fun τ e j ↦ auxPrimeClassScale p (ram (blockOf τ)) * l τ e j) (∏ b, F b) := by
  have h_block (b : B) :
      HasPatternForm (CouplingPattern.ofSourceExits S pr) t (auxPrimeCommonKappa p)
        (fun τ e j ↦ auxPrimeClassScale p (ram b) * (if blockOf τ = b then l τ e j else 0))
        (F b) :=
    (HasPatternForm.of_dvd_sub (π := auxPrimeLocalMod p (ram b))
      (norm_auxPrimeClassScale_mul_kappa_mul_localMod p (ram b)).le (hΞ0 b) (hΞ b)
      (hF b)).of_scale_mul _ rfl
  have h_prod := HasPatternForm.prod Finset.univ fun b _ ↦ h_block b
  have h_l : (fun (τ : Φ) (e j : ℕ) ↦ ∑ b : B,
        auxPrimeClassScale p (ram b) * (if blockOf τ = b then l τ e j else 0)) =
      fun τ e j ↦ auxPrimeClassScale p (ram (blockOf τ)) * l τ e j := by
    funext τ e j
    simp [mul_ite]
  rwa [h_l] at h_prod

/-- **The normal form of the physical line at `P.d` from its blocks.** The statement of
`ERH.hasPatternForm_classScaled_of_blocks` for the exit sets `P.frobExitSet s P.d` and the partners
`P.partner s P.d` of the endpoint, when the class of the block of a place `τ` is
`‖ιₚ (Φ τ (P.rE s))‖ < 1` (the place lies above `(δ)`). The conclusion is the hypothesis on the
physical line in `ERH.AuxPrimeMarked.translated_forms`. -/
theorem AuxPrimeMarked.physicalLine_hasPatternForm_of_blocks {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) [PadicPlace P.d] {c B : Type}
    [Fintype c] [Fintype B] (t : P.Φ s → ℂ_[P.d]) (blockOf : P.Φ s → B) (ram : B → Bool)
    (h_ram : ∀ τ : P.Φ s, ram (blockOf τ) = decide (‖ιₚ (Φ τ (P.rE s))‖ < 1))
    (F : B → MvPowerSeries (P.Φ s × c) ℂ_[P.d])
    (W Ξ : B → MvPowerSeries (P.Φ s × c) (valRingCp P.d)) (l : P.Φ s → ℕ → ℕ → valRingCp P.d)
    (hΞ0 : ∀ b, constantCoeff (Ξ b) = 0)
    (hF : ∀ b, (F b).rescale (fun x : P.Φ s × c ↦ t x.1) =
      seriesToCp (W b) * expSubst (((auxPrimeClassScale P.d (ram b) : ℂ_[P.d]) *
        auxPrimeCommonKappa P.d) • seriesToCp (Ξ b)))
    (hΞ : ∀ b, C (auxPrimeLocalMod P.d (ram b)) ∣
      Ξ b - (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d)).couplingSum
        (fun τ e j ↦ if blockOf τ = b then l τ e j else 0)) :
    HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d)) t
      (auxPrimeCommonKappa P.d)
      (fun τ e j ↦ auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j)
      (∏ b, F b) := by
  have h := hasPatternForm_classScaled_of_blocks (P.frobExitSet s P.d) (P.partner s P.d) t blockOf
    ram F W Ξ l hΞ0 hF hΞ
  simpa only [h_ram] using h

end ERH
