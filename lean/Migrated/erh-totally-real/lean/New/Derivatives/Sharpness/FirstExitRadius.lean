import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.RadiusTsum
import New.Derivatives.Sharpness.FirstExitRows

/-! # The radius of a place and of its partners as a radius of the carry recursion

Let `τ` be a place of the CM field `P.E s`, with embedding `Φ τ` in the CM type, and let `p` be a
prime with `p ∤ q₁`, `p ∤ discr k` and `p ≠ d`. Write `g` for the Frobenius permutation of the
embeddings of `P.E s` and suppose that `g ^ h` fixes `Φ τ`.

* `ERH.cmFieldWord_g_iterate_eq_self_of_card`: if the residue field of the prime of `Φ τ` has
  `p ^ r` elements, then `g ^ r` fixes `Φ τ`.
* `ERH.mem_frobExitSet_add_period`, `ERH.mem_frobExitSet_mod`: the exit set of `τ` is periodic of
  period `h`.
* `ERH.NativeCMWord.radius_eq_carryWeight_radius`: the radius of a marked embedding of a CM word
  is the radius `New.CarryWeight.radius p h b i` of the carry recursion, as soon as `b` takes the
  value `1` or `0` at `(i + n + 1) % h` according to whether the `n + 1`-st Frobenius translate
  is marked.
* `ERH.radius_eq_carryWeight`: the radius of `τ` is the radius at index `0` of the marking that is
  `0` on the exits of `τ` and `1` elsewhere.
* `ERH.radius_partner_eq_carryWeight`: the radius of the partner of `τ` at an exit `e` is the
  radius at index `e % h` of the marking that is `1` on the exits of `τ` and `0` elsewhere.
-/

noncomputable section

open NumberField New
open ERH.VacuumDescent.CubicalFibreModel (reducedCMEmbedding cmPrimeResidue)
open Tate.CarryWeightMinimum (rowCost)
open scoped Classical

namespace ERH

/-- The radius of a marked embedding `ρ` of a CM word is the radius of the carry recursion at the
index `i` of a marking `b` of period `h`, when `b ((i + n + 1) % h)` is `1` if the `n + 1`-st
Frobenius translate of `ρ` is marked and `0` if it is not. -/
theorem NativeCMWord.radius_eq_carryWeight_radius {R : Type} (W : NativeCMWord R) {p : ℕ}
    (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (ρ : W.Mark) (b : ℕ → ℚ) (i : ℕ)
    (hb : ∀ n : ℕ, b ((i + n + 1) % h) = if W.mark (W.g^[n + 1] ρ.val) then 1 else 0) :
    W.radius p ρ = (New.CarryWeight.radius p h b i : ℝ) := by
  rw [← (Tate.RadiusTsum.hasSum_radius hp hh b i).tsum_eq, NativeCMWord.radius,
    ← Nat.succ_injective.tsum_eq (fun j hj ↦ by cases j <;> simp_all)]
  refine tsum_congr fun n ↦ ?_
  rw [hb n]
  change (if 0 < n + 1 ∧ W.mark (W.g^[n + 1] ρ.val) then (p : ℝ)⁻¹ ^ (n + 1) else 0) = _
  by_cases hm : W.mark (W.g^[n + 1] ρ.val)
  · rw [ite_eq_left ⟨n.succ_pos, hm⟩, ite_eq_left hm]
    simp
  · rw [ite_eq_right (fun hx ↦ hm hx.2), ite_eq_right hm]
    simp

private theorem pow_card_quotient {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal]
    [Fintype (R ⧸ I)] {q : ℕ} (hq : Fintype.card (R ⧸ I) = q) (x : R ⧸ I) : x ^ q = x := by
  let := Ideal.Quotient.field I
  subst hq
  exact FiniteField.pow_card x

section Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

private theorem mem_frobExitSet_iff_not_mark (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) (n : ℕ) :
    n ∈ P.frobExitSet s p τ ↔
      ¬(cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[n] (Φ τ)) := by
  rw [← cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd ((cmFieldWord_markEquiv (P.E s) p).symm τ).2 h
  · exact hn

private theorem phi_partner (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {e : ℕ}
    (he : e ∈ P.frobExitSet s p τ) :
    Φ (P.partner s p e τ) =
      (cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e] (Φ τ)) := by
  have he' : e ∈ (cmFieldWord (P.E s) p).exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) := by
    rw [cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
    exact he
  rw [← cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he]
  have hval := (cmFieldWord (P.E s) p).partner_val_of_mem_exitTimes he'
  exact (((cmFieldWord (P.E s) p).partner e _).2).symm.trans hval

/-- If the residue field of the prime of `Φ τ` has `p ^ r` elements, then the `r`-th power of the
Frobenius permutation fixes `Φ τ`. -/
theorem cmFieldWord_g_iterate_eq_self_of_card (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {r : ℕ}
    [Fintype (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal)]
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal) = p ^ r) :
    (cmFieldWord (P.E s) p).g^[r] (Φ τ) = Φ τ := by
  refine eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d fun a ↦ ?_
  rw [reducedCMEmbedding_cmFieldWord_g_iterate]
  have : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.IsMaximal := (placeOfEmb (ιₚ.comp (Φ τ))).isMaximal
  change cmPrimeResidue p (Φ τ) (Ideal.Quotient.mk _ a) ^ p ^ r =
    cmPrimeResidue p (Φ τ) (Ideal.Quotient.mk _ a)
  rw [← map_pow, pow_card_quotient _ hcard]

/-- If the `h`-th power of the Frobenius permutation fixes `Φ τ`, then `n + h` is an exit of `τ`
exactly when `n` is. -/
theorem mem_frobExitSet_add_period (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {h : ℕ}
    (hg : (cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) (n : ℕ) :
    n + h ∈ P.frobExitSet s p τ ↔ n ∈ P.frobExitSet s p τ := by
  rw [mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d, Function.iterate_add_apply, hg,
    mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d]

/-- If the `h`-th power of the Frobenius permutation fixes `Φ τ`, then `n` is an exit of `τ`
exactly when `n % h` is. -/
theorem mem_frobExitSet_mod (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {h : ℕ}
    (hg : (cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) (n : ℕ) :
    n ∈ P.frobExitSet s p τ ↔ n % h ∈ P.frobExitSet s p τ := by
  have hper : Function.IsPeriodicPt (cmFieldWord (P.E s) p).g h (Φ τ) := hg
  rw [mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d,
    mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d, hper.iterate_mod_apply]

/-- The two markings of one period, `1` on the exits of `τ` and `1` off the exits of `τ`, add up
to `1` in every row. -/
theorem frobExitSet_marking_add (τ : P.Φ s) {h : ℕ} {d dbar : ℕ → ℕ}
    (hd : ∀ n < h, d n = if n ∈ P.frobExitSet s p τ then 1 else 0)
    (hdbar : ∀ n < h, dbar n = if n ∈ P.frobExitSet s p τ then 0 else 1) :
    ∀ r < h, d r + dbar r = 1 := by
  intro r hr
  rw [hd r hr, hdbar r hr]
  split_ifs <;> rfl

/-- The marking that is `1` off the exits of `τ` is `1` in row `0`. -/
theorem frobExitSet_marking_zero (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {h : ℕ}
    (hh : 0 < h) {dbar : ℕ → ℕ}
    (hdbar : ∀ n < h, dbar n = if n ∈ P.frobExitSet s p τ then 0 else 1) : dbar 0 = 1 := by
  rw [hdbar 0 hh, ite_eq_right]
  rw [mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d, not_not]
  exact ((cmFieldWord_markEquiv (P.E s) p).symm τ).2

/-- **The radius of `τ`.** If the `h`-th power of the Frobenius permutation fixes `Φ τ`, the
radius of `τ` is the radius of the carry recursion at index `0` of the marking of one period that
is `0` on the exits of `τ` and `1` elsewhere. -/
theorem radius_eq_carryWeight (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {h : ℕ}
    (hh : 0 < h) (hg : (cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) {dbar : ℕ → ℕ}
    (hdbar : ∀ n < h, dbar n = if n ∈ P.frobExitSet s p τ then 0 else 1) :
    (cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
      (New.CarryWeight.radius p h (rowCost dbar 1) 0 : ℝ) := by
  refine NativeCMWord.radius_eq_carryWeight_radius _ hp.out.two_le hh _ _ 0 fun n ↦ ?_
  have hmem := (mem_frobExitSet_mod P hp_q1 hp_discr hp_d τ hg (0 + n + 1)).symm.trans
    (mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d τ (0 + n + 1))
  rw [zero_add] at hmem ⊢
  change ((dbar ((n + 1) % h) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) =
    if (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[n + 1] (Φ τ)) then 1 else 0
  rw [hdbar _ (Nat.mod_lt _ hh)]
  by_cases hm : (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[n + 1] (Φ τ))
  · rw [ite_eq_right (fun hx ↦ hmem.1 hx hm), ite_eq_left hm]
    simp
  · rw [ite_eq_left (hmem.2 hm), ite_eq_right hm]
    simp

/-- **The radius of a partner of `τ`.** If the `h`-th power of the Frobenius permutation fixes
`Φ τ` and `e` is an exit of `τ`, the radius of the partner of `τ` at `e` is the radius of the
carry recursion at index `e % h` of the marking of one period that is `1` on the exits of `τ` and
`0` elsewhere. -/
theorem radius_partner_eq_carryWeight (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {h : ℕ}
    (hh : 0 < h) (hg : (cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) {e : ℕ}
    (he : e ∈ P.frobExitSet s p τ) {d : ℕ → ℕ}
    (hd : ∀ n < h, d n = if n ∈ P.frobExitSet s p τ then 1 else 0) :
    (cmFieldWord (P.E s) p).radius p
        ((cmFieldWord_markEquiv (P.E s) p).symm (P.partner s p e τ)) =
      (New.CarryWeight.radius p h (rowCost d 1) (e % h) : ℝ) := by
  rw [New.CarryWeight.radius_mod]
  refine NativeCMWord.radius_eq_carryWeight_radius _ hp.out.two_le hh _ _ e fun n ↦ ?_
  have hcomm : (cmFieldWord (P.E s) p).g^[n + 1]
      ((cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e] (Φ τ))) =
      (cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e + n + 1] (Φ τ)) := by
    rw [show e + n + 1 = (n + 1) + e by omega, Function.iterate_add_apply _ (n + 1) e]
    exact (((cmFieldWord (P.E s) p).comm.iterate_right (n + 1)) _).symm
  have hmem := (mem_frobExitSet_mod P hp_q1 hp_discr hp_d τ hg (e + n + 1)).symm.trans
    (mem_frobExitSet_iff_not_mark P hp_q1 hp_discr hp_d τ (e + n + 1))
  change ((d ((e + n + 1) % h) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) =
    if (cmFieldWord (P.E s) p).mark
      ((cmFieldWord (P.E s) p).g^[n + 1] (Φ (P.partner s p e τ))) then 1 else 0
  rw [hd _ (Nat.mod_lt _ hh), phi_partner P hp_q1 hp_discr hp_d τ he, hcomm]
  by_cases hm : (e + n + 1) % h ∈ P.frobExitSet s p τ
  · rw [ite_eq_left hm, ite_eq_left (((cmFieldWord (P.E s) p).cm _).2 (hmem.1 hm))]
    simp
  · rw [ite_eq_right hm, ite_eq_right (fun hx ↦ hm (hmem.2 (((cmFieldWord (P.E s) p).cm _).1 hx)))]
    simp

end Parameters

end ERH
