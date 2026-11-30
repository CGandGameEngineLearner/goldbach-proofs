import New.Derivatives.Sharpness.FirstExitRadius

/-! # The row data of a place whose first exit is at `1`

Let `τ` be a place of the CM field `P.E s`, with embedding `Φ τ` in the CM type, and let `p` be a
prime with `p ∤ q₁`, `p ∤ discr k` and `p ≠ d`. Suppose that `1` is an exit of `τ` and that the
`h`-th power of the Frobenius permutation fixes `Φ τ`. Let `d` be the marking that is `1` on the
exits of `τ` and `0` elsewhere, and `dbar` the marking that is `0` on the exits of `τ` and `1`
elsewhere.

* `ERH.exists_firstExit_rowData`: the markings `d` and `dbar` add up to `1` in every row,
  `dbar 0 = 1`, `dbar (1 % h) = 0`, `d (1 % h) = 1`; row `n` at `Φ τ` is occupied exactly when
  `dbar (n % h) = 1`, row `n` at the partner of `τ` at the exit `1` is occupied exactly when
  `d ((1 + n) % h) = 1`; the radius of `τ` is the radius of the carry recursion of `dbar` at
  index `0`, the radius of the partner is the radius of the carry recursion of `d` at index
  `1 % h`; and `1 < h`.
* `ERH.exists_firstExit_rowData_of_card`: the same with `h = r`, when the residue field of the
  prime of `Φ τ` has `p ^ r` elements.
-/

noncomputable section

open NumberField New
open ERH.VacuumDescent.CubicalFibreModel (reducedCMEmbedding)
open Tate.CarryWeightMinimum (rowCost)
open scoped Classical

namespace ERH

section Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- **The row data at a first exit.** If `1` is an exit of `τ` and the `h`-th power of the
Frobenius permutation fixes `Φ τ`, then the marking `d` that is `1` on the exits of `τ` and the
marking `dbar` that is `1` off the exits of `τ` are dual, `dbar 0 = 1`, `dbar (1 % h) = 0`,
`d (1 % h) = 1`, they describe the occupied rows at `Φ τ` and at the partner of `τ` at the exit
`1`, and they give the radius of `τ` and of that partner as radii of the carry recursion. Also
`1 < h`. -/
theorem exists_firstExit_rowData (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s)
    (h1 : 1 ∈ P.frobExitSet s p τ) {h : ℕ} (hh : 0 < h)
    (hg : (cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) :
    ∃ (d dbar : ℕ → ℕ), (∀ r < h, d r + dbar r = 1) ∧ (∀ r < h, dbar r ≤ 1) ∧ dbar 0 = 1 ∧
      dbar (1 % h) = 0 ∧ d (1 % h) = 1 ∧
      (∀ n : ℕ, (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ n) ↔
        dbar (n % h) = 1) ∧
      (∀ n : ℕ, (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a =
            reducedCMEmbedding p (Φ (P.partner s p 1 τ)) a ^ p ^ n) ↔
        d ((1 + n) % h) = 1) ∧
      (cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
        (New.CarryWeight.radius p h (rowCost dbar 1) 0 : ℝ) ∧
      (cmFieldWord (P.E s) p).radius p
          ((cmFieldWord_markEquiv (P.E s) p).symm (P.partner s p 1 τ)) =
        (New.CarryWeight.radius p h (rowCost d 1) (1 % h) : ℝ) ∧
      1 < h := by
  have hmod := mem_frobExitSet_mod P hp_q1 hp_discr hp_d τ hg
  have h1' : 1 % h ∈ P.frobExitSet s p τ := (hmod 1).1 h1
  have hzero : (fun n : ℕ ↦ if n ∈ P.frobExitSet s p τ then 0 else 1) 0 = 1 :=
    frobExitSet_marking_zero P hp_q1 hp_discr hp_d τ hh fun _ _ ↦ rfl
  have h0 : 0 ∉ P.frobExitSet s p τ := fun h0 ↦ by
    simp only [ite_eq_left h0] at hzero
    exact zero_ne_one hzero
  refine ⟨fun n ↦ if n ∈ P.frobExitSet s p τ then 1 else 0,
    fun n ↦ if n ∈ P.frobExitSet s p τ then 0 else 1, ?_, ?_, hzero, ite_eq_left h1', ite_eq_left h1',
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    by_cases hx : r ∈ P.frobExitSet s p τ <;> simp [hx]
  · intro r _
    by_cases hx : r ∈ P.frobExitSet s p τ <;> simp [hx]
  · intro n
    refine (row_occupied_iff_not_mem_frobExitSet P hp_q1 hp_discr hp_d τ n).trans
      ((not_congr (hmod n)).trans ?_)
    by_cases hx : n % h ∈ P.frobExitSet s p τ <;> simp [hx]
  · intro n
    refine (row_partner_occupied_iff_mem_frobExitSet P hp_q1 hp_discr hp_d τ h1 n).trans
      ((hmod (1 + n)).trans ?_)
    by_cases hx : (1 + n) % h ∈ P.frobExitSet s p τ <;> simp [hx]
  · exact radius_eq_carryWeight P hp_q1 hp_discr hp_d τ hh hg fun _ _ ↦ rfl
  · exact radius_partner_eq_carryWeight P hp_q1 hp_discr hp_d τ hh hg h1 fun _ _ ↦ rfl
  · by_contra hlt
    have hh1 : h = 1 := by omega
    rw [hh1, Nat.mod_self] at h1'
    exact h0 h1'

/-- **The row data at a first exit, from the residue field.** The statement of
`ERH.exists_firstExit_rowData` with the period `r`, when the residue field of the prime of `Φ τ`
has `p ^ r` elements. -/
theorem exists_firstExit_rowData_of_card (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s)
    (h1 : 1 ∈ P.frobExitSet s p τ) {r : ℕ} (hr : 0 < r)
    [Fintype (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal)]
    (hcard : Fintype.card (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal) = p ^ r) :
    ∃ (d dbar : ℕ → ℕ), (∀ i < r, d i + dbar i = 1) ∧ (∀ i < r, dbar i ≤ 1) ∧ dbar 0 = 1 ∧
      dbar (1 % r) = 0 ∧ d (1 % r) = 1 ∧
      (∀ n : ℕ, (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ n) ↔
        dbar (n % r) = 1) ∧
      (∀ n : ℕ, (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a =
            reducedCMEmbedding p (Φ (P.partner s p 1 τ)) a ^ p ^ n) ↔
        d ((1 + n) % r) = 1) ∧
      (cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
        (New.CarryWeight.radius p r (rowCost dbar 1) 0 : ℝ) ∧
      (cmFieldWord (P.E s) p).radius p
          ((cmFieldWord_markEquiv (P.E s) p).symm (P.partner s p 1 τ)) =
        (New.CarryWeight.radius p r (rowCost d 1) (1 % r) : ℝ) ∧
      1 < r :=
  exists_firstExit_rowData P hp_q1 hp_discr hp_d τ h1 hr
    (cmFieldWord_g_iterate_eq_self_of_card P hp_q1 hp_discr hp_d τ hcard)

end Parameters

end ERH
