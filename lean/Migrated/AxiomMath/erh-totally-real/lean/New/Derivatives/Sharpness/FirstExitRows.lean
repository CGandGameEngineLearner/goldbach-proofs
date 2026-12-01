import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Vacuum.CMPrimeTorsion

/-! # The Frobenius exit set and the occupied rows of the reduced embeddings

Let `τ` be a place of the CM field `P.E s`, with embedding `Φ τ` in the CM type, and let `p` be a
prime with `p ∤ q₁`, `p ∤ discr k` and `p ≠ d`. Row `n` at an embedding `τ₀` is occupied when some
embedding `Φ l` of the CM type reduces to the `p ^ n`-th power of the reduction of `τ₀`.

* `ERH.reducedCMEmbedding_cmFieldWord_g_iterate`, `ERH.reducedCMEmbedding_cmFieldWord_c`: the
  reduction of `Frob ^ n ∘ σ` is the `p ^ n`-th power of the reduction of `σ`, and the reduction of
  the complex conjugate of `σ` is the reduction of `σ` after the complex conjugation of the field.
* `ERH.eq_of_reducedCMEmbedding_eq`: an embedding of `P.E s` is determined by its reduction,
  because `p` does not divide the discriminant of `P.E s`.
* `ERH.placeOfEmb_partner_of_mem_frobExitSet`, `ERH.reducedCMEmbedding_partner`: the prime and the
  reduction of the partner of `τ` at an exit `e`.
* `ERH.row_occupied_iff_not_mem_frobExitSet`: row `n` at `Φ τ` is occupied exactly when `n` is not
  an exit of `τ`.
* `ERH.row_partner_occupied_iff_mem_frobExitSet`: row `n` at the partner of `τ` at the exit `e` is
  occupied exactly when `e + n` is an exit of `τ`.
-/

noncomputable section

open NumberField New
open ERH.VacuumDescent.CubicalFibreModel (reducedCMEmbedding)

namespace ERH

section CMField

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

private theorem reduced_apply (σ : E →+* ℂ) (a : 𝓞 E) :
    reducedCMEmbedding p σ a = IsLocalRing.residue (embValRing (p := p))
      ⟨σ a, norm_ringOfIntegers_le (ιₚ.comp σ) a⟩ := rfl

private theorem residue_eq_iff_close (x y : embValRing (p := p)) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ ‖ιₚ (x : ℂ) - ιₚ (y : ℂ)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    ← map_sub]
  rfl

private theorem reduced_eq_pow_iff (σ σ' : E →+* ℂ) (a b : 𝓞 E) (n : ℕ) :
    reducedCMEmbedding p σ a = reducedCMEmbedding p σ' b ^ p ^ n ↔
      ‖ιₚ (σ a) - ιₚ (σ' b) ^ p ^ n‖ < 1 := by
  rw [reduced_apply, reduced_apply, ← map_pow, residue_eq_iff_close, ← map_pow]
  rfl

private theorem valuation_lt_one_of_norm_lt_one {x : ℂ} (hx : ‖ιₚ x‖ < 1) :
    (embValRing (p := p)).valuation x < 1 := by
  by_cases hz : x = 0
  · simp [hz]
  · have h_not_inv : x⁻¹ ∉ embValRing (p := p) := by
      intro hmem
      have hle : ‖ιₚ x⁻¹‖ ≤ 1 := hmem
      rw [map_inv₀, norm_inv] at hle
      exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero ιₚ).2 hz))).1 hle) hx
    exact lt_of_not_ge fun hge ↦ h_not_inv <| by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ hge

private theorem g_iterate_apply (e : ℕ) (σ : E →+* ℂ) (x : E) :
    ((cmFieldWord E p).g^[e] σ) x = (((frobAt E (p := p) ^ e) (toGaloisClosureC E σ x) :
      galoisClosureC E) : ℂ) := by
  induction e generalizing σ with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, ih]
    have h_to : toGaloisClosureC E ((cmFieldWord E p).g σ) x =
        (frobAt E (p := p)) (toGaloisClosureC E σ x) := rfl
    rw [h_to, pow_succ, AlgEquiv.mul_apply]

/-- The reduction of `Frob ^ n ∘ σ` is the `p ^ n`-th power of the reduction of `σ`. -/
theorem reducedCMEmbedding_cmFieldWord_g_iterate (σ : E →+* ℂ) (n : ℕ) (a : 𝓞 E) :
    reducedCMEmbedding p ((cmFieldWord E p).g^[n] σ) a = reducedCMEmbedding p σ a ^ p ^ n := by
  rw [reduced_eq_pow_iff, ← map_pow, ← map_sub, g_iterate_apply]
  let xL : 𝓞 (galoisClosureC E) := ⟨toGaloisClosureC E σ a,
    a.2.map (toGaloisClosureC E σ).toRingHom.toIntAlgHom⟩
  exact frobAtGal_pow_spec (galoisClosureC E) n xL

/-- The reduction of the complex conjugate of `σ` at `a` is the reduction of `σ` at the complex
conjugate of `a`. -/
theorem reducedCMEmbedding_cmFieldWord_c (σ : E →+* ℂ) (a : 𝓞 E) :
    reducedCMEmbedding p ((cmFieldWord E p).c σ) a = reducedCMEmbedding p σ (star a) := by
  have h := reduced_eq_pow_iff (p := p) ((cmFieldWord E p).c σ) σ a (star a) 0
  simp only [pow_zero, pow_one] at h
  rw [h]
  have heq : (cmFieldWord E p).c σ a = σ (star a : 𝓞 E) := by
    change star (σ a) = σ (star (a : E))
    exact (map_star_complex σ (a : E)).symm
  rw [heq, sub_self, norm_zero]
  exact zero_lt_one

end CMField

section Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

omit [PadicPlace p] in
private theorem not_dvd_discr_E (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) :
    ¬((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) := by
  have hpr := Nat.prime_iff_prime_int.mp hp.out
  refine (not_dvd_discr_iff_forall_mem (P.E s) (𝓞 (P.E s)) hpr).mpr ?_
  intro Q hQ hpQ
  have hpQ' : (p : 𝓞 (P.E s)) ∈ Q := by simpa using hpQ
  let w : FinPlace (P.E s) := ⟨Q, hQ, fun he ↦ by
    rw [he, Ideal.mem_bot] at hpQ'
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpQ')⟩
  apply Ideal.ramificationIdx_eq_one_iff.mp
  exact ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d w hpQ'

/-- An embedding of `P.E s` into `ℂ` is determined by its reduction at a prime `p` that is
unramified in `P.E s`. -/
theorem eq_of_reducedCMEmbedding_eq (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) {σ σ' : P.E s →+* ℂ}
    (h : ∀ a : 𝓞 (P.E s), reducedCMEmbedding p σ a = reducedCMEmbedding p σ' a) : σ = σ' := by
  refine ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := embValRing (p := p)) ?_
    (not_dvd_discr_E P hp_q1 hp_discr hp_d) fun x ↦ ?_
  · exact valuation_lt_one_of_norm_lt_one (by simpa using norm_p_lt_one)
  · apply valuation_lt_one_of_norm_lt_one
    have hx := (reduced_eq_pow_iff (p := p) σ σ' x x 0).mp (by simpa using h x)
    simpa using hx

private theorem mem_frobExitSet_iff (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) (n : ℕ) :
    n ∈ P.frobExitSet s p τ ↔
      0 < n ∧ ¬(cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[n] (Φ τ)) := by
  rw [← cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
  rfl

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

private theorem row_occupied_iff_mark (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (σ σ₀ : P.E s →+* ℂ)
    (n : ℕ) (h : ∀ a : 𝓞 (P.E s), reducedCMEmbedding p σ a = reducedCMEmbedding p σ₀ a ^ p ^ n) :
    (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
        reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p σ₀ a ^ p ^ n) ↔
      (cmFieldWord (P.E s) p).mark σ := by
  constructor
  · rintro ⟨l, hl⟩
    have heq : Φ l = σ :=
      eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d fun a ↦ (hl a).trans (h a).symm
    change σ = Φ (InfinitePlace.mk σ)
    rw [← heq, PlaceEmbedding.mk_Φ]
  · intro hm
    have hm' : σ = Φ (InfinitePlace.mk σ) := hm
    exact ⟨InfinitePlace.mk σ, fun a ↦ by rw [← hm']; exact h a⟩

/-- At an exit `e` of `τ`, the prime of the partner of `τ` is the complex conjugate of the prime
of `τ`. -/
theorem placeOfEmb_partner_of_mem_frobExitSet (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {e : ℕ}
    (he : e ∈ P.frobExitSet s p τ) :
    placeOfEmb (ιₚ.comp (Φ (P.partner s p e τ))) = star (placeOfEmb (ιₚ.comp (Φ τ))) := by
  rw [← cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he]
  refine cmFieldWord_placeOfEmb_partner (P.E s) p τ e ?_
  rw [cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
  exact he

/-- At an exit `e` of `τ`, the reduction of the partner of `τ` at `a` is the `p ^ e`-th power of
the reduction of `τ` at the complex conjugate of `a`. -/
theorem reducedCMEmbedding_partner (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {e : ℕ}
    (he : e ∈ P.frobExitSet s p τ) (a : 𝓞 (P.E s)) :
    reducedCMEmbedding p (Φ (P.partner s p e τ)) a =
      reducedCMEmbedding p (Φ τ) (star a) ^ p ^ e := by
  rw [phi_partner P hp_q1 hp_discr hp_d τ he, reducedCMEmbedding_cmFieldWord_c,
    reducedCMEmbedding_cmFieldWord_g_iterate]

/-- Row `n` at `Φ τ` is occupied by an embedding of the CM type exactly when `n` is not an exit
of `τ`. -/
theorem row_occupied_iff_not_mem_frobExitSet (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) (n : ℕ) :
    (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
        reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ n) ↔
      n ∉ P.frobExitSet s p τ := by
  rw [row_occupied_iff_mark P hp_q1 hp_discr hp_d ((cmFieldWord (P.E s) p).g^[n] (Φ τ)) (Φ τ) n
    (fun a ↦ reducedCMEmbedding_cmFieldWord_g_iterate _ n a),
    mem_frobExitSet_iff P hp_q1 hp_discr hp_d]
  constructor
  · intro hm h
    exact h.2 hm
  · intro h
    by_contra hm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hm ((cmFieldWord_markEquiv (P.E s) p).symm τ).2
    · exact h ⟨hn, hm⟩

/-- Row `n` at the partner of `τ` at the exit `e` is occupied by an embedding of the CM type
exactly when `e + n` is an exit of `τ`. -/
theorem row_partner_occupied_iff_mem_frobExitSet (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr k) (hp_d : p ≠ P.d) (τ : P.Φ s) {e : ℕ}
    (he : e ∈ P.frobExitSet s p τ) (n : ℕ) :
    (∃ l : InfinitePlace (P.E s), ∀ a : 𝓞 (P.E s),
        reducedCMEmbedding p (Φ l) a =
          reducedCMEmbedding p (Φ (P.partner s p e τ)) a ^ p ^ n) ↔
      e + n ∈ P.frobExitSet s p τ := by
  have hpos : 0 < e := ((mem_frobExitSet_iff P hp_q1 hp_discr hp_d τ e).1 he).1
  have hcomm : (cmFieldWord (P.E s) p).g^[n]
      ((cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e] (Φ τ))) =
      (cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e + n] (Φ τ)) := by
    rw [add_comm e n, Function.iterate_add_apply]
    exact (((cmFieldWord (P.E s) p).comm.iterate_right n) _).symm
  rw [phi_partner P hp_q1 hp_discr hp_d τ he,
    row_occupied_iff_mark P hp_q1 hp_discr hp_d
      ((cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e + n] (Φ τ))) _ n
      (fun a ↦ by rw [← hcomm]; exact reducedCMEmbedding_cmFieldWord_g_iterate _ n a),
    (cmFieldWord (P.E s) p).cm, mem_frobExitSet_iff P hp_q1 hp_discr hp_d]
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

end Parameters

end ERH
