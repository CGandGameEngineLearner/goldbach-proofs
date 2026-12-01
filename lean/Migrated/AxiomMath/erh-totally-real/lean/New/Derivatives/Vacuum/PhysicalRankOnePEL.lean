import Lib.Shimura.IntegralModel.PELDataExistence
import New.Derivatives.Field.WeilData

/-!
# Rank-one PEL data for the physical CM type

The finite theta group, its Lagrangian, the padding and the cut degree can be
constructed with the specified CM type and the specified base place. We choose
a root of `X²-X+1` for the trace-one integer. The imaginary coefficient of the
form is a totally positive real multiple of the given Weil polarizer.
-/

noncomputable section

open NumberField NumberField.IsCMField Complex New.Variety

namespace New

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- Adding a distinguished infinite place leaves every embedding of the
physical CM type fixed. A primitive 5040th root gives at least two places. -/
abbrev basedWeilType (v : InfinitePlace E) : CMBase E where
  toCMType := inferInstance
  v₀ := v

omit [WeilData E] in
/-- A choice of `(1+√(-3))/2` in the physical integer ring. The conjugate
root could equally be chosen. -/
private theorem exists_eisenstein_traceOne [HasPrimitiveRoot5040 E] :
    ∃ β : 𝓞 E, star β = 1 - β ∧ β ^ 2 - β + 1 = 0 := by
  obtain ⟨η, hη⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E := E)
    (show 3 ∣ 5040 by decide)
  have hsum : 1 + η + η ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hη.geom_sum_eq_zero (by norm_num)
  have hinv := star_mul_self_of_isPrimitiveRoot (by decide : 3 ≠ 0) hη
  have hpow := hη.pow_eq_one
  refine ⟨-η, ?_, ?_⟩
  · rw [star_neg]
    linear_combination -hsum - η ^ 2 * hinv + star η * hpow
  · linear_combination hsum

/-- The imaginary coefficient of any PEL datum on the same type is the
physical polarizer times a totally positive element of the maximal real subfield. -/
theorem PEL.exists_positive_mul_weilPolarizer {E : Type} [Field E] [CMBase E] [WeilData E]
    (D : PEL E) : ∃ t : maximalRealSubfield E, D.ξ = (t : E) * WeilData.j ∧
      ∀ v : InfinitePlace E, 0 < (Φ v (t : E)).re := by
  have hξ : star D.ξ = -D.ξ := by
    apply (Φ (v₀ (E := E))).injective
    rw [map_star_complex, map_neg]
    apply Complex.ext <;> simp [D.xi_re_eq_zero]
  let t : maximalRealSubfield E := ⟨D.ξ / WeilData.j, mem_maximalRealSubfield_iff_star_eq.mpr
    (by simp [hξ])⟩
  have eqn : D.ξ = (t : E) * WeilData.j := by simp [t, WeilData.j_ne_zero]
  refine ⟨t, eqn, fun v ↦ ?_⟩
  have him := D.xi_im_pos v
  have ht : (Φ v (t : E)).im = 0 := by
    have h := congrArg (fun x : E ↦ (Φ v x).im) (mem_maximalRealSubfield_iff_star_eq.mp t.property)
    have heq : -((Φ v) (t : E)).im = ((Φ v) (t : E)).im := by simpa using h
    linarith
  rw [eqn, map_mul, Complex.mul_im, ht, zero_mul, add_zero] at him
  exact pos_of_mul_pos_left him (WeilData.im_pos v).le

/-- At every marked stage and base place, the same auxiliary integer works for
all multiples of the level, with rank one and a single trace-one root chosen
throughout. Its padding and its entire dual torsion group have order invertible
at the prescribed avoided places when the chosen level is a unit there. -/
theorem Parameters.exists_rankOnePEL_at {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) (v : InfinitePlace (P.E s))
    (avoid : Finset (FinPlace (P.E s))) :
    letI : CMBase (P.E s) := basedWeilType v
    ∃ β : 𝓞 (P.E s), β ^ 2 - β + 1 = 0 ∧ ∃ a : ℕ+, (∀ w ∈ avoid, ↑a ∉ w.asIdeal) ∧
      ∀ level : 𝓞 (P.E s), level ≠ 0 → ↑a ∣ level →
        ∃ D : PEL (P.E s), D.rank = 1 ∧ D.level = level ∧ D.β = β ∧
          (D.paddedNorm : 𝓞 (P.E s)) ∣ level ∧ (Nat.card D.dualTorsion : 𝓞 (P.E s)) ∣ level ∧
          ∃ t : maximalRealSubfield (P.E s), D.ξ = (t : P.E s) * WeilData.j ∧
            ∀ w : InfinitePlace (P.E s), 0 < (Φ w (t : P.E s)).re := by
  let : CMBase (P.E s) := basedWeilType v
  obtain ⟨β, hb, hquad⟩ := exists_eisenstein_traceOne (E := P.E s)
  obtain ⟨a, havoid, h⟩ := exists_pel_of_traceOne 1 β hb avoid
  refine ⟨β, hquad, a, havoid, fun level hne hd ↦ ?_⟩
  obtain ⟨D, hr, hlevel, hβ, hp, hT⟩ := h level hne hd
  exact ⟨D, hr, hlevel, hβ, hp, hT, D.exists_positive_mul_weilPolarizer⟩

end New
