import Conjectures.CenterManuscripts.QuarticIntegerPredicates.Statement
import Conjectures.CenterManuscripts.QuarticIntegerPredicates.Arith
import Conjectures.CenterManuscripts.QuarticIntegerPredicates.QSys

/-!
Main reduction: the statement of quartic-system-fibres implies the statement of
quartic-integer-predicates. The ring and the map come from quartic-system-fibres
applied to the quadratic system of `QSys.lean`, whose projection set is
`{0}` together with `5 N + 1` and `5 Z + 2`; residues modulo five separate them.
-/

namespace QIP

open MvPolynomial

theorem target_of_qsf (hq : QsfHyp) : Target := by
  unfold QsfHyp at hq
  obtain ⟨A, hFG, hAQ, hrest⟩ := hq 8 sysH sysH_deg
  obtain ⟨f, hrange, hD⟩ := hrest
  unfold Target
  refine ⟨A, hFG, hAQ, ?_⟩
  intro D
  refine ⟨f, hrange, fun w => ?_⟩
  have hw : ∃ z : ℤ, ∃ k : ℕ, f w = (z : ℚ) / 146 ^ k := (hrange (f w)).1 ⟨w, rfl⟩
  have key : ∀ r : ℕ, D (5 * w.val + r) ↔
      ∃ N : ℤ, (N : ℚ) = 5 * f w + r ∧ S0 N := by
    intro r
    let ζ : A := 5 * w + (r : A)
    have hζ : (ζ : RatFunc ℚ) = 5 * w.val + r := by
      show A.val ζ = _
      simp only [ζ, map_add, map_mul, map_natCast, map_ofNat]
      rfl
    have hfζ : f ζ = 5 * f w + r := by
      simp only [ζ, map_add, map_mul, map_natCast, map_ofNat]
    rw [← hζ, ← hfζ]
    refine (show D (ζ : RatFunc ℚ) ↔ _ from hD ζ).trans ?_
    constructor
    · rintro ⟨n, hn0, hn⟩
      exact ⟨n 0, hn0, (sysH_iff (n 0)).1 ⟨n, rfl, hn⟩⟩
    · rintro ⟨N, hN, hS⟩
      obtain ⟨n, hn0, hn⟩ := (sysH_iff N).2 hS
      exact ⟨n, by rw [hn0]; exact hN, hn⟩
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at k0 k1 k2
  refine ⟨k0.trans ?_, k1.trans ?_, k2.trans ?_⟩
  · constructor
    · rintro ⟨N, hN, hS⟩
      obtain ⟨m, hm, hNm⟩ := int_of_five_mul hw (r := 0) (by rw [hN]; push_cast; ring)
      rcases hS with h | ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hm]; exact_mod_cast (by omega : m = 0)
      · exfalso; omega
      · exfalso; omega
    · intro h0
      exact ⟨0, by rw [h0]; norm_num, Or.inl rfl⟩
  · constructor
    · rintro ⟨N, hN, hS⟩
      obtain ⟨m, hm, hNm⟩ := int_of_five_mul hw (r := 1) (by rw [hN]; push_cast; ring)
      rcases hS with h | ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; omega
      · refine ⟨k, ?_⟩
        rw [hm]; exact_mod_cast (by omega : m = k)
      · exfalso; omega
    · rintro ⟨n, hn⟩
      exact ⟨5 * n + 1, by rw [hn]; push_cast; ring, Or.inr (Or.inl ⟨n, by ring⟩)⟩
  · constructor
    · rintro ⟨N, hN, hS⟩
      obtain ⟨m, hm, hNm⟩ := int_of_five_mul hw (r := 2) (by rw [hN]; push_cast; ring)
      rcases hS with h | ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; omega
      · exfalso; omega
      · exact ⟨m, hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨5 * n + 2, by rw [hn]; push_cast; ring, Or.inr (Or.inr ⟨n, rfl⟩)⟩

end QIP
