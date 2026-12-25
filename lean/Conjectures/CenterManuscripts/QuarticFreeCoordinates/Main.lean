import Conjectures.CenterManuscripts.QuarticFreeCoordinates.Statement
import Conjectures.CenterManuscripts.QuarticFreeCoordinates.Arith
import Conjectures.CenterManuscripts.QuarticFreeCoordinates.QSys

/-!
Main reduction: the statement of quartic-system-fibres implies the statement of
quartic-free-coordinates. The ring and the map come from quartic-system-fibres
applied to the quadratic system of `QSys.lean`, built from DPRM (quadratic
form `DprmCore.dprm_quad'`) for the binary halting relation.
-/

namespace QFC

open MvPolynomial Encodable Nat.Partrec

theorem target_of_qsf (hq : QsfHyp) : Target := by
  obtain ⟨m, Qs, hdeg, hQ⟩ := DprmCore.dprm_quad' 2 _ DprmCore.rePred_halt2
  have hsys := fun N : ℤ => (sysH_iff_sysL Qs N).trans
    (sysL_iff (R := fun a b => ((Denumerable.ofNat Code a).eval b).Dom) hQ N)
  unfold QsfHyp at hq
  obtain ⟨A, hFG, hAQ, hrest⟩ := hq (m + 17) (sysH Qs) (sysH_deg hdeg)
  obtain ⟨f, -, hD⟩ := hrest
  unfold Target
  refine ⟨A, hFG, hAQ, ?_⟩
  intro D B W hW
  obtain ⟨c, hc⟩ := DprmCore.rePred_code hW
  refine ⟨encode c, fun e r _ => ?_⟩
  have key : ∀ z : Fin r → RatFunc ℚ, ∀ hz : ∀ j, z j ∈ A,
      (D (5 * B (encode c : ℕ) (B e (∑ j, z j ^ 2)) + 3) ↔
        ∃ i e' w : ℕ, ((Denumerable.ofNat Code i).eval e').Dom ∧
          (((5 * (((i : ℤ) + (((e' : ℤ) + w) ^ 2 + e')) ^ 2 + i) + 3 : ℤ)) : ℚ) =
          5 * ((((encode c : ℕ) : ℚ) + (((e : ℚ) + ∑ j, (f ⟨z j, hz j⟩) ^ 2) ^ 2 + e)) ^ 2 +
            ((encode c : ℕ) : ℚ)) + 3) := by
    intro z hz
    let zA : Fin r → A := fun j => ⟨z j, hz j⟩
    let ζ : A := ((5 : ℕ) : A) * ((((encode c : ℕ) : A) + ((((e : ℕ) : A) + ∑ j, zA j ^ 2) ^ 2 +
      ((e : ℕ) : A))) ^ 2 + ((encode c : ℕ) : A)) + ((3 : ℕ) : A)
    have hζ : (ζ : RatFunc ℚ) = 5 * B (encode c : ℕ) (B e (∑ j, z j ^ 2)) + 3 := by
      show A.val ζ = _
      simp only [ζ, zA, map_add, map_mul, map_pow, map_natCast, map_sum]
      norm_num [B]
    have hfζ : f ζ = 5 * ((((encode c : ℕ) : ℚ) + (((e : ℚ) + ∑ j, (f ⟨z j, hz j⟩) ^ 2) ^ 2 +
        e)) ^ 2 + ((encode c : ℕ) : ℚ)) + 3 := by
      simp only [ζ, zA, map_add, map_mul, map_pow, map_natCast, map_sum]
      norm_num
    rw [← hζ, ← hfζ]
    refine (show D (ζ : RatFunc ℚ) ↔ _ from hD ζ).trans ?_
    constructor
    · rintro ⟨n, hn0, hn⟩
      obtain ⟨i, e', w, hR, hN⟩ := (hsys (n 0)).1 ⟨n, rfl, hn⟩
      exact ⟨i, e', w, hR, by rw [← hN]; exact hn0⟩
    · rintro ⟨i, e', w, hR, hN⟩
      obtain ⟨n, hn0, hn⟩ := (hsys _).2 ⟨i, e', w, hR, rfl⟩
      exact ⟨n, by rw [hn0]; exact hN, hn⟩
  constructor
  · intro hWe
    refine ⟨fun _ => 0, fun _ => zero_mem A, ?_⟩
    refine (key _ (fun _ => zero_mem A)).2 ?_
    refine ⟨encode c, e, 0, ?_, ?_⟩
    · simpa [Denumerable.ofNat_encode] using (hc e).1 hWe
    · simp [show ∀ h, f ⟨(0 : RatFunc ℚ), h⟩ = 0 from fun h => map_zero f]
  · rintro ⟨z, hz, hDz⟩
    obtain ⟨i, e', w, hR, hN⟩ := (key z hz).1 hDz
    have hx0 : 0 ≤ ∑ j, (f ⟨z j, hz j⟩) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have h1 : (((encode c : ℕ) : ℚ) + (((e : ℚ) + ∑ j, (f ⟨z j, hz j⟩) ^ 2) ^ 2 + e)) ^ 2 +
        ((encode c : ℕ) : ℚ) = ((i : ℚ) + (((((e' + w) ^ 2 + e' : ℕ)) : ℚ))) ^ 2 + i := by
      push_cast at hN ⊢
      linarith
    obtain ⟨hi, h2⟩ := pair_inj (by positivity) h1
    have h2' : ((e : ℚ) + ∑ j, (f ⟨z j, hz j⟩) ^ 2) ^ 2 + e = ((e' : ℚ) + w) ^ 2 + e' := by
      rw [h2]; push_cast; ring
    obtain ⟨he, -⟩ := pair_inj hx0 h2'
    rw [← hi, ← he] at hR
    exact (hc e).2 (by simpa [Denumerable.ofNat_encode] using hR)

end QFC
