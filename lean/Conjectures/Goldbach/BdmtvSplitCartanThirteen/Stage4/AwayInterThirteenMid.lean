import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterThirteenCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterAlgebraCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`): Exact Away-Height Identities `inter13_Eclean1` & `inter13_Eclean2`

Uses `AwayInterThirteenCore` (`ptInter13`, `pairS13`, `gaussV13`, `v13_evalV_eq_pairS13`,
`v13_evalV_le_pairS13`, `v13_inter13_eq_pairS13_div`) and `AwayInterAlgebraCore` (`Eclean1`,
`Eclean2`, `div_cancel_Eclean1`, `div_cancel_Eclean2`, `Phi2_V`, `A2_V`, `Phi3_V`, `B2_V`,
`H_tan`, `qfPoly_tanLine_expand`) to prove:

1. `inter13_Eclean1 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :`
     `inter13 (ptDiff P (P0_pt ℚ)) (Eclean1 P) = padicValRat 13 (psi1PrimVal P)`
2. `inter13_Eclean2 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :`
     `inter13 (ptDiff P (P0_pt ℚ)) (Eclean2 P) = padicValRat 13 (psi2PrimVal P)`
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Polynomial Classical
open Finsupp (single single_eq_same single_eq_of_ne single_nonneg support_single_subset support_add
  mem_support_iff notMem_support_iff)
open MvPolynomial (C X aeval monomial coeff_C_mul coeff_X coeff_sum coeff_map coeff_monomial
  eval_C eval_X eval_map eval₂_C eval₂_X aeval_C aeval_X algebraMap_eq C_ne_zero funext_iff)

private instance fact13_i13 (F : Type*) [Field F] [CharZero F] : Fact ((13 : F) ≠ 0) := ⟨by norm_num⟩

private noncomputable abbrev ιQbar : ℚ →+* Qbar := Rat.castHom Qbar
private abbrev aZQ : ℤ →+* ℚ := algebraMap ℤ ℚ

section CoreMovingForms
/-! ## Section 4: Moving Forms & `v13_inter13_eq_pairS13_div` -/

/-- For any rational point `P ∈ Q_f(ℚ)` and `E : Div0 ℚ`, construct equal-degree integral forms `g0, h0`
moving `E` away from `{redPt13 P, redPt13 P0}` mod 13 (NO `SmoothAt13 E` required!). -/
theorem exists_moving_forms_13 (P : QfPoint ℚ) (E : Div0 ℚ) :
    ∃ (d : ℕ) (g0 h0 : V d ℤ) (_ : mapV d (Int.castRingHom k13) g0 ≠ 0)
      (_ : mapV d (Int.castRingHom k13) h0 ≠ 0)
      (hgQ : mapV d (algebraMap ℤ ℚ) g0 ≠ 0) (hhQ : mapV d (algebraMap ℤ ℚ) h0 ≠ 0),
      divNegPart E.1 ≤ divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ ∧
      divPosPart E.1 ≤ divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divNegPart E.1) ∧
      redPt13 (P0_pt Qbar) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divNegPart E.1) ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divPosPart E.1) ∧
      redPt13 (P0_pt Qbar) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divPosPart E.1) := by
  let PK := mapPt ιQbar P
  let P0K := P0_pt Qbar
  let rP := redPt13 PK
  let r0 := redPt13 P0K
  let S : Finset (QfPoint k13) := {rP, r0}
  have hrat_frob : ∀ Q : QfPoint ℚ, mapPt (frobenius k13 13) (redPt13 (mapPt ιQbar Q)) = redPt13 (mapPt ιQbar Q) := by
    intro Q
    rcases Quotient.exists_rep Q with ⟨t, rfl⟩
    -- Clear denominators to primitive integer triple `(a, b, c) ∈ ℤ³` with `¬ 13 ∣ gcd(a,b,c)`!
    let dn : ℤ := (t.x.den * t.y.den * t.z.den : ℕ)
    have hdn : (dn : ℚ) ≠ 0 := by positivity
    let a0 : ℤ := t.x.num * (t.y.den * t.z.den : ℕ)
    let b0 : ℤ := t.y.num * (t.x.den * t.z.den : ℕ)
    let c0 : ℤ := t.z.num * (t.x.den * t.y.den : ℕ)
    have hax : (a0 : ℚ) = (dn : ℚ) * t.x := by
      dsimp only [a0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.x]; ring
    have hby : (b0 : ℚ) = (dn : ℚ) * t.y := by
      dsimp only [b0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.y]; ring
    have hcz : (c0 : ℚ) = (dn : ℚ) * t.z := by
      dsimp only [c0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.z]; ring
    let g : ℤ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
    have hg_pos : 0 < g := by
      dsimp only [g]
      have hne0 : a0 ≠ 0 ∨ b0 ≠ 0 ∨ c0 ≠ 0 := by
        rcases t.hne with h | h | h
        · exact Or.inl fun e => h (by rw [e, Int.cast_zero] at hax; exact (mul_eq_zero.mp hax.symm).resolve_left hdn)
        · exact Or.inr (Or.inl fun e => h (by rw [e, Int.cast_zero] at hby; exact (mul_eq_zero.mp hby.symm).resolve_left hdn))
        · exact Or.inr (Or.inr fun e => h (by rw [e, Int.cast_zero] at hcz; exact (mul_eq_zero.mp hcz.symm).resolve_left hdn))
      have hne_g : Int.gcd (Int.gcd a0 b0 : ℤ) c0 ≠ 0 := fun h0 => by
        have hc := Int.gcd_eq_zero_iff.mp h0
        have hab := Int.gcd_eq_zero_iff.mp (by exact_mod_cast hc.1)
        rcases hne0 with h | h | h <;> tauto
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne_g)
    let a : ℤ := a0 / g; let b : ℤ := b0 / g; let c : ℤ := c0 / g
    have hga : g ∣ a0 := dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_left a0 b0)
    have hgb : g ∣ b0 := dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_right a0 b0)
    have hgc : g ∣ c0 := Int.gcd_dvd_right (Int.gcd a0 b0 : ℤ) c0
    have ha_eq : g * a = a0 := Int.mul_ediv_cancel' hga
    have hb_eq : g * b = b0 := Int.mul_ediv_cancel' hgb
    have hc_eq : g * c = c0 := Int.mul_ediv_cancel' hgc
    have hndvd : ¬ ((13 : ℤ) ∣ a ∧ (13 : ℤ) ∣ b ∧ (13 : ℤ) ∣ c) := by
      rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩
      let gN : ℕ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
      have hd : ∀ (x y : ℤ), g * x = y → (13 : ℤ) ∣ x → 13 * gN ∣ y.natAbs := by
        rintro x y hxy ⟨k, rfl⟩
        refine ⟨k.natAbs, ?_⟩
        have := congrArg Int.natAbs hxy.symm
        rw [Int.natAbs_mul, Int.natAbs_mul] at this
        simpa [g, gN, mul_comm, mul_left_comm, mul_assoc] using this
      have h13g : 13 * gN ∣ gN :=
        Nat.dvd_gcd (by change 13 * gN ∣ (Int.gcd a0 b0 : ℤ).natAbs; rw [Int.natAbs_natCast]; exact Nat.dvd_gcd (hd a a0 ha_eq ⟨a', ha'⟩) (hd b b0 hb_eq ⟨b', hb'⟩))
          (hd c c0 hc_eq ⟨c', hc'⟩)
      have hgN_pos : 0 < gN := Int.natCast_pos.mp hg_pos
      have hle : 13 * gN ≤ gN := Nat.le_of_dvd hgN_pos h13g
      omega
    have hredZ : ψ13 (a : O13) ≠ 0 ∨ ψ13 (b : O13) ≠ 0 ∨ ψ13 (c : O13) ≠ 0 := by
      by_contra hall; push Not at hall
      have hdvd_of : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
        by_contra hnd; exact ((isUnit_O13_iff_ψ13_ne_zero (n : O13)).mp (isUnit_intCast_O13 hnd)) hn
      exact hndvd ⟨hdvd_of a hall.1, hdvd_of b hall.2.1, hdvd_of c hall.2.2⟩
    have hQZ : qfPoly (a : O13) (b : O13) (c : O13) = 0 := by
      apply Subtype.ext
      rw [coe_qfPoly13, coe_zero13, coe_int13, coe_int13, coe_int13]
      have hQ0 : qfPoly (a0 : ℚ) (b0 : ℚ) (c0 : ℚ) = 0 := by
        rw [hax, hby, hcz, qfPoly_homog, t.hQ, mul_zero]
      have hQ1 : qfPoly (a : ℚ) (b : ℚ) (c : ℚ) = 0 := by
        have h := qfPoly_homog (g : ℚ) (a : ℚ) (b : ℚ) (c : ℚ)
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ha_eq, hb_eq, hc_eq, hQ0] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)))
      have hQ2 := congrArg ιQbar hQ1
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat] using hQ2
    have hpt_eq : mapPt ιQbar (⟦t⟧ : QfPoint ℚ) =
        mkPt ((a : O13) : Qbar) ((b : O13) : Qbar) ((c : O13) : Qbar)
          (by rcases hredZ with h | h | h
              · exact Or.inl fun e => h (by rw [show (a : O13) = 0 from Subtype.ext e, map_zero])
              · exact Or.inr (Or.inl fun e => h (by rw [show (b : O13) = 0 from Subtype.ext e, map_zero]))
              · exact Or.inr (Or.inr fun e => h (by rw [show (c : O13) = 0 from Subtype.ext e, map_zero])))
          (by rw [← coe_qfPoly13, hQZ, coe_zero13]) := by
      change mkPt (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) _ _ = _
      rw [mkPt_eq_iff]
      refine ⟨(g : Qbar) / (dn : Qbar), div_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)) (by exact_mod_cast hdn), ?_, ?_, ?_⟩
      · have := congrArg ιQbar hax; rw [← ha_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]
        field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
      · have := congrArg ιQbar hby; rw [← hb_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]
        field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
      · have := congrArg ιQbar hcz; rw [← hc_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]
        field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
    rw [hpt_eq, redPt13_mkPt_primitive hQZ hredZ]
    change mkPt _ _ _ _ _ = mkPt _ _ _ _ _
    rw [mkPt_eq_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩ <;> simp [frobenius_def, map_intCast, ZMod.pow_card]
  have hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · exact Finset.mem_insert_self _ _ |> fun h => by rwa [hrat_frob P]
    · rcases Finset.mem_singleton.mp hQ' with rfl
      have h0 : r0 = redPt13 (mapPt ιQbar (P0_pt ℚ)) := by simp [r0, P0K, mapPt_P0]
      rw [h0, hrat_frob (P0_pt ℚ), ← h0]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hS_sm : ∀ Q ∈ S, Q ≠ S13_pt := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · exact ratPt_redPt13_ne_S13_pt P
    · rcases Finset.mem_singleton.mp hQ' with rfl
      have h0 : P0K = mapPt ιQbar (P0_pt ℚ) := (mapPt_P0 ιQbar).symm
      simpa [r0, h0] using ratPt_redPt13_ne_S13_pt (P0_pt ℚ)
  -- Construct degree-1 separating forms `Psep : QfPoint k13 → V 1 ℤ` for `S = {rP, r0}` (at most 2 `𝔽_13`-points!)
  have hex_sep : ∃ (d2 : ℕ) (Psep : QfPoint k13 → V d2 ℤ),
      ∀ R ∈ S, ∀ Q ∈ S,
        ((∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q) → ¬ evalVZero (mapV d2 (Int.castRingHom k13) (Psep R)) Q) ∧
        ((∀ m : ℕ, (mapPt (frobenius k13 13))^[m] R ≠ Q) → evalVZero (mapV d2 (Int.castRingHom k13) (Psep R)) Q) := by
    have hfix : ∀ R ∈ S, ∀ m : ℕ, (mapPt (frobenius k13 13))^[m] R = R := by
      intro R hR m
      have h1 : mapPt (frobenius k13 13) R = R := by
        rcases Finset.mem_insert.mp hR with rfl | hR'
        · exact hrat_frob P
        · rcases Finset.mem_singleton.mp hR' with rfl
          have h0 : P0K = mapPt ιQbar (P0_pt ℚ) := (mapPt_P0 ιQbar).symm
          simpa [r0, h0] using hrat_frob (P0_pt ℚ)
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, h1]
    by_cases heq : rP = r0
    · refine ⟨1, fun _ => linFormV1 1 0 0, fun R hR Q hQ => ?_⟩
      have hRQ : R = Q := by
        rcases Finset.mem_insert.mp hR with rfl | hR' <;>
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · rfl
        · rw [Finset.mem_singleton.mp hQ']; exact heq
        · rw [Finset.mem_singleton.mp hR']; exact heq.symm
        · rw [Finset.mem_singleton.mp hR', Finset.mem_singleton.mp hQ']
      refine ⟨fun _ => ?_, fun h => absurd (h 0) (not_not.mpr hRQ)⟩
      have hQ0 : Q = r0 := by
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact heq
        · exact Finset.mem_singleton.mp hQ'
      rw [hQ0]
      have hr0_eq : r0 = mkPt (1 : k13) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) := by
        have h := redPt13_mkPt_primitive (x := (1 : O13)) (y := 0) (z := 0)
          (hneK := Or.inl (by rw [coe_one13]; exact one_ne_zero))
          (hQK := by rw [coe_one13, coe_zero13]; unfold qfPoly; ring)
          (by unfold qfPoly; ring) (Or.inl (by simp))
        simpa [r0, P0K, P0_pt, coe_one13, coe_zero13] using h
      rw [hr0_eq, evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]
      simp
    · -- `rP ≠ r0`: `r0 = [1:0:0]`, `rP` is a distinct `𝔽_13`-rational point!
      -- Use `L_r0 = X` (vanishes at `rP`? Maybe not!) — pick explicit integer lines separating `r0 = [1:0:0]` and `rP = [a:b:c]`!
      --Wait: for `r0 = [1:0:0]`, `y` or `z` is nonzero at `rP` (`rP ≠ [1:0:0]`!).
      -- So `L_rP` (vanishing at `r0`, nonzero at `rP`) is `Y` (if `b ≠ 0`) or `Z` (if `c ≠ 0`)!
      -- And `L_r0` (vanishing at `rP`, nonzero at `r0`) is `b*X - a*Y` (if `b ≠ 0`) or `c*X - a*Z` (if `c ≠ 0`)!
      -- Represent `rP` by integer coords `(a, b, c) ∈ ℤ³`!
      have hr0_eq : r0 = mkPt (1 : k13) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) := by
        have h := redPt13_mkPt_primitive (x := (1 : O13)) (y := 0) (z := 0)
          (hneK := Or.inl (by rw [coe_one13]; exact one_ne_zero))
          (hQK := by rw [coe_one13, coe_zero13]; unfold qfPoly; ring)
          (by unfold qfPoly; ring) (Or.inl (by simp))
        simpa [r0, P0K, P0_pt, coe_one13, coe_zero13] using h
      -- Clean extraction without nested existential:
      obtain ⟨a, b, c, hbc, hne_abc, hQ_abc, hrP_eq⟩ : ∃ (a b c : ℤ), ((b : k13) ≠ 0 ∨ (c : k13) ≠ 0) ∧
          ∃ (hne : (a : k13) ≠ 0 ∨ (b : k13) ≠ 0 ∨ (c : k13) ≠ 0) (hQ : qfPoly (a : k13) (b : k13) (c : k13) = 0),
          rP = mkPt (a : k13) (b : k13) (c : k13) hne hQ := by
        rcases Quotient.exists_rep P with ⟨t, ht⟩
        let dn : ℤ := (t.x.den * t.y.den * t.z.den : ℕ)
        have hdn : (dn : ℚ) ≠ 0 := by positivity
        let a0 : ℤ := t.x.num * (t.y.den * t.z.den : ℕ)
        let b0 : ℤ := t.y.num * (t.x.den * t.z.den : ℕ)
        let c0 : ℤ := t.z.num * (t.x.den * t.y.den : ℕ)
        have hax : (a0 : ℚ) = (dn : ℚ) * t.x := by dsimp [a0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.x]; ring
        have hby : (b0 : ℚ) = (dn : ℚ) * t.y := by dsimp [b0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.y]; ring
        have hcz : (c0 : ℚ) = (dn : ℚ) * t.z := by dsimp [c0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.z]; ring
        let g : ℤ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
        have hg_pos : 0 < g := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
          have hc := Int.gcd_eq_zero_iff.mp h0
          have hab := Int.gcd_eq_zero_iff.mp (by exact_mod_cast hc.1)
          rcases t.hne with h | h | h
          · exact h (by rw [hab.1, Int.cast_zero] at hax; exact (mul_eq_zero.mp hax.symm).resolve_left hdn)
          · exact h (by rw [hab.2, Int.cast_zero] at hby; exact (mul_eq_zero.mp hby.symm).resolve_left hdn)
          · exact h (by rw [hc.2, Int.cast_zero] at hcz; exact (mul_eq_zero.mp hcz.symm).resolve_left hdn))
        let a : ℤ := a0 / g; let b : ℤ := b0 / g; let c : ℤ := c0 / g
        have ha_eq : g * a = a0 := Int.mul_ediv_cancel' (dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_left a0 b0))
        have hb_eq : g * b = b0 := Int.mul_ediv_cancel' (dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_right a0 b0))
        have hc_eq : g * c = c0 := Int.mul_ediv_cancel' (Int.gcd_dvd_right (Int.gcd a0 b0 : ℤ) c0)
        have hredZ : ψ13 (a : O13) ≠ 0 ∨ ψ13 (b : O13) ≠ 0 ∨ ψ13 (c : O13) ≠ 0 := by
          by_contra hall; push Not at hall
          have hdvd_of : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
            by_contra hnd; exact ((isUnit_O13_iff_ψ13_ne_zero (n : O13)).mp (isUnit_intCast_O13 hnd)) hn
          rcases hdvd_of a hall.1 with ⟨a', ha'⟩; rcases hdvd_of b hall.2.1 with ⟨b', hb'⟩; rcases hdvd_of c hall.2.2 with ⟨c', hc'⟩
          let gN : ℕ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
          have hd : ∀ (x y : ℤ), g * x = y → (13 : ℤ) ∣ x → 13 * gN ∣ y.natAbs := by
            rintro x y hxy ⟨k, rfl⟩
            refine ⟨k.natAbs, ?_⟩
            have := congrArg Int.natAbs hxy.symm
            rw [Int.natAbs_mul, Int.natAbs_mul] at this
            simpa [g, gN, mul_comm, mul_left_comm, mul_assoc] using this
          have h13g : 13 * gN ∣ gN :=
            Nat.dvd_gcd (by change 13 * gN ∣ (Int.gcd a0 b0 : ℤ).natAbs; rw [Int.natAbs_natCast]; exact Nat.dvd_gcd (hd a a0 ha_eq ⟨a', ha'⟩) (hd b b0 hb_eq ⟨b', hb'⟩))
              (hd c c0 hc_eq ⟨c', hc'⟩)
          have hgN_pos : 0 < gN := Int.natCast_pos.mp hg_pos
          have hle : 13 * gN ≤ gN := Nat.le_of_dvd hgN_pos h13g
          omega
        have hredZ' : (a : k13) ≠ 0 ∨ (b : k13) ≠ 0 ∨ (c : k13) ≠ 0 := by simpa only [map_intCast] using hredZ
        have hQZ : qfPoly (a : O13) (b : O13) (c : O13) = 0 := by
          apply Subtype.ext
          rw [coe_qfPoly13, coe_zero13, coe_int13, coe_int13, coe_int13]
          have hQ0 : qfPoly (a0 : ℚ) (b0 : ℚ) (c0 : ℚ) = 0 := by rw [hax, hby, hcz, qfPoly_homog, t.hQ, mul_zero]
          have hQ1 : qfPoly (a : ℚ) (b : ℚ) (c : ℚ) = 0 := by
            have h := qfPoly_homog (g : ℚ) (a : ℚ) (b : ℚ) (c : ℚ)
            rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ha_eq, hb_eq, hc_eq, hQ0] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)))
          simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat] using congrArg ιQbar hQ1
        have hQk : qfPoly (a : k13) (b : k13) (c : k13) = 0 := by simpa [qfPoly, map_intCast, map_ofNat] using congrArg ψ13 hQZ
        have hrP_eq : rP = mkPt (a : k13) (b : k13) (c : k13) hredZ' hQk := by
          have hpt_eq : PK = mkPt ((a : O13) : Qbar) ((b : O13) : Qbar) ((c : O13) : Qbar)
              (by rcases hredZ with h | h | h
                  · exact Or.inl fun e => h (by rw [show (a : O13) = 0 from Subtype.ext e, map_zero])
                  · exact Or.inr (Or.inl fun e => h (by rw [show (b : O13) = 0 from Subtype.ext e, map_zero]))
                  · exact Or.inr (Or.inr fun e => h (by rw [show (c : O13) = 0 from Subtype.ext e, map_zero])))
              (by rw [← coe_qfPoly13, hQZ, coe_zero13]) := by
            dsimp only [PK]; rw [← ht]; change mkPt (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) _ _ = _; rw [mkPt_eq_iff]
            refine ⟨(g : Qbar) / (dn : Qbar), div_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)) (by exact_mod_cast hdn), ?_, ?_, ?_⟩
            · have := congrArg ιQbar hax; rw [← ha_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]; field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
            · have := congrArg ιQbar hby; rw [← hb_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]; field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
            · have := congrArg ιQbar hcz; rw [← hc_eq] at this; simp only [Int.cast_mul, map_mul, map_intCast] at this; rw [coe_int13]; field_simp [show (dn : Qbar) ≠ 0 by exact_mod_cast hdn]; linear_combination -this
          dsimp only [rP]; rw [hpt_eq, redPt13_mkPt_primitive hQZ hredZ, mkPt_eq_iff]
          exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
        have hbc : (b : k13) ≠ 0 ∨ (c : k13) ≠ 0 := by
          by_contra h; push Not at h
          apply heq; rw [hrP_eq, hr0_eq, mkPt_eq_iff]
          have ha : (a : k13) ≠ 0 := by rcases hredZ' with ha | hb | hc; exact ha; exact absurd h.1 hb; exact absurd h.2 hc
          exact ⟨(a : k13), ha, by ring, by simp [h.1], by simp [h.2]⟩
        exact ⟨a, b, c, hbc, hredZ', hQk, hrP_eq⟩
      let L_rP : V 1 ℤ := if (b : k13) ≠ 0 then linFormV1 0 1 0 else linFormV1 0 0 1
      let L_r0 : V 1 ℤ := if (b : k13) ≠ 0 then linFormV1 b (-a) 0 else linFormV1 c 0 (-a)
      refine ⟨1, fun R => if R = rP then L_rP else L_r0, fun R hR Q hQ => ?_⟩
      constructor
      · rintro ⟨m, hm⟩; rw [hfix R hR m] at hm; subst hm
        rcases Finset.mem_insert.mp hR with rfl | hR'
        · dsimp only; rw [if_pos rfl, hrP_eq, evalVZero_mkPt]
          by_cases hb : (b : k13) ≠ 0
          · dsimp only [L_rP]; rw [if_pos hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQ_abc]; simpa using hb
          · dsimp only [L_rP]; rw [if_neg hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQ_abc]
            simpa using hbc.resolve_left hb
        · rcases Finset.mem_singleton.mp hR' with rfl
          dsimp only; rw [if_neg (Ne.symm heq), hr0_eq, evalVZero_mkPt]
          by_cases hb : (b : k13) ≠ 0
          · dsimp only [L_r0]; rw [if_pos hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simpa using hb
          · dsimp only [L_r0]; rw [if_neg hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]
            simpa using hbc.resolve_left hb
      · intro hne_m
        have hRQ : R ≠ Q := fun h => hne_m 0 h
        rcases Finset.mem_insert.mp hR with rfl | hR'
        · have hQr0 : Q = r0 := (Finset.mem_insert.mp hQ).resolve_left hRQ.symm |> Finset.mem_singleton.mp
          dsimp only; rw [hQr0, if_pos rfl, hr0_eq, evalVZero_mkPt]
          by_cases hb : (b : k13) ≠ 0
          · dsimp only [L_rP]; rw [if_pos hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simp
          · dsimp only [L_rP]; rw [if_neg hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simp
        · rcases Finset.mem_singleton.mp hR' with rfl
          have hQrP : Q = rP := by
            rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · rfl
            · exact absurd (Finset.mem_singleton.mp hQ').symm hRQ
          dsimp only; rw [hQrP, if_neg (Ne.symm heq), hrP_eq, evalVZero_mkPt]
          by_cases hb : (b : k13) ≠ 0
          · dsimp only [L_r0]; rw [if_pos hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQ_abc]; simp; ring
          · dsimp only [L_r0]; rw [if_neg hb, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQ_abc]; simp; ring
  obtain ⟨d2, Psep, hPsep⟩ := hex_sep
  let d0 : ℕ := max (degDiv (divNegPart E.1)).toNat (degDiv (divPosPart E.1)).toNat + 2
  have huniq : ∀ Q ∈ S, ∃! R ∈ S, ∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q := fun Q hQ => by
    refine ⟨Q, ⟨hQ, ⟨0, rfl⟩⟩, ?_⟩
    rintro R ⟨hR, m, hm⟩
    have h1 : mapPt (frobenius k13 13) R = R := by
      rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact hrat_frob P
      · rcases Finset.mem_singleton.mp hR' with rfl
        have h0 : P0K = mapPt ιQbar (P0_pt ℚ) := (mapPt_P0 ιQbar).symm
        simpa [r0, h0] using hrat_frob (P0_pt ℚ)
    have hf : ∀ k, (mapPt (frobenius k13 13))^[k] R = R := fun k => by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, h1]
    rw [hf m] at hm; exact hm
  obtain ⟨g0, hgQ, hg_hom, hg_av, _⟩ := exists_avoiding_form_eff_13 (divNegPart_nonneg E.1) S hS_frob
    (fun Q hQ _ => hS_sm Q hQ) (d := d0) (by dsimp only [d0]; omega) (Finset.Subset.refl S) huniq hPsep
  obtain ⟨h0, hhQ, hh_hom, hh_av, _⟩ := exists_avoiding_form_eff_13 (divPosPart_nonneg E.1) S hS_frob
    (fun Q hQ _ => hS_sm Q hQ) (d := d0) (by dsimp only [d0]; omega) (Finset.Subset.refl S) huniq hPsep
  -- Make `g0, h0` primitive mod 13 (divide out highest power of 13 without changing `divHom`!)
  have hprim_div : ∀ (F : V (d0 + d2) ℤ) (hFQ : mapV (d0 + d2) (algebraMap ℤ ℚ) F ≠ 0),
      ∃ (F' : V (d0 + d2) ℤ) (hF'k : mapV (d0 + d2) (Int.castRingHom k13) F' ≠ 0)
        (hF'Q : mapV (d0 + d2) (algebraMap ℤ ℚ) F' ≠ 0),
        divHom (d0 + d2) (mapV (d0 + d2) (algebraMap ℤ ℚ) F') hF'Q =
        divHom (d0 + d2) (mapV (d0 + d2) (algebraMap ℤ ℚ) F) hFQ := by
    intro F hFQ
    have hF_ne : F ≠ 0 := fun h0 => hFQ (by rw [h0, mapV_zero])
    let c : ℕ := Finset.univ.gcd (fun m : ReducedMon (d0 + d2) => (F m).natAbs)
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => hF_ne (by
      ext m; have := Finset.gcd_eq_zero_iff.mp h0 m (Finset.mem_univ m)
      exact Int.natAbs_eq_zero.mp this)
    have hc_dvd : ∀ m, (c : ℤ) ∣ F m := fun m =>
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ m))
    let F' : V (d0 + d2) ℤ := fun m => F m / (c : ℤ)
    have hF_eq : F = (c : ℤ) • F' := by ext m; exact (Int.mul_ediv_cancel' (hc_dvd m)).symm
    have hF'k : mapV (d0 + d2) (Int.castRingHom k13) F' ≠ 0 := by
      intro h0
      have h13_all : ∀ m, (13 : ℤ) ∣ F' m := fun m => by
        have hm := congrFun h0 m
        change ((F' m : ℤ) : k13) = 0 at hm
        by_contra hnd
        have hu : IsUnit ((F' m : ℤ) : O13) := isUnit_intCast_O13 hnd
        have hne := (isUnit_O13_iff_ψ13_ne_zero _).mp hu
        rw [map_intCast] at hne; exact hne hm
      have h13c : 13 * c ∣ c := Finset.dvd_gcd fun m _ => by
        rcases h13_all m with ⟨k, hk⟩
        have h1 : (F m).natAbs = 13 * c * k.natAbs := by
          have := congrArg Int.natAbs (congrFun hF_eq m)
          rw [Pi.smul_apply, smul_eq_mul, hk, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact ⟨k.natAbs, h1⟩
      have hle : 13 * c ≤ c := Nat.le_of_dvd hc_pos h13c
      omega
    have hF'Q : mapV (d0 + d2) (algebraMap ℤ ℚ) F' ≠ 0 := fun h0 => hFQ (by rw [hF_eq, mapV_smul, h0, smul_zero])
    have hscQ : mapV (d0 + d2) (algebraMap ℤ ℚ) F = (c : ℚ) • mapV (d0 + d2) (algebraMap ℤ ℚ) F' := by
      rw [hF_eq, mapV_smul]; rfl
    refine ⟨F', hF'k, hF'Q, ?_⟩
    exact ((divHom_congr hscQ hFQ (smul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)) hF'Q)).trans
      (divHom_smul (d0 + d2) (Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)) hF'Q)).symm
  obtain ⟨g', hg'k, hg'Q, hg'div⟩ := hprim_div g0 hgQ
  obtain ⟨h', hh'k, hh'Q, hh'div⟩ := hprim_div h0 hhQ
  refine ⟨d0 + d2, g', h', hg'k, hh'k, hg'Q, hh'Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg'div]; exact (mem_homSpace_iff.mp hg_hom) hgQ
  · rw [hh'div]; exact (mem_homSpace_iff.mp hh_hom) hhQ
  · rw [hg'div]; exact hg_av rP (Finset.mem_insert_self _ _)
  · rw [hg'div]; exact hg_av r0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [hh'div]; exact hh_av rP (Finset.mem_insert_self _ _)
  · rw [hh'div]; exact hh_av r0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma notMem_divHom_of_avoid_sub {d : ℕ} {g0 : V d ℤ} (hgQ : mapV d (algebraMap ℤ ℚ) g0 ≠ 0)
    (hgK : mapV d iO13 (mapV d iZO13 g0) ≠ 0)
    (hdiv_gK : divHom d (mapV d iO13 (mapV d iZO13 g0)) hgK = mapDiv ιQbar (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ))
    {Q : QfPoint ℚ} {A : Stage2.Div ℚ} (hA0 : A (ptPlace Q) = 0)
    (hav : redPt13 (mapPt ιQbar Q) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - A)) :
    ptPlace (mapPt ιQbar Q) ∉ (divHom d (mapV d iO13 (mapV d iZO13 g0)) hgK).support := fun hm => by
  rw [hdiv_gK] at hm
  have h1 : (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ) (ptPlace Q) ≠ 0 := by
    have := Finsupp.mem_support_iff.mp hm; rwa [mapDiv_ptPlace_apply_self] at this
  have hnn : 0 ≤ (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ) (ptPlace Q) :=
    divHom_nonneg d (mapV d (algebraMap ℤ ℚ) g0) hgQ (ptPlace Q)
  have hpos : 0 < (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - A) (ptPlace Q) := by
    change 0 < (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ) (ptPlace Q) - A (ptPlace Q); omega
  have hm' : ptPlace (mapPt ιQbar Q) ∈ (mapDiv ιQbar (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - A)).support :=
    Finsupp.mem_support_iff.mpr (by rw [mapDiv_ptPlace_apply_self]; omega)
  have hmem := mem_redPts13_of_support hm'
  rw [ptOfPlaceQbar_ptPlace] at hmem
  exact hav hmem

private lemma evalDiv_ptDiff_ratio_13 {d : ℕ} {g0 h0 : V d ℤ}
    {hgQ : mapV d (algebraMap ℤ ℚ) g0 ≠ 0} {hhQ : mapV d (algebraMap ℤ ℚ) h0 ≠ 0}
    {P : QfPoint ℚ} (hP0 : P ≠ P0_pt ℚ)
    (p : PrimPt13 (mapPt ιQbar P)) (p0 : PrimPt13 (P0_pt Qbar))
    (hgp_ne : evalV d (mapV d iZO13 g0) p.x p.y p.z ≠ 0)
    (hgp0_ne : evalV d (mapV d iZO13 g0) p0.x p0.y p0.z ≠ 0)
    (hdisj_D_f : Disjoint (ptDiff P (P0_pt ℚ)).1.support
      (divFuncRaw (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hhQ /
        toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hgQ)).support) :
    ιQbar (evalDiv (toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hhQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hgQ) (ptDiff P (P0_pt ℚ)).1) =
      (((evalV d (mapV d iZO13 h0) p.x p.y p.z : O13) : Qbar) /
        ((evalV d (mapV d iZO13 g0) p.x p.y p.z : O13) : Qbar)) /
      (((evalV d (mapV d iZO13 h0) p0.x p0.y p0.z : O13) : Qbar) /
        ((evalV d (mapV d iZO13 g0) p0.x p0.y p0.z : O13) : Qbar)) := by
  let f : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hhQ /
    toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hgQ
  have hmap_g : mapV d iO13 (mapV d iZO13 g0) = mapV d ιQbar (mapV d (algebraMap ℤ ℚ) g0) := by
    ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hmap_h : mapV d iO13 (mapV d iZO13 h0) = mapV d ιQbar (mapV d (algebraMap ℤ ℚ) h0) := by
    ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hD_map : mapDiv ιQbar (ptDiff P (P0_pt ℚ)).1 =
      Finsupp.single (ptPlace (mapPt ιQbar P)) 1 - Finsupp.single (ptPlace (P0_pt Qbar)) 1 := by
    simp [ptDiff, map_sub, mapDiv_ptPlace, mapPt_P0]
  have hf_map : mapFuncField ιQbar f.val =
      toFuncField d (mapV d iO13 (mapV d iZO13 h0)) / toFuncField d (mapV d iO13 (mapV d iZO13 g0)) := by
    dsimp only [f]; rw [Units.val_div_eq_div_val, map_div₀]
    change mapFuncField ιQbar (toFuncField d _) / mapFuncField ιQbar (toFuncField d _) = _
    rw [mapFuncField_toFuncField, mapFuncField_toFuncField, hmap_h, hmap_g]
  rw [← evalDiv_mapDiv ιQbar f hdisj_D_f.symm, hD_map]
  have hPK_ne : ptPlace (mapPt ιQbar P) ≠ ptPlace (P0_pt Qbar) := fun h => by
    have h1 : mapDiv ιQbar (Finsupp.single (ptPlace P) (1 : ℤ)) =
        mapDiv ιQbar (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) := by
      rw [mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P0]; exact congrArg (fun u => Finsupp.single u (1 : ℤ)) h
    have h2 := mapDiv_injective ιQbar h1
    have h3 : ptPlace P = ptPlace (P0_pt ℚ) := by
      have := congrArg (fun D : Stage2.Div ℚ => D (ptPlace P)) h2
      by_contra hne; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this; omega
    exact hP0 (ptPlace_injective ℚ h3)
  have hsupp : (Finsupp.single (ptPlace (mapPt ιQbar P)) (1 : ℤ) - Finsupp.single (ptPlace (P0_pt Qbar)) 1).support =
      {ptPlace (mapPt ιQbar P), ptPlace (P0_pt Qbar)} := by
    ext v; simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : v = ptPlace (mapPt ιQbar P)
    · subst h1; simp [Finsupp.single_eq_of_ne hPK_ne]
    · by_cases h2 : v = ptPlace (P0_pt Qbar)
      · subst h2; simp [Finsupp.single_eq_of_ne h1]
      · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h1, h2]
  unfold evalDiv
  rw [hsupp, Finset.prod_pair hPK_ne]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hPK_ne,
    Finsupp.single_eq_of_ne hPK_ne.symm, sub_zero, zero_sub, zpow_one, zpow_neg_one, ← div_eq_mul_inv]
  have hnrP : normRes (ptPlace (mapPt ιQbar P)) (mapFuncFieldUnit ιQbar f).val =
      ((evalV d (mapV d iZO13 h0) p.x p.y p.z : O13) : Qbar) /
      ((evalV d (mapV d iZO13 g0) p.x p.y p.z : O13) : Qbar) := by
    change normRes (ptPlace (mapPt ιQbar P)) (mapFuncField ιQbar f.val) = _
    rw [hf_map]; conv_lhs => rw [p.hP]
    rw [normRes_ptPlace_divHomRatio _ _ p.hneK p.hQK (by rw [mapV_evalV_O13]; exact fun h => hgp_ne (Subtype.ext h)),
      mapV_evalV_O13, mapV_evalV_O13]
  have hnrP0 : normRes (ptPlace (P0_pt Qbar)) (mapFuncFieldUnit ιQbar f).val =
      ((evalV d (mapV d iZO13 h0) p0.x p0.y p0.z : O13) : Qbar) /
      ((evalV d (mapV d iZO13 g0) p0.x p0.y p0.z : O13) : Qbar) := by
    change normRes (ptPlace (P0_pt Qbar)) (mapFuncField ιQbar f.val) = _
    rw [hf_map]; conv_lhs => rw [p0.hP]
    rw [normRes_ptPlace_divHomRatio _ _ p0.hneK p0.hQK (by rw [mapV_evalV_O13]; exact fun h => hgp0_ne (Subtype.ext h)),
      mapV_evalV_O13, mapV_evalV_O13]
  rw [hnrP, hnrP0]

private lemma inter13_eq_padicValRat_moving {d : ℕ} {g0 h0 : V d ℤ}
    {hgQ : mapV d (algebraMap ℤ ℚ) g0 ≠ 0} {hhQ : mapV d (algebraMap ℤ ℚ) h0 ≠ 0}
    {P : QfPoint ℚ} {E : Div0 ℚ}
    (hdisj : Disjoint (ptDiff P (P0_pt ℚ)).1.support E.1.support)
    (hgP : redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divNegPart E.1))
    (hg0 : redPt13 (P0_pt Qbar) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divNegPart E.1))
    (hhP : redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divPosPart E.1))
    (hh0 : redPt13 (P0_pt Qbar) ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divPosPart E.1)) :
    let f : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hhQ /
      toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hgQ
    Disjoint (ptDiff P (P0_pt ℚ)).1.support (divFuncRaw f).support ∧
    inter13 (ptDiff P (P0_pt ℚ)) E = padicValRat 13 (evalDiv f (ptDiff P (P0_pt ℚ)).1) := by
  intro f
  let D : Div0 ℚ := ptDiff P (P0_pt ℚ)
  have hD_sm : SmoothAt13 D.1 := fun hS => by
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hS) with h1 | h2
    · exact smoothAt13_ratPt P h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  let Rg : Stage2.Div ℚ := divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divNegPart E.1
  let Rh : Stage2.Div ℚ := divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divPosPart E.1
  have hdiv_f : divFuncRaw f = divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ - divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ := by
    ext v; simp [f, divHom, divFuncRaw_apply, ordAt_div]
  let E_R : Div0 ℚ := ⟨Rg - Rh, by
      change degDiv (Rg - Rh) = 0
      have hsub : Rg - Rh = divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ - divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ + E.1 := by
        dsimp only [Rg, Rh]; have hpn := divPosPart_sub_divNegPart E.1; ext v
        have hv := congrArg (fun x : Stage2.Div ℚ => x v) hpn
        simp only [Finsupp.add_apply, Finsupp.sub_apply] at hv ⊢; omega
      rw [hsub, map_add, map_sub, degDiv_divHom, degDiv_divHom, sub_self, zero_add]; exact E.2⟩
  have hE_eq : E = divFunc f + E_R := by
    apply Subtype.ext; change E.1 = divFuncRaw f + (Rg - Rh)
    rw [hdiv_f]; dsimp only [Rg, Rh]; have hpn := divPosPart_sub_divNegPart E.1; ext v
    have hv := congrArg (fun x : Stage2.Div ℚ => x v) hpn
    simp only [Finsupp.add_apply, Finsupp.sub_apply] at hv ⊢; omega
  have hred_single : ∀ Q : QfPoint ℚ, redPts13 (Finsupp.single (ptPlace Q) (1 : ℤ)) ⊆ {redPt13 (mapPt ιQbar Q)} := by
    intro Q x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have hpos : divPosPart (Finsupp.single (ptPlace Q) (1 : ℤ)) = Finsupp.single (ptPlace Q) 1 := by
      ext u; by_cases hu : u = ptPlace Q <;> simp [divPosPart, hu]
    have hneg : divNegPart (Finsupp.single (ptPlace Q) (1 : ℤ)) = 0 := by
      ext u; by_cases hu : u = ptPlace Q <;> simp [divNegPart, hu]
    rw [hpos, hneg, add_zero, mapDiv_ptPlace] at hv
    have hv' := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    subst hv'; rw [ptOfPlaceQbar_ptPlace]; exact Finset.mem_singleton_self _
  have hredD_sub : redPts13 D.1 ⊆ {redPt13 (mapPt ιQbar P), redPt13 (P0_pt Qbar)} := by
    refine (redPts13_sub_subset _ _).trans (Finset.union_subset ?_ ?_)
    · exact (hred_single P).trans (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self _ _)
    · exact (hred_single (P0_pt ℚ)).trans (by intro x hx; rw [Finset.mem_singleton.mp hx, mapPt_P0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hdisj_R : DisjRed13 D.1 E_R.1 := by
    refine Disjoint.mono hredD_sub (redPts13_sub_subset Rg Rh) ?_
    rw [Finset.disjoint_left]; intro x hx hmem
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_union.mp hmem with h | h; exact hgP h; exact hhP h
    · rcases Finset.mem_singleton.mp hx' with rfl
      rcases Finset.mem_union.mp hmem with h | h; exact hg0 h; exact hh0 h
  have hdisj_D_R : Disjoint D.1.support E_R.1.support := disjoint_of_disjRed13 hdisj_R
  have hdisj_D_f : Disjoint D.1.support (divFuncRaw f).support := by
    have h1 : divFuncRaw f = E.1 - E_R.1 := by
      have := congrArg Subtype.val hE_eq; change E.1 = divFuncRaw f + E_R.1 at this; rw [this]; abel
    rw [h1]; exact Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hdisj, hdisj_D_R⟩)
  refine ⟨hdisj_D_f, ?_⟩
  have h1 := inter13_add_right (D := D) (E1 := divFunc f) (E2 := E_R) hD_sm hdisj_D_f hdisj_D_R
  rw [← hE_eq, inter13_divFunc_right hD_sm f hdisj_D_f,
    inter13_eq_zero_of_disjRed13 hD_sm hdisj_R, add_zero] at h1
  exact h1

private lemma pairS13_ratio_of_moving {P : QfPoint ℚ} (hP0 : P ≠ P0_pt ℚ) (E : Div0 ℚ)
    (hdisj : Disjoint (ptDiff P (P0_pt ℚ)).1.support E.1.support)
    {Dg Dh : Stage2.Div ℚ}
    (hgP : redPt13 (mapPt ιQbar P) ∉ redPts13 (Dg - divNegPart E.1))
    (hg0 : redPt13 (P0_pt Qbar) ∉ redPts13 (Dg - divNegPart E.1))
    (hhP : redPt13 (mapPt ιQbar P) ∉ redPts13 (Dh - divPosPart E.1))
    (hh0 : redPt13 (P0_pt Qbar) ∉ redPts13 (Dh - divPosPart E.1)) :
    (pairS13 (mapPt ιQbar P) (mapDiv ιQbar Dh) / pairS13 (mapPt ιQbar P) (mapDiv ιQbar Dg)) /
    (pairS13 (P0_pt Qbar) (mapDiv ιQbar Dh) / pairS13 (P0_pt Qbar) (mapDiv ιQbar Dg)) =
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar E.1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar E.1) := by
  have hnot_P_E : ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar E.1).support := fun hm => by
    have h1 := Finsupp.mem_support_iff.mp hm; rw [mapDiv_ptPlace_apply_self] at h1
    exact Finset.disjoint_left.mp hdisj
      (Finsupp.mem_support_iff.mpr (by simp [ptDiff, Finsupp.single_eq_of_ne (fun h => hP0 (ptPlace_injective ℚ h))]))
      (Finsupp.mem_support_iff.mpr h1)
  have hnot_P0_E : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar E.1).support := fun hm => by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm] at hm
    have h1 := Finsupp.mem_support_iff.mp hm; rw [mapDiv_ptPlace_apply_self] at h1
    exact Finset.disjoint_left.mp hdisj
      (Finsupp.mem_support_iff.mpr (by simp [ptDiff, Finsupp.single_eq_of_ne (fun h => hP0 (ptPlace_injective ℚ h).symm)]))
      (Finsupp.mem_support_iff.mpr h1)
  have hnot_part : ∀ (Q : QfPoint ℚ) (hQ : ptPlace (mapPt ιQbar Q) ∉ (mapDiv ιQbar E.1).support),
      ptPlace (mapPt ιQbar Q) ∉ (mapDiv ιQbar (divPosPart E.1)).support ∧
      ptPlace (mapPt ιQbar Q) ∉ (mapDiv ιQbar (divNegPart E.1)).support := fun Q hQ => by
    have hE0 : E.1 (ptPlace Q) = 0 := by
      have := Finsupp.notMem_support_iff.mp hQ; rwa [mapDiv_ptPlace_apply_self] at this
    exact ⟨Finsupp.notMem_support_iff.mpr (by rw [mapDiv_ptPlace_apply_self]; simp [divPosPart, hE0]),
      Finsupp.notMem_support_iff.mpr (by rw [mapDiv_ptPlace_apply_self]; simp [divNegPart, hE0])⟩
  have hnot_Rg_P : ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar (Dg - divNegPart E.1)).support := fun hm =>
    hgP (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  have hnot_Rh_P : ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar (Dh - divPosPart E.1)).support := fun hm =>
    hhP (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  have hnot_Rg_P0 : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (Dg - divNegPart E.1)).support := fun hm =>
    hg0 (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  have hnot_Rh_P0 : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (Dh - divPosPart E.1)).support := fun hm =>
    hh0 (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  obtain ⟨hP_Ep, hP_En⟩ := hnot_part P hnot_P_E
  obtain ⟨hP0_Ep, hP0_En⟩ := hnot_part (P0_pt ℚ) (by rw [mapPt_P0]; exact hnot_P0_E)
  rw [mapPt_P0] at hP0_Ep hP0_En
  have hg_split : Dg = divNegPart E.1 + (Dg - divNegPart E.1) := (add_sub_cancel _ _).symm
  have hh_split : Dh = divPosPart E.1 + (Dh - divPosPart E.1) := (add_sub_cancel _ _).symm
  rw [hh_split, hg_split, map_add, map_add,
    pairS13_add hP_Ep hnot_Rh_P, pairS13_add hP_En hnot_Rg_P,
    pairS13_add hP0_Ep hnot_Rh_P0, pairS13_add hP0_En hnot_Rg_P0,
    pairS13_mapDiv_eq_one_of_notMem_redPts13 hhP, pairS13_mapDiv_eq_one_of_notMem_redPts13 hgP,
    pairS13_mapDiv_eq_one_of_notMem_redPts13 hh0, pairS13_mapDiv_eq_one_of_notMem_redPts13 hg0,
    mul_one, mul_one, mul_one, mul_one]
  conv_rhs => rw [← divPosPart_sub_divNegPart E.1, map_sub, pairS13_sub hP_Ep hP_En, pairS13_sub hP0_Ep hP0_En]

/-- **Master `q = 13` Bridge Theorem** (NO `SmoothAt13 E` required!):
for any `P : QfPoint ℚ`, `hP0 : P ≠ P0_pt ℚ`, and `E : Div0 ℚ` disjoint from `ptDiff P (P0_pt ℚ)`,
`(v13 13) ^ (inter13 (ptDiff P (P0_pt ℚ)) E) = pairS13 (mapPt ιQbar P) (mapDiv ιQbar E.1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar E.1)`. -/
theorem v13_inter13_eq_pairS13_div {P : QfPoint ℚ} (hP0 : P ≠ P0_pt ℚ) (E : Div0 ℚ)
    (hdisj : Disjoint (ptDiff P (P0_pt ℚ)).1.support E.1.support) :
    (v13 (13 : Qbar)) ^ (inter13 (ptDiff P (P0_pt ℚ)) E) =
      pairS13 (mapPt ιQbar P) (mapDiv ιQbar E.1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar E.1) := by
  obtain ⟨d, g0, h0, hgk, hhk, hgQ, hhQ, _hEn, _hEp, hgP, hg0, hhP, hh0⟩ := exists_moving_forms_13 P E
  let f : (QfFuncField ℚ)ˣ := toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) h0) hhQ /
    toFuncFieldUnit d (mapV d (algebraMap ℤ ℚ) g0) hgQ
  obtain ⟨hdisj_D_f, hinter_eq⟩ := inter13_eq_padicValRat_moving hdisj hgP hg0 hhP hh0
  have hev_ne : evalDiv f (ptDiff P (P0_pt ℚ)).1 ≠ 0 := by
    unfold evalDiv
    refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ (normRes_ne_zero v ?_)
    have hnot : v ∉ (divFuncRaw f).support := Finset.disjoint_left.mp hdisj_D_f hv
    simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
  rw [hinter_eq, ← v13_rat_eq_pow (evalDiv f (ptDiff P (P0_pt ℚ)).1) hev_ne]
  obtain ⟨p⟩ := exists_primPt13 (mapPt ιQbar P)
  obtain ⟨p0⟩ := exists_primPt13 (P0_pt Qbar)
  have hmap_g : mapV d iO13 (mapV d iZO13 g0) = mapV d ιQbar (mapV d (algebraMap ℤ ℚ) g0) := by
    ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hmap_h : mapV d iO13 (mapV d iZO13 h0) = mapV d ιQbar (mapV d (algebraMap ℤ ℚ) h0) := by
    ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hgK : mapV d iO13 (mapV d iZO13 g0) ≠ 0 := by
    rw [hmap_g]; exact fun h => hgQ (by ext m; exact ιQbar.injective ((congrFun h m).trans (map_zero _).symm))
  have hhK : mapV d iO13 (mapV d iZO13 h0) ≠ 0 := by
    rw [hmap_h]; exact fun h => hhQ (by ext m; exact ιQbar.injective ((congrFun h m).trans (map_zero _).symm))
  have hdiv_gK : divHom d (mapV d iO13 (mapV d iZO13 g0)) hgK = mapDiv ιQbar (divHom d (mapV d (algebraMap ℤ ℚ) g0) hgQ) := by
    rw [mapDiv_divHom]; exact divHom_congr hmap_g hgK _
  have hdiv_hK : divHom d (mapV d iO13 (mapV d iZO13 h0)) hhK = mapDiv ιQbar (divHom d (mapV d (algebraMap ℤ ℚ) h0) hhQ) := by
    rw [mapDiv_divHom]; exact divHom_congr hmap_h hhK _
  have hE0_P : E.1 (ptPlace P) = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj
    (Finsupp.mem_support_iff.mpr (by simp [ptDiff, Finsupp.single_eq_of_ne (fun h => hP0 (ptPlace_injective ℚ h))])))
  have hE0_P0 : E.1 (ptPlace (P0_pt ℚ)) = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj
    (Finsupp.mem_support_iff.mpr (by simp [ptDiff, Finsupp.single_eq_of_ne (fun h => hP0 (ptPlace_injective ℚ h).symm)])))
  have hnot_P_g := notMem_divHom_of_avoid_sub hgQ hgK hdiv_gK (A := divNegPart E.1) (by simp [divNegPart, hE0_P]) hgP
  have hnot_P_h := notMem_divHom_of_avoid_sub hhQ hhK hdiv_hK (A := divPosPart E.1) (by simp [divPosPart, hE0_P]) hhP
  have hnot_P0_g : ptPlace (P0_pt Qbar) ∉ (divHom d (mapV d iO13 (mapV d iZO13 g0)) hgK).support := by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm]
    exact notMem_divHom_of_avoid_sub hgQ hgK hdiv_gK (A := divNegPart E.1) (by simp [divNegPart, hE0_P0]) (by rw [mapPt_P0]; exact hg0)
  have hnot_P0_h : ptPlace (P0_pt Qbar) ∉ (divHom d (mapV d iO13 (mapV d iZO13 h0)) hhK).support := by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm]
    exact notMem_divHom_of_avoid_sub hhQ hhK hdiv_hK (A := divPosPart E.1) (by simp [divPosPart, hE0_P0]) (by rw [mapPt_P0]; exact hh0)
  have hev_ne_O : ∀ {F : V d O13} (hFK : mapV d iO13 F ≠ 0) {Q : QfPoint Qbar} (q : PrimPt13 Q),
      ptPlace Q ∉ (divHom d (mapV d iO13 F) hFK).support → evalV d F q.x q.y q.z ≠ 0 := by
    intro F hFK Q q hnot h0
    exact hnot (ptPlace_mem_divHom_of_evalVZero hFK (by rw [q.hP, evalVZero_mkPt, mapV_evalV_O13, h0]; rfl))
  have hgp_ne := hev_ne_O hgK p hnot_P_g
  have hhp_ne := hev_ne_O hhK p hnot_P_h
  have hgp0_ne := hev_ne_O hgK p0 hnot_P0_g
  have hhp0_ne := hev_ne_O hhK p0 hnot_P0_h
  have heval_eq := evalDiv_ptDiff_ratio_13 hP0 p p0 hgp_ne hgp0_ne hdisj_D_f
  have hgk_O : mapV d ψ13 (mapV d iZO13 g0) ≠ 0 := by
    have hcomp : ψ13.comp iZO13 = Int.castRingHom k13 := Subsingleton.elim _ _
    rw [show mapV d ψ13 (mapV d iZO13 g0) = mapV d (ψ13.comp iZO13) g0 from rfl, hcomp]; exact hgk
  have hhk_O : mapV d ψ13 (mapV d iZO13 h0) ≠ 0 := by
    have hcomp : ψ13.comp iZO13 = Int.castRingHom k13 := Subsingleton.elim _ _
    rw [show mapV d ψ13 (mapV d iZO13 h0) = mapV d (ψ13.comp iZO13) h0 from rfl, hcomp]; exact hhk
  have hP_sm : redPt13 (mapPt ιQbar P) ≠ S13_pt := ratPt_redPt13_ne_S13_pt P
  have hP0_sm : redPt13 (P0_pt Qbar) ≠ S13_pt := by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm]; exact ratPt_redPt13_ne_S13_pt (P0_pt ℚ)
  have hrat_cast : ((evalDiv f (ptDiff P (P0_pt ℚ)).1 : ℚ) : Qbar) = ιQbar (evalDiv f (ptDiff P (P0_pt ℚ)).1) := rfl
  rw [hrat_cast,
    heval_eq, map_div₀, map_div₀, map_div₀,
    v13_evalV_eq_pairS13 hhk_O hhK hP_sm p hhp_ne, v13_evalV_eq_pairS13 hgk_O hgK hP_sm p hgp_ne,
    v13_evalV_eq_pairS13 hhk_O hhK hP0_sm p0 hhp0_ne, v13_evalV_eq_pairS13 hgk_O hgK hP0_sm p0 hgp0_ne,
    hdiv_hK, hdiv_gK]
  exact pairS13_ratio_of_moving hP0 E hdisj hgP hg0 hhP hh0
end CoreMovingForms

abbrev iZR (A : Type*) [Ring A] : ℤ →+* A := Int.castRingHom A

theorem mapPt_injective {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) : Function.Injective (mapPt φ) := fun P Q h => by
  have h1 : mapDiv φ (Finsupp.single (ptPlace P) (1 : ℤ)) = mapDiv φ (Finsupp.single (ptPlace Q) (1 : ℤ)) := by
    rw [mapDiv_ptPlace, mapDiv_ptPlace, h]
  have h2 := mapDiv_injective φ h1
  have h3 : ptPlace P = ptPlace Q := by
    have := congrArg (fun D : Stage2.Div F => D (ptPlace P)) h2
    by_contra hne; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this; omega
  exact ptPlace_injective F h3

lemma dHc13 {L : Type*} [Field L] [Fact ((13 : L) ≠ 0)] {d : ℕ} {f g : V d L}
    (hf : f ≠ 0) (hg : g ≠ 0) (h : f = g) : divHom d f hf = divHom d g hg := by
  subst h; rfl

lemma iO13_ne {a : O13} (ha : a ≠ 0) : (a : Qbar) ≠ 0 :=
  fun h => ha (Subtype.ext h)

lemma coe_qfDx13 (x y z : O13) : ((qfDx x y z : O13) : Qbar) = qfDx (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_qfDx iO13 x y z
lemma coe_qfDy13 (x y z : O13) : ((qfDy x y z : O13) : Qbar) = qfDy (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_qfDy iO13 x y z
lemma coe_qfDz13 (x y z : O13) : ((qfDz x y z : O13) : Qbar) = qfDz (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_qfDz iO13 x y z
lemma coe_Hess_prim13 (x y z : O13) : ((Hess_prim x y z : O13) : Qbar) = Hess_prim (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_Hess_prim iO13 x y z
lemma coe_F4_prim13 (x y z : O13) : ((F4_prim x y z : O13) : Qbar) = F4_prim (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_F4_prim iO13 x y z
lemma coe_G5_prim13 (x y z : O13) : ((G5_prim x y z : O13) : Qbar) = G5_prim (x : Qbar) (y : Qbar) (z : Qbar) :=
  map_G5_prim iO13 x y z

lemma v13_zpow_inj {m n : ℤ}
    (h : (v13 (13 : Qbar)) ^ m = (v13 (13 : Qbar)) ^ n) : m = n := by
  have hpos : (0 : O13.ValueGroup) < v13 (13 : Qbar) := zero_lt_iff.mpr v13_thirteen_ne_zero
  have hlt : v13 (13 : Qbar) < 1 := v13_thirteen_lt_one
  have h1 : (v13 (13 : Qbar)) ^ (m - n) = 1 := by
    rw [zpow_sub₀ v13_thirteen_ne_zero, h, div_self (zpow_ne_zero n v13_thirteen_ne_zero)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hmn | hmn
  · have hgt : 0 < n - m := by omega
    have hpow_lt : (v13 (13 : Qbar)) ^ (n - m) < 1 := by
      lift (n - m) to ℕ using (le_of_lt hgt) with k hk
      rw [zpow_natCast]
      exact pow_lt_one₀ (le_of_lt hpos) hlt (by omega)
    have hinv : (v13 (13 : Qbar)) ^ (n - m) = 1 := by
      have : n - m = -(m - n) := by omega
      rw [this, zpow_neg, h1, inv_one]
    exact ne_of_lt hpow_lt hinv
  · have hgt : 0 < m - n := by omega
    have hpow_lt : (v13 (13 : Qbar)) ^ (m - n) < 1 := by
      lift (m - n) to ℕ using (le_of_lt hgt) with k hk
      rw [zpow_natCast]
      exact pow_lt_one₀ (le_of_lt hpos) hlt (by omega)
    exact ne_of_lt hpow_lt h1

/-! ## Section 1: Primitive `ℤ`-Representatives of `ℚ`-Points & `H_tan` Primitivity at `q = 13` -/

lemma exists_int_primPt13_of_rat (P : QfPoint ℚ) :
    ∃ (a b c : ℤ) (p : PrimPt13 (mapPt ιQbar P)),
      p.x = (a : O13) ∧ p.y = (b : O13) ∧ p.z = (c : O13) := by
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  let dn : ℤ := (t.x.den * t.y.den * t.z.den : ℕ)
  have hdn : (dn : ℚ) ≠ 0 := by positivity
  let a0 : ℤ := t.x.num * (t.y.den * t.z.den : ℕ)
  let b0 : ℤ := t.y.num * (t.x.den * t.z.den : ℕ)
  let c0 : ℤ := t.z.num * (t.x.den * t.y.den : ℕ)
  have hax : (a0 : ℚ) = (dn : ℚ) * t.x := by dsimp [a0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.x]; ring
  have hby : (b0 : ℚ) = (dn : ℚ) * t.y := by dsimp [b0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.y]; ring
  have hcz : (c0 : ℚ) = (dn : ℚ) * t.z := by dsimp [c0, dn]; push_cast; rw [← Rat.mul_den_eq_num t.z]; ring
  let g : ℤ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
  have hg_pos : 0 < g := by
    dsimp only [g]
    have hne0 : a0 ≠ 0 ∨ b0 ≠ 0 ∨ c0 ≠ 0 := by
      rcases t.hne with h | h | h
      · exact Or.inl fun e => h (by rw [e, Int.cast_zero] at hax; exact (mul_eq_zero.mp hax.symm).resolve_left hdn)
      · exact Or.inr (Or.inl fun e => h (by rw [e, Int.cast_zero] at hby; exact (mul_eq_zero.mp hby.symm).resolve_left hdn))
      · exact Or.inr (Or.inr fun e => h (by rw [e, Int.cast_zero] at hcz; exact (mul_eq_zero.mp hcz.symm).resolve_left hdn))
    have hne_g : Int.gcd (Int.gcd a0 b0 : ℤ) c0 ≠ 0 := fun h0 => by
      have hc := Int.gcd_eq_zero_iff.mp h0
      have hab := Int.gcd_eq_zero_iff.mp (by exact_mod_cast hc.1)
      rcases hne0 with h | h | h <;> tauto
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne_g)
  let a : ℤ := a0 / g; let b : ℤ := b0 / g; let c : ℤ := c0 / g
  have ha_eq : g * a = a0 := Int.mul_ediv_cancel' (dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_left a0 b0))
  have hb_eq : g * b = b0 := Int.mul_ediv_cancel' (dvd_trans (Int.gcd_dvd_left (Int.gcd a0 b0 : ℤ) c0) (Int.gcd_dvd_right a0 b0))
  have hc_eq : g * c = c0 := Int.mul_ediv_cancel' (Int.gcd_dvd_right (Int.gcd a0 b0 : ℤ) c0)
  have hndvd : ¬ ((13 : ℤ) ∣ a ∧ (13 : ℤ) ∣ b ∧ (13 : ℤ) ∣ c) := by
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩
    have h13a : 13 * g ∣ a0 := ⟨a', by rw [← ha_eq, ha']; ring⟩
    have h13b : 13 * g ∣ b0 := ⟨b', by rw [← hb_eq, hb']; ring⟩
    have h13c : 13 * g ∣ c0 := ⟨c', by rw [← hc_eq, hc']; ring⟩
    let gN : ℕ := Int.gcd (Int.gcd a0 b0 : ℤ) c0
    have h13ab : 13 * gN ∣ Int.gcd a0 b0 := Int.dvd_gcd (by simpa [g, gN] using h13a) (by simpa [g, gN] using h13b)
    have h13g : 13 * gN ∣ gN := Int.dvd_gcd (Int.ofNat_dvd.mpr h13ab) (by simpa [g, gN] using h13c)
    have hle : 13 * gN ≤ gN := Nat.le_of_dvd (Nat.cast_pos.mp hg_pos) h13g
    omega
  have hredZ : ψ13 (a : O13) ≠ 0 ∨ ψ13 (b : O13) ≠ 0 ∨ ψ13 (c : O13) ≠ 0 := by
    by_contra hall; push Not at hall
    have hdvd_of : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
      by_contra hnd; exact ((isUnit_O13_iff_ψ13_ne_zero (n : O13)).mp (isUnit_intCast_O13 hnd)) hn
    exact hndvd ⟨hdvd_of a hall.1, hdvd_of b hall.2.1, hdvd_of c hall.2.2⟩
  have hQZ : qfPoly (a : O13) (b : O13) (c : O13) = 0 := by
    apply Subtype.ext
    have hQ0 : qfPoly (a0 : ℚ) (b0 : ℚ) (c0 : ℚ) = 0 := by rw [hax, hby, hcz, qfPoly_homog, t.hQ, mul_zero]
    have hQ1 : qfPoly (a : ℚ) (b : ℚ) (c : ℚ) = 0 := by
      have h := qfPoly_homog (g : ℚ) (a : ℚ) (b : ℚ) (c : ℚ)
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ha_eq, hb_eq, hc_eq, hQ0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)))
    simpa [qfPoly, coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_two13, coe_three13] using congrArg ιQbar hQ1
  have hneK : ((a : O13) : Qbar) ≠ 0 ∨ ((b : O13) : Qbar) ≠ 0 ∨ ((c : O13) : Qbar) ≠ 0 := by
    rcases hredZ with h | h | h
    · exact Or.inl fun e => h (by rw [show (a : O13) = 0 from Subtype.ext e, map_zero])
    · exact Or.inr (Or.inl fun e => h (by rw [show (b : O13) = 0 from Subtype.ext e, map_zero]))
    · exact Or.inr (Or.inr fun e => h (by rw [show (c : O13) = 0 from Subtype.ext e, map_zero]))
  have hQK : qfPoly ((a : O13) : Qbar) ((b : O13) : Qbar) ((c : O13) : Qbar) = 0 := by
    simpa [qfPoly, coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_two13, coe_three13] using congrArg Subtype.val hQZ
  have hP_eq : mapPt ιQbar (⟦t⟧ : QfPoint ℚ) = mkPt ((a : O13) : Qbar) ((b : O13) : Qbar) ((c : O13) : Qbar) hneK hQK := by
    change mkPt (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) _ _ = _
    rw [mkPt_eq_iff]
    have hcoe : ∀ n : ℤ, ((n : O13) : Qbar) = (n : Qbar) := fun n => map_intCast iO13 n
    have hdnK : (dn : Qbar) ≠ 0 := by exact_mod_cast hdn
    refine ⟨(g : Qbar) / (dn : Qbar), div_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)) hdnK, ?_, ?_, ?_⟩
    · have h1 := congrArg ιQbar hax; rw [← ha_eq] at h1; simp only [Int.cast_mul, map_mul, map_intCast] at h1
      rw [hcoe]; field_simp [hdnK]; linear_combination -h1
    · have h1 := congrArg ιQbar hby; rw [← hb_eq] at h1; simp only [Int.cast_mul, map_mul, map_intCast] at h1
      rw [hcoe]; field_simp [hdnK]; linear_combination -h1
    · have h1 := congrArg ιQbar hcz; rw [← hc_eq] at h1; simp only [Int.cast_mul, map_mul, map_intCast] at h1
      rw [hcoe]; field_simp [hdnK]; linear_combination -h1
  exact ⟨a, b, c, ⟨(a : O13), (b : O13), (c : O13), hQZ, hredZ, hneK, hQK, hP_eq⟩, rfl, rfl, rfl⟩

lemma map_H_tan13 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (qx qy qz u v : A) :
    φ (H_tan qx qy qz u v) = H_tan (φ qx) (φ qy) (φ qz) (φ u) (φ v) := by
  simp only [H_tan, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

lemma grad_smooth_at_13_of_rat (P : QfPoint ℚ) (p : PrimPt13 (mapPt ιQbar P)) :
    ψ13 (qfDx p.x p.y p.z) ≠ 0 ∨ ψ13 (qfDy p.x p.y p.z) ≠ 0 ∨ ψ13 (qfDz p.x p.y p.z) ≠ 0 := by
  have hsm := ratPt_redPt13_ne_S13_pt P
  have hQbar : qfPoly (ψ13 p.x) (ψ13 p.y) (ψ13 p.z) = 0 := by simpa [qfPoly, map_ofNat] using congrArg ψ13 p.hQ
  have hred : redPt13 (mapPt ιQbar P) = mkPt (ψ13 p.x) (ψ13 p.y) (ψ13 p.z) p.hred hQbar := by
    conv_lhs => rw [p.hP]
    exact redPt13_mkPt_primitive p.hQ p.hred
  have hsm' := qf_smooth_mod13_of_ne_S13 (hred ▸ hsm)
  simpa [qfDx, qfDy, qfDz, map_ofNat] using hsm'

lemma gaussV13_H_tan_eq_one_of_rat (P : QfPoint ℚ) (p : PrimPt13 (mapPt ιQbar P)) :
    let qx := qfDx p.x p.y p.z; let qy := qfDy p.x p.y p.z; let qz := qfDz p.x p.y p.z
    gaussV13 (H_tan (C (qx : Qbar)) (C (qy : Qbar)) (C (qz : Qbar)) (X (0 : Fin 2)) (X 1)) = 1 := by
  intro qx qy qz
  let HR : MvPolynomial (Fin 2) O13 := H_tan (C qx) (C qy) (C qz) (X 0) (X 1)
  let HK : MvPolynomial (Fin 2) Qbar := H_tan (C (qx : Qbar)) (C (qy : Qbar)) (C (qz : Qbar)) (X 0) (X 1)
  have hmapK : MvPolynomial.map iO13 HR = HK := by
    simpa [HR, HK] using map_H_tan13 (MvPolynomial.map (σ := Fin 2) iO13) (C qx) (C qy) (C qz) (X 0) (X 1)
  have hle1 : gaussV13 HK ≤ 1 := by
    rw [gaussV13_le_iff]; intro m; rw [← hmapK, coeff_map]; exact O13.valuation_le_one _
  apply le_antisymm hle1
  have hH_bar_ne : MvPolynomial.map ψ13 HR ≠ 0 := by
    intro h0
    have hmap_bar : MvPolynomial.map ψ13 HR = H_tan (C (ψ13 qx)) (C (ψ13 qy)) (C (ψ13 qz)) (X 0) (X 1) := by
      simpa [HR] using map_H_tan13 (MvPolynomial.map (σ := Fin 2) ψ13) (C qx) (C qy) (C qz) (X 0) (X 1)
    have hev : ∀ u v : k13, H_tan (ψ13 qx) (ψ13 qy) (ψ13 qz) u v = 0 := fun u v => by
      have h := congrArg (MvPolynomial.eval ![u, v]) h0
      rw [hmap_bar, map_zero] at h
      simpa using (map_H_tan13 (MvPolynomial.eval ![u, v]) (C (ψ13 qx)) (C (ψ13 qy)) (C (ψ13 qz)) (X 0) (X 1)).symm.trans h
    have hgrad := grad_smooth_at_13_of_rat P p
    by_cases ha : ψ13 qx = 0
    · have hc0 : ψ13 qz = 0 := by
        have h := hev 1 0; rw [ha] at h; unfold H_tan at h
        exact eq_zero_of_pow_eq_zero (by linear_combination -h : ψ13 qz ^ 3 = 0)
      have hb0 : ψ13 qy = 0 := by
        have h := hev 1 1; rw [ha, hc0] at h; unfold H_tan at h
        exact eq_zero_of_pow_eq_zero (by linear_combination h : ψ13 qy ^ 3 = 0)
      rcases hgrad with h | h | h <;> contradiction
    · have h6ne : (6 : k13) ≠ 0 := by
        rw [← map_ofNat ψ13 6]
        exact (isUnit_O13_iff_ψ13_ne_zero (6 : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ 6))
      have h5ne : (5 : k13) ≠ 0 := by
        rw [← map_ofNat ψ13 5]
        exact (isUnit_O13_iff_ψ13_ne_zero (5 : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ 5))
      have h01 : ψ13 qx * ψ13 qy * (ψ13 qy + ψ13 qx) = 0 := by
        have h := hev 0 1; unfold H_tan at h; linear_combination -h
      have h0' := hev 1 0; have h1' := hev 1 1; have h2' := hev 1 2; have h3' := hev 1 3
      rcases mul_eq_zero.mp h01 with hxy | hba
      · have hb0 : ψ13 qy = 0 := (mul_eq_zero.mp hxy).resolve_left ha
        rw [hb0] at h0' h1' h2' h3'; unfold H_tan at h0' h1' h2' h3'
        have h6 : 6 * ψ13 qx ^ 2 * ψ13 qz = 0 := by linear_combination h3' - 3 * h2' + 3 * h1' - h0'
        have hc0 : ψ13 qz = 0 := (mul_eq_zero.mp h6).resolve_left (mul_ne_zero h6ne (pow_ne_zero 2 ha))
        rw [hc0] at h0'
        exact ha (eq_zero_of_pow_eq_zero (by linear_combination h0' : ψ13 qx ^ 3 = 0))
      · have hb_eq : ψ13 qy = -ψ13 qx := eq_neg_of_add_eq_zero_left hba
        rw [hb_eq] at h0' h1' h2' h3'; unfold H_tan at h0' h1' h2' h3'
        have h6 : 6 * ψ13 qx ^ 2 * (ψ13 qz + ψ13 qx) = 0 := by linear_combination -(h3' - 3 * h2' + 3 * h1' - h0')
        have hc_eq : ψ13 qz = -ψ13 qx := eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp h6).resolve_left (mul_ne_zero h6ne (pow_ne_zero 2 ha)))
        rw [hc_eq] at h1'
        have h5 : 5 * ψ13 qx ^ 3 = 0 := by linear_combination h1'
        exact ha (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h5).resolve_left h5ne))
  by_contra hlt; push Not at hlt
  apply hH_bar_ne; ext m
  rw [coeff_map]; change ψ13 (HR.coeff m) = 0; rw [ψ13_eq_zero_iff]
  have hcm : (HR.coeff m : Qbar) = HK.coeff m := by rw [← hmapK, coeff_map]; rfl
  rw [hcm]; exact lt_of_le_of_lt (v13_coeff_le_gaussV13 HK m) hlt

/-! ## Section 2: `q = 13` Residual Avoidance for `Phi2_V`, `A2_V`, `Phi3_V`, `B2_V` -/

noncomputable def finPart13 (D : Stage2.Div ℚ) : Stage2.Div ℚ :=
  D.filter (fun v => match v with | Sum.inl _ => true | Sum.inr _ => false)

lemma finPart13_apply_fin (D : Stage2.Div ℚ) (p : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ)) :
    finPart13 D (Place.fin p) = D (Place.fin p) := by simp [finPart13, Finsupp.filter_apply_pos]

lemma finPart13_apply_inf (D : Stage2.Div ℚ) (i : InfPlace) :
    finPart13 D (Place.inf i) = 0 := by simp [finPart13, Finsupp.filter_apply_neg]

lemma finPart13_le {D : Stage2.Div ℚ} (hD : 0 ≤ D) : finPart13 D ≤ D := fun v => by
  cases v with | inl p => rw [finPart13_apply_fin] | inr i => rw [finPart13_apply_inf]; exact hD _

lemma finPart13_add (D1 D2 : Stage2.Div ℚ) : finPart13 (D1 + D2) = finPart13 D1 + finPart13 D2 := by
  ext v; cases v <;> simp [finPart13_apply_fin, finPart13_apply_inf]

lemma affIdealOf_ne_bot13 (R : Stage2.Div ℚ) : affIdealOf R ≠ ⊥ := by
  rw [affIdealOf, ne_eq, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]; rintro ⟨w, _, hw⟩
  cases w with
  | inl p => exact pow_ne_zero _ p.ne_bot hw
  | inr i => exact top_ne_bot (by rwa [Ideal.zero_eq_bot] at hw)

lemma idealDiv_affIdealOf13 {R : Stage2.Div ℚ} (hR : 0 ≤ R) :
    idealDiv (affIdealOf R) (affIdealOf_ne_bot13 R) = finPart13 R := by
  have haux : ∀ (s : Finset (Place ℚ)),
      let I : Ideal (QfAffRing ℚ) := ∏ w ∈ s, match w with
        | Sum.inl p => p.asIdeal ^ (R (Place.fin p)).toNat | Sum.inr _ => ⊤
      have hI : I ≠ ⊥ := by
        rw [ne_eq, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]; rintro ⟨w, _, hw⟩
        cases w with | inl p => exact pow_ne_zero _ p.ne_bot hw | inr i => exact top_ne_bot (by rwa [Ideal.zero_eq_bot] at hw)
      idealDiv I hI = ∑ w ∈ s, match w with
        | Sum.inl p => single (Place.fin p) (R (Place.fin p)) | Sum.inr _ => 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [idealDiv_top]
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have hprod_ne : (∏ w ∈ s, match w with | Sum.inl p => p.asIdeal ^ (R (Place.fin p)).toNat | Sum.inr _ => ⊤) ≠ ⊥ := by
        rw [ne_eq, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]; rintro ⟨w, _, hw⟩
        cases w with | inl p => exact pow_ne_zero _ p.ne_bot hw | inr i => exact top_ne_bot (by rwa [Ideal.zero_eq_bot] at hw)
      cases a with
      | inr i => dsimp only; rw [idealDiv_mul top_ne_bot hprod_ne, idealDiv_top, zero_add, zero_add]; exact ih
      | inl p =>
        dsimp only; rw [idealDiv_mul (pow_ne_zero _ p.ne_bot) hprod_ne, ih]; congr 1
        have hpow : ∀ n : ℕ, idealDiv (p.asIdeal ^ n) (pow_ne_zero n p.ne_bot) = single (Place.fin p) (n : ℤ) := fun n => by
          induction n with
          | zero => simp [idealDiv_top]
          | succ n ihn =>
            have hstep : idealDiv (p.asIdeal ^ (n + 1)) (pow_ne_zero (n + 1) p.ne_bot) =
                idealDiv (p.asIdeal ^ n * p.asIdeal) (mul_ne_zero (pow_ne_zero n p.ne_bot) p.ne_bot) := by congr 1
            rw [hstep, idealDiv_mul (pow_ne_zero n p.ne_bot) p.ne_bot, ihn, idealDiv_prime p]
            ext v; by_cases hv : v = Place.fin p <;> simp [hv]
        rw [hpow, Int.toNat_of_nonneg (hR (Place.fin p))]
  have hR_aux := haux R.support
  dsimp only at hR_aux
  change idealDiv (∏ w ∈ R.support, match w with | Sum.inl p => p.asIdeal ^ (R (Place.fin p)).toNat | Sum.inr _ => ⊤) _ = finPart13 R
  rw [hR_aux]; ext v; rw [finsupp_sum_apply]
  cases v with
  | inr i => rw [finPart13_apply_inf]; exact Finset.sum_eq_zero fun w _ => by cases w <;> simp
  | inl p =>
    rw [finPart13_apply_fin]
    by_cases hp : Place.fin p ∈ R.support
    · rw [Finset.sum_eq_single (Place.fin p)]
      · simp
      · intro w _ hne; cases w with | inl q => simp [hne] | inr j => simp
      · intro hnot; exact absurd hp hnot
    · rw [notMem_support_iff.mp hp]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : w ≠ Place.fin p := fun h0 => hp (h0 ▸ hw)
      cases w with | inl q => simp [hne] | inr j => simp

lemma affIdealOf_divHom13 {d : ℕ} (f : V d ℚ) (hf : f ≠ 0) :
    affIdealOf (divHom d f hf) = Ideal.span {toAffFunc d f} := by
  have hne : Ideal.span {toAffFunc d f} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact fun h0 => hf (toAffFunc_injective d (h0.trans (map_zero _).symm))
  refine idealDiv_injective (affIdealOf_ne_bot13 _) hne ?_
  rw [idealDiv_affIdealOf13 (divHom_nonneg d f hf)]; ext v; cases v with
  | inr i => rw [finPart13_apply_inf, idealDiv_apply_inf]
  | inl p =>
    rw [finPart13_apply_fin, divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      H_Z_apply_fin, smul_zero, add_zero, idealDiv_apply_fin]
    have ha : toAffFunc d f ≠ 0 := fun h0 => hf (toAffFunc_injective d (h0.trans (map_zero _).symm))
    have hu : toFuncFieldUnit d f hf = Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) (toAffFunc d f))
        (fun h0 => ha (affToFuncField_injective ℚ (h0.trans (map_zero _).symm))) := Units.ext rfl
    rw [hu, ordAt_fin_algebraMap p ha]

lemma ideal_map_relNorm_le13 (I : Ideal (QfAffRing ℚ)) (hI : I ≠ ⊥) :
    Ideal.map (algebraMap (Polynomial ℚ) (QfAffRing ℚ)) (Ideal.relNorm (Polynomial ℚ) I) ≤ I := by
  have : Module.Finite (Polynomial ℚ) (QfAffRing ℚ) := (AdjoinRoot.powerBasis' (qfPolyY_monic ℚ)).finite
  have : Algebra.IsIntegral (Polynomial ℚ) (QfAffRing ℚ) := Algebra.IsIntegral.of_finite (Polynomial ℚ) (QfAffRing ℚ)
  have h1 : ∀ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing ℚ),
      Ideal.map (algebraMap (Polynomial ℚ) (QfAffRing ℚ)) (Ideal.relNorm (Polynomial ℚ) w.asIdeal) ≤ w.asIdeal := fun w => by
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hp_max : (Ideal.under (Polynomial ℚ) w.asIdeal).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (Polynomial ℚ) (QfAffRing ℚ))
        (Algebra.IsIntegral.isIntegral (R := Polynomial ℚ) (A := QfAffRing ℚ)) w.asIdeal
    have : w.asIdeal.LiesOver (Ideal.under (Polynomial ℚ) w.asIdeal) := ⟨rfl⟩
    rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial ℚ) w.asIdeal), Ideal.map_pow]
    let _ : Field (Polynomial ℚ ⧸ Ideal.under (Polynomial ℚ) w.asIdeal) := Ideal.Quotient.field _
    have : Module.Finite (Polynomial ℚ) (QfAffRing ℚ ⧸ w.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Polynomial ℚ) w.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    have : Module.Finite (Polynomial ℚ ⧸ Ideal.under (Polynomial ℚ) w.asIdeal) (QfAffRing ℚ ⧸ w.asIdeal) :=
      Module.Finite.of_restrictScalars_finite (Polynomial ℚ) _ _
    have hf : 1 ≤ w.asIdeal.inertiaDeg (Polynomial ℚ) := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.under (Polynomial ℚ) w.asIdeal) w.asIdeal]; exact Module.finrank_pos
    exact (Ideal.pow_le_self (by omega)).trans Ideal.map_comap_le
  have hfin_id : finPart13 (idealDiv I hI) = idealDiv I hI := by
    ext v; cases v with | inl p => exact finPart13_apply_fin _ p | inr i => rw [finPart13_apply_inf, idealDiv_apply_inf]
  have heq : affIdealOf (idealDiv I hI) = I :=
    idealDiv_injective (affIdealOf_ne_bot13 _) hI ((idealDiv_affIdealOf13 (idealDiv_nonneg hI)).trans hfin_id)
  rw [← heq]; dsimp only [affIdealOf]; generalize (idealDiv I hI).support = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Ideal.map_mul]; refine Ideal.mul_mono ?_ ih
    cases a with
    | inr i => simp
    | inl p =>
      dsimp only; rw [map_pow, Ideal.map_pow]
      induction ((idealDiv I hI) (Place.fin p)).toNat with
      | zero => simp
      | succ n ihn => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ihn (h1 p)

def polyYZ13 (d : ℕ) (pL : List ℤ) (R : Type*) [CommRing R] : V d R :=
  fun m => if m.1.1 = 0 then (pL.getD m.1.2.1 0 : R) else 0

lemma mapV_polyYZ13 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) (pL : List ℤ) :
    mapV d φ (polyYZ13 d pL R) = polyYZ13 d pL S := by
  ext m; simp only [mapV, polyYZ13]; split_ifs <;> simp

lemma evalV_polyYZ13 {R : Type*} [CommRing R] (d : ℕ) (pL : List ℤ) (x y z : R) :
    evalV d (polyYZ13 d pL R) x y z = ∑ k ∈ Finset.range (d + 1), (pL.getD k 0 : R) * y ^ k * z ^ (d - k) := by
  rw [evalV]
  have hsub : ∀ m : ReducedMon d, polyYZ13 d pL R m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2 =
      if m.1.1 = 0 then (pL.getD m.1.2.1 0 : R) * y ^ m.1.2.1 * z ^ m.1.2.2 else 0 := fun m => by
    simp only [polyYZ13]; split_ifs with h0
    · rw [h0, pow_zero, mul_one]
    · simp
  simp_rw [hsub]; rw [← Finset.sum_filter]; refine Finset.sum_bij (fun m _ => m.1.2.1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_filter] at hm; rw [Finset.mem_range]; have := m.2.1; omega
  · intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_filter] at hm1 hm2; rcases m1 with ⟨⟨i1, j1, k1⟩, h1a, h1b⟩; rcases m2 with ⟨⟨i2, j2, k2⟩, h2a, h2b⟩
    dsimp only at hm1 hm2 heq h1a h2a; subst heq; have hi1 : i1 = 0 := hm1.2; have hi2 : i2 = 0 := hm2.2
    subst hi1; subst hi2; have hk : k1 = k2 := by omega
    subst hk; rfl
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨⟨(0, k, d - k), ⟨by dsimp; omega, by dsimp; omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro m hm; rw [Finset.mem_filter] at hm
    have h1 := m.2.1; have h2 : m.1.1 = 0 := hm.2; rw [show m.1.2.2 = d - m.1.2.1 by omega]

lemma toAffFunc_polyYZ13 {F : Type*} [Field F] {d : ℕ} {pL : List ℤ} (hlen : pL.length ≤ d + 1) :
    toAffFunc d (polyYZ13 d pL F) = algebraMap (Polynomial F) (QfAffRing F) (ipToPoly F pL) := by
  rw [toAffFunc_apply]
  have hev : (∑ m : ReducedMon d, polyYZ13 d pL F m • ((affX F) ^ m.1.1 * (affY F) ^ m.1.2.1)) =
      evalV d (polyYZ13 d pL (QfAffRing F)) (affX F) (affY F) 1 := by
    rw [evalV]; refine Finset.sum_congr rfl fun m _ => ?_
    simp only [polyYZ13, one_pow, mul_one, Algebra.smul_def]; split_ifs <;> simp [mul_assoc]
  rw [hev, evalV_polyYZ13]
  have h1 : ∀ k ∈ Finset.range (d + 1), (pL.getD k 0 : QfAffRing F) * (affY F) ^ k * 1 ^ (d - k) =
      algebraMap (Polynomial F) (QfAffRing F) (Polynomial.C (pL.getD k 0 : F) * Polynomial.X ^ k) := fun k _ => by
    rw [map_mul, map_pow, one_pow, mul_one, algMap_C_int]; rfl
  rw [Finset.sum_congr rfl h1, ← map_sum]; congr 1; ext k
  change (Polynomial.lcoeff F k) (∑ x ∈ Finset.range (d + 1), Polynomial.C (pL.getD x 0 : F) * Polynomial.X ^ x) =
    (ipToPoly F pL).coeff k
  rw [map_sum, ipToPoly_coeff']
  change ∑ x ∈ Finset.range (d + 1), (Polynomial.C (pL.getD x 0 : F) * Polynomial.X ^ x).coeff k = _
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hn; exact absurd (Finset.mem_range.mpr hk) hn
  · rw [Finset.sum_eq_zero fun j hj => by simp [show k ≠ j by rw [Finset.mem_range] at hj; omega]]
    rw [List.getD_eq_default _ _ (by omega), Int.cast_zero]

lemma evalV_polyYZ13_aff {R : Type*} [CommRing R] {d : ℕ} {pL : List ℤ} (hlen : pL.length ≤ d + 1) (x y : R) :
    evalV d (polyYZ13 d pL R) x y 1 = ipEval pL y := by
  rw [evalV_polyYZ13, ipEval_eq_eval₂']
  have hlt : (ipToPoly ℤ pL).natDegree < d + 1 := by
    cases pL with
    | nil => simp [ipToPoly]
    | cons c cs => exact lt_of_le_of_lt (ipToPoly_natDegree_le' (c :: cs)) (by simp at hlen ⊢; omega)
  rw [Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom R) (x := y) (p := ipToPoly ℤ pL) (n := d + 1) hlt]
  exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, ipToPoly_coeff']; simp

lemma v13_le_one_of_ipEval_zero_lead_unit (pL : List ℤ)
    (hlead : ((pL.getD (pL.length - 1) 0 : ℤ) : k13) ≠ 0) (b : Qbar) (hb : ipEval pL b = 0) :
    v13 b ≤ 1 := by
  by_contra hgt; push Not at hgt
  set d := pL.length - 1
  have hlen : pL.length ≤ d + 1 := by omega
  have hlt : (ipToPoly ℤ pL).natDegree < d + 1 := by
    cases pL with
    | nil => simp [ipToPoly]
    | cons c cs => exact lt_of_le_of_lt (ipToPoly_natDegree_le' (c :: cs)) (by simp at hlen ⊢; omega)
  rw [ipEval_eq_eval₂', Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom Qbar) (x := b) (p := ipToPoly ℤ pL) (n := d + 1) hlt,
    Finset.sum_range_succ] at hb
  have hlead_val : v13 ((pL.getD d 0 : ℤ) : Qbar) = 1 := by
    have hu : IsUnit ((pL.getD d 0 : ℤ) : O13) := (isUnit_O13_iff_ψ13_ne_zero _).mpr (by simpa using hlead)
    exact (isUnit_O13_iff_v13_eq_one _).mp hu
  have hlead_eq : ((ipToPoly ℤ pL).coeff d : Qbar) * b ^ d = -(∑ k ∈ Finset.range d, ((ipToPoly ℤ pL).coeff k : Qbar) * b ^ k) :=
    eq_neg_of_add_eq_zero_right hb
  have hLHS : v13 (((ipToPoly ℤ pL).coeff d : Qbar) * b ^ d) = (v13 b) ^ d := by
    rw [ipToPoly_coeff', Int.cast_id, map_mul, map_pow, hlead_val, one_mul]
  have hRHS_lt : v13 (-(∑ k ∈ Finset.range d, ((ipToPoly ℤ pL).coeff k : Qbar) * b ^ k)) < (v13 b) ^ d := by
    rw [Valuation.map_neg]
    refine v13.map_sum_lt (ne_of_gt (pow_pos (lt_trans zero_lt_one hgt) d)) fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_mul, map_pow]
    have hc_le : v13 (((ipToPoly ℤ pL).coeff k : ℤ) : Qbar) ≤ 1 := O13.valuation_le_one ((ipToPoly ℤ pL).coeff k : O13)
    have hpow_lt : (v13 b) ^ k < (v13 b) ^ d := by
      have hsub : d = k + (d - k) := by omega
      rw [hsub, pow_add]
      have h1 : 1 < (v13 b) ^ (d - k) := one_lt_pow₀ hgt (by omega)
      have hpos : 0 < (v13 b) ^ k := pow_pos (lt_trans zero_lt_one hgt) k
      simpa using mul_lt_mul_of_pos_left h1 hpos
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc_le) hpow_lt
  rw [hlead_eq] at hLHS
  exact ne_of_lt hRHS_lt hLHS

lemma v13_a_le_one_of_qfPoly_and_v13_b_le_one {a b : Qbar}
    (hQ : qfPoly a b 1 = 0) (hb : v13 b ≤ 1) : v13 a ≤ 1 := by
  by_contra hgt; push Not at hgt
  have h1 : a ^ 3 = (b ^ 2 + 3) * a ^ 2 - (b ^ 3 + 2 * b + 1) * a - (b ^ 2 - 3 * b + 1) := by
    unfold qfPoly at hQ; linear_combination hQ
  have hO : ∀ x : O13, v13 (x : Qbar) ≤ 1 := fun x => O13.valuation_le_one x
  let bO : O13 := ⟨b, (O13.valuation_le_one_iff b).mp hb⟩
  have h1' : a ^ 3 = ((bO ^ 2 + 3 : O13) : Qbar) * a ^ 2 +
      ((-(bO ^ 3 + 2 * bO + 1) : O13) : Qbar) * a + ((-(bO ^ 2 - 3 * bO + 1) : O13) : Qbar) := by
    simp only [coe_add13, coe_sub13, coe_neg13, coe_mul13, coe_pow13, coe_one13, coe_two13, coe_three13, bO]
    linear_combination h1
  have ha2_lt : v13 a ^ 2 < v13 a ^ 3 := by
    simpa [pow_succ] using mul_lt_mul_of_pos_left hgt (pow_pos (lt_trans zero_lt_one hgt) 2)
  have ha1_lt : v13 a < v13 a ^ 3 := lt_trans (by simpa [sq] using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)) ha2_lt
  have h1_lt : (1 : O13.ValueGroup) < v13 a ^ 3 := one_lt_pow₀ hgt (by decide)
  have hRHS_lt : v13 (a ^ 3) < v13 a ^ 3 := by
    rw [h1']
    refine v13.map_add_lt (v13.map_add_lt ?_ ?_) ?_
    · rw [map_mul, map_pow]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hO _)) ha2_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hO _)) ha1_lt
    · exact lt_of_le_of_lt (hO _) h1_lt
  rw [map_pow] at hRHS_lt; exact lt_irrefl _ hRHS_lt

lemma residual_avoid_13_of_q3Norm {d : ℕ} (F : V d ℤ) (u : Q3L)
    (haff : toAffFunc d (mapV d aZQ F) = q3LToAff ℚ u)
    (hFQ : mapV d aZQ F ≠ 0)
    {D_fix : Stage2.Div ℚ} (hfix_nn : 0 ≤ D_fix) (hle : D_fix ≤ divHom d (mapV d aZQ F) hFQ)
    {pFix pR : List ℤ}
    (hfix_norm : Ideal.relNorm (Polynomial ℚ) (affIdealOf D_fix) = Ideal.span {ipToPoly ℚ pFix})
    (hpFix_ne : ipToPoly ℚ pFix ≠ 0)
    (hnorm_eq : ipTrimR (ipSubR (q3LNorm u) (ipMulR pFix pR)) = [])
    (hpR_ne : ipToPoly ℚ pR ≠ 0) :
    let R := divHom d (mapV d aZQ F) hFQ - D_fix
    let dR := pR.length - 1
    (∀ (a b : k13) (hQ : qfPoly a b 1 = 0), mkAffPt a b hQ ∈ redPts13 R → ipEval pR b = 0) ∧
    (degDiv R = (dR : ℤ) → ((pR.getD dR 0 : ℤ) : k13) ≠ 0 →
      P0_pt k13 ∉ redPts13 R ∧ P1_pt k13 ∉ redPts13 R ∧ P2_pt k13 ∉ redPts13 R) := by
  intro R dR
  have hR_nn : 0 ≤ R := sub_nonneg.mpr hle
  have hdiv_eq : divHom d (mapV d aZQ F) hFQ = D_fix + R := by dsimp only [R]; abel
  have hlen : pR.length ≤ dR + 1 := by omega
  have hpoly_ne : polyYZ13 dR pR ℚ ≠ 0 := fun h0 => hpR_ne (by
    have h1 := toAffFunc_polyYZ13 (F := ℚ) hlen; rw [h0, map_zero] at h1
    exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (QfAffRing ℚ)) (h1.symm.trans (map_zero _).symm))
  have hrel_R : Ideal.relNorm (Polynomial ℚ) (affIdealOf R) = Ideal.span {ipToPoly ℚ pR} := by
    have h1 : Ideal.relNorm (Polynomial ℚ) (affIdealOf (divHom d (mapV d aZQ F) hFQ)) =
        Ideal.span {ipToPoly ℚ (q3LNorm u)} := by
      rw [affIdealOf_divHom13, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm, haff, q3LToAff_norm_eq]
    rw [hdiv_eq, affIdealOf_add hfix_nn hR_nn, map_mul, hfix_norm,
      ipToPoly_eq_of_sub_trim (R := ℚ) hnorm_eq, ipToPoly_mulR, ← Ideal.span_singleton_mul_span_singleton] at h1
    exact mul_left_cancel₀ (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]) h1
  have hle_fin : finPart13 R ≤ divHom dR (polyYZ13 dR pR ℚ) hpoly_ne := by
    have hmap_le := ideal_map_relNorm_le13 (affIdealOf R) (affIdealOf_ne_bot13 R)
    rw [hrel_R, Ideal.map_span, Set.image_singleton, ← toAffFunc_polyYZ13 (F := ℚ) hlen,
      ← affIdealOf_divHom13 (polyYZ13 dR pR ℚ) hpoly_ne] at hmap_le
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hmap_le
    have hJ_ne : J ≠ ⊥ := fun h0 => affIdealOf_ne_bot13 _ (by rw [hJ, h0, Ideal.mul_bot])
    have hdiv_eq' : finPart13 (divHom dR (polyYZ13 dR pR ℚ) hpoly_ne) = finPart13 R + idealDiv J hJ_ne := by
      rw [← idealDiv_affIdealOf13 (divHom_nonneg dR _ hpoly_ne), ← idealDiv_affIdealOf13 hR_nn,
        ← idealDiv_mul (affIdealOf_ne_bot13 R) hJ_ne]; congr 1
    intro v; cases v with
    | inr i => rw [finPart13_apply_inf]; exact divHom_nonneg dR _ hpoly_ne _
    | inl p =>
      change finPart13 R (Place.fin p) ≤ divHom dR (polyYZ13 dR pR ℚ) hpoly_ne (Place.fin p)
      have hv := congrArg (fun D : Stage2.Div ℚ => D (Place.fin p)) hdiv_eq'
      rw [finPart13_apply_fin, Finsupp.add_apply] at hv
      have hnn := idealDiv_nonneg hJ_ne (Place.fin p); simp only [Finsupp.zero_apply] at hnn; omega
  have hpolyK : polyYZ13 dR pR Qbar ≠ 0 := by
    rw [← mapV_polyYZ13 ιQbar]; exact fun h0 => hpoly_ne (by ext m; exact ιQbar.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hfin_eval : ∀ (a b : Qbar) (hQ : qfPoly a b 1 = 0),
      ptPlace (mkAffPt a b hQ) ∈ (mapDiv ιQbar (finPart13 R)).support → ipEval pR b = 0 := fun a b hQ hmem => by
    have hleK : mapDiv ιQbar (finPart13 R) ≤ divHom dR (polyYZ13 dR pR Qbar) hpolyK := by
      have h1 : mapDiv ιQbar (finPart13 R) ≤ mapDiv ιQbar (divHom dR (polyYZ13 dR pR ℚ) hpoly_ne) :=
        sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg ιQbar (sub_nonneg.mpr hle_fin))
      rw [mapDiv_divHom, dHc13 _ hpolyK (mapV_polyYZ13 ιQbar dR pR)] at h1; exact h1
    have hfin_nn : 0 ≤ finPart13 R := fun v => by
      change (0 : ℤ) ≤ finPart13 R v
      cases v with | inl p => rw [finPart13_apply_fin]; exact hR_nn _ | inr i => rw [finPart13_apply_inf]
    have hpos : 0 < divHom dR (polyYZ13 dR pR Qbar) hpolyK (ptPlace (mkAffPt a b hQ)) := by
      have h1 : (0 : ℤ) ≤ mapDiv ιQbar (finPart13 R) (ptPlace (mkAffPt a b hQ)) := div_nonneg_apply (mapDiv_nonneg ιQbar hfin_nn) _
      have h2 : mapDiv ιQbar (finPart13 R) (ptPlace (mkAffPt a b hQ)) ≠ 0 := mem_support_iff.mp hmem
      have h3 : mapDiv ιQbar (finPart13 R) (ptPlace (mkAffPt a b hQ)) ≤ divHom dR (polyYZ13 dR pR Qbar) hpolyK (ptPlace (mkAffPt a b hQ)) := hleK _
      omega
    have hev := (divHom_ptPlace_pos_iff dR _ hpolyK a b 1 (Or.inr (Or.inr one_ne_zero)) hQ).mp hpos
    rwa [evalV_polyYZ13_aff hlen] at hev
  constructor
  · intro a b hQ hmem
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hred⟩
    set Q := ptOfPlaceQbar v
    obtain ⟨q⟩ := exists_primPt13 Q
    have hred_q : redPt13 Q = mkPt (ψ13 q.x) (ψ13 q.y) (ψ13 q.z) q.hred (by simpa [qfPoly, map_ofNat] using congrArg ψ13 q.hQ) := by
      conv_lhs => rw [q.hP]
      exact redPt13_mkPt_primitive q.hQ q.hred
    rw [hred_q] at hred
    rcases mkPt_eq_iff.mp hred with ⟨c, hc, hcx, hcy, hcz⟩
    have hqz_bar : ψ13 q.z ≠ 0 := by rw [hcz, mul_one]; exact hc
    have hqz_u : IsUnit q.z := (isUnit_O13_iff_ψ13_ne_zero q.z).mpr hqz_bar
    rcases hqz_u with ⟨uz, huz⟩
    let aO : O13 := q.x * uz⁻¹.1
    let bO : O13 := q.y * uz⁻¹.1
    have hqz_ne : (q.z : Qbar) ≠ 0 := iO13_ne (by rw [← huz]; exact uz.ne_zero)
    have hQ_aObO : qfPoly (aO : Qbar) (bO : Qbar) 1 = 0 := by
      have h1 := qfPoly_homog (uz⁻¹.1 : Qbar) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar)
      rw [q.hQK, mul_zero] at h1
      have hzu : (uz⁻¹.1 : Qbar) * (q.z : Qbar) = 1 := by
        rw [← coe_mul13, ← huz, Units.inv_mul]; rfl
      have hxa : (uz⁻¹.1 : Qbar) * (q.x : Qbar) = (aO : Qbar) := by simp [aO, mul_comm]
      have hyb : (uz⁻¹.1 : Qbar) * (q.y : Qbar) = (bO : Qbar) := by simp [bO, mul_comm]
      rw [hxa, hyb, hzu] at h1; exact h1
    have hQ_aff : Q = mkAffPt (aO : Qbar) (bO : Qbar) hQ_aObO := by
      conv_lhs => rw [q.hP]
      unfold mkAffPt; rw [mkPt_eq_iff]
      refine ⟨(q.z : Qbar), hqz_ne, ?_, ?_, by ring⟩
      · have : (q.z : Qbar) * (aO : Qbar) = ((uz.1 * (q.x * uz⁻¹.1) : O13) : Qbar) := by rw [← huz]; simp [aO]
        rw [this]; congr 1; rw [mul_comm uz.1, mul_assoc, Units.inv_mul, mul_one]
      · have : (q.z : Qbar) * (bO : Qbar) = ((uz.1 * (q.y * uz⁻¹.1) : O13) : Qbar) := by rw [← huz]; simp [bO]
        rw [this]; congr 1; rw [mul_comm uz.1, mul_assoc, Units.inv_mul, mul_one]
    have hfin_mem : ptPlace Q ∈ (mapDiv ιQbar (finPart13 R)).support := by
      have hv_eq : v = ptPlace Q := (ptPlace_ptOfPlaceQbar v).symm
      have hne_inf : ∀ i : InfPlace, ptPlace Q ≠ Place.inf i := fun i hi => by
        rw [hQ_aff] at hi
        cases i
        · rcases mkPt_eq_iff.mp (ptPlace_injective Qbar (hi.trans (ptPlace_P0 Qbar).symm)) with ⟨_, _, _, _, hz⟩; simp at hz
        · rcases mkPt_eq_iff.mp (ptPlace_injective Qbar (hi.trans (ptPlace_P1 Qbar).symm)) with ⟨_, _, _, _, hz⟩; simp at hz
        · rcases mkPt_eq_iff.mp (ptPlace_injective Qbar (hi.trans (ptPlace_P2 Qbar).symm)) with ⟨_, _, _, _, hz⟩; simp at hz
      have hdiff_inf : mapDiv ιQbar (R - finPart13 R) (ptPlace Q) = 0 := by
        have hdecomp : R - finPart13 R = R (Place.inf .P0) • single (Place.inf .P0) 1 +
            R (Place.inf .P1) • single (Place.inf .P1) 1 + R (Place.inf .P2) • single (Place.inf .P2) 1 := by
          ext w; cases w with
          | inl p => simp [finPart13_apply_fin]
          | inr i => cases i <;> simp [finPart13_apply_inf]
        rw [hdecomp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
          ← ptPlace_P0 ℚ, ← ptPlace_P1 ℚ, ← ptPlace_P2 ℚ, mapDiv_ptPlace, mapDiv_ptPlace, mapDiv_ptPlace,
          mapPt_P0, mapPt_P1, mapPt_P2, ptPlace_P0 Qbar, ptPlace_P1 Qbar, ptPlace_P2 Qbar]
        simp only [Finsupp.add_apply, Finsupp.smul_apply,
          single_eq_of_ne (hne_inf .P0), single_eq_of_ne (hne_inf .P1), single_eq_of_ne (hne_inf .P2),
          smul_zero, add_zero]
      have hR_eq_fin : mapDiv ιQbar R (ptPlace Q) = mapDiv ιQbar (finPart13 R) (ptPlace Q) := by
        have := congrArg (fun D : Stage2.Div Qbar => D (ptPlace Q)) (map_sub (mapDiv ιQbar) R (finPart13 R))
        rw [hdiff_inf, Finsupp.sub_apply] at this; omega
      have hR_posneg : divPosPart R + divNegPart R = R := by
        ext w; have hw : 0 ≤ R w := div_nonneg_apply hR_nn w; simp [divPosPart, divNegPart, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
      rw [hR_posneg] at hv
      rw [mem_support_iff, ← hR_eq_fin, ← hv_eq]; exact mem_support_iff.mp hv
    have hbO_zero : ipEval pR (bO : Qbar) = 0 := hfin_eval (aO : Qbar) (bO : Qbar) hQ_aObO (hQ_aff ▸ hfin_mem)
    have hmap_ipO : ∀ l : List ℤ, ((ipEval l bO : O13) : Qbar) = ipEval l (bO : Qbar) := fun l => by
      induction l with
      | nil => exact coe_zero13
      | cons x xs ih =>
        dsimp only [ipEval]
        change ((x + bO * ipEval xs bO : O13) : Qbar) = (x : Qbar) + (bO : Qbar) * ipEval xs (bO : Qbar)
        rw [coe_add13, coe_mul13, show ((x : O13) : Qbar) = (x : Qbar) from map_intCast iO13 x, ih]
    have hbO_O : ipEval pR bO = 0 := Subtype.ext (by rw [hmap_ipO, hbO_zero, coe_zero13])
    have hb_eq : ψ13 bO = b := by
      have h1 : ψ13 bO * ψ13 q.z = ψ13 q.y := by
        rw [← map_mul]; congr 1; dsimp only [bO]; rw [← huz, mul_assoc, Units.inv_mul, mul_one]
      rw [hcy, hcz, mul_one] at h1
      exact mul_right_cancel₀ hc (h1.trans (mul_comm c b))
    have hbar := congrArg ψ13 hbO_O
    rw [map_zero] at hbar
    have hbar' : ipEval pR (ψ13 bO) = 0 := by
      have : ∀ l : List ℤ, ψ13 (ipEval l bO) = ipEval l (ψ13 bO) := fun l => by
        induction l with | nil => simp [ipEval] | cons a as ih => simp [ipEval, ih]
      rw [this] at hbar; exact hbar
    rw [hb_eq] at hbar'; exact hbar'
  · intro hdegR hlc_ne
    have hdeg_fin : degDiv (finPart13 R) = (dR : ℤ) := by
      rw [← idealDiv_affIdealOf13 hR_nn, degDiv_idealDiv_eq_finrank_relNorm (affIdealOf_ne_bot13 R), hrel_R]
      have hdeg_pR : (ipToPoly ℚ pR).natDegree = dR :=
        le_antisymm (ipToPoly_natDegree_le' pR) (Polynomial.le_natDegree_of_ne_zero (by
          rw [ipToPoly_coeff']; exact fun h0 => hlc_ne (by
            have hz : pR.getD dR 0 = 0 := Int.cast_injective (α := ℚ) (by simpa using h0)
            rw [hz, Int.cast_zero])))
      let pb := AdjoinRoot.powerBasis hpR_ne
      have hfin : Module.finrank ℚ (AdjoinRoot (ipToPoly ℚ pR)) = dR := by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg_pR]
      exact_mod_cast hfin
    have hR_eq : finPart13 R = R := eq_of_le_of_degDiv_eq (finPart13_le hR_nn) (by rw [hdeg_fin, hdegR])
    have hall_aff : ∀ Pbar ∈ redPts13 R, ∃ a b : k13, ∃ hQ : qfPoly a b 1 = 0, Pbar = mkAffPt a b hQ := by
      intro Pbar hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
      have hR_posneg : divPosPart R + divNegPart R = R := by
        ext w; have hw : 0 ≤ R w := div_nonneg_apply hR_nn w; simp [divPosPart, divNegPart, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
      rw [hR_posneg] at hv
      set Q := ptOfPlaceQbar v
      have hne_inf : ∀ i : InfPlace, v ≠ Place.inf i := fun i hi => by
        have hRi0 : R (Place.inf i) = 0 := by rw [← hR_eq, finPart13_apply_inf]
        have hmap0 : mapDiv ιQbar R (Place.inf i) = 0 := by
          cases i
          · rw [← ptPlace_P0 Qbar, ← mapPt_P0 ιQbar, mapDiv_ptPlace_apply_self, ptPlace_P0]; exact hRi0
          · rw [← ptPlace_P1 Qbar, ← mapPt_P1 ιQbar, mapDiv_ptPlace_apply_self, ptPlace_P1]; exact hRi0
          · rw [← ptPlace_P2 Qbar, ← mapPt_P2 ιQbar, mapDiv_ptPlace_apply_self, ptPlace_P2]; exact hRi0
        exact mem_support_iff.mp hv (hi ▸ hmap0)
      rcases Quotient.exists_rep Q with ⟨t, ht⟩
      have htz : t.z ≠ 0 := fun hz0 => by
        have hfac : t.x * t.y ^ 2 * (t.y - t.x) = 0 := by have h := t.hQ; rw [hz0] at h; unfold qfPoly at h; linear_combination h
        have hvQ : ptPlace Q = v := ptPlace_ptOfPlaceQbar v
        rcases mul_eq_zero.mp hfac with hxy | hyx
        · rcases mul_eq_zero.mp hxy with hx0 | hy2
          · have hy0 : t.y ≠ 0 := by rcases t.hne with h | h | h <;> [exact absurd hx0 h; exact h; exact absurd hz0 h]
            have h1 : Q = P1_pt Qbar := by rw [← ht]; exact mkPt_eq_iff.mpr ⟨t.y, hy0, by simp [hx0], by ring, by simp [hz0]⟩
            exact hne_inf .P1 (hvQ.symm.trans (by rw [h1, ptPlace_P1]))
          · have hy0 := eq_zero_of_pow_eq_zero hy2
            have hx0 : t.x ≠ 0 := by rcases t.hne with h | h | h <;> [exact h; exact absurd hy0 h; exact absurd hz0 h]
            have h0 : Q = P0_pt Qbar := by rw [← ht]; exact mkPt_eq_iff.mpr ⟨t.x, hx0, by ring, by simp [hy0], by simp [hz0]⟩
            exact hne_inf .P0 (hvQ.symm.trans (by rw [h0, ptPlace_P0]))
        · have hye := sub_eq_zero.mp hyx
          have hx0 : t.x ≠ 0 := by rcases t.hne with h | h | h <;> [exact h; exact hye ▸ h; exact absurd hz0 h]
          have h2 : Q = P2_pt Qbar := by rw [← ht]; exact mkPt_eq_iff.mpr ⟨t.x, hx0, by ring, by rw [hye]; ring, by simp [hz0]⟩
          exact hne_inf .P2 (hvQ.symm.trans (by rw [h2, ptPlace_P2]))
      let a : Qbar := t.x / t.z; let b : Qbar := t.y / t.z
      have hQa : qfPoly a b 1 = 0 := by
        have h := qfPoly_homog t.z⁻¹ t.x t.y t.z; rw [inv_mul_cancel₀ htz, t.hQ, mul_zero] at h
        simpa only [a, b, div_eq_inv_mul] using h
      have hQ_aff : Q = mkAffPt a b hQa := by
        rw [← ht]; exact mkPt_eq_iff.mpr ⟨t.z, htz, by dsimp [a]; field_simp [htz], by dsimp [b]; field_simp [htz], by ring⟩
      have hb_zero : ipEval pR b = 0 := hfin_eval a b hQa (by rw [hR_eq, ← hQ_aff, ptPlace_ptOfPlaceQbar]; exact hv)
      have hvb : v13 b ≤ 1 := v13_le_one_of_ipEval_zero_lead_unit pR hlc_ne b hb_zero
      have hva : v13 a ≤ 1 := v13_a_le_one_of_qfPoly_and_v13_b_le_one hQa hvb
      let aO : O13 := ⟨a, (O13.valuation_le_one_iff a).mp hva⟩
      let bO : O13 := ⟨b, (O13.valuation_le_one_iff b).mp hvb⟩
      have hQO : qfPoly aO bO 1 = 0 := Subtype.ext (by
        rw [coe_zero13]; change ((qfPoly aO bO 1 : O13) : Qbar) = 0
        simp only [qfPoly, coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_one13, coe_two13, coe_three13]; exact hQa)
      have hred_eq : redPt13 Q = mkAffPt (ψ13 aO) (ψ13 bO) (by simpa [qfPoly, map_ofNat] using congrArg ψ13 hQO) := by
        rw [hQ_aff]; exact redPt13_mkPt_primitive hQO (Or.inr (Or.inr (by simp)))
      exact ⟨ψ13 aO, ψ13 bO, _, hred_eq⟩
    have hnot_inf : ∀ Pbar : QfPoint k13, (Pbar = P0_pt k13 ∨ Pbar = P1_pt k13 ∨ Pbar = P2_pt k13) →
        Pbar ∉ redPts13 R := fun Pbar hinf hmem => by
      obtain ⟨a, b, hQ, heq⟩ := hall_aff Pbar hmem
      rcases hinf with rfl | rfl | rfl
      · rcases mkPt_eq_iff.mp heq with ⟨w, hw, _, _, hz⟩; simp at hz; exact hw hz.symm
      · rcases mkPt_eq_iff.mp heq with ⟨w, hw, _, _, hz⟩; simp at hz; exact hw hz.symm
      · rcases mkPt_eq_iff.mp heq with ⟨w, hw, _, _, hz⟩; simp at hz; exact hw hz.symm
    exact ⟨hnot_inf _ (Or.inl rfl), hnot_inf _ (Or.inr (Or.inl rfl)), hnot_inf _ (Or.inr (Or.inr rfl))⟩

-- Exact integer norm polynomials & fixed-part relNorm certificates for `q = 13` (8 forms total!)
def lA13_Q3 : Fin 3 → Q3L := ![([], [], []), ([1], [], []), ([0, -1], [], [])]
def lB13_Q3 : Fin 3 → Q3L := ![([-1], [], []), ([-1], [], []), ([0, 1], [1], [])]
def lC13_Q3 : Fin 3 → Q3L := ![([0, 1], [], []), ([-1], [-1], []), ([0, 1], [], [])]
def pow3Q3_13 (f : Q3L) (l1 l2 l3 : Fin 3 → Q3L) : Fin 10 → Q3L :=
  mul2to3 q3LAdd q3LMul (mul1to2 q3LAdd q3LMul (fun j => q3LMul f (l1 j)) l2) l3
def pow4Q3_13 (f : Q3L) (l1 l2 l3 l4 : Fin 3 → Q3L) : Fin 15 → Q3L :=
  mul3to4 q3LAdd q3LMul (mul2to3 q3LAdd q3LMul (mul1to2 q3LAdd q3LMul (fun j => q3LMul f (l1 j)) l2) l3) l4
def phi2Q3_13 (m : Fin 10) : Q3L :=
  combPhi2 q3LAdd (fun f l1 l2 l3 => pow3Q3_13 f l1 l2 l3 m) (fun i => v4ToQ3 (t2CwVec i)) lA13_Q3 lB13_Q3 lC13_Q3
def a2Q3_13 : Fin 4 → Q3L
  | 0 => v4ToQ3 (t2CwVec 9) | 1 => v4ToQ3 (t2CwVec 8) | 2 => v4ToQ3 (t2CwVec 7) | 3 => v4ToQ3 (t2CwVec 6)
def phi3Q3_13 (m : Fin 15) : Q3L :=
  combPhi3 q3LAdd (fun f l1 l2 l3 l4 => pow4Q3_13 f l1 l2 l3 l4 m) (fun i => v5ToQ3 (t3CwVec i)) lA13_Q3 lB13_Q3 lC13_Q3
def b2Q3_13 : Fin 5 → Q3L
  | 0 => v5ToQ3 (t3CwVec 4) | 1 => v5ToQ3 (t3CwVec 8) | 2 => v5ToQ3 (t3CwVec 11)
  | 3 => v5ToQ3 (t3CwVec 13) | 4 => v5ToQ3 (t3CwVec 14)

lemma toAffFunc_add13 {d : ℕ} {u v : V d ℤ} {qu qv : Q3L}
    (h1 : toAffFunc d (mapV d aZQ u) = q3LToAff ℚ qu)
    (h2 : toAffFunc d (mapV d aZQ v) = q3LToAff ℚ qv) :
    toAffFunc d (mapV d aZQ (u + v)) = q3LToAff ℚ (q3LAdd qu qv) := by
  rw [mapV_add, map_add, h1, h2, q3LToAff_add]

lemma toAffFunc_mul13 {d : ℕ} {u : V d ℤ} {v : V 1 ℤ} {qu qv : Q3L}
    (h1 : toAffFunc d (mapV d aZQ u) = q3LToAff ℚ qu)
    (h2 : toAffFunc 1 (mapV 1 aZQ v) = q3LToAff ℚ qv) :
    toAffFunc (d + 1) (mapV (d + 1) aZQ (mulV d 1 u v)) = q3LToAff ℚ (q3LMul qu qv) := by
  rw [mapV_mulV, toAffFunc_mulV, h1, h2, q3LToAff_mul]

lemma toAffFunc_mul1to2_13 {d : ℕ} (u : Fin 3 → V d ℤ) (v : Fin 3 → V 1 ℤ)
    (qu qv : Fin 3 → Q3L)
    (hu : ∀ j, toAffFunc d (mapV d aZQ (u j)) = q3LToAff ℚ (qu j))
    (hv : ∀ j, toAffFunc 1 (mapV 1 aZQ (v j)) = q3LToAff ℚ (qv j)) :
    ∀ k : Fin 6, toAffFunc (d + 1) (mapV (d + 1) aZQ (mul1to2 (· + ·) (fun a b => mulV d 1 a b) u v k)) =
      q3LToAff ℚ (mul1to2 q3LAdd q3LMul qu qv k)
  | 0 => toAffFunc_mul13 (hu 0) (hv 0)
  | 1 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 1)) (toAffFunc_mul13 (hu 1) (hv 0))
  | 2 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 0))
  | 3 => toAffFunc_mul13 (hu 1) (hv 1)
  | 4 => toAffFunc_add13 (toAffFunc_mul13 (hu 1) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 1))
  | 5 => toAffFunc_mul13 (hu 2) (hv 2)

lemma toAffFunc_mul2to3_13 {d : ℕ} (u : Fin 6 → V d ℤ) (v : Fin 3 → V 1 ℤ)
    (qu : Fin 6 → Q3L) (qv : Fin 3 → Q3L)
    (hu : ∀ j, toAffFunc d (mapV d aZQ (u j)) = q3LToAff ℚ (qu j))
    (hv : ∀ j, toAffFunc 1 (mapV 1 aZQ (v j)) = q3LToAff ℚ (qv j)) :
    ∀ k : Fin 10, toAffFunc (d + 1) (mapV (d + 1) aZQ (mul2to3 (· + ·) (fun a b => mulV d 1 a b) u v k)) =
      q3LToAff ℚ (mul2to3 q3LAdd q3LMul qu qv k)
  | 0 => toAffFunc_mul13 (hu 0) (hv 0)
  | 1 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 1)) (toAffFunc_mul13 (hu 1) (hv 0))
  | 2 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 0))
  | 3 => toAffFunc_add13 (toAffFunc_mul13 (hu 1) (hv 1)) (toAffFunc_mul13 (hu 3) (hv 0))
  | 4 => toAffFunc_add13 (toAffFunc_add13 (toAffFunc_mul13 (hu 1) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 1))) (toAffFunc_mul13 (hu 4) (hv 0))
  | 5 => toAffFunc_add13 (toAffFunc_mul13 (hu 2) (hv 2)) (toAffFunc_mul13 (hu 5) (hv 0))
  | 6 => toAffFunc_mul13 (hu 3) (hv 1)
  | 7 => toAffFunc_add13 (toAffFunc_mul13 (hu 3) (hv 2)) (toAffFunc_mul13 (hu 4) (hv 1))
  | 8 => toAffFunc_add13 (toAffFunc_mul13 (hu 4) (hv 2)) (toAffFunc_mul13 (hu 5) (hv 1))
  | 9 => toAffFunc_mul13 (hu 5) (hv 2)

lemma toAffFunc_mul3to4_13 {d : ℕ} (u : Fin 10 → V d ℤ) (v : Fin 3 → V 1 ℤ)
    (qu : Fin 10 → Q3L) (qv : Fin 3 → Q3L)
    (hu : ∀ j, toAffFunc d (mapV d aZQ (u j)) = q3LToAff ℚ (qu j))
    (hv : ∀ j, toAffFunc 1 (mapV 1 aZQ (v j)) = q3LToAff ℚ (qv j)) :
    ∀ k : Fin 15, toAffFunc (d + 1) (mapV (d + 1) aZQ (mul3to4 (· + ·) (fun a b => mulV d 1 a b) u v k)) =
      q3LToAff ℚ (mul3to4 q3LAdd q3LMul qu qv k)
  | 0 => toAffFunc_mul13 (hu 0) (hv 0)
  | 1 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 1)) (toAffFunc_mul13 (hu 1) (hv 0))
  | 2 => toAffFunc_add13 (toAffFunc_mul13 (hu 0) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 0))
  | 3 => toAffFunc_add13 (toAffFunc_mul13 (hu 1) (hv 1)) (toAffFunc_mul13 (hu 3) (hv 0))
  | 4 => toAffFunc_add13 (toAffFunc_add13 (toAffFunc_mul13 (hu 1) (hv 2)) (toAffFunc_mul13 (hu 2) (hv 1))) (toAffFunc_mul13 (hu 4) (hv 0))
  | 5 => toAffFunc_add13 (toAffFunc_mul13 (hu 2) (hv 2)) (toAffFunc_mul13 (hu 5) (hv 0))
  | 6 => toAffFunc_add13 (toAffFunc_mul13 (hu 3) (hv 1)) (toAffFunc_mul13 (hu 6) (hv 0))
  | 7 => toAffFunc_add13 (toAffFunc_add13 (toAffFunc_mul13 (hu 3) (hv 2)) (toAffFunc_mul13 (hu 4) (hv 1))) (toAffFunc_mul13 (hu 7) (hv 0))
  | 8 => toAffFunc_add13 (toAffFunc_add13 (toAffFunc_mul13 (hu 4) (hv 2)) (toAffFunc_mul13 (hu 5) (hv 1))) (toAffFunc_mul13 (hu 8) (hv 0))
  | 9 => toAffFunc_add13 (toAffFunc_mul13 (hu 5) (hv 2)) (toAffFunc_mul13 (hu 9) (hv 0))
  | 10 => toAffFunc_mul13 (hu 6) (hv 1)
  | 11 => toAffFunc_add13 (toAffFunc_mul13 (hu 6) (hv 2)) (toAffFunc_mul13 (hu 7) (hv 1))
  | 12 => toAffFunc_add13 (toAffFunc_mul13 (hu 7) (hv 2)) (toAffFunc_mul13 (hu 8) (hv 1))
  | 13 => toAffFunc_add13 (toAffFunc_mul13 (hu 8) (hv 2)) (toAffFunc_mul13 (hu 9) (hv 1))
  | 14 => toAffFunc_mul13 (hu 9) (hv 2)

lemma toAffFunc_linABC_13 :
    (∀ j, toAffFunc 1 (mapV 1 aZQ (lA_V1 j)) = q3LToAff ℚ (lA13_Q3 j)) ∧
    (∀ j, toAffFunc 1 (mapV 1 aZQ (lB_V1 j)) = q3LToAff ℚ (lB13_Q3 j)) ∧
    (∀ j, toAffFunc 1 (mapV 1 aZQ (lC_V1 j)) = q3LToAff ℚ (lC13_Q3 j)) := by
  have hY : AdjoinRoot.of (qfPolyY ℚ) Polynomial.X = affY ℚ := rfl
  have hlin : ∀ a b c : ℤ, toAffFunc 1 (mapV 1 (Int.castRingHom ℚ) (linFormV1 a b c)) =
      (a : QfAffRing ℚ) * affX ℚ + (b : QfAffRing ℚ) * affY ℚ + (c : QfAffRing ℚ) := fun a b c => by
    rw [toAffFunc_eq_evalV, mapV_linFormV1, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affX_affY ℚ)]
    simp only [eq_intCast, map_intCast]; ring
  exact ⟨fun j => by fin_cases j <;> change toAffFunc 1 (mapV 1 (Int.castRingHom ℚ) (linFormV1 _ _ _)) = _ <;>
      rw [hlin] <;> simp [lA13_Q3, q3LToAff, ipToPoly, hY, add_comm],
    fun j => by fin_cases j <;> change toAffFunc 1 (mapV 1 (Int.castRingHom ℚ) (linFormV1 _ _ _)) = _ <;>
      rw [hlin] <;> simp [lB13_Q3, q3LToAff, ipToPoly, hY, add_comm],
    fun j => by fin_cases j <;> change toAffFunc 1 (mapV 1 (Int.castRingHom ℚ) (linFormV1 _ _ _)) = _ <;>
      rw [hlin] <;> simp [lC13_Q3, q3LToAff, ipToPoly, hY, add_comm]⟩

lemma toAffFunc_Phi2_13 (m : Fin 10) :
    toAffFunc 7 (mapV 7 aZQ (Phi2_V m)) = q3LToAff ℚ (phi2Q3_13 m) := by
  obtain ⟨hA, hB, hC⟩ := toAffFunc_linABC_13
  have hp3 : ∀ i l1 l2 l3 q1 q2 q3,
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l1 j)) = q3LToAff ℚ (q1 j)) →
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l2 j)) = q3LToAff ℚ (q2 j)) →
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l3 j)) = q3LToAff ℚ (q3 j)) →
      toAffFunc 7 (mapV 7 aZQ (pow3V (t2VecZ i) l1 l2 l3 m)) = q3LToAff ℚ (pow3Q3_13 (v4ToQ3 (t2CwVec i)) q1 q2 q3 m) :=
    fun i l1 l2 l3 q1 q2 q3 h1 h2 h3 =>
      toAffFunc_mul2to3_13 _ _ _ _ (toAffFunc_mul1to2_13 _ _ _ _ (fun j => toAffFunc_mul13 (toAffFunc_mkV4R ℚ (t2CwVec i)) (h1 j)) h2) h3 m
  unfold Phi2_V phi2Q3_13 combPhi2
  exact toAffFunc_add13 (toAffFunc_add13 (toAffFunc_add13 (toAffFunc_add13 (toAffFunc_add13 (toAffFunc_add13
    (toAffFunc_add13 (toAffFunc_add13 (toAffFunc_add13 (hp3 0 _ _ _ _ _ _ hA hA hA) (hp3 1 _ _ _ _ _ _ hA hA hB))
    (hp3 2 _ _ _ _ _ _ hA hA hC)) (hp3 3 _ _ _ _ _ _ hA hB hB)) (hp3 4 _ _ _ _ _ _ hA hC hC))
    (hp3 5 _ _ _ _ _ _ hA hB hC)) (hp3 6 _ _ _ _ _ _ hB hB hB)) (hp3 7 _ _ _ _ _ _ hB hB hC))
    (hp3 8 _ _ _ _ _ _ hB hC hC)) (hp3 9 _ _ _ _ _ _ hC hC hC)

lemma toAffFunc_A2_13 (k : Fin 4) :
    toAffFunc 4 (mapV 4 aZQ (A2_V k)) = q3LToAff ℚ (a2Q3_13 k) := by
  fin_cases k <;> exact toAffFunc_mkV4R ℚ _

lemma toAffFunc_Phi3_13 (m : Fin 15) :
    toAffFunc 9 (mapV 9 aZQ (Phi3_V m)) = q3LToAff ℚ (phi3Q3_13 m) := by
  obtain ⟨hA, hB, hC⟩ := toAffFunc_linABC_13
  have hp4 : ∀ i l1 l2 l3 l4 q1 q2 q3 q4,
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l1 j)) = q3LToAff ℚ (q1 j)) →
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l2 j)) = q3LToAff ℚ (q2 j)) →
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l3 j)) = q3LToAff ℚ (q3 j)) →
      (∀ j, toAffFunc 1 (mapV 1 aZQ (l4 j)) = q3LToAff ℚ (q4 j)) →
      toAffFunc 9 (mapV 9 aZQ (pow4V (t3VecZ i) l1 l2 l3 l4 m)) = q3LToAff ℚ (pow4Q3_13 (v5ToQ3 (t3CwVec i)) q1 q2 q3 q4 m) :=
    fun i l1 l2 l3 l4 q1 q2 q3 q4 h1 h2 h3 h4 =>
      toAffFunc_mul3to4_13 _ _ _ _ (toAffFunc_mul2to3_13 _ _ _ _
        (toAffFunc_mul1to2_13 _ _ _ _ (fun j => toAffFunc_mul13 (toAffFunc_mkV5 ℚ (t3CwVec i)) (h1 j)) h2) h3) h4 m
  unfold Phi3_V phi3Q3_13 combPhi3
  have ha := @toAffFunc_add13 9
  exact ha (ha (ha (ha (ha (ha (ha (ha (ha (ha (ha (ha (ha (ha (hp4 0 _ _ _ _ _ _ _ _ hA hA hA hA)
    (hp4 1 _ _ _ _ _ _ _ _ hA hA hA hC)) (hp4 2 _ _ _ _ _ _ _ _ hA hA hC hC))
    (hp4 3 _ _ _ _ _ _ _ _ hA hC hC hC)) (hp4 4 _ _ _ _ _ _ _ _ hC hC hC hC))
    (hp4 5 _ _ _ _ _ _ _ _ hA hA hA hB)) (hp4 6 _ _ _ _ _ _ _ _ hA hA hB hC))
    (hp4 7 _ _ _ _ _ _ _ _ hA hB hC hC)) (hp4 8 _ _ _ _ _ _ _ _ hB hC hC hC))
    (hp4 9 _ _ _ _ _ _ _ _ hA hA hB hB)) (hp4 10 _ _ _ _ _ _ _ _ hA hB hB hC))
    (hp4 11 _ _ _ _ _ _ _ _ hB hB hC hC)) (hp4 12 _ _ _ _ _ _ _ _ hA hB hB hB))
    (hp4 13 _ _ _ _ _ _ _ _ hB hB hB hC)) (hp4 14 _ _ _ _ _ _ _ _ hB hB hB hB)

lemma toAffFunc_B2_13 (k : Fin 5) :
    toAffFunc 5 (mapV 5 aZQ (B2_V k)) = q3LToAff ℚ (b2Q3_13 k) := by
  fin_cases k <;> exact toAffFunc_mkV5 ℚ _

def fixA1L13 : List ℤ := ipMulR (ipMulR d4BW2L [1, 1]) s7L
def fixB1L13 : List ℤ := ipMulR (ipMulR (ipMulR d4BW3L [-3, 2]) s2L) s6L
def rHv2L13 : List ℤ := [49, -210, 322, -122, -246, 350, -153, -12, 28, -6]
def rHw2L13 : List ℤ := [0, 0, 16, -48, -55, 366, -464, 92, 223, -154, 28, 0, -11, 10, -2]
def rA2_0L13 : List ℤ := [21, -188, 578, -902, 792, -372, 72]
def rA2_3L13 : List ℤ := [0, 0, 448, -2208, 3824, -2856, 400, 456, -78, -21]
def rHw3L13 : List ℤ := [-9, 180, -1476, 6138, -11662, -3315, 60657, -104362, 19629, 148669, -183927, 58124, 24770, 2936, -33438, 22573, -5714, -7, 395, -114, 12]
def rB2_1L13 : List ℤ := [540, -3537, -3726, 17280, -33795, 29835, -8568, -2958, 3087, -1334, 390, -54]
def rB2_4L13 : List ℤ := [-2025, 8235, -12528, 11151, -10386, 8451, 459, -9252, 9042, -4236, 1416, -432, 64]

lemma norm_certs_13 :
    ipTrimR (ipSubR (q3LNorm (phi2Q3_13 6)) (ipMulR fixA1L13 rHv2L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (phi2Q3_13 9)) (ipMulR fixA1L13 rHw2L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (a2Q3_13 0)) (ipMulR d4BW2L rA2_0L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (a2Q3_13 3)) (ipMulR d4BW2L rA2_3L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (phi3Q3_13 14)) (ipMulR fixB1L13 rHw3L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (b2Q3_13 1)) (ipMulR d4BW3L rB2_1L13)) = [] ∧
    ipTrimR (ipSubR (q3LNorm (b2Q3_13 4)) (ipMulR d4BW3L rB2_4L13)) = [] := by decide +kernel

lemma affIdealOf_nsmul_inf13 (n : ℕ) (i : InfPlace) :
    affIdealOf ((n : ℤ) • single (Place.inf i) (1 : ℤ)) = ⊤ := by
  induction n with
  | zero => simp [affIdealOf]
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) • single (Place.inf i) (1 : ℤ) =
        (n : ℤ) • single (Place.inf i) 1 + single (Place.inf i) 1 by push_cast; module,
      affIdealOf_add (smul_nonneg (by positivity) (single_nonneg.mpr (by norm_num))) (single_nonneg.mpr (by norm_num)),
      ih, affIdealOf_single_inf, Ideal.mul_top]

lemma fix_relNorms_13 :
    Ideal.relNorm (Polynomial ℚ) (affIdealOf fixA1) = Ideal.span {ipToPoly ℚ fixA1L13} ∧
    Ideal.relNorm (Polynomial ℚ) (affIdealOf fixA2) = Ideal.span {ipToPoly ℚ d4BW2L} ∧
    Ideal.relNorm (Polynomial ℚ) (affIdealOf fixB1) = Ideal.span {ipToPoly ℚ fixB1L13} ∧
    Ideal.relNorm (Polynomial ℚ) (affIdealOf fixB2) = Ideal.span {ipToPoly ℚ d4BW3L} := by
  have h1 := fun v : Place ℚ => (single_nonneg.mpr (by norm_num) : (0 : Stage2.Div ℚ) ≤ single v 1)
  have hP5 : Ideal.relNorm (Polynomial ℚ) (affIdealOf (single (ptPlace (P5_pt ℚ)) 1)) = Ideal.span {ipToPoly ℚ [1, 1]} := by
    rw [show P5_pt ℚ = mkAffPt 1 (-1) (by unfold qfPoly; norm_num) from rfl, relNorm_single_affPt]; congr 1; simp [ipToPoly]; ring
  have hP6 : Ideal.relNorm (Polynomial ℚ) (affIdealOf (single (ptPlace (P6_pt ℚ)) 1)) = Ideal.span {ipToPoly ℚ [-3, 2]} := by
    rw [show P6_pt ℚ = mkAffPt (5 / 2) (3 / 2) (by unfold qfPoly; ring) from mkPt_eq_iff.mpr ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩, relNorm_single_affPt]
    refine Ideal.span_singleton_eq_span_singleton.mpr ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num)), ?_⟩
    change (Polynomial.X - Polynomial.C (3 / 2 : ℚ)) * Polynomial.C (2 : ℚ) = ipToPoly ℚ [-3, 2]
    simp only [ipToPoly, Int.cast_neg, Int.cast_ofNat]; rw [sub_mul, ← Polynomial.C_mul]; norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fixA1, affIdealOf_add (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (smul_nonneg (by norm_num) (h1 _)) (h1 _),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, affIdealOf_nsmul_inf13 2 .P0, Ideal.top_mul, map_mul, map_mul, hP5, V_BW2, bw2Data.relNorm_eq, V_S7, s7Data.relNorm_eq,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, fixA1L13, ipToPoly_mulR, ipToPoly_mulR]
    exact congrArg (fun p : Polynomial ℚ => Ideal.span {p}) (by rw [mul_comm (ipToPoly ℚ [1, 1]) (ipToPoly ℚ d4BW2L)])
  · rw [fixA2, affIdealOf_add (smul_nonneg (by norm_num) (h1 _)) (h1 _),
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, affIdealOf_nsmul_inf13 3 .P0, Ideal.top_mul, V_BW2, bw2Data.relNorm_eq]
  · rw [fixB1,
      affIdealOf_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _)) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (add_nonneg (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (add_nonneg (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (add_nonneg (smul_nonneg (by norm_num) (h1 _)) (h1 _)) (h1 _),
      affIdealOf_add (smul_nonneg (by norm_num) (h1 _)) (h1 _),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, affIdealOf_nsmul_inf13 2 .P0, affIdealOf_single_inf, Ideal.mul_top, Ideal.top_mul,
      map_mul, map_mul, map_mul, hP6, V_BW3, bw3Data.relNorm_eq, V_S2, s2Data.relNorm_eq, V_S6, s6Data.relNorm_eq,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, fixB1L13, ipToPoly_mulR, ipToPoly_mulR, ipToPoly_mulR]
    exact congrArg (fun p : Polynomial ℚ => Ideal.span {p}) (by rw [mul_comm (ipToPoly ℚ [-3, 2]) (ipToPoly ℚ d4BW3L)])
  · rw [fixB2, affIdealOf_add (smul_nonneg (by norm_num) (h1 _)) (h1 _),
      show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, affIdealOf_nsmul_inf13 4 .P0, Ideal.top_mul, V_BW3, bw3Data.relNorm_eq]

lemma ipToPoly_ne_zero13 (cs : List ℤ) (k : ℕ) (hk : cs.getD k 0 ≠ 0) : ipToPoly ℚ cs ≠ 0 :=
  fun h0 => hk (Int.cast_injective (α := ℚ) (by have := congrArg (fun p => p.coeff k) h0; rwa [ipToPoly_coeff', Polynomial.coeff_zero] at this))

lemma redPt13_rat_cases (P : QfPoint ℚ) :
    redPt13 (mapPt ιQbar P) = P0_pt k13 ∨ redPt13 (mapPt ιQbar P) = P1_pt k13 ∨ redPt13 (mapPt ιQbar P) = P2_pt k13 ∨
    ∃ (a b : ZMod 13) (hQ : qfPoly (ZMod.castHom (dvd_refl 13) k13 a) (ZMod.castHom (dvd_refl 13) k13 b) 1 = 0),
      redPt13 (mapPt ιQbar P) = mkAffPt (ZMod.castHom (dvd_refl 13) k13 a) (ZMod.castHom (dvd_refl 13) k13 b) hQ := by
  obtain ⟨a, b, c, p, hax, hby, hcz⟩ := exists_int_primPt13_of_rat P
  let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
  have hcomp : ∀ n : ℤ, ψ13 (n : O13) = ι13 (n : ZMod 13) := fun n => by simp [ι13]
  have hred : redPt13 (mapPt ιQbar P) = mkPt (ι13 (a : ZMod 13)) (ι13 (b : ZMod 13)) (ι13 (c : ZMod 13))
      (by simpa [hax, hby, hcz, hcomp] using p.hred)
      (by have := congrArg ψ13 p.hQ; simpa [qfPoly, hax, hby, hcz, hcomp, map_ofNat] using this) := by
    conv_lhs => rw [p.hP]
    rw [redPt13_mkPt_primitive p.hQ p.hred]; congr 1 <;> simp [hax, hby, hcz, hcomp]
  by_cases hc : (c : ZMod 13) = 0
  · have hQ13 : qfPoly (a : ZMod 13) (b : ZMod 13) 0 = 0 := by
      apply ι13.injective; have h := congrArg ψ13 p.hQ
      simpa [qfPoly, hax, hby, hcz, hcomp, hc, map_ofNat] using h
    have hfac : (a : ZMod 13) * (b : ZMod 13) ^ 2 * ((b : ZMod 13) - (a : ZMod 13)) = 0 := by
      unfold qfPoly at hQ13; linear_combination hQ13
    have hab_ne : (a : ZMod 13) ≠ 0 ∨ (b : ZMod 13) ≠ 0 := by
      have h := p.hred; rw [hax, hby, hcz, hcomp, hcomp, hcomp, hc, map_zero] at h
      rcases h with h | h | h
      · exact Or.inl fun e => h (by rw [e, map_zero])
      · exact Or.inr fun e => h (by rw [e, map_zero])
      · exact absurd rfl h
    rcases mul_eq_zero.mp hfac with hab | hba
    · rcases mul_eq_zero.mp hab with ha0 | hb2
      · have hb0 : (b : ZMod 13) ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
        right; left; rw [hred]; unfold P1_pt; rw [mkPt_eq_iff]
        exact ⟨ι13 (b : ZMod 13), (map_ne_zero_iff ι13 ι13.injective).mpr hb0, by simp [ha0], by ring, by simp [hc]⟩
      · have hb0 : (b : ZMod 13) = 0 := eq_zero_of_pow_eq_zero hb2
        have ha0 : (a : ZMod 13) ≠ 0 := hab_ne.resolve_right (not_not.mpr hb0)
        left; rw [hred]; unfold P0_pt; rw [mkPt_eq_iff]
        exact ⟨ι13 (a : ZMod 13), (map_ne_zero_iff ι13 ι13.injective).mpr ha0, by ring, by simp [hb0], by simp [hc]⟩
    · have hba' := sub_eq_zero.mp hba
      have ha0 : (a : ZMod 13) ≠ 0 := by rcases hab_ne with h | h; exact h; exact hba' ▸ h
      right; right; left; rw [hred]; unfold P2_pt; rw [mkPt_eq_iff]
      exact ⟨ι13 (a : ZMod 13), (map_ne_zero_iff ι13 ι13.injective).mpr ha0, by ring, by rw [hba']; ring, by simp [hc]⟩
  · right; right; right
    let a1 : ZMod 13 := (a : ZMod 13) / (c : ZMod 13)
    let b1 : ZMod 13 := (b : ZMod 13) / (c : ZMod 13)
    have hcK : ι13 (c : ZMod 13) ≠ 0 := (map_ne_zero_iff ι13 ι13.injective).mpr hc
    have hQ1 : qfPoly (ι13 a1) (ι13 b1) 1 = 0 := by
      have h := qfPoly_homog (ι13 (c : ZMod 13))⁻¹ (ι13 (a : ZMod 13)) (ι13 (b : ZMod 13)) (ι13 (c : ZMod 13))
      have h0 : qfPoly (ι13 (a : ZMod 13)) (ι13 (b : ZMod 13)) (ι13 (c : ZMod 13)) = 0 := by
        have := congrArg ψ13 p.hQ; simpa [qfPoly, hax, hby, hcz, hcomp, map_ofNat] using this
      rw [h0, mul_zero, inv_mul_cancel₀ hcK] at h
      have ha1 : (ι13 (c : ZMod 13))⁻¹ * ι13 (a : ZMod 13) = ι13 a1 := by
        simp only [a1, map_div₀]; rw [div_eq_inv_mul]
      have hb1 : (ι13 (c : ZMod 13))⁻¹ * ι13 (b : ZMod 13) = ι13 b1 := by
        simp only [b1, map_div₀]; rw [div_eq_inv_mul]
      rw [ha1, hb1] at h; exact h
    refine ⟨a1, b1, hQ1, ?_⟩
    rw [hred]; unfold mkAffPt; rw [mkPt_eq_iff]
    refine ⟨ι13 (c : ZMod 13), hcK, ?_, ?_, by ring⟩
    · simp only [a1, map_div₀]; exact (mul_div_cancel₀ _ hcK).symm
    · simp only [b1, map_div₀]; exact (mul_div_cancel₀ _ hcK).symm

lemma zmod13_avoid_certs :
    (∀ b : ZMod 13, ipEval rHw2L13 b ≠ 0 ∨ ipEval rHv2L13 b ≠ 0) ∧
    (∀ b : ZMod 13, ipEval rA2_3L13 b ≠ 0 ∨ ipEval rA2_0L13 b ≠ 0) ∧
    (∀ b : ZMod 13, ipEval rHw3L13 b ≠ 0) ∧
    (∀ b : ZMod 13, ipEval rB2_1L13 b ≠ 0) := by decide

lemma evalV_prim_13_of_eval_pt {d : ℕ} (F : V d ℤ) (x y z : ZMod 13)
    (hne : evalV d (mapV d (Int.castRingHom (ZMod 13)) F) x y z ≠ 0) :
    mapV d (Int.castRingHom k13) F ≠ 0 ∧ mapV d aZQ F ≠ 0 := by
  have h13 : mapV d (Int.castRingHom (ZMod 13)) F ≠ 0 := fun h0 => hne (by rw [h0, evalV_zero])
  let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
  have hk : mapV d (Int.castRingHom k13) F ≠ 0 := fun h0 => h13 (by
    ext m; apply ι13.injective; have := congrFun h0 m; simpa [mapV, ι13] using this)
  have hQ : mapV d aZQ F ≠ 0 := fun h0 => h13 (by
    ext m; have hFm : F m = 0 := Int.cast_injective (α := ℚ) (by simpa [mapV] using congrFun h0 m)
    simp [mapV, hFm])
  exact ⟨hk, hQ⟩

lemma exists_good_Phi2_13 (P : QfPoint ℚ) :
    ∃ m : Fin 10, ∃ (_ : mapV 7 (Int.castRingHom k13) (Phi2_V m) ≠ 0)
      (hFQ : mapV 7 aZQ (Phi2_V m) ≠ 0),
      fixA1 ≤ divHom 7 (mapV 7 aZQ (Phi2_V m)) hFQ ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom 7 (mapV 7 aZQ (Phi2_V m)) hFQ - fixA1) := by
  have h9 := evalV_prim_13_of_eval_pt (Phi2_V 9) 1 1 1 (by
    rw [evalV_Phi2_eq_evalPhi2Pt _ _ _ (by unfold qfPoly; decide)]; decide)
  have h6 := evalV_prim_13_of_eval_pt (Phi2_V 6) 10 2 1 (by
    rw [evalV_Phi2_eq_evalPhi2Pt _ _ _ (by unfold qfPoly; decide)]; decide)
  have hres9 := residual_avoid_13_of_q3Norm (Phi2_V 9) (phi2Q3_13 9) (toAffFunc_Phi2_13 9) h9.2
    fixA1_nonneg (fixA1_le_Phi2 9 h9.2) fix_relNorms_13.1 (ipToPoly_ne_zero13 fixA1L13 0 (by decide +kernel))
    norm_certs_13.2.1 (ipToPoly_ne_zero13 rHw2L13 14 (by decide))
  have hres6 := residual_avoid_13_of_q3Norm (Phi2_V 6) (phi2Q3_13 6) (toAffFunc_Phi2_13 6) h6.2
    fixA1_nonneg (fixA1_le_Phi2 6 h6.2) fix_relNorms_13.1 (ipToPoly_ne_zero13 fixA1L13 0 (by decide +kernel))
    norm_certs_13.1 (ipToPoly_ne_zero13 rHv2L13 9 (by decide))
  have hinf9 := hres9.2 (by rw [map_sub, degDiv_divHom, degDiv_fixA1]; decide)
    (by change ((-2 : ℤ) : k13) ≠ 0; rw [← map_intCast ψ13 (-2)]; exact (isUnit_O13_iff_ψ13_ne_zero ((-2 : ℤ) : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ (-2))))
  rcases redPt13_rat_cases P with h | h | h | ⟨a, b, hQ, h⟩
  · exact ⟨9, h9.1, h9.2, fixA1_le_Phi2 9 h9.2, h ▸ hinf9.1⟩
  · exact ⟨9, h9.1, h9.2, fixA1_le_Phi2 9 h9.2, h ▸ hinf9.2.1⟩
  · exact ⟨9, h9.1, h9.2, fixA1_le_Phi2 9 h9.2, h ▸ hinf9.2.2⟩
  · let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
    have hmap_ip : ∀ l : List ℤ, ipEval l (ι13 b) = ι13 (ipEval l b) := fun l => by
      induction l with | nil => simp [ipEval] | cons c cs ih => simp [ipEval, ih]
    rcases zmod13_avoid_certs.1 b with hb9 | hb6
    · exact ⟨9, h9.1, h9.2, fixA1_le_Phi2 9 h9.2, fun hm => hb9 (ι13.injective (by
        rw [← hmap_ip, hres9.1 _ _ hQ (h ▸ hm), map_zero]))⟩
    · exact ⟨6, h6.1, h6.2, fixA1_le_Phi2 6 h6.2, fun hm => hb6 (ι13.injective (by
        rw [← hmap_ip, hres6.1 _ _ hQ (h ▸ hm), map_zero]))⟩

lemma exists_good_A2_13 (P : QfPoint ℚ) :
    ∃ k : Fin 4, ∃ (_ : mapV 4 (Int.castRingHom k13) (A2_V k) ≠ 0)
      (hFQ : mapV 4 aZQ (A2_V k) ≠ 0),
      fixA2 ≤ divHom 4 (mapV 4 aZQ (A2_V k)) hFQ ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom 4 (mapV 4 aZQ (A2_V k)) hFQ - fixA2) := by
  have h3 := evalV_prim_13_of_eval_pt (A2_V 3) 0 1 0 (by rw [A2_V, t2VecZ, mapV_mkV4R, evalV_mkV4R]; decide)
  have h0 := evalV_prim_13_of_eval_pt (A2_V 0) 0 0 1 (by rw [A2_V, t2VecZ, mapV_mkV4R, evalV_mkV4R]; decide)
  have hres3 := residual_avoid_13_of_q3Norm (A2_V 3) (a2Q3_13 3) (toAffFunc_A2_13 3) h3.2
    fixA2_nonneg (fixA2_le_A2 3 h3.2) fix_relNorms_13.2.1 (ipToPoly_ne_zero13 d4BW2L 4 (by decide))
    norm_certs_13.2.2.2.1 (ipToPoly_ne_zero13 rA2_3L13 9 (by decide))
  have hres0 := residual_avoid_13_of_q3Norm (A2_V 0) (a2Q3_13 0) (toAffFunc_A2_13 0) h0.2
    fixA2_nonneg (fixA2_le_A2 0 h0.2) fix_relNorms_13.2.1 (ipToPoly_ne_zero13 d4BW2L 4 (by decide))
    norm_certs_13.2.2.1 (ipToPoly_ne_zero13 rA2_0L13 6 (by decide))
  have hinf3 := hres3.2 (by rw [map_sub, degDiv_divHom, degDiv_fixA2]; decide)
    (by change ((-21 : ℤ) : k13) ≠ 0; rw [← map_intCast ψ13 (-21)]; exact (isUnit_O13_iff_ψ13_ne_zero ((-21 : ℤ) : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ (-21))))
  rcases redPt13_rat_cases P with h | h | h | ⟨a, b, hQ, h⟩
  · exact ⟨3, h3.1, h3.2, fixA2_le_A2 3 h3.2, h ▸ hinf3.1⟩
  · exact ⟨3, h3.1, h3.2, fixA2_le_A2 3 h3.2, h ▸ hinf3.2.1⟩
  · exact ⟨3, h3.1, h3.2, fixA2_le_A2 3 h3.2, h ▸ hinf3.2.2⟩
  · let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
    have hmap_ip : ∀ l : List ℤ, ipEval l (ι13 b) = ι13 (ipEval l b) := fun l => by
      induction l with | nil => simp [ipEval] | cons c cs ih => simp [ipEval, ih]
    rcases zmod13_avoid_certs.2.1 b with hb3 | hb0
    · exact ⟨3, h3.1, h3.2, fixA2_le_A2 3 h3.2, fun hm => hb3 (ι13.injective (by
        rw [← hmap_ip, hres3.1 _ _ hQ (h ▸ hm), map_zero]))⟩
    · exact ⟨0, h0.1, h0.2, fixA2_le_A2 0 h0.2, fun hm => hb0 (ι13.injective (by
        rw [← hmap_ip, hres0.1 _ _ hQ (h ▸ hm), map_zero]))⟩

lemma exists_good_Phi3_13 (P : QfPoint ℚ) :
    ∃ m : Fin 15, ∃ (_ : mapV 9 (Int.castRingHom k13) (Phi3_V m) ≠ 0)
      (hFQ : mapV 9 aZQ (Phi3_V m) ≠ 0),
      fixB1 ≤ divHom 9 (mapV 9 aZQ (Phi3_V m)) hFQ ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom 9 (mapV 9 aZQ (Phi3_V m)) hFQ - fixB1) := by
  have h14 := evalV_prim_13_of_eval_pt (Phi3_V 14) 1 0 1 (by
    rw [evalV_Phi3_eq_evalPhi3Pt _ _ _ (by unfold qfPoly; decide)]; decide)
  have hres14 := residual_avoid_13_of_q3Norm (Phi3_V 14) (phi3Q3_13 14) (toAffFunc_Phi3_13 14) h14.2
    fixB1_nonneg (fixB1_le_Phi3 14 h14.2) fix_relNorms_13.2.2.1 (ipToPoly_ne_zero13 fixB1L13 0 (by decide +kernel))
    norm_certs_13.2.2.2.2.1 (ipToPoly_ne_zero13 rHw3L13 20 (by decide))
  have hinf14 := hres14.2 (by rw [map_sub, degDiv_divHom, degDiv_fixB1]; decide)
    (by change ((12 : ℤ) : k13) ≠ 0; rw [← map_intCast ψ13 12]; exact (isUnit_O13_iff_ψ13_ne_zero (12 : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ 12)))
  refine ⟨14, h14.1, h14.2, fixB1_le_Phi3 14 h14.2, ?_⟩
  rcases redPt13_rat_cases P with h | h | h | ⟨a, b, hQ, h⟩
  · exact h ▸ hinf14.1
  · exact h ▸ hinf14.2.1
  · exact h ▸ hinf14.2.2
  · let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
    have hmap_ip : ∀ l : List ℤ, ipEval l (ι13 b) = ι13 (ipEval l b) := fun l => by
      induction l with | nil => simp [ipEval] | cons c cs ih => simp [ipEval, ih]
    exact fun hm => zmod13_avoid_certs.2.2.1 b (ι13.injective (by
      rw [← hmap_ip, hres14.1 _ _ hQ (h ▸ hm), map_zero]))

lemma exists_good_B2_13 (P : QfPoint ℚ) :
    ∃ k : Fin 5, ∃ (_ : mapV 5 (Int.castRingHom k13) (B2_V k) ≠ 0)
      (hFQ : mapV 5 aZQ (B2_V k) ≠ 0),
      fixB2 ≤ divHom 5 (mapV 5 aZQ (B2_V k)) hFQ ∧
      redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom 5 (mapV 5 aZQ (B2_V k)) hFQ - fixB2) := by
  have h4 := evalV_prim_13_of_eval_pt (B2_V 4) 0 1 0 (by rw [B2_V, t3VecZ, mapV_mkV5, evalV_mkV5]; decide)
  have h1 := evalV_prim_13_of_eval_pt (B2_V 1) 0 0 1 (by rw [B2_V, t3VecZ, mapV_mkV5, evalV_mkV5]; decide)
  have hres4 := residual_avoid_13_of_q3Norm (B2_V 4) (b2Q3_13 4) (toAffFunc_B2_13 4) h4.2
    fixB2_nonneg (fixB2_le_B2 4 h4.2) fix_relNorms_13.2.2.2 (ipToPoly_ne_zero13 d4BW3L 4 (by decide))
    norm_certs_13.2.2.2.2.2.2 (ipToPoly_ne_zero13 rB2_4L13 12 (by decide))
  have hres1 := residual_avoid_13_of_q3Norm (B2_V 1) (b2Q3_13 1) (toAffFunc_B2_13 1) h1.2
    fixB2_nonneg (fixB2_le_B2 1 h1.2) fix_relNorms_13.2.2.2 (ipToPoly_ne_zero13 d4BW3L 4 (by decide))
    norm_certs_13.2.2.2.2.2.1 (ipToPoly_ne_zero13 rB2_1L13 11 (by decide))
  have hinf4 := hres4.2 (by rw [map_sub, degDiv_divHom, degDiv_fixB2]; decide)
    (by change ((64 : ℤ) : k13) ≠ 0; rw [← map_intCast ψ13 64]; exact (isUnit_O13_iff_ψ13_ne_zero (64 : O13)).mp (isUnit_intCast_O13 (by decide : ¬ (13 : ℤ) ∣ 64)))
  rcases redPt13_rat_cases P with h | h | h | ⟨a, b, hQ, h⟩
  · exact ⟨4, h4.1, h4.2, fixB2_le_B2 4 h4.2, h ▸ hinf4.1⟩
  · exact ⟨4, h4.1, h4.2, fixB2_le_B2 4 h4.2, h ▸ hinf4.2.1⟩
  · exact ⟨4, h4.1, h4.2, fixB2_le_B2 4 h4.2, h ▸ hinf4.2.2⟩
  · let ι13 : ZMod 13 →+* k13 := ZMod.castHom (dvd_refl 13) k13
    have hmap_ip : ∀ l : List ℤ, ipEval l (ι13 b) = ι13 (ipEval l b) := fun l => by
      induction l with | nil => simp [ipEval] | cons c cs ih => simp [ipEval, ih]
    exact ⟨1, h1.1, h1.2, fixB2_le_B2 1 h1.2, fun hm => zmod13_avoid_certs.2.2.2 b (ι13.injective (by
      rw [← hmap_ip, hres1.1 _ _ hQ (h ▸ hm), map_zero]))⟩

end BdmtvSplitCartan13.Stage4
