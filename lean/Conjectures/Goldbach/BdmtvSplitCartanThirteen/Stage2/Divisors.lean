import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsGeom
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsRR
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.UnramifiedDescent
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.WeilReciprocity
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.CuspsPoly

-- SPDX-License-Identifier: Apache-2.0

/-!
# Divisors, `Pic0`, Weil Reciprocity, Base Change, and Good-Reduction Specialization on `Q_f`

This module is the unified entry point for Stage 2 divisor and Jacobian theory on `Q_f`:
- Re-exports `DivisorsCore` (`IsDedekindDomain (QfAffRing F)`, `Place`, `placeDeg`, `ordAt`,
  `Div`, `degDiv`, `Div0`, `divFunc`, `Prin`, `Pic0`), `DivisorsGeom` (`QfPoint`, `ptPlace`,
  `jEmb`, `H_Z`, `divHom`, `divHomRatio`, `rrSpace`, `homSpace`, `gcdDiv`, `kmFlip_pic0`,
  `kmAdd_pic0`), `DivisorsRR` (`exists_eff_deg3_rep`, `finrank_homSpace_eq`),
  `DivisorsRigidity` (`noncollinear_deg3_ne_zero`, `jEmb_injective`), and
  `WeilReciprocity` (`normRes`, `evalDiv`, `tameSym`, `weil_reciprocity_tame`,
  `weil_reciprocity`, `weil_reciprocity_pow7`).
- Adds:
  1. Rational-point evaluation formula `normRes_ptPlace_divHomRatio` and
     `evalDiv_divHomRatio_ptPlace` linking homogeneous ratios `toFuncField d A / toFuncField d B`
     directly to `evalV d A x y z / evalV d B x y z`.
  2. Unified PID base-change / good-reduction specialization homomorphisms
     `specDiv : Div K →+ Div k` and `specPic0 : Pic0 K →+ Pic0 k` for any PID `R` with fraction
     field `K` and any ring homomorphism `φ : R →+* k` into a field `k` with `(13 : K) ≠ 0` and
     `(13 : k) ≠ 0`, together with `specPt`, `specPic0_jEmb`, `specEff_divHom`, and functoriality.
  3. Concrete specializations:
     - Field base change `mapDiv`, `mapPic0`, `mapPt` along any `φ : F →+* L`.
     - Good-reduction specialization `redDiv_ZMod`, `redPic0_ZMod` (`ℚ → ZMod p`, `p ≠ 13`).
     - Good-reduction specialization `redDiv_OK13`, `redPic0_OK13` (`K13 → k` for any `φ : OK13 →+* k`
       with `(13 : k) ≠ 0`, including `OK13 ⧸ 𝔮` for any nonzero prime `𝔮` with `13 ∉ 𝔮`).
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: Evaluation of Homogeneous Ratios at Rational Points -/

private lemma evalV_homog (d : ℕ) {F : Type*} [Field F] (f : V d F) (t x y z : F) :
    evalV d f (t * x) (t * y) (t * z) = t ^ d * evalV d f x y z := by
  simp only [evalV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdeg := m.2.1
  calc f m * (t * x) ^ m.1.1 * (t * y) ^ m.1.2.1 * (t * z) ^ m.1.2.2
      = t ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by
          rw [pow_add, pow_add]; ring
    _ = t ^ d * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by rw [hdeg]

private lemma infEmb_toFuncField_lead_coeff (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (p : InfPlace) (a b : F)
    (hpab : (p = .P0 ∧ a = 1 ∧ b = 0) ∨ (p = .P1 ∧ a = 0 ∧ b = 1) ∨ (p = .P2 ∧ a = 1 ∧ b = 1)) :
    (infEmb F p (toFuncField d f)).coeff (-((d : ℤ) * H_Z F (Place.inf p))) = evalV d f a b 0 := by
  rw [infEmb_toFuncField, HahnSeries.coeff_sum, evalV]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  have hdeg := m.2.1
  rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [H_Z_apply_P0]
    by_cases hm0 : m.1.1 = d
    · have hb0 : m.1.2.1 = 0 := by omega
      have hc0 : m.1.2.2 = 0 := by omega
      have h1 := (infEmb_mon_order_P0 F m.1.1 m.1.2.1).2
      rw [hm0, hb0] at h1
      simp only [Nat.cast_zero, add_zero] at h1
      rw [hm0, hb0, hc0, show -((d : ℤ) * 2) = -(2 * (d : ℤ)) by ring, h1]
      simp
    · have hord := (infEmb_mon_order_P0 F m.1.1 m.1.2.1).1
      have hlt : -((d : ℤ) * 2) < -(2 * (m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
      have hbc : m.1.2.1 ≠ 0 ∨ m.1.2.2 ≠ 0 := by omega
      rcases hbc with h | h <;> simp [zero_pow, h]
  · rw [H_Z_apply_P1, mul_one]
    by_cases hmb : m.1.2.1 = d
    · have ha0 : m.1.1 = 0 := by omega
      have hc0 : m.1.2.2 = 0 := by omega
      rw [ha0, hmb, hc0, pow_zero, one_mul, laurentTInv_pow, HahnSeries.coeff_single_same]
      simp
    · have hne_a : infAlpha F .P1 ≠ 0 := by
        intro h; have := infAlpha_order_P1 F; rw [h, HahnSeries.order_zero] at this; omega
      have hne_t : laurentTInv F ≠ 0 := by
        intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by
          simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
      have hpow_ord : ∀ (s : LaurentSeries F) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
        intro s n hs; induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
      have hord : ((infAlpha F .P1) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1).order =
          (m.1.1 : ℤ) - (m.1.2.1 : ℤ) := by
        rw [HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t),
          hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, infAlpha_order_P1, laurentTInv,
          HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
        ring
      have hlt : -(d : ℤ) < (m.1.1 : ℤ) - (m.1.2.1 : ℤ) := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
      have hac : m.1.1 ≠ 0 ∨ m.1.2.2 ≠ 0 := by omega
      rcases hac with h | h <;> simp [zero_pow, h]
  · rw [H_Z_apply_P2, mul_one]
    by_cases hmc : m.1.2.2 = 0
    · have hprod : (infAlpha F .P2) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1 =
          HahnSeries.single (-(d : ℤ)) (1 : F) * (1 + psIntToLaurent F w2Z) ^ m.1.1 := by
        rw [infAlpha, mul_pow, mul_right_comm, ← pow_add, laurentTInv_pow]
        have hidx : -((m.1.1 + m.1.2.1 : ℕ) : ℤ) = -(d : ℤ) := by omega
        rw [hidx]
      have hc0 : ((1 + psIntToLaurent F w2Z) ^ m.1.1).coeff 0 = 1 := by
        have h1w : (1 + psIntToLaurent F w2Z) ^ m.1.1 =
            HahnSeries.ofPowerSeries ℤ F ((PowerSeries.map (Int.castRingHom F)) ((1 + w2Z) ^ m.1.1)) := by
          simp [psIntToLaurent]
        rw [h1w]
        change ((HahnSeries.ofPowerSeries ℤ F) _).coeff (0 : ℕ) = 1
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
          ← PowerSeries.coeff_zero_eq_constantCoeff, w2Z_coeff_zero, add_zero, one_pow, map_one]
      rw [hprod, HahnSeries.coeff_single_mul, sub_self, one_mul, hc0, hmc]
      simp
    · have hne_a : infAlpha F .P2 ≠ 0 := by
        intro h; have := infAlpha_order_P2 F; rw [h, HahnSeries.order_zero] at this; omega
      have hne_t : laurentTInv F ≠ 0 := by
        intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by
          simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
      have hpow_ord : ∀ (s : LaurentSeries F) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
        intro s n hs; induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
      have hord : ((infAlpha F .P2) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1).order =
          -((m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by
        rw [HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t),
          hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, infAlpha_order_P2, laurentTInv,
          HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
        ring
      have hlt : -(d : ℤ) < -((m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
      simp [zero_pow, hmc]

private lemma normRes_inf_divHomRatio {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (A B : V d F) (p : InfPlace) (a b : F)
    (hpab : (p = .P0 ∧ a = 1 ∧ b = 0) ∨ (p = .P1 ∧ a = 0 ∧ b = 1) ∨ (p = .P2 ∧ a = 1 ∧ b = 1))
    (hB_eval : evalV d B a b 0 ≠ 0) :
    normRes (Place.inf p) (toFuncField d A / toFuncField d B) =
      evalV d A a b 0 / evalV d B a b 0 := by
  have hB_ne : B ≠ 0 := fun h => hB_eval (by rw [h, evalV_zero])
  set m : ℤ := (d : ℤ) * H_Z F (Place.inf p)
  set sA : LaurentSeries F := infEmb F p (toFuncField d A)
  set sB : LaurentSeries F := infEmb F p (toFuncField d B)
  have hsB_ne : sB ≠ 0 := fun h =>
    (toFuncFieldUnit d B hB_ne).ne_zero (infEmb_injective F p (by rwa [map_zero]))
  have hsB_coeff : sB.coeff (-m) = evalV d B a b 0 :=
    infEmb_toFuncField_lead_coeff d B p a b hpab
  have hsA_coeff : sA.coeff (-m) = evalV d A a b 0 :=
    infEmb_toFuncField_lead_coeff d A p a b hpab
  have hsB_ord_ge : -m ≤ sB.order := by
    have := divHom_nonneg d B hB_ne (Place.inf p)
    simp only [Finsupp.zero_apply, divHom, Finsupp.add_apply, divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at this
    change -m ≤ ordAt (Place.inf p) (toFuncFieldUnit d B hB_ne); omega
  have hsB_ord : sB.order = -m := by
    apply le_antisymm _ hsB_ord_ge
    by_contra hlt
    exact hB_eval (hsB_coeff ▸ HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  by_cases hA_ne : A = 0
  · subst hA_ne
    simp [normRes, evalV_zero]
  · have hsA_ne : sA ≠ 0 := fun h =>
      (toFuncFieldUnit d A hA_ne).ne_zero (infEmb_injective F p (by rwa [map_zero]))
    have hsA_ord_ge : -m ≤ sA.order := by
      have := divHom_nonneg d A hA_ne (Place.inf p)
      simp only [Finsupp.zero_apply, divHom, Finsupp.add_apply, divFuncRaw_apply,
        Finsupp.smul_apply, nsmul_eq_mul] at this
      change -m ≤ ordAt (Place.inf p) (toFuncFieldUnit d A hA_ne); omega
    set q : LaurentSeries F := sA / sB
    have hq_ne : q ≠ 0 := div_ne_zero hsA_ne hsB_ne
    have hq_ord : 0 ≤ q.order := by
      have hmul : q * sB = sA := div_mul_cancel₀ sA hsB_ne
      have ho := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul hq_ne hsB_ne, hsB_ord] at ho
      omega
    set tB : LaurentSeries F := HahnSeries.single m (1 : F) * sB
    have htB_ne : tB ≠ 0 := by
      have h1_ne : HahnSeries.single m (1 : F) ≠ 0 := by
        intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg (fun s : LaurentSeries F => s.coeff m) h)
      exact mul_ne_zero h1_ne hsB_ne
    have htB_ord : 0 ≤ tB.order := by
      have h1_ne : HahnSeries.single m (1 : F) ≠ 0 := by
        intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg (fun s : LaurentSeries F => s.coeff m) h)
      rw [show tB = HahnSeries.single m (1 : F) * sB from rfl,
        HahnSeries.order_mul h1_ne hsB_ne,
        HahnSeries.order_single (a := m) (r := (1 : F)) (one_ne_zero : (1 : F) ≠ 0), hsB_ord]
      omega
    have hprod : q * tB = HahnSeries.single m (1 : F) * sA := by
      calc q * tB = HahnSeries.single m (1 : F) * (q * sB) := by dsimp only [tB]; ring
        _ = HahnSeries.single m (1 : F) * sA := by rw [div_mul_cancel₀ sA hsB_ne]
    have hc0 := congrArg (fun s : LaurentSeries F => s.coeff 0) hprod
    rw [laurent_coeff_zero_mul (laurent_coeff_lt_zero_of_order_nonneg hq_ne hq_ord)
      (laurent_coeff_lt_zero_of_order_nonneg htB_ne htB_ord)] at hc0
    have htB0 : tB.coeff 0 = evalV d B a b 0 := by
      simp only [tB, HahnSeries.coeff_single_mul, zero_sub, one_mul, hsB_coeff]
    have htA0 : (HahnSeries.single m (1 : F) * sA).coeff 0 = evalV d A a b 0 := by
      simp only [HahnSeries.coeff_single_mul, zero_sub, one_mul, hsA_coeff]
    rw [htB0, htA0] at hc0
    change (infEmb F p (toFuncField d A / toFuncField d B)).coeff 0 = _
    rw [map_div₀]
    exact eq_div_of_mul_eq hB_eval hc0

/-- **Evaluation of Homogeneous Ratios at Rational Points**:
For `P = mkPt x y z` on `Q_f(F)` and `A, B : V d F` with `evalV d B x y z ≠ 0`,
`normRes (ptPlace P) (toFuncField d A / toFuncField d B) = evalV d A x y z / evalV d B x y z`. -/
theorem normRes_ptPlace_divHomRatio {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (A B : V d F) {x y z : F} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0)
    (hB_eval : evalV d B x y z ≠ 0) :
    normRes (ptPlace (mkPt x y z hne hQ)) (toFuncField d A / toFuncField d B) =
      evalV d A x y z / evalV d B x y z := by
  by_cases hz : z = 0
  · subst hz
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl h
    rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩
    · have hpt : mkPt x y 0 hne hQ = P0_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hA_h : evalV d A x y 0 = t ^ d * evalV d A 1 0 0 := by
        calc evalV d A x y 0 = evalV d A (t * 1) (t * 0) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d A 1 0 0 := evalV_homog d A t 1 0 0
      have hB_h : evalV d B x y 0 = t ^ d * evalV d B 1 0 0 := by
        calc evalV d B x y 0 = evalV d B (t * 1) (t * 0) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d B 1 0 0 := evalV_homog d B t 1 0 0
      have hB1 : evalV d B 1 0 0 ≠ 0 := fun h => hB_eval (by rw [hB_h, h, mul_zero])
      rw [hpt, ptPlace_P0, normRes_inf_divHomRatio A B .P0 1 0 (Or.inl ⟨rfl, rfl, rfl⟩) hB1,
        hA_h, hB_h, mul_div_mul_left _ _ (pow_ne_zero d ht)]
    · have hpt : mkPt x y 0 hne hQ = P1_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hA_h : evalV d A x y 0 = t ^ d * evalV d A 0 1 0 := by
        calc evalV d A x y 0 = evalV d A (t * 0) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d A 0 1 0 := evalV_homog d A t 0 1 0
      have hB_h : evalV d B x y 0 = t ^ d * evalV d B 0 1 0 := by
        calc evalV d B x y 0 = evalV d B (t * 0) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d B 0 1 0 := evalV_homog d B t 0 1 0
      have hB1 : evalV d B 0 1 0 ≠ 0 := fun h => hB_eval (by rw [hB_h, h, mul_zero])
      rw [hpt, ptPlace_P1, normRes_inf_divHomRatio A B .P1 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hB1,
        hA_h, hB_h, mul_div_mul_left _ _ (pow_ne_zero d ht)]
    · have hpt : mkPt x y 0 hne hQ = P2_pt F := mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      have hA_h : evalV d A x y 0 = t ^ d * evalV d A 1 1 0 := by
        calc evalV d A x y 0 = evalV d A (t * 1) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d A 1 1 0 := evalV_homog d A t 1 1 0
      have hB_h : evalV d B x y 0 = t ^ d * evalV d B 1 1 0 := by
        calc evalV d B x y 0 = evalV d B (t * 1) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d B 1 1 0 := evalV_homog d B t 1 1 0
      have hB1 : evalV d B 1 1 0 ≠ 0 := fun h => hB_eval (by rw [hB_h, h, mul_zero])
      rw [hpt, ptPlace_P2, normRes_inf_divHomRatio A B .P2 1 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hB1,
        hA_h, hB_h, mul_div_mul_left _ _ (pow_ne_zero d ht)]
  · let a := z⁻¹ * x
    let b := z⁻¹ * y
    have hQ1 : qfPoly a b 1 = 0 := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hpt : mkPt x y z hne hQ = mkAffPt a b hQ1 :=
      mkPt_eq_iff.mpr ⟨z, hz, (mul_inv_cancel_left₀ hz x).symm, (mul_inv_cancel_left₀ hz y).symm, by ring⟩
    have hA_h : evalV d A x y z = z ^ d * evalV d A a b 1 := by
      calc evalV d A x y z = evalV d A (z * a) (z * b) (z * 1) := by
            rw [mul_inv_cancel_left₀ hz, mul_inv_cancel_left₀ hz, mul_one]
        _ = z ^ d * evalV d A a b 1 := evalV_homog d A z a b 1
    have hB_h : evalV d B x y z = z ^ d * evalV d B a b 1 := by
      calc evalV d B x y z = evalV d B (z * a) (z * b) (z * 1) := by
            rw [mul_inv_cancel_left₀ hz, mul_inv_cancel_left₀ hz, mul_one]
        _ = z ^ d * evalV d B a b 1 := evalV_homog d B z a b 1
    have hB1 : evalV d B a b 1 ≠ 0 := fun h => hB_eval (by rw [hB_h, h, mul_zero])
    let w := affPtSpectrum a b hQ1
    have hB_notMem : toAffFunc d B ∉ w.asIdeal := by
      change evAffPt a b hQ1 (toAffFunc d B) ≠ 0
      rwa [evAffPt_toAffFunc d B a b hQ1]
    have hB_ff_ne : toFuncField d B ≠ 0 := by
      intro h0
      have hB0 : B = 0 := toFuncField_injective d (by rwa [map_zero])
      exact hB1 (by rw [hB0, evalV_zero])
    have hmul : algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d B) *
        (toFuncField d A / toFuncField d B) =
        algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d A) :=
      mul_div_cancel₀ _ hB_ff_ne
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hres := resAtFin_eq_of_mul w hB_notMem hmul
    let e : (QfAffRing F ⧸ w.asIdeal) ≃ₐ[F] F :=
      Ideal.quotientKerAlgEquivOfSurjective (evAffPt_surjective a b hQ1)
    have hnorm_e : ∀ u : QfAffRing F ⧸ w.asIdeal, Algebra.norm F u = e u := fun u => by
      rw [← norm_algEquiv e, Algebra.norm_self]; rfl
    have he_mk : ∀ r : QfAffRing F, e (Ideal.Quotient.mk w.asIdeal r) = evAffPt a b hQ1 r := fun r => rfl
    rw [hpt, ptPlace_mkAffPt]
    change Algebra.norm F (resAtFin w (toFuncField d A / toFuncField d B)) = _
    rw [hres, hnorm_e, map_mul, map_inv₀, he_mk, he_mk,
      evAffPt_toAffFunc d A a b hQ1, evAffPt_toAffFunc d B a b hQ1,
      hA_h, hB_h, mul_div_mul_left _ _ (pow_ne_zero d hz), div_eq_mul_inv]

/-- Convenience corollary for `evalDiv` of a homogeneous ratio on `ptPlace P - ptPlace Q`. -/
theorem evalDiv_divHomRatio_ptPlace {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A B : V d F} {x1 y1 z1 x2 y2 z2 : F}
    {hne1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0} {hQ1 : qfPoly x1 y1 z1 = 0}
    {hne2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0} {hQ2 : qfPoly x2 y2 z2 = 0}
    (hA1 : evalV d A x1 y1 z1 ≠ 0) (hB1 : evalV d B x1 y1 z1 ≠ 0)
    (hA2 : evalV d A x2 y2 z2 ≠ 0) (hB2 : evalV d B x2 y2 z2 ≠ 0) :
    let hA : A ≠ 0 := fun h => hA1 (by rw [h, evalV_zero])
    let hB : B ≠ 0 := fun h => hB1 (by rw [h, evalV_zero])
    evalDiv (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB)
        (Finsupp.single (ptPlace (mkPt x1 y1 z1 hne1 hQ1)) 1 -
         Finsupp.single (ptPlace (mkPt x2 y2 z2 hne2 hQ2)) 1) =
      (evalV d A x1 y1 z1 / evalV d B x1 y1 z1) / (evalV d A x2 y2 z2 / evalV d B x2 y2 z2) := by
  intro hA hB
  set u := toFuncFieldUnit d A hA / toFuncFieldUnit d B hB
  set P1 := ptPlace (mkPt x1 y1 z1 hne1 hQ1)
  set P2 := ptPlace (mkPt x2 y2 z2 hne2 hQ2)
  have h1 : normRes P1 u.val = evalV d A x1 y1 z1 / evalV d B x1 y1 z1 :=
    normRes_ptPlace_divHomRatio A B hne1 hQ1 hB1
  have h2 : normRes P2 u.val = evalV d A x2 y2 z2 / evalV d B x2 y2 z2 :=
    normRes_ptPlace_divHomRatio A B hne2 hQ2 hB2
  have hord1 : ordAt P1 u = 0 := by
    have hA0 : divHom d A hA P1 = 0 := by
      have hge : (0 : ℤ) ≤ divHom d A hA P1 := divHom_nonneg d A hA P1
      have hnot : ¬ (0 < divHom d A hA P1) := (divHom_ptPlace_pos_iff d A hA x1 y1 z1 hne1 hQ1).not.mpr hA1
      omega
    have hB0 : divHom d B hB P1 = 0 := by
      have hge : (0 : ℤ) ≤ divHom d B hB P1 := divHom_nonneg d B hB P1
      have hnot : ¬ (0 < divHom d B hB P1) := (divHom_ptPlace_pos_iff d B hB x1 y1 z1 hne1 hQ1).not.mpr hB1
      omega
    have : divFuncRaw u P1 = divHom d A hA P1 - divHom d B hB P1 := by
      rw [divHom, divHom, Finsupp.add_apply, Finsupp.add_apply, divFuncRaw_apply,
        divFuncRaw_apply, divFuncRaw_apply, ordAt_div]; ring
    rw [divFuncRaw_apply] at this; omega
  have hord2 : ordAt P2 u = 0 := by
    have hA0 : divHom d A hA P2 = 0 := by
      have hge : (0 : ℤ) ≤ divHom d A hA P2 := divHom_nonneg d A hA P2
      have hnot : ¬ (0 < divHom d A hA P2) := (divHom_ptPlace_pos_iff d A hA x2 y2 z2 hne2 hQ2).not.mpr hA2
      omega
    have hB0 : divHom d B hB P2 = 0 := by
      have hge : (0 : ℤ) ≤ divHom d B hB P2 := divHom_nonneg d B hB P2
      have hnot : ¬ (0 < divHom d B hB P2) := (divHom_ptPlace_pos_iff d B hB x2 y2 z2 hne2 hQ2).not.mpr hB2
      omega
    have : divFuncRaw u P2 = divHom d A hA P2 - divHom d B hB P2 := by
      rw [divHom, divHom, Finsupp.add_apply, Finsupp.add_apply, divFuncRaw_apply,
        divFuncRaw_apply, divFuncRaw_apply, ordAt_div]; ring
    rw [divFuncRaw_apply] at this; omega
  by_cases hP : P1 = P2
  · rw [hP, sub_self, evalDiv_zero]
    have heq : evalV d A x1 y1 z1 / evalV d B x1 y1 z1 = evalV d A x2 y2 z2 / evalV d B x2 y2 z2 := by
      rw [← h1, hP, h2]
    rw [heq, div_self (div_ne_zero hA2 hB2)]
  · change (Finsupp.single P1 (1 : ℤ) - Finsupp.single P2 1).prod (fun v m => (normRes v u.val) ^ m) = _
    dsimp only [Finsupp.prod]
    have hsupp : (Finsupp.single P1 (1 : ℤ) - Finsupp.single P2 1).support = {P1, P2} := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hv1 : P1 = v <;> by_cases hv2 : P2 = v
      · exact absurd (hv1.trans hv2.symm) hP
      · subst hv1; simp [hv2]
      · subst hv2; simp [hv1]
      · simp [hv1, hv2, Ne.symm hv1, Ne.symm hv2]
    rw [hsupp, Finset.prod_pair hP]
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Ne.symm hP), Finsupp.single_eq_of_ne hP,
      sub_zero, zero_sub, zpow_one, zpow_neg_one, h1, h2, div_eq_mul_inv]

/-! ## Section 2: Unified PID Base-Change & Good-Reduction Specialization -/

section PIDSpec

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
variable {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]

/-- Saturated `R`-lattice of a `K`-subspace `S ≤ V d K` inside `V d R`. -/
def satLattice (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
    (d : ℕ) (S : Submodule K (V d K)) : Submodule R (V d R) :=
  { carrier := { v : V d R | mapV d (algebraMap R K) v ∈ S }
    zero_mem' := by change mapV d (algebraMap R K) 0 ∈ S; rw [mapV_zero]; exact S.zero_mem
    smul_mem' := fun r {v} hv => by
      change mapV d (algebraMap R K) (r • v) ∈ S; rw [mapV_smul]; exact S.smul_mem _ hv, add_mem' := fun {u v} hu hv => by
      change mapV d (algebraMap R K) (u + v) ∈ S; rw [mapV_add]; exact S.add_mem hu hv }

/-- Specialized `k`-subspace of `V d k` along any ring homomorphism `φ : R →+* k`. -/
noncomputable def specSubspace (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
    {k : Type*} [Field k] (φ : R →+* k) (d : ℕ) (S : Submodule K (V d K)) :
    Submodule k (V d k) :=
  Submodule.span k (mapV d φ '' (satLattice R d S : Set (V d R)))

private lemma exists_nonzero_of_finrank_pos {F W_amb : Type*} [Field F] [AddCommGroup W_amb]
    [Module F W_amb] {W : Submodule F W_amb} (h : 0 < Module.finrank F W) :
    ∃ v ∈ W, v ≠ 0 := by
  have hne : W ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at h; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma linearIndependent_mapV_of_left_inv {R F' : Type*} [CommRing R] [Field F']
    {I1 I2 : Type*} [Fintype I1] [Fintype I2] [DecidableEq I1] [DecidableEq I2]
    {d : ℕ} (ψ : R →+* F') (B : I1 ⊕ I2 → V d R)
    (M : Matrix (ReducedMon d) (I1 ⊕ I2) R) (hM : ∀ m s, M m s = B s m)
    (N : Matrix (I1 ⊕ I2) (ReducedMon d) R)
    (hNM : N * M = 1) :
    LinearIndependent F' (fun i : I1 => mapV d ψ (B (Sum.inl i))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  have h0 : ∑ s : I1 ⊕ I2, (Sum.elim g (fun _ => (0 : F')) s) • mapV d ψ (B s) = 0 := by
    simpa [Fintype.sum_sum_type] using hg
  have hNMψ : N.map ψ * M.map ψ = 1 := by
    ext s1 s2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, ← map_mul, ← map_sum]
    have h1 := congrFun (congrFun hNM s1) s2
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [h1]
    split_ifs <;> simp
  have h1 := congrArg (fun A : Matrix (I1 ⊕ I2) (I1 ⊕ I2) F' =>
    ∑ s : I1 ⊕ I2, A (Sum.inl i0) s * Sum.elim g (fun _ => 0) s) hNMψ
  have hlhs : ∑ s : I1 ⊕ I2, (N.map ψ * M.map ψ) (Sum.inl i0) s * Sum.elim g (fun _ => 0) s = 0 := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm := congrFun h0 m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapV, Pi.zero_apply] at hm
    calc ∑ s : I1 ⊕ I2, ψ (N (Sum.inl i0) m) * ψ (M m s) * Sum.elim g (fun _ => 0) s
        = ψ (N (Sum.inl i0) m) * ∑ s : I1 ⊕ I2, Sum.elim g (fun _ => 0) s * ψ (B s m) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [hM m s]; ring
      _ = ψ (N (Sum.inl i0) m) * 0 := by rw [hm]
      _ = 0 := mul_zero _
  rw [hlhs] at h1
  simpa [Matrix.one_apply] using h1.symm

omit [IsPrincipalIdealRing R] [Fact ((13 : K) ≠ 0)] in
/-- Any vector `w : V d K` can be cleared of denominators into `V d R`. -/
private lemma exists_denom_clear_V (d : ℕ) (w : V d K) :
    ∃ (t : R) (v : V d R), t ≠ 0 ∧ (algebraMap R K t) • w = mapV d (algebraMap R K) v := by
  classical
  have hex : ∀ m : ReducedMon d, ∃ (n : R) (den : R), den ≠ 0 ∧
      algebraMap R K den * w m = algebraMap R K n := fun m => by
    obtain ⟨n, den, hden, hdiv⟩ := IsFractionRing.div_surjective R (w m)
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    have hdenK : algebraMap R K den ≠ 0 := fun h =>
      hden0 (IsFractionRing.injective R K (by rw [h, map_zero]))
    refine ⟨n, den, hden0, ?_⟩
    rw [← hdiv, mul_div_cancel₀ _ hdenK]
  let nF : ReducedMon d → R := fun m => Classical.choose (hex m)
  let dF : ReducedMon d → R := fun m => Classical.choose (Classical.choose_spec (hex m))
  have hdF_ne : ∀ m, dF m ≠ 0 := fun m => (Classical.choose_spec (Classical.choose_spec (hex m))).1
  have hmul : ∀ m, algebraMap R K (dF m) * w m = algebraMap R K (nF m) := fun m =>
    (Classical.choose_spec (Classical.choose_spec (hex m))).2
  let t : R := ∏ m : ReducedMon d, dF m
  have ht_ne : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hdF_ne m
  let v : V d R := fun m => (∏ m' ∈ Finset.univ.erase m, dF m') * nF m
  refine ⟨t, v, ht_ne, ?_⟩
  ext m
  simp only [Pi.smul_apply, smul_eq_mul, mapV, v, t, map_mul]
  rw [← Finset.mul_prod_erase Finset.univ dF (Finset.mem_univ m), map_mul, mul_comm (algebraMap R K (dF m)),
    mul_assoc, hmul m]

omit [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
/-- Over a PID `R`, any nonzero `w : V d K` can be scaled to a primitive vector `v ∈ V d R`
whose reduction `mapV d φ v` is nonzero for EVERY ring homomorphism `φ : R →+* k`. -/
theorem exists_primitive_rep_V (d : ℕ) (φ : R →+* k) {w : V d K} (hw : w ≠ 0) :
    ∃ (c : K) (v : V d R), c ≠ 0 ∧ c • w = mapV d (algebraMap R K) v ∧ mapV d φ v ≠ 0 := by
  obtain ⟨t, v0, ht, hv0⟩ := exists_denom_clear_V (R := R) d w
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    rw [h0, mapV_zero] at hv0
    have htK : algebraMap R K t ≠ 0 := fun h => ht (IsFractionRing.injective R K (by rw [h, map_zero]))
    exact hw ((smul_eq_zero.mp hv0).resolve_left htK)
  let I : Ideal R := Ideal.span (Set.range v0)
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply hv0_ne; ext m
    have hmem : v0 m ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span ⟨m, rfl⟩
    exact hmem
  let g : R := Submodule.IsPrincipal.generator I
  have hI_eq : Ideal.span ({g} : Set R) = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg_ne : g ≠ 0 := by
    intro h0; apply hI_ne; rw [← hI_eq, h0, Ideal.span_singleton_zero]
  have hdvd : ∀ m : ReducedMon d, g ∣ v0 m := fun m => by
    have hmem : v0 m ∈ Ideal.span ({g} : Set R) := hI_eq.symm ▸ Ideal.subset_span ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mp hmem
  let v : V d R := fun m => Classical.choose (hdvd m)
  have hv_eq : ∀ m, v0 m = g * v m := fun m => Classical.choose_spec (hdvd m)
  have h1_mem : (1 : R) ∈ Ideal.span (Set.range v) := by
    have hg_mem' : g ∈ I := hI_eq ▸ Ideal.subset_span (Set.mem_singleton g)
    have hle : I ≤ Submodule.map (LinearMap.mulLeft R g) (Ideal.span (Set.range v)) := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨v m, Ideal.subset_span ⟨m, rfl⟩, (hv_eq m).symm⟩
    rcases hle hg_mem' with ⟨u, hu_mem, hgu⟩
    have hu1 : u = 1 := mul_left_cancel₀ hg_ne (hgu.trans (mul_one g).symm)
    rwa [← hu1]
  have hv_red_ne : mapV d φ v ≠ 0 := by
    intro h0
    have hker : Ideal.span (Set.range v) ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact congrFun h0 m
    have h10 : φ 1 = 0 := hker h1_mem
    rw [map_one] at h10
    exact one_ne_zero h10
  have hgK : algebraMap R K g ≠ 0 := fun h => hg_ne (IsFractionRing.injective R K (by rw [h, map_zero]))
  have htK : algebraMap R K t ≠ 0 := fun h => ht (IsFractionRing.injective R K (by rw [h, map_zero]))
  refine ⟨(algebraMap R K g)⁻¹ * algebraMap R K t, v, mul_ne_zero (inv_ne_zero hgK) htK, ?_, hv_red_ne⟩
  rw [mul_smul, hv0]
  ext m
  simp only [Pi.smul_apply, smul_eq_mul, mapV, hv_eq m, map_mul, inv_mul_cancel_left₀ hgK]

omit [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
/-- **Dimension Preservation of `specSubspace`**:
For ANY PID `R` with fraction field `K`, any ring hom `φ : R →+* k` into a field `k`, and any
subspace `S ≤ V d K`, `Module.finrank k (specSubspace R φ d S) = Module.finrank K S`. -/
theorem finrank_specSubspace (φ : R →+* k) (d : ℕ) (S : Submodule K (V d K)) :
    Module.finrank k (specSubspace R φ d S) = Module.finrank K S := by
  classical
  let L := satLattice R d S
  let Q := V d R ⧸ L
  -- `L` and `Q` are both finite and torsion-free over the PID `R`, hence free!
  have : Module.Finite R (V d R) := Module.Finite.pi
  have : IsNoetherian R (V d R) := isNoetherian_of_isNoetherianRing_of_finite R (V d R)
  have : Module.Finite R L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.of_smul_eq_zero fun {r} {x} hrx => by
    have hval : r • x.1 = 0 := congrArg Subtype.val hrx
    rcases smul_eq_zero.mp hval with hr | hx
    · exact Or.inl hr
    · exact Or.inr (Subtype.ext hx)
  have : Module.Free R L := Module.free_of_finite_type_torsion_free'
  have : Module.Finite R Q := Module.Finite.of_surjective L.mkQ L.mkQ_surjective
  have : Module.IsTorsionFree R Q := Module.IsTorsionFree.of_smul_eq_zero fun {r} {q} hrq => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrq
        rw [Submodule.Quotient.mk_eq_zero]
        have hrK : algebraMap R K r ≠ 0 := fun h => hr (IsFractionRing.injective R K (by rw [h, map_zero]))
        have hmem : algebraMap R K r • mapV d (algebraMap R K) v ∈ S := by
          simpa [L, satLattice, mapV_smul] using hrq
        have hmem' := S.smul_mem (algebraMap R K r)⁻¹ hmem
        rwa [inv_smul_smul₀ hrK] at hmem'
  have : Module.Free R Q := Module.free_of_finite_type_torsion_free'
  let I1 := Module.Free.ChooseBasisIndex R L
  let I2 := Module.Free.ChooseBasisIndex R Q
  let b1 : Module.Basis I1 R L := Module.Free.chooseBasis R L
  let b2 : Module.Basis I2 R Q := Module.Free.chooseBasis R Q
  -- Lift `b2` to `c : I2 → V d R` and combine `(b1, c)` into an `R`-basis `B` of `V d R`!
  let c : I2 → V d R := fun j => Classical.choose (L.mkQ_surjective (b2 j))
  have hc : ∀ j, L.mkQ (c j) = b2 j := fun j => Classical.choose_spec (L.mkQ_surjective (b2 j))
  let fam : I1 ⊕ I2 → V d R := Sum.elim (fun i => (b1 i).1) c
  have hli : LinearIndependent R fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (∑ i : I1, g (Sum.inl i) • (b1 i).1) + (∑ j : I2, g (Sum.inr j) • c j) = 0 := by
      simpa [fam, Fintype.sum_sum_type] using hg
    have hq0 : ∑ j : I2, g (Sum.inr j) • b2 j = 0 := by
      have h1 := congrArg L.mkQ hsum
      rw [map_zero, map_add, map_sum, map_sum] at h1
      have hL0 : ∑ i : I1, L.mkQ (g (Sum.inl i) • (b1 i).1) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [map_smul, L.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr (b1 i).2, smul_zero]
      rw [hL0, zero_add] at h1
      simpa [map_smul, hc] using h1
    have hg2 : ∀ j : I2, g (Sum.inr j) = 0 := fun j =>
      (Fintype.linearIndependent_iff.mp b2.linearIndependent) (fun j => g (Sum.inr j)) hq0 j
    have hsum1 : ∑ i : I1, g (Sum.inl i) • b1 i = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      have h20 : ∑ j : I2, g (Sum.inr j) • c j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hg2 j, zero_smul]
      rwa [h20, add_zero] at hsum
    have hg1 : ∀ i : I1, g (Sum.inl i) = 0 := fun i =>
      (Fintype.linearIndependent_iff.mp b1.linearIndependent) (fun i => g (Sum.inl i)) hsum1 i
    rintro (i | j)
    · exact hg1 i
    · exact hg2 j
  have hspan : ⊤ ≤ Submodule.span R (Set.range fam) := by
    intro v _
    let w := ∑ j : I2, (b2.repr (L.mkQ v) j) • c j
    have hdiff_mem : v - w ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero L]
      change L.mkQ (v - w) = 0
      rw [map_sub, sub_eq_zero]
      conv_lhs => rw [← b2.sum_repr (L.mkQ v)]
      simp [w, map_sum, map_smul, hc]
    have hv_eq : v = (∑ i : I1, (b1.repr ⟨v - w, hdiff_mem⟩ i) • (b1 i).1) + w := by
      have h1 : (⟨v - w, hdiff_mem⟩ : L) = ∑ i : I1, (b1.repr ⟨v - w, hdiff_mem⟩ i) • b1 i :=
        (b1.sum_repr ⟨v - w, hdiff_mem⟩).symm
      have h1' := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h1'
      change v - w = ∑ i : I1, (b1.repr ⟨v - w, hdiff_mem⟩ i) • (b1 i).1 at h1'
      rw [← h1']; abel
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let B : Module.Basis (I1 ⊕ I2) R (V d R) := Module.Basis.mk hli hspan
  -- Transition matrices `M`, `N` between `B` and the standard basis of `V d R` satisfy `N * M = 1`!
  let M : Matrix (ReducedMon d) (I1 ⊕ I2) R := Matrix.of fun m s => B s m
  let N : Matrix (I1 ⊕ I2) (ReducedMon d) R := Matrix.of fun s m => B.repr (Pi.single m 1) s
  have hNM : N * M = 1 := by
    ext s1 s2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdec : B s2 = ∑ m : ReducedMon d, (B s2 m) • (Pi.single m (1 : R) : V d R) := by
      ext m'
      simp [Finset.sum_apply, Pi.single_apply]
    have hr := congrArg (fun x => B.repr x s1) hdec
    rw [B.repr_self, Finsupp.single_apply, map_sum, Finset.sum_apply'] at hr
    have hr' : (∑ m : ReducedMon d, B.repr (Pi.single m (1 : R)) s1 * B s2 m) =
        if s2 = s1 then 1 else 0 := by
      rw [hr]
      refine Finset.sum_congr rfl fun m _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    change (∑ m : ReducedMon d, B.repr (Pi.single m (1 : R)) s1 * B s2 m) = if s1 = s2 then 1 else 0
    rw [hr']
    by_cases h : s1 = s2
    · subst h; simp
    · simp [h, Ne.symm h]
  have hB_inl : ∀ i : I1, B (Sum.inl i) = (b1 i).1 := fun i => by simp [B, fam]
  -- 1. Show `fun i => mapV d φ (b1 i).1` is a `k`-basis of `specSubspace R φ d S`!
  have hsp_k : specSubspace R φ d S = Submodule.span k (Set.range fun i : I1 => mapV d φ (b1 i).1) := by
    apply le_antisymm
    · rw [specSubspace, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      have hv_eq : (⟨v, hv⟩ : L) = ∑ i : I1, (b1.repr ⟨v, hv⟩ i) • b1 i := (b1.sum_repr ⟨v, hv⟩).symm
      have hv_val : v = ∑ i : I1, (b1.repr ⟨v, hv⟩ i) • (b1 i).1 := by
        have h1' := congrArg Subtype.val hv_eq
        rw [Submodule.coe_sum] at h1'
        exact h1'
      rw [hv_val]
      have hmap_sum : ∀ (T : Finset I1) (f : I1 → V d R),
          mapV d φ (∑ i ∈ T, f i) = ∑ i ∈ T, mapV d φ (f i) := fun T f => by
        induction T using Finset.induction_on with
        | empty => simp [mapV_zero]
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapV_add, ih]
      rw [hmap_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [mapV_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b1 i).1, (b1 i).2, rfl⟩
  have hli_k : LinearIndependent k (fun i : I1 => mapV d φ (b1 i).1) := by
    simpa only [hB_inl] using linearIndependent_mapV_of_left_inv φ B M (fun _ _ => rfl) N hNM
  have hfin_k : Module.finrank k (specSubspace R φ d S) = Fintype.card I1 := by
    rw [hsp_k, finrank_span_eq_card hli_k]
  -- 2. Show `fun i => mapV d (algebraMap R K) (b1 i).1` is a `K`-basis of `S`!
  have hsp_K : S = Submodule.span K (Set.range fun i : I1 => mapV d (algebraMap R K) (b1 i).1) := by
    apply le_antisymm
    · intro w hw
      obtain ⟨t, v, ht, htv⟩ := exists_denom_clear_V (R := R) d w
      have hv_mem : v ∈ L := by
        change mapV d (algebraMap R K) v ∈ S
        rw [← htv]; exact S.smul_mem _ hw
      have hv_eq : (⟨v, hv_mem⟩ : L) = ∑ i : I1, (b1.repr ⟨v, hv_mem⟩ i) • b1 i :=
        (b1.sum_repr ⟨v, hv_mem⟩).symm
      have hv_val : v = ∑ i : I1, (b1.repr ⟨v, hv_mem⟩ i) • (b1 i).1 := by
        have h1' := congrArg Subtype.val hv_eq
        rw [Submodule.coe_sum] at h1'
        exact h1'
      have htK : algebraMap R K t ≠ 0 := fun h => ht (IsFractionRing.injective R K (by rw [h, map_zero]))
      have hw_eq : w = (algebraMap R K t)⁻¹ • mapV d (algebraMap R K) v := by
        rw [← htv, inv_smul_smul₀ htK]
      rw [hw_eq, hv_val]
      have hmap_sum : ∀ (T : Finset I1) (f : I1 → V d R),
          mapV d (algebraMap R K) (∑ i ∈ T, f i) = ∑ i ∈ T, mapV d (algebraMap R K) (f i) := fun T f => by
        induction T using Finset.induction_on with
        | empty => simp [mapV_zero]
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapV_add, ih]
      rw [hmap_sum]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => by
        rw [mapV_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b1 i).2
  have hli_K : LinearIndependent K (fun i : I1 => mapV d (algebraMap R K) (b1 i).1) := by
    simpa only [hB_inl] using linearIndependent_mapV_of_left_inv (algebraMap R K) B M (fun _ _ => rfl) N hNM
  have hfin_K : Module.finrank K S = Fintype.card I1 := by
    rw [hsp_K, finrank_span_eq_card hli_K]
  rw [hfin_k, hfin_K]

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
theorem specSubspace_mono (φ : R →+* k) (d : ℕ) {S1 S2 : Submodule K (V d K)} (h : S1 ≤ S2) :
    specSubspace R φ d S1 ≤ specSubspace R φ d S2 :=
  Submodule.span_mono (Set.image_mono fun _ hv => h hv)

omit [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
theorem specSubspace_top (φ : R →+* k) (d : ℕ) :
    specSubspace R φ d (⊤ : Submodule K (V d K)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_specSubspace (R := R) φ d ⊤, finrank_top, Module.finrank_pi, Module.finrank_pi]

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
theorem specSubspace_mulSubspace (φ : R →+* k) (d1 d2 : ℕ)
    (S1 : Submodule K (V d1 K)) (S2 : Submodule K (V d2 K)) :
    mulSubspace d1 d2 (specSubspace R φ d1 S1) (specSubspace R φ d2 S2) ≤
      specSubspace R φ (d1 + d2) (mulSubspace d1 d2 S1 S2) := by
  rw [mulSubspace_le_iff]
  intro u hu v hv
  refine Submodule.span_induction
    (p := fun u _ => mulV d1 d2 u v ∈ specSubspace R φ (d1 + d2) (mulSubspace d1 d2 S1 S2))
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨u0, hu0, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => mulV d1 d2 (mapV d1 φ u0) v ∈ specSubspace R φ (d1 + d2) (mulSubspace d1 d2 S1 S2))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨v0, hv0, rfl⟩
      rw [← mapV_mulV d1 d2 φ u0 v0]
      refine Submodule.subset_span ⟨mulV d1 d2 u0 v0, ?_, rfl⟩
      change mapV (d1 + d2) (algebraMap R K) (mulV d1 d2 u0 v0) ∈ mulSubspace d1 d2 S1 S2
      rw [mapV_mulV d1 d2 (algebraMap R K) u0 v0]
      exact mulV_mem_mulSubspace hu0 hv0
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

omit [Fact ((13 : k) ≠ 0)] in
/-- Helper: `specSubspace R φ d (homSpace d E)` is nonzero for `d ≥ deg E + 3`. -/
private lemma specSubspace_homSpace_ne_bot (φ : R →+* k) {E : Div K} (hE : 0 ≤ E)
    {d : ℕ} (hd : (degDiv E).toNat + 3 ≤ d) :
    specSubspace R φ d (homSpace d E) ≠ ⊥ := by
  intro hbot
  have h0 : Module.finrank k (specSubspace R φ d (homSpace d E)) = 0 := by
    rw [hbot, finrank_bot]
  rw [finrank_specSubspace (R := R) φ d (homSpace d E),
    finrank_homSpace_eq d hE (by omega)] at h0
  omega

/-- Auxiliary degree-`d` specialization of an effective divisor `E : Div K`. -/
private noncomputable def specEffAt (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)] (φ : R →+* k)
    (d : ℕ) {E : Div K} (hE : 0 ≤ E) (hd : (degDiv E).toNat + 3 ≤ d) : Div k :=
  gcdDiv d (specSubspace R φ d (homSpace d E)) (specSubspace_homSpace_ne_bot (R := R) φ hE hd)

private lemma specEffAt_nonneg (φ : R →+* k) (d : ℕ) {E : Div K} (hE : 0 ≤ E)
    (hd : (degDiv E).toNat + 3 ≤ d) : 0 ≤ specEffAt R φ d hE hd :=
  gcdDiv_nonneg d _ _

private lemma degDiv_specEffAt_le (φ : R →+* k) (d : ℕ) {E : Div K} (hE : 0 ≤ E)
    (hd : (degDiv E).toNat + 3 ≤ d) :
    degDiv (specEffAt R φ d hE hd) ≤ degDiv E := by
  set G := specEffAt R φ d hE hd
  have hG_nn : 0 ≤ G := specEffAt_nonneg (R := R) φ d hE hd
  have hE_nn := degDiv_nonneg_of_nonneg hE
  have hG_deg_nn := degDiv_nonneg_of_nonneg hG_nn
  have hle_sub : specSubspace R φ d (homSpace d E) ≤ homSpace d G :=
    (le_gcdDiv_iff d _).mp le_rfl
  have hdim_le : 4 * d - 2 - (degDiv E).toNat ≤ Module.finrank k (homSpace d G) := by
    rw [← finrank_homSpace_eq d hE (by omega), ← finrank_specSubspace (R := R) φ d (homSpace d E)]
    exact Submodule.finrank_mono hle_sub
  by_contra hgt
  push Not at hgt
  by_cases hsmall : (degDiv G).toNat ≤ (degDiv E).toNat + 3
  · have hdimG := finrank_homSpace_eq d hG_nn (by omega)
    omega
  · have hdim_pos : 0 < Module.finrank k (specSubspace R φ d (homSpace d E)) := by
      rw [finrank_specSubspace (R := R) φ d (homSpace d E), finrank_homSpace_eq d hE (by omega)]
      omega
    obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos hdim_pos
    have hG_le_h : G ≤ divHom d h hh_ne := hle_sub hh_mem hh_ne
    let E' : Div k := divHom d h hh_ne - G
    have hE'_nn : 0 ≤ E' := sub_nonneg.mpr hG_le_h
    have hE'_deg : degDiv E' = 4 * (d : ℤ) - degDiv G := by
      rw [show E' = divHom d h hh_ne - G from rfl, map_sub, degDiv_divHom]
    have hE'_deg_nn := degDiv_nonneg_of_nonneg hE'_nn
    -- `homSpace d G ≃ₗ rrSpace (d • H_Z - G) ≃ₗ rrSpace E'`!
    have hh_ff_ne : toFuncField d h ≠ 0 := (toFuncFieldUnit d h hh_ne).ne_zero
    let ψ : homSpace d G →ₗ[k] rrSpace E' :=
      { toFun := fun v =>
          ⟨toFuncField d v.1 / toFuncField d h, fun hv0 p => by
            have hv_ne : v.1 ≠ 0 := fun hv => hv0 (by rw [hv, map_zero, zero_div])
            have hu_eq : Units.mk0 (toFuncField d v.1 / toFuncField d h) hv0 =
                toFuncFieldUnit d v.1 hv_ne / toFuncFieldUnit d h hh_ne := by ext; rfl
            rw [hu_eq, ordAt_div]
            have hv_le := v.2 hv_ne p
            simp only [E', divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
              Finsupp.smul_apply, nsmul_eq_mul] at hv_le ⊢
            omega⟩
        map_add' := fun u v => Subtype.ext (by
          change toFuncField d (u.1 + v.1) / toFuncField d h =
            toFuncField d u.1 / toFuncField d h + toFuncField d v.1 / toFuncField d h
          rw [map_add, add_div])
        map_smul' := fun c v => Subtype.ext (by
          change toFuncField d (c • v.1) / toFuncField d h =
            c • (toFuncField d v.1 / toFuncField d h)
          rw [map_smul, smul_div_assoc]) }
    have hψ_inj : Function.Injective ψ := fun u v huv => by
      have h1 := congrArg Subtype.val huv
      change toFuncField d u.1 / toFuncField d h = toFuncField d v.1 / toFuncField d h at h1
      exact Subtype.ext (toFuncField_injective d ((div_left_inj₀ hh_ff_ne).mp h1))
    have hdim_ub1 : Module.finrank k (homSpace d G) ≤ Module.finrank k (rrSpace E') :=
      LinearMap.finrank_le_finrank_of_injective hψ_inj
    have hdim_ub2 : Module.finrank k (rrSpace E') ≤ 1 + (degDiv E').toNat := by
      have h1 := finrank_rrSpace_add_le (0 : Div k) E' hE'_nn
      rw [zero_add, finrank_rrSpace_zero] at h1
      exact h1
    omega

private lemma specEffAt_subadd (φ : R →+* k) {d1 d2 : ℕ} {E1 E2 : Div K}
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hd1 : (degDiv E1).toNat + 3 ≤ d1) (hd2 : (degDiv E2).toNat + 3 ≤ d2) :
    specEffAt R φ (d1 + d2) (add_nonneg hE1 hE2)
      (by
        have h1 := degDiv_nonneg_of_nonneg hE1
        have h2 := degDiv_nonneg_of_nonneg hE2
        rw [map_add]; omega) ≤
      specEffAt R φ d1 hE1 hd1 + specEffAt R φ d2 hE2 hd2 := by
  have hd12 : (degDiv (E1 + E2)).toNat + 3 ≤ d1 + d2 := by
    have h1 := degDiv_nonneg_of_nonneg hE1
    have h2 := degDiv_nonneg_of_nonneg hE2
    rw [map_add]; omega
  set G1 := specEffAt R φ d1 hE1 hd1
  set G2 := specEffAt R φ d2 hE2 hd2
  set G12 := specEffAt R φ (d1 + d2) (add_nonneg hE1 hE2) hd12
  have hmul_hom : mulSubspace d1 d2 (homSpace d1 E1) (homSpace d2 E2) ≤ homSpace (d1 + d2) (E1 + E2) := by
    rw [mulSubspace_le_iff]
    intro a ha b hb hab
    have ha0 : a ≠ 0 := by rintro rfl; exact hab (by simp)
    have hb0 : b ≠ 0 := by rintro rfl; exact hab (by simp)
    rw [divHom_mulV d1 d2 a b ha0 hb0 hab]
    exact add_le_add (ha ha0) (hb hb0)
  have hmul_spec : mulSubspace d1 d2 (specSubspace R φ d1 (homSpace d1 E1))
      (specSubspace R φ d2 (homSpace d2 E2)) ≤ specSubspace R φ (d1 + d2) (homSpace (d1 + d2) (E1 + E2)) :=
    (specSubspace_mulSubspace (R := R) φ d1 d2 _ _).trans (specSubspace_mono (R := R) φ (d1 + d2) hmul_hom)
  have hpair : ∀ u ∈ specSubspace R φ d1 (homSpace d1 E1), ∀ hu : u ≠ 0,
      ∀ v ∈ specSubspace R φ d2 (homSpace d2 E2), ∀ hv : v ≠ 0,
      G12 ≤ divHom d1 u hu + divHom d2 v hv := by
    intro u hu hu0 v hv hv0
    have huv0 : mulV d1 d2 u v ≠ 0 := mulV_ne_zero hu0 hv0
    rw [← divHom_mulV d1 d2 u v hu0 hv0 huv0]
    exact gcdDiv_le_divHom (d1 + d2) _ (hmul_spec (mulV_mem_mulSubspace hu hv)) huv0
  have hstep1 : ∀ u ∈ specSubspace R φ d1 (homSpace d1 E1), ∀ hu : u ≠ 0,
      G12 - divHom d1 u hu ≤ G2 := by
    intro u hu hu0
    change G12 - divHom d1 u hu0 ≤ gcdDiv d2 (specSubspace R φ d2 (homSpace d2 E2)) _
    rw [le_gcdDiv_iff d2 _]
    intro v hv hv0 p
    have h := hpair u hu hu0 v hv hv0 p
    simp only [Finsupp.sub_apply, Finsupp.add_apply] at h ⊢
    omega
  have hstep2 : G12 - G2 ≤ G1 := by
    change G12 - G2 ≤ gcdDiv d1 (specSubspace R φ d1 (homSpace d1 E1)) _
    rw [le_gcdDiv_iff d1 _]
    intro u hu hu0 p
    have h := hstep1 u hu hu0 p
    simp only [Finsupp.sub_apply] at h ⊢
    omega
  intro p
  have h := hstep2 p
  simp only [Finsupp.sub_apply, Finsupp.add_apply] at h ⊢
  omega

/-- Auxiliary: `mulSubspace d0 d1 (K ∙ g) ⊤ = homSpace (d0 + d1) (divHom d0 g)` when `d1 ≥ 2`. -/
private lemma mulSubspace_span_top_eq_homSpace {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {d0 d1 : ℕ} (hd1 : 2 ≤ d1) {g : V d0 F} (hg : g ≠ 0) :
    mulSubspace d0 d1 (Submodule.span F {g}) ⊤ = homSpace (d0 + d1) (divHom d0 g hg) := by
  have hle : mulSubspace d0 d1 (Submodule.span F {g}) ⊤ ≤ homSpace (d0 + d1) (divHom d0 g hg) := by
    rw [mulSubspace_le_iff]
    intro u hu v _ huv
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; exact huv (by simp)
    have hv : v ≠ 0 := by rintro rfl; exact huv (by simp)
    have hcg : c • g ≠ 0 := smul_ne_zero hc hg
    rw [divHom_mulV d0 d1 (c • g) v hcg hv huv, divHom_smul d0 hc hg]
    exact le_add_of_nonneg_right (divHom_nonneg d1 v hv)
  have hdim_hom : Module.finrank F (homSpace (d0 + d1) (divHom d0 g hg)) = 4 * d1 - 2 := by
    rw [finrank_homSpace_eq (d0 + d1) (divHom_nonneg d0 g hg) (by rw [degDiv_divHom]; omega),
      degDiv_divHom]
    omega
  have hdim_mul : 4 * d1 - 2 ≤ Module.finrank F (mulSubspace d0 d1 (Submodule.span F {g}) ⊤) := by
    let ψ : V d1 F →ₗ[F] mulSubspace d0 d1 (Submodule.span F {g}) ⊤ :=
      { toFun := fun v => ⟨mulV d0 d1 g v, mulV_mem_mulSubspace (Submodule.subset_span rfl) Submodule.mem_top⟩
        map_add' := fun u v => Subtype.ext (map_add (mulV d0 d1 g) u v)
        map_smul' := fun c v => Subtype.ext (map_smul (mulV d0 d1 g) c v) }
    have hψ_inj : Function.Injective ψ := fun u v huv => by
      have h1 : mulV d0 d1 g (u - v) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
      by_contra hne
      exact mulV_ne_zero hg (sub_ne_zero.mpr hne) h1
    have hle_fin := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_pi, card_reducedMon_eq d1 hd1] at hle_fin
    exact hle_fin
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- Auxiliary: `specEffAt` of a primitive homogeneous divisor `divHom d0 (mapV d0 ι g)` equals
`divHom d0 (mapV d0 φ g)`. -/
private lemma specEffAt_divHom_primitive (φ : R →+* k) {d0 d' : ℕ}
    (g : V d0 R) (hg_red : mapV d0 φ g ≠ 0) (hgK : mapV d0 (algebraMap R K) g ≠ 0)
    (hd' : 4 * d0 + 3 ≤ d') :
    specEffAt R φ d' (divHom_nonneg d0 (mapV d0 (algebraMap R K) g) hgK)
        (by rw [degDiv_divHom]; omega) =
      divHom d0 (mapV d0 φ g) hg_red := by
  let gK := mapV d0 (algebraMap R K) g
  obtain ⟨d1, hd_sum⟩ : ∃ d1 : ℕ, d0 + d1 = d' := ⟨d' - d0, by omega⟩
  have hd1_ge2 : 2 ≤ d1 := by omega
  let gbar := mapV d0 φ g
  have hgbar_mem : gbar ∈ specSubspace R φ d0 (Submodule.span K {gK}) :=
    Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩
  have hspan_le : Submodule.span k {gbar} ≤ specSubspace R φ d0 (Submodule.span K {gK}) := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hgbar_mem
  have hhom_ne : homSpace (d0 + d1) (divHom d0 gbar hg_red) ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank k (homSpace (d0 + d1) (divHom d0 gbar hg_red)) = 0 := by
      rw [hbot, finrank_bot]
    rw [finrank_homSpace_eq (d0 + d1) (divHom_nonneg d0 gbar hg_red)
      (by rw [degDiv_divHom]; omega), degDiv_divHom] at h0
    omega
  have hcast : ∀ (W : Submodule k (V (d0 + d1) k))
      (hW : W = homSpace (d0 + d1) (divHom d0 gbar hg_red)),
      gcdDiv (d0 + d1) W (hW.symm ▸ hhom_ne) = divHom d0 gbar hg_red := by
    intro W hW
    subst hW
    apply le_antisymm
    · have htop1 : (⊤ : Submodule k (V d1 k)) ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank k (⊤ : Submodule k (V d1 k)) = 0 := by rw [hbot, finrank_bot]
        rw [finrank_top, Module.finrank_pi, card_reducedMon_eq d1 hd1_ge2] at h0; omega
      have hle0 : gcdDiv (d0 + d1) (homSpace (d0 + d1) (divHom d0 gbar hg_red)) hhom_ne -
          divHom d0 gbar hg_red ≤ gcdDiv d1 (⊤ : Submodule k (V d1 k)) htop1 := by
        rw [le_gcdDiv_iff d1 htop1]
        intro v _ hv p
        have hmem : mulV d0 d1 gbar v ∈ homSpace (d0 + d1) (divHom d0 gbar hg_red) := by
          rw [← mulSubspace_span_top_eq_homSpace hd1_ge2 hg_red]
          exact mulV_mem_mulSubspace (Submodule.subset_span rfl) Submodule.mem_top
        have hne := mulV_ne_zero hg_red hv
        have hle := gcdDiv_le_divHom (d0 + d1) hhom_ne hmem hne p
        rw [divHom_mulV d0 d1 gbar v hg_red hv hne, Finsupp.add_apply] at hle
        simp only [Finsupp.sub_apply]; omega
      rw [gcdDiv_eq_zero_top d1 (by omega)] at hle0
      intro p
      have := hle0 p
      simp only [Finsupp.sub_apply, Finsupp.zero_apply] at this; omega
    · rw [le_gcdDiv_iff (d0 + d1) _]
  subst hd_sum
  have hsub_eq : specSubspace R φ (d0 + d1) (homSpace (d0 + d1) (divHom d0 gK hgK)) =
      homSpace (d0 + d1) (divHom d0 gbar hg_red) := by
    rw [← mulSubspace_span_top_eq_homSpace hd1_ge2 hg_red]
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · calc mulSubspace d0 d1 (Submodule.span k {gbar}) ⊤
          ≤ mulSubspace d0 d1 (specSubspace R φ d0 (Submodule.span K {gK})) (specSubspace R φ d1 ⊤) := by
            rw [specSubspace_top (R := R) φ d1]
            rw [mulSubspace_le_iff]
            intro a ha b hb
            exact mulV_mem_mulSubspace (hspan_le ha) hb
        _ ≤ specSubspace R φ (d0 + d1) (mulSubspace d0 d1 (Submodule.span K {gK}) ⊤) :=
            specSubspace_mulSubspace (R := R) φ d0 d1 _ _
        _ = specSubspace R φ (d0 + d1) (homSpace (d0 + d1) (divHom d0 gK hgK)) := by
            rw [mulSubspace_span_top_eq_homSpace hd1_ge2 hgK]
    · rw [finrank_specSubspace (R := R) φ (d0 + d1),
        mulSubspace_span_top_eq_homSpace hd1_ge2 hg_red,
        finrank_homSpace_eq (d0 + d1) (divHom_nonneg d0 gK hgK) (by rw [degDiv_divHom]; omega),
        finrank_homSpace_eq (d0 + d1) (divHom_nonneg d0 gbar hg_red) (by rw [degDiv_divHom]; omega),
        degDiv_divHom, degDiv_divHom]
  exact hcast _ hsub_eq

/-- Exact degree preservation for `specEffAt` at EVERY degree `d ≥ deg E + 3`! -/
private lemma degDiv_specEffAt (φ : R →+* k) (d : ℕ) {E : Div K} (hE : 0 ≤ E)
    (hd : (degDiv E).toNat + 3 ≤ d) :
    degDiv (specEffAt R φ d hE hd) = degDiv E := by
  have hE_nn := degDiv_nonneg_of_nonneg hE
  have hdim_pos : 0 < Module.finrank K (homSpace d E) := by
    rw [finrank_homSpace_eq d hE (by omega)]; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := exists_nonzero_of_finrank_pos hdim_pos
  obtain ⟨c, g, hc, hcg, hg_red⟩ := exists_primitive_rep_V (R := R) d φ hw_ne
  let gK := mapV d (algebraMap R K) g
  have hgK_ne : gK ≠ 0 := by
    change mapV d (algebraMap R K) g ≠ 0
    rw [← hcg]; exact smul_ne_zero hc hw_ne
  have hdiv_eq : divHom d gK hgK_ne = divHom d w hw_ne := by
    have hcw : divHom d gK hgK_ne = divHom d (c • w) (smul_ne_zero hc hw_ne) := by
      have hcongr : ∀ {u1 u2 : V d K} (h1 : u1 ≠ 0) (h2 : u2 ≠ 0), u1 = u2 →
          divHom d u1 h1 = divHom d u2 h2 := by rintro _ _ _ _ rfl; rfl
      exact hcongr hgK_ne (smul_ne_zero hc hw_ne) hcg.symm
    rw [hcw, divHom_smul d hc hw_ne]
  have hE_le : E ≤ divHom d gK hgK_ne := by rw [hdiv_eq]; exact hw_mem hw_ne
  obtain ⟨Rdiv, hRdiv⟩ : ∃ Rdiv : Div K, Rdiv = divHom d gK hgK_ne - E := ⟨_, rfl⟩
  have hR_nn : 0 ≤ Rdiv := hRdiv ▸ sub_nonneg.mpr hE_le
  have hR_deg : degDiv Rdiv = 4 * (d : ℤ) - degDiv E := by
    rw [hRdiv, map_sub, degDiv_divHom]
  have hR_deg_nn := degDiv_nonneg_of_nonneg hR_nn
  obtain ⟨dR, hdR⟩ : ∃ dR : ℕ, dR = (degDiv Rdiv).toNat + 3 := ⟨_, rfl⟩
  have hdR_le : (degDiv Rdiv).toNat + 3 ≤ dR := le_of_eq hdR.symm
  have hsum_eq : E + Rdiv = divHom d gK hgK_ne := by rw [hRdiv]; abel
  have hddR : 4 * d + 3 ≤ d + dR := by omega
  have hsub := specEffAt_subadd (R := R) φ hE hR_nn hd hdR_le
  have hprim : specEffAt R φ (d + dR) (divHom_nonneg d gK hgK_ne) (by rw [degDiv_divHom]; omega) =
      divHom d (mapV d φ g) hg_red :=
    specEffAt_divHom_primitive (R := R) (K := K) φ g hg_red hgK_ne hddR
  have hspec_congr : ∀ {E1 E2 : Div K} (h1 : 0 ≤ E1) (h2 : 0 ≤ E2)
      (hd1 : (degDiv E1).toNat + 3 ≤ d + dR) (hd2 : (degDiv E2).toNat + 3 ≤ d + dR),
      E1 = E2 → specEffAt R φ (d + dR) h1 hd1 = specEffAt R φ (d + dR) h2 hd2 := by
    rintro _ _ _ _ _ _ rfl; rfl
  have hsum_spec : specEffAt R φ (d + dR) (add_nonneg hE hR_nn)
      (by rw [map_add]; omega) = divHom d (mapV d φ g) hg_red :=
    (hspec_congr (add_nonneg hE hR_nn) (divHom_nonneg d gK hgK_ne)
      (by rw [map_add]; omega) (by rw [degDiv_divHom]; omega) hsum_eq).trans hprim
  have hsub' : divHom d (mapV d φ g) hg_red ≤
      specEffAt R φ d hE hd + specEffAt R φ dR hR_nn hdR_le :=
    le_trans (le_of_eq hsum_spec.symm) hsub
  have hdeg_le_sum : degDiv (divHom d (mapV d φ g) hg_red) ≤
      degDiv (specEffAt R φ d hE hd) + degDiv (specEffAt R φ dR hR_nn hdR_le) := by
    have hdiff := degDiv_nonneg_of_nonneg (sub_nonneg.mpr hsub')
    rw [map_sub, map_add] at hdiff
    omega
  rw [degDiv_divHom] at hdeg_le_sum
  have hleE := degDiv_specEffAt_le (R := R) φ d hE hd
  have hleR := degDiv_specEffAt_le (R := R) φ dR hR_nn hdR_le
  omega

/-- `specEffAt` is completely independent of the auxiliary degree `d ≥ deg E + 3`! -/
private lemma specEffAt_indep (φ : R →+* k) {d1 d2 : ℕ} {E : Div K} (hE : 0 ≤ E)
    (hd1 : (degDiv E).toNat + 3 ≤ d1) (hd2 : (degDiv E).toNat + 3 ≤ d2) :
    specEffAt R φ d1 hE hd1 = specEffAt R φ d2 hE hd2 := by
  have hle_of_le : ∀ {a b : ℕ} (ha : (degDiv E).toNat + 3 ≤ a) (hb : (degDiv E).toNat + 3 ≤ b),
      a ≤ b → specEffAt R φ b hE hb ≤ specEffAt R φ a hE ha := by
    intro a b ha hb hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    · obtain ⟨c, hab_eq⟩ : ∃ c : ℕ, a + c = b := ⟨b - a, by omega⟩
      have hc1 : 1 ≤ c := by omega
      subst hab_eq
      have hmul_hom : mulSubspace a c (homSpace a E) ⊤ ≤ homSpace (a + c) E := by
        rw [mulSubspace_le_iff]
        intro u hu v _ huv
        have hu0 : u ≠ 0 := by rintro rfl; exact huv (by simp)
        have hv0 : v ≠ 0 := by rintro rfl; exact huv (by simp)
        rw [divHom_mulV a c u v hu0 hv0 huv]
        exact le_add_of_le_of_nonneg (hu hu0) (divHom_nonneg c v hv0)
      have hmul_spec : mulSubspace a c (specSubspace R φ a (homSpace a E)) ⊤ ≤
          specSubspace R φ (a + c) (homSpace (a + c) E) := by
        rw [← specSubspace_top (R := R) (K := K) φ c]
        exact (specSubspace_mulSubspace (R := R) φ a c _ _).trans
          (specSubspace_mono (R := R) φ (a + c) hmul_hom)
      have htop_c : (⊤ : Submodule k (V c k)) ≠ ⊥ := by
        intro hbot
        have hne : monToV c 0 0 c ≠ (0 : V c k) := by
          intro h0
          have := congrFun h0 ⟨(0, 0, c), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          simp [monToV, redMonCoeff_of_reduced] at this
        exact hne (by have : monToV c 0 0 c ∈ (⊥ : Submodule k (V c k)) := hbot ▸ Submodule.mem_top; exact this)
      have h1 : ∀ u ∈ specSubspace R φ a (homSpace a E), ∀ hu : u ≠ 0,
          specEffAt R φ (a + c) hE hb - divHom a u hu ≤ gcdDiv c ⊤ htop_c := by
        intro u hu hu0
        rw [le_gcdDiv_iff c htop_c]
        intro v _ hv p
        have huv0 := mulV_ne_zero hu0 hv
        have hle : specEffAt R φ (a + c) hE hb p ≤ divHom (a + c) (mulV a c u v) huv0 p :=
          gcdDiv_le_divHom (a + c) (specSubspace_homSpace_ne_bot (R := R) φ hE hb)
            (hmul_spec (mulV_mem_mulSubspace hu Submodule.mem_top)) huv0 p
        rw [divHom_mulV a c u v hu0 hv huv0, Finsupp.add_apply] at hle
        simp only [Finsupp.sub_apply]; omega
      change specEffAt R φ (a + c) hE hb ≤ gcdDiv a (specSubspace R φ a (homSpace a E)) _
      rw [le_gcdDiv_iff a _]
      intro u hu hu0 p
      have h := h1 u hu hu0 p
      rw [gcdDiv_eq_zero_top c hc1] at h
      simp only [Finsupp.sub_apply, Finsupp.zero_apply] at h; omega
  rcases le_total d1 d2 with h | h
  · exact (eq_of_le_of_degDiv_eq (hle_of_le hd1 hd2 h)
      (by rw [degDiv_specEffAt (R := R) φ d2 hE hd2, degDiv_specEffAt (R := R) φ d1 hE hd1])).symm
  · exact eq_of_le_of_degDiv_eq (hle_of_le hd2 hd1 h)
      (by rw [degDiv_specEffAt (R := R) φ d1 hE hd1, degDiv_specEffAt (R := R) φ d2 hE hd2])

/-- Specialization of an effective divisor `E : Div K` along `φ : R →+* k`. -/
noncomputable def specEff (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)] (φ : R →+* k)
    (E : Div K) (hE : 0 ≤ E) : Div k :=
  specEffAt R φ ((degDiv E).toNat + 3) hE le_rfl

theorem specEff_nonneg (φ : R →+* k) {E : Div K} (hE : 0 ≤ E) :
    0 ≤ specEff R φ E hE :=
  specEffAt_nonneg (R := R) φ _ hE le_rfl

theorem degDiv_specEff (φ : R →+* k) {E : Div K} (hE : 0 ≤ E) :
    degDiv (specEff R φ E hE) = degDiv E :=
  degDiv_specEffAt (R := R) φ _ hE le_rfl

/-- Exact subspace identity: `specSubspace R φ d (homSpace d E) = homSpace d (specEff R φ E hE)`
for every `d ≥ deg E + 3`! -/
theorem specSubspace_homSpace_eq (φ : R →+* k) {d : ℕ} {E : Div K} (hE : 0 ≤ E)
    (hd : (degDiv E).toNat + 3 ≤ d) :
    specSubspace R φ d (homSpace d E) = homSpace d (specEff R φ E hE) := by
  have heq : specEff R φ E hE = specEffAt R φ d hE hd :=
    specEffAt_indep (R := R) φ hE le_rfl hd
  rw [heq]
  have hle : specSubspace R φ d (homSpace d E) ≤ homSpace d (specEffAt R φ d hE hd) :=
    (le_gcdDiv_iff d _).mp le_rfl
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_specSubspace (R := R) φ d (homSpace d E),
    finrank_homSpace_eq d hE (by omega),
    finrank_homSpace_eq d (specEffAt_nonneg (R := R) φ d hE hd)
      (by rw [degDiv_specEffAt (R := R) φ d hE hd]; omega),
    degDiv_specEffAt (R := R) φ d hE hd]

theorem specEff_zero (φ : R →+* k) : specEff R (K := K) φ (0 : Div K) le_rfl = 0 :=
  (eq_of_le_of_degDiv_eq (specEff_nonneg (R := R) (K := K) φ (E := (0 : Div K)) le_rfl)
    (by rw [map_zero, degDiv_specEff (R := R) (K := K) φ (E := (0 : Div K)) le_rfl, map_zero])).symm

theorem specEff_add (φ : R →+* k) {E1 E2 : Div K} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) :
    specEff R φ (E1 + E2) (add_nonneg hE1 hE2) = specEff R φ E1 hE1 + specEff R φ E2 hE2 := by
  let d1 := (degDiv E1).toNat + 3
  let d2 := (degDiv E2).toNat + 3
  have hd12 : (degDiv (E1 + E2)).toNat + 3 ≤ d1 + d2 := by
    have h1 := degDiv_nonneg_of_nonneg hE1
    have h2 := degDiv_nonneg_of_nonneg hE2
    rw [map_add]; omega
  have hle : specEff R φ (E1 + E2) (add_nonneg hE1 hE2) ≤ specEff R φ E1 hE1 + specEff R φ E2 hE2 := by
    rw [specEff, specEffAt_indep (R := R) φ (add_nonneg hE1 hE2) le_rfl hd12]
    exact specEffAt_subadd (R := R) φ hE1 hE2 le_rfl le_rfl
  exact eq_of_le_of_degDiv_eq hle (by
    rw [degDiv_specEff (R := R) φ, map_add, map_add, degDiv_specEff (R := R) φ,
      degDiv_specEff (R := R) φ])

theorem specEff_divHom_primitive (φ : R →+* k) {d0 : ℕ} (g : V d0 R) (hg_red : mapV d0 φ g ≠ 0) :
    let gK := mapV d0 (algebraMap R K) g
    have hgK : gK ≠ 0 := by
      intro h0; apply hg_red; ext m
      have hm : algebraMap R K (g m) = 0 := congrFun h0 m
      have hg0 : g m = 0 := IsFractionRing.injective R K (hm.trans (map_zero _).symm)
      simp [mapV, hg0]
    specEff R φ (divHom d0 gK hgK) (divHom_nonneg d0 gK hgK) = divHom d0 (mapV d0 φ g) hg_red := by
  intro gK hgK
  have h1 := specEffAt_divHom_primitive (R := R) (K := K) φ g hg_red hgK (le_refl (4 * d0 + 3))
  have h2 := specEffAt_indep (R := R) φ (divHom_nonneg d0 gK hgK) le_rfl (by rw [degDiv_divHom]; omega : (degDiv (divHom d0 gK hgK)).toNat + 3 ≤ 4 * d0 + 3)
  exact h2.trans h1

/-- Positive part `D⁺` of a divisor `D`. -/
noncomputable def divPosPart {F : Type*} [Field F] (D : Div F) : Div F :=
  Finsupp.mapRange (fun z : ℤ => max z 0) (max_eq_right le_rfl) D

/-- Negative part `D⁻` of a divisor `D` (so `D = D⁺ - D⁻` with `D⁺, D⁻ ≥ 0`). -/
noncomputable def divNegPart {F : Type*} [Field F] (D : Div F) : Div F :=
  Finsupp.mapRange (fun z : ℤ => max (-z) 0) (by simp) D

lemma divPosPart_nonneg {F : Type*} [Field F] (D : Div F) : 0 ≤ divPosPart D :=
  fun p => by simp [divPosPart]

lemma divNegPart_nonneg {F : Type*} [Field F] (D : Div F) : 0 ≤ divNegPart D :=
  fun p => by simp [divNegPart]

lemma divPosPart_sub_divNegPart {F : Type*} [Field F] (D : Div F) :
    divPosPart D - divNegPart D = D := by
  ext p; simp only [Finsupp.sub_apply, divPosPart, divNegPart, Finsupp.mapRange_apply]
  omega

/-- **Divisor Specialization Homomorphism `specDiv R φ : Div K →+ Div k`** for any PID `R`
with fraction field `K` and any ring homomorphism `φ : R →+* k` into a field `k`. -/
noncomputable def specDiv (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)] (φ : R →+* k) : Div K →+ Div k where
  toFun D := specEff R φ (divPosPart D) (divPosPart_nonneg D) -
    specEff R φ (divNegPart D) (divNegPart_nonneg D)
  map_zero' := by
    have hp : divPosPart (0 : Div K) = 0 := by ext p; simp [divPosPart]
    have hn : divNegPart (0 : Div K) = 0 := by ext p; simp [divNegPart]
    simp only [hp, hn, specEff_zero (R := R) (K := K) φ, sub_self]
  map_add' D1 D2 := by
    have heq : divPosPart (D1 + D2) + divNegPart D1 + divNegPart D2 =
        divNegPart (D1 + D2) + divPosPart D1 + divPosPart D2 := by
      have h1 := divPosPart_sub_divNegPart D1
      have h2 := divPosPart_sub_divNegPart D2
      have h12 := divPosPart_sub_divNegPart (D1 + D2)
      ext p
      have e1 := congrFun (congrArg DFunLike.coe h1) p
      have e2 := congrFun (congrArg DFunLike.coe h2) p
      have e12 := congrFun (congrArg DFunLike.coe h12) p
      simp only [Finsupp.add_apply, Finsupp.sub_apply] at e1 e2 e12 ⊢
      omega
    have hnnL : 0 ≤ divPosPart (D1 + D2) + divNegPart D1 + divNegPart D2 := by
      exact add_nonneg (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)) (divNegPart_nonneg _)
    have hnnR : 0 ≤ divNegPart (D1 + D2) + divPosPart D1 + divPosPart D2 := by
      exact add_nonneg (add_nonneg (divNegPart_nonneg _) (divPosPart_nonneg _)) (divPosPart_nonneg _)
    have hspec : specEff R φ (divPosPart (D1 + D2) + divNegPart D1 + divNegPart D2) hnnL =
        specEff R φ (divNegPart (D1 + D2) + divPosPart D1 + divPosPart D2) hnnR := by
      congr 1
    have hL : specEff R φ (divPosPart (D1 + D2) + divNegPart D1 + divNegPart D2) hnnL =
        specEff R φ (divPosPart (D1 + D2)) (divPosPart_nonneg _) +
        specEff R φ (divNegPart D1) (divNegPart_nonneg _) +
        specEff R φ (divNegPart D2) (divNegPart_nonneg _) := by
      rw [specEff_add (R := R) φ (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)) (divNegPart_nonneg _),
        specEff_add (R := R) φ (divPosPart_nonneg _) (divNegPart_nonneg _)]
    have hR : specEff R φ (divNegPart (D1 + D2) + divPosPart D1 + divPosPart D2) hnnR =
        specEff R φ (divNegPart (D1 + D2)) (divNegPart_nonneg _) +
        specEff R φ (divPosPart D1) (divPosPart_nonneg _) +
        specEff R φ (divPosPart D2) (divPosPart_nonneg _) := by
      rw [specEff_add (R := R) φ (add_nonneg (divNegPart_nonneg _) (divPosPart_nonneg _)) (divPosPart_nonneg _),
        specEff_add (R := R) φ (divNegPart_nonneg _) (divPosPart_nonneg _)]
    rw [hL, hR] at hspec
    ext p
    have hp := congrFun (congrArg DFunLike.coe hspec) p
    simp only [Finsupp.add_apply, Finsupp.sub_apply] at hp ⊢
    omega

theorem specDiv_of_nonneg (φ : R →+* k) {E : Div K} (hE : 0 ≤ E) :
    specDiv R φ E = specEff R φ E hE := by
  have hp : divPosPart E = E := by
    ext p
    have hEp : (0 : ℤ) ≤ E p := hE p
    simp only [divPosPart, Finsupp.mapRange_apply]
    omega
  have hn : divNegPart E = 0 := by
    ext p
    have hEp : (0 : ℤ) ≤ E p := hE p
    simp only [divNegPart, Finsupp.mapRange_apply, Finsupp.zero_apply]
    omega
  change specEff R φ (divPosPart E) (divPosPart_nonneg E) -
    specEff R φ (divNegPart E) (divNegPart_nonneg E) = specEff R φ E hE
  simp only [hp, hn, specEff_zero (R := R) (K := K) φ, sub_zero]

theorem degDiv_specDiv (φ : R →+* k) (D : Div K) :
    degDiv (specDiv R φ D) = degDiv D := by
  conv_rhs => rw [← divPosPart_sub_divNegPart D]
  change degDiv (specEff R φ (divPosPart D) (divPosPart_nonneg D) -
    specEff R φ (divNegPart D) (divNegPart_nonneg D)) = degDiv (divPosPart D - divNegPart D)
  rw [map_sub, map_sub, degDiv_specEff (R := R) φ, degDiv_specEff (R := R) φ]

theorem specDiv_divHom_primitive (φ : R →+* k) {d0 : ℕ} (g : V d0 R) (hg_red : mapV d0 φ g ≠ 0) :
    let gK := mapV d0 (algebraMap R K) g
    have hgK : gK ≠ 0 := by
      intro h0; apply hg_red; ext m
      have hm : algebraMap R K (g m) = 0 := congrFun h0 m
      have hg0 : g m = 0 := IsFractionRing.injective R K (hm.trans (map_zero _).symm)
      simp [mapV, hg0]
    specDiv R φ (divHom d0 gK hgK) = divHom d0 (mapV d0 φ g) hg_red := by
  intro gK hgK
  rw [specDiv_of_nonneg (R := R) φ (divHom_nonneg d0 gK hgK)]
  exact specEff_divHom_primitive (R := R) φ g hg_red

/-- `specDiv` sends every principal divisor `divFuncRaw f` to a principal divisor! -/
theorem specDiv_mem_Prin (φ : R →+* k) (f : (QfFuncField K)ˣ) :
    (⟨specDiv R φ (divFuncRaw f), by
      change degDiv (specDiv R φ (divFuncRaw f)) = 0
      rw [degDiv_specDiv (R := R) φ, degDiv_divFuncRaw]⟩ : Div0 k) ∈ Prin k := by
  let A := divPosPart (divFuncRaw f)
  let B := divNegPart (divFuncRaw f)
  have hAB : divFuncRaw f = A - B := (divPosPart_sub_divNegPart (divFuncRaw f)).symm
  have hB_nn : 0 ≤ B := divNegPart_nonneg (divFuncRaw f)
  have hB_deg_nn := degDiv_nonneg_of_nonneg hB_nn
  let d : ℕ := (degDiv B).toNat + 3
  have hdim_pos : 0 < Module.finrank K (homSpace d B) := by
    rw [finrank_homSpace_eq d hB_nn (by omega)]; omega
  obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos hdim_pos
  have hf_h_mem : f.val * toFuncField d h ∈ rrSpace (d • H_Z K) := by
    intro h0 p
    have hu : Units.mk0 (f.val * toFuncField d h) h0 = f * toFuncFieldUnit d h hh_ne := by ext; rfl
    rw [hu, ordAt_mul]
    have hBh := hh_mem hh_ne p
    have hABp := congrFun (congrArg DFunLike.coe hAB) p
    have hAp : 0 ≤ A p := divPosPart_nonneg _ p
    simp only [divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at hBh hABp ⊢
    omega
  obtain ⟨g, hg_eq⟩ := toFuncField_surj_rrSpace d hf_h_mem
  have hg_ne : g ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (toFuncFieldUnit d h hh_ne).ne_zero
    (by change f.val * toFuncField d h = 0; rw [← hg_eq, h0, map_zero])
  have hdiv_f : divFuncRaw f = divHom d g hg_ne - divHom d h hh_ne := by
    have hu : f = toFuncFieldUnit d g hg_ne / toFuncFieldUnit d h hh_ne := by
      ext; exact (eq_div_of_mul_eq (toFuncFieldUnit d h hh_ne).ne_zero hg_eq.symm)
    ext p
    rw [hu, divFuncRaw_apply, ordAt_div, divHom, divHom]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, divFuncRaw_apply]
    ring
  obtain ⟨cg, g0, hcg, hg0_eq, hg0_red⟩ := exists_primitive_rep_V (R := R) d φ hg_ne
  obtain ⟨ch, h0, hch, hh0_eq, hh0_red⟩ := exists_primitive_rep_V (R := R) d φ hh_ne
  have hg0K_ne : mapV d (algebraMap R K) g0 ≠ 0 := by rw [← hg0_eq]; exact smul_ne_zero hcg hg_ne
  have hh0K_ne : mapV d (algebraMap R K) h0 ≠ 0 := by rw [← hh0_eq]; exact smul_ne_zero hch hh_ne
  have hdiv_g : divHom d g hg_ne = divHom d (mapV d (algebraMap R K) g0) hg0K_ne := by
    have h1 := divHom_smul d hcg hg_ne
    rw [← h1]; congr 1
  have hdiv_h : divHom d h hh_ne = divHom d (mapV d (algebraMap R K) h0) hh0K_ne := by
    have h1 := divHom_smul d hch hh_ne
    rw [← h1]; congr 1
  refine ⟨toFuncFieldUnit d (mapV d φ g0) hg0_red / toFuncFieldUnit d (mapV d φ h0) hh0_red, ?_⟩
  apply Subtype.ext
  change divFuncRaw (toFuncFieldUnit d (mapV d φ g0) hg0_red / toFuncFieldUnit d (mapV d φ h0) hh0_red) =
    specDiv R φ (divFuncRaw f)
  rw [hdiv_f, hdiv_g, hdiv_h, map_sub,
    specDiv_divHom_primitive (R := R) φ g0 hg0_red,
    specDiv_divHom_primitive (R := R) φ h0 hh0_red]
  ext p
  simp only [divHom, Finsupp.sub_apply, Finsupp.add_apply, divFuncRaw_apply, ordAt_div]
  ring

/-- **Jacobian Specialization Homomorphism `specPic0 R φ : Pic0 K →+ Pic0 k`** for any PID `R`
with fraction field `K` and any ring homomorphism `φ : R →+* k` into a field `k`. -/
noncomputable def specPic0 (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)] (φ : R →+* k) : Pic0 K →+ Pic0 k :=
  QuotientAddGroup.lift (Prin K)
    ((QuotientAddGroup.mk' (Prin k)).comp
      { toFun := fun D => ⟨specDiv R φ D.1, by
          change degDiv (specDiv R φ D.1) = 0
          rw [degDiv_specDiv (R := R) φ, D.2]⟩
        map_zero' := Subtype.ext (map_zero (specDiv R φ))
        map_add' := fun D1 D2 => Subtype.ext (map_add (specDiv R φ) D1.1 D2.1) })
    (by
      intro D hD
      rcases hD with ⟨f, hf⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      have hval : D.1 = divFuncRaw f := (congrArg Subtype.val hf).symm
      convert specDiv_mem_Prin (R := R) φ f using 1
      exact Subtype.ext (by change specDiv R φ D.1 = specDiv R φ (divFuncRaw f); rw [hval]))

theorem specPic0_mkPic0 (φ : R →+* k) (D : Div K) (hD : degDiv D = 0) :
    specPic0 R φ (mkPic0 D hD) = mkPic0 (specDiv R φ D) (by rw [degDiv_specDiv (R := R) φ, hD]) :=
  rfl

/-- Specialization of a rational point given by primitive `R`-coordinates `(x, y, z)`. -/
theorem specDiv_ptPlace_primitive (φ : R →+* k) {x y z : R}
    (hQ : qfPoly x y z = 0) (hred : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0) :
    let ι := algebraMap R K
    have hneK : ι x ≠ 0 ∨ ι y ≠ 0 ∨ ι z ≠ 0 := by
      rcases hred with hx | hy | hz
      · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
      · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
      · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
    have hQK : qfPoly (ι x) (ι y) (ι z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ι hQ
    have hQk : qfPoly (φ x) (φ y) (φ z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ hQ
    specDiv R φ (Finsupp.single (ptPlace (mkPt (ι x) (ι y) (ι z) hneK hQK)) 1) =
      Finsupp.single (ptPlace (mkPt (φ x) (φ y) (φ z) hred hQk)) 1 := by
  intro ι hneK hQK hQk
  let PK := ptPlace (mkPt (ι x) (ι y) (ι z) hneK hQK)
  let Pk := ptPlace (mkPt (φ x) (φ y) (φ z) hred hQk)
  let EK : Div K := Finsupp.single PK 1
  let Ek : Div k := Finsupp.single Pk 1
  have hEK_nn : 0 ≤ EK := Finsupp.single_nonneg.mpr (by norm_num)
  have hEK_deg : degDiv EK = 1 := by rw [degDiv_single, placeDeg_ptPlace]; norm_num
  have hEk_deg : degDiv Ek = 1 := by rw [degDiv_single, placeDeg_ptPlace]; norm_num
  rw [specDiv_of_nonneg (R := R) φ hEK_nn]
  have hsub : specSubspace R φ ((degDiv EK).toNat + 3) (homSpace ((degDiv EK).toNat + 3) EK) ≤
      homSpace ((degDiv EK).toNat + 3) Ek := by
    rw [specSubspace, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩ hv_red
    have hvK : mapV ((degDiv EK).toNat + 3) ι v ∈ homSpace ((degDiv EK).toNat + 3) EK := hv
    have hevalK : evalV ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) ι v) (ι x) (ι y) (ι z) = 0 := by
      by_cases h0 : mapV ((degDiv EK).toNat + 3) ι v = 0
      · rw [h0, evalV_zero]
      · have hle : (1 : ℤ) ≤ divHom ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) ι v) h0 PK := by
          have h1 := hvK h0 PK
          have hEK1 : EK PK = 1 := Finsupp.single_eq_same
          omega
        have hposK : 0 < divHom ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) ι v) h0
            (ptPlace (mkPt (ι x) (ι y) (ι z) hneK hQK)) := by
          change 0 < divHom ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) ι v) h0 PK
          omega
        exact (divHom_ptPlace_pos_iff _ _ h0 (ι x) (ι y) (ι z) hneK hQK).mp hposK
    have hevalR : evalV ((degDiv EK).toNat + 3) v x y z = 0 := by
      apply IsFractionRing.injective R K
      rw [map_zero, mapV_evalV]; exact hevalK
    have hevalk : evalV ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) φ v) (φ x) (φ y) (φ z) = 0 := by
      rw [← mapV_evalV, hevalR, map_zero]
    have hpos : 0 < divHom ((degDiv EK).toNat + 3) (mapV ((degDiv EK).toNat + 3) φ v) hv_red Pk :=
      (divHom_ptPlace_pos_iff _ _ hv_red (φ x) (φ y) (φ z) hred hQk).mpr hevalk
    intro p
    simp only [Ek, Finsupp.single_apply]
    split_ifs with hp
    · subst hp; omega
    · exact divHom_nonneg _ _ hv_red p
  have hle : Ek ≤ specEff R φ EK hEK_nn :=
    (le_gcdDiv_iff ((degDiv EK).toNat + 3)
      (specSubspace_homSpace_ne_bot (R := R) φ hEK_nn le_rfl)).mpr hsub
  exact (eq_of_le_of_degDiv_eq hle (by rw [hEk_deg, degDiv_specEff (R := R) φ hEK_nn, hEK_deg])).symm

omit [Fact ((13 : K) ≠ 0)] [Fact ((13 : k) ≠ 0)] in
/-- Over a PID `R`, every rational point `P : QfPoint K` admits a primitive `R`-representative
`(x, y, z) ∈ R³` with `qfPoly x y z = 0` and `(φ x, φ y, φ z) ≠ (0, 0, 0)`. -/
theorem exists_primitive_pt (φ : R →+* k) (P : QfPoint K) :
    ∃ (x y z : R) (hQ : qfPoly x y z = 0) (hred : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0),
      let ι := algebraMap R K
      P = mkPt (ι x) (ι y) (ι z)
        (by
          rcases hred with hx | hy | hz
          · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
          · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
          · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])))
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ι hQ) := by
  induction P using Quotient.inductionOn with
  | h t =>
    let w : V 1 K := fun m =>
      if m.1.1 = 1 then t.x else if m.1.2.1 = 1 then t.y else t.z
    have hw_ne : w ≠ 0 := by
      intro h0
      rcases t.hne with hx | hy | hz
      · have := congrFun h0 ⟨(1, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩
        simp [w] at this; exact hx this
      · have := congrFun h0 ⟨(0, 1, 0), ⟨rfl, by dsimp only; omega⟩⟩
        simp [w] at this; exact hy this
      · have := congrFun h0 ⟨(0, 0, 1), ⟨rfl, by dsimp only; omega⟩⟩
        simp [w] at this; exact hz this
    obtain ⟨c, v, hc, hcv, hv_red⟩ := exists_primitive_rep_V (R := R) 1 φ hw_ne
    let mx : ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩
    let my : ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by dsimp only; omega⟩⟩
    let mz : ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by dsimp only; omega⟩⟩
    let x := v mx; let y := v my; let z := v mz
    have hx_eq : algebraMap R K x = c * t.x := by
      have := congrFun hcv mx; simpa [w, mapV, mx] using this.symm
    have hy_eq : algebraMap R K y = c * t.y := by
      have := congrFun hcv my; simpa [w, mapV, my] using this.symm
    have hz_eq : algebraMap R K z = c * t.z := by
      have := congrFun hcv mz; simpa [w, mapV, mz] using this.symm
    have hQ : qfPoly x y z = 0 := by
      apply IsFractionRing.injective R K
      rw [map_zero]
      have h1 : algebraMap R K (qfPoly x y z) = qfPoly (algebraMap R K x) (algebraMap R K y) (algebraMap R K z) := by
        simp [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [h1, hx_eq, hy_eq, hz_eq, qfPoly_homog, t.hQ, mul_zero]
    have hred : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hv_red; ext m
      have hdeg := m.2.1
      have hcases : m = mx ∨ m = my ∨ m = mz := by
        rcases m with ⟨⟨a, b, e⟩, hd, _⟩
        dsimp only at hd
        by_cases ha : a = 1
        · left; apply Subtype.ext; ext <;> dsimp only [mx] <;> omega
        · by_cases hb : b = 1
          · right; left; apply Subtype.ext; ext <;> dsimp only [my] <;> omega
          · right; right; apply Subtype.ext; ext <;> dsimp only [mz] <;> omega
      rcases hcases with rfl | rfl | rfl
      · exact hnot.1
      · exact hnot.2.1
      · exact hnot.2.2
    refine ⟨x, y, z, hQ, hred, ?_⟩
    apply Quotient.sound
    change ProjEq t.x t.y t.z (algebraMap R K x) (algebraMap R K y) (algebraMap R K z)
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [hx_eq, inv_mul_cancel_left₀ hc],
      by rw [hy_eq, inv_mul_cancel_left₀ hc], by rw [hz_eq, inv_mul_cancel_left₀ hc]⟩

private structure PrimPtRep (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (k : Type*) [Field k] (φ : R →+* k) (P : QfPoint K) where
  x : R
  y : R
  z : R
  hQ : qfPoly x y z = 0
  hred : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0
  hP : P = mkPt (algebraMap R K x) (algebraMap R K y) (algebraMap R K z)
    (by
      rcases hred with hx | hy | hz
      · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
      · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
      · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])))
    (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg (algebraMap R K) hQ)

private noncomputable def choosePrimPt (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {k : Type*} [Field k] (φ : R →+* k) (P : QfPoint K) : PrimPtRep R K k φ P :=
  Classical.choice (by
    obtain ⟨x, y, z, hQ, hred, hP⟩ := exists_primitive_pt (R := R) (K := K) (k := k) φ P
    exact ⟨⟨x, y, z, hQ, hred, hP⟩⟩)

/-- Specialization map on rational points `specPt R φ : QfPoint K → QfPoint k`. -/
noncomputable def specPt (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)] (φ : R →+* k) (P : QfPoint K) : QfPoint k :=
  let rep := choosePrimPt R φ P
  mkPt (φ rep.x) (φ rep.y) (φ rep.z) rep.hred
    (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ rep.hQ)

theorem specDiv_ptPlace (φ : R →+* k) (P : QfPoint K) :
    specDiv R φ (Finsupp.single (ptPlace P) 1) = Finsupp.single (ptPlace (specPt R φ P)) 1 := by
  let rep := choosePrimPt R φ P
  have h1 := specDiv_ptPlace_primitive (R := R) (K := K) φ rep.hQ rep.hred
  dsimp only at h1
  rw [← rep.hP] at h1
  exact h1

theorem specPt_P0 (φ : R →+* k) : specPt R φ (P0_pt K) = P0_pt k := by
  have h1 := specDiv_ptPlace (R := R) φ (P0_pt K)
  have hQ0 : qfPoly (1 : R) 0 0 = 0 := by unfold qfPoly; ring
  have hred0 : φ 1 ≠ 0 ∨ φ 0 ≠ 0 ∨ φ 0 ≠ 0 := Or.inl (by rw [map_one]; exact one_ne_zero)
  have h2 := specDiv_ptPlace_primitive (R := R) (K := K) φ hQ0 hred0
  have hneK : algebraMap R K 1 ≠ 0 ∨ algebraMap R K 0 ≠ 0 ∨ algebraMap R K 0 ≠ 0 :=
    Or.inl (by rw [map_one]; exact one_ne_zero)
  have hQK : qfPoly (algebraMap R K 1) (algebraMap R K 0) (algebraMap R K 0) = 0 := by
    simp [qfPoly]
  have hQk : qfPoly (φ 1) (φ 0) (φ 0) = 0 := by
    simp [qfPoly]
  have hP0K : mkPt (algebraMap R K 1) (algebraMap R K 0) (algebraMap R K 0) hneK hQK = P0_pt K :=
    mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have hP0k : mkPt (φ 1) (φ 0) (φ 0) hred0 hQk = P0_pt k :=
    mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  dsimp only at h2
  rw [hP0K, hP0k] at h2
  have heq : Finsupp.single (ptPlace (specPt R φ (P0_pt K))) (1 : ℤ) =
      Finsupp.single (ptPlace (P0_pt k)) 1 := h1.symm.trans h2
  have hp : ptPlace (specPt R φ (P0_pt K)) = ptPlace (P0_pt k) := by
    by_contra hne
    have := congrFun (congrArg DFunLike.coe heq) (ptPlace (P0_pt k))
    simp [hne] at this
  exact ptPlace_injective k hp

theorem specPt_mkPt_primitive (φ : R →+* k) {x y z : R}
    (hQ : qfPoly x y z = 0) (hred : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0) :
    let ι := algebraMap R K
    have hneK : ι x ≠ 0 ∨ ι y ≠ 0 ∨ ι z ≠ 0 := by
      rcases hred with hx | hy | hz
      · exact Or.inl fun h => hx (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero])
      · exact Or.inr (Or.inl fun h => hy (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
      · exact Or.inr (Or.inr fun h => hz (by rw [IsFractionRing.injective R K (h.trans (map_zero _).symm), map_zero]))
    have hQK : qfPoly (ι x) (ι y) (ι z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ι hQ
    have hQk : qfPoly (φ x) (φ y) (φ z) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ hQ
    specPt R φ (mkPt (ι x) (ι y) (ι z) hneK hQK) = mkPt (φ x) (φ y) (φ z) hred hQk := by
  intro ι hneK hQK hQk
  have h1 := specDiv_ptPlace (R := R) φ (mkPt (ι x) (ι y) (ι z) hneK hQK)
  have h2 := specDiv_ptPlace_primitive (R := R) (K := K) φ hQ hred
  have heq : Finsupp.single (ptPlace (specPt R φ (mkPt (ι x) (ι y) (ι z) hneK hQK))) (1 : ℤ) =
      Finsupp.single (ptPlace (mkPt (φ x) (φ y) (φ z) hred hQk)) 1 := h1.symm.trans h2
  have hp : ptPlace (specPt R φ (mkPt (ι x) (ι y) (ι z) hneK hQK)) =
      ptPlace (mkPt (φ x) (φ y) (φ z) hred hQk) := by
    by_contra hne
    have := congrFun (congrArg DFunLike.coe heq) (ptPlace (mkPt (φ x) (φ y) (φ z) hred hQk))
    simp [hne] at this
  exact ptPlace_injective k hp

/-- **Compatibility of `specPic0` with the Abel-Jacobi map `jEmb`**:
`specPic0 R φ (jEmb P) = jEmb (specPt R φ P)`. -/
theorem specPic0_jEmb (φ : R →+* k) (P : QfPoint K) :
    specPic0 R φ (jEmb P) = jEmb (specPt R φ P) := by
  unfold jEmb
  rw [specPic0_mkPic0]
  congr 1
  rw [map_sub, ← ptPlace_P0 K, ← ptPlace_P0 k, specDiv_ptPlace (R := R) φ P,
    specDiv_ptPlace (R := R) φ (P0_pt K), specPt_P0 (R := R) φ]

end PIDSpec

/-! ## Section 3: Field Base Change `mapDiv`, `mapPic0` and Functoriality -/

section BaseChange

variable {F L M : Type*} [Field F] [Field L] [Field M]
variable [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] [Fact ((13 : M) ≠ 0)]

/-- Divisor base-change homomorphism `mapDiv φ : Div F →+ Div L` along any field homomorphism `φ : F →+* L`. -/
noncomputable def mapDiv (φ : F →+* L) : Div F →+ Div L := specDiv F φ

/-- Jacobian base-change homomorphism `mapPic0 φ : Pic0 F →+ Pic0 L` along any field homomorphism `φ : F →+* L`. -/
noncomputable def mapPic0 (φ : F →+* L) : Pic0 F →+ Pic0 L := specPic0 F φ

/-- Rational-point base change `mapPt φ : QfPoint F → QfPoint L`. -/
def mapPt (φ : F →+* L) : QfPoint F → QfPoint L :=
  Quotient.map
    (fun t : QfTriple F =>
      ⟨φ t.x, φ t.y, φ t.z,
        by rcases t.hne with h | h | h
           · exact Or.inl (map_ne_zero_iff φ φ.injective |>.mpr h)
           · exact Or.inr (Or.inl (map_ne_zero_iff φ φ.injective |>.mpr h))
           · exact Or.inr (Or.inr (map_ne_zero_iff φ φ.injective |>.mpr h)),
        by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ t.hQ⟩)
    (fun a b ⟨u, hu, hx, hy, hz⟩ =>
      ⟨φ u, (map_ne_zero_iff φ φ.injective).mpr hu,
        by change φ a.x = φ u * φ b.x; rw [hx, map_mul],
        by change φ a.y = φ u * φ b.y; rw [hy, map_mul],
        by change φ a.z = φ u * φ b.z; rw [hz, map_mul]⟩)

theorem mapDiv_mkPic0 (φ : F →+* L) (D : Div F) (hD : degDiv D = 0) :
    mapPic0 φ (mkPic0 D hD) = mkPic0 (mapDiv φ D) (by rw [mapDiv, degDiv_specDiv (R := F) φ, hD]) :=
  rfl

theorem degDiv_mapDiv (φ : F →+* L) (D : Div F) : degDiv (mapDiv φ D) = degDiv D :=
  degDiv_specDiv (R := F) φ D

theorem mapDiv_divHom (φ : F →+* L) {d : ℕ} (g : V d F) (hg : g ≠ 0) :
    have hgL : mapV d φ g ≠ 0 := by
      intro h0; apply hg; ext m
      exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm)
    mapDiv φ (divHom d g hg) = divHom d (mapV d φ g) hgL := by
  intro hgL
  exact specDiv_divHom_primitive (R := F) (K := F) φ g hgL

theorem mapPt_eq_specPt (φ : F →+* L) (P : QfPoint F) :
    mapPt φ P = specPt F φ P := by
  induction P using Quotient.inductionOn with
  | h t =>
    have hred : φ t.x ≠ 0 ∨ φ t.y ≠ 0 ∨ φ t.z ≠ 0 := by
      rcases t.hne with h | h | h
      · exact Or.inl ((map_ne_zero_iff φ φ.injective).mpr h)
      · exact Or.inr (Or.inl ((map_ne_zero_iff φ φ.injective).mpr h))
      · exact Or.inr (Or.inr ((map_ne_zero_iff φ φ.injective).mpr h))
    have h := specPt_mkPt_primitive (R := F) (K := F) φ t.hQ hred
    exact h.symm

theorem mapDiv_ptPlace (φ : F →+* L) (P : QfPoint F) :
    mapDiv φ (Finsupp.single (ptPlace P) 1) = Finsupp.single (ptPlace (mapPt φ P)) 1 := by
  rw [mapPt_eq_specPt, mapDiv, specDiv_ptPlace (R := F) φ P]

theorem mapPic0_jEmb (φ : F →+* L) (P : QfPoint F) :
    mapPic0 φ (jEmb P) = jEmb (mapPt φ P) := by
  rw [mapPt_eq_specPt, mapPic0, specPic0_jEmb (R := F) φ P]

/-- Functoriality of PID specialization followed by field base change:
`specDiv R (ψ.comp φ) = (mapDiv ψ).comp (specDiv R φ)`. -/
theorem specDiv_comp_mapDiv {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    (φ : R →+* F) (ψ : F →+* L) (D : Div K) :
    specDiv R (ψ.comp φ) D = mapDiv ψ (specDiv R φ D) := by
  have heff : ∀ (E : Div K) (hE : 0 ≤ E),
      specEff R (ψ.comp φ) E hE = specEff F ψ (specEff R φ E hE) (specEff_nonneg (R := R) φ hE) := by
    intro E hE
    let d := (degDiv E).toNat + 3
    have hsub_comp : ∀ S : Submodule K (V d K),
        specSubspace R (ψ.comp φ) d S = specSubspace F ψ d (specSubspace R φ d S) := by
      intro S
      apply le_antisymm
      · rw [specSubspace, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        have hv_mem : mapV d φ v ∈ specSubspace R φ d S := Submodule.subset_span ⟨v, hv, rfl⟩
        exact Submodule.subset_span ⟨mapV d φ v, hv_mem, rfl⟩
      · rw [specSubspace, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        change w ∈ specSubspace R φ d S at hw
        refine Submodule.span_induction
          (p := fun w _ => mapV d ψ w ∈ specSubspace R (ψ.comp φ) d S) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨v, hv, rfl⟩
          exact Submodule.subset_span ⟨v, hv, rfl⟩
        · rw [mapV_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [mapV_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [mapV_smul]; exact Submodule.smul_mem _ _ hx
    have hdeg_eq : (degDiv (specEff R φ E hE)).toNat + 3 = d := by
      rw [degDiv_specEff (R := R) φ hE]
    have hsp_eq : specSubspace R (ψ.comp φ) d (homSpace d E) =
        specSubspace F ψ d (homSpace d (specEff R φ E hE)) := by
      rw [hsub_comp, specSubspace_homSpace_eq (R := R) φ hE le_rfl]
    have hgcd_d : gcdDiv d (specSubspace R (ψ.comp φ) d (homSpace d E))
        (specSubspace_homSpace_ne_bot (R := R) (ψ.comp φ) hE le_rfl) =
        gcdDiv d (specSubspace F ψ d (homSpace d (specEff R φ E hE)))
        (specSubspace_homSpace_ne_bot (R := F) ψ (specEff_nonneg (R := R) φ hE) (le_of_eq hdeg_eq)) := by
      congr 1
    change gcdDiv d (specSubspace R (ψ.comp φ) d (homSpace d E))
      (specSubspace_homSpace_ne_bot (R := R) (ψ.comp φ) hE le_rfl) =
      specEffAt F ψ ((degDiv (specEff R φ E hE)).toNat + 3) (specEff_nonneg (R := R) φ hE) le_rfl
    rw [hgcd_d]
    exact (specEffAt_indep (R := F) ψ (specEff_nonneg (R := R) φ hE) le_rfl (le_of_eq hdeg_eq)).symm
  have hpos := heff (divPosPart D) (divPosPart_nonneg D)
  have hneg := heff (divNegPart D) (divNegPart_nonneg D)
  have hsp_pos : mapDiv ψ (specEff R φ (divPosPart D) (divPosPart_nonneg D)) =
      specEff F ψ (specEff R φ (divPosPart D) (divPosPart_nonneg D))
        (specEff_nonneg (R := R) φ (divPosPart_nonneg D)) :=
    specDiv_of_nonneg (R := F) (K := F) ψ (specEff_nonneg (R := R) φ (divPosPart_nonneg D))
  have hsp_neg : mapDiv ψ (specEff R φ (divNegPart D) (divNegPart_nonneg D)) =
      specEff F ψ (specEff R φ (divNegPart D) (divNegPart_nonneg D))
        (specEff_nonneg (R := R) φ (divNegPart_nonneg D)) :=
    specDiv_of_nonneg (R := F) (K := F) ψ (specEff_nonneg (R := R) φ (divNegPart_nonneg D))
  calc specDiv R (ψ.comp φ) D
      = specEff R (ψ.comp φ) (divPosPart D) (divPosPart_nonneg D) -
        specEff R (ψ.comp φ) (divNegPart D) (divNegPart_nonneg D) := rfl
    _ = specEff F ψ (specEff R φ (divPosPart D) (divPosPart_nonneg D)) (specEff_nonneg (R := R) φ _) -
        specEff F ψ (specEff R φ (divNegPart D) (divNegPart_nonneg D)) (specEff_nonneg (R := R) φ _) := by
          rw [hpos, hneg]
    _ = mapDiv ψ (specEff R φ (divPosPart D) (divPosPart_nonneg D)) -
        mapDiv ψ (specEff R φ (divNegPart D) (divNegPart_nonneg D)) := by rw [← hsp_pos, ← hsp_neg]
    _ = mapDiv ψ (specEff R φ (divPosPart D) (divPosPart_nonneg D) -
        specEff R φ (divNegPart D) (divNegPart_nonneg D)) := (map_sub (mapDiv ψ) _ _).symm
    _ = mapDiv ψ (specDiv R φ D) := rfl

theorem specPic0_comp_mapPic0 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Fact ((13 : K) ≠ 0)]
    (φ : R →+* F) (ψ : F →+* L) (x : Pic0 K) :
    specPic0 R (ψ.comp φ) x = mapPic0 ψ (specPic0 R φ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hDdeg : degDiv D.1 = 0 := D.2
    have hD : (QuotientAddGroup.mk D : Pic0 K) = mkPic0 D.1 hDdeg := rfl
    rw [hD, specPic0_mkPic0 (R := R) (ψ.comp φ), specPic0_mkPic0 (R := R) φ, mapDiv_mkPic0 ψ]
    have hcongr : ∀ {A B : Div L} (hA : degDiv A = 0) (hB : degDiv B = 0),
        A = B → mkPic0 A hA = mkPic0 B hB := by rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ (specDiv_comp_mapDiv (R := R) φ ψ D.1)

theorem mapDiv_comp (φ : F →+* L) (ψ : L →+* M) (D : Div F) :
    mapDiv (ψ.comp φ) D = mapDiv ψ (mapDiv φ D) :=
  specDiv_comp_mapDiv (R := F) φ ψ D

theorem mapPic0_comp (φ : F →+* L) (ψ : L →+* M) (x : Pic0 F) :
    mapPic0 (ψ.comp φ) x = mapPic0 ψ (mapPic0 φ x) :=
  specPic0_comp_mapPic0 (R := F) φ ψ x

theorem mapDiv_id (D : Div F) : mapDiv (RingHom.id F) D = D := by
  have heff : ∀ (E : Div F) (hE : 0 ≤ E), specEff F (RingHom.id F) E hE = E := by
    intro E hE
    let d := (degDiv E).toNat + 3
    have hsp : specSubspace F (RingHom.id F) d (homSpace d E) = homSpace d E := by
      apply le_antisymm
      · rw [specSubspace, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        exact hv
      · intro v hv
        exact Submodule.subset_span ⟨v, hv, rfl⟩
    have hle : E ≤ specEff F (RingHom.id F) E hE := by
      change E ≤ gcdDiv d (specSubspace F (RingHom.id F) d (homSpace d E))
        (specSubspace_homSpace_ne_bot (R := F) (RingHom.id F) hE le_rfl)
      rw [le_gcdDiv_iff d _, hsp]
    exact (eq_of_le_of_degDiv_eq hle (degDiv_specEff (R := F) (RingHom.id F) hE).symm).symm
  calc mapDiv (RingHom.id F) D
      = specEff F (RingHom.id F) (divPosPart D) (divPosPart_nonneg D) -
        specEff F (RingHom.id F) (divNegPart D) (divNegPart_nonneg D) := rfl
    _ = divPosPart D - divNegPart D := by
        rw [heff _ (divPosPart_nonneg D), heff _ (divNegPart_nonneg D)]
    _ = D := divPosPart_sub_divNegPart D

theorem mapPic0_id (x : Pic0 F) : mapPic0 (RingHom.id F) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hDdeg : degDiv D.1 = 0 := D.2
    have hD : (QuotientAddGroup.mk D : Pic0 F) = mkPic0 D.1 hDdeg := rfl
    rw [hD, mapDiv_mkPic0 (RingHom.id F)]
    have hcongr : ∀ {A B : Div F} (hA : degDiv A = 0) (hB : degDiv B = 0),
        A = B → mkPic0 A hA = mkPic0 B hB := by rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ (mapDiv_id D.1)

end BaseChange

/-! ## Section 4: Good-Reduction Specializations (`ℚ → ZMod p` and `K13 → OK13 ⧸ 𝔮`) -/

instance fact_thirteen_ne_zero_rat : Fact ((13 : ℚ) ≠ 0) := ⟨by norm_num⟩

instance fact_thirteen_ne_zero_K13 : Fact ((13 : Stage3.K13) ≠ 0) := ⟨by decide⟩

/-- For any prime `p ≠ 13`, `(13 : ZMod p) ≠ 0`. -/
theorem fact_thirteen_ne_zero_ZMod (p : ℕ) [Fact p.Prime] (hp : p ≠ 13) :
    Fact ((13 : ZMod p) ≠ 0) := ⟨by
  intro h
  have hdvd : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp h
  have h13 : Nat.Prime 13 := by decide
  rcases h13.eq_one_or_self_of_dvd p hdvd with h1 | h13'
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp h13'⟩

/-- Good-reduction divisor specialization `Div ℚ →+ Div (ZMod p)` for any prime `p ≠ 13`. -/
noncomputable def redDiv_ZMod (p : ℕ) [Fact p.Prime] [Fact ((13 : ZMod p) ≠ 0)] :
    Div ℚ →+ Div (ZMod p) :=
  specDiv ℤ (Int.castRingHom (ZMod p))

/-- Good-reduction Jacobian specialization `Pic0 ℚ →+ Pic0 (ZMod p)` for any prime `p ≠ 13`. -/
noncomputable def redPic0_ZMod (p : ℕ) [Fact p.Prime] [Fact ((13 : ZMod p) ≠ 0)] :
    Pic0 ℚ →+ Pic0 (ZMod p) :=
  specPic0 ℤ (Int.castRingHom (ZMod p))

/-- Good-reduction rational point specialization `QfPoint ℚ → QfPoint (ZMod p)`. -/
noncomputable def redPt_ZMod (p : ℕ) [Fact p.Prime] [Fact ((13 : ZMod p) ≠ 0)] :
    QfPoint ℚ → QfPoint (ZMod p) :=
  specPt ℤ (Int.castRingHom (ZMod p))

theorem redPic0_ZMod_jEmb (p : ℕ) [Fact p.Prime] [Fact ((13 : ZMod p) ≠ 0)] (P : QfPoint ℚ) :
    redPic0_ZMod p (jEmb P) = jEmb (redPt_ZMod p P) :=
  specPic0_jEmb (R := ℤ) (Int.castRingHom (ZMod p)) P

/-- Good-reduction divisor specialization `Div K13 →+ Div k` along any `φ : OK13 →+* k`
into a field `k` with `(13 : k) ≠ 0` (covering `OK13 ⧸ 𝔮` for `13 ∉ 𝔮`, `F49`, and any
field extension thereof). -/
noncomputable def redDiv_OK13 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : Div Stage3.K13 →+ Div k :=
  specDiv Stage3.OK13 φ

/-- Good-reduction Jacobian specialization `Pic0 K13 →+ Pic0 k` along any `φ : OK13 →+* k`
into a field `k` with `(13 : k) ≠ 0`. -/
noncomputable def redPic0_OK13 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : Pic0 Stage3.K13 →+ Pic0 k :=
  specPic0 Stage3.OK13 φ

/-- Good-reduction rational point specialization `QfPoint K13 → QfPoint k`. -/
noncomputable def redPt_OK13 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : QfPoint Stage3.K13 → QfPoint k :=
  specPt Stage3.OK13 φ

theorem redPic0_OK13_jEmb {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) (P : QfPoint Stage3.K13) :
    redPic0_OK13 φ (jEmb P) = jEmb (redPt_OK13 φ P) :=
  specPic0_jEmb (R := Stage3.OK13) φ P

/-- For any nonzero prime ideal `𝔮` of `OK13` with `(13 : OK13) ∉ 𝔮`, the residue field
`OK13 ⧸ 𝔮` satisfies `(13 : OK13 ⧸ 𝔮) ≠ 0`. -/
theorem fact_thirteen_ne_zero_OK13_quot (q : Ideal Stage3.OK13) [q.IsPrime]
    (hq13 : (13 : Stage3.OK13) ∉ q) :
    Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := ⟨by
  intro h
  have h1 : Ideal.Quotient.mk q (13 : Stage3.OK13) = 0 := by
    simpa [map_ofNat] using h
  exact hq13 (Ideal.Quotient.eq_zero_iff_mem.mp h1)⟩

/-- Good-reduction Jacobian specialization `Pic0 K13 →+ Pic0 (OK13 ⧸ 𝔮)` at any nonzero prime `𝔮`
of `OK13` not dividing `13`. -/
noncomputable def redPic0_OK13_quot (q : Ideal Stage3.OK13) [q.IsPrime] (hq_ne : q ≠ ⊥)
    (hq13 : (13 : Stage3.OK13) ∉ q) :
    letI : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
    letI : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
    letI : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q hq13
    Pic0 Stage3.K13 →+ Pic0 (Stage3.OK13 ⧸ q) :=
  letI : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
  letI : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
  letI : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q hq13
  redPic0_OK13 (Ideal.Quotient.mk q)

end Stage2
end BdmtvSplitCartan13
