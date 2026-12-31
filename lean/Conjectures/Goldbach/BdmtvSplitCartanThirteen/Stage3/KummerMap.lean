import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeF1
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.DivisorEval

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3: The `K13`-Kummer Map `phi7Hom : Pic0 ℚ →+ ZMod 7` & `T₂`-Adjunction

Constructs the global 7-descent Kummer homomorphism on `J(Q_f)(ℚ)`:
1. Universal primitivity of `F1_V6_OK13` and `F1Conj_V6_OK13` over `OK13` via a 2-coefficient
   Bézout certificate, good-reduction moving `exists_good_red_rep_OK13`, and
   `seven_dvd_valAt_evalDiv_F1_ratio`: `7 ∣ v_π(evalDiv (F₁/σ(F₁)) D)` for every `π ≁ √13`.
2. Galois anti-invariance `σ(evalDiv (F₁/σ(F₁)) D) * evalDiv (F₁/σ(F₁)) D ∈ (K13ˣ)⁷` for
   `ℚ`-divisors `D`, yielding via `K13.selmer7_anti_invariant` a well-defined homomorphism
   **`phi7Hom : Pic0 ℚ →+ ZMod 7`** with **`phi7Hom_D1 : phi7Hom (D1_pic0 ℚ) = 1`**.
3. `T₂`-adjunction over algebraically closed char-0 fields (`evalDiv_F1_ratio_pi7Div_eq_one_of_algClosed`)
   and over `K13`, proving **`phi7Hom_pi7Endo : ∀ y : Pic0 ℚ, phi7Hom (pi7Endo y) = 0`**.
-/

namespace BdmtvSplitCartan13
namespace Stage3

open scoped Classical
open Stage2

/-! ## Section 1: Primitivity of `F1_V6_OK13`, Good-Reduction Rep & Valuation Divisibility by 7 -/

/-- Integral sextic `F₁` and its Galois conjugate `σ(F₁)` in `V 6 OK13`. -/
def F1_V6_OK13 : V 6 OK13 := F1a_V6 + OK13.w • F1b_V6

def F1Conj_V6_OK13 : V 6 OK13 := F1a_V6 + (1 - OK13.w) • F1b_V6

theorem mapV_ofOK_F1_V6_OK13 : mapV 6 K13.ofOK F1_V6_OK13 = F1_V6_K13 := by
  simp only [F1_V6_OK13, F1_V6_K13, mapV_add, mapV_smul]
  congr 1
  · simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  · congr 1
    simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]

theorem mapV_ofOK_F1Conj_V6_OK13 : mapV 6 K13.ofOK F1Conj_V6_OK13 = F1Conj_V6_K13 := by
  simp only [F1Conj_V6_OK13, F1Conj_V6_K13, mapV_add, mapV_smul, map_sub, map_one]
  congr 1
  · simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  · congr 1
    simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]

theorem mapV_conj_F1_V6_OK13 : mapV 6 OK13.conj.toRingHom F1_V6_OK13 = F1Conj_V6_OK13 := by
  simp only [F1_V6_OK13, F1Conj_V6_OK13, mapV_add, mapV_smul,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, OK13.conj_w]
  congr 1
  · simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  · congr 1
    simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]

private lemma F1_bezout_P0P1_OK13 :
    (⟨88471630114031, 88471630114031⟩ : OK13) * ⟨-6150934, 3075467⟩ +
      (⟨643440912357998898, -279756918416521260⟩ : OK13) * ⟨126438, 97260⟩ = 1 := by
  decide

/-- `F1_V6_OK13` reduces to a NONZERO sextic under EVERY ring hom `φ : OK13 →+* k` into any field `k`. -/
theorem mapV_F1_V6_OK13_ne_zero {k : Type*} [Field k] (φ : OK13 →+* k) :
    mapV 6 φ F1_V6_OK13 ≠ 0 := by
  intro h0
  have hFa : mapV 6 φ (F1a_V6 (R := OK13)) = F1a_V6 := by
    simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  have hFb : mapV 6 φ (F1b_V6 (R := OK13)) = F1b_V6 := by
    simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  have hev_a : ∀ (x y z : k), qfPoly x y z = 0 → evalV 6 (F1a_V6 (R := k)) x y z = F1aPoly x y z := by
    intro x y z hQ
    simp only [F1a_V6, evalV_add, evalV_smul,
      evalV_monToV (by decide : 0 + 0 + 6 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 1 + 5 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 2 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 3 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 4 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 5 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 6 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 0 + 5 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 1 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 2 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 3 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 4 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 5 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 0 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 1 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 2 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 3 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 4 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 3 + 3 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 4 + 2 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 5 + 1 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 6 + 0 + 0 = 6) x y z hQ]
    unfold F1aPoly; ring
  have hev_b : ∀ (x y z : k), qfPoly x y z = 0 → evalV 6 (F1b_V6 (R := k)) x y z = F1bPoly x y z := by
    intro x y z hQ
    simp only [F1b_V6, evalV_add, evalV_smul,
      evalV_monToV (by decide : 0 + 0 + 6 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 1 + 5 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 2 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 3 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 4 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 5 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 0 + 6 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 0 + 5 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 1 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 2 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 3 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 4 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 1 + 5 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 0 + 4 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 1 + 3 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 2 + 2 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 3 + 1 = 6) x y z hQ,
      evalV_monToV (by decide : 2 + 4 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 3 + 3 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 4 + 2 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 5 + 1 + 0 = 6) x y z hQ,
      evalV_monToV (by decide : 6 + 0 + 0 = 6) x y z hQ]
    unfold F1bPoly; ring
  have heval : ∀ (x y z : k), qfPoly x y z = 0 →
      evalV 6 (mapV 6 φ F1_V6_OK13) x y z = F1aPoly x y z + φ OK13.w * F1bPoly x y z := by
    intro x y z hQ
    rw [F1_V6_OK13, mapV_add, mapV_smul, hFa, hFb,
      evalV_add, evalV_smul, hev_a x y z hQ, hev_b x y z hQ]
  have h1 : φ ⟨-6150934, 3075467⟩ = 0 := by
    have hQ0 : qfPoly (1 : k) 0 0 = 0 := by unfold qfPoly; ring
    have he := heval 1 0 0 hQ0
    rw [h0, evalV_zero] at he
    have hok : (⟨-6150934, 3075467⟩ : OK13) = (-6150934 : OK13) + OK13.w * (3075467 : OK13) := by decide
    rw [hok, map_add, map_mul, map_neg, map_ofNat, map_ofNat]
    have hval : F1aPoly (1 : k) 0 0 + φ OK13.w * F1bPoly (1 : k) 0 0 =
        -6150934 + φ OK13.w * 3075467 := by unfold F1aPoly F1bPoly; ring
    rw [← hval, ← he]
  have h2 : φ ⟨126438, 97260⟩ = 0 := by
    have hQ1 : qfPoly (0 : k) 1 0 = 0 := by unfold qfPoly; ring
    have he := heval 0 1 0 hQ1
    rw [h0, evalV_zero] at he
    have hok : (⟨126438, 97260⟩ : OK13) = (126438 : OK13) + OK13.w * (97260 : OK13) := by decide
    rw [hok, map_add, map_mul, map_ofNat, map_ofNat]
    have hval : F1aPoly (0 : k) 1 0 + φ OK13.w * F1bPoly (0 : k) 1 0 =
        126438 + φ OK13.w * 97260 := by unfold F1aPoly F1bPoly; ring
    rw [← hval, ← he]
  have hb := congrArg φ F1_bezout_P0P1_OK13
  rw [map_add, map_mul, map_mul, map_one, h1, h2, mul_zero, mul_zero, add_zero] at hb
  exact zero_ne_one hb

/-- `F1Conj_V6_OK13` reduces to a NONZERO sextic under EVERY ring hom `φ : OK13 →+* k` into any field `k`. -/
theorem mapV_F1Conj_V6_OK13_ne_zero {k : Type*} [Field k] (φ : OK13 →+* k) :
    mapV 6 φ F1Conj_V6_OK13 ≠ 0 := by
  have hcomp : mapV 6 φ F1Conj_V6_OK13 = mapV 6 (φ.comp OK13.conj.toRingHom) F1_V6_OK13 := by
    rw [← mapV_conj_F1_V6_OK13]; rfl
  rw [hcomp]
  exact mapV_F1_V6_OK13_ne_zero (φ.comp OK13.conj.toRingHom)

/-- Wrapper for residue field `OK13 ⧸ q` with a single canonical `Field` instance (zero diamonds!). -/
def ResFieldOK13 (q : Ideal OK13) [q.IsMaximal] : Type := OK13 ⧸ q

noncomputable instance (q : Ideal OK13) [q.IsMaximal] : Field (ResFieldOK13 q) :=
  Ideal.Quotient.field q

noncomputable def mkResFieldOK13 (q : Ideal OK13) [q.IsMaximal] : OK13 →+* ResFieldOK13 q :=
  Ideal.Quotient.mk q

theorem mkResFieldOK13_surjective (q : Ideal OK13) [q.IsMaximal] :
    Function.Surjective (mkResFieldOK13 q) :=
  Ideal.Quotient.mk_surjective

theorem ker_mkResFieldOK13 (q : Ideal OK13) [q.IsMaximal] :
    RingHom.ker (mkResFieldOK13 q) = q := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Good-reduction moving lemma over `OK13`: for any `x : Pic0 K13`, surjective `φ : OK13 →+* k`,
and finite `S_k : Finset (Place k)`, there exist effective `D_A, D_B : Stage2.Div K13` of equal
degree representing `x = [D_B - D_A]` whose reductions mod `φ` avoid `S_k`! -/
theorem exists_good_red_rep_OK13 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) (hφ_surj : Function.Surjective φ)
    (x : Pic0 K13) (S_k : Finset (Place k)) :
    ∃ (D_A D_B : Stage2.Div K13) (_ : 0 ≤ D_A) (_ : 0 ≤ D_B) (hdeg : degDiv D_A = degDiv D_B),
      x = mkPic0 (D_B - D_A) (by rw [map_sub, hdeg, sub_self]) ∧
      (∀ v ∈ S_k, redDiv_OK13 φ D_A v = 0) ∧ (∀ v ∈ S_k, redDiv_OK13 φ D_B v = 0) := by
  have hlift : ∀ {d : ℕ} {S : Submodule K13 (V d K13)} {w : V d k},
      w ∈ specSubspace OK13 φ d S →
      ∃ vOK : V d OK13, mapV d K13.ofOK vOK ∈ S ∧ mapV d φ vOK = w := by
    intro d S w hw
    refine Submodule.span_induction (p := fun w _ =>
        ∃ vOK : V d OK13, mapV d K13.ofOK vOK ∈ S ∧ mapV d φ vOK = w) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · exact ⟨0, by rw [mapV_zero]; exact Submodule.zero_mem S, mapV_zero d φ⟩
    · rintro x y _ _ ⟨vx, hvx, rfl⟩ ⟨vy, hvy, rfl⟩
      exact ⟨vx + vy, by rw [mapV_add]; exact Submodule.add_mem S hvx hvy, mapV_add d φ vx vy⟩
    · rintro c x _ ⟨vx, hvx, rfl⟩
      obtain ⟨r, rfl⟩ := hφ_surj c
      exact ⟨r • vx, by rw [mapV_smul]; exact Submodule.smul_mem S (K13.ofOK r) hvx,
        mapV_smul d φ r vx⟩
  obtain ⟨E, hE_nn, hE_deg, hx⟩ := exists_eff_deg3_rep x
  let E0 : Stage2.Div K13 := 3 • Finsupp.single (Place.inf .P0) 1
  have hE0_nn : 0 ≤ E0 := smul_nonneg (by norm_num) (Finsupp.single_nonneg.mpr (by norm_num))
  have hE0_deg : degDiv E0 = 3 := by simp [E0, degDiv_single, placeDeg]
  let E_bar := redDiv_OK13 φ E
  let E0_bar := redDiv_OK13 φ E0
  have hEb_nn : 0 ≤ E_bar := by
    rw [show E_bar = redDiv_OK13 φ E from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE_nn]
    exact specEff_nonneg (R := OK13) φ hE_nn
  have hEb_deg : degDiv E_bar = 3 := by
    rw [show E_bar = redDiv_OK13 φ E from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE_nn,
      degDiv_specEff (R := OK13) φ hE_nn, hE_deg]
  have hE0b_nn : 0 ≤ E0_bar := by
    rw [show E0_bar = redDiv_OK13 φ E0 from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE0_nn]
    exact specEff_nonneg (R := OK13) φ hE0_nn
  have hE0b_deg : degDiv E0_bar = 3 := by
    rw [show E0_bar = redDiv_OK13 φ E0 from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE0_nn,
      degDiv_specEff (R := OK13) φ hE0_nn, hE0_deg]
  let d : ℕ := (∑ v ∈ S_k, placeDeg v) + 6
  have hd_bar : (degDiv E_bar).toNat + (∑ v ∈ S_k, placeDeg v) + 7 ≤ 4 * d := by
    rw [hEb_deg]; dsimp only [d]; omega
  have hd0_bar : (degDiv E0_bar).toNat + (∑ v ∈ S_k, placeDeg v) + 7 ≤ 4 * d := by
    rw [hE0b_deg]; dsimp only [d]; omega
  obtain ⟨g_bar, hg_bar, hg_bar_mem, hg_bar_av⟩ := exists_avoiding_homSpace hEb_nn S_k d hd_bar
  obtain ⟨h_bar, hh_bar, hh_bar_mem, hh_bar_av⟩ := exists_avoiding_homSpace hE0b_nn S_k d hd0_bar
  have hspE : specSubspace OK13 φ d (homSpace d E) = homSpace d E_bar := by
    rw [show E_bar = redDiv_OK13 φ E from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE_nn]
    exact specSubspace_homSpace_eq (R := OK13) φ hE_nn (by rw [hE_deg]; dsimp only [d]; omega)
  have hspE0 : specSubspace OK13 φ d (homSpace d E0) = homSpace d E0_bar := by
    rw [show E0_bar = redDiv_OK13 φ E0 from rfl, redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE0_nn]
    exact specSubspace_homSpace_eq (R := OK13) φ hE0_nn (by rw [hE0_deg]; dsimp only [d]; omega)
  obtain ⟨gOK, hgK_mem, hg_eq⟩ := hlift (hspE.symm ▸ hg_bar_mem)
  obtain ⟨hOK, hhK_mem, hh_eq⟩ := hlift (hspE0.symm ▸ hh_bar_mem)
  have hg_red : mapV d φ gOK ≠ 0 := by rwa [hg_eq]
  have hh_red : mapV d φ hOK ≠ 0 := by rwa [hh_eq]
  have hgK : mapV d K13.ofOK gOK ≠ 0 := fun h0 => hg_red (by
    ext r; have hr := congrFun h0 r
    have hgr : gOK r = 0 := K13.ofOK_injective (hr.trans (map_zero _).symm)
    simp [mapV, hgr])
  have hhK : mapV d K13.ofOK hOK ≠ 0 := fun h0 => hh_red (by
    ext r; have hr := congrFun h0 r
    have hhr : hOK r = 0 := K13.ofOK_injective (hr.trans (map_zero _).symm)
    simp [mapV, hhr])
  let D_A : Stage2.Div K13 := divHom d (mapV d K13.ofOK gOK) hgK - E
  let D_B : Stage2.Div K13 := divHom d (mapV d K13.ofOK hOK) hhK - E0
  have hDA_nn : 0 ≤ D_A := sub_nonneg.mpr ((mem_homSpace_iff.mp hgK_mem) hgK)
  have hDB_nn : 0 ≤ D_B := sub_nonneg.mpr ((mem_homSpace_iff.mp hhK_mem) hhK)
  have hdeg : degDiv D_A = degDiv D_B := by
    simp only [D_A, D_B, map_sub, degDiv_divHom, hE_deg, hE0_deg]
  have hredDA : redDiv_OK13 φ D_A = divHom d g_bar hg_bar - E_bar := by
    have hsp := specDiv_divHom_primitive (R := OK13) (K := K13) φ gOK hg_red
    have hcongr : ∀ {u v : V d k} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
        divHom d u hu = divHom d v hv := by rintro _ _ _ _ rfl; rfl
    change redDiv_OK13 φ (divHom d (mapV d K13.ofOK gOK) hgK - E) = _
    rw [map_sub]
    change specDiv OK13 φ (divHom d (mapV d (algebraMap OK13 K13) gOK) _) - E_bar = _
    rw [hsp, hcongr hg_red hg_bar hg_eq]
  have hredDB : redDiv_OK13 φ D_B = divHom d h_bar hh_bar - E0_bar := by
    have hsp := specDiv_divHom_primitive (R := OK13) (K := K13) φ hOK hh_red
    have hcongr : ∀ {u v : V d k} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
        divHom d u hu = divHom d v hv := by rintro _ _ _ _ rfl; rfl
    change redDiv_OK13 φ (divHom d (mapV d K13.ofOK hOK) hhK - E0) = _
    rw [map_sub]
    change specDiv OK13 φ (divHom d (mapV d (algebraMap OK13 K13) hOK) _) - E0_bar = _
    rw [hsp, hcongr hh_red hh_bar hh_eq]
  refine ⟨D_A, D_B, hDA_nn, hDB_nn, hdeg, ?_, fun v hv => by rw [hredDA]; exact hg_bar_av v hv,
    fun v hv => by rw [hredDB]; exact hh_bar_av v hv⟩
  have hdiff : D_B - D_A = (E - E0) +
      (divHom d (mapV d K13.ofOK hOK) hhK - divHom d (mapV d K13.ofOK gOK) hgK) := by
    dsimp only [D_A, D_B]; abel
  have hprin : mkPic0 (divHom d (mapV d K13.ofOK hOK) hhK - divHom d (mapV d K13.ofOK gOK) hgK)
      (by rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) = 0 :=
    divHom_sub_mem_Prin d _ _ hhK hgK
  have hmk : ∀ {A B : Stage2.Div K13} (hA : degDiv A = 0) (hB : degDiv B = 0),
      A = B → mkPic0 A hA = mkPic0 B hB := by rintro _ _ _ _ rfl; rfl
  have hadd : mkPic0 (E - E0) (by rw [map_sub, hE_deg, hE0_deg, sub_self]) +
      mkPic0 (divHom d (mapV d K13.ofOK hOK) hhK - divHom d (mapV d K13.ofOK gOK) hgK)
        (by rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) =
      mkPic0 (D_B - D_A) (by rw [map_sub, hdeg, sub_self]) := by
    change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add]
    exact hmk _ _ hdiff.symm
  rw [hx, ← add_zero (mkPic0 (E - E0) _), ← hprin]
  exact hadd

theorem evalDiv_F1_ratio_ne_zero {D : Stage2.Div K13}
    (hdisj : Disjoint D.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support) :
    evalDiv F1_ratio_K13 D ≠ 0 := by
  unfold evalDiv
  refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ ?_
  apply normRes_ne_zero
  have h0 : (divFuncRaw F1_ratio_K13) v = 0 := by
    rw [divFuncRaw_F1_ratio, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv), mul_zero]
  simpa [divFuncRaw_apply] using h0

/-- Helper: `evalDiv F1_ratio_K13` changes by a 7th power in `K13ˣ` under linear equivalence! -/
theorem evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq {D1 D2 : Stage2.Div K13}
    (hD1 : degDiv D1 = 0) (hD2 : degDiv D2 = 0)
    (hdisj1 : Disjoint D1.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support)
    (hdisj2 : Disjoint D2.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support)
    (hpic : mkPic0 D1 hD1 = mkPic0 D2 hD2) :
    ∃ z : K13, z ≠ 0 ∧
      evalDiv F1_ratio_K13 D1 = evalDiv F1_ratio_K13 D2 * z ^ 7 := by
  have hsub0 : mkPic0 (D1 - D2) (by rw [map_sub, hD1, hD2, sub_self]) = 0 := by
    have h1 : mkPic0 D1 hD1 - mkPic0 D2 hD2 = 0 := sub_eq_zero.mpr hpic
    change QuotientAddGroup.mk (⟨D1, hD1⟩ : Div0 K13) - QuotientAddGroup.mk (⟨D2, hD2⟩ : Div0 K13) = 0 at h1
    rwa [← QuotientAddGroup.mk_sub] at h1
  obtain ⟨f, hf⟩ := (mkPic0_eq_zero_iff (by rw [map_sub, hD1, hD2, sub_self])).mp hsub0
  have hord0 : ∀ {X : Stage2.Div K13},
      Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
      ∀ v ∈ X.support, ordAt v F1_ratio_K13 = 0 := fun hX v hv => by
    have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv), mul_zero] at h1
    exact h1
  have hdisj_f : Disjoint (divFuncRaw f).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [hf, Finset.disjoint_left]
    intro v hvf hvC
    have h1 : v ∈ D1.support ∨ v ∈ D2.support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hvf
      by_contra hnot; push Not at hnot
      rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hvf
      exact hvf rfl
    rcases h1 with h1 | h2
    · exact Finset.disjoint_left.mp hdisj1 h1 hvC
    · exact Finset.disjoint_left.mp hdisj2 h2 hvC
  have hD1_eq : D1 = D2 + divFuncRaw f := by rw [hf]; abel
  have hf_ne : evalDiv f (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) ≠ 0 := by
    unfold evalDiv
    refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ ?_
    apply normRes_ne_zero
    have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_f hv)
    simpa [divFuncRaw_apply] using h0
  refine ⟨evalDiv f (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK), hf_ne, ?_⟩
  conv_lhs => rw [hD1_eq]
  rw [evalDiv_add F1_ratio_K13 (hord0 hdisj2) (hord0 hdisj_f),
    weil_reciprocity_pow7 divFuncRaw_F1_ratio hdisj_f]

/-- **Key Valuation Divisibility Theorem**:
For EVERY `D : Stage2.Div K13` of degree `0` disjoint from `C₁ - C₂`, and EVERY prime `π ≁ √13`
of `OK13`, `(7 : ℤ) ∣ K13.valAt π (evalDiv F1_ratio_K13 D)`! -/
theorem seven_dvd_valAt_evalDiv_F1_ratio {D : Stage2.Div K13} (hD : degDiv D = 0)
    (hdisj : Disjoint D.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support)
    {π : OK13} (hπ : Prime π) (hπ13 : ¬ Associated π OK13.sqrt13) :
    (7 : ℤ) ∣ K13.valAt π (evalDiv F1_ratio_K13 D) := by
  let q : Ideal OK13 := Ideal.span ({π} : Set OK13)
  have hq_prime : q.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hq_ne : q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ.ne_zero
  have : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne hq_prime
  have : Fact ((13 : ResFieldOK13 q) ≠ 0) :=
    fact_thirteen_ne_zero_OK13_quot q (thirteen_notMem_span_prime hπ hπ13)
  let φ : OK13 →+* ResFieldOK13 q := mkResFieldOK13 q
  have hF1_bar : mapV 6 φ F1_V6_OK13 ≠ 0 := mapV_F1_V6_OK13_ne_zero φ
  have hF1c_bar : mapV 6 φ F1Conj_V6_OK13 ≠ 0 := mapV_F1Conj_V6_OK13_ne_zero φ
  let S_k : Finset (Place (ResFieldOK13 q)) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪
      (divHom 6 (mapV 6 φ F1_V6_OK13) hF1_bar).support ∪
      (divHom 6 (mapV 6 φ F1Conj_V6_OK13) hF1c_bar).support
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdegAB, hpic, hDA_av, hDB_av⟩ :=
    exists_good_red_rep_OK13 φ (mkResFieldOK13_surjective q) (mkPic0 D hD) S_k
  have hval_zero : ∀ {E : Stage2.Div K13} (hE : 0 ≤ E), (∀ v ∈ S_k, redDiv_OK13 φ E v = 0) →
      K13.valAt π (evalDiv F1_ratio_K13 E) = 0 := by
    intro E hE hE_av
    have hinf_bar : ∀ p : InfPlace, redDiv_OK13 φ E (Place.inf p) = 0 := fun p =>
      hE_av (Place.inf p) (by cases p <;> simp [S_k])
    have hdisjA_bar : Disjoint (redDiv_OK13 φ E).support
        (divHom 6 (mapV 6 φ F1_V6_OK13) hF1_bar).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_k, hv]))
    have hdisjB_bar : Disjoint (redDiv_OK13 φ E).support
        (divHom 6 (mapV 6 φ F1Conj_V6_OK13) hF1c_bar).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_k, hv]))
    have h0 := valAt_evalDiv_divHomRatio_eq_zero hπ φ (mkResFieldOK13_surjective q)
      (ker_mkResFieldOK13 q) hE hF1_bar hF1c_bar hinf_bar hdisjA_bar hdisjB_bar
    dsimp only at h0
    have hratio : toFuncFieldUnit 6 (mapV 6 K13.ofOK F1_V6_OK13) (by
        rw [mapV_ofOK_F1_V6_OK13]; exact F1_V6_K13_ne_zero) /
        toFuncFieldUnit 6 (mapV 6 K13.ofOK F1Conj_V6_OK13) (by
        rw [mapV_ofOK_F1Conj_V6_OK13]; exact F1Conj_V6_K13_ne_zero) = F1_ratio_K13 := by
      ext
      change toFuncField 6 (mapV 6 K13.ofOK F1_V6_OK13) /
          toFuncField 6 (mapV 6 K13.ofOK F1Conj_V6_OK13) =
        toFuncField 6 F1_V6_K13 / toFuncField 6 F1Conj_V6_K13
      rw [mapV_ofOK_F1_V6_OK13, mapV_ofOK_F1Conj_V6_OK13]
    rwa [hratio] at h0
  have hvA : K13.valAt π (evalDiv F1_ratio_K13 D_A) = 0 := hval_zero hDA_nn hDA_av
  have hvB : K13.valAt π (evalDiv F1_ratio_K13 D_B) = 0 := hval_zero hDB_nn hDB_av
  have hdisj_eff : ∀ {E : Stage2.Div K13} (hE : 0 ≤ E), (∀ v ∈ S_k, redDiv_OK13 φ E v = 0) →
      Disjoint E.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    intro E hE hE_av
    have hdisjA_bar : Disjoint (redDiv_OK13 φ E).support
        (divHom 6 (mapV 6 φ F1_V6_OK13) hF1_bar).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_k, hv]))
    have hdisjB_bar : Disjoint (redDiv_OK13 φ E).support
        (divHom 6 (mapV 6 φ F1Conj_V6_OK13) hF1c_bar).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_k, hv]))
    have hred1 : redDiv_OK13 φ (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero) =
        divHom 6 (mapV 6 φ F1_V6_OK13) hF1_bar := by
      have h := specDiv_divHom_primitive (R := OK13) (K := K13) φ F1_V6_OK13 hF1_bar
      have hcongr : ∀ {u v : V 6 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 6 u hu = divHom 6 v hv := by rintro _ _ _ _ rfl; rfl
      have hdv : divHom 6 F1_V6_K13 F1_V6_K13_ne_zero =
          divHom 6 (mapV 6 (algebraMap OK13 K13) F1_V6_OK13)
            (by change mapV 6 K13.ofOK F1_V6_OK13 ≠ 0; rw [mapV_ofOK_F1_V6_OK13]; exact F1_V6_K13_ne_zero) :=
        hcongr _ _ mapV_ofOK_F1_V6_OK13.symm
      rw [hdv]; exact h
    have hred2 : redDiv_OK13 φ (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero) =
        divHom 6 (mapV 6 φ F1Conj_V6_OK13) hF1c_bar := by
      have h := specDiv_divHom_primitive (R := OK13) (K := K13) φ F1Conj_V6_OK13 hF1c_bar
      have hcongr : ∀ {u v : V 6 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 6 u hu = divHom 6 v hv := by rintro _ _ _ _ rfl; rfl
      have hdv : divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero =
          divHom 6 (mapV 6 (algebraMap OK13 K13) F1Conj_V6_OK13)
            (by change mapV 6 K13.ofOK F1Conj_V6_OK13 ≠ 0; rw [mapV_ofOK_F1Conj_V6_OK13]; exact F1Conj_V6_K13_ne_zero) :=
        hcongr _ _ mapV_ofOK_F1Conj_V6_OK13.symm
      rw [hdv]; exact h
    have hd1 : Disjoint E.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support :=
      disjoint_upstairs_of_redDiv_OK13 (k := ResFieldOK13 q) φ hE
        (divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero) (by rw [hred1]; exact hdisjA_bar)
    have hd2 : Disjoint E.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support :=
      disjoint_upstairs_of_redDiv_OK13 (k := ResFieldOK13 q) φ hE
        (divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero) (by rw [hred2]; exact hdisjB_bar)
    rw [Finset.disjoint_left]
    intro v hvE hvC
    have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
      have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h1
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    have h01 : divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd1 hvE)
    have h02 : divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd2 hvE)
    rw [h01, h02, sub_self] at h7
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  have hdisjA := hdisj_eff hDA_nn hDA_av
  have hdisjB := hdisj_eff hDB_nn hDB_av
  have hdisjAB : Disjoint (D_B - D_A).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [Finset.disjoint_left]; intro v hvAB hvC
    have h1 : v ∈ D_B.support ∨ v ∈ D_A.support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hvAB
      by_contra hnot; push Not at hnot
      rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hvAB
      exact hvAB rfl
    rcases h1 with hB | hA
    · exact Finset.disjoint_left.mp hdisjB hB hvC
    · exact Finset.disjoint_left.mp hdisjA hA hvC
  obtain ⟨z, hz, heq⟩ := evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq hD
    (by rw [map_sub, hdegAB, sub_self]) hdisj hdisjAB hpic
  have hord0 : ∀ {X : Stage2.Div K13},
      Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
      ∀ v ∈ X.support, ordAt v F1_ratio_K13 = 0 := fun hX v hv => by
    have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv), mul_zero] at h1
    exact h1
  have hprod : evalDiv F1_ratio_K13 (D_B - D_A) * evalDiv F1_ratio_K13 D_A =
      evalDiv F1_ratio_K13 D_B := by
    rw [← evalDiv_add F1_ratio_K13 (hord0 hdisjAB) (hord0 hdisjA), sub_add_cancel]
  have hvAB : K13.valAt π (evalDiv F1_ratio_K13 (D_B - D_A)) = 0 := by
    have h1 := congrArg (K13.valAt π) hprod
    rw [K13.valAt_mul hπ (evalDiv_F1_ratio_ne_zero hdisjAB) (evalDiv_F1_ratio_ne_zero hdisjA),
      hvA, hvB, add_zero] at h1
    exact h1
  rw [heq, K13.valAt_mul hπ (evalDiv_F1_ratio_ne_zero hdisjAB) (pow_ne_zero 7 hz),
    K13.valAt_pow hπ hz 7, hvAB, zero_add]
  exact dvd_mul_right 7 _

/-! ## Section 2: Anti-Invariance, Uniqueness Mod 7, and `phi7Hom : Pic0 ℚ →+ ZMod 7` -/

/-- Canonical embedding `ℚ →+* K13`. -/
def ratToK13 : ℚ →+* K13 := Rat.castHom K13

theorem sigma_comp_ratToK13 : K13.sigma.toRingHom.comp ratToK13 = ratToK13 := by
  ext q; apply K13.ext
  · change (K13.sigma (q : K13)).a = (q : K13).a; simp [K13.sigma]
  · change (K13.sigma (q : K13)).b = (q : K13).b; simp [K13.sigma]

/-- Rational norm form `N(F₁) = F₁ · σ(F₁) ∈ V 12 ℚ`. -/
def NF1_V12_rat : V 12 ℚ :=
  mulV 6 6 F1a_V6 F1a_V6 + mulV 6 6 F1a_V6 F1b_V6 - (3 : ℚ) • mulV 6 6 F1b_V6 F1b_V6

theorem mapV_ratToK13_NF1 :
    mapV 12 ratToK13 NF1_V12_rat = mulV 6 6 F1_V6_K13 F1Conj_V6_K13 := by
  have hFa : mapV 6 ratToK13 (F1a_V6 (R := ℚ)) = F1a_V6 := by
    simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  have hFb : mapV 6 ratToK13 (F1b_V6 (R := ℚ)) = F1b_V6 := by
    simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]
  have hw_mul : K13.ofOK OK13.w * (1 - K13.ofOK OK13.w) = (-3 : K13) := by
    have hsq : K13.ofOK OK13.w ^ 2 = K13.ofOK OK13.w + 3 := by
      rw [← map_pow, OK13.w_sq, map_add, map_ofNat]
    linear_combination -hsq
  have hcomm_ab : mulV 6 6 (F1b_V6 (R := K13)) F1a_V6 = mulV 6 6 F1a_V6 F1b_V6 := by
    have h := mulV_comm 6 6 (F1b_V6 (R := K13)) F1a_V6
    simpa [castV] using h
  have hrhs : mulV 6 6 F1_V6_K13 F1Conj_V6_K13 =
      mulV 6 6 F1a_V6 F1a_V6 + mulV 6 6 F1a_V6 F1b_V6 - (3 : K13) • mulV 6 6 F1b_V6 F1b_V6 := by
    unfold F1_V6_K13 F1Conj_V6_K13
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hcomm_ab]
    funext m
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((mulV 6 6) (F1b_V6 (R := K13))) F1b_V6 m * hw_mul
  rw [hrhs]
  unfold NF1_V12_rat
  have hsub : ∀ u v : V 12 ℚ, mapV 12 ratToK13 (u - v) = mapV 12 ratToK13 u - mapV 12 ratToK13 v :=
    fun u v => by funext m; simp [mapV]
  rw [hsub, mapV_add, mapV_smul]
  have hmv : ∀ u v : V 6 ℚ, mapV 12 ratToK13 (mulV 6 6 u v) = mulV 6 6 (mapV 6 ratToK13 u) (mapV 6 ratToK13 v) :=
    fun u v => mapV_mulV ratToK13 u v
  rw [hmv, hmv, hmv, hFa, hFb]
  simp only [map_ofNat]

theorem NF1_V12_rat_ne_zero : NF1_V12_rat ≠ 0 := fun h0 => by
  have h1 := congrArg (mapV 12 ratToK13) h0
  rw [mapV_ratToK13_NF1, mapV_zero] at h1
  exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero h1

theorem mapV_sigma_F1Conj_V6 :
    mapV 6 K13.sigma.toRingHom F1Conj_V6_K13 = F1_V6_K13 := by
  rw [← mapV_sigma_F1_V6]
  funext m
  change K13.sigma (K13.sigma (F1_V6_K13 m)) = F1_V6_K13 m
  exact K13.sigma_sigma _

/-- Anti-invariance on `ℚ`-divisors: `σ(evalDiv F₁/σ(F₁) (mapDiv ι D)) * evalDiv F₁/σ(F₁) (mapDiv ι D) ∈ (K13ˣ)⁷`. -/
theorem sigma_mul_self_evalDiv_F1_ratio {D : Stage2.Div ℚ} (hD : degDiv D = 0)
    (hdisj : Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support) :
    ∃ z : K13, z ≠ 0 ∧
      K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 D)) *
        evalDiv F1_ratio_K13 (mapDiv ratToK13 D) = z ^ 7 := by
  let S_rat : Finset (Place ℚ) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪ (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdegAB, hpic, hDA_av, hDB_av⟩ :=
    exists_disjoint_rep (mkPic0 D hD) S_rat
  have hanti_eff : ∀ {E : Stage2.Div ℚ} (hE : 0 ≤ E), (∀ v ∈ S_rat, E v = 0) →
      Disjoint (mapDiv ratToK13 E).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support ∧
      K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 E)) *
        evalDiv F1_ratio_K13 (mapDiv ratToK13 E) = 1 := by
    intro E hE hE_av
    have hinf_rat : ∀ p : InfPlace, E (Place.inf p) = 0 := fun p =>
      hE_av (Place.inf p) (by cases p <;> simp [S_rat])
    have hdisjN_rat : Disjoint E.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_rat, hv]))
    have hEK_nn : 0 ≤ mapDiv ratToK13 E := by
      rw [mapDiv, specDiv_of_nonneg (R := ℚ) ratToK13 hE]; exact specEff_nonneg (R := ℚ) ratToK13 hE
    have hinf_K : ∀ p : InfPlace, mapDiv ratToK13 E (Place.inf p) = 0 :=
      mapDiv_inf_eq_zero_of_affine ratToK13 hE hinf_rat
    have hdisjN_K := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hE hdisjN_rat
    have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
      rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
    have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
      have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
      rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
        divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
    have hdisj1 : Disjoint (mapDiv ratToK13 E).support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support := by
      rw [Finset.disjoint_left]; intro v hvE hv1
      have h0 : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne v = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjN_K hvE)
      rw [hdiv_prod, Finsupp.add_apply] at h0
      have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
      have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
      simp only [Finsupp.zero_apply] at ha hb
      exact (Finsupp.mem_support_iff.mp hv1) (by omega)
    have hdisj2 : Disjoint (mapDiv ratToK13 E).support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support := by
      rw [Finset.disjoint_left]; intro v hvE hv2
      have h0 : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne v = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjN_K hvE)
      rw [hdiv_prod, Finsupp.add_apply] at h0
      have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
      have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
      simp only [Finsupp.zero_apply] at ha hb
      exact (Finsupp.mem_support_iff.mp hv2) (by omega)
    have hdisjC : Disjoint (mapDiv ratToK13 E).support
        (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
      rw [Finset.disjoint_left]; intro v hvE hvC
      have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
          divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
        have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
        rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h1
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
        linarith
      rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj1 hvE),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj2 hvE), sub_self] at h7
      exact (Finsupp.mem_support_iff.mp hvC) (by omega)
    refine ⟨hdisjC, ?_⟩
    have hsig := map_evalDiv_divHomRatio K13.sigma.toRingHom F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
      hEK_nn hinf_K hdisj1 hdisj2
    have hfixE : mapDiv K13.sigma.toRingHom (mapDiv ratToK13 E) = mapDiv ratToK13 E := by
      rw [← mapDiv_comp, sigma_comp_ratToK13]
    have hinv_ratio : toFuncFieldUnit 6 (mapV 6 K13.sigma.toRingHom F1_V6_K13) (by
          rw [mapV_sigma_F1_V6]; exact F1Conj_V6_K13_ne_zero) /
        toFuncFieldUnit 6 (mapV 6 K13.sigma.toRingHom F1Conj_V6_K13) (by
          rw [mapV_sigma_F1Conj_V6]; exact F1_V6_K13_ne_zero) = F1_ratio_K13⁻¹ := by
      ext
      simp only [Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
      change toFuncField 6 (mapV 6 K13.sigma.toRingHom F1_V6_K13) /
          toFuncField 6 (mapV 6 K13.sigma.toRingHom F1Conj_V6_K13) =
        (toFuncField 6 F1_V6_K13 / toFuncField 6 F1Conj_V6_K13)⁻¹
      rw [mapV_sigma_F1_V6, mapV_sigma_F1Conj_V6, inv_div]
    have hsig' : K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 E)) =
        evalDiv F1_ratio_K13⁻¹ (mapDiv ratToK13 E) := by
      dsimp only at hsig
      change K13.sigma.toRingHom (evalDiv F1_ratio_K13 (mapDiv ratToK13 E)) = _
      rw [show F1_ratio_K13 = toFuncFieldUnit 6 F1_V6_K13 F1_V6_K13_ne_zero /
          toFuncFieldUnit 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero from rfl]
      rw [hsig, hfixE, hinv_ratio]; rfl
    rw [hsig']
    have hord_E : ∀ v ∈ (mapDiv ratToK13 E).support, ordAt v F1_ratio_K13 = 0 := fun v hv => by
      have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjC hv), mul_zero] at h1
      exact h1
    have hord_inv : ∀ v ∈ (mapDiv ratToK13 E).support, ordAt v F1_ratio_K13⁻¹ = 0 := fun v hv => by
      rw [ordAt_inv, hord_E v hv, neg_zero]
    rw [← evalDiv_mul F1_ratio_K13⁻¹ F1_ratio_K13 hord_inv hord_E, inv_mul_cancel]
    simp [evalDiv, normRes_one]
  obtain ⟨hdisjA, hantiA⟩ := hanti_eff hDA_nn hDA_av
  obtain ⟨hdisjB, hantiB⟩ := hanti_eff hDB_nn hDB_av
  have hdisjAB : Disjoint (mapDiv ratToK13 (D_B - D_A)).support
      (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [map_sub, Finset.disjoint_left]; intro v hvAB hvC
    have h1 : v ∈ (mapDiv ratToK13 D_B).support ∨ v ∈ (mapDiv ratToK13 D_A).support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hvAB
      by_contra hnot; push Not at hnot
      rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hvAB
      exact hvAB rfl
    rcases h1 with hB | hA
    · exact Finset.disjoint_left.mp hdisjB hB hvC
    · exact Finset.disjoint_left.mp hdisjA hA hvC
  have hpicK : mkPic0 (mapDiv ratToK13 D) (by rw [degDiv_mapDiv, hD]) =
      mkPic0 (mapDiv ratToK13 (D_B - D_A)) (by rw [degDiv_mapDiv, map_sub, hdegAB, sub_self]) := by
    rw [← mapDiv_mkPic0 (hD := hD), ← mapDiv_mkPic0 (hD := by rw [map_sub, hdegAB, sub_self]), hpic]
  obtain ⟨w, hw, heq⟩ := evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq
    (by rw [degDiv_mapDiv, hD]) (by rw [degDiv_mapDiv, map_sub, hdegAB, sub_self]) hdisj hdisjAB hpicK
  have hord0 : ∀ {X : Stage2.Div K13},
      Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
      ∀ v ∈ X.support, ordAt v F1_ratio_K13 = 0 := fun hX v hv => by
    have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv), mul_zero] at h1
    exact h1
  have hprod : evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A)) *
      evalDiv F1_ratio_K13 (mapDiv ratToK13 D_A) = evalDiv F1_ratio_K13 (mapDiv ratToK13 D_B) := by
    rw [← evalDiv_add F1_ratio_K13 (hord0 hdisjAB) (hord0 hdisjA), ← map_add, sub_add_cancel]
  have hantiAB : K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) *
      evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A)) = 1 := by
    have h1 := congrArg (fun t => K13.sigma t * t) hprod
    simp only [map_mul] at h1
    have h2 : (K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) *
        evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) *
        (K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 D_A)) *
        evalDiv F1_ratio_K13 (mapDiv ratToK13 D_A)) =
        K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 D_B)) *
        evalDiv F1_ratio_K13 (mapDiv ratToK13 D_B) := by linear_combination h1
    rw [hantiA, hantiB, mul_one] at h2
    exact h2
  have hsig_w : K13.sigma w ≠ 0 := fun h0 => hw (K13.sigma.injective (h0.trans (map_zero _).symm))
  refine ⟨K13.sigma w * w, mul_ne_zero hsig_w hw, ?_⟩
  rw [heq, map_mul, map_pow]
  calc K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) * K13.sigma w ^ 7 *
        (evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A)) * w ^ 7)
      = (K13.sigma (evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) *
          evalDiv F1_ratio_K13 (mapDiv ratToK13 (D_B - D_A))) * (K13.sigma w * w) ^ 7 := by ring
    _ = (K13.sigma w * w) ^ 7 := by rw [hantiAB, one_mul]

/-- Uniqueness of the `ZMod 7` exponent of `ε₁₃` modulo 7th powers in `K13ˣ`. -/
theorem eps13_pow_eq_pow7_unique {k1 k2 : ZMod 7} {y1 y2 : K13} (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (heq : (K13.ofOK OK13.eps13) ^ k1.val * y1 ^ 7 = (K13.ofOK OK13.eps13) ^ k2.val * y2 ^ 7) :
    k1 = k2 := by
  have heps_ne : K13.ofOK OK13.eps13 ≠ 0 := by rw [ne_eq, K13.ofOK_eq_zero_iff]; decide
  let A : OK13 := K13.numer y1 * (K13.denom y2 : OK13)
  let B : OK13 := K13.numer y2 * (K13.denom y1 : OK13)
  have hA : A ≠ 0 := mul_ne_zero ((K13.numer_ne_zero_iff y1).mpr hy1) (K13.denom_ok_ne_zero y2)
  have hB : B ≠ 0 := mul_ne_zero ((K13.numer_ne_zero_iff y2).mpr hy2) (K13.denom_ok_ne_zero y1)
  have hOK_eq : OK13.eps13 ^ k1.val * A ^ 7 = OK13.eps13 ^ k2.val * B ^ 7 := by
    apply K13.ofOK_injective
    have h1 : K13.ofOK A = y1 * K13.ofOK (K13.denom y1 : OK13) * K13.ofOK (K13.denom y2 : OK13) := by
      simp only [A, map_mul, K13.ofOK_numer_eq_denom_mul y1]; ring
    have h2 : K13.ofOK B = y2 * K13.ofOK (K13.denom y1 : OK13) * K13.ofOK (K13.denom y2 : OK13) := by
      simp only [B, map_mul, K13.ofOK_numer_eq_denom_mul y2]; ring
    simp only [map_mul, map_pow, h1, h2]
    linear_combination (K13.ofOK (K13.denom y1 : OK13) * K13.ofOK (K13.denom y2 : OK13)) ^ 7 * heq
  have hmult : ∀ π : OK13, Prime π → multiplicity π A = multiplicity π B := by
    intro π hπ
    have hu1 : IsUnit (OK13.eps13 ^ k1.val) := OK13.eps13Unit.isUnit.pow k1.val
    have hu2 : IsUnit (OK13.eps13 ^ k2.val) := OK13.eps13Unit.isUnit.pow k2.val
    have hmul_u : ∀ (u x : OK13), IsUnit u → multiplicity π (u * x) = multiplicity π x := by
      intro u x hu
      rcases hu with ⟨u0, rfl⟩
      have hdvd : ∀ n : ℕ, π ^ n ∣ (u0 : OK13) * x ↔ π ^ n ∣ x := fun n =>
        ⟨fun ⟨k, hk⟩ => ⟨(u0⁻¹ : OK13ˣ).val * k, by
          have := congrArg ((u0⁻¹ : OK13ˣ).val * ·) hk
          simp only [← mul_assoc, Units.inv_mul, one_mul] at this
          rw [this]; ring⟩,
         fun ⟨k, hk⟩ => ⟨(u0 : OK13) * k, by rw [hk]; ring⟩⟩
      have hfin : FiniteMultiplicity π ((u0 : OK13) * x) ↔ FiniteMultiplicity π x := by
        simp only [FiniteMultiplicity, hdvd]
      by_cases hf : FiniteMultiplicity π x
      · exact ((hfin.mpr hf).multiplicity_eq_iff).mpr
          ⟨(hdvd _).mpr (pow_multiplicity_dvd _ _),
           mt (hdvd _).mp (hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))⟩
      · rw [multiplicity_eq_zero_of_not_finiteMultiplicity (mt hfin.mp hf),
            multiplicity_eq_zero_of_not_finiteMultiplicity hf]
    have h1 := congrArg (multiplicity π) hOK_eq
    rw [hmul_u _ _ hu1, hmul_u _ _ hu2, multiplicity_pow hπ, multiplicity_pow hπ] at h1
    omega
  -- Deduce `∃ u : OK13ˣ, A = u * B` by strong induction on `(OK13.norm A).natAbs`
  have hassoc : ∀ n : ℕ, ∀ a b : OK13, (OK13.norm a).natAbs = n → a ≠ 0 → b ≠ 0 →
      (∀ π : OK13, Prime π → multiplicity π a = multiplicity π b) → ∃ u : OK13ˣ, a = (u : OK13) * b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hn ha hb hm
      by_cases hua : IsUnit a
      · have hub : IsUnit b := by
          by_contra hnb
          obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnb hb
          have hπ := irreducible_iff_prime.mp hπ_irr
          have hfb := OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit hb
          have hpos : 0 < multiplicity π b := by
            by_contra h0; have h0' : multiplicity π b = 0 := by omega
            have := hfb.not_pow_dvd_of_multiplicity_lt (show multiplicity π b < 1 by omega)
            rw [pow_one] at this; exact this hπ_dvd
          rw [← hm π hπ] at hpos
          have hdvd_a : π ∣ a := by
            have := pow_multiplicity_dvd π a
            exact dvd_trans (dvd_pow_self π (by omega)) this
          exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd_a hua)
        rcases hua with ⟨ua, rfl⟩; rcases hub with ⟨ub, rfl⟩
        exact ⟨ua * ub⁻¹, by simp⟩
      · obtain ⟨π, hπ_irr, hπ_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor hua ha
        have hπ := irreducible_iff_prime.mp hπ_irr
        have hfa := OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit ha
        have hpos_a : 0 < multiplicity π a := by
          by_contra h0; have h0' : multiplicity π a = 0 := by omega
          have := hfa.not_pow_dvd_of_multiplicity_lt (show multiplicity π a < 1 by omega)
          rw [pow_one] at this; exact this hπ_dvd_a
        have hpos_b : 0 < multiplicity π b := by rwa [← hm π hπ]
        have hπ_dvd_b : π ∣ b := dvd_trans (dvd_pow_self π (by omega)) (pow_multiplicity_dvd π b)
        rcases hπ_dvd_a with ⟨a', rfl⟩; rcases hπ_dvd_b with ⟨b', rfl⟩
        have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
        have hb' : b' ≠ 0 := right_ne_zero_of_mul hb
        have hπ2 := OK13.norm_natAbs_ge_two_of_ne_zero_of_not_isUnit hπ.ne_zero hπ.not_isUnit
        have ha'_pos : 0 < (OK13.norm a').natAbs :=
          Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (OK13.norm_ne_zero_of_ne_zero ha'))
        have hlt : (OK13.norm a').natAbs < n := by
          rw [← hn, OK13.norm_mul, Int.natAbs_mul]; nlinarith
        have hm' : ∀ q : OK13, Prime q → multiplicity q a' = multiplicity q b' := by
          intro q hq
          have h1 := hm q hq
          rw [multiplicity_mul hq (OK13.finiteMultiplicity_of_ne_zero hq.not_isUnit ha),
            multiplicity_mul hq (OK13.finiteMultiplicity_of_ne_zero hq.not_isUnit hb)] at h1
          omega
        obtain ⟨u, hu⟩ := ih (OK13.norm a').natAbs hlt a' b' rfl ha' hb' hm'
        exact ⟨u, by rw [hu]; ring⟩
  obtain ⟨u, hu⟩ := hassoc (OK13.norm A).natAbs A B rfl hA hB hmult
  have hunit_eq : OK13.eps13 ^ k1.val * (u : OK13) ^ 7 = OK13.eps13 ^ k2.val := by
    have h1 := hOK_eq
    rw [hu, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero 7 hB) (by linear_combination h1)
  obtain ⟨r, hr⟩ := OK13.unit_eq_pm_eps13Unit_zpow u
  have hreal_eq : |OK13.embedReal (OK13.eps13 ^ k1.val * (u : OK13) ^ 7)| =
      |OK13.embedReal (OK13.eps13 ^ k2.val)| := congrArg (fun t => |OK13.embedReal t|) hunit_eq
  have hE_pos : 0 < OK13.embedReal OK13.eps13 := by linarith [OK13.one_lt_embedReal_eps13]
  have hE_gt1 : 1 < OK13.embedReal OK13.eps13 := OK13.one_lt_embedReal_eps13
  have hu_abs : |OK13.embedReal (u : OK13)| = (OK13.embedReal OK13.eps13) ^ r := by
    rcases hr with rfl | rfl
    · rw [OK13.embedReal_unit_zpow, OK13.coe_eps13Unit, abs_of_pos (zpow_pos hE_pos r)]
    · rw [Units.val_neg, map_neg, abs_neg, OK13.embedReal_unit_zpow, OK13.coe_eps13Unit,
        abs_of_pos (zpow_pos hE_pos r)]
  rw [map_mul, map_pow, map_pow, map_pow, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_pos hE_pos, hu_abs, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ hE_pos.ne'] at hreal_eq
  have hexp : (k1.val : ℤ) + r * 7 = (k2.val : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hreal_eq (ne_of_lt (zpow_lt_zpow_right₀ hE_gt1 hlt))
    · exact absurd hreal_eq (ne_of_gt (zpow_lt_zpow_right₀ hE_gt1 hgt))
  have hmod : ((k1.val : ℤ) : ZMod 7) = ((k2.val : ℤ) : ZMod 7) := by
    have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
    have := congrArg (Int.cast : ℤ → ZMod 7) hexp
    simp only [Int.cast_add, Int.cast_mul, h7, mul_zero, add_zero] at this
    exact this
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hmod

/-- Existence of a unique `ZMod 7` Kummer invariant for every `x : Pic0 ℚ`. -/
theorem exists_phi7_rep (x : Pic0 ℚ) :
    ∃ k : ZMod 7, ∀ (D : Stage2.Div ℚ) (hD : degDiv D = 0),
      Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
      mkPic0 D hD = x →
      ∃ y : K13, y ≠ 0 ∧
        evalDiv F1_ratio_K13 (mapDiv ratToK13 D) = (K13.ofOK OK13.eps13) ^ k.val * y ^ 7 := by
  let S_rat : Finset (Place ℚ) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪ (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdegAB, hpic, hDA_av, hDB_av⟩ := exists_disjoint_rep x S_rat
  have hdisj_eff : ∀ {E : Stage2.Div ℚ} (hE : 0 ≤ E), (∀ v ∈ S_rat, E v = 0) →
      Disjoint (mapDiv ratToK13 E).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    intro E hE hE_av
    have hdisjN_rat : Disjoint E.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_rat, hv]))
    have hdisjN_K := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hE hdisjN_rat
    have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
      rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
    have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
      have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
      rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
        divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
    rw [Finset.disjoint_left]; intro v hvE hvC
    have h0 : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjN_K hvE)
    rw [hdiv_prod, Finsupp.add_apply] at h0
    have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
    have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
    simp only [Finsupp.zero_apply] at ha hb
    have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
      have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h1
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  have hdisjAB : Disjoint (mapDiv ratToK13 (D_B - D_A)).support
      (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [map_sub, Finset.disjoint_left]; intro v hvAB hvC
    have h1 : v ∈ (mapDiv ratToK13 D_B).support ∨ v ∈ (mapDiv ratToK13 D_A).support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hvAB
      by_contra hnot; push Not at hnot
      rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hvAB
      exact hvAB rfl
    rcases h1 with hB | hA
    · exact Finset.disjoint_left.mp (hdisj_eff hDB_nn hDB_av) hB hvC
    · exact Finset.disjoint_left.mp (hdisj_eff hDA_nn hDA_av) hA hvC
  have hdeg0 : degDiv (D_B - D_A) = 0 := by rw [map_sub, hdegAB, sub_self]
  obtain ⟨k0, y0, hy0, hsel⟩ := K13.selmer7_anti_invariant
    (evalDiv_F1_ratio_ne_zero hdisjAB)
    (sigma_mul_self_evalDiv_F1_ratio hdeg0 hdisjAB)
    (fun π hπ hπ13 => seven_dvd_valAt_evalDiv_F1_ratio (by rw [degDiv_mapDiv, hdeg0]) hdisjAB hπ hπ13)
  refine ⟨(k0.1 : ZMod 7), fun D hD hdisj hDpic => ?_⟩
  have hpicK : mkPic0 (mapDiv ratToK13 D) (by rw [degDiv_mapDiv, hD]) =
      mkPic0 (mapDiv ratToK13 (D_B - D_A)) (by rw [degDiv_mapDiv, hdeg0]) := by
    rw [← mapDiv_mkPic0 (hD := hD), ← mapDiv_mkPic0 (hD := hdeg0), hDpic, hpic]
  obtain ⟨z, hz, heq⟩ := evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq
    (by rw [degDiv_mapDiv, hD]) (by rw [degDiv_mapDiv, hdeg0]) hdisj hdisjAB hpicK
  have hkval : ((k0.1 : ZMod 7)).val = k0.1 := ZMod.val_natCast_of_lt k0.2
  refine ⟨y0 * z, mul_ne_zero hy0 hz, ?_⟩
  rw [heq, hsel, hkval, mul_pow]
  ring

/-- **Global `K13`-Kummer Homomorphism `phi7Hom : Pic0 ℚ →+ ZMod 7`**! -/
noncomputable def phi7Hom : Pic0 ℚ →+ ZMod 7 where
  toFun x := Classical.choose (exists_phi7_rep x)
  map_zero' := by
    have hspec := Classical.choose_spec (exists_phi7_rep 0)
    have hdisj0 : Disjoint (mapDiv ratToK13 (0 : Stage2.Div ℚ)).support
        (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by simp
    obtain ⟨y, hy, heq⟩ := hspec 0 (map_zero _) hdisj0 rfl
    rw [map_zero, evalDiv_zero] at heq
    have h1 : (K13.ofOK OK13.eps13) ^ (Classical.choose (exists_phi7_rep 0)).val * y ^ 7 =
        (K13.ofOK OK13.eps13) ^ (0 : ZMod 7).val * (1 : K13) ^ 7 := by
      rw [← heq]; simp
    exact eps13_pow_eq_pow7_unique hy one_ne_zero h1
  map_add' x1 x2 := by
    let S_rat : Finset (Place ℚ) :=
      {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪ (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support
    have hdisj_of_av : ∀ {D_A D_B : Stage2.Div ℚ}, 0 ≤ D_A → 0 ≤ D_B →
        (∀ v ∈ S_rat, D_A v = 0) → (∀ v ∈ S_rat, D_B v = 0) →
        Disjoint (mapDiv ratToK13 (D_B - D_A)).support
          (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
      intro D_A D_B hA hB hA_av hB_av
      have hdisj_eff : ∀ {E : Stage2.Div ℚ} (hE : 0 ≤ E), (∀ v ∈ S_rat, E v = 0) →
          Disjoint (mapDiv ratToK13 E).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
        intro E hE hE_av
        have hdisjN_rat : Disjoint E.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := by
          rw [Finset.disjoint_right]; intro v hv
          exact Finsupp.notMem_support_iff.mpr (hE_av v (by simp [S_rat, hv]))
        have hdisjN_K := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hE hdisjN_rat
        have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
          rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
        have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
            divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
          have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
              divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
          rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
            divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
        rw [Finset.disjoint_left]; intro v hvE hvC
        have h0 : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne v = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjN_K hvE)
        rw [hdiv_prod, Finsupp.add_apply] at h0
        have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
        have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
        simp only [Finsupp.zero_apply] at ha hb
        have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
            divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
          have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
          rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h1
          simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
          linarith
        exact (Finsupp.mem_support_iff.mp hvC) (by omega)
      rw [map_sub, Finset.disjoint_left]; intro v hvAB hvC
      have h1 : v ∈ (mapDiv ratToK13 D_B).support ∨ v ∈ (mapDiv ratToK13 D_A).support := by
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hvAB
        by_contra hnot; push Not at hnot
        rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hvAB
        exact hvAB rfl
      rcases h1 with hB' | hA'
      · exact Finset.disjoint_left.mp (hdisj_eff hB hB_av) hB' hvC
      · exact Finset.disjoint_left.mp (hdisj_eff hA hA_av) hA' hvC
    obtain ⟨A1, B1, hA1, hB1, hd1, hx1, hA1_av, hB1_av⟩ := exists_disjoint_rep x1 S_rat
    obtain ⟨A2, B2, hA2, hB2, hd2, hx2, hA2_av, hB2_av⟩ := exists_disjoint_rep x2 S_rat
    let D1 := B1 - A1
    let D2 := B2 - A2
    have hD1 : degDiv D1 = 0 := by simp [D1, hd1]
    have hD2 : degDiv D2 = 0 := by simp [D2, hd2]
    have hdisj1 := hdisj_of_av hA1 hB1 hA1_av hB1_av
    have hdisj2 := hdisj_of_av hA2 hB2 hA2_av hB2_av
    have hdisj12 : Disjoint (mapDiv ratToK13 (D1 + D2)).support
        (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
      rw [map_add, Finset.disjoint_left]; intro v hv12 hvC
      have h1 : v ∈ (mapDiv ratToK13 D1).support ∨ v ∈ (mapDiv ratToK13 D2).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hv12
        by_contra hnot; push Not at hnot
        rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, add_zero] at hv12
        exact hv12 rfl
      rcases h1 with h1 | h2
      · exact Finset.disjoint_left.mp hdisj1 h1 hvC
      · exact Finset.disjoint_left.mp hdisj2 h2 hvC
    obtain ⟨y1, hy1, heq1⟩ := Classical.choose_spec (exists_phi7_rep x1) D1 hD1 hdisj1 hx1.symm
    obtain ⟨y2, hy2, heq2⟩ := Classical.choose_spec (exists_phi7_rep x2) D2 hD2 hdisj2 hx2.symm
    have hx12 : mkPic0 (D1 + D2) (by rw [map_add, hD1, hD2, add_zero]) = x1 + x2 := by
      rw [hx1, hx2]; rfl
    obtain ⟨y12, hy12, heq12⟩ := Classical.choose_spec (exists_phi7_rep (x1 + x2))
      (D1 + D2) (by rw [map_add, hD1, hD2, add_zero]) hdisj12 hx12
    have hord0 : ∀ {X : Stage2.Div K13},
        Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
        ∀ v ∈ X.support, ordAt v F1_ratio_K13 = 0 := fun hX v hv => by
      have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv), mul_zero] at h1
      exact h1
    have hprod : evalDiv F1_ratio_K13 (mapDiv ratToK13 (D1 + D2)) =
        evalDiv F1_ratio_K13 (mapDiv ratToK13 D1) * evalDiv F1_ratio_K13 (mapDiv ratToK13 D2) := by
      rw [map_add, evalDiv_add F1_ratio_K13 (hord0 hdisj1) (hord0 hdisj2)]
    rw [heq12, heq1, heq2] at hprod
    set k1 := Classical.choose (exists_phi7_rep x1)
    set k2 := Classical.choose (exists_phi7_rep x2)
    set k12 := Classical.choose (exists_phi7_rep (x1 + x2))
    have hval_add : k1.val + k2.val = (k1 + k2).val + 7 * ((k1.val + k2.val) / 7) := by
      have h1 : (k1 + k2).val = (k1.val + k2.val) % 7 := ZMod.val_add k1 k2
      rw [h1]; omega
    have hpow_split : (K13.ofOK OK13.eps13) ^ k1.val * (K13.ofOK OK13.eps13) ^ k2.val =
        (K13.ofOK OK13.eps13) ^ (k1 + k2).val *
          ((K13.ofOK OK13.eps13) ^ ((k1.val + k2.val) / 7)) ^ 7 := by
      conv_lhs => rw [← pow_add, hval_add, pow_add, mul_comm 7 _, pow_mul]
    have heps_ne : K13.ofOK OK13.eps13 ≠ 0 := by rw [ne_eq, K13.ofOK_eq_zero_iff]; decide
    have hmatch : (K13.ofOK OK13.eps13) ^ k12.val * y12 ^ 7 =
        (K13.ofOK OK13.eps13) ^ (k1 + k2).val *
          ((K13.ofOK OK13.eps13) ^ ((k1.val + k2.val) / 7) * y1 * y2) ^ 7 := by
      rw [hprod, mul_pow, mul_pow]
      linear_combination (y1 ^ 7 * y2 ^ 7) * hpow_split
    exact eps13_pow_eq_pow7_unique hy12
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ heps_ne) hy1) hy2) hmatch

theorem phi7Hom_spec {D : Stage2.Div ℚ} (hD : degDiv D = 0)
    (hdisj : Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support) :
    ∃ y : K13, y ≠ 0 ∧
      evalDiv F1_ratio_K13 (mapDiv ratToK13 D) =
        (K13.ofOK OK13.eps13) ^ (phi7Hom (mkPic0 D hD)).val * y ^ 7 :=
  Classical.choose_spec (exists_phi7_rep (mkPic0 D hD)) D hD hdisj rfl

/-- Exact evaluation on generator `D₁ = [P₁ - P₀]`: `phi7Hom (D1_pic0 ℚ) = 1`! -/
theorem phi7Hom_D1 : phi7Hom (D1_pic0 ℚ) = 1 := by
  let D1 : Stage2.Div ℚ := Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1
  have hD1 : degDiv D1 = 0 := by
    simp only [D1, map_sub, degDiv_single, placeDeg_ptPlace, mul_one]
    rfl
  have hmap_D1 : mapDiv ratToK13 D1 =
      Finsupp.single (ptPlace (P1_pt K13)) 1 - Finsupp.single (Place.inf .P0) 1 := by
    simp only [D1, map_sub, ← ptPlace_P0 ℚ, ← ptPlace_P0 K13, mapDiv_ptPlace]
    have hP1 : mapPt ratToK13 (P1_pt ℚ) = P1_pt K13 :=
      mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    have hP0 : mapPt ratToK13 (P0_pt ℚ) = P0_pt K13 :=
      mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    rw [hP1, hP0]
  have hdisj : Disjoint (mapDiv ratToK13 D1).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [hmap_D1, Finset.disjoint_left]
    intro v hv hvC
    have hinf : v = Place.inf .P1 ∨ v = Place.inf .P0 := by
      rw [ptPlace_P1, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
        Finsupp.single_apply] at hv
      by_contra hnot; push Not at hnot
      rw [ite_eq_right (fun h => absurd h.symm hnot.1), ite_eq_right (fun h => absurd h.symm hnot.2),
        sub_self] at hv; exact hv rfl
    rcases hinf with rfl | rfl <;>
      exact (Finsupp.mem_support_iff.mp hvC) (by simp [cuspDiv1, cuspDiv2, idealDiv_apply_inf])
  obtain ⟨y, hy, heq⟩ := phi7Hom_spec hD1 hdisj
  rw [hmap_D1, evalDiv_F1_ratio_D1] at heq
  have h1 : (K13.ofOK OK13.eps13) ^ (phi7Hom (D1_pic0 ℚ)).val * y ^ 7 =
      (K13.ofOK OK13.eps13) ^ (1 : ZMod 7).val * (K13.ofOK OK13.eps13) ^ 7 := by
    change (K13.ofOK OK13.eps13) ^ (phi7Hom (mkPic0 D1 hD1)).val * y ^ 7 = _
    rw [← heq]
    have hv1 : (1 : ZMod 7).val = 1 := rfl
    rw [hv1, zpow_ofNat, pow_one, ← pow_succ']
  have heps_ne : K13.ofOK OK13.eps13 ≠ 0 := by rw [ne_eq, K13.ofOK_eq_zero_iff]; decide
  exact eps13_pow_eq_pow7_unique hy heps_ne h1

/-! ## Section 3: `T₂`-Adjunction & `phi7Hom (pi7Endo y) = 0` -/

/-- Symmetry of the support of `T2Place` via `t2SwapPair_invol`. -/
theorem T2Place_mem_support_symm {F : Type*} [Field F] [CharZero F] {w u : Place F} :
    u ∈ (T2Place w).support ↔ w ∈ (T2Place u).support := by
  have hiff : ∀ (a b : Place F), b ∈ (T2Place a).support ↔
      ∃ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing a), (t2SwapPair ⟨a, W'⟩).1 = b := by
    intro a b
    have hsum_apply : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (t2IntRing a)))
        (g : IsDedekindDomain.HeightOneSpectrum (t2IntRing a) → Stage2.Div F) (p : Place F),
        (∑ i ∈ T, g i) p = ∑ i ∈ T, g i p := fun T g p => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert x s hx _ => simp [Finset.sum_insert hx]
    rw [Finsupp.mem_support_iff, T2Place, hsum_apply]
    constructor
    · intro hne
      by_contra hall; push Not at hall
      apply hne
      exact Finset.sum_eq_zero fun W' _ => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm (hall W')), smul_zero]
    · rintro ⟨W0, hW0⟩ h0
      have hpos : 0 < ∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing a),
          (((t2InertiaDeg (t2SwapPair ⟨a, W'⟩).1 (t2SwapPair ⟨a, W'⟩).2 * t2RamIdx a W' : ℕ) : ℤ) •
            Finsupp.single (t2SwapPair ⟨a, W'⟩).1 (1 : ℤ)) b := by
        refine Finset.sum_pos' (fun W' _ => ?_) ⟨W0, Finset.mem_univ W0, ?_⟩
        · simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          split_ifs <;> positivity
        · rw [Finsupp.smul_apply, smul_eq_mul, show (Finsupp.single (t2SwapPair ⟨a, W0⟩).1 (1 : ℤ)) b = 1 by
              rw [hW0, Finsupp.single_eq_same], mul_one]
          exact Int.natCast_pos.mpr (Nat.mul_pos (t2InertiaDeg_pos _ _) (t2RamIdx_pos a W0))
      omega
  rw [hiff w u, hiff u w]
  constructor
  · rintro ⟨W', hW'⟩
    have hinv := t2SwapPair_invol ⟨w, W'⟩
    have hcast : ∀ (p : T2PlacePair F) (hp : p.1 = u), (⟨u, hp ▸ p.2⟩ : T2PlacePair F) = p := by
      rintro ⟨p1, p2⟩ rfl; rfl
    refine ⟨hW' ▸ (t2SwapPair ⟨w, W'⟩).2, ?_⟩
    rw [hcast (t2SwapPair ⟨w, W'⟩) hW']
    exact congrArg Sigma.fst hinv
  · rintro ⟨U', hU'⟩
    have hinv := t2SwapPair_invol ⟨u, U'⟩
    have hcast : ∀ (p : T2PlacePair F) (hp : p.1 = w), (⟨w, hp ▸ p.2⟩ : T2PlacePair F) = p := by
      rintro ⟨p1, p2⟩ rfl; rfl
    refine ⟨hU' ▸ (t2SwapPair ⟨u, U'⟩).2, ?_⟩
    rw [hcast (t2SwapPair ⟨u, U'⟩) hU']
    exact congrArg Sigma.fst hinv

/-- Every place over an algebraically closed field `L` with `(13 : L) ≠ 0` is a rational point! -/
theorem exists_ptPlace_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L] [Fact ((13 : L) ≠ 0)]
    (v : Place L) : ∃ P : QfPoint L, ptPlace P = v := by
  apply exists_ptPlace_of_placeDeg_eq_one
  cases v with
  | inr p => rfl
  | inl w =>
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hfin : Module.Finite L (QfAffRing L ⧸ w.asIdeal) :=
      qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    let : Field (QfAffRing L ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hint : Algebra.IsIntegral L (QfAffRing L ⧸ w.asIdeal) := Algebra.IsIntegral.of_finite L _
    have hsurj : Function.Surjective (algebraMap L (QfAffRing L ⧸ w.asIdeal)) := by
      intro x
      let p : Polynomial L := minpoly L x
      have hp_irr : Irreducible p := minpoly.irreducible (hint.isIntegral x)
      have hp_mon : p.Monic := minpoly.monic (hint.isIntegral x)
      have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos (hint.isIntegral x)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg).ne'
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq_unit : IsUnit q := by
        rcases hp_irr.isUnit_or_isUnit hq with hlin | hqu
        · exfalso; have h0 := Polynomial.natDegree_eq_zero_of_isUnit hlin; simp at h0
        · exact hqu
      have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      have hq_lc : q.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C c).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
        rw [this, map_one]
      have hp_lin : p = Polynomial.X - Polynomial.C c := by rw [hq, hq1, mul_one]
      have haev := minpoly.aeval L x
      change Polynomial.aeval x p = 0 at haev
      rw [hp_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      exact ⟨c, (sub_eq_zero.mp haev).symm⟩
    let e : L ≃ₗ[L] (QfAffRing L ⧸ w.asIdeal) :=
      LinearEquiv.ofBijective (Algebra.linearMap L (QfAffRing L ⧸ w.asIdeal))
        ⟨(algebraMap L (QfAffRing L ⧸ w.asIdeal)).injective, hsurj⟩
    change Module.finrank L (QfAffRing L ⧸ w.asIdeal) = 1
    rw [← e.finrank_eq, Module.finrank_self]

/-- Cubic discriminant of `t2Cubic x y z` as a polynomial in `(x, y, z)`. -/
def t2Disc {R : Type*} [CommRing R] (x y z : R) : R :=
  let d := t2Den x y z; let e1 := t2E1z x y z; let e2 := t2E2z x y z; let e3 := t2E3z x y z
  e1 ^ 2 * e2 ^ 2 - 4 * d * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * d ^ 2 * e3 ^ 2 + 18 * d * e1 * e2 * e3

/-- Bad-locus affine function for `T2Place_and_normRes_of_simple_roots`. -/
noncomputable def t2BadAff (F : Type*) [Field F] : QfAffRing F :=
  t2Den (affX F) (affY F) 1 * t2P3 (affX F) (affY F) 1 * t2E3z (affX F) (affY F) 1 *
    t2Disc (affX F) (affY F) 1

theorem t2BadAff_ne_zero (F : Type*) [Field F] [CharZero F] : t2BadAff F ≠ 0 := by
  intro h0
  have hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
  have hev := congrArg (evAffPt (1 : F) 1 hQ4) h0
  rw [map_zero] at hev
  have hmap : ∀ (G : ∀ {R : Type _} [CommRing R], R → R → R → R),
      (∀ {A B : Type _} [CommRing A] [CommRing B] (ψ : A →+* B) (x y z : A),
        ψ (G x y z) = G (ψ x) (ψ y) (ψ z)) →
      evAffPt (1 : F) 1 hQ4 (G (affX F) (affY F) 1) = G 1 1 1 := fun G hG => by
    have h1 := hG (evAffPt (1 : F) 1 hQ4).toRingHom (affX F) (affY F) 1
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evAffPt_affX, evAffPt_affY, map_one] using h1
  simp only [t2BadAff, map_mul] at hev
  have hden : evAffPt (1 : F) 1 hQ4 (t2Den (affX F) (affY F) 1) = 5 := by
    rw [hmap (fun x y z => t2Den x y z) (fun ψ x y z => by simp [t2Den, map_ofNat])]; unfold t2Den; norm_num
  have hp3 : evAffPt (1 : F) 1 hQ4 (t2P3 (affX F) (affY F) 1) = 32 := by
    rw [hmap (fun x y z => t2P3 x y z) (fun ψ x y z => by simp [t2P3, map_ofNat])]; unfold t2P3; norm_num
  have he3 : evAffPt (1 : F) 1 hQ4 (t2E3z (affX F) (affY F) 1) = 5 := by
    rw [hmap (fun x y z => t2E3z x y z) (fun ψ x y z => by simp [t2E3z, map_ofNat, map_neg])]; unfold t2E3z; norm_num
  have hdisc : evAffPt (1 : F) 1 hQ4 (t2Disc (affX F) (affY F) 1) = 320000 := by
    rw [hmap (fun x y z => t2Disc x y z) (fun ψ x y z => by
      simp [t2Disc, t2Den, t2E1z, t2E2z, t2E3z, map_ofNat, map_neg])]
    unfold t2Disc t2Den t2E1z t2E2z t2E3z; norm_num
  rw [hden, hp3, he3, hdisc] at hev
  norm_num at hev

/-- Over any algebraically closed char-0 field `L` with `φ : K13 →+* L`, if `v` avoids `{P₀, P₁, P₂}`,
the finite `T₂` bad locus, and `C₁ ∪ C₂`, then `evalDiv (φ(F₁/σ(F₁))) (T2Place v + 3 • single v 1) = φ(ε₁₃⁻¹²)`. -/
theorem evalDiv_F1_ratio_T2Place_add_three {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) {v : Place L}
    (hv_inf : ∀ p : InfPlace, v ≠ Place.inf p)
    (hv_bad : v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
      (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support)
    (hv_cusp : v ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support) :
    evalDiv (mapFuncU φ F1_ratio_K13) (T2Place v + (3 : ℤ) • Finsupp.single v 1) =
      φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) := by
  obtain ⟨P, rfl⟩ := exists_ptPlace_of_isAlgClosed v
  -- Write `P = mkAffPt a b hQ` (since `ptPlace P ∉ {P0, P1, P2}`)
  have hex_aff : ∃ (a b : L) (hQ : qfPoly a b 1 = 0), P = mkAffPt a b hQ := by
    induction P using Quotient.inductionOn with
    | h t =>
      by_cases hz : t.z = 0
      · exfalso
        have hpt : ptPlace (Quotient.mk (projSetoid L) t) =
            if t.x = 0 then Place.inf .P1 else if t.y = 0 then Place.inf .P0 else Place.inf .P2 := by
          simp [ptPlace, hz]
        split_ifs at hpt
        · exact hv_inf .P1 hpt
        · exact hv_inf .P0 hpt
        · exact hv_inf .P2 hpt
      · have hQ1 : qfPoly (t.z⁻¹ * t.x) (t.z⁻¹ * t.y) 1 = 0 := by
          have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
          rw [← h1, qfPoly_homog, t.hQ, mul_zero]
        refine ⟨t.z⁻¹ * t.x, t.z⁻¹ * t.y, hQ1, Quotient.sound ?_⟩
        exact ⟨t.z, hz, (mul_inv_cancel_left₀ hz t.x).symm, (mul_inv_cancel_left₀ hz t.y).symm, by ring⟩
  rcases hex_aff with ⟨a, b, hQ, rfl⟩
  -- Non-vanishing of `t2BadAff` at `(a, b, 1)`
  have hbad_ne : evAffPt a b hQ (t2BadAff L) ≠ 0 := by
    intro h0
    apply hv_bad
    rw [ptPlace_mkAffPt, Finsupp.mem_support_iff, divFuncRaw_apply,
      ordAt_fin_algebraMap (affPtSpectrum a b hQ) (t2BadAff_ne_zero L)]
    have hmem : t2BadAff L ∈ (affPtSpectrum a b hQ).asIdeal := h0
    have hfin := FiniteMultiplicity.of_prime_left (affPtSpectrum a b hQ).prime
      (mt Ideal.span_singleton_eq_bot.mp (t2BadAff_ne_zero L))
    have hge1 : 1 ≤ multiplicity (affPtSpectrum a b hQ).asIdeal (Ideal.span {t2BadAff L}) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hmem
    omega
  have hmap : ∀ (G : ∀ {R : Type _} [CommRing R], R → R → R → R),
      (∀ {A B : Type _} [CommRing A] [CommRing B] (ψ : A →+* B) (x y z : A),
        ψ (G x y z) = G (ψ x) (ψ y) (ψ z)) →
      evAffPt a b hQ (G (affX L) (affY L) 1) = G a b 1 := fun G hG => by
    have h1 := hG (evAffPt a b hQ).toRingHom (affX L) (affY L) 1
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evAffPt_affX, evAffPt_affY, map_one] using h1
  simp only [t2BadAff, map_mul] at hbad_ne
  rw [hmap (fun x y z => t2Den x y z) (fun ψ x y z => by simp [t2Den, map_ofNat]),
    hmap (fun x y z => t2P3 x y z) (fun ψ x y z => by simp [t2P3, map_ofNat]),
    hmap (fun x y z => t2E3z x y z) (fun ψ x y z => by simp [t2E3z, map_ofNat, map_neg]),
    hmap (fun x y z => t2Disc x y z) (fun ψ x y z => by
      simp [t2Disc, t2Den, t2E1z, t2E2z, t2E3z, map_ofNat, map_neg])] at hbad_ne
  have hden : t2Den a b 1 ≠ 0 := fun h => hbad_ne (by simp [h])
  have hp3 : t2P3 a b 1 ≠ 0 := fun h => hbad_ne (by simp [h])
  have he3 : t2E3z a b 1 ≠ 0 := fun h => hbad_ne (by simp [h])
  have hdisc : t2Disc a b 1 ≠ 0 := fun h => hbad_ne (by simp [h])
  -- Factor `t2Cubic a b 1` over algebraically closed `L`
  obtain ⟨z, hV1, hV2, hV3, hfac⟩ := exists_roots_cubic (L := L)
    (d := t2Den a b 1) (e1 := t2E1z a b 1) (e2 := t2E2z a b 1) (e3 := t2E3z a b 1) hden
  have hz_ne : ∀ k : Fin 3, z k ≠ 0 := fun k hk => by
    have hprod : t2Den a b 1 * (z 0 * z 1 * z 2) = 0 := by
      have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [hk]
    rw [hV3] at hprod
    exact he3 hprod
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hdisc_fac : t2Disc a b 1 =
        (t2Den a b 1) ^ 4 * ((z 0 - z 1) * (z 0 - z 2) * (z 1 - z 2)) ^ 2 := by
      unfold t2Disc
      rw [← hV1, ← hV2, ← hV3]; ring
    have hzero : (z 0 - z 1) * (z 0 - z 2) * (z 1 - z 2) = 0 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [hij]; ring)
    rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdisc_fac
    exact hdisc hdisc_fac
  let y : Fin 3 → L := fun k => -(t2P0 a b 1 + t2P1 a b 1 * z k + t2P2 a b 1 * z k ^ 2) / t2P3 a b 1
  have hY : ∀ k : Fin 3, t2YRel a b 1 (y k) (z k) = 0 := fun k => by
    unfold t2YRel; dsimp only [y]; field_simp [hp3]; ring
  have hT2 := T2Place_and_normRes_of_simple_roots (x0 := a) (y0 := b) (z0 := 1)
    (Or.inr (Or.inr one_ne_zero)) hQ hden hp3 z y hz_ne hz_inj hV1 hV2 hV3 hY
  have hmkAff : mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ = mkAffPt a b hQ :=
    mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  rw [hmkAff] at hT2
  dsimp only at hT2
  -- Show `mapFuncU φ F1_ratio_K13` has order `0` at `ptPlace (mkAffPt a b hQ)` and at all three `Q k`
  have hdiv_u : divFuncRaw (mapFuncU φ F1_ratio_K13) =
      (7 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) := by
    rw [← mapDiv_divFuncRaw, divFuncRaw_F1_ratio, map_zsmul]
  have hord_of_not_cusp : ∀ w : Place L, w ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support →
      ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
    have h0 : mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) w = 0 :=
      Finsupp.notMem_support_iff.mp hw
    rw [map_add, Finsupp.add_apply] at h0
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv1_nonneg _)
      exact hn w
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv2_nonneg _)
      exact hn w
    have hdw := congrFun (congrArg DFunLike.coe hdiv_u) w
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, Finsupp.sub_apply] at hdw
    omega
  have hord_P : ordAt (ptPlace (mkAffPt a b hQ)) (mapFuncU φ F1_ratio_K13) = 0 :=
    hord_of_not_cusp _ hv_cusp
  have hT2_disj : ∀ w ∈ (T2Place (ptPlace (mkAffPt a b hQ))).support,
      w ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    intro w hw hwc
    apply hv_cusp
    have hback : ptPlace (mkAffPt a b hQ) ∈ (T2Place w).support := T2Place_mem_support_symm.mp hw
    have hT2_cusp : T2Div (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)) =
        (3 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
      rw [← mapDiv_T2Div, map_add, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13,
        ← smul_add, map_zsmul, add_comm (cuspDiv2 K13.ofOK) (cuspDiv1 K13.ofOK)]
    have hnn : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ (add_nonneg (cuspDiv1_nonneg _) (cuspDiv2_nonneg _))]
      exact specEff_nonneg (R := K13) φ _
    have hw_pos : 0 < mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) w := by
      have h0 := hnn w; simp only [Finsupp.zero_apply] at h0
      have hne := Finsupp.mem_support_iff.mp hwc; omega
    have hP_pos : 0 < T2Place w (ptPlace (mkAffPt a b hQ)) := by
      have h0 := T2Place_nonneg w (ptPlace (mkAffPt a b hQ)); simp only [Finsupp.zero_apply] at h0
      have hne := Finsupp.mem_support_iff.mp hback; omega
    have hle : Finsupp.single w 1 ≤ mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := fun p => by
      simp only [Finsupp.single_apply]; split_ifs with h
      · subst h; omega
      · exact hnn p
    have hT2_le : T2Place w ≤ (3 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
      rw [← hT2_cusp, ← T2Div_single_one]
      have hsub := T2Div_nonneg (sub_nonneg.mpr hle)
      rw [map_sub] at hsub; exact sub_nonneg.mp hsub
    have hP_le := hT2_le (ptPlace (mkAffPt a b hQ))
    rw [Finsupp.smul_apply, smul_eq_mul] at hP_le
    rw [Finsupp.mem_support_iff]; omega
  set Q : Fin 3 → QfPoint L := fun k => mkAffPt (z k)⁻¹ (y k / z k) (by
    have hcub_k : t2Cubic a b 1 (z k) = 0 := by
      unfold t2Cubic; rw [hfac (z k)]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl <;> ring
    have h1 : qfPoly 1 (y k) (z k) = 0 := t2_incidence_proj hQ hcub_k (hY k) hden hp3
    have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
    rw [h1, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2
    exact h2)
  have hQ_mem : ∀ k : Fin 3, ptPlace (Q k) ∈ (T2Place (ptPlace (mkAffPt a b hQ))).support := fun k => by
    rw [hT2.1, Finsupp.mem_support_iff]
    have hsum_apply : ∀ (T : Finset (Fin 3)) (g : Fin 3 → Stage2.Div L) (p : Place L),
        (∑ i ∈ T, g i) p = ∑ i ∈ T, g i p := fun T g p => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert x s hx _ => simp [Finset.sum_insert hx]
    rw [hsum_apply]
    have hpos : 0 < ∑ i : Fin 3, (Finsupp.single (ptPlace (Q i)) (1 : ℤ)) (ptPlace (Q k)) := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ k, by simp⟩
      simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    change ∑ i : Fin 3, (Finsupp.single (ptPlace (Q i)) (1 : ℤ)) (ptPlace (Q k)) ≠ 0
    omega
  have hord_Q : ∀ k : Fin 3, ordAt (ptPlace (Q k)) (mapFuncU φ F1_ratio_K13) = 0 := fun k =>
    hord_of_not_cusp _ (hT2_disj _ (hQ_mem k))
  have heval_T2 : evalDiv (mapFuncU φ F1_ratio_K13) (T2Place (ptPlace (mkAffPt a b hQ))) =
      normRes (ptPlace (mkAffPt a b hQ)) (t2Norm L (mapFuncU φ F1_ratio_K13)).val := by
    rw [hT2.2 (mapFuncU φ F1_ratio_K13) hord_Q, hT2.1]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three]
    have hord_s : ∀ k : Fin 3, ∀ w ∈ (Finsupp.single (ptPlace (Q k)) (1 : ℤ)).support,
        ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun k w hw => by
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
      rw [hw]; exact hord_Q k
    have hord_01 : ∀ w ∈ (Finsupp.single (ptPlace (Q 0)) (1 : ℤ) +
        Finsupp.single (ptPlace (Q 1)) (1 : ℤ)).support,
        ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
      have hsub := Finsupp.support_add hw
      rcases Finset.mem_union.mp hsub with h0 | h1
      · exact hord_s 0 w h0
      · exact hord_s 1 w h1
    rw [evalDiv_add _ hord_01 (hord_s 2), evalDiv_add _ (hord_s 0) (hord_s 1),
      evalDiv_single, evalDiv_single, evalDiv_single, zpow_one, zpow_one, zpow_one]
  have hord_T2 : ∀ w ∈ (T2Place (ptPlace (mkAffPt a b hQ))).support,
      ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw =>
    hord_of_not_cusp w (hT2_disj w hw)
  have hord_3 : ∀ w ∈ ((3 : ℤ) • Finsupp.single (ptPlace (mkAffPt a b hQ)) (1 : ℤ)).support,
      ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
    have h1 : w = ptPlace (mkAffPt a b hQ) := by
      by_contra hne
      rw [Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne,
        smul_zero] at hw
      exact hw rfl
    rw [h1]; exact hord_P
  rw [evalDiv_add _ hord_T2 hord_3, heval_T2,
    evalDiv_zsmul _ 3 (fun w hw => by
      rw [Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.mem_singleton] at hw
      rw [hw]; exact hord_P),
    evalDiv_single, zpow_one]
  have hconst : (t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3).val =
      algebraMap L (QfFuncField L) (φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ))) := by
    have h1 := congrArg (mapFunc φ) t2Norm_F1_ratio
    rw [mapFunc_algebraMap] at h1
    have h2 : (t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3).val =
        mapFunc φ (t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3).val := by
      have hu : mapFuncU φ (t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3) =
          t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3 := by
        rw [map_mul, map_pow, mapFuncU_t2Norm]
      exact (congrArg Units.val hu).symm
    rw [h2, h1]
  have hord_pow3 : ordAt (ptPlace (mkAffPt a b hQ)) ((mapFuncU φ F1_ratio_K13) ^ 3) = 0 := by
    rw [ordAt_pow, hord_P, mul_zero]
  have hord_prod : ordAt (ptPlace (mkAffPt a b hQ))
      (t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3) = 0 := by
    have heps_ne : φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) ≠ 0 := by
      rw [map_zpow₀]; exact zpow_ne_zero _ (fun h0 =>
        (by decide : OK13.eps13 ≠ 0) ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero _).symm))))
    have hu : t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3 =
        Units.mk0 (algebraMap L (QfFuncField L) (φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ))))
          (fun h0 => heps_ne ((algebraMap L (QfFuncField L)).injective (h0.trans (map_zero _).symm))) :=
      Units.ext hconst
    rw [hu]; exact ordAt_const _ heps_ne
  have hord_t2 : 0 ≤ ordAt (ptPlace (mkAffPt a b hQ)) (t2Norm L (mapFuncU φ F1_ratio_K13)) := by
    rw [ordAt_mul, hord_pow3, add_zero] at hord_prod; omega
  rw [show (normRes (ptPlace (mkAffPt a b hQ)) (mapFuncU φ F1_ratio_K13).val) ^ (3 : ℤ) =
      normRes (ptPlace (mkAffPt a b hQ)) ((mapFuncU φ F1_ratio_K13) ^ 3).val by
      have h := normRes_zpow (ptPlace (mkAffPt a b hQ)) hord_P 3
      simpa only [zpow_ofNat] using h.symm,
    ← normRes_mul _ hord_t2 (le_of_eq hord_pow3.symm), ← Units.val_mul, hconst,
    normRes_const, placeDeg_ptPlace, pow_one]

/-- Core algebraically-closed `T₂`-adjunction: for ANY degree-0 divisor `E` over algebraically
closed char-0 `L` whose support avoids `{P₀, P₁, P₂}`, `t2BadAff L`, and `C₁ ∪ C₂`,
`T2Div E + 3 • E` is disjoint from `C₁ - C₂` and `evalDiv (mapFuncU φ F1_ratio_K13) (T2Div E + 3 • E) = 1`! -/
private theorem evalDiv_F1_ratio_pi7Div_eq_one_of_avoid {L : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] (φ : K13 →+* L) {E : Stage2.Div L} (hE : degDiv E = 0)
    (hE_av : ∀ v ∈ E.support,
      (∀ p : InfPlace, v ≠ Place.inf p) ∧
      v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
        (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support ∧
      v ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support) :
    Disjoint (T2Div E + (3 : ℤ) • E).support (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)).support ∧
      evalDiv (mapFuncU φ F1_ratio_K13) (T2Div E + (3 : ℤ) • E) = 1 := by
  have hord_of_not_cusp : ∀ w : Place L, w ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support →
      ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
    have hdiv_u : divFuncRaw (mapFuncU φ F1_ratio_K13) =
        (7 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) := by
      rw [← mapDiv_divFuncRaw, divFuncRaw_F1_ratio, map_zsmul]
    have h0 : mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) w = 0 :=
      Finsupp.notMem_support_iff.mp hw
    rw [map_add, Finsupp.add_apply] at h0
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv1_nonneg _)
      exact hn w
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv2_nonneg _)
      exact hn w
    have hdw := congrFun (congrArg DFunLike.coe hdiv_u) w
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, Finsupp.sub_apply] at hdw
    omega
  have hT2_disj : ∀ v ∈ E.support, ∀ w ∈ (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ)).support,
      w ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    intro v hv w hw hwc
    have hv_not := (hE_av v hv).2.2
    have hcases : w ∈ (T2Place v).support ∨ w = v := by
      have h1 := Finsupp.support_add hw
      rcases Finset.mem_union.mp h1 with hL | hR
      · exact Or.inl hL
      · right; by_contra hne
        rw [Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne,
          smul_zero] at hR; exact hR rfl
    rcases hcases with hwT | rfl
    · apply hv_not
      have hback : v ∈ (T2Place w).support := T2Place_mem_support_symm.mp hwT
      have hT2_cusp : T2Div (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)) =
          (3 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
        rw [← mapDiv_T2Div, map_add, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13, ← smul_add, map_zsmul, add_comm (cuspDiv2 K13.ofOK) (cuspDiv1 K13.ofOK)]
      have hnn : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (add_nonneg (cuspDiv1_nonneg _) (cuspDiv2_nonneg _))]
        exact specEff_nonneg (R := K13) φ _
      have hw_pos : 0 < mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) w := by
        have h0 := hnn w; simp only [Finsupp.zero_apply] at h0
        have hne := Finsupp.mem_support_iff.mp hwc; omega
      have hv_pos : 0 < T2Place w v := by
        have h0 := T2Place_nonneg w v; simp only [Finsupp.zero_apply] at h0
        have hne := Finsupp.mem_support_iff.mp hback; omega
      have hle : Finsupp.single w (1 : ℤ) ≤ mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := fun p => by
        simp only [Finsupp.single_apply]; split_ifs with h
        · subst h; omega
        · exact hnn p
      have hT2_le : T2Place w ≤ (3 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
        rw [← hT2_cusp, ← T2Div_single_one]
        have hsub := T2Div_nonneg (sub_nonneg.mpr hle)
        rw [map_sub] at hsub; exact sub_nonneg.mp hsub
      have hv_le := hT2_le v
      rw [Finsupp.smul_apply, smul_eq_mul] at hv_le
      rw [Finsupp.mem_support_iff]; omega
    · exact hv_not hwc
  have hpi_sum : T2Div E + (3 : ℤ) • E =
      ∑ v ∈ E.support, E v • (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ)) := by
    conv_lhs => rw [← Finsupp.sum_single E]
    simp only [Finsupp.sum, map_sum, T2Div_single, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show Finsupp.single v (E v) = E v • Finsupp.single v (1 : ℤ) by
      ext p; simp [Finsupp.single_apply]]
    rw [smul_comm (3 : ℤ) (E v)]
  have hsum_apply : ∀ (T : Finset (Place L)) (g : Place L → Stage2.Div L) (p : Place L),
      (∑ i ∈ T, g i) p = ∑ i ∈ T, g i p := fun T g p => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hpi_disj_plus : Disjoint (T2Div E + (3 : ℤ) • E).support
      (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    rw [hpi_sum, Finset.disjoint_left]; intro w hw hwc
    rw [Finsupp.mem_support_iff, hsum_apply] at hw
    have hex : ∃ v ∈ E.support, (E v • (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ))) w ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (Finset.sum_eq_zero hall)
    rcases hex with ⟨v, hv, hvw⟩
    rw [Finsupp.smul_apply, smul_eq_mul] at hvw
    exact hT2_disj v hv w (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hvw)) hwc
  have hpi_disj_minus : Disjoint (T2Div E + (3 : ℤ) • E).support
      (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)).support := by
    rw [Finset.disjoint_left]; intro w hw hwc
    apply Finset.disjoint_left.mp hpi_disj_plus hw
    rw [Finsupp.mem_support_iff, map_add, Finsupp.add_apply]
    rw [Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply] at hwc
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv1_nonneg _)
      exact hn w
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) w := by
      have hn : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ (cuspDiv2_nonneg _)
      exact hn w
    omega
  refine ⟨hpi_disj_minus, ?_⟩
  have heval_sum : ∀ (T : Finset (Place L)), T ⊆ E.support →
      evalDiv (mapFuncU φ F1_ratio_K13)
        (∑ v ∈ T, E v • (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ))) =
      ∏ v ∈ T, (φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ))) ^ (E v) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [evalDiv_zero]
    | @insert a s ha ih =>
      have haE : a ∈ E.support := hT (Finset.mem_insert_self a s)
      have hsE : s ⊆ E.support := Finset.Subset.trans (Finset.subset_insert a s) hT
      have hord_a : ∀ w ∈ (E a • (T2Place a + (3 : ℤ) • Finsupp.single a (1 : ℤ))).support,
          ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
        rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hw
        exact hord_of_not_cusp w (hT2_disj a haE w (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hw)))
      have hord_s : ∀ w ∈ (∑ v ∈ s, E v • (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ))).support,
          ordAt w (mapFuncU φ F1_ratio_K13) = 0 := fun w hw => by
        rw [Finsupp.mem_support_iff, hsum_apply] at hw
        have hex : ∃ v ∈ s, (E v • (T2Place v + (3 : ℤ) • Finsupp.single v (1 : ℤ))) w ≠ 0 := by
          by_contra hall; push Not at hall; exact hw (Finset.sum_eq_zero hall)
        rcases hex with ⟨v, hv, hvw⟩
        rw [Finsupp.smul_apply, smul_eq_mul] at hvw
        exact hord_of_not_cusp w (hT2_disj v (hsE hv) w (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hvw)))
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        evalDiv_add _ hord_a hord_s, ih hsE,
        evalDiv_zsmul _ (E a) (fun w hw => hord_of_not_cusp w (hT2_disj a haE w hw))]
      congr 1
      obtain ⟨h1, h2, h3⟩ := hE_av a haE
      rw [evalDiv_F1_ratio_T2Place_add_three φ h1 h2 h3]
  rw [hpi_sum, heval_sum E.support Finset.Subset.rfl]
  have heps_ne : φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) ≠ 0 := by
    rw [map_zpow₀]; exact zpow_ne_zero _ (fun h0 =>
      (by decide : OK13.eps13 ≠ 0) ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero _).symm))))
  have hprod_zpow : ∀ (T : Finset (Place L)),
      ∏ v ∈ T, (φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ))) ^ (E v) =
        (φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ))) ^ (∑ v ∈ T, E v) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ heps_ne]
  rw [hprod_zpow]
  have hsum_deg : ∑ v ∈ E.support, E v = 0 := by
    have h1 : degDiv E = ∑ v ∈ E.support, (placeDeg v : ℤ) * E v := rfl
    have hdeg1 : ∀ v : Place L, placeDeg v = 1 := fun v => by
      obtain ⟨P, rfl⟩ := exists_ptPlace_of_isAlgClosed v; exact placeDeg_ptPlace P
    simp only [hdeg1, Nat.cast_one, one_mul] at h1
    omega
  rw [hsum_deg, zpow_zero]

/-- **Algebraically Closed `T₂`-Adjunction**:
Over any `[Field L] [CharZero L] [IsAlgClosed L]` with `φ : K13 →+* L`, for ANY `x : Pic0 L`,
there exists `E : Stage2.Div L` (`degDiv E = 0`, `mkPic0 E _ = x`) such that BOTH `E` and
`T2Div E + 3 • E` avoid `C₁ ∪ C₂`, and `evalDiv (mapFuncU φ F1_ratio_K13) (T2Div E + 3 • E) = 1`! -/
theorem evalDiv_F1_ratio_pi7Div_eq_one_of_algClosed {L : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] (φ : K13 →+* L) (x : Pic0 L) :
    ∃ (E : Stage2.Div L) (hE : degDiv E = 0),
      mkPic0 E hE = x ∧
      Disjoint E.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support ∧
      Disjoint (T2Div E + (3 : ℤ) • E).support (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)).support ∧
      evalDiv (mapFuncU φ F1_ratio_K13) (T2Div E + (3 : ℤ) • E) = 1 := by
  let S : Finset (Place L) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪
      (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
        (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support ∪
      (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdegAB, hx, hDA_av, hDB_av⟩ := exists_disjoint_rep x S
  let E := D_B - D_A
  have hE : degDiv E = 0 := by simp [E, hdegAB]
  have hE_av : ∀ v ∈ S, E v = 0 := fun v hv => by simp [E, hDA_av v hv, hDB_av v hv]
  have hE_disj : Disjoint E.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    rw [Finset.disjoint_right]; intro v hv
    exact Finsupp.notMem_support_iff.mpr (hE_av v (Finset.mem_union_right _ hv))
  have hE_avoid : ∀ v ∈ E.support,
      (∀ p : InfPlace, v ≠ Place.inf p) ∧
      v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
        (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support ∧
      v ∉ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := fun v hv => by
    have hvS : v ∉ S := fun h => (Finsupp.mem_support_iff.mp hv) (hE_av v h)
    refine ⟨fun p hp => hvS (Finset.mem_union_left _ (Finset.mem_union_left _ (by
        subst hp; cases p <;> simp))),
      fun h => hvS (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      fun h => hvS (Finset.mem_union_right _ h)⟩
  obtain ⟨hpi_disj, heval1⟩ := evalDiv_F1_ratio_pi7Div_eq_one_of_avoid φ hE hE_avoid
  exact ⟨E, hE, hx.symm, hE_disj, hpi_disj, heval1⟩

private lemma exists_rat_rep_disj_cusps (z : Pic0 ℚ) :
    ∃ (D : Stage2.Div ℚ) (hD : degDiv D = 0),
      z = mkPic0 D hD ∧
      Disjoint (mapDiv ratToK13 D).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
  let S_rat : Finset (Place ℚ) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪ (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support
  obtain ⟨A0, B0, hA0_nn, hB0_nn, hdeg0, hz, hA0_av, hB0_av⟩ := exists_disjoint_rep z S_rat
  have hdisj_eff_rat : ∀ {X : Stage2.Div ℚ} (hX : 0 ≤ X), (∀ v ∈ S_rat, X v = 0) →
      Disjoint (mapDiv ratToK13 X).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    intro X hX hX_av
    have hdisjN_rat : Disjoint X.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (hX_av v (Finset.mem_union_right _ hv))
    have hdisjN_K := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hX hdisjN_rat
    have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
      rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
    have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
      have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
          divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
      rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
        divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
    rw [Finset.disjoint_left]; intro v hvE hvC
    have h0 : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjN_K hvE)
    rw [hdiv_prod, Finsupp.add_apply] at h0
    have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
    have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
    simp only [Finsupp.zero_apply] at ha hb
    have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
      have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h1
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  refine ⟨B0 - A0, by rw [map_sub, hdeg0, sub_self], hz, ?_⟩
  rw [map_sub, Finset.disjoint_left]; intro v hv hvC
  have h1 : v ∈ (mapDiv ratToK13 B0).support ∨ v ∈ (mapDiv ratToK13 A0).support := by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    by_contra hnot; push Not at hnot
    rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hv
    exact hv rfl
  rcases h1 with hB | hA
  · exact Finset.disjoint_left.mp (hdisj_eff_rat hB0_nn hB0_av) hB hvC
  · exact Finset.disjoint_left.mp (hdisj_eff_rat hA0_nn hA0_av) hA hvC

private lemma exists_K13_t2BadAff_homForm :
    ∃ (d0 : ℕ) (f0 : V d0 K13),
      f0 ≠ 0 ∧ toFuncField d0 f0 = algebraMap (QfAffRing K13) (QfFuncField K13) (t2BadAff K13) := by
  let uBadK : (QfFuncField K13)ˣ :=
    Units.mk0 (algebraMap (QfAffRing K13) (QfFuncField K13) (t2BadAff K13))
      (fun h0 => t2BadAff_ne_zero K13 (affToFuncField_injective K13 (by rwa [map_zero])))
  let d0 : ℕ :=
    max (max (-ordAt (Place.inf .P0) uBadK).toNat (-ordAt (Place.inf .P1) uBadK).toNat)
      (-ordAt (Place.inf .P2) uBadK).toNat + 1
  have huBad_rr : uBadK.val ∈ rrSpace (d0 • H_Z K13) := by
    intro hne p
    have heq : Units.mk0 uBadK.val hne = uBadK := by ext; rfl
    rw [heq]
    cases p with
    | inl w =>
      rw [Finsupp.smul_apply, H_Z_apply_fin, smul_zero, neg_zero]
      have hord := ordAt_fin_algebraMap w (t2BadAff_ne_zero K13)
      have heq' : uBadK = Units.mk0 (algebraMap (QfAffRing K13) (QfFuncField K13) (t2BadAff K13))
          (by intro h0; exact t2BadAff_ne_zero K13 (affToFuncField_injective K13 (by rwa [map_zero]))) := by
        ext; rfl
      change (0 : ℤ) ≤ ordAt (Place.fin w) uBadK
      rw [heq', hord]; exact Nat.cast_nonneg _
    | inr q =>
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      cases q with
      | P0 =>
        change -((d0 : ℤ) * H_Z K13 (Place.inf .P0)) ≤ ordAt (Place.inf .P0) uBadK
        rw [H_Z_apply_P0]; dsimp only [d0]; omega
      | P1 =>
        change -((d0 : ℤ) * H_Z K13 (Place.inf .P1)) ≤ ordAt (Place.inf .P1) uBadK
        rw [H_Z_apply_P1]; dsimp only [d0]; omega
      | P2 =>
        change -((d0 : ℤ) * H_Z K13 (Place.inf .P2)) ≤ ordAt (Place.inf .P2) uBadK
        rw [H_Z_apply_P2]; dsimp only [d0]; omega
  obtain ⟨f0, hf0_eq⟩ := toFuncField_surj_rrSpace d0 huBad_rr
  have hf0_ne : f0 ≠ 0 := by
    rintro rfl; rw [map_zero] at hf0_eq; exact uBadK.ne_zero hf0_eq.symm
  exact ⟨d0, f0, hf0_ne, hf0_eq⟩

/-- **Kernel Inclusion `range(pi7Endo) ⊆ ker(phi7Hom)`**:
For EVERY `y : Pic0 ℚ`, `phi7Hom (pi7Endo y) = 0`! -/
theorem phi7Hom_pi7Endo (y : Pic0 ℚ) : phi7Hom (pi7Endo y) = 0 := by
  obtain ⟨d0, f0, hf0_ne, hf0_eq⟩ := exists_K13_t2BadAff_homForm
  have hC12_nn : 0 ≤ cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK := add_nonneg (cuspDiv1_nonneg _) (cuspDiv2_nonneg _)
  have hC12_deg : degDiv (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) = 6 := by
    rw [map_add, degDiv_cuspDiv1, degDiv_cuspDiv2]; norm_num
  obtain ⟨gC, hgC_ne, hgC_mem, _⟩ := exists_avoiding_homSpace hC12_nn ∅ 4 (by rw [hC12_deg]; norm_num)
  have hgC_le : cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK ≤ divHom 4 gC hgC_ne :=
    (mem_homSpace_iff.mp hgC_mem) hgC_ne
  let S_bad : Finset (Place K13) := (divHom d0 f0 hf0_ne).support
  let S_F : Finset (Place K13) :=
    {Place.inf .P0, Place.inf .P1, Place.inf .P2} ∪
      (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support ∪
      (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support ∪
      (divHom 4 gC hgC_ne).support
  let S_pre : Finset (Place K13) := S_F.biUnion (fun u => (T2Place u).support)
  let S_K : Finset (Place K13) := S_F ∪ S_bad ∪ S_pre
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdegAB, hyK, hDA_av, hDB_av⟩ :=
    exists_disjoint_rep (mapPic0 ratToK13 y) S_K
  let E := D_B - D_A
  have hE_deg : degDiv E = 0 := by simp [E, hdegAB]
  have hgood_X : ∀ {X : Stage2.Div K13} (hX : 0 ≤ X), (∀ v ∈ S_K, X v = 0) →
      (∀ p : InfPlace, X (Place.inf p) = 0) ∧
      Disjoint X.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support ∧
      Disjoint X.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support ∧
      Disjoint X.support (divHom d0 f0 hf0_ne).support ∧
      Disjoint X.support (divHom 4 gC hgC_ne).support ∧
      (∀ p : InfPlace, T2Div X (Place.inf p) = 0) ∧
      Disjoint (T2Div X).support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support ∧
      Disjoint (T2Div X).support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support := by
    intro X hX hX_av
    have hT2_av : ∀ u ∈ S_F, T2Div X u = 0 := fun u hu => by
      have hrepr : X = ∑ v ∈ X.support, Finsupp.single v (X v) := (Finsupp.sum_single X).symm
      rw [hrepr, map_sum]
      have hsum_apply : ∀ (T : Finset (Place K13)) (g : Place K13 → Stage2.Div K13) (p : Place K13),
          (∑ i ∈ T, g i) p = ∑ i ∈ T, g i p := fun T g p => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_apply]
      exact Finset.sum_eq_zero fun v hv => by
        rw [T2Div_single, Finsupp.smul_apply, smul_eq_mul]
        have hv_not : v ∉ (T2Place u).support := fun h =>
          (Finsupp.mem_support_iff.mp hv) (hX_av v
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, h⟩)))
        have hu_not : u ∉ (T2Place v).support := fun h => hv_not (T2Place_mem_support_symm.mp h)
        rw [Finsupp.notMem_support_iff.mp hu_not, mul_zero]
    refine ⟨fun p => hX_av _ (by cases p <;> simp [S_K, S_F]),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hX_av v (by simp [S_K, S_F, hv])),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hX_av v (by simp [S_K, S_F, hv])),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hX_av v (by simp [S_K, S_bad, hv])),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hX_av v (by simp [S_K, S_F, hv])),
      fun p => hT2_av _ (by cases p <;> simp [S_F]),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hT2_av v (by simp [S_F, hv])),
      Finset.disjoint_right.mpr fun v hv => Finsupp.notMem_support_iff.mpr (hT2_av v (by simp [S_F, hv]))⟩
  obtain ⟨hinfA, hdA1, hdA2, _, _, hinfTA, hdTA1, hdTA2⟩ := hgood_X hDA_nn hDA_av
  obtain ⟨hinfB, hdB1, hdB2, _, _, hinfTB, hdTB1, hdTB2⟩ := hgood_X hDB_nn hDB_av
  let L := AlgebraicClosure K13
  let ψ : K13 →+* L := algebraMap K13 L
  have hψ_eval : ∀ {X : Stage2.Div K13} (hX : 0 ≤ X),
      (∀ p : InfPlace, X (Place.inf p) = 0) →
      Disjoint X.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support →
      Disjoint X.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support →
      ψ (evalDiv F1_ratio_K13 X) = evalDiv (mapFuncU ψ F1_ratio_K13) (mapDiv ψ X) := by
    intro X hX hinf hd1 hd2
    have h := map_evalDiv_divHomRatio ψ F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero hX hinf hd1 hd2
    have hu : mapFuncU ψ F1_ratio_K13 =
        toFuncFieldUnit 6 (mapV 6 ψ F1_V6_K13) (fun h0 => F1_V6_K13_ne_zero (by
          funext r; exact ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))) /
        toFuncFieldUnit 6 (mapV 6 ψ F1Conj_V6_K13) (fun h0 => F1Conj_V6_K13_ne_zero (by
          funext r; exact ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))) := by
      ext
      change mapFunc ψ (toFuncField 6 F1_V6_K13 / toFuncField 6 F1Conj_V6_K13) =
        toFuncField 6 (mapV 6 ψ F1_V6_K13) / toFuncField 6 (mapV 6 ψ F1Conj_V6_K13)
      rw [map_div₀, mapFunc_toFuncField, mapFunc_toFuncField]
    rw [hu]; exact h
  have hL_one : evalDiv (mapFuncU ψ F1_ratio_K13) (T2Div (mapDiv ψ E) + (3 : ℤ) • mapDiv ψ E) = 1 := by
    have hEL_av_eff : ∀ {X : Stage2.Div K13} (hX : 0 ≤ X), (∀ v ∈ S_K, X v = 0) →
        ∀ v ∈ (mapDiv ψ X).support,
          (∀ p : InfPlace, v ≠ Place.inf p) ∧
          v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
            (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support ∧
          v ∉ (mapDiv ψ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
      intro X hX hX_av v hv
      obtain ⟨hinfX, _, _, hdXf0, hdXgC, _, _, _⟩ := hgood_X hX hX_av
      have hinfXL := mapDiv_inf_eq_zero_of_affine ψ hX hinfX
      have hnot_inf : ∀ p : InfPlace, v ≠ Place.inf p := fun p hp =>
        (Finsupp.mem_support_iff.mp hv) (by rw [hp]; exact hinfXL p)
      have hf0L_ne : mapV d0 ψ f0 ≠ 0 := fun h0 => hf0_ne (funext fun r =>
        ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))
      have hdXf0L := disjoint_mapDiv_divHom ψ hf0_ne hX hdXf0
      have hbad_not : v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
          (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support := by
        cases v with
        | inr p => exact absurd rfl (hnot_inf p)
        | inl w =>
          have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdXf0L hv)
          rw [divHom, Finsupp.add_apply, Finsupp.smul_apply, H_Z_apply_fin, smul_zero, add_zero,
            divFuncRaw_apply] at h0
          have hu_eq : toFuncFieldUnit d0 (mapV d0 ψ f0) hf0L_ne =
              Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
                (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))) := by
            ext
            change toFuncField d0 (mapV d0 ψ f0) =
              algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L)
            rw [← mapFunc_toFuncField, hf0_eq, mapFunc_algebraMap_aff]
            congr 1
            simp only [t2BadAff, map_mul, t2Den, t2P3, t2E3z, t2Disc, t2E1z, t2E2z,
              map_add, map_sub, map_pow, map_ofNat, map_neg, map_one, mapAff_affX, mapAff_affY]
          rw [Finsupp.mem_support_iff, divFuncRaw_apply, ← hu_eq]
          exact not_not.mpr h0
      have hgCL_ne : mapV 4 ψ gC ≠ 0 := fun h0 => hgC_ne (funext fun r =>
        ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))
      have hdXgCL := disjoint_mapDiv_divHom ψ hgC_ne hX hdXgC
      have hC_not : v ∉ (mapDiv ψ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
        have hleL : mapDiv ψ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) ≤ divHom 4 (mapV 4 ψ gC) hgCL_ne := by
          have hsub_nn : 0 ≤ divHom 4 gC hgC_ne - (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) :=
            sub_nonneg.mpr hgC_le
          have hmap_nn : 0 ≤ mapDiv ψ (divHom 4 gC hgC_ne - (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)) := by
            rw [mapDiv, specDiv_of_nonneg (R := K13) ψ hsub_nn]
            exact specEff_nonneg (R := K13) ψ hsub_nn
          have hspec_gC : mapDiv ψ (divHom 4 gC hgC_ne) = divHom 4 (mapV 4 ψ gC) hgCL_ne := by
            have h := specDiv_divHom_primitive (R := K13) (K := K13) ψ gC hgCL_ne
            have hid : mapV 4 (algebraMap K13 K13) gC = gC := rfl
            have hcongr : ∀ {u v : V 4 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
                divHom 4 u hu = divHom 4 v hv := by rintro _ _ _ _ rfl; rfl
            change specDiv K13 ψ (divHom 4 gC hgC_ne) = _
            rw [hcongr hgC_ne (by rwa [hid]) hid.symm]; exact h
          rw [map_sub, hspec_gC] at hmap_nn
          exact sub_nonneg.mp hmap_nn
        have hnnL : 0 ≤ mapDiv ψ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
          rw [mapDiv, specDiv_of_nonneg (R := K13) ψ hC12_nn]
          exact specEff_nonneg (R := K13) ψ hC12_nn
        have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdXgCL hv)
        have hv1 := hnnL v; simp only [Finsupp.zero_apply] at hv1
        have hv2 := hleL v
        rw [Finsupp.mem_support_iff]
        omega
      exact ⟨hnot_inf, hbad_not, hC_not⟩
    have hEL_av : ∀ v ∈ (mapDiv ψ E).support,
        (∀ p : InfPlace, v ≠ Place.inf p) ∧
        v ∉ (divFuncRaw (Units.mk0 (algebraMap (QfAffRing L) (QfFuncField L) (t2BadAff L))
          (fun h0 => t2BadAff_ne_zero L (affToFuncField_injective L (by rwa [map_zero]))))).support ∧
        v ∉ (mapDiv ψ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := fun v hv => by
      have h1 : v ∈ (mapDiv ψ D_B).support ∨ v ∈ (mapDiv ψ D_A).support := by
        rw [show E = D_B - D_A from rfl, map_sub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
        by_contra hnot; push Not at hnot
        rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hv
        exact hv rfl
      rcases h1 with hB | hA
      · exact hEL_av_eff hDB_nn hDB_av v hB
      · exact hEL_av_eff hDA_nn hDA_av v hA
    exact (evalDiv_F1_ratio_pi7Div_eq_one_of_avoid ψ (by rw [degDiv_mapDiv, hE_deg]) hEL_av).2
  -- Step 4: pull `evalDiv F1_ratio_K13 (T2Div E + 3 • E) = 1` back from `L` to `K13`!
  let P_A : Stage2.Div K13 := T2Div D_A + (3 : ℤ) • D_A
  let P_B : Stage2.Div K13 := T2Div D_B + (3 : ℤ) • D_B
  have hPA_nn : 0 ≤ P_A := add_nonneg (T2Div_nonneg hDA_nn) (smul_nonneg (by norm_num) hDA_nn)
  have hPB_nn : 0 ≤ P_B := add_nonneg (T2Div_nonneg hDB_nn) (smul_nonneg (by norm_num) hDB_nn)
  have hPA_inf : ∀ p : InfPlace, P_A (Place.inf p) = 0 := fun p => by
    simp [P_A, hinfTA p, hinfA p]
  have hPB_inf : ∀ p : InfPlace, P_B (Place.inf p) = 0 := fun p => by
    simp [P_B, hinfTB p, hinfB p]
  have hdisj_add : ∀ {X Y : Stage2.Div K13} {S : Finset (Place K13)},
      Disjoint X.support S → Disjoint Y.support S →
      Disjoint (X + (3 : ℤ) • Y).support S := fun hX hY => by
    rw [Finset.disjoint_left]; intro v hv hvS
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
    rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX.symm hvS),
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hY.symm hvS)] at hv
    omega
  have hdPA1 : Disjoint P_A.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support :=
    hdisj_add hdTA1 hdA1
  have hdPA2 : Disjoint P_A.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support :=
    hdisj_add hdTA2 hdA2
  have hdPB1 : Disjoint P_B.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support :=
    hdisj_add hdTB1 hdB1
  have hdPB2 : Disjoint P_B.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support :=
    hdisj_add hdTB2 hdB2
  have hPB_sub_PA : T2Div E + (3 : ℤ) • E = P_B - P_A := by
    simp only [E, P_B, P_A, map_sub, smul_sub]; abel
  have hdisj_F1_of_pair : ∀ {X : Stage2.Div K13},
      Disjoint X.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support →
      Disjoint X.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support →
      Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := fun h1 h2 => by
    rw [Finset.disjoint_left]; intro v hv hvC
    have h7 : (7 : ℤ) * (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) v =
        divHom 6 F1_V6_K13 F1_V6_K13_ne_zero v - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v := by
      have h := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
      rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h ⊢
      linarith
    rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h1 hv),
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h2 hv), sub_self] at h7
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  have hdPA_C := hdisj_F1_of_pair hdPA1 hdPA2
  have hdPB_C := hdisj_F1_of_pair hdPB1 hdPB2
  have hdPE_C : Disjoint (T2Div E + (3 : ℤ) • E).support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support := by
    rw [hPB_sub_PA, Finset.disjoint_left]; intro v hv hvC
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdPB_C.symm hvC),
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdPA_C.symm hvC), sub_self] at hv
    exact hv rfl
  have hordK_of_disj : ∀ {X : Stage2.Div K13},
      Disjoint X.support (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK).support →
      ∀ v ∈ X.support, ordAt v F1_ratio_K13 = 0 := fun hX v hv => by
    have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
    rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv), mul_zero] at h1
    exact h1
  have hordL_of_disj_eff : ∀ {X : Stage2.Div K13} (hX : 0 ≤ X),
      Disjoint X.support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support →
      Disjoint X.support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support →
      ∀ v ∈ (mapDiv ψ X).support, ordAt v (mapFuncU ψ F1_ratio_K13) = 0 := fun hX h1 h2 v hv => by
    have h1L := disjoint_mapDiv_divHom ψ F1_V6_K13_ne_zero hX h1
    have h2L := disjoint_mapDiv_divHom ψ F1Conj_V6_K13_ne_zero hX h2
    have hF1L_ne : mapV 6 ψ F1_V6_K13 ≠ 0 := fun h0 => F1_V6_K13_ne_zero (funext fun r =>
      ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))
    have hF1cL_ne : mapV 6 ψ F1Conj_V6_K13 ≠ 0 := fun h0 => F1Conj_V6_K13_ne_zero (funext fun r =>
      ψ.injective ((congrFun h0 r).trans (map_zero ψ).symm))
    have h0a := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h1L hv)
    have h0b := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h2L hv)
    have hu : mapFuncU ψ F1_ratio_K13 =
        toFuncFieldUnit 6 (mapV 6 ψ F1_V6_K13) hF1L_ne /
        toFuncFieldUnit 6 (mapV 6 ψ F1Conj_V6_K13) hF1cL_ne := by
      ext
      change mapFunc ψ (toFuncField 6 F1_V6_K13 / toFuncField 6 F1Conj_V6_K13) =
        toFuncField 6 (mapV 6 ψ F1_V6_K13) / toFuncField 6 (mapV 6 ψ F1Conj_V6_K13)
      rw [map_div₀, mapFunc_toFuncField, mapFunc_toFuncField]
    rw [hu, ordAt_div]
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply] at h0a h0b
    linarith
  have hK_one : evalDiv F1_ratio_K13 (T2Div E + (3 : ℤ) • E) = 1 := by
    have hPB_eq_PA : evalDiv F1_ratio_K13 P_B = evalDiv F1_ratio_K13 P_A := by
      apply ψ.injective
      rw [hψ_eval hPB_nn hPB_inf hdPB1 hdPB2, hψ_eval hPA_nn hPA_inf hdPA1 hdPA2]
      have hmap_sub : mapDiv ψ P_B = (T2Div (mapDiv ψ E) + (3 : ℤ) • mapDiv ψ E) + mapDiv ψ P_A := by
        rw [← mapDiv_T2Div, ← map_zsmul, ← map_add, hPB_sub_PA, map_sub, sub_add_cancel]
      have hord_diff : ∀ w ∈ (T2Div (mapDiv ψ E) + (3 : ℤ) • mapDiv ψ E).support,
          ordAt w (mapFuncU ψ F1_ratio_K13) = 0 := fun w hw => by
        rw [show T2Div (mapDiv ψ E) + (3 : ℤ) • mapDiv ψ E = mapDiv ψ P_B - mapDiv ψ P_A by
          rw [hmap_sub, add_sub_cancel_right]] at hw
        have h1 : w ∈ (mapDiv ψ P_B).support ∨ w ∈ (mapDiv ψ P_A).support := by
          rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hw
          by_contra hnot; push Not at hnot
          rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, sub_self] at hw
          exact hw rfl
        rcases h1 with hB | hA
        · exact hordL_of_disj_eff hPB_nn hdPB1 hdPB2 w hB
        · exact hordL_of_disj_eff hPA_nn hdPA1 hdPA2 w hA
      rw [hmap_sub, evalDiv_add _ hord_diff (hordL_of_disj_eff hPA_nn hdPA1 hdPA2), hL_one, one_mul]
    have hmul : evalDiv F1_ratio_K13 (T2Div E + (3 : ℤ) • E) * evalDiv F1_ratio_K13 P_A =
        evalDiv F1_ratio_K13 P_B := by
      rw [← evalDiv_add F1_ratio_K13 (hordK_of_disj hdPE_C) (hordK_of_disj hdPA_C),
        hPB_sub_PA, sub_add_cancel]
    rw [hPB_eq_PA] at hmul
    exact mul_right_cancel₀ (evalDiv_F1_ratio_ne_zero hdPA_C) (by rw [hmul, one_mul])
  -- Step 5: compare with a `ℚ`-representative `D` of `pi7Endo y` via `evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq`!
  obtain ⟨D, hD_deg, hpi_rat, hdisjD⟩ := exists_rat_rep_disj_cusps (pi7Endo y)
  have hPE_deg : degDiv (T2Div E + (3 : ℤ) • E) = 0 := by
    rw [map_add, map_zsmul, degDiv_T2Div, hE_deg]; ring
  have hpic_eq : mkPic0 (mapDiv ratToK13 D) (by rw [degDiv_mapDiv, hD_deg]) =
      mkPic0 (T2Div E + (3 : ℤ) • E) hPE_deg := by
    rw [← mapDiv_mkPic0 (hD := hD_deg), ← hpi_rat, mapPic0_pi7Endo, hyK]
    change pi7Endo (mkPic0 E hE_deg) = mkPic0 (T2Div E + (3 : ℤ) • E) hPE_deg
    rfl
  obtain ⟨z, hz, heqz⟩ := evalDiv_F1_ratio_eq_mul_pow7_of_mkPic0_eq
    (by rw [degDiv_mapDiv, hD_deg]) hPE_deg hdisjD hdPE_C hpic_eq
  rw [hK_one, one_mul] at heqz
  obtain ⟨w, hw, heqw⟩ := phi7Hom_spec hD_deg hdisjD
  rw [← hpi_rat] at heqw
  have hmatch : (K13.ofOK OK13.eps13) ^ (phi7Hom (pi7Endo y)).val * w ^ 7 =
      (K13.ofOK OK13.eps13) ^ (0 : ZMod 7).val * z ^ 7 := by
    rw [← heqw, heqz]; simp
  exact eps13_pow_eq_pow7_unique hw hz hmatch

end Stage3
end BdmtvSplitCartan13
