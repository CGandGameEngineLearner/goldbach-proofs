import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCorresp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalReadout

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 4 Local Height Evaluation Bridge and `D3_relation`

Provides:
1. Rational point divisor difference `divDiffPt`, rational function `gRelUnitQ`, and exact divisor
   relation `D3_relation` (plus its 7-adic base change `D3_relation_Q7`).
2. `h7LocQ7_eq_h7Raw_of_in_quadB` removing the `Disjoint (tinyDiv L_D).support E.1.support` condition.
3. Exact mod-`7^5` evaluation bridge for `log7 (evalDiv u D)` on tiny divisors and rational points,
   and chain transition units `uChainA`, `uChainB`, `uL10Q7`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix
/-! ## Section 2: `divDiffPt` and Exact `D3_relation` over `ℚ` and `ℚ_[7]` -/

/-- Degree-0 rational divisor `[P] - [Q]` in `Stage2.Div0 ℚ`. -/
noncomputable def divDiffPt (P Q : Stage2.QfPoint ℚ) : Stage2.Div0 ℚ :=
  ⟨Finsupp.single (Stage2.ptPlace P) 1 - Finsupp.single (Stage2.ptPlace Q) 1, by
    change Stage2.degDiv (Finsupp.single (Stage2.ptPlace P) 1 - Finsupp.single (Stage2.ptPlace Q) 1) = 0
    rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
      Stage2.placeDeg_ptPlace]; ring⟩

/-- Degree-2 forms `Z * (X - Z)` and `Y^2 - X * Z` over `ℤ_[7]` for `g_rel`. -/
noncomputable def gRelNumZ7 : Stage2.V 2 ℤ_[7] :=
  Stage2.mulV 1 1 (Stage2.linFormV1 0 0 1) (Stage2.linFormV1 1 0 (-1))

noncomputable def gRelDenZ7 : Stage2.V 2 ℤ_[7] :=
  Stage2.monToV 2 0 2 0 - Stage2.monToV 2 1 0 1

def gRelNum_list5 : List ℕ := [0, 0, 1, 0, 0, 16806]
def gRelDen_list5 : List ℕ := [0, 0, 16806, 1, 0, 0]
def L0_list5 : List ℕ := [0, 1, 3]
def uqA_list5 : List ℕ := [16805, 16805, 16805, 1, 16795, 6, 6, 16, 8, 0, 1, 8, 16800, 6]
def uqB_list5 : List ℕ := [16806, 10373, 3943, 3945, 4, 10377, 3947, 10381, 4, 1, 2, 2, 2, 1]
def u0_cube_list5 : List ℕ := [1, 6, 21, 44, 78, 165, 416, 396, 315, 16720, 16699, 16538, 16555, 16542, 16667, 1, 6, 16729, 161, 223, 207, 16695]

private theorem gRelNum_Q_ne : Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1 ≠ 0 := by
  refine Stage2.mulV_ne_zero ?_ ?_
  · intro h0
    have h := Stage2.evalV_linFormV1 (0 : ℚ) 0 1 1 0 1 (by unfold qfPoly; ring)
    change Stage2.evalV 1 Stage2.certLineZ_V1 1 0 1 = _ at h
    rw [h0, Stage2.evalV_zero] at h; norm_num at h
  · intro h0
    have h := Stage2.evalV_linFormV1 (1 : ℚ) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
    change Stage2.evalV 1 Stage2.certLineXmZ_V1 1 0 0 = _ at h
    rw [h0, Stage2.evalV_zero] at h; norm_num at h

private theorem gRelDen_Q_ne : Stage2.certConicY2mXZ_V2 ≠ 0 := fun h0 => by
  have h := Stage2.evalV_certConicY2mXZ 0 1 0 (by unfold qfPoly; ring)
  rw [h0, Stage2.evalV_zero] at h; norm_num at h

/-- Rational function `g_rel = Z * (X - Z) / (Y^2 - X * Z)` in `(QfFuncField ℚ)ˣ`. -/
noncomputable def gRelUnitQ : (Stage2.QfFuncField ℚ)ˣ :=
  Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1) gRelNum_Q_ne /
  Stage2.toFuncFieldUnit 2 Stage2.certConicY2mXZ_V2 gRelDen_Q_ne

/-- Exact rational divisor relation `D₃ = -2 D₁ - D₂ + 3 D₄ + div(g_rel)` over `ℚ`. -/
theorem D3_relation :
    divDiffPt (Stage2.P3_pt ℚ) (Stage2.P0_pt ℚ) =
      (-2 : ℤ) • divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ) -
      divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ) +
      (3 : ℤ) • divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ) +
      Stage2.divFunc gRelUnitQ := by
  apply Subtype.ext
  have h1 : Stage2.divFuncRaw gRelUnitQ =
      Stage2.divHom 2 (Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1) gRelNum_Q_ne -
      Stage2.divHom 2 Stage2.certConicY2mXZ_V2 gRelDen_Q_ne := by
    ext v; simp only [gRelUnitQ, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div,
      Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hZ_ne : Stage2.certLineZ_V1 ≠ 0 := fun h0 => gRelNum_Q_ne (by rw [h0, map_zero, LinearMap.zero_apply])
  have hXmZ_ne : Stage2.certLineXmZ_V1 ≠ 0 := fun h0 => gRelNum_Q_ne (by rw [h0, map_zero])
  have hnum : Stage2.divHom 2 (Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1) gRelNum_Q_ne =
      Stage2.H_Z ℚ + (Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ)) 1 +
        Finsupp.single (Stage2.ptPlace (Stage2.P3_pt ℚ)) 1 +
        Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ)) 1 +
        Finsupp.single (Stage2.ptPlace (Stage2.P5_pt ℚ)) 1) := by
    rw [Stage2.divHom_mulV 1 1 _ _ hZ_ne hXmZ_ne gRelNum_Q_ne]
    exact congrArg₂ (· + ·) (by convert Stage2.divHom_certLineZ) (by convert Stage2.divHom_certLineXmZ)
  have hden : Stage2.divHom 2 Stage2.certConicY2mXZ_V2 gRelDen_Q_ne =
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℚ)) 1 +
      (4 : ℤ) • Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ)) 1 +
      Finsupp.single (Stage2.ptPlace (Stage2.P5_pt ℚ)) 1 := by
    convert Stage2.divHom_certConicY2mXZ
  change (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P0_pt ℚ)).1 =
    (-2 : ℤ) • (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ)).1 -
    (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ)).1 +
    (3 : ℤ) • (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ)).1 +
    Stage2.divFuncRaw gRelUnitQ
  rw [h1, hnum, hden]
  simp only [divDiffPt, Stage2.H_Z, Stage2.ptPlace_P0, Stage2.ptPlace_P1, Stage2.ptPlace_P2]
  ext v
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

private theorem gRelNumZ7_Q7_eq :
    Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelNumZ7 =
      Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) (Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1) := by
  have hL : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 0 0 1) =
      Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) Stage2.certLineZ_V1 := by
    simp [Stage2.certLineZ_V1, Stage2.linFormV1, Stage2.mapV_monToV]
  have hR : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 1 0 (-1)) =
      Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) Stage2.certLineXmZ_V1 := by
    simp [Stage2.certLineXmZ_V1, Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_neg, Stage2.mapV_monToV]
  unfold gRelNumZ7
  rw [Stage2.mapV_mulV 1 1, Stage2.mapV_mulV 1 1, hL, hR]

private theorem gRelDenZ7_Q7_eq :
    Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelDenZ7 =
      Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) Stage2.certConicY2mXZ_V2 := by
  simp only [gRelDenZ7, Stage2.certConicY2mXZ_V2, Stage2.mapV_sub, Stage2.mapV_monToV]

theorem gRelNum_Q7_ne : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelNumZ7 ≠ 0 := by
  rw [gRelNumZ7_Q7_eq]
  intro h0; apply gRelNum_Q_ne; ext m
  exact (algebraMap ℚ ℚ_[7]).injective ((congrFun h0 m).trans (map_zero _).symm)

theorem gRelDen_Q7_ne : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelDenZ7 ≠ 0 := by
  rw [gRelDenZ7_Q7_eq]
  intro h0; apply gRelDen_Q_ne; ext m
  exact (algebraMap ℚ ℚ_[7]).injective ((congrFun h0 m).trans (map_zero _).symm)

/-- Base-changed `g_rel` unit over `ℚ_[7]`. -/
noncomputable def gRelUnitQ7 : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelNumZ7) gRelNum_Q7_ne /
  Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelDenZ7) gRelDen_Q7_ne

private theorem mapDiv_gRelUnitQ :
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Stage2.divFuncRaw gRelUnitQ) = Stage2.divFuncRaw gRelUnitQ7 := by
  have h1 : Stage2.divFuncRaw gRelUnitQ =
      Stage2.divHom 2 (Stage2.mulV 1 1 Stage2.certLineZ_V1 Stage2.certLineXmZ_V1) gRelNum_Q_ne -
      Stage2.divHom 2 Stage2.certConicY2mXZ_V2 gRelDen_Q_ne := by
    ext v; simp only [gRelUnitQ, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div,
      Finsupp.sub_apply, Finsupp.add_apply]; ring
  have h2 : Stage2.divFuncRaw gRelUnitQ7 =
      Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelNumZ7) gRelNum_Q7_ne -
      Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) gRelDenZ7) gRelDen_Q7_ne := by
    ext v; simp only [gRelUnitQ7, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div,
      Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hcongr : ∀ {u1 u2 : Stage2.V 2 ℚ_[7]} (h : u1 = u2) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0),
      Stage2.divHom 2 u1 h1 = Stage2.divHom 2 u2 h2 := by rintro _ _ rfl _ _; rfl
  rw [h1, map_sub, Stage2.mapDiv_divHom, Stage2.mapDiv_divHom, h2]
  exact congrArg₂ (· - ·)
    (hcongr gRelNumZ7_Q7_eq.symm _ gRelNum_Q7_ne)
    (hcongr gRelDenZ7_Q7_eq.symm _ gRelDen_Q7_ne)

theorem D3_relation_Q7 :
    Finsupp.single (Stage2.ptPlace (Stage2.P3_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1 =
      (-2 : ℤ) • (Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
      (Finsupp.single (Stage2.ptPlace (Stage2.P2_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) +
      (3 : ℤ) • (Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) +
      Stage2.divFuncRaw gRelUnitQ7 := by
  have h := congrArg (fun D : Stage2.Div0 ℚ => Stage2.mapDiv (algebraMap ℚ ℚ_[7]) D.1) D3_relation
  have hP0 : Stage2.mapPt (algebraMap ℚ ℚ_[7]) (Stage2.P0_pt ℚ) = Stage2.P0_pt ℚ_[7] := by
    rw [Stage2.P0_pt, Stage2.P0_pt, Stage2.mapPt]
    change Stage2.mkPt (algebraMap ℚ ℚ_[7] 1) (algebraMap ℚ ℚ_[7] 0) (algebraMap ℚ ℚ_[7] 0) _ _ =
      Stage2.mkPt 1 0 0 _ _
    rw [Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, divDiffPt, Stage2.divFunc,
    map_add, map_sub, map_zsmul, Stage2.mapDiv_ptPlace, hP0, Stage2.mapPt_P1, Stage2.mapPt_P2,
    Stage2.mapPt_P3, Stage2.mapPt_P4, mapDiv_gRelUnitQ] at h
  simpa only [Stage2.ptPlace_P0] using h

/-! ## Section 3: Mod-`7^5` `evalDiv` & `h7Loc` Evaluation Bridge -/

/-- Drops the `Disjoint (tinyDiv L_D).support E.1.support` hypothesis whenever `L_E ⊂ quadB`. -/
theorem h7LocQ7_eq_h7Raw_of_in_quadB {D E : Stage2.Div0 ℚ_[7]}
    (hDE : Disjoint D.1.support E.1.support)
    {L_D L_E : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (hdisj : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (hE_in_B : ∀ t₂ ∈ L_E, t₂.1 ∈ quadB.toFinset)
    (hLE_D : Disjoint (tinyDiv L_E).support D.1.support)
    {f_D g_E : (Stage2.QfFuncField ℚ_[7])ˣ}
    (hf : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw f_D)
    (hg : 659 • E.1 = tinyDiv L_E + Stage2.divFuncRaw g_E) :
    h7LocQ7 D E = h7Raw D L_D L_E hdisj f_D g_E := by
  obtain ⟨L_DA, f_DA, hDA_q, hDA_E, hf_DA⟩ := quadA.exists_avoiding_tiny_decomp D E.1.support
  have hDA_notB : ∀ t₁ ∈ L_DA, t₁.1 ∉ quadB.toFinset := fun t₁ ht₁ =>
    Finset.disjoint_left.mp disjoint_quadA_quadB (hDA_q t₁ ht₁)
  have hDA_LE : ∀ t₁ ∈ L_DA, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
    hDA_notB t₁ ht₁ (heq ▸ hE_in_B t₂ ht₂)
  rw [h7LocQ7_eq_h7Raw_of_disj_quadB hDE hDA_LE hDA_notB hDA_E hLE_D hf_DA hg]
  exact h7Raw_eq_left hDA_LE hdisj hLE_D hf_DA hf

def tinyScale (z : ℤ) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) : List (Disk11 × ℤ_[7] × ℤ_[7]) :=
  match z with
  | Int.ofNat n => tinyRepN n L
  | Int.negSucc n => tinyNeg (tinyRepN (n + 1) L)

theorem tinyDiv_tinyScale (z : ℤ) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv (tinyScale z L) = z • tinyDiv L := by
  cases z with
  | ofNat n =>
    simp only [tinyScale, tinyDiv_tinyRepN, Int.ofNat_eq_natCast, natCast_zsmul]
  | negSucc n =>
    simp only [tinyScale, tinyDiv_tinyNeg, tinyDiv_tinyRepN, negSucc_zsmul]

private theorem mem_tinyRepN_disk {n : ℕ} {L : List (Disk11 × ℤ_[7] × ℤ_[7])} {t : Disk11 × ℤ_[7] × ℤ_[7]}
    (ht : t ∈ tinyRepN n L) : t ∈ L := by
  induction n with
  | zero => simp [tinyRepN] at ht
  | succ k ih =>
    simp only [tinyRepN, List.mem_append] at ht
    rcases ht with h | h
    · exact h
    · exact ih h

theorem mem_tinyScale_disk {z : ℤ} {L : List (Disk11 × ℤ_[7] × ℤ_[7])} {t : Disk11 × ℤ_[7] × ℤ_[7]}
    (ht : t ∈ tinyScale z L) : ∃ s ∈ L, s.1 = t.1 := by
  cases z with
  | ofNat n => exact ⟨t, mem_tinyRepN_disk ht, rfl⟩
  | negSucc n =>
    exact ⟨(t.1, t.2.2, t.2.1), mem_tinyRepN_disk (mem_tinyNeg_iff.mp ht), rfl⟩

theorem pairTinyList_tinyScale_left (z : ℤ) (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h1 : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1)
    (h2 : ∀ t₁ ∈ tinyScale z L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList (tinyScale z L₁) L₂ h2 = (z : ℤ_[7]) * pairTinyList L₁ L₂ h1 := by
  cases z with
  | ofNat n =>
    simpa only [tinyScale, Int.ofNat_eq_natCast, Int.cast_natCast] using
      pairTinyList_tinyRepN_left n L₁ L₂ h1
  | negSucc n =>
    have hneg := pairTinyList_tinyNeg_left (tinyRepN (n + 1) L₁) L₂ h2
    have hrep := pairTinyList_tinyRepN_left (n + 1) L₁ L₂ h1
    change pairTinyList (tinyNeg (tinyRepN (n + 1) L₁)) L₂ h2 = -((n + 1 : ℕ) : ℤ_[7]) * pairTinyList L₁ L₂ h1
    rw [hneg, hrep]; ring

theorem pairTinyList_tinyScale_right (z : ℤ) (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h1 : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1)
    (h2 : ∀ t₁ ∈ L₁, ∀ t₂ ∈ tinyScale z L₂, t₂.1 ≠ t₁.1) :
    pairTinyList L₁ (tinyScale z L₂) h2 = (z : ℤ_[7]) * pairTinyList L₁ L₂ h1 := by
  rw [pairTinyList_symm, pairTinyList_tinyScale_left z L₂ L₁
    (fun t₂ ht₂ t₁ ht₁ => (h1 t₁ ht₁ t₂ ht₂).symm)
    (fun t₂ ht₂ t₁ ht₁ => (h2 t₁ ht₁ t₂ ht₂).symm),
    pairTinyList_symm]

private theorem evalDiv_ne_zero_of_ord0 (u : (Stage2.QfFuncField ℚ_[7])ˣ) {D : Stage2.Div ℚ_[7]}
    (h : ∀ v ∈ D.support, Stage2.ordAt v u = 0) : Stage2.evalDiv u D ≠ 0 := by
  apply evalDiv_ne_zero_of_disj u
  rw [Finset.disjoint_right]
  intro v hv hu
  rw [Finsupp.mem_support_iff, Stage2.divFuncRaw_apply] at hu
  exact hu (h v hv)

theorem log7_evalDiv_mul {u₁ u₂ : (Stage2.QfFuncField ℚ_[7])ˣ} {D : Stage2.Div ℚ_[7]}
    (h1 : ∀ v ∈ D.support, Stage2.ordAt v u₁ = 0)
    (h2 : ∀ v ∈ D.support, Stage2.ordAt v u₂ = 0) :
    log7 (Stage2.evalDiv (u₁ * u₂) D) = log7 (Stage2.evalDiv u₁ D) + log7 (Stage2.evalDiv u₂ D) := by
  rw [Stage2.evalDiv_mul u₁ u₂ h1 h2,
    log7_mul (evalDiv_ne_zero_of_ord0 u₁ h1) (evalDiv_ne_zero_of_ord0 u₂ h2)]

private theorem log7_evalDiv_npow {u : (Stage2.QfFuncField ℚ_[7])ˣ} {D : Stage2.Div ℚ_[7]}
    (hu : ∀ v ∈ D.support, Stage2.ordAt v u = 0) (n : ℕ) :
    log7 (Stage2.evalDiv (u ^ n) D) = (n : ℤ_[7]) * log7 (Stage2.evalDiv u D) := by
  induction n with
  | zero =>
    have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D = 1 := by
      unfold Stage2.evalDiv
      refine Finset.prod_eq_one fun v _ => ?_
      change (Stage2.normRes v 1) ^ (D v) = 1
      rw [Stage2.normRes_one, one_zpow]
    rw [pow_zero, h1, log7_one, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hk : ∀ v ∈ D.support, Stage2.ordAt v (u ^ k) = 0 := fun v hv => by
      rw [Stage2.ordAt_pow, hu v hv, mul_zero]
    rw [pow_succ, log7_evalDiv_mul hk hu, ih, Nat.cast_succ]; ring

theorem log7_evalDiv_zpow {u : (Stage2.QfFuncField ℚ_[7])ˣ} {D : Stage2.Div ℚ_[7]}
    (hu : ∀ v ∈ D.support, Stage2.ordAt v u = 0) (e : ℤ) :
    log7 (Stage2.evalDiv (u ^ e) D) = (e : ℤ_[7]) * log7 (Stage2.evalDiv u D) := by
  cases e with
  | ofNat n =>
    change log7 (Stage2.evalDiv (u ^ (n : ℤ)) D) = _
    rw [zpow_natCast, log7_evalDiv_npow hu n]; simp
  | negSucc n =>
    have hpos : ∀ v ∈ D.support, Stage2.ordAt v (u ^ (n + 1)) = 0 := fun v hv => by
      rw [Stage2.ordAt_pow, hu v hv, mul_zero]
    have hneg : ∀ v ∈ D.support, Stage2.ordAt v (u ^ Int.negSucc n) = 0 := fun v hv => by
      rw [Stage2.ordAt_zpow, hu v hv, mul_zero]
    have hm := log7_evalDiv_mul hneg hpos
    rw [zpow_negSucc, inv_mul_cancel] at hm
    have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D = 1 := by
      unfold Stage2.evalDiv
      refine Finset.prod_eq_one fun v _ => ?_
      change (Stage2.normRes v 1) ^ (D v) = 1
      rw [Stage2.normRes_one, one_zpow]
    rw [h1, log7_one, log7_evalDiv_npow hu (n + 1)] at hm
    change log7 (Stage2.evalDiv (u ^ Int.negSucc n) D) = -((n + 1 : ℕ) : ℤ_[7]) * log7 (Stage2.evalDiv u D)
    linear_combination -hm

private theorem log7_evalDiv_finset_prod {ι : Type*} (s : Finset ι)
    (u : ι → (Stage2.QfFuncField ℚ_[7])ˣ) {D : Stage2.Div ℚ_[7]}
    (hu : ∀ i ∈ s, ∀ v ∈ D.support, Stage2.ordAt v (u i) = 0) :
    log7 (Stage2.evalDiv (∏ i ∈ s, u i) D) = ∑ i ∈ s, log7 (Stage2.evalDiv (u i) D) := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D = 1 := by
      unfold Stage2.evalDiv
      refine Finset.prod_eq_one fun v _ => ?_
      change (Stage2.normRes v 1) ^ (D v) = 1
      rw [Stage2.normRes_one, one_zpow]
    rw [Finset.prod_empty, h1, log7_one, Finset.sum_empty]
  | insert a t hat ih =>
    have ha : ∀ v ∈ D.support, Stage2.ordAt v (u a) = 0 := hu a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, ∀ v ∈ D.support, Stage2.ordAt v (u i) = 0 := fun i hi =>
      hu i (Finset.mem_insert_of_mem hi)
    have hprod_ord : ∀ v ∈ D.support, Stage2.ordAt v (∏ i ∈ t, u i) = 0 := fun v hv => by
      have h : ∀ (r : Finset ι), (∀ i ∈ r, Stage2.ordAt v (u i) = 0) →
          Stage2.ordAt v (∏ i ∈ r, u i) = 0 := fun r hr => by
        induction r using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Stage2.ordAt_one]
        | insert b r' hbr' ihr =>
          rw [Finset.prod_insert hbr', Stage2.ordAt_mul, hr b (Finset.mem_insert_self b r'),
            ihr (fun i hi => hr i (Finset.mem_insert_of_mem hi)), add_zero]
      exact h t (fun i hi => ht i hi v hv)
    rw [Finset.prod_insert hat, log7_evalDiv_mul ha hprod_ord, ih ht, Finset.sum_insert hat]

theorem log7_evalDiv_add {u : (Stage2.QfFuncField ℚ_[7])ˣ} {D₁ D₂ : Stage2.Div ℚ_[7]}
    (h1 : ∀ v ∈ D₁.support, Stage2.ordAt v u = 0)
    (h2 : ∀ v ∈ D₂.support, Stage2.ordAt v u = 0) :
    log7 (Stage2.evalDiv u (D₁ + D₂)) = log7 (Stage2.evalDiv u D₁) + log7 (Stage2.evalDiv u D₂) := by
  rw [Stage2.evalDiv_add u h1 h2,
    log7_mul (evalDiv_ne_zero_of_ord0 u h1) (evalDiv_ne_zero_of_ord0 u h2)]

theorem log7_evalDiv_zsmul {u : (Stage2.QfFuncField ℚ_[7])ˣ} (z : ℤ) {D : Stage2.Div ℚ_[7]}
    (hD : ∀ v ∈ D.support, Stage2.ordAt v u = 0) :
    log7 (Stage2.evalDiv u (z • D)) = (z : ℤ_[7]) * log7 (Stage2.evalDiv u D) := by
  rw [Stage2.evalDiv_zsmul u z hD]
  have hne := evalDiv_ne_zero_of_ord0 u hD
  cases z with
  | ofNat n =>
    change log7 ((Stage2.evalDiv u D) ^ (n : ℤ)) = _
    rw [zpow_natCast, log7_pow hne]; simp
  | negSucc n =>
    have hinv : log7 ((Stage2.evalDiv u D) ^ Int.negSucc n * (Stage2.evalDiv u D) ^ (n + 1)) = 0 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero (n + 1) hne), log7_one]
    rw [log7_mul (zpow_ne_zero _ hne) (pow_ne_zero _ hne), log7_pow hne] at hinv
    change log7 ((Stage2.evalDiv u D) ^ Int.negSucc n) = -((n + 1 : ℕ) : ℤ_[7]) * log7 (Stage2.evalDiv u D)
    linear_combination hinv

theorem log7_evalDiv_sub {u : (Stage2.QfFuncField ℚ_[7])ˣ} {D₁ D₂ : Stage2.Div ℚ_[7]}
    (h1 : ∀ v ∈ D₁.support, Stage2.ordAt v u = 0)
    (h2 : ∀ v ∈ D₂.support, Stage2.ordAt v u = 0) :
    log7 (Stage2.evalDiv u (D₁ - D₂)) = log7 (Stage2.evalDiv u D₁) - log7 (Stage2.evalDiv u D₂) := by
  have hneg : ∀ v ∈ ((-1 : ℤ) • D₂).support, Stage2.ordAt v u = 0 := fun v hv => by
    apply h2 v
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hv
    exact Finsupp.mem_support_iff.mpr fun h0 => hv (by rw [h0, smul_zero])
  rw [show D₁ - D₂ = D₁ + (-1 : ℤ) • D₂ by simp [sub_eq_add_neg],
    log7_evalDiv_add h1 hneg, log7_evalDiv_zsmul (-1) h2]
  simp [sub_eq_add_neg]

private theorem evalModSer5AtSevenMul_toZMod7 (s : ModSer5) (c : ZMod (7 ^ 5)) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalModSer5AtSevenMul s c) =
      ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) s.c0 := by
  unfold evalModSer5AtSevenMul
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7]; ring

/-- Computable mod-`7^5` value of `log7 ((A/B)(diskParam Q 0) / (A/B)(diskParam Q m))` (`m mod 7^4 = c`). -/
def log7RatioDiskDiff5 (d : ℕ) (A5 B5 : List ℕ) (Q : Disk11) (c : ℕ) : ZMod (7 ^ 5) :=
  let sA := evalListModSer5 d A5 Q
  let sB := evalListModSer5 d B5 Q
  log7Mod5 sA.c0 - log7Mod5 sB.c0 -
    log7Mod5 (evalModSer5AtSevenMul sA (c : ZMod (7 ^ 5))) +
    log7Mod5 (evalModSer5AtSevenMul sB (c : ZMod (7 ^ 5)))

/-- Evaluates `log7 (evalDiv (A / B) (tinyDiv [(Q, 0, m)]))` modulo `7^5`. -/
theorem toZModPow5_log7_evalDiv_ratio_tiny1 {d : ℕ} {A B : Stage2.V d ℤ_[7]} {A5 B5 : List ℕ}
    (hA5 : ∀ i : Fin (Stage2.reducedMonList d).length, PadicInt.toZModPow 5 (finOfVec d A i) = (A5.getD i.1 0 : ZMod (7 ^ 5)))
    (hB5 : ∀ i : Fin (Stage2.reducedMonList d).length, PadicInt.toZModPow 5 (finOfVec d B i) = (B5.getD i.1 0 : ZMod (7 ^ 5)))
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (Q : Disk11) {m : ℤ_[7]} {c : ℕ} (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4)))
    (hAu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 d A5 Q).c0 ≠ 0)
    (hBu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 d B5 Q).c0 ≠ 0) :
    let u := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
      Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
    (∀ v ∈ (tinyDiv [(Q, 0, m)]).support, Stage2.ordAt v u = 0) ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv u (tinyDiv [(Q, 0, m)]))) =
      log7RatioDiskDiff5 d A5 B5 Q c := by
  intro u
  have hA_map : Stage2.mapV d (PadicInt.toZModPow 5) A = vecOfFin d fun i => (A5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hA5 (Stage2.reducedMonEquivFin d t)
  have hB_map : Stage2.mapV d (PadicInt.toZModPow 5) B = vecOfFin d fun i => (B5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hB5 (Stage2.reducedMonEquivFin d t)
  have hevA0 := toZModPow5_evalV_diskParam_of_toZModPow4 d hA_map Q (m := 0) (c := 0) (by simp)
  have hevB0 := toZModPow5_evalV_diskParam_of_toZModPow4 d hB_map Q (m := 0) (c := 0) (by simp)
  have hevAm := toZModPow5_evalV_diskParam_of_toZModPow4 d hA_map Q hm
  have hevBm := toZModPow5_evalV_diskParam_of_toZModPow4 d hB_map Q hm
  have huA0 : PadicInt.toZMod (Stage2.evalV d A (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2) ≠ 0 := by
    rw [← cast57_toZModPow5, hevA0, evalModSer5AtSevenMul_toZMod7]; exact hAu
  have huB0 : PadicInt.toZMod (Stage2.evalV d B (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2) ≠ 0 := by
    rw [← cast57_toZModPow5, hevB0, evalModSer5AtSevenMul_toZMod7]; exact hBu
  have huAm : PadicInt.toZMod (Stage2.evalV d A (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0 := by
    rw [← cast57_toZModPow5, hevAm, evalModSer5AtSevenMul_toZMod7]; exact hAu
  have huBm : PadicInt.toZMod (Stage2.evalV d B (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0 := by
    rw [← cast57_toZModPow5, hevBm, evalModSer5AtSevenMul_toZMod7]; exact hBu
  have hp0 := toZModPow5_log7_normRes_divHomRatio_pt hA_map hB_map
    (diskParam_coe_qfPoly Q 0) (diskParam_coe_ne Q 0) huA0 huB0 hA_ne hB_ne
  have hpm := toZModPow5_log7_normRes_divHomRatio_pt hA_map hB_map
    (diskParam_coe_qfPoly Q m) (diskParam_coe_ne Q m) huAm huBm hA_ne hB_ne
  have hord0 : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q 0)) u = 0 := hp0.1
  have hordm : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 := hpm.1
  have hsupp : ∀ v ∈ (tinyDiv [(Q, 0, m)]).support, Stage2.ordAt v u = 0 := by
    intro v hv
    simp only [tinyDiv, add_zero] at hv
    have hsub := Finsupp.support_sub (f := Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ))
      (g := Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ)) hv
    rcases Finset.mem_union.mp hsub with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact hord0
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hordm
  refine ⟨hsupp, ?_⟩
  have htd : tinyDiv [(Q, 0, m)] =
      Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 -
      Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 := by simp [tinyDiv]
  rw [htd, log7_evalDiv_sub
    (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hord0)
    (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hordm),
    Stage2.evalDiv_single, Stage2.evalDiv_single, zpow_one, zpow_one, map_sub]
  dsimp only [diskParamPt, u]
  rw [hp0.2.2, hpm.2.2]
  have hA0_eq : Stage2.evalV d (vecOfFin d fun i => (A5.getD i.1 0 : ZMod (7 ^ 5)))
      (PadicInt.toZModPow 5 (diskParam Q 0).1) (PadicInt.toZModPow 5 (diskParam Q 0).2.1)
      (PadicInt.toZModPow 5 (diskParam Q 0).2.2) = (evalListModSer5 d A5 Q).c0 := by
    rw [← hA_map, ← Stage2.mapV_evalV d (PadicInt.toZModPow 5) A, hevA0]
    simp [evalListModSer5, evalModSer5AtSevenMul]
  have hB0_eq : Stage2.evalV d (vecOfFin d fun i => (B5.getD i.1 0 : ZMod (7 ^ 5)))
      (PadicInt.toZModPow 5 (diskParam Q 0).1) (PadicInt.toZModPow 5 (diskParam Q 0).2.1)
      (PadicInt.toZModPow 5 (diskParam Q 0).2.2) = (evalListModSer5 d B5 Q).c0 := by
    rw [← hB_map, ← Stage2.mapV_evalV d (PadicInt.toZModPow 5) B, hevB0]
    simp [evalListModSer5, evalModSer5AtSevenMul]
  have hAm_eq : Stage2.evalV d (vecOfFin d fun i => (A5.getD i.1 0 : ZMod (7 ^ 5)))
      (PadicInt.toZModPow 5 (diskParam Q m).1) (PadicInt.toZModPow 5 (diskParam Q m).2.1)
      (PadicInt.toZModPow 5 (diskParam Q m).2.2) =
      evalModSer5AtSevenMul (evalListModSer5 d A5 Q) (c : ZMod (7 ^ 5)) := by
    rw [← hA_map, ← Stage2.mapV_evalV d (PadicInt.toZModPow 5) A, hevAm]; rfl
  have hBm_eq : Stage2.evalV d (vecOfFin d fun i => (B5.getD i.1 0 : ZMod (7 ^ 5)))
      (PadicInt.toZModPow 5 (diskParam Q m).1) (PadicInt.toZModPow 5 (diskParam Q m).2.1)
      (PadicInt.toZModPow 5 (diskParam Q m).2.2) =
      evalModSer5AtSevenMul (evalListModSer5 d B5 Q) (c : ZMod (7 ^ 5)) := by
    rw [← hB_map, ← Stage2.mapV_evalV d (PadicInt.toZModPow 5) B, hevBm]; rfl
  rw [hA0_eq, hB0_eq, hAm_eq, hBm_eq]
  unfold log7RatioDiskDiff5; ring

/-- Computable mod-`7^5` evaluation of a degree-`d` list `L5` at an integer triple `(x, y, z)`. -/
def evalListPt5 (d : ℕ) (L5 : List ℕ) (x y z : ℤ) : ZMod (7 ^ 5) :=
  Stage2.evalV d (vecOfFin d fun i => (L5.getD i.1 0 : ZMod (7 ^ 5)))
    (x : ZMod (7 ^ 5)) (y : ZMod (7 ^ 5)) (z : ZMod (7 ^ 5))

/-- Computable mod-`7^5` value of `log7 ((A/B)(x, y, z))`. -/
def log7RatioPt5 (d : ℕ) (A5 B5 : List ℕ) (x y z : ℤ) : ZMod (7 ^ 5) :=
  log7Mod5 (evalListPt5 d A5 x y z) - log7Mod5 (evalListPt5 d B5 x y z)

/-- Evaluates `log7 (evalDiv (A / B) (single (ptPlace P) 1))` modulo `7^5` at an integer point `P`. -/
theorem toZModPow5_log7_evalDiv_ratio_pt {d : ℕ} {A B : Stage2.V d ℤ_[7]} {A5 B5 : List ℕ}
    (hA5 : ∀ i : Fin (Stage2.reducedMonList d).length, PadicInt.toZModPow 5 (finOfVec d A i) = (A5.getD i.1 0 : ZMod (7 ^ 5)))
    (hB5 : ∀ i : Fin (Stage2.reducedMonList d).length, PadicInt.toZModPow 5 (finOfVec d B i) = (B5.getD i.1 0 : ZMod (7 ^ 5)))
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    {x y z : ℤ} (hQ : qfPoly ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) = 0)
    (hne : ((x : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((y : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((z : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hAu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 d A5 x y z) ≠ 0)
    (hBu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 d B5 x y z) ≠ 0) :
    let u := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
      Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
    let P := Stage2.mkPt ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) hne hQ
    Stage2.ordAt (Stage2.ptPlace P) u = 0 ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv u (Finsupp.single (Stage2.ptPlace P) 1))) =
      log7RatioPt5 d A5 B5 x y z := by
  intro u P
  have hA_map : Stage2.mapV d (PadicInt.toZModPow 5) A = vecOfFin d fun i => (A5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hA5 (Stage2.reducedMonEquivFin d t)
  have hB_map : Stage2.mapV d (PadicInt.toZModPow 5) B = vecOfFin d fun i => (B5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hB5 (Stage2.reducedMonEquivFin d t)
  have huA : PadicInt.toZMod (Stage2.evalV d A (x : ℤ_[7]) (y : ℤ_[7]) (z : ℤ_[7])) ≠ 0 := by
    rw [← cast57_toZModPow5, Stage2.mapV_evalV, hA_map, map_intCast, map_intCast, map_intCast]
    exact hAu
  have huB : PadicInt.toZMod (Stage2.evalV d B (x : ℤ_[7]) (y : ℤ_[7]) (z : ℤ_[7])) ≠ 0 := by
    rw [← cast57_toZModPow5, Stage2.mapV_evalV, hB_map, map_intCast, map_intCast, map_intCast]
    exact hBu
  have hp := toZModPow5_log7_normRes_divHomRatio_pt hA_map hB_map hQ hne huA huB hA_ne hB_ne
  refine ⟨hp.1, ?_⟩
  rw [Stage2.evalDiv_single, zpow_one, hp.2.2, map_intCast, map_intCast, map_intCast]; rfl

/-! ### Mod-`7^5` Reductions of Reference Forms (`L1, L0, u0_cube, uqA, uqB, gRel`) -/

theorem L1_mod5 (i : Fin (Stage2.reducedMonList 1).length) :
    PadicInt.toZModPow 5 (finOfVec 1 (Stage2.L1_V1 ℤ_[7]) i) = (L1_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : Stage2.mapV 1 (PadicInt.toZModPow 5) (Stage2.L1_V1 ℤ_[7]) =
      vecOfFin 1 fun j => (L1_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : Stage2.mapV 1 (PadicInt.toZModPow 5) (Stage2.L1_V1 ℤ_[7]) = Stage2.L1_V1 (ZMod (7 ^ 5)) := by
      simp [Stage2.L1_V1, Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_monToV]
    rw [hm]; decide +kernel
  have hi := congrFun h ((Stage2.reducedMonEquivFin 1).symm i)
  simpa [Stage2.mapV, finOfVec, vecOfFin] using hi

theorem L0_mod5 (i : Fin (Stage2.reducedMonList 1).length) :
    PadicInt.toZModPow 5 (finOfVec 1 (Stage2.L0_V1 ℤ_[7]) i) = (L0_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : Stage2.mapV 1 (PadicInt.toZModPow 5) (Stage2.L0_V1 ℤ_[7]) =
      vecOfFin 1 fun j => (L0_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : Stage2.mapV 1 (PadicInt.toZModPow 5) (Stage2.L0_V1 ℤ_[7]) = Stage2.L0_V1 (ZMod (7 ^ 5)) := by
      simp [Stage2.L0_V1, Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_ofNat]
    rw [hm]; decide +kernel
  have hi := congrFun h ((Stage2.reducedMonEquivFin 1).symm i)
  simpa [Stage2.mapV, finOfVec, vecOfFin] using hi

private theorem u0_cube_mod5 (i : Fin (Stage2.reducedMonList 6).length) :
    PadicInt.toZModPow 5 (finOfVec 6 (u0_cube ℤ_[7]) i) = (u0_cube_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : Stage2.mapV 6 (PadicInt.toZModPow 5) (u0_cube ℤ_[7]) =
      vecOfFin 6 fun j => (u0_cube_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    rw [mapV_u0_cube]; decide +kernel
  have hi := congrFun h ((Stage2.reducedMonEquivFin 6).symm i)
  simpa [Stage2.mapV, finOfVec, vecOfFin] using hi

theorem gRelNum_mod5 (i : Fin (Stage2.reducedMonList 2).length) :
    PadicInt.toZModPow 5 (finOfVec 2 gRelNumZ7 i) = (gRelNum_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : Stage2.mapV 2 (PadicInt.toZModPow 5) gRelNumZ7 =
      vecOfFin 2 fun j => (gRelNum_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : Stage2.mapV 2 (PadicInt.toZModPow 5) gRelNumZ7 =
        Stage2.mulV 1 1 (Stage2.linFormV1 0 0 1) (Stage2.linFormV1 1 0 (-1)) := by
      unfold gRelNumZ7
      rw [Stage2.mapV_mulV 1 1]
      congr 1 <;> simp [Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_neg, Stage2.mapV_monToV]
    rw [hm]; decide +kernel
  have hi := congrFun h ((Stage2.reducedMonEquivFin 2).symm i)
  simpa [Stage2.mapV, finOfVec, vecOfFin] using hi

theorem gRelDen_mod5 (i : Fin (Stage2.reducedMonList 2).length) :
    PadicInt.toZModPow 5 (finOfVec 2 gRelDenZ7 i) = (gRelDen_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : Stage2.mapV 2 (PadicInt.toZModPow 5) gRelDenZ7 =
      vecOfFin 2 fun j => (gRelDen_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : Stage2.mapV 2 (PadicInt.toZModPow 5) gRelDenZ7 =
        Stage2.monToV 2 0 2 0 - Stage2.monToV 2 1 0 1 := by
      simp [gRelDenZ7, Stage2.mapV_sub, Stage2.mapV_monToV]
    rw [hm]; decide +kernel
  have hi := congrFun h ((Stage2.reducedMonEquivFin 2).symm i)
  simpa [Stage2.mapV, finOfVec, vecOfFin] using hi

private theorem uqA_mod5 (i : Fin (Stage2.reducedMonList 4).length) :
    PadicInt.toZModPow 5 (finOfVec 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecA.qRef) i) =
      (uqA_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  rw [mapV_mulV_fin 2 2 (PadicInt.toZModPow 5)]
  have hu : Stage2.mapV 2 (PadicInt.toZModPow 5) (Stage2.u0_conic ℤ_[7]) = Stage2.u0_conic (ZMod (7 ^ 5)) :=
    Stage2.mapV_u0_conic (PadicInt.toZModPow 5)
  have hq : Stage2.mapV 2 (PadicInt.toZModPow 5) readoutSpecA.qRef =
      vecOfFin 2 fun j => (readoutSpecCertA.qRef5.getD j.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using readoutSpecA.qRef_mod5 (Stage2.reducedMonEquivFin 2 t)
  rw [hu, hq]
  have hdec : Stage2.mulV 2 2 (Stage2.u0_conic (ZMod (7 ^ 5)))
      (vecOfFin 2 fun j => (readoutSpecCertA.qRef5.getD j.1 0 : ZMod (7 ^ 5))) =
      vecOfFin 4 fun j => (uqA_list5.getD j.1 0 : ZMod (7 ^ 5)) := by decide +kernel
  rw [hdec]; simp [finOfVec, vecOfFin]

private theorem uqB_mod5 (i : Fin (Stage2.reducedMonList 4).length) :
    PadicInt.toZModPow 5 (finOfVec 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecB.qRef) i) =
      (uqB_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  rw [mapV_mulV_fin 2 2 (PadicInt.toZModPow 5)]
  have hu : Stage2.mapV 2 (PadicInt.toZModPow 5) (Stage2.u0_conic ℤ_[7]) = Stage2.u0_conic (ZMod (7 ^ 5)) :=
    Stage2.mapV_u0_conic (PadicInt.toZModPow 5)
  have hq : Stage2.mapV 2 (PadicInt.toZModPow 5) readoutSpecB.qRef =
      vecOfFin 2 fun j => (readoutSpecCertB.qRef5.getD j.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using readoutSpecB.qRef_mod5 (Stage2.reducedMonEquivFin 2 t)
  rw [hu, hq]
  have hdec : Stage2.mulV 2 2 (Stage2.u0_conic (ZMod (7 ^ 5)))
      (vecOfFin 2 fun j => (readoutSpecCertB.qRef5.getD j.1 0 : ZMod (7 ^ 5))) =
      vecOfFin 4 fun j => (uqB_list5.getD j.1 0 : ZMod (7 ^ 5)) := by decide +kernel
  rw [hdec]; simp [finOfVec, vecOfFin]

/-! ### Chain Transition Units (`uChainA`, `uChainB`) and Mod-`7^5` Evaluations -/

noncomputable def ChainReadoutResult.uChainA {px py pz : ℤ}
    {hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0}
    {hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0}
    {fSteps5 : Fin 14 → List ℕ} {fWA5 fWB5 : List ℕ} {cA0 cA1 cA2 cB0 cB1 cB2 : ℕ}
    (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2) :
    (Stage2.QfFuncField ℚ_[7])ˣ :=
  (∏ k : Fin 14,
    (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (res.fSteps k)) (res.hfSteps_ne k) /
     Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero) ^
    (hExps14 k)) *
  (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWA) res.hfWA_ne /
   Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
     (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecA.qRef))
     (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecA.hq_ne))

noncomputable def ChainReadoutResult.uChainB {px py pz : ℤ}
    {hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0}
    {hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0}
    {fSteps5 : Fin 14 → List ℕ} {fWA5 fWB5 : List ℕ} {cA0 cA1 cA2 cB0 cB1 cB2 : ℕ}
    (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2) :
    (Stage2.QfFuncField ℚ_[7])ˣ :=
  (∏ k : Fin 14,
    (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (res.fSteps k)) (res.hfSteps_ne k) /
     Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero) ^
    (hExps14 k)) *
  (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWB) res.hfWB_ne /
   Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
     (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecB.qRef))
     (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecB.hq_ne))

noncomputable def uL10Q7 : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
  Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero

def chainALogDisk5 (fSteps5 : Fin 14 → List ℕ) (fWA5 : List ℕ) (Q : Disk11) (c : ℕ) : ZMod (7 ^ 5) :=
  (∑ k : Fin 14, (hExps14 k : ZMod (7 ^ 5)) * log7RatioDiskDiff5 6 (fSteps5 k) u0_cube_list5 Q c) +
  log7RatioDiskDiff5 4 fWA5 uqA_list5 Q c

def chainBLogPt5 (fSteps5 : Fin 14 → List ℕ) (fWB5 : List ℕ) (x y z : ℤ) : ZMod (7 ^ 5) :=
  (∑ k : Fin 14, (hExps14 k : ZMod (7 ^ 5)) * log7RatioPt5 6 (fSteps5 k) u0_cube_list5 x y z) +
  log7RatioPt5 4 fWB5 uqB_list5 x y z

private theorem uqA_Q7_eq :
    Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecA.qRef) =
      Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecA.qRef) := by
  rw [Stage2.mapV_mulV 2 2, Stage2.mapV_u0_conic]

private theorem uqB_Q7_eq :
    Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecB.qRef) =
      Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecB.qRef) := by
  rw [Stage2.mapV_mulV 2 2, Stage2.mapV_u0_conic]

theorem L1_Q7_eq : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7]) = Stage2.L1_V1 ℚ_[7] := by
  simp [Stage2.L1_V1, Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_monToV]

theorem L0_Q7_eq : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7]) = Stage2.L0_V1 ℚ_[7] := by
  simp [Stage2.L0_V1, Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_ofNat]

theorem toFuncFieldUnit_congr {d : ℕ} {u₁ u₂ : Stage2.V d ℚ_[7]} (h : u₁ = u₂)
    (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0) :
    Stage2.toFuncFieldUnit d u₁ h1 = Stage2.toFuncFieldUnit d u₂ h2 := by
  subst h; rfl

private theorem log7_evalDiv_prod14_mul_unit
    (uStep : Fin 14 → (Stage2.QfFuncField ℚ_[7])ˣ) (uW : (Stage2.QfFuncField ℚ_[7])ˣ)
    {D : Stage2.Div ℚ_[7]}
    (hStep : ∀ k : Fin 14, ∀ v ∈ D.support, Stage2.ordAt v (uStep k) = 0)
    (hW : ∀ v ∈ D.support, Stage2.ordAt v uW = 0) :
    (∀ v ∈ D.support, Stage2.ordAt v ((∏ k : Fin 14, uStep k ^ hExps14 k) * uW) = 0) ∧
    log7 (Stage2.evalDiv ((∏ k : Fin 14, uStep k ^ hExps14 k) * uW) D) =
      (∑ k : Fin 14, (hExps14 k : ℤ_[7]) * log7 (Stage2.evalDiv (uStep k) D)) +
      log7 (Stage2.evalDiv uW D) := by
  have hord_k : ∀ k : Fin 14, ∀ v ∈ D.support, Stage2.ordAt v (uStep k ^ hExps14 k) = 0 :=
    fun k v hv => by rw [Stage2.ordAt_zpow, hStep k v hv, mul_zero]
  have hord_prod : ∀ v ∈ D.support, Stage2.ordAt v (∏ k : Fin 14, uStep k ^ hExps14 k) = 0 := fun v hv => by
    have h : ∀ (s : Finset (Fin 14)), Stage2.ordAt v (∏ k ∈ s, uStep k ^ hExps14 k) = 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Stage2.ordAt_one]
      | insert a t hat ih => rw [Finset.prod_insert hat, Stage2.ordAt_mul, hord_k a v hv, ih, add_zero]
    exact h Finset.univ
  refine ⟨fun v hv => by rw [Stage2.ordAt_mul, hord_prod v hv, hW v hv, add_zero], ?_⟩
  rw [log7_evalDiv_mul hord_prod hW,
    log7_evalDiv_finset_prod Finset.univ (fun k => uStep k ^ hExps14 k) (fun k _ => hord_k k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact log7_evalDiv_zpow (hStep k) (hExps14 k)

theorem toZModPow5_log7_evalDiv_uChainA_tiny1 {px py pz : ℤ}
    {hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0}
    {hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0}
    {fSteps5 : Fin 14 → List ℕ} {fWA5 fWB5 : List ℕ} {cA0 cA1 cA2 cB0 cB1 cB2 : ℕ}
    (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2)
    (Q : Disk11) {m : ℤ_[7]} {c : ℕ} (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4)))
    (hfu : ∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 (fSteps5 k) Q).c0 ≠ 0)
    (hu0u : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 u0_cube_list5 Q).c0 ≠ 0)
    (hWAu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 fWA5 Q).c0 ≠ 0)
    (huqAu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 uqA_list5 Q).c0 ≠ 0) :
    (∀ v ∈ (tinyDiv [(Q, 0, m)]).support, Stage2.ordAt v res.uChainA = 0) ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv res.uChainA (tinyDiv [(Q, 0, m)]))) =
      chainALogDisk5 fSteps5 fWA5 Q c := by
  let uStep : Fin 14 → (Stage2.QfFuncField ℚ_[7])ˣ := fun k =>
    Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (res.fSteps k)) (res.hfSteps_ne k) /
    Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero
  have huq_ne : Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7])
      (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecA.qRef) ≠ 0 := by
    rw [uqA_Q7_eq]; exact Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecA.hq_ne
  let uW1 : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWA) res.hfWA_ne /
    Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
      (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecA.qRef))
      (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecA.hq_ne)
  let uW2 : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWA) res.hfWA_ne /
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7])
      (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecA.qRef)) huq_ne
  have hWA_eq : uW1 = uW2 :=
    congrArg (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWA) res.hfWA_ne / ·)
      (toFuncFieldUnit_congr uqA_Q7_eq.symm _ huq_ne)
  have hk := fun k : Fin 14 =>
    toZModPow5_log7_evalDiv_ratio_tiny1 (res.hfSteps_mod5 k) u0_cube_mod5 (res.hfSteps_ne k)
      u0_cube_Q7_ne_zero Q hm (hfu k) hu0u
  have hWA := toZModPow5_log7_evalDiv_ratio_tiny1 res.hfWA_mod5 uqA_mod5 res.hfWA_ne huq_ne Q hm hWAu huqAu
  have hchain : res.uChainA = (∏ k : Fin 14, uStep k ^ hExps14 k) * uW2 := by
    change (∏ k : Fin 14, uStep k ^ hExps14 k) * uW1 = _; rw [hWA_eq]
  have hmain := log7_evalDiv_prod14_mul_unit uStep uW2 (fun k => (hk k).1) hWA.1
  refine ⟨fun v hv => by rw [hchain]; exact hmain.1 v hv, ?_⟩
  have hsum : (∑ k : Fin 14, PadicInt.toZModPow 5 ((hExps14 k : ℤ_[7]) *
        log7 (Stage2.evalDiv (uStep k) (tinyDiv [(Q, 0, m)])))) =
      ∑ k : Fin 14, (hExps14 k : ZMod (7 ^ 5)) * log7RatioDiskDiff5 6 (fSteps5 k) u0_cube_list5 Q c :=
    Finset.sum_congr rfl fun k _ => by rw [map_mul, map_intCast, (hk k).2]
  rw [hchain, hmain.2, map_add, map_sum, hsum, hWA.2]; rfl

theorem toZModPow5_log7_evalDiv_uChainB_pt {px py pz : ℤ}
    {hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0}
    {hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0}
    {fSteps5 : Fin 14 → List ℕ} {fWA5 fWB5 : List ℕ} {cA0 cA1 cA2 cB0 cB1 cB2 : ℕ}
    (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2)
    {x y z : ℤ} (hQp : qfPoly ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) = 0)
    (hnep : ((x : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((y : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((z : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hfu : ∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 6 (fSteps5 k) x y z) ≠ 0)
    (hu0u : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 6 u0_cube_list5 x y z) ≠ 0)
    (hWBu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 fWB5 x y z) ≠ 0)
    (huqBu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 uqB_list5 x y z) ≠ 0) :
    let P := Stage2.mkPt ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) hnep hQp
    Stage2.ordAt (Stage2.ptPlace P) res.uChainB = 0 ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv res.uChainB (Finsupp.single (Stage2.ptPlace P) 1))) =
      chainBLogPt5 fSteps5 fWB5 x y z := by
  intro P
  let uStep : Fin 14 → (Stage2.QfFuncField ℚ_[7])ˣ := fun k =>
    Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (res.fSteps k)) (res.hfSteps_ne k) /
    Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero
  have huq_ne : Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7])
      (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecB.qRef) ≠ 0 := by
    rw [uqB_Q7_eq]; exact Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecB.hq_ne
  let uW1 : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWB) res.hfWB_ne /
    Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
      (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecB.qRef))
      (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecB.hq_ne)
  let uW2 : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWB) res.hfWB_ne /
    Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7])
      (Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7]) readoutSpecB.qRef)) huq_ne
  have hWB_eq : uW1 = uW2 :=
    congrArg (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) res.fWB) res.hfWB_ne / ·)
      (toFuncFieldUnit_congr uqB_Q7_eq.symm _ huq_ne)
  have hk := fun k : Fin 14 =>
    toZModPow5_log7_evalDiv_ratio_pt (res.hfSteps_mod5 k) u0_cube_mod5 (res.hfSteps_ne k)
      u0_cube_Q7_ne_zero hQp hnep (hfu k) hu0u
  have hWB := toZModPow5_log7_evalDiv_ratio_pt res.hfWB_mod5 uqB_mod5 res.hfWB_ne huq_ne hQp hnep hWBu huqBu
  have hchain : res.uChainB = (∏ k : Fin 14, uStep k ^ hExps14 k) * uW2 := by
    change (∏ k : Fin 14, uStep k ^ hExps14 k) * uW1 = _; rw [hWB_eq]
  have hStep : ∀ k : Fin 14, ∀ v ∈ (Finsupp.single (Stage2.ptPlace P) (1 : ℤ)).support, Stage2.ordAt v (uStep k) = 0 :=
    fun k v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact (hk k).1
  have hW : ∀ v ∈ (Finsupp.single (Stage2.ptPlace P) (1 : ℤ)).support, Stage2.ordAt v uW2 = 0 :=
    fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hWB.1
  have hmain := log7_evalDiv_prod14_mul_unit uStep uW2 hStep hW
  have hPmem : Stage2.ptPlace P ∈ (Finsupp.single (Stage2.ptPlace P) (1 : ℤ)).support := by
    simp
  refine ⟨by rw [hchain]; exact hmain.1 _ hPmem, ?_⟩
  have hsum : (∑ k : Fin 14, PadicInt.toZModPow 5 ((hExps14 k : ℤ_[7]) *
        log7 (Stage2.evalDiv (uStep k) (Finsupp.single (Stage2.ptPlace P) 1)))) =
      ∑ k : Fin 14, (hExps14 k : ZMod (7 ^ 5)) * log7RatioPt5 6 (fSteps5 k) u0_cube_list5 x y z :=
    Finset.sum_congr rfl fun k _ => by rw [map_mul, map_intCast, (hk k).2]
  rw [hchain, hmain.2, map_add, map_sum, hsum, hWB.2]; rfl


end BdmtvSplitCartan13.Stage4

end MergedPart0

section MergedPart1

/-! # Stage 4 Local Height Certificates for `D1 = jEmb P1` -/

namespace BdmtvSplitCartan13.Stage4

def baseCertD1 : BaseE1Cert where
  px := 0
  py := 1
  pz := 0
  gRows := [[0,1,3,0,0,0,0,0,0,0],[-1,-3,3,3,-2,-1,0,-1,3,-1],[0,0,0,1,3,0,0,0,0,0],[0,0,0,0,1,3,0,0,0,0],[0,0,0,0,0,0,0,1,3,0],[0,0,0,0,0,0,0,0,1,3]]
  hRows := [[0,0,1,0,0,0,0,0,0,0],[0,-1,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,1]]
  piv6 := [0,1,2,3,6,7]
  inv6_7 := [[3,1,0,0,0,0],[6,0,0,0,0,0],[4,3,1,0,0,0],[2,1,4,1,0,0],[3,1,6,6,1,0],[6,4,5,6,4,1]]

def step0CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,5),(4,4),(4,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,13,14,15]
  rest8 := [11,12,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[644,9243,12756,13522,1555,15763,4513,12522,23,16801,1,8484,12588,2],[8,16806,0,0,0,0,0,0,0,0,0,0,0,0],[4157,4209,4201,4202,4202,4202,4202,0,0,0,0,4202,0,0],[8231,16364,1922,7520,4458,12690,15552,8740,11112,24,16803,13701,8469,11197],[13448,2717,8819,6957,461,5270,932,8154,69,16789,3,8643,8352,6],[8796,6443,14979,11948,3632,3891,5479,3858,94,16783,4,272,4143,7],[1,0,0,0,0,0,0,0,0,0,0,0,0,0],[592,9251,12755,13522,1555,15763,4513,12522,23,16801,1,8484,12588,2],[4439,4160,4209,4201,4202,4202,4202,0,0,0,0,4202,0,0],[13078,14916,10736,1874,13324,13760,16486,12692,11181,6,16806,9741,12619,11203],[5566,4107,4527,883,1560,11559,12915,16724,23,16801,1,12684,16790,2],[8997,7051,17,6003,822,13876,6823,424,5486,30,16802,2436,79,5593],[15120,12943,15448,978,7898,13733,16500,12689,5579,6,16806,15351,12617,5601],[9944,13172,10941,1372,8856,9710,5049,8175,5666,16790,3,7207,8358,5608]]
  U6_5 := [[11070,4525,8215,5677,14021,11113,6225,9862,6385,2903,9739,4791,6118,3235,1,0,0,0,0,0,0,0],[13888,6286,9139,2422,424,6598,7024,4557,3410,8882,6460,1559,7160,9657,0,0,0,1,0,0,0,0],[3500,11044,8396,16109,15560,5973,11864,11742,4658,4024,4636,15824,15932,1387,0,0,0,0,1,0,0,0],[14631,2928,12143,11618,12506,3749,6174,9170,3535,5076,12239,2811,5208,7426,0,0,0,0,0,1,0,0],[5971,8083,13830,4254,14578,8452,4775,2084,10633,610,15815,6403,12106,6674,0,0,0,0,0,0,1,0],[3686,7746,11238,9012,2549,12859,687,12323,9209,11077,2567,10124,8095,11301,0,0,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,9,10,11,12,13,14,15,50,51]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16]
  freeU6 := [14,17,18,19,20,21]
  invU16_7 := [[0,3,3,2,2,2,0,4,4,6,0,0,3,0,3,5],[2,3,6,1,2,5,0,6,6,1,1,1,4,3,5,2],[2,4,6,5,1,4,4,3,4,1,0,1,6,4,1,5],[2,4,3,0,2,4,4,5,0,2,1,6,1,6,4,5],[3,6,6,5,5,2,0,0,4,2,0,3,0,2,4,6],[4,0,0,2,1,3,6,3,2,6,4,0,3,2,1,2],[6,6,5,2,4,2,6,5,1,4,0,0,6,5,2,2],[2,4,4,3,6,6,6,3,3,5,1,2,5,3,1,5],[0,3,6,5,3,0,4,1,2,4,4,6,3,4,2,4],[6,4,5,6,3,2,1,4,3,4,4,1,2,3,4,4],[5,2,6,2,0,6,2,1,4,0,1,6,0,4,1,3],[2,5,6,5,5,4,1,3,6,6,3,5,6,6,3,5],[4,4,2,6,3,1,4,2,3,1,1,4,5,4,3,5],[4,4,3,0,0,5,0,0,3,2,4,4,5,1,4,2],[0,0,3,1,0,5,0,0,3,3,2,6,2,3,6,1],[0,0,5,6,1,5,4,0,3,2,0,3,5,6,1,1]]
  fCoeffs := [0,0,0,1,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[15996,0,0,0,0,0,0,0,0,0,0,0,0,0],[6200,15996,0,0,0,0,0,0,0,0,0,0,0,0],[4458,6200,15996,0,0,0,0,0,0,0,0,0,0,0],[2143,2684,5150,9726,14049,2344,11882,1210,10686,2738,3414,9026,749,16384],[15293,6277,2242,7538,15859,8525,15004,2603,16202,8407,2010,690,11760,5904],[16344,1774,1050,6270,2758,14463,4925,15597,6121,14069,13393,7781,16058,423],[11677,10271,11439,12891,15677,4455,11299,2891,12640,16310,9320,11985,8365,15824],[16674,10957,14602,2617,6401,14142,1247,4006,4114,1204,10462,16147,16441,13922],[4982,7605,7436,4034,254,7800,15857,5600,6153,12078,16487,16064,13682,6686],[13019,4623,12734,12304,15316,6171,2386,12523,15458,11635,8891,13158,14238,11463],[1961,8048,4358,630,5047,16327,4414,461,8872,6899,9443,3754,13197,14979],[12624,2299,4740,6686,10015,5530,13599,2466,12329,12196,15969,986,15009,11181],[7912,7458,5722,4342,12869,9800,4508,10446,14612,15049,3287,14212,6308,14975],[2560,12991,4092,16689,11992,3222,14681,15166,11366,12399,12329,15635,16650,3160]]
  Bflip_5 := [[4960,10177,3371,16298,11451,4043,2005,4337,1,0,0,0,0,0],[2089,9768,8813,3184,7664,16552,574,5824,0,1,0,0,0,0],[10090,7582,709,9978,5207,15439,5047,8144,0,0,1,0,0,0],[12142,6480,9475,13,5625,12007,1395,5269,0,0,0,1,0,0],[9749,15355,341,6537,11807,6135,13966,8370,0,0,0,0,1,0],[14214,6066,2190,12127,14703,4024,1683,12118,0,0,0,0,0,1]]
  rows8 := [0,3,4,5,6,7,8,9]
  pivW8 := [0,1,2,3,4,5,6,7]
  freeW6 := [8,9,10,11,12,13]
  invW8_7 := [[3,2,6,0,0,2,5,4],[0,0,6,3,2,4,2,3],[3,5,3,5,1,6,6,2],[3,3,6,4,3,5,2,6],[2,5,5,0,4,3,3,5],[0,2,0,6,4,1,1,5],[4,2,6,4,1,2,4,4],[0,3,2,3,6,0,2,2]]

def step1CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[8060,13702,3748,297,2945,548,14437,13917,5283,8988,5082,5832,7434,13443],[5543,7961,13497,729,6616,5492,13062,2610,10243,3745,14912,15478,6487,3539],[5478,13014,4886,9742,6933,15642,7144,8936,5343,15611,1146,8633,4677,10553],[2265,11812,4903,8047,10582,8184,13659,6998,13268,3432,4184,9959,7403,762],[6676,10763,7855,4950,16127,12551,4397,10393,697,11764,8473,6109,382,9541],[8951,9006,16260,7426,3894,11981,1144,5499,12509,908,7311,12798,15137,14991],[12914,3374,5327,2854,15848,10233,7175,5508,9346,3994,3434,10483,2054,14311],[12405,13680,13463,10024,14818,3830,5043,9618,13977,7747,9266,16714,12712,7016],[1680,16077,10695,11973,13398,3311,16652,15507,11533,16472,13290,1931,15409,7942],[2223,784,16692,3582,7495,7123,4062,1925,2578,2151,9656,6752,16260,12701],[4104,8202,10239,9939,15516,16700,3523,4898,11754,444,11044,974,9306,6227],[14401,16510,13910,8582,9798,13661,3087,10864,10957,8327,11921,7712,179,16297],[12045,1403,8118,15796,2072,10356,9095,9094,608,5337,12038,6805,2017,621],[7038,12759,11378,3501,998,242,904,1924,5929,5772,11833,6265,12295,6177]]
  U6_5 := [[4811,9725,9812,6497,3285,250,4860,15724,5141,5776,11506,8859,3419,5013,3079,3613,1,0,0,0,0,0],[11890,16596,13521,10278,5397,9308,12929,14663,6430,1868,4808,12530,1237,883,11321,14077,0,1,0,0,0,0],[3292,16001,1597,16222,6386,11661,3033,10197,14142,2138,14210,6688,10156,14232,5921,12870,0,0,1,0,0,0],[8207,2211,5281,20,16711,5124,15433,11492,4158,15301,16398,9351,11588,13893,13649,14893,0,0,0,1,0,0],[5584,5945,1127,15081,2568,12942,15664,9628,5290,10697,15704,13393,3236,13871,12119,8063,0,0,0,0,1,0],[14036,9081,2381,13109,14587,14406,10926,14809,5450,14618,982,2867,6605,1968,8092,5397,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[2,0,1,6,5,3,3,4,6,6,6,6,1,2,2,4],[3,6,6,2,6,1,2,3,1,4,5,1,3,3,3,2],[2,4,4,3,1,3,3,5,3,2,0,1,3,5,2,4],[6,1,5,0,1,6,3,6,5,3,3,0,6,3,6,0],[5,6,2,2,5,2,0,3,3,6,3,4,4,1,0,1],[6,2,2,5,2,5,3,0,5,2,1,6,0,3,2,6],[0,2,4,5,0,3,6,4,5,3,3,3,6,2,4,5],[0,6,6,6,1,0,0,1,6,1,0,3,2,6,1,2],[5,3,2,6,2,2,5,1,1,2,3,2,0,5,4,1],[6,1,4,6,6,3,3,3,5,3,3,3,4,1,2,6],[4,0,3,0,0,3,3,2,5,1,6,3,2,6,1,6],[6,0,4,4,3,6,5,1,3,4,3,4,5,3,0,0],[6,1,3,3,6,0,2,2,0,2,5,3,3,6,2,1],[2,6,4,2,3,4,5,6,0,5,4,1,4,3,5,3],[0,6,2,3,3,1,6,2,0,6,4,3,2,3,0,0],[0,1,5,3,3,6,3,6,5,0,3,3,1,6,6,4]]
  fCoeffs := [0,1,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[15262,0,0,0,0,0,0,0,0,0,0,0,0,0],[6906,15262,0,0,0,0,0,0,0,0,0,0,0,0],[14272,6906,15262,0,0,0,0,0,0,0,0,0,0,0],[15271,727,16122,14520,12850,5470,465,15515,6729,5095,16723,5840,7970,4298],[2208,15881,5569,7972,10373,13510,12049,8207,1909,11402,4766,16617,4326,1950],[5890,13545,7591,742,3957,11337,16342,1292,10078,11712,84,10967,8837,12509],[12744,62,3030,12538,7177,11761,13510,4153,2836,5333,14376,12382,5864,4594],[16056,302,3156,12985,1371,3966,4941,15915,8314,9117,7293,3590,1514,12627],[10082,14295,9955,10901,9143,14439,3609,658,12610,15863,3962,10425,12162,158],[4756,5945,4988,916,10562,13813,8520,3155,1984,5167,14388,10455,14587,14561],[14490,164,614,3016,11715,53,14465,8528,11767,3735,60,7699,5899,16587],[10766,7363,15083,11567,11437,15201,15689,9877,14132,1474,750,15358,12651,15021],[8339,8209,5704,2901,16794,6235,14259,9039,163,573,15877,7934,9074,7620],[5940,3996,14087,4026,12572,3607,4031,7470,6939,3962,1698,13724,5043,5090]]
  Bflip_5 := [[921,813,9157,15442,16615,7988,1,0,0,14154,9954,0,0,0],[2548,1094,7987,8752,15614,14796,0,1,0,3689,16632,0,0,0],[16558,10151,5559,3965,15828,15927,0,0,1,2828,6643,0,0,0],[11406,5866,12943,14820,10948,905,0,0,0,7049,3122,1,0,0],[4009,5112,13102,12393,10481,3637,0,0,0,952,4914,0,1,0],[4698,3122,8376,126,12036,6763,0,0,0,3766,4130,0,0,1]]
  rows8 := [0,1,2,3,4,5,6,7]
  pivW8 := [0,1,2,3,4,5,9,10]
  freeW6 := [6,7,8,11,12,13]
  invW8_7 := [[5,5,1,5,2,2,5,0],[3,1,6,4,3,5,0,4],[2,6,6,2,5,0,0,2],[6,6,3,0,4,5,1,0],[4,2,3,3,0,3,1,4],[2,4,5,6,2,5,4,2],[1,1,0,6,2,2,1,0],[3,4,1,0,5,1,5,1]]

def step2CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(4,3),(4,4)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,13,14]
  rest8 := [12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[6336,8164,4227,13551,16096,13121,9576,7600,899,417,11434,6810,14055,4271],[8230,924,10930,114,146,1658,8820,10476,6113,11881,13638,10155,12454,771],[13617,5758,8743,1428,16385,7113,1403,13762,16051,13847,4977,4913,14455,14809],[3035,10631,1577,11863,3546,8779,7095,14501,6511,9993,12178,10902,13756,12234],[9998,15701,11359,11225,1910,13179,11712,2179,7764,2965,3896,11554,14866,14140],[5456,11380,6890,15837,12058,14837,3711,8884,9466,3314,10515,1410,6321,10902],[4840,1832,14305,8763,868,5188,10859,4092,8533,8788,11546,2542,3501,2554],[15997,4982,3910,15485,7989,5182,8244,13797,7394,8696,4889,216,336,8976],[4270,350,1385,460,13595,13181,15323,15668,15170,14973,10298,3239,16799,2668],[11484,12246,12587,11635,11977,12442,16256,9374,4419,2568,5456,6266,14591,7429],[884,4037,12049,16646,76,3136,5590,9570,1461,8098,1755,14483,2280,1184],[4298,10943,16144,9471,8913,3823,11572,6074,9619,3286,6083,5627,5152,6213],[16800,9880,9892,15840,4436,13368,7086,10047,2123,13859,275,2453,151,12990],[3044,2328,1970,12362,10586,1514,14617,13779,1909,4184,599,3618,3954,345]]
  U6_5 := [[8448,2886,11366,5821,10366,5414,14370,15559,13970,14406,9667,4143,14205,1,4529,0,1764,0,0,0,0,0],[7964,1456,6707,8701,5834,8276,9565,5200,15995,14491,4016,79,8756,0,12250,0,6846,1,0,0,0,0],[10470,6980,15059,4660,14381,16326,445,8990,13893,9779,6460,9988,7806,0,8452,0,11333,0,1,0,0,0],[3563,13189,3579,1830,12970,11463,9618,16056,16471,12019,3538,16752,2449,0,4887,0,4095,0,0,1,0,0],[2025,9722,891,15419,16568,13039,6153,12444,5661,4354,993,10307,1977,0,12176,0,4319,0,0,0,1,0],[4338,6334,2942,5438,5583,4407,10305,11837,840,8778,13388,5186,13972,0,1136,0,7763,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,10,11,12,13,14,15,17,49,50]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16]
  freeU6 := [13,17,18,19,20,21]
  invU16_7 := [[2,6,5,4,5,1,5,4,4,3,2,0,6,3,6,1],[1,0,1,1,3,5,5,5,4,3,5,3,6,1,6,6],[5,5,2,3,2,0,6,5,1,0,2,2,5,2,2,5],[1,1,5,3,3,1,2,3,0,5,6,1,0,5,5,0],[3,4,2,1,1,5,2,0,4,3,3,1,1,2,2,1],[3,1,0,1,2,6,6,0,1,5,3,0,6,1,6,6],[6,2,4,5,4,4,0,2,4,4,6,2,1,5,6,0],[0,1,5,0,0,0,3,4,5,5,0,6,3,0,4,5],[0,5,1,6,5,2,1,0,6,5,2,2,5,6,4,3],[0,6,4,1,6,2,1,3,3,0,4,4,3,4,6,0],[3,2,5,6,1,3,4,6,6,0,1,0,4,4,5,0],[1,4,2,6,5,0,3,4,2,2,4,5,0,5,1,2],[0,6,6,1,3,2,1,1,3,0,4,4,3,0,2,1],[5,6,4,6,4,3,3,3,4,0,5,0,4,2,0,2],[0,6,0,0,0,0,0,4,1,6,2,1,6,6,0,0],[0,6,0,1,3,4,6,4,5,3,2,1,5,6,6,4]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[9631,0,0,0,0,0,0,0,0,0,0,0,0,0],[1783,9631,0,0,0,0,0,0,0,0,0,0,0,0],[8580,1783,9631,0,0,0,0,0,0,0,0,0,0,0],[8846,6870,16249,212,5405,11351,9028,4880,11917,3652,10094,10450,7158,16333],[8258,2959,14797,693,3188,2295,16672,978,12394,15264,4708,36,12096,2055],[2399,1710,2341,9419,11402,5456,7779,11927,4890,13155,6713,6357,9649,474],[3663,10713,6015,12051,13722,12033,12970,5822,9023,2254,11107,11554,1267,11100],[9104,3502,2940,11930,12551,7524,4123,533,5204,8168,12173,3583,4871,13920],[882,6794,15420,9164,12630,2643,547,7634,9557,13951,15677,9726,12247,4050],[13959,4443,4017,6058,14933,13830,13000,14887,7307,2941,11086,15667,10602,3178],[9854,9553,11974,9451,9922,1484,15107,9412,9663,13658,11682,10307,15921,2712],[5145,3574,11029,12891,10732,3895,16275,765,8830,15684,1212,6012,15821,8639],[11424,10369,3446,14802,8573,4123,6201,8369,1254,9617,7117,6144,14102,1536],[5032,15560,11,14123,1966,15391,8951,13702,896,8319,3711,810,16298,6629]]
  Bflip_5 := [[11867,9749,5995,13447,1,0,0,0,0,13475,15876,12642,15484,0],[12706,2070,9845,16010,0,1,0,0,0,13265,1120,2926,15092,0],[12734,14856,3621,4720,0,0,1,0,0,14700,8953,13419,1554,0],[9580,10326,13317,487,0,0,0,1,0,2009,8330,7350,7448,0],[11847,6926,577,10420,0,0,0,0,1,1470,539,7938,6223,0],[5989,5830,6101,4480,0,0,0,0,0,2954,15932,14960,10336,1]]
  rows8 := [24,25,27,28,29,30,31,32]
  pivW8 := [0,1,2,3,9,10,11,12]
  freeW6 := [4,5,6,7,8,13]
  invW8_7 := [[4,5,3,3,1,1,4,4],[3,0,6,5,2,1,2,6],[3,0,1,5,4,5,1,5],[2,1,5,2,1,5,5,6],[3,4,3,0,5,2,4,5],[3,0,1,6,3,5,4,3],[4,5,4,6,2,6,4,3],[2,3,1,6,1,6,2,0]]

def step3CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,4),(2,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[1710,12933,69,5151,4377,12489,8346,7291,13762,1207,10950,10620,3546,15521],[10640,7519,907,9271,181,3620,16678,14994,2203,10920,16449,6596,10185,8086],[8724,2520,9998,2440,7163,14217,11363,10789,16101,11745,15001,7847,8159,12803],[14898,14244,12781,3279,14100,9930,502,2472,9776,8448,2660,12616,12859,15511],[12852,5005,3798,524,9369,6001,3013,16134,357,15373,2273,4915,1835,2894],[13292,3964,9469,4471,13222,92,16716,1890,4495,13066,15162,15382,12950,15476],[15673,6397,13108,7181,8107,691,6687,8881,6916,4960,6771,16186,7031,927],[13328,4236,9113,9286,6422,4677,4736,13257,13184,7127,10562,4536,14991,12770],[4995,8232,3309,6254,14120,132,9236,14422,9269,9126,3748,9450,14880,13344],[13223,381,7310,13354,3474,6168,16794,694,2350,9664,14217,4717,1571,9463],[14958,6275,2266,4382,2567,7390,7001,8099,14726,12896,8003,12419,13161,6756],[8221,14679,3744,4099,15518,12179,14848,9953,6078,15595,11193,3817,13959,9517],[12747,11162,13472,6280,13085,11505,10303,7244,6084,12347,13136,5606,9601,15775],[9963,1828,1502,11326,1026,5160,3501,5905,15405,15777,3565,1939,4622,11088]]
  U6_5 := [[11783,4825,16196,4346,11473,5714,11702,14177,1,5194,14154,3353,9842,0,0,6860,5194,6370,4165,0,0,0],[6852,5034,10772,2806,4393,16781,1243,11878,0,13440,6566,13854,12681,1,0,11564,8526,13965,9604,0,0,0],[11894,16801,14676,3456,7311,10700,15513,9128,0,4214,5110,9369,6327,0,1,3087,15337,6125,7791,0,0,0],[5076,2299,14345,3619,11285,12853,4192,557,0,4600,8911,1892,169,0,0,15141,1274,16710,8278,1,0,0],[15232,5035,6699,13369,16164,1457,5680,11212,0,13191,11096,9490,7694,0,0,4067,1029,395,15623,0,1,0],[11460,11975,14559,2765,4461,6423,9371,14371,0,10627,10503,6792,2459,0,0,441,5439,4173,1939,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,11,16,17,18,19,48,49,50,51]
  pivU16 := [0,1,2,3,4,5,6,7,9,10,11,12,15,16,17,18]
  freeU6 := [8,13,14,19,20,21]
  invU16_7 := [[4,5,0,3,1,2,4,5,6,5,1,3,6,0,0,1],[2,5,2,1,4,0,6,2,1,6,2,5,6,4,0,5],[6,1,1,3,3,0,3,6,6,5,0,0,6,5,3,2],[1,3,2,2,0,4,6,1,1,0,6,1,4,2,2,4],[2,6,5,3,4,2,5,6,1,4,3,0,4,6,1,6],[5,1,0,5,0,5,1,2,0,3,5,5,5,2,0,0],[0,5,0,6,3,4,6,6,5,5,4,6,6,0,3,4],[2,2,0,4,2,3,0,0,4,6,6,5,5,4,6,0],[4,0,1,6,1,4,0,2,0,3,0,3,1,1,5,5],[3,6,0,1,5,4,2,5,5,5,2,4,4,3,1,3],[0,4,6,1,2,2,5,5,4,6,5,2,2,1,2,1],[2,1,0,5,1,3,2,3,3,2,6,1,2,5,3,4],[0,0,1,2,5,6,6,0,1,1,5,5,0,0,0,0],[3,3,3,6,0,1,3,2,4,3,1,3,0,0,0,0],[0,6,5,0,3,6,1,0,2,1,2,1,0,0,0,0],[1,3,5,4,2,2,1,3,2,5,3,4,0,0,0,0]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[6500,0,0,0,0,0,0,0,0,0,0,0,0,0],[4329,6500,0,0,0,0,0,0,0,0,0,0,0,0],[15989,4329,6500,0,0,0,0,0,0,0,0,0,0,0],[11955,12505,4008,10975,9713,5739,14666,2168,7005,5501,10262,5096,13716,8558],[974,13295,14540,3886,891,16383,4837,11053,16423,3307,14194,9942,11547,7401],[1251,3484,321,12332,7094,11068,2141,14639,9802,11306,6545,11711,3091,8249],[12733,6784,3650,13150,12313,14257,8018,15287,16125,3227,6095,8744,4588,9884],[10505,2207,16736,2717,6092,11585,8823,3376,1106,9263,489,15873,2258,8131],[10290,11489,16208,12464,10015,16011,5060,5674,11212,5790,2225,265,2317,4548],[11186,5632,1807,15075,3009,8713,1811,9442,8071,15774,6780,3217,14388,8080],[9557,6590,369,1269,0,7914,15292,10706,10043,882,3208,14274,1083,7688],[4547,10577,326,11786,2265,8704,9758,6738,11396,7989,28,7504,1610,6407],[6268,13196,10668,6150,686,16552,16733,11127,11608,5136,1037,16531,0,8344],[2873,16749,1390,8554,12914,8087,8593,9686,8398,3024,6910,1236,14229,12559]]
  Bflip_5 := [[14861,10754,15248,2234,4931,6576,15295,1,0,7350,0,0,0,0],[811,5716,9787,11608,13082,1121,1397,0,1,4165,0,0,0,0],[9571,8430,10866,0,7574,2446,11128,0,0,3276,1,0,0,0],[6651,7704,10147,6531,12687,12397,11208,0,0,980,0,1,0,0],[1894,9913,7696,7261,1995,15819,16117,0,0,14014,0,0,1,0],[13082,6549,8578,9880,14377,23,16394,0,0,9702,0,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,6,9]
  freeW6 := [7,8,10,11,12,13]
  invW8_7 := [[4,5,1,1,6,2,2,6],[4,5,0,5,6,0,3,4],[1,3,2,6,0,2,3,3],[0,1,6,3,0,1,4,6],[5,2,3,4,3,6,1,0],[1,3,2,4,0,6,3,5],[1,6,5,3,2,3,1,5],[1,0,0,3,4,0,4,5]]

def step4CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,5),(2,2),(2,3),(2,4),(2,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[11186,8605,3729,7641,11758,16467,2068,3421,13849,12199,7494,9919,9573,7851],[10050,9763,16002,7973,16154,2863,7494,14765,13811,14114,5461,12987,6167,1163],[3193,8311,12855,362,3884,8105,478,4725,15231,7418,15299,6952,3111,16797],[7822,2945,11175,6761,1074,5707,11847,1763,15901,15640,8906,3708,11078,1018],[10267,13393,12323,5731,16365,12768,14503,7799,4529,7462,4904,5569,12563,2393],[11250,10533,9834,8386,3189,6795,1401,9105,11779,8170,5327,1275,5468,175],[7467,11771,4446,5395,10195,6282,8331,12377,5310,11420,9034,9490,7424,3166],[14762,7417,9535,12153,11508,11869,16721,8602,14588,8260,83,39,6846,4621],[10713,8093,4709,4616,791,6877,7975,14357,425,16742,10985,15502,12000,16451],[14972,10930,6747,7254,10799,3651,15011,12808,3096,11321,1551,14395,15913,16582],[11784,3455,9410,9746,14791,5866,5720,15739,15870,14488,2737,7711,16711,11273],[8197,14584,8572,2484,8224,4661,9386,4337,7919,8686,10141,7034,7243,9048],[10685,12108,2226,8494,6276,11179,14009,1430,4712,8511,2198,6716,5567,12861],[8321,16123,9857,16473,10477,2307,1188,15331,6263,4303,8325,13856,4016,3104]]
  U6_5 := [[7222,16275,6614,1133,8496,9796,13999,12959,4603,5940,12456,2563,2912,5376,1,10780,15932,0,0,0,0,0],[11928,16240,7890,9401,15967,6526,11226,14652,4873,13165,408,9939,1356,7907,0,12495,11865,1,0,0,0,0],[5205,6079,4534,8940,15166,11899,3542,9936,4893,6051,9084,1344,8167,2844,0,11515,4452,0,1,0,0,0],[7966,6498,3261,5540,7600,15425,2867,5513,16322,1443,12464,9174,13063,8628,0,15729,16478,0,0,1,0,0],[3009,8935,12708,12852,13124,14454,6960,6395,12132,1909,16704,7959,15161,2889,0,7644,658,0,0,0,1,0],[7871,463,5599,12099,15098,12600,12469,8035,7632,118,9601,11759,1561,15003,0,12740,14441,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,9,10,11,12,13,14,15,48,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16]
  freeU6 := [14,17,18,19,20,21]
  invU16_7 := [[6,6,6,6,4,1,3,4,1,5,0,1,1,1,1,1],[3,1,5,2,4,4,2,1,6,2,4,2,1,5,1,0],[4,4,0,4,6,1,6,4,4,6,4,4,2,0,1,6],[4,0,0,0,5,1,1,3,4,2,4,3,0,2,4,2],[0,1,3,4,4,4,0,0,0,1,1,2,3,5,3,6],[6,6,1,3,2,1,4,1,2,4,2,2,2,1,3,0],[4,2,2,3,1,5,5,4,5,4,6,2,6,1,5,3],[4,1,6,0,6,3,5,3,2,1,4,5,3,1,1,0],[6,0,2,4,0,5,3,6,5,0,4,2,6,6,0,2],[6,0,6,5,5,0,2,4,6,2,5,4,1,5,2,2],[5,6,4,5,4,1,4,3,5,2,3,1,4,1,3,0],[4,2,6,4,0,3,6,5,2,4,4,1,4,2,4,1],[4,2,3,0,1,3,5,0,1,4,5,6,3,5,5,5],[2,6,1,6,6,5,0,4,4,0,1,5,6,1,1,0],[4,1,1,1,0,6,2,2,0,6,6,2,0,4,3,2],[5,4,6,3,2,0,3,0,3,5,1,0,3,3,2,1]]
  fCoeffs := [0,0,0,0,0,1]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[15797,0,0,0,0,0,0,0,0,0,0,0,0,0],[4014,15797,0,0,0,0,0,0,0,0,0,0,0,0],[10356,4014,15797,0,0,0,0,0,0,0,0,0,0,0],[15410,14732,15076,8836,6207,4119,14115,7993,260,6989,9247,5184,9079,8544],[7062,11020,15711,5763,10897,10349,11236,12000,10345,2303,5188,6916,2024,1778],[4661,12431,5745,6961,10600,12688,2692,8814,16547,9818,7560,11623,7728,8263],[9734,5190,7931,14605,693,10855,10233,7160,13715,13898,9752,15535,7500,8541],[5580,9263,12753,7108,6187,15562,978,1236,8520,12523,10265,6416,14718,16153],[6676,13805,4938,15389,7013,2666,785,135,2167,4446,14283,319,12737,1042],[14195,1786,1790,9289,10414,16529,9453,5640,9814,7595,11114,16347,16362,15032],[11839,6159,1443,2871,1693,2624,6189,5945,8298,1821,15736,7399,3207,3926],[14590,8589,7623,8301,5515,13461,9919,360,12533,3711,13580,16788,5449,15052],[1411,8478,4979,9958,5427,13795,5205,10227,9451,12774,14452,6975,243,4190],[14359,6650,2859,14987,1756,14085,1311,263,10176,196,74,11393,9275,2525]]
  Bflip_5 := [[6661,2180,13682,2331,891,709,4181,16066,1,0,0,0,0,0],[8431,6427,3404,14466,7084,354,3955,11995,0,1,0,0,0,0],[13842,12619,11537,2711,1056,560,4252,16791,0,0,1,0,0,0],[546,10729,7832,10290,5913,2179,2304,13145,0,0,0,1,0,0],[30,2227,13942,422,2748,10781,2149,9638,0,0,0,0,1,0],[14099,5187,8195,15696,3508,5610,7827,1691,0,0,0,0,0,1]]
  rows8 := [0,1,2,3,4,5,6,24]
  pivW8 := [0,1,2,3,4,5,6,7]
  freeW6 := [8,9,10,11,12,13]
  invW8_7 := [[6,2,1,0,2,1,4,3],[2,2,1,1,0,0,5,1],[6,6,2,0,1,3,4,5],[5,2,5,1,2,2,5,1],[4,5,0,1,2,5,0,6],[5,1,2,1,2,6,0,3],[0,4,1,3,4,4,4,5],[5,3,3,5,0,4,3,5]]

def step5CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[7097,4127,830,2302,9028,11983,6102,3571,8243,935,1254,2888,12410,15296],[4776,10213,6552,8264,13735,189,496,3887,39,7622,12878,7868,2812,9968],[4653,1300,12122,7708,8661,1571,11252,1300,4943,10530,8115,724,9190,2599],[5697,4451,8281,13180,7679,4522,9744,3797,9012,7369,6312,8885,12818,1743],[963,11150,5652,1305,14821,13414,1282,16241,15815,12438,16029,9195,15202,8635],[909,1875,13330,2673,9608,5872,1912,880,481,4690,11303,2691,6325,4869],[7870,6501,16056,1491,12147,16030,9282,7616,7073,472,4796,12968,15243,13874],[15397,11175,16448,121,8641,13947,13976,3311,11204,721,16494,16650,13062,15516],[8897,8856,4463,11453,12604,15852,15486,5898,10282,1143,10874,8205,12536,910],[2417,2882,12711,8041,6078,11788,2132,5400,4205,13401,13654,4426,11285,14646],[891,9946,1277,15162,12041,10035,5406,14674,3700,14636,14027,2545,12848,956],[11929,13224,3451,12265,844,7134,1683,9284,14191,6938,7954,16283,10092,8929],[624,1367,3285,16519,342,13427,4153,8222,7402,15959,9051,11363,10527,7550],[11524,13915,5923,8516,16504,12557,3106,7193,3758,6419,552,4838,15005,8733]]
  U6_5 := [[13511,13859,8775,14108,2179,10947,11740,14449,16747,282,15171,8376,13846,10549,4559,9416,1,0,0,0,0,0],[11203,6414,15260,15231,3483,7583,11437,9283,4984,11515,5084,1365,12565,15120,16234,8261,0,1,0,0,0,0],[16610,12005,14182,6055,8560,15703,12111,7790,14833,8186,4574,16631,16056,5604,8966,9060,0,0,1,0,0,0],[4884,16048,13113,10216,6956,2371,15566,6378,3203,7221,14476,7735,8209,11875,13543,1150,0,0,0,1,0,0],[15950,13216,7671,9422,6830,5498,2502,4843,15184,346,11082,10084,13191,6220,8695,914,0,0,0,0,1,0],[13707,10063,12882,13746,6911,6037,11651,188,13227,16109,16230,874,2099,11268,16460,1083,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[5,3,5,3,1,3,2,1,6,0,3,0,2,6,2,2],[4,1,3,5,1,1,6,5,1,3,5,0,2,1,2,4],[3,1,6,3,2,6,2,2,5,2,1,3,0,3,3,2],[2,3,2,1,0,4,3,4,1,4,6,6,2,1,2,3],[1,5,2,1,6,1,1,3,0,2,3,6,3,6,0,0],[2,5,2,6,3,4,6,2,3,3,2,3,4,0,1,4],[1,2,6,1,4,2,5,0,4,5,2,5,2,0,0,4],[2,6,5,3,4,3,1,0,4,6,0,0,1,4,6,6],[6,5,6,6,5,4,5,6,6,4,3,1,1,3,6,1],[6,1,3,5,3,1,4,4,1,3,1,0,6,6,4,6],[5,0,3,2,5,2,3,2,3,2,6,3,0,0,0,0],[6,4,5,6,1,2,4,4,6,4,3,4,6,4,0,6],[0,4,5,2,5,5,0,2,3,5,1,1,3,0,5,1],[6,5,2,5,3,3,2,3,2,0,2,2,5,0,2,3],[2,4,3,6,6,3,3,0,0,6,3,2,4,0,4,3],[6,0,1,6,3,5,6,0,4,5,3,2,3,6,3,6]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[4523,0,0,0,0,0,0,0,0,0,0,0,0,0],[2094,4523,0,0,0,0,0,0,0,0,0,0,0,0],[14396,2094,4523,0,0,0,0,0,0,0,0,0,0,0],[4817,11554,6694,4824,4457,12004,15411,368,5298,10684,7662,14560,12745,1019],[4352,16761,2660,9946,6660,15756,5585,50,13406,14161,7403,8585,696,5371],[3601,2842,12207,16506,12350,4803,1396,16439,11509,6123,9145,2247,4062,15788],[15831,16675,5568,13763,618,10820,9085,8750,9731,5588,14640,3448,2506,4661],[3409,10335,809,11239,5545,14673,3436,5452,6375,12902,8203,9966,6186,11024],[11817,1822,10980,7235,8674,7648,8187,11973,11865,2141,7676,8597,11116,961],[6891,3343,12862,16,1702,2235,741,8375,15775,7742,2426,2527,9543,7794],[9896,10650,15222,5533,13923,12977,4200,2294,14274,5763,15064,586,9898,1322],[162,8220,12731,7296,1110,6856,13925,11183,1736,15814,6156,7541,16689,12595],[10669,3820,9817,13176,5029,16089,10213,13170,862,7348,2873,2190,4867,11724],[13323,8047,13422,8395,9497,8361,8821,14937,1923,2158,14987,13865,319,8701]]
  Bflip_5 := [[1699,12611,4142,8595,15787,13371,2310,16786,1,0,0,0,0,0],[10349,11527,8492,11841,9166,8857,8714,16370,0,1,0,0,0,0],[5044,5988,2349,15224,10405,10606,1182,4512,0,0,1,0,0,0],[4489,10081,6683,14315,6608,1837,6709,16772,0,0,0,1,0,0],[1397,4270,5722,3629,830,9026,15379,6963,0,0,0,0,1,0],[13175,4214,12419,8570,3815,7171,15659,3141,0,0,0,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,6,7]
  freeW6 := [8,9,10,11,12,13]
  invW8_7 := [[6,1,4,1,0,0,1,2],[5,0,1,0,5,3,6,0],[1,0,1,6,2,5,4,1],[1,3,1,6,0,6,5,6],[2,6,0,4,6,1,0,3],[1,5,0,5,3,0,0,3],[1,5,4,0,5,2,2,1],[1,0,4,6,2,2,5,2]]

def step6CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(4,1),(4,2)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,13,14]
  rest8 := [12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[5188,5940,3149,14192,6508,15323,3314,9805,6429,6021,13741,10983,3389,9651],[5682,8043,5859,14081,11876,7595,6564,3166,14307,12354,5612,7443,2367,6444],[4266,4652,12508,9407,13433,6646,11732,14550,7546,11430,8122,4158,2691,4288],[4727,12013,2643,15045,11395,3011,13368,7432,16766,4405,2601,5436,6114,12050],[177,13380,7568,5891,13630,24,11268,1034,3185,6688,12178,5839,10924,7329],[3833,831,16138,10031,13521,4002,11166,4959,979,16558,1905,14751,1721,16291],[3606,6460,13276,60,1212,2421,15325,1570,13352,10745,12053,3424,11329,3512],[4097,7254,14659,11699,339,16051,5059,12972,7186,8331,14216,3856,11251,2596],[4200,3821,13126,15123,8458,11278,7206,6482,13629,999,11308,9952,1233,8971],[15620,13099,7038,4243,6402,704,6221,5646,15556,13927,15732,1266,6043,6628],[2467,7627,12702,14122,128,7996,13928,313,6255,7313,5590,16358,8535,15932],[110,6437,6489,7235,13675,5662,6632,11803,15514,15944,13925,12647,14894,14384],[3962,9600,6701,9751,8272,4681,7332,7009,7382,10656,13365,3201,6927,14027],[15544,15338,2393,13399,14217,11570,760,12967,4933,2099,3991,16036,5955,4181]]
  U6_5 := [[7480,9407,10739,6444,14761,13852,8157,11262,4091,11524,3002,13688,3888,1033,1708,0,1,0,0,0,0,0],[4966,4762,2384,2767,10780,13990,4275,4258,12814,14098,14967,5972,9624,12241,13085,0,0,1,0,0,0,0],[601,3645,9708,5914,6742,10396,2764,1014,7128,707,3781,2522,10990,13125,3435,0,0,0,1,0,0,0],[12681,7663,14278,773,4781,12557,2886,15155,5297,3193,5689,14016,2499,4213,4355,0,0,0,0,1,0,0],[6436,3062,2601,12416,2850,7014,8198,1668,12041,10389,11657,7307,6089,14108,673,0,0,0,0,0,1,0],[10751,6876,13548,16736,16279,3341,11070,15026,1943,5646,7157,9440,5633,8043,9902,0,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[1,6,4,4,0,3,6,4,5,1,6,0,0,6,1,0],[5,1,3,6,1,5,5,6,6,2,0,1,0,3,5,2],[4,2,3,0,1,0,2,3,2,6,3,5,4,5,2,0],[1,5,4,6,5,1,5,2,0,4,0,3,4,1,0,2],[3,6,6,3,3,0,5,5,0,2,1,1,1,0,0,5],[5,1,4,6,0,3,0,0,4,0,5,0,2,5,3,3],[4,2,6,3,4,5,6,5,1,1,0,3,0,4,3,4],[3,0,0,5,5,6,3,3,2,6,3,3,3,6,4,6],[3,5,3,2,1,2,2,3,2,1,6,5,1,0,2,6],[3,5,2,1,4,0,0,6,3,5,6,3,3,0,4,4],[4,5,5,3,4,1,1,0,4,2,0,0,4,5,5,5],[3,6,2,2,6,0,2,2,0,1,3,6,6,6,1,6],[2,1,0,3,1,5,2,5,0,1,3,1,6,6,3,4],[0,5,5,4,3,0,6,4,5,1,3,2,6,2,5,1],[3,2,0,3,6,6,4,4,1,2,2,0,0,2,1,2],[0,6,6,2,0,5,4,0,4,1,0,3,6,4,4,1]]
  fCoeffs := [0,0,0,1,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,13,14]
  rest10 := [12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[7100,0,0,0,0,0,0,0,0,0,0,0,0,0],[5895,7100,0,0,0,0,0,0,0,0,0,0,0,0],[2959,5895,7100,0,0,0,0,0,0,0,0,0,0,0],[6,11860,16096,11689,3385,13716,15617,11223,6957,2098,8916,11165,13140,2490],[1867,13790,1815,4507,2319,9890,2885,4738,9274,8202,4410,11070,5186,7092],[7174,7906,6606,12218,13422,3091,1190,5584,9850,14709,7891,5642,3667,14317],[2735,13001,14345,1694,8378,8941,10106,14445,4421,15729,10314,12247,1303,15913],[5581,16371,5666,6916,13835,6970,9927,2638,9562,3836,14726,12298,1649,13912],[132,3549,9372,12796,11134,994,5656,15999,256,11003,11308,3702,15453,2092],[1731,9056,2895,11383,16595,11692,2626,8847,10069,11781,10999,4655,6651,13099],[13554,11764,4815,5298,11728,4510,9519,4421,9343,5196,11274,5401,4220,8715],[16634,12988,2095,3167,129,3412,4398,6981,5686,14890,5320,1384,6553,7405],[60,1004,10663,15479,16226,8120,4459,15804,13369,9459,16580,13113,8821,5966],[11276,547,8298,5954,3381,12762,8604,11665,13401,15789,12834,1606,9731,13053]]
  Bflip_5 := [[15595,3410,7332,3631,3101,15816,9864,1,0,0,0,0,0,0],[7932,14422,6615,5170,12361,10812,233,0,1,0,0,0,0,0],[14021,11630,14347,13926,8540,16695,850,0,0,0,1,0,0,0],[10248,5019,14831,5824,920,4940,6737,0,0,0,0,1,0,0],[8196,2169,5680,1480,5982,9801,14061,0,0,0,0,0,1,0],[1691,2535,9867,14498,826,14535,16397,0,0,0,0,0,0,1]]
  rows8 := [0,1,3,4,5,6,7,8]
  pivW8 := [0,1,2,3,4,5,6,9]
  freeW6 := [7,8,10,11,12,13]
  invW8_7 := [[6,6,1,2,1,5,3,1],[0,3,0,2,2,6,2,6],[4,5,2,3,2,5,6,4],[2,3,3,6,0,2,4,6],[2,6,3,4,5,4,4,6],[2,6,1,5,5,2,6,5],[1,1,6,0,1,5,3,5],[1,2,0,4,2,6,5,1]]

def step7CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(2,5)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[11125,10648,3480,4452,6413,1922,2207,16265,1616,14454,4676,8901,14922,3559],[6457,11142,12973,7860,16053,3917,5781,15424,15649,5734,16646,4725,2235,15965],[15245,7027,8053,11486,14733,14520,987,7710,6272,1441,1543,1530,10102,922],[5468,12783,16317,977,2657,1480,1007,2638,10309,6730,16387,3805,9968,703],[15639,5921,5911,9379,2870,15268,157,6174,929,7324,3849,14662,8033,9381],[9424,9664,12323,3621,3646,11568,5104,3164,1378,6097,12179,15107,13627,5125],[9597,4591,7863,9147,12938,12296,5856,13747,16792,1876,28,11754,810,3013],[2955,638,13761,13604,5807,1171,8855,10723,14758,11400,8809,2784,16098,9354],[5121,12542,12060,6996,1310,3160,2044,4650,5491,2318,14294,4301,11661,6464],[14845,6705,5025,12247,15972,6730,11003,1463,4539,581,16432,4772,181,3729],[12760,15551,10452,15726,3034,5326,2909,1904,16446,16665,12309,10773,13249,8312],[720,3984,5315,9878,1716,5897,13941,4032,1090,3066,10975,10046,7838,3489],[11142,15681,10536,13031,15980,6225,3814,9847,6092,14161,6483,223,8495,12173],[11037,13562,7487,9496,3913,16363,5331,10829,9784,5734,16334,14653,10009,13024]]
  U6_5 := [[9896,12639,8073,3460,14069,4093,7449,13883,13688,4037,12851,9347,10102,4121,1,0,0,0,0,0,0,0],[14022,8377,15213,2767,3025,16157,12814,11219,7022,1670,535,8440,3192,2539,0,0,0,1,0,0,0,0],[16672,9362,15635,10993,9694,3274,9256,5062,12494,15298,16553,13302,12990,15226,0,0,0,0,1,0,0,0],[11802,15810,1842,3091,4605,6758,3497,8344,1296,2657,5242,16501,9565,3309,0,0,0,0,0,1,0,0],[2391,1921,7656,15042,711,5609,1831,16460,5634,15116,9158,8157,13614,7550,0,0,0,0,0,0,1,0],[9562,9635,6236,11905,15940,2132,16713,7827,7299,6409,2188,8074,1278,4219,0,0,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,9,10,11,12,13,14,15,48,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16]
  freeU6 := [14,17,18,19,20,21]
  invU16_7 := [[4,3,5,4,3,4,4,6,5,0,6,3,6,4,1,2],[0,5,2,4,4,5,3,6,4,1,3,2,4,5,6,0],[0,4,6,4,6,5,5,3,4,2,4,1,6,2,0,2],[6,2,6,3,6,2,3,4,6,0,4,5,5,4,6,5],[5,4,1,5,1,5,3,4,0,4,5,5,5,3,3,2],[6,2,1,4,1,3,5,1,3,4,3,5,2,4,6,0],[5,5,4,0,4,0,1,5,1,2,2,0,0,5,5,2],[2,2,5,4,6,1,0,3,4,5,2,1,1,2,0,3],[4,4,2,0,4,3,2,5,2,3,1,2,3,0,3,6],[6,5,5,4,1,3,2,1,5,4,1,4,3,3,0,2],[6,2,2,3,0,0,6,1,0,6,5,1,6,3,6,1],[2,4,5,0,4,6,4,6,1,1,2,0,6,0,4,5],[5,5,0,1,5,4,1,6,6,0,6,3,1,4,6,5],[1,4,0,4,2,1,3,0,5,6,2,1,3,5,4,4],[4,2,0,0,0,4,0,3,0,0,4,3,1,6,4,1],[2,6,2,2,5,5,1,4,5,2,3,6,5,3,2,2]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[11931,0,0,0,0,0,0,0,0,0,0,0,0,0],[14468,11931,0,0,0,0,0,0,0,0,0,0,0,0],[15051,14468,11931,0,0,0,0,0,0,0,0,0,0,0],[4089,8681,12125,7000,7450,14130,14988,9491,8536,10117,14159,792,10650,1803],[6307,1813,8961,390,2633,6611,3370,10513,2182,11480,419,13818,12091,6623],[2159,6370,2343,4931,9357,2677,1819,7316,8271,6690,2648,16015,6157,15004],[14175,10928,22,15454,14629,6016,11157,1388,14974,16028,11705,1266,4887,2100],[7233,11008,5284,9252,4075,4194,969,13841,5485,15269,790,10757,796,5430],[361,11842,8465,3215,11533,9079,4063,16373,14151,3275,9739,6748,14598,4283],[1012,2188,1386,5624,2119,1503,461,14397,8187,16223,2035,2515,10479,9887],[4246,11715,16147,1033,7938,1392,5578,13714,5052,10175,2890,15769,13130,4507],[8151,9205,2634,12671,81,13463,10999,6389,9963,6737,2727,3575,2833,6461],[10597,13986,11897,6162,9085,5102,11880,10317,13910,370,16163,15819,14225,11242],[5295,12228,4140,2351,4613,12047,2701,5790,6427,11125,1236,6563,1456,6428]]
  Bflip_5 := [[9491,1733,470,7973,2812,9666,1,0,0,0,0,0,0,0],[933,2534,9118,11453,1141,13462,0,1,0,0,0,0,0,0],[3161,6758,12453,7496,2504,3914,0,0,1,0,0,0,0,0],[11303,11365,6880,4989,7385,12623,0,0,0,1,16804,1,0,0],[7234,8716,8990,2290,9101,12274,0,0,0,3,16799,0,1,0],[3901,2818,5943,1109,15495,11195,0,0,0,8,16786,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,9,10]
  freeW6 := [6,7,8,11,12,13]
  invW8_7 := [[3,6,3,1,0,0,4,5],[6,4,6,2,4,5,4,1],[6,0,4,1,0,0,6,1],[0,2,4,0,6,1,1,5],[0,1,3,6,5,3,3,4],[4,0,6,6,1,3,1,3],[1,3,3,3,1,3,1,3],[0,4,6,3,2,2,1,3]]

def step8CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(3,3),(3,4)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[10906,1901,7856,16648,5227,15685,26,16259,2706,10612,14803,7090,14237,11935],[676,12114,7211,14662,13272,1598,6532,1249,3549,12729,4313,1733,12350,11627],[10684,15956,10709,16131,7931,7878,4669,1679,13738,9589,6133,7506,391,2844],[11215,13142,4855,8509,13073,3341,9383,6149,6073,12898,471,13320,7889,907],[15844,12467,3603,5351,10274,678,2174,6947,8250,14607,7385,6128,7434,9947],[2675,15151,5112,839,959,6809,9847,9860,10352,615,3112,3711,7829,10970],[2108,13656,3769,3360,15572,370,16424,7568,10070,9910,7634,2630,15256,7605],[14282,252,14664,10648,1974,14327,16172,45,16519,5063,13919,4315,13638,7140],[254,9318,7095,2228,16251,3916,7232,12759,8732,13638,12193,8897,3569,9570],[11539,12234,7561,11757,12909,8211,3655,14820,8294,2415,6764,5026,8246,2457],[10677,13453,12233,14952,9000,7229,15839,14473,14693,3229,11857,10312,6549,7363],[9039,5634,6518,3767,14881,5564,16021,5447,14500,6617,7842,16045,6869,14020],[6981,9000,12121,1742,9664,7469,1653,1118,14743,1826,8794,10622,3736,6031],[12191,8723,84,15976,13549,602,12560,936,7588,3156,2930,6541,8629,4044]]
  U6_5 := [[10096,1596,6647,16407,6126,15804,3846,1103,14877,9792,10627,15884,14648,8449,1,0,0,0,0,0,0,0],[1450,10743,9111,3996,3210,6080,469,2092,6702,7774,12784,9119,9837,8747,0,1,16804,1,0,0,0,0],[13121,5980,6329,2081,913,10883,13026,12878,16294,4656,9273,13120,7827,10709,0,3,16799,0,1,0,0,0],[6764,14355,10921,6043,2145,900,7290,15509,13645,1825,12571,4844,16447,6050,0,8,16786,0,0,1,0,0],[4075,5476,2499,12052,1200,3112,10422,6001,10973,6346,14096,14036,2337,4440,0,21,16752,0,0,0,1,0],[2244,5349,767,15365,12808,1012,13927,5050,2880,2970,8690,15006,3642,9675,0,55,16663,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,48,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16]
  freeU6 := [14,17,18,19,20,21]
  invU16_7 := [[2,6,3,4,5,4,5,6,6,3,0,1,5,4,4,0],[0,0,5,2,6,0,2,0,2,0,6,1,4,5,3,4],[1,0,2,6,5,4,2,5,4,6,5,2,6,0,3,3],[0,4,3,6,2,5,4,1,0,2,2,0,3,4,0,3],[3,6,3,1,6,1,3,5,0,6,4,2,3,5,5,4],[1,2,3,2,1,2,5,0,4,1,6,5,5,3,3,0],[2,5,0,0,2,4,1,1,3,4,1,2,0,3,3,6],[3,3,2,1,0,3,1,5,2,0,2,5,1,2,5,0],[0,2,3,6,6,6,5,4,5,1,6,4,6,0,4,4],[5,6,4,3,4,0,3,2,4,6,4,6,6,6,3,5],[3,2,6,3,2,2,3,0,5,3,2,0,1,0,2,3],[6,5,0,2,3,5,5,2,0,3,5,4,1,2,5,5],[0,5,6,6,5,6,3,3,1,3,3,0,2,2,6,3],[6,5,5,4,3,2,3,6,6,1,5,1,3,0,6,0],[4,4,6,4,6,3,5,5,5,3,2,5,2,5,0,0],[3,1,3,1,4,2,6,2,4,5,2,0,2,0,0,0]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[2279,0,0,0,0,0,0,0,0,0,0,0,0,0],[10234,2279,0,0,0,0,0,0,0,0,0,0,0,0],[10331,10234,2279,0,0,0,0,0,0,0,0,0,0,0],[14830,2531,10416,5799,7665,7071,2804,5819,13746,5558,8911,4668,9600,9025],[10063,12796,1732,5317,5063,6027,12035,13983,3882,13706,5861,3689,15979,6374],[2203,7800,16625,13287,9142,9736,14003,10988,3061,11249,7896,12139,7207,7782],[11506,9734,12883,6654,1843,2119,11164,4499,12376,2531,11130,113,15716,14171],[8751,9976,9246,11125,1089,9197,7061,16727,7104,5408,15467,9684,5682,13738],[5885,1343,15451,9686,12306,13777,14368,123,12262,12300,1323,15213,16785,11175],[11524,13841,6132,4062,3038,15732,13219,4144,14295,6128,8727,866,11519,5287],[13795,2406,9693,15904,14926,2849,2954,15088,5412,7861,14266,610,13192,2913],[3421,8314,13131,1098,1865,8915,10524,400,2603,14534,7134,15947,9605,4283],[5030,7422,16660,11180,5536,286,3161,455,12352,13598,14655,16227,11383,14],[11422,2810,12466,2303,16265,14132,1334,3596,15593,14437,15463,10388,14800,16007]]
  Bflip_5 := [[11534,14291,2276,16102,7118,16797,1,0,0,0,0,0,0,0],[2402,7726,16448,1344,5718,634,0,1,0,0,0,0,0,0],[9183,11794,12960,5769,13271,10133,0,0,1,0,0,0,0,0],[546,4756,7864,9560,2735,11120,0,0,0,0,0,1,0,0],[12616,2342,14556,8991,10891,14684,0,0,0,0,0,0,1,0],[9275,3710,11162,4963,11558,2649,0,0,0,0,0,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,9,10]
  freeW6 := [6,7,8,11,12,13]
  invW8_7 := [[2,2,5,2,1,1,3,2],[5,1,3,2,2,1,5,5],[1,2,0,3,6,1,5,5],[1,4,0,6,6,1,6,2],[0,1,6,6,4,2,6,1],[1,3,3,1,5,2,2,3],[4,3,6,5,3,6,1,0],[5,1,4,6,2,4,5,1]]

def step9CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(3,3),(3,4)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[11599,10667,5929,247,8147,7474,6275,6723,16530,1160,8022,3256,15850,5402],[8422,2966,6168,9033,15387,10605,8084,9497,4504,13139,11472,10818,8978,12419],[4680,10477,11979,944,3200,12925,5021,3893,10852,436,12278,13735,11656,8282],[6282,8404,4788,287,7641,7093,12687,10500,15216,2980,2214,12219,10934,15120],[8484,8423,5220,2243,12233,12262,4964,14895,24,3142,5690,3202,15597,10420],[11187,5187,11844,5247,1483,5981,5610,9996,12528,9100,3854,15504,6398,8968],[3591,302,2754,11422,14540,1413,8848,12950,3120,13749,5472,16299,1288,8931],[2570,8758,8083,12180,14824,7598,6676,4181,14089,6045,550,15738,16342,3084],[16235,13906,4401,9976,13096,7915,15005,9651,8897,2696,1255,1028,1843,7594],[6044,3991,7625,15979,5898,10949,338,8031,5296,1828,14329,11700,14458,4311],[4932,10291,6934,9160,13345,1415,310,8199,14698,9677,13273,6919,12656,13762],[2902,2215,14891,9937,1661,14948,8191,25,2878,1611,6517,10057,1841,5911],[13189,10720,14570,15224,2715,11222,3158,13367,7809,9534,12896,139,13161,6024],[5611,13882,2277,7937,5005,11928,10385,9003,9246,7696,285,371,5419,14875]]
  U6_5 := [[1107,9545,16328,11892,3493,10207,1050,5692,12937,0,0,7360,5790,1,2723,0,0,0,0,0,0,0],[9190,8015,9889,9924,5879,10713,10854,12660,14781,1,3,6,14926,0,9733,0,0,1,0,0,0,0],[1439,6104,3139,13483,872,16381,6159,4241,10729,0,1,13943,2685,0,8826,0,0,0,1,0,0,0],[1950,6378,8724,13103,8887,15556,3045,15677,9955,0,0,8175,12550,0,5396,0,0,0,0,1,0,0],[12552,7095,8425,227,1920,1395,11102,3698,1263,0,0,13718,9192,0,7276,0,0,0,0,0,1,0],[13972,216,10932,7273,14137,15632,10341,6331,9510,0,0,3830,7995,0,11004,0,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,11,12,13,14,15,16,17,48,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16]
  freeU6 := [13,17,18,19,20,21]
  invU16_7 := [[4,5,2,1,2,2,6,4,2,5,1,4,2,3,1,2],[1,3,5,5,3,5,4,6,1,2,1,4,1,1,3,0],[4,4,2,1,4,5,1,4,5,6,5,5,3,3,1,0],[6,2,6,2,4,3,1,6,4,3,3,4,0,3,4,4],[0,6,2,0,6,5,3,1,0,2,2,1,1,4,1,2],[3,5,1,0,0,4,1,3,5,1,1,3,5,1,1,4],[6,3,0,3,2,3,4,3,5,2,3,1,3,4,3,1],[0,5,4,5,3,6,4,6,4,3,0,1,2,1,5,2],[4,4,3,5,2,4,3,5,4,2,5,2,5,6,2,6],[3,5,4,1,1,2,0,0,6,2,1,0,1,0,4,2],[5,4,4,4,2,3,6,5,5,1,6,4,0,5,5,4],[5,0,3,0,6,4,0,2,4,2,5,4,3,5,2,2],[3,3,2,0,6,0,0,2,0,0,3,3,3,6,5,4],[0,4,6,3,1,3,3,0,2,1,1,2,2,2,0,2],[4,6,0,0,0,0,0,1,1,2,0,4,4,2,0,0],[4,4,6,0,0,0,0,4,2,3,6,1,5,4,0,0]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[2080,0,0,0,0,0,0,0,0,0,0,0,0,0],[87,2080,0,0,0,0,0,0,0,0,0,0,0,0],[1076,87,2080,0,0,0,0,0,0,0,0,0,0,0],[4640,6507,716,7302,11950,11835,7225,9669,13223,16115,15202,11136,14670,833],[773,12119,6990,526,9698,16566,8377,11668,3715,10634,562,14749,2885,6562],[4009,11376,16178,11585,4857,4972,9582,7138,3584,692,1605,5671,2137,15974],[8583,15306,11567,915,8899,10347,10940,7298,12944,11204,383,2917,11494,15017],[10725,510,248,13324,6511,13635,10698,8260,8520,15660,15527,9877,3284,3099],[9801,8942,16080,10789,1124,13365,11262,3780,2780,14098,15388,16271,11119,15415],[14382,4538,42,5948,12240,1729,4715,7510,13371,11084,14257,10277,291,12868],[12050,4997,14993,1427,2828,13226,12128,10174,5799,2081,7602,5937,3584,5736],[9027,12174,7832,10696,12,8509,7490,13503,10585,6559,5345,3321,11295,13040],[14002,16088,4691,11131,1296,14054,9608,11163,1696,10133,11316,9770,8289,9853],[7583,1283,628,5657,7989,10739,16589,7956,3107,4719,16402,15228,12934,6819]]
  Bflip_5 := [[10733,3821,6494,3259,12895,9047,1,0,0,0,0,0,0,0],[5298,15341,3662,15129,11786,5295,0,1,0,0,0,0,0,0],[13721,7498,10706,3771,11788,5668,0,0,1,0,0,0,0,0],[11278,4259,7076,8121,10073,1354,0,0,0,1,16804,1,0,0],[4373,11422,6119,1693,14582,13581,0,0,0,3,16799,0,1,0],[13299,8680,4980,9643,9797,9735,0,0,0,8,16786,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,9,10]
  freeW6 := [6,7,8,11,12,13]
  invW8_7 := [[1,3,0,5,3,4,0,4],[6,1,4,3,3,4,4,3],[0,0,3,4,3,6,4,5],[0,1,6,0,5,2,5,3],[0,5,5,4,2,2,0,3],[2,3,0,1,3,0,0,5],[6,6,0,4,6,2,5,3],[6,3,5,3,4,0,5,2]]

def step10CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,5),(3,3),(3,4)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,14]
  rest8 := [13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[6221,8157,12972,15876,12932,11471,1786,11606,3597,2149,7250,9533,9664,16119],[16437,11157,5566,13760,13279,12468,11148,10015,5352,1310,4877,158,12470,12663],[15627,680,10446,2386,942,5390,5117,9855,13330,3849,5515,11350,4767,6015],[3019,1637,4555,4793,8986,1863,14976,10895,10756,5176,7433,16593,5113,5549],[15374,13084,8350,3177,6400,10285,6589,15568,483,14,3031,10269,13158,13370],[8260,16120,10654,468,5543,6144,11066,6418,16517,1307,7711,1908,4722,3830],[11409,9381,14395,3364,10372,7604,6288,10018,11234,15193,5938,5342,9227,1462],[5170,9805,8099,3913,8937,13616,2775,11281,6736,12363,10444,4782,2914,7792],[7263,12729,8519,4552,13610,6160,14730,297,14189,15677,7305,2699,4702,7582],[8113,15557,6247,8527,5917,15277,3959,604,2452,3464,14586,5744,15705,11479],[3769,3563,2763,13276,8036,5100,10292,2283,11626,1083,15405,6648,9986,13846],[12314,10084,9768,3132,8590,13843,2592,1132,9547,12013,15241,2361,978,4759],[2473,7588,5674,12278,160,15985,7998,8540,12651,10682,13279,6273,14941,15208],[4172,6319,8652,10662,14313,13954,7034,919,10032,7395,14036,7931,4959,3642]]
  U6_5 := [[15415,2378,11903,1676,5844,16677,6946,12331,6729,8597,5399,16108,13667,236,1,0,0,0,0,0,0,0],[194,13801,4642,10667,1779,15899,9010,8347,12091,6505,8706,114,12090,10970,0,1,16804,1,0,0,0,0],[15030,4627,12687,3824,8017,7804,15089,7213,8539,516,2367,16041,6796,10213,0,3,16799,0,1,0,0,0],[11641,12269,16324,14828,8373,11025,11908,12314,10868,9234,4026,423,9709,1652,0,8,16786,0,0,1,0,0],[6904,16757,16648,9729,5987,14308,3945,14995,11253,16332,4718,6144,8980,14688,0,21,16752,0,0,0,1,0],[6720,1312,13657,15531,4899,9412,9672,14621,3774,6921,11815,12293,4652,14331,0,55,16663,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,7,8,9,10,11,16,17,48,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16]
  freeU6 := [14,17,18,19,20,21]
  invU16_7 := [[1,0,0,5,2,2,6,6,5,1,3,4,1,3,2,1],[6,1,0,1,2,0,3,4,3,1,4,2,2,2,1,2],[2,1,2,4,6,2,0,1,5,5,5,1,2,5,3,0],[5,1,1,6,2,3,6,2,0,1,2,2,2,1,6,6],[6,3,6,6,5,4,5,5,0,6,3,5,2,1,4,6],[2,6,3,3,0,5,1,0,1,4,5,4,1,4,6,2],[3,5,4,2,4,3,5,4,5,5,1,2,0,3,4,5],[1,4,2,1,1,1,3,2,6,4,2,2,5,3,6,6],[6,1,1,6,1,2,2,3,1,4,2,6,3,0,0,3],[0,6,4,6,1,0,0,2,0,0,2,4,0,0,4,1],[0,5,2,1,5,6,4,5,0,4,5,6,5,4,1,1],[0,0,6,5,6,0,2,1,2,5,5,4,4,4,6,6],[5,3,2,4,4,1,6,2,5,5,6,4,0,0,0,0],[3,1,5,2,4,5,6,2,5,5,3,0,2,5,2,5],[1,3,0,1,3,4,4,3,6,2,0,3,3,4,0,0],[0,3,0,4,2,0,2,4,3,2,6,6,5,5,0,0]]
  fCoeffs := [0,0,0,0,1,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[3469,0,0,0,0,0,0,0,0,0,0,0,0,0],[7450,3469,0,0,0,0,0,0,0,0,0,0,0,0],[3189,7450,3469,0,0,0,0,0,0,0,0,0,0,0],[10229,6159,8139,8945,3869,12237,16293,10554,13926,10866,6251,14921,3316,14549],[3631,6590,3066,6635,12365,2817,2924,13219,15556,7636,13792,13179,10061,9068],[9331,13837,16118,11331,12938,4570,514,6253,2881,5941,10556,1886,13491,2258],[10973,13560,441,13298,11629,16512,5938,10889,1040,12425,11473,4136,7172,9926],[4151,5115,1063,4852,3319,8380,9516,7339,14044,563,8720,4997,8521,10225],[618,15052,11069,178,14937,8404,2332,15466,1114,14526,5255,7194,14590,371],[13070,5569,7821,13269,151,9715,7431,3253,14137,7612,14600,14413,2890,12362],[10438,3786,653,14877,12076,14138,3812,15133,9944,11343,11584,14348,8825,7804],[4995,5274,1061,12377,511,8164,15201,7191,2700,10951,10042,15048,13090,600],[8481,16493,3981,10757,13095,7537,6419,1823,11698,11370,6615,3919,1401,2866],[3157,15147,3363,12977,264,12324,15629,158,179,8762,16630,4251,10493,8941]]
  Bflip_5 := [[16657,11682,1087,7564,14526,9849,1,7182,0,2744,0,0,0,0],[8023,15174,11953,3841,4238,2157,0,4702,1,1470,0,0,0,0],[985,4663,11289,14684,1571,16613,0,4873,0,13643,1,0,0,0],[5770,4781,12097,2802,1687,1246,0,7486,0,4361,0,1,0,0],[8841,8771,7016,15516,16013,1528,0,4314,0,12887,0,0,1,0],[670,9101,10238,5427,15430,11929,0,3585,0,15533,0,0,0,1]]
  rows8 := [0,1,2,3,4,5,6,24]
  pivW8 := [0,1,2,3,4,5,7,9]
  freeW6 := [6,8,10,11,12,13]
  invW8_7 := [[1,3,3,6,2,1,0,1],[3,4,4,4,0,1,5,4],[0,5,1,0,1,0,4,6],[2,2,3,3,2,3,6,3],[5,3,6,6,2,2,1,1],[5,1,2,1,2,0,5,6],[0,5,4,3,4,4,3,0],[4,0,4,5,3,5,6,3]]

def step11CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[10389,8885,2977,261,6894,13219,10603,16284,11755,788,694,8326,4961,564],[15639,16732,3684,13549,3894,1916,6334,9302,3977,13190,5566,2175,6131,8825],[15082,10768,3025,10229,4410,9664,6368,1778,10632,12068,11559,13418,14919,2715],[3824,6749,12324,4133,16200,7065,11809,163,182,7658,11010,8328,10693,3674],[15267,10893,14775,2053,6801,5827,16606,13199,940,15869,14687,5705,15861,14951],[14579,9400,9219,14005,1520,6796,2510,7631,4312,6809,3482,11928,9301,1530],[1321,5268,3450,8970,9729,4396,1325,15713,4841,14554,1307,11222,16433,2028],[6753,16455,7233,10409,9168,13671,15101,13242,5003,2101,5254,15862,6115,11172],[573,15066,3994,13911,5156,12926,8626,10302,1114,15461,1199,5548,6346,10520],[4207,12890,15720,4848,15760,1690,15705,5437,9786,3090,11550,1845,13888,3561],[12228,7009,14232,13188,242,8000,9132,15200,892,7737,16468,15664,2751,7906],[4399,15823,15380,10299,7472,9717,3186,4941,9591,2979,712,15281,11169,12365],[10533,9779,10009,12688,7060,14861,1126,842,1966,3058,12477,3434,10823,6831],[5128,13041,2577,7816,12892,11254,16604,12322,11940,2077,11871,10558,3057,684]]
  U6_5 := [[8480,11689,11364,10131,1119,9540,14124,1395,15080,7545,5695,12045,4788,11641,920,8204,1,0,0,0,0,0],[14709,12468,6428,6712,11616,11294,12757,9796,169,12228,13443,12626,7619,6426,768,14210,0,1,0,0,0,0],[393,8819,7123,343,9111,12901,10487,13564,5859,8879,1700,6038,10053,13536,16627,6811,0,0,1,0,0,0],[3193,8787,4331,3301,6154,74,4665,9938,13342,5764,4262,10142,4582,8425,11239,2009,0,0,0,1,0,0],[9060,4954,751,15208,1657,6835,14669,15651,7835,8078,5168,4645,9371,1947,3404,2401,0,0,0,0,1,0],[4513,7367,6046,12723,4166,7979,13817,13284,3106,4405,2727,5983,5108,7889,11626,6027,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,48]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[0,4,1,4,3,4,5,2,1,2,5,1,6,6,0,0],[6,2,3,0,6,5,6,5,1,0,2,5,5,4,1,3],[1,3,2,6,5,6,0,1,3,6,4,1,4,4,5,1],[5,5,4,5,3,1,5,2,0,5,6,0,0,5,1,0],[3,3,6,2,0,4,4,0,5,3,5,5,4,6,3,6],[6,4,2,2,1,5,0,4,4,3,3,2,0,1,4,1],[5,1,0,2,6,0,5,3,4,1,5,6,4,2,2,5],[6,3,3,3,2,0,6,3,5,4,2,5,5,1,4,0],[5,2,1,1,3,0,3,4,4,6,6,2,6,3,5,6],[6,1,0,5,4,6,2,1,4,1,3,3,4,6,0,2],[3,2,5,5,2,6,3,0,2,1,4,6,0,2,3,4],[3,5,6,3,5,1,2,2,0,5,6,5,5,5,3,4],[0,5,3,4,4,3,1,5,0,4,1,0,1,1,0,0],[1,3,4,2,3,2,5,4,4,1,5,2,0,5,0,1],[1,2,2,1,1,1,2,0,6,1,6,2,6,3,3,3],[1,6,2,1,2,2,6,0,3,6,0,2,3,6,4,1]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[4394,0,0,0,0,0,0,0,0,0,0,0,0,0],[13521,4394,0,0,0,0,0,0,0,0,0,0,0,0],[6343,13521,4394,0,0,0,0,0,0,0,0,0,0,0],[2865,6175,8507,15880,3915,11192,11539,1381,2128,11442,12388,2193,12861,7248],[2525,10841,16747,3844,16727,9737,9796,11467,14637,429,13094,7034,5234,5711],[13333,168,5014,5321,12892,5615,5268,15426,14679,5365,4419,14614,3946,9559],[6320,10854,1953,12876,10746,7851,7860,13138,7618,2963,5546,13220,13849,4980],[2404,3503,15046,8260,2209,1765,4328,7126,5961,8868,11268,5251,11722,11803],[5153,5564,14968,3204,5030,11964,15204,9886,7098,6932,3874,6029,4226,7521],[2138,678,12957,12681,14450,10411,10690,10390,13487,8050,10555,15553,10585,13364],[7505,1819,11078,4621,10153,13185,5314,7996,7740,11048,109,15458,7626,16469],[1227,1767,12902,11604,15526,16096,3320,4569,5117,654,9579,15805,1126,2007],[9043,13269,10034,10082,10581,8509,15723,9216,14876,16193,15896,8565,8205,10976],[8548,5617,3120,4786,7429,14982,7292,1973,1056,11514,812,7758,16554,2547]]
  Bflip_5 := [[6283,16016,9820,6433,8386,4697,9466,16440,1,0,0,0,0,0],[6450,16339,3900,7035,12450,1540,10046,16137,0,1,0,0,0,0],[3033,11367,15437,4984,1583,6069,9900,10850,0,0,1,0,0,0],[2017,11468,7032,14265,10420,16106,7794,12101,0,0,0,1,0,0],[4080,8160,3228,6150,10020,12267,3260,1156,0,0,0,0,1,0],[999,6862,14292,330,5026,14193,8924,9783,0,0,0,0,0,1]]
  rows8 := [24,25,26,27,28,29,30,31]
  pivW8 := [0,1,2,3,4,5,6,7]
  freeW6 := [8,9,10,11,12,13]
  invW8_7 := [[5,2,0,3,6,4,0,1],[4,0,6,0,6,2,0,6],[5,1,3,0,3,3,2,3],[5,4,6,4,4,0,6,2],[3,2,4,6,0,6,4,6],[6,3,4,4,2,0,5,4],[5,3,6,3,0,0,0,0],[3,2,0,5,6,4,2,5]]

def step12CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2),(4,1),(4,2)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,13,14]
  rest8 := [12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[2780,6215,7373,16043,9776,5280,1594,3617,10841,8117,11513,16398,303,7087],[16272,12582,16741,5073,1664,14823,12740,15589,6985,7004,7242,6094,7794,5682],[2018,15645,8392,7896,15509,5321,13119,10824,9187,2029,5788,12556,8889,7338],[9781,4084,5566,15544,14896,2637,14704,8651,1556,12755,587,7264,8881,4817],[13972,14530,9205,11253,4943,10483,10874,5868,1212,13697,3381,8106,7675,10154],[15222,661,16674,7641,6872,1865,5459,12911,2048,7658,13282,5234,1692,14452],[3677,2461,13645,13152,11720,11641,7139,6418,13356,5656,9076,15029,9499,11065],[3289,6572,1623,6618,4265,14875,1447,7473,8590,3949,12231,14377,10461,848],[14747,10886,11635,5052,12536,14110,1001,1634,15617,4091,6497,1323,9188,2045],[9284,4152,11316,5076,6334,5492,7651,15130,9613,16633,10688,5700,14966,11895],[15698,7786,6486,1626,15355,3276,4029,5974,5885,7010,15584,286,7906,27],[13098,16230,15060,3353,5472,977,2627,5481,13528,9742,13823,13115,2966,12495],[11387,3168,9892,16047,8783,12987,16743,11715,6157,12463,6126,15333,7444,8684],[11089,10642,7940,10296,10188,12488,7716,11494,6336,2101,15142,2465,13682,8191]]
  U6_5 := [[12032,15762,5539,3213,3253,9259,9200,12793,9542,6055,4466,13464,7856,7854,14386,0,1,0,0,0,0,0],[13257,685,10030,15922,664,11024,9914,10824,7288,328,6497,9435,10465,15420,8765,0,0,1,0,0,0,0],[5390,13377,7484,2037,5327,5415,3437,3960,12616,8266,7253,15648,9449,12590,12194,0,0,0,1,0,0,0],[2542,13843,16087,8990,2781,11354,4618,13797,8552,5354,1428,10399,4900,4623,10226,0,0,0,0,1,0,0],[8213,5064,13231,13229,11316,1040,3698,12130,8608,2168,6057,5623,14703,16575,8860,0,0,0,0,0,1,0],[4657,10155,7132,15262,12740,13467,14955,1008,14297,8150,8506,745,5792,187,10412,0,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,49]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[5,6,4,4,3,3,2,6,1,2,3,4,4,3,0,5],[2,0,2,4,4,3,0,2,3,0,3,2,1,0,5,1],[1,3,4,1,5,3,1,2,5,4,1,4,6,0,2,6],[5,0,0,1,6,4,1,2,4,4,5,1,1,3,4,6],[0,2,0,3,4,4,6,5,1,0,4,3,2,0,0,5],[1,0,4,6,2,6,5,3,2,0,4,0,4,3,6,4],[4,4,0,0,6,4,6,1,3,4,3,2,4,2,2,0],[0,4,6,2,4,0,0,0,3,0,0,1,3,6,6,3],[4,0,1,0,2,1,1,2,4,0,5,1,1,0,3,0],[5,6,5,0,1,0,0,5,3,6,3,1,4,4,3,5],[6,1,0,2,3,4,3,3,1,4,1,6,1,1,0,6],[4,6,1,1,2,2,2,3,1,4,2,4,3,3,0,6],[4,0,4,4,0,2,0,0,4,6,1,3,6,1,1,4],[2,0,2,1,1,5,6,0,2,0,2,0,1,6,3,4],[4,0,5,3,3,2,3,4,0,3,5,4,0,3,4,1],[0,4,2,1,5,4,1,0,1,3,0,6,0,6,1,3]]
  fCoeffs := [1,0,0,0,0,0]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[6047,0,0,0,0,0,0,0,0,0,0,0,0,0],[15906,6047,0,0,0,0,0,0,0,0,0,0,0,0],[862,15906,6047,0,0,0,0,0,0,0,0,0,0,0],[4688,6732,16803,6382,16150,4543,4944,12961,1289,1288,8026,8547,1440,3707],[11706,16373,50,8749,6632,3857,12139,6214,10386,4014,8094,3845,5199,10427],[7823,10937,15910,16472,657,12264,11863,3846,15518,15519,8781,8260,15367,13100],[13209,9300,3699,3658,11831,5299,5275,3743,11645,10518,14900,3610,6946,15300],[9039,16214,6877,1480,14373,16743,194,102,1364,10069,6666,8090,11548,13524],[12404,8453,15581,3819,16791,7015,11068,3912,8602,1322,5538,15500,9903,2158],[12547,10377,13916,9881,3734,12194,4337,3004,12872,3563,1839,1092,6102,11594],[11602,4796,9445,1392,11792,5495,14527,10800,10379,4613,344,11183,1476,11509],[2616,5428,12106,8690,4664,7706,15876,5632,8022,7695,4602,8880,2572,14394],[9689,5399,6542,4382,7011,10425,12978,15745,7451,10634,6759,8619,2380,4530],[15354,13649,5677,4985,11358,14044,11807,730,10821,4914,421,1974,13483,5854]]
  Bflip_5 := [[13580,15047,12808,2314,1337,9099,4450,1,0,13944,0,0,0,0],[6471,13331,10679,7617,9411,3421,3677,0,1,7000,0,0,0,0],[13978,7817,7846,427,11788,7298,13329,0,0,14224,1,0,0,0],[4695,6905,4111,9884,3430,5396,7587,0,0,2309,0,1,0,0],[3880,9186,9083,2011,9471,7447,8636,0,0,7341,0,0,1,0],[11064,4917,3861,8520,3891,6177,10350,0,0,7380,0,0,0,1]]
  rows8 := [24,25,27,28,29,30,31,32]
  pivW8 := [0,1,2,3,4,5,6,9]
  freeW6 := [7,8,10,11,12,13]
  invW8_7 := [[1,5,3,3,4,2,1,5],[2,2,2,1,4,6,6,4],[2,1,3,3,2,6,5,4],[3,2,2,2,6,0,3,1],[2,1,4,6,2,0,4,4],[3,3,1,5,2,0,6,0],[6,5,1,4,6,5,6,1],[5,2,0,2,5,4,6,4]]

def step13CertD1 : KmFlipCert where
  pairs14 := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,2),(1,5),(2,0),(2,3),(2,4),(2,5),(3,3)]
  piv8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest8 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  invP14_5 := [[13682,4511,11505,5161,1753,1146,62,12211,16773,8800,9527,15081,608,6292],[4980,5441,1836,15048,15453,3818,14941,7400,2275,12218,12457,12115,4525,11543],[5918,10554,7851,16468,7752,5705,3540,7030,3713,11590,14004,7273,9731,8636],[13590,3522,8987,5557,1073,14228,1237,13976,10585,5077,11679,12152,2779,13430],[8419,15005,16338,16615,15066,7440,8999,2588,15396,7444,5540,14539,5155,5158],[9510,4649,3098,16086,12618,9904,13343,12493,1897,7844,8629,2720,4168,3098],[14982,2722,3321,8909,7739,16669,12475,13346,11563,5970,16779,1208,1100,13882],[3456,13607,13299,11918,11856,739,1663,4998,4410,13991,1143,14509,15099,14597],[10926,15579,9033,545,1468,14124,5215,7961,5254,7850,13460,2396,8003,12439],[9371,10301,10656,4950,10813,16806,13303,11513,8047,3077,2317,10869,5001,10811],[9508,8675,16369,4680,1889,13576,10412,15242,4935,9818,9332,14202,8438,7134],[14205,13394,8100,2208,15197,3305,6974,120,11984,12251,13913,13879,8803,8363],[9284,14390,2533,1724,15251,6919,9661,15813,10740,5795,10107,15371,3084,11690],[3212,7391,14215,1236,14995,8858,11044,16264,8955,10580,15491,11378,14272,6787]]
  U6_5 := [[4856,853,13775,327,13901,5084,3505,11247,2264,8059,1375,3233,6474,6259,11774,2353,1,0,0,0,0,0],[16426,12676,6472,5289,11704,14670,69,2807,15172,4022,11831,1643,9593,4725,11237,9165,0,1,0,0,0,0],[3364,7311,1117,5367,13284,16215,15294,10661,107,9469,13321,5096,5867,9597,764,618,0,0,1,0,0,0],[4089,12128,14440,9707,4469,3317,6710,2480,4994,5666,5626,11200,13065,6544,2752,8544,0,0,0,1,0,0],[176,13524,10683,9548,861,4909,14588,13652,12900,5635,15275,1194,11841,4552,6787,9754,0,0,0,0,1,0],[13047,10264,4255,5406,6590,5288,5941,11228,1608,3245,7464,8485,14114,5874,4906,14509,0,0,0,0,0,1]]
  rows16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  pivU16 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  freeU6 := [16,17,18,19,20,21]
  invU16_7 := [[5,5,6,4,6,0,6,6,5,3,2,0,2,1,4,3],[4,5,5,4,2,2,2,2,4,3,3,4,4,3,5,6],[2,4,0,1,2,1,6,0,4,3,1,0,6,2,2,6],[3,4,4,0,2,6,2,2,1,0,5,3,1,3,3,2],[1,4,1,4,2,1,2,2,2,5,5,5,3,2,6,3],[5,0,0,5,1,3,4,1,1,4,1,6,3,4,2,0],[5,0,2,3,6,1,1,4,2,6,5,1,5,5,3,0],[0,3,3,6,1,2,2,2,1,3,3,1,4,3,6,1],[5,4,4,2,5,0,6,3,3,2,1,6,0,4,6,2],[4,1,6,3,4,5,6,6,3,4,3,2,2,1,5,1],[6,2,2,6,4,4,5,3,0,1,2,4,5,5,0,0],[6,1,1,1,1,5,2,6,3,3,3,0,2,4,4,6],[6,6,0,1,3,0,2,0,2,5,2,2,2,1,3,3],[0,4,2,2,4,6,5,1,4,5,5,1,5,5,1,5],[3,3,1,5,3,5,2,0,4,1,0,5,2,1,4,2],[3,2,4,1,1,1,1,6,1,5,4,3,0,6,0,6]]
  fCoeffs := [2,1,2,5,1,6]
  piv10 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  rest10 := [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
  invF14_5 := [[12685,0,0,0,0,0,0,0,0,0,0,0,0,0],[16205,12685,0,0,0,0,0,0,0,0,0,0,0,0],[8113,16205,12685,0,0,0,0,0,0,0,0,0,0,0],[14936,11471,13860,2078,13122,3496,16325,14523,7906,10755,11190,544,5069,5923],[8461,7363,2307,13566,3784,10272,7634,10729,7288,6099,12668,5884,3207,10239],[12443,13449,2345,10607,3685,13311,482,2284,8901,6052,5617,16263,11738,10884],[3891,2377,3707,9115,1676,7584,5235,291,3807,12087,11711,1704,124,3413],[1660,12942,376,4942,5278,15746,8305,12867,12218,3447,909,3511,10125,14361],[6010,11946,4031,293,15699,5672,6641,623,1326,11155,16004,7061,4876,5921],[9718,12303,15959,12409,3540,2447,3456,3503,13618,9376,3618,9763,1738,9078],[2601,10496,10551,16377,14419,14579,13644,15734,16061,5380,2568,8329,14820,8568],[6251,1751,13981,14892,6814,6723,13720,13825,6368,8205,4514,16763,14311,13648],[12336,10670,14147,8738,4435,6829,538,10954,9608,9922,6724,1257,523,1547],[5904,15994,6409,3585,14727,12665,172,9107,6388,3868,11791,15187,16083,11597]]
  Bflip_5 := [[2982,183,9718,1752,16401,15982,1612,1,0,8099,0,0,0,0],[15613,14907,15882,8348,11317,684,53,0,1,14357,0,0,0,0],[1457,2814,4488,15545,11938,829,13130,0,0,983,1,0,0,0],[9861,11081,11885,690,603,8851,14307,0,0,5084,0,1,0,0],[5134,12465,10462,8601,7345,11553,2564,0,0,6923,0,0,1,0],[1131,3774,8146,15850,637,1715,4220,0,0,2098,0,0,0,1]]
  rows8 := [0,1,2,3,4,5,6,7]
  pivW8 := [0,1,2,3,4,5,6,9]
  freeW6 := [7,8,10,11,12,13]
  invW8_7 := [[3,5,3,0,4,6,2,2],[1,1,0,5,6,0,3,0],[3,6,5,0,4,0,5,6],[4,1,2,5,6,6,2,3],[1,4,2,1,0,0,6,3],[2,6,6,4,2,0,4,1],[4,4,3,2,0,5,3,5],[2,2,6,6,3,0,3,2]]

def rcACertD1 : ReadoutCert where
  cU0Sq := [4,0,4,2,2,4]
  alpha5 := [7523,132,13635,6551,14826,1]
  rows5 := [2,3,4,5,6]
  piv5 := [0,1,2,3,4]
  free1 := 5
  inv5_7 := [[6,5,2,6,0],[3,0,3,4,6],[1,1,2,4,3],[3,3,4,2,5],[5,6,6,4,6]]
  c0 := 439
  c1 := 1965
  c2 := 1070

def rcBCertD1 : ReadoutCert where
  cU0Sq := [4,0,4,2,2,4]
  alpha5 := [1736,6185,1374,471,6785,1]
  rows5 := [1,2,3,4,5]
  piv5 := [0,1,2,3,4]
  free1 := 5
  inv5_7 := [[0,2,3,0,5],[2,6,2,0,1],[4,5,4,4,0],[5,4,6,1,2],[4,5,5,0,4]]
  c0 := 96
  c1 := 2353
  c2 := 1488

theorem baseCertD1_ok : baseCertD1.check = true := by decide +kernel
theorem baseCertD1_eval : ∀ r : Fin 6, Stage2.evalV 3 (baseCertD1.gVec r) baseCertD1.px baseCertD1.py baseCertD1.pz = 0 := by decide +kernel
theorem baseCertD1_mul : ∀ r : Fin 6, Stage2.mulV 1 3 (Z_V1 ℤ) (baseCertD1.gVec r) = Stage2.mulV 1 3 (Stage2.L0_V1 ℤ) (baseCertD1.hVec r) := by decide +kernel
theorem step0CertD1_ok : step0CertD1.check baseCertD1.B1_5 baseCertD1.B1_5 = true := by decide +kernel
theorem step1CertD1_ok : step1CertD1.check step0CertD1.Bflip_5 step0CertD1.Bflip_5 = true := by decide +kernel
theorem step2CertD1_ok : step2CertD1.check baseCertD1.B1_5 step1CertD1.Bflip_5 = true := by decide +kernel
theorem step3CertD1_ok : step3CertD1.check step2CertD1.Bflip_5 step2CertD1.Bflip_5 = true := by decide +kernel
theorem step4CertD1_ok : step4CertD1.check step3CertD1.Bflip_5 step3CertD1.Bflip_5 = true := by decide +kernel
theorem step5CertD1_ok : step5CertD1.check step4CertD1.Bflip_5 step4CertD1.Bflip_5 = true := by decide +kernel
theorem step6CertD1_ok : step6CertD1.check baseCertD1.B1_5 step5CertD1.Bflip_5 = true := by decide +kernel
theorem step7CertD1_ok : step7CertD1.check step6CertD1.Bflip_5 step6CertD1.Bflip_5 = true := by decide +kernel
theorem step8CertD1_ok : step8CertD1.check step7CertD1.Bflip_5 step7CertD1.Bflip_5 = true := by decide +kernel
theorem step9CertD1_ok : step9CertD1.check step8CertD1.Bflip_5 step8CertD1.Bflip_5 = true := by decide +kernel
theorem step10CertD1_ok : step10CertD1.check step9CertD1.Bflip_5 step9CertD1.Bflip_5 = true := by decide +kernel
theorem step11CertD1_ok : step11CertD1.check step0CertD1.Bflip_5 step10CertD1.Bflip_5 = true := by decide +kernel
theorem step12CertD1_ok : step12CertD1.check baseCertD1.B1_5 step11CertD1.Bflip_5 = true := by decide +kernel
theorem step13CertD1_ok : step13CertD1.check step12CertD1.Bflip_5 W0_list5 = true := by decide +kernel
theorem rcACertD1_ok : rcACertD1.check readoutSpecCertA step13CertD1.Bflip_5 = true := by decide +kernel
theorem rcBCertD1_ok : rcBCertD1.check readoutSpecCertB step13CertD1.Bflip_5 = true := by decide +kernel

theorem ptD1_ne : ((0 : ℤ) : ℚ_[7]) ≠ 0 ∨ ((1 : ℤ) : ℚ_[7]) ≠ 0 ∨ ((0 : ℤ) : ℚ_[7]) ≠ 0 := by norm_num
theorem ptD1_qfPoly : qfPoly ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) = 0 := by unfold qfPoly; norm_num
theorem ptD1_L0_ne : ((1 : ℤ) : ℚ_[7]) + 3 * ((0 : ℤ) : ℚ_[7]) ≠ 0 := by norm_num

noncomputable def chainResultD1 : ChainReadoutResult 0 1 0 ptD1_ne ptD1_qfPoly
    (fun k => ((![step0CertD1, step1CertD1, step2CertD1, step3CertD1, step4CertD1,
      step5CertD1, step6CertD1, step7CertD1, step8CertD1, step9CertD1,
      step10CertD1, step11CertD1, step12CertD1, step13CertD1] : Fin 14 → KmFlipCert) k).fVec5)
    (rcACertD1.fW_5 step13CertD1.Bflip_5) (rcBCertD1.fW_5 step13CertD1.Bflip_5)
    rcACertD1.c0 rcACertD1.c1 rcACertD1.c2 rcBCertD1.c0 rcBCertD1.c1 rcBCertD1.c2 :=
  Classical.choice (chainReadoutResult_of_certs baseCertD1 baseCertD1_ok baseCertD1_eval baseCertD1_mul
    ptD1_ne ptD1_qfPoly ptD1_L0_ne
    step0CertD1 step1CertD1 step2CertD1 step3CertD1 step4CertD1 step5CertD1 step6CertD1
    step7CertD1 step8CertD1 step9CertD1 step10CertD1 step11CertD1 step12CertD1 step13CertD1
    step0CertD1_ok step1CertD1_ok step2CertD1_ok step3CertD1_ok step4CertD1_ok step5CertD1_ok step6CertD1_ok
    step7CertD1_ok step8CertD1_ok step9CertD1_ok step10CertD1_ok step11CertD1_ok step12CertD1_ok step13CertD1_ok
    rcACertD1 rcBCertD1 rcACertD1_ok rcBCertD1_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end BdmtvSplitCartan13.Stage4

end MergedPart1
