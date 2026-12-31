import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimBridge2

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination Bridge Part 3 (`DiskElimBridge3`)

Zero-coupling algebraic verifiers and Chow-form / moving-tangent-cubic bridge (ZERO imports
from `AwayInter*`) for the 11 residue-disk elimination certificates:
1. `homSpace` verifiers (`pt_smul_le_divHom_of_ps_van`, `RLineQ7_le_divHom_of_mul_eq`).
2. Moving tangent cubic (`tanCubic_moving_v3`) & `L1^2` `normRes` cancellation
   (`normRes_tanLine_L1Sq_div_tanCubic_XY`) for `V0` and `V3`.
3. Exact truncated rational power series (`TruncSerQ`, `TruncSerQ7`, `toTruncSerQ7_implicitPS_eq`).
4. Zero-coupling `IsChowWDiv`, `chow_le_divHom_v3`, and `chow_direct_split_3`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

private lemma divHom_congr_3 {d : ℕ} {x1 x2 : Stage2.V d ℚ_[7]} (h : x1 = x2) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    Stage2.divHom d x1 h1 = Stage2.divHom d x2 h2 := by subst h; rfl

private lemma divHom_congr_K {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {d : ℕ}
    {x1 x2 : Stage2.V d F} (h : x1 = x2) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    Stage2.divHom d x1 h1 = Stage2.divHom d x2 h2 := by subst h; rfl

private lemma mapV_ne_zero_of_inj {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hinj : Function.Injective φ) {v : Stage2.V d R} (hv : v ≠ 0) : Stage2.mapV d φ v ≠ 0 :=
  fun h0 => hv (by ext t; exact hinj (by simpa [Stage2.mapV] using congrFun h0 t))

private lemma linFormV1_111_ne_zero_K {F : Type*} [Field F] : Stage2.linFormV1 (1 : F) 1 1 ≠ 0 :=
  fun h0 => by
    have h := Stage2.evalV_linFormV1 (1 : F) 1 1 1 0 0 (by unfold qfPoly; ring)
    rw [h0, Stage2.evalV_zero] at h; norm_num at h

private lemma divHom_certLineXmZ_Q7_3 :
    Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
      (fun h0 => by
        have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
        rw [h0, Stage2.evalV_zero] at h; norm_num at h) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
  have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
    rw [h0, Stage2.evalV_zero] at h; norm_num at h
  have hL : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmZ_V1 := by
    ext m; simp [certLineXmZ_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV, Stage2.redMonCoeff]; split_ifs <;> simp
  have hne : certLineXmZ_V1 ≠ 0 := fun h0 => hA_ne (by rw [hL, h0, Stage2.mapV_zero])
  rw [divHom_congr_3 hL hA_ne (hL ▸ hA_ne), ← Stage2.mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hne, divHom_certLineXmZ]
  have h1 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ)) 1) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 := by
    rw [Stage2.mapDiv_ptPlace, diskParamPt_rat_eq .P1, mapPt_P1]
  have h3 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P3_pt ℚ)) 1) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 := by
    rw [Stage2.mapDiv_ptPlace, diskParamPt_rat_eq .P3, mapPt_P3]
  have h4 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ)) 1) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 := by
    rw [Stage2.mapDiv_ptPlace, diskParamPt_rat_eq .P4, mapPt_P4]
  have h5 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P5_pt ℚ)) 1) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
    rw [Stage2.mapDiv_ptPlace, diskParamPt_rat_eq .P5, mapPt_P5]
  simp only [map_add, h1, h3, h4, h5]

/-! ## Section 2: `homSpace` Verifiers, `tanCubic_moving_v3`, `TruncSerQ`, & `IsChowWDiv` Bridge -/

/-- Universal multiplicity verifier: if `shiftPS m (evalV_PS d f Q)` vanishes to order `k`,
then `k • [Q(m)] ≤ divHom d f`! -/
theorem pt_smul_le_divHom_of_ps_van (d k : ℕ) (Q : Disk11) (m : ℤ_[7])
    (f : Stage2.V d ℤ_[7]) (hfQ : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) f ≠ 0)
    (hvan : ∀ j < k, PowerSeries.coeff j (shiftPS m (evalV_PS d f Q)) = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ) ≤
      Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) f) hfQ := by
  let Lch := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (diskLchZ Q)
  have hLch_ps : shiftPS m (evalV_PS 1 (diskLchZ Q) Q) = 1 := shiftPS_evalV_PS_diskLchZ Q m
  have hLch_ne : Lch ≠ 0 := fun h0 => by
    have h1 := ptLaurentEmb_toFuncField_Z7 Q m 1 (diskLchZ Q)
    change ptLaurentEmb Q m (Stage2.toFuncField 1 Lch) = _ at h1
    rw [h0, map_zero, map_zero, hLch_ps, map_one, map_one] at h1
    exact one_ne_zero ((div_eq_zero_iff.mp h1.symm).resolve_right (by simpa using disk_zPS_shift_Q7_ne_zero Q m))
  have hLch_ord : Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 := by
    have h0 : Stage2.evalV 1 Lch ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
      have hc := congrArg PowerSeries.constantCoeff hLch_ps
      rw [constantCoeff_shiftPS, evalPS_evalV_PS, map_one] at hc
      have hq := congrArg (algebraMap ℤ_[7] ℚ_[7]) hc
      rw [Stage2.mapV_evalV, map_one] at hq
      exact hq.symm ▸ one_ne_zero
    have hnot := (Stage2.divHom_ptPlace_pos_iff 1 Lch hLch_ne _ _ _ (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr h0
    exact le_antisymm (not_lt.mp hnot) (Stage2.divHom_nonneg 1 Lch hLch_ne _)
  let LchPowZ : ∀ n : ℕ, Stage2.V n ℤ_[7] := fun n =>
    Nat.rec (Stage2.monToV 0 0 0 0) (fun r acc => Stage2.mulV r 1 acc (diskLchZ Q)) n
  have hPow_spec : ∀ n : ℕ,
      shiftPS m (evalV_PS n (LchPowZ n) Q) = 1 ∧
      ∃ hne : Stage2.mapV n (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ n) ≠ 0,
        Stage2.divHom n (Stage2.mapV n (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ n)) hne (Stage2.ptPlace (diskParamPt Q m)) = 0 := by
    intro n; induction n with
    | zero =>
      have h1 : evalV_PS 0 (Stage2.monToV 0 0 0 0) Q = 1 := by
        unfold evalV_PS; rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec Q).qfPoly_PS]; simp
      have hne0 : Stage2.mapV 0 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 0 0 0 0) ≠ 0 := fun h0 => by
        have h := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 0 + 0 = 0) 1 0 0 (by unfold qfPoly; ring)
        rw [← Stage2.mapV_monToV 0 0 0 0 (algebraMap ℤ_[7] ℚ_[7]), h0, Stage2.evalV_zero] at h; norm_num at h
      refine ⟨by simp [LchPowZ, h1], hne0, ?_⟩
      have h0 : Stage2.evalV 0 (Stage2.mapV 0 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 0 0 0 0))
          ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
        rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskParam_coe_qfPoly Q m)]; norm_num
      have hnot := (Stage2.divHom_ptPlace_pos_iff 0 _ hne0 _ _ _ (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr h0
      exact le_antisymm (not_lt.mp hnot) (Stage2.divHom_nonneg 0 _ hne0 _)
    | succ r ih =>
      rcases ih with ⟨ihps, hner, ihord⟩
      have hps : shiftPS m (evalV_PS (r + 1) (LchPowZ (r + 1)) Q) = 1 := by
        change shiftPS m (evalV_PS (r + 1) (Stage2.mulV r 1 (LchPowZ r) (diskLchZ Q)) Q) = 1
        rw [evalV_PS_mulV r 1, map_mul, ihps, hLch_ps, mul_one]
      have hmap : Stage2.mapV (r + 1) (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ (r + 1)) =
          Stage2.mulV r 1 (Stage2.mapV r (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ r)) Lch := by
        change Stage2.mapV (r + 1) _ (Stage2.mulV r 1 _ _) = _; exact Stage2.mapV_mulV r 1 _ _ _
      have hne' : Stage2.mapV (r + 1) (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ (r + 1)) ≠ 0 :=
        hmap.symm ▸ Stage2.mulV_ne_zero hner hLch_ne
      refine ⟨hps, hne', ?_⟩
      have hm := Stage2.divHom_mulV r 1 (Stage2.mapV r (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ r)) Lch hner hLch_ne
      rw [divHom_congr_3 hmap hne' (Stage2.mulV_ne_zero hner hLch_ne), hm, Finsupp.add_apply, ihord, hLch_ord, add_zero]
  rcases hPow_spec d with ⟨hd_ps, hd_ne, hd_ord⟩
  let u := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) f) hfQ /
           Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ d)) hd_ne
  have hemb : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d f Q))) := by
    rw [ptLaurentEmb_toFuncField_div_Z7 Q m d f (LchPowZ d) hfQ hd_ne, hd_ps, map_one, map_one, div_one]
  have hord_u : (k : ℤ) ≤ Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u := by
    rw [ordAt_ptPlace_eq_ptLaurentEmb_order, hemb]
    have hne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d f Q))) ≠ 0 := by
      rw [← hemb]; exact fun h0 => u.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
    by_contra hlt; push Not at hlt
    have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne).symm
    cases ho : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d f Q)))).order with
    | ofNat j =>
      rw [ho, Int.ofNat_eq_natCast] at hlt htop
      rw [ofPS_coeff_nat, PowerSeries.coeff_map, hvan j (by omega), map_zero] at htop; exact htop rfl
    | negSucc j => rw [ho] at htop; exact htop (ofPS_coeff_neg _ (by omega))
  have hdiv_u := Stage2.divHomRatio_val d _ _ hfQ hd_ne
  have hpl := congrFun (congrArg DFunLike.coe hdiv_u) (Stage2.ptPlace (diskParamPt Q m))
  change Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u =
    Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) f) hfQ (Stage2.ptPlace (diskParamPt Q m)) -
    Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) (LchPowZ d)) hd_ne (Stage2.ptPlace (diskParamPt Q m)) at hpl
  rw [hd_ord, sub_zero] at hpl
  intro v; simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hv : Stage2.ptPlace (diskParamPt Q m) = v
  · subst hv; simp; omega
  · simp [hv]; exact Stage2.divHom_nonneg d _ hfQ v

/-- Auxiliary line through `goldBasePt l` disjoint from `RLineF ℚ_[7] l`: `Z` for `l = 0,1,2`, `X - Z` for `l = 3`. -/
def goldAuxLine (l : Fin 4) : Stage2.V 1 ℚ :=
  match l with
  | 3 => Stage2.linFormV1 1 0 (-1)
  | _ => Stage2.linFormV1 0 0 1

/-- **1-Line `RLineF ℚ_[7] l` Membership Verifier**:
if `mulV 3 1 f (goldAuxLine l) = mulV 1 3 (goldLine l) q` over `ℚ`, then `RLineF ℚ_[7] l ≤ divHom 3 f`! -/
theorem RLineQ7_le_divHom_of_mul_eq (l : Fin 4) (f q : Stage2.V 3 ℚ)
    (hfQ : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) f ≠ 0)
    (hmul : Stage2.mulV 3 1 f (goldAuxLine l) = Stage2.mulV 1 3 (goldLine l) q) :
    RLineF ℚ_[7] l ≤ Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) f) hfQ := by
  let auxQ := Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) (goldAuxLine l)
  have haux_ne : auxQ ≠ 0 := fun h0 => by
    fin_cases l
    · have h := Stage2.evalV_linFormV1 (0 : ℚ_[7]) 0 1 1 0 1 (by unfold qfPoly; ring)
      rw [show Stage2.linFormV1 (0 : ℚ_[7]) 0 1 = auxQ by ext t; simp [auxQ, goldAuxLine, Stage2.linFormV1, Stage2.mapV, Stage2.monToV],
        h0, Stage2.evalV_zero] at h; norm_num at h
    · have h := Stage2.evalV_linFormV1 (0 : ℚ_[7]) 0 1 1 0 1 (by unfold qfPoly; ring)
      rw [show Stage2.linFormV1 (0 : ℚ_[7]) 0 1 = auxQ by ext t; simp [auxQ, goldAuxLine, Stage2.linFormV1, Stage2.mapV, Stage2.monToV],
        h0, Stage2.evalV_zero] at h; norm_num at h
    · have h := Stage2.evalV_linFormV1 (0 : ℚ_[7]) 0 1 1 0 1 (by unfold qfPoly; ring)
      rw [show Stage2.linFormV1 (0 : ℚ_[7]) 0 1 = auxQ by ext t; simp [auxQ, goldAuxLine, Stage2.linFormV1, Stage2.mapV, Stage2.monToV],
        h0, Stage2.evalV_zero] at h; norm_num at h
    · have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
      rw [show Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = auxQ by ext t; simp [auxQ, goldAuxLine, Stage2.linFormV1, Stage2.mapV, Stage2.monToV],
        h0, Stage2.evalV_zero] at h; norm_num at h
  have hdisj_aux : Disjoint (Stage2.divHom 1 auxQ haux_ne).support (RLineF ℚ_[7] l).support := by
    have hZ_disj : ∀ k : Fin 4, Disjoint (Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero).support (RLineF ℚ_[7] k).support := fun k => by
      rw [divHom_Z_V1_pts, Finset.disjoint_left]; intro v hv1 hv2
      have hv_pts : v = Stage2.ptPlace (diskParamPt .P0 0) ∨ v = Stage2.ptPlace (diskParamPt .P1 0) ∨
          v = Stage2.ptPlace (diskParamPt .P2 0) := by
        rw [← ptPlace_diskParamPt_inf .P0] at hv1
        dsimp only [infPlaceToDisk] at hv1
        rcases Finset.mem_union.mp (Finsupp.support_add hv1) with ha | hb
        · rcases Finset.mem_union.mp (Finsupp.support_add ha) with h0 | h1
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset (support_zsmul_subset _ _ h0)))
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1)))
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb)))
      rcases hv_pts with rfl | rfl | rfl <;> exact ptPlace_notMem_RLineQ7 _ 0 k hv2
    fin_cases l
    · have heq : auxQ = Z_V1 ℚ_[7] := by ext t; simp [auxQ, goldAuxLine, Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      rw [divHom_congr_3 heq haux_ne Z_V1_Q7_ne_zero]; exact hZ_disj 0
    · have heq : auxQ = Z_V1 ℚ_[7] := by ext t; simp [auxQ, goldAuxLine, Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      rw [divHom_congr_3 heq haux_ne Z_V1_Q7_ne_zero]; exact hZ_disj 1
    · have heq : auxQ = Z_V1 ℚ_[7] := by ext t; simp [auxQ, goldAuxLine, Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      rw [divHom_congr_3 heq haux_ne Z_V1_Q7_ne_zero]; exact hZ_disj 2
    · have heq : auxQ = Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) := by
        ext t; simp [auxQ, goldAuxLine, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      rw [divHom_congr_3 heq haux_ne (heq ▸ haux_ne), divHom_certLineXmZ_Q7_3, Finset.disjoint_left]; intro v hv1 hv2
      have hv_pts : v = Stage2.ptPlace (diskParamPt .P1 0) ∨ v = Stage2.ptPlace (diskParamPt .P3 0) ∨
          v = Stage2.ptPlace (diskParamPt .P4 0) ∨ v = Stage2.ptPlace (diskParamPt .P5 0) := by
        rcases Finset.mem_union.mp (Finsupp.support_add hv1) with ha | h5
        · rcases Finset.mem_union.mp (Finsupp.support_add ha) with hb | h4
          · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h3
            · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1))
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h3)))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h4))))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h5))))
      rcases hv_pts with rfl | rfl | rfl | rfl <;> exact ptPlace_notMem_RLineQ7 _ 0 3 hv2
  have hmulQ := congrArg (Stage2.mapV 4 (algebraMap ℚ ℚ_[7])) hmul
  rw [Stage2.mapV_mulV 3 1, Stage2.mapV_mulV 1 3] at hmulQ
  have hgl : Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) (goldLine l) = goldLine (R := ℚ_[7]) l := by
    ext t; simp [goldLine, Stage2.mapV]
  rw [hgl] at hmulQ
  have hqQ : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) q ≠ 0 := fun h0 => by
    rw [h0, LinearMap.map_zero] at hmulQ
    exact Stage2.mulV_ne_zero hfQ haux_ne hmulQ
  have hdiv_eq : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) f) hfQ + Stage2.divHom 1 auxQ haux_ne =
      Stage2.divHom 1 (goldLine l) (goldLine_ne_zero l) + Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) q) hqQ := by
    rw [← Stage2.divHom_mulV 3 1 _ _ hfQ haux_ne, ← Stage2.divHom_mulV 1 3 _ _ (goldLine_ne_zero l) hqQ]
    exact divHom_congr_3 (d := 4) hmulQ (Stage2.mulV_ne_zero hfQ haux_ne) (Stage2.mulV_ne_zero (goldLine_ne_zero l) hqQ)
  have hRL_le_gl : RLineF ℚ_[7] l ≤ Stage2.divHom 1 (goldLine l) (goldLine_ne_zero l) := fun v => by
    simp only [RLineF, Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  intro v
  by_cases hv : v ∈ (RLineF ℚ_[7] l).support
  · have haux0 : Stage2.divHom 1 auxQ haux_ne v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_aux hv)
    have hve := congrFun (congrArg DFunLike.coe hdiv_eq) v
    simp only [Finsupp.add_apply, haux0, add_zero] at hve
    have h1 := hRL_le_gl v; have h2 : (0 : ℤ) ≤ Stage2.divHom 3 _ hqQ v := Stage2.divHom_nonneg 3 _ hqQ v
    omega
  · rw [Finsupp.notMem_support_iff.mp hv]; exact Stage2.divHom_nonneg 3 _ hfQ v

/-! ### Moving Tangent Cubic (`tanCubic_moving_v3`) & `L1^2` `normRes` Cancellation -/

private lemma coeff_one_shiftPS_eq_evalPS_derivPS (g : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PowerSeries.coeff 1 (shiftPS m g) = evalPS (7 * m) (dvd_mul_right 7 m) (derivPS g) := by
  rw [coeff_shiftPS]; change _ = ∑' r : ℕ, PowerSeries.coeff r (derivPS g) * (7 * m) ^ r
  refine tsum_congr fun r => ?_
  rw [coeff_derivPS, show 1 + r = r + 1 by omega, Nat.choose_one_right]

/-- `2 × 2` tangent evaluation matrix of `b : Fin 2 → V 3 ℤ_[7]` along `diskSpec Q`. -/
noncomputable def tanEvalMat (Q : Disk11) (b : Fin 2 → Stage2.V 3 ℤ_[7]) :
    Matrix (Fin 2) (Fin 2) (PowerSeries ℤ_[7]) :=
  Matrix.of fun i j =>
    match i with
    | 0 => evalV_PS 3 (b j) Q
    | 1 => derivPS (evalV_PS 3 (b j) Q)

/-- Moving tangent cubic `fTan3(T) = e0 + β0(T) b0 + β1(T) b1 ∈ V 3 (PowerSeries ℤ_[7])` vanishing
to order `≥ 2` at `diskParamPt Q m` for all `m : ℤ_[7]`. -/
noncomputable def tanMovingF (Q : Disk11) (e0 : Stage2.V 3 ℤ_[7]) (b : Fin 2 → Stage2.V 3 ℤ_[7])
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (tanEvalMat Q b).det) ≠ 0) :
    Stage2.V 3 (PowerSeries ℤ_[7]) :=
  let rhs : Fin 2 → PowerSeries ℤ_[7] := fun i =>
    match i with
    | 0 => -evalV_PS 3 e0 Q
    | 1 => -derivPS (evalV_PS 3 e0 Q)
  let beta := solveMatPS (tanEvalMat Q b) hM_det rhs
  Stage2.mapV 3 PowerSeries.C e0 + ∑ s : Fin 2, beta s • Stage2.mapV 3 PowerSeries.C (b s)

/-- **Moving Tangent Cubic Theorem (`tanCubic_moving_v3`)** for `V0` and `V3`:
for `R_eff` of degree 7 with basis `e0, b0, b1 ∈ homSpace 3 R_eff` and 3 simple Hensel roots `B3`,
`divHom 3 (fTan3(7m)) = R_eff + 2 • [Q(m)] + ∑ j : Fin 3, [B3 j (m0 j + m * sTilde_j(7m))]`! -/
theorem tanCubic_moving_v3 (Q : Disk11)
    (R_eff : Stage2.Div ℚ_[7]) (hR_deg : Stage2.degDiv R_eff = 7)
    (e0 : Stage2.V 3 ℤ_[7]) (b : Fin 2 → Stage2.V 3 ℤ_[7])
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) e0 ∈ Stage2.homSpace 3 R_eff)
    (hb_R : ∀ s : Fin 2, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (b s) ∈ Stage2.homSpace 3 R_eff)
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (tanEvalMat Q b).det) ≠ 0)
    (B3 : Fin 3 → Disk11) (hB3_inj : Function.Injective B3) (hB3_neQ : ∀ j : Fin 3, B3 j ≠ Q)
    (m0 : Fin 3 → ℤ_[7])
    (hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod
      (Stage2.mapV 3 PowerSeries.constantCoeff (tanMovingF Q e0 b hM_det)) ≠ 0)
    (hB3_van : ∀ j : Fin 3,
      evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (tanMovingF Q e0 b hM_det)) (B3 j)) = 0)
    (hB3_simp : ∀ j : Fin 3,
      PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (tanMovingF Q e0 b hM_det)) (B3 j)))) ≠ 0)
    (hR_disj_Q : ∀ m : ℤ_[7], Stage2.ptPlace (diskParamPt Q m) ∉ R_eff.support)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ R_eff.support)
    (m : ℤ_[7]) :
    ∃ hfTmQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7])
        (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (tanMovingF Q e0 b hM_det)) ≠ 0,
      PowerSeries.coeff 0 (shiftPS m (evalV_PS 3 (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (tanMovingF Q e0 b hM_det)) Q)) = 0 ∧
      PowerSeries.coeff 1 (shiftPS m (evalV_PS 3 (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (tanMovingF Q e0 b hM_det)) Q)) = 0 ∧
      Stage2.divHom 3
        (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7])
          (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (tanMovingF Q e0 b hM_det))) hfTmQ =
        R_eff + (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 +
          ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j)
            (m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m)
              (henselRootPSFromTilde 3 (tanMovingF Q e0 b hM_det) (B3 j) (m0 j) (hB3_van j) (hB3_simp j))))) 1 := by
  let fTan := tanMovingF Q e0 b hM_det
  let sTilde : Fin 3 → PowerSeries ℤ_[7] := fun j =>
    henselRootPSFromTilde 3 fTan (B3 j) (m0 j) (hB3_van j) (hB3_simp j)
  let fTm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fTan
  let fTmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTm
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let rhs : Fin 2 → PowerSeries ℤ_[7] := fun i =>
    match i with | 0 => -evalV_PS 3 e0 Q | 1 => -derivPS (evalV_PS 3 e0 Q)
  let beta := solveMatPS (tanEvalMat Q b) hM_det rhs
  have hmod7 : Stage2.mapV 3 PadicInt.toZMod fTm =
      Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fTan) := by
    ext e; simp [fTm, Stage2.mapV, toZMod_evalPS]
  have hfTmQ : fTmQ ≠ 0 := fun h0 => hq0_mod7 (by
    rw [← hmod7]; ext e; have he := congrFun h0 e
    simp only [fTmQ, Stage2.mapV, Pi.zero_apply] at he ⊢
    change (fTm e : ℚ_[7]) = 0 at he; rw [PadicInt.coe_eq_zero.mp he, map_zero])
  have hfTm_eq : fTm = e0 + ev (beta 0) • b 0 + ev (beta 1) • b 1 := by
    ext e; simp [fTm, fTan, tanMovingF, beta, rhs, Stage2.mapV, ev, Fin.sum_univ_two, evalPS_C]; ring
  have hev_ps : evalV_PS 3 fTm Q =
      evalV_PS 3 e0 Q + PowerSeries.C (ev (beta 0)) * evalV_PS 3 (b 0) Q +
      PowerSeries.C (ev (beta 1)) * evalV_PS 3 (b 1) Q := by
    rw [hfTm_eq]; unfold evalV_PS
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.evalV_add, Stage2.evalV_smul]
  have hsol0 := congrFun (mulVec_solveMatPS (tanEvalMat Q b) hM_det rhs) 0
  have hsol1 := congrFun (mulVec_solveMatPS (tanEvalMat Q b) hM_det rhs) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, tanEvalMat, Matrix.of_apply, rhs] at hsol0 hsol1
  have hevC : ∀ c : ℤ_[7], ev (PowerSeries.C c) = c := fun c => evalPS_C (dvd_mul_right 7 m) c
  have hc0 : PowerSeries.coeff 0 (shiftPS m (evalV_PS 3 fTm Q)) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS, hev_ps]
    change ev _ = 0
    simp only [map_add, map_mul, hevC]
    have h0 := congrArg ev hsol0; simp only [map_add, map_mul, map_neg] at h0
    change ev (evalV_PS 3 (b 0) Q) * ev (beta 0) + ev (evalV_PS 3 (b 1) Q) * ev (beta 1) = -ev (evalV_PS 3 e0 Q) at h0
    rw [add_assoc, mul_comm (ev (beta 0)), mul_comm (ev (beta 1)), h0, add_neg_cancel]
  have hc1 : PowerSeries.coeff 1 (shiftPS m (evalV_PS 3 fTm Q)) = 0 := by
    rw [coeff_one_shiftPS_eq_evalPS_derivPS, hev_ps, derivPS_add, derivPS_add, derivPS_C_mul, derivPS_C_mul]
    change ev _ = 0
    simp only [map_add, map_mul, hevC]
    have h1 := congrArg ev hsol1; simp only [map_add, map_mul, map_neg] at h1
    change ev (derivPS (evalV_PS 3 (b 0) Q)) * ev (beta 0) + ev (derivPS (evalV_PS 3 (b 1) Q)) * ev (beta 1) =
      -ev (derivPS (evalV_PS 3 e0 Q)) at h1
    rw [add_assoc, mul_comm (ev (beta 0)), mul_comm (ev (beta 1)), h1, add_neg_cancel]
  refine ⟨hfTmQ, hc0, hc1, ?_⟩
  have hR_le : R_eff ≤ Stage2.divHom 3 fTmQ hfTmQ := by
    have hmem : fTmQ ∈ Stage2.homSpace 3 R_eff := by
      change Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTm ∈ Stage2.homSpace 3 R_eff
      rw [hfTm_eq, Stage2.mapV_add, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ he0_R (Submodule.smul_mem _ _ (hb_R 0)))
        (Submodule.smul_mem _ _ (hb_R 1))
    exact hmem hfTmQ
  have hQ2_le : (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 ≤ Stage2.divHom 3 fTmQ hfTmQ :=
    pt_smul_le_divHom_of_ps_van 3 2 Q m fTm hfTmQ (fun j hj =>
      match j with | 0 => hc0 | 1 => hc1 | n + 2 => absurd hj (by omega))
  let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * ev (sTilde j)
  have hB_one : ∀ j : Fin 3, Stage2.divHom 3 fTmQ hfTmQ (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) = 1 :=
    fun j => (henselRootPSFrom_spec 3 fTan (B3 j) (m0 j) (hB3_van j) (hB3_simp j) m).2.2 hfTmQ
  let RHS := R_eff + (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 +
    ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) 1
  have hle : RHS ≤ Stage2.divHom 3 fTmQ hfTmQ := by
    intro pl
    simp only [RHS, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
    by_cases hR : pl ∈ R_eff.support
    · have hneQ : Stage2.ptPlace (diskParamPt Q m) ≠ pl := fun h => hR_disj_Q m (h ▸ hR)
      have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) pl = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ pl from fun h => hR_disj_B j (mB j) (h ▸ hR)]
      rw [Finsupp.single_eq_of_ne hneQ.symm, mul_zero, add_zero, hB0, add_zero]; exact hR_le pl
    · rw [Finsupp.notMem_support_iff.mp hR, zero_add]
      by_cases hq : Stage2.ptPlace (diskParamPt Q m) = pl
      · rw [← hq]
        have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ)
            (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [show Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ Stage2.ptPlace (diskParamPt Q m) from
            fun h => hB3_neQ j (ptPlace_diskParamPt_inj h).1]
        rw [hB0, add_zero, Finsupp.single_eq_same, mul_one]
        have h2 := hQ2_le (Stage2.ptPlace (diskParamPt Q m))
        simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h2
        exact h2
      · rw [Finsupp.single_eq_of_ne (Ne.symm hq), mul_zero, zero_add]
        by_cases hB : ∃ j : Fin 3, Stage2.ptPlace (diskParamPt (B3 j) (mB j)) = pl
        · rcases hB with ⟨j, hj⟩; rw [← hj]
          rw [Finset.sum_eq_single j]
          · simp [hB_one j]
          · intro k _ hkj; simp [show Stage2.ptPlace (diskParamPt (B3 k) (mB k)) ≠ Stage2.ptPlace (diskParamPt (B3 j) (mB j)) from
              fun h => hkj (hB3_inj (ptPlace_diskParamPt_inj h).1)]
          · intro hn; exact absurd (Finset.mem_univ j) hn
        · push Not at hB
          rw [Finset.sum_eq_zero fun j _ => by simp [hB j]]
          exact Stage2.divHom_nonneg 3 fTmQ hfTmQ pl
  have hdeg : Stage2.degDiv RHS = Stage2.degDiv (Stage2.divHom 3 fTmQ hfTmQ) := by
    rw [Stage2.degDiv_divHom]
    simp only [RHS, map_add, map_zsmul, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
      zsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR_deg]; norm_num
  exact (Stage2.eq_of_le_of_degDiv_eq hle hdeg).symm

/-- **XY-Chart Tangent-Cubic `L1^2` `normRes` Identity** (`V0, V3`):
`normRes (Q(m)) (L_tan * L1^2 / fTan3) = qcHessPrim(Q(m)) * L1(Q(m))^2 / (qfDz(Q(m))^2 * coeff2(fTan3))`! -/
theorem normRes_tanLine_L1Sq_div_tanCubic_XY (Q : Disk11) (hXY : (diskSpec Q).chart = .chartXParamY) (m : ℤ_[7])
    (fTan3 : Stage2.V 3 ℤ_[7])
    (hLtan : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0)
    (hf3 : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3 ≠ 0)
    (hf0 : PowerSeries.coeff 0 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf1 : PowerSeries.coeff 1 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf2_ne : ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hDz_ne : (qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hHess_ne : (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hL1_ne : (((diskParam Q m).1 + (diskParam Q m).2.1 + (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0) :
    let p := diskParam Q m
    let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2)
    let L1SqQ := Stage2.mulV 1 1 (L1_V1_b ℚ_[7]) (L1_V1_b ℚ_[7])
    let fQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3
    let u := Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 LtanQ L1SqQ)
        (Stage2.mulV_ne_zero hLtan (Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne)) /
      Stage2.toFuncFieldUnit 3 fQ hf3
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val =
      ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) *
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
      (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 *
       ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7])) := by
  intro p LtanQ L1SqQ fQ u
  have hX2 : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0) ≠ 0 := fun h0 => by
    have h := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 2 + 0 + 0 = 2) 1 0 0 (by unfold qfPoly; ring)
    rw [← Stage2.mapV_monToV 2 2 0 0 (algebraMap ℤ_[7] ℚ_[7]), h0, Stage2.evalV_zero] at h; norm_num at h
  have hbase := normRes_tanLine_div_tanCubic_XY Q hXY m fTan3 hLtan hf3 hX2 hf0 hf1 hf2_ne hDz_ne hHess_ne
  let u1 := Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 LtanQ (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)))
      (Stage2.mulV_ne_zero hLtan hX2) / Stage2.toFuncFieldUnit 3 fQ hf3
  let u2 := Stage2.toFuncFieldUnit 2 L1SqQ (Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne) /
      Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)) hX2
  have hu_eq : u = u1 * u2 := by
    apply Units.ext
    simp only [u, u1, u2, Stage2.toFuncFieldUnit, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    have hx_ne : Stage2.toFuncField 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)) ≠ 0 :=
      (Stage2.toFuncFieldUnit 2 _ hX2).ne_zero
    have hm1 : Stage2.toFuncField 3 (Stage2.mulV 1 2 LtanQ L1SqQ) = Stage2.toFuncField 1 LtanQ * Stage2.toFuncField 2 L1SqQ :=
      Stage2.toFuncField_mulV 1 2 LtanQ L1SqQ
    have hm2 : Stage2.toFuncField 3 (Stage2.mulV 1 2 LtanQ (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0))) =
        Stage2.toFuncField 1 LtanQ * Stage2.toFuncField 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)) :=
      Stage2.toFuncField_mulV 1 2 LtanQ _
    rw [hm1, hm2]; field_simp [hx_ne]
  have hp1 : (p.1 : ℚ_[7]) = 1 := by
    have h1 : (diskSpec Q).xPS = 1 := by simp [DiskSpec.xPS, DiskSpec.coordsFromW, hXY]
    change (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS : ℚ_[7]) = 1
    rw [h1, map_one, PadicInt.coe_one]
  have hev_L1Sq : Stage2.evalV 2 L1SqQ (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
    dsimp only [L1SqQ]
    rw [Stage2.evalV_mulV 1 1 _ _ _ _ _ (diskParam_coe_qfPoly Q m), L1_V1_b,
      Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q m)]
    push_cast; ring
  have hev_X2 : Stage2.evalV 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0))
      (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) = 1 := by
    rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskParam_coe_qfPoly Q m), hp1]; ring
  have hu2_ord : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u2 = 0 := by
    have hL1Sq_ne : L1SqQ ≠ 0 := Stage2.mulV_ne_zero L1_V1_Q7_ne L1_V1_Q7_ne
    have hdiv := Stage2.divHomRatio_val 2 L1SqQ _ hL1Sq_ne hX2
    have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (diskParamPt Q m))
    change Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u2 = _ at hpl
    have h0L : Stage2.divHom 2 L1SqQ hL1Sq_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 2 L1SqQ hL1Sq_ne _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr (hev_L1Sq.symm ▸ pow_ne_zero 2 hL1_ne)))
        (Stage2.divHom_nonneg 2 L1SqQ hL1Sq_ne _)
    have h0X : Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)) hX2
        (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 2 _ hX2 _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr (hev_X2.symm ▸ one_ne_zero)))
        (Stage2.divHom_nonneg 2 _ hX2 _)
    rw [hpl, Finsupp.sub_apply, h0L, h0X, sub_self]
  have hu2_nr : Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u2.val =
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
    have hnr := Stage2.normRes_ptPlace_divHomRatio L1SqQ
      (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0))
      (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m) (hev_X2.symm ▸ one_ne_zero)
    change Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u2.val = _ at hnr
    rw [hnr, hev_L1Sq, hev_X2, div_one]
  refine ⟨by rw [hu_eq, Stage2.ordAt_mul, hbase.1, hu2_ord, add_zero], ?_⟩
  rw [hu_eq, Units.val_mul, Stage2.normRes_mul _ (le_of_eq hbase.1.symm) (le_of_eq hu2_ord.symm), hbase.2, hu2_nr]; ring

/-! ### Exact Truncated Rational Power Series `TruncSerQ N` (for Exact `c 0 = 0` on `P0..P6`) -/

/-- Truncated formal power series modulo `T^N` over `ℚ` (for exact leading rational coeff extraction on `P0..P6`). -/
structure TruncSerQ (N : ℕ) where
  coeff : Fin N → ℚ
  deriving DecidableEq

theorem TruncSerQ.ext {N : ℕ} {x y : TruncSerQ N} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

namespace TruncSerQ

def zero (N : ℕ) : TruncSerQ N := ⟨fun _ => 0⟩
def ofConst (N : ℕ) (c : ℚ) : TruncSerQ N := ⟨fun i => if i.1 = 0 then c else 0⟩
def lin (N : ℕ) (a : ℚ) : TruncSerQ N := ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then 1 else 0⟩
def sum {N : ℕ} (a b : TruncSerQ N) : TruncSerQ N := ⟨fun i => a.coeff i + b.coeff i⟩
def neg {N : ℕ} (a : TruncSerQ N) : TruncSerQ N := ⟨fun i => -a.coeff i⟩
def prod {N : ℕ} (a b : TruncSerQ N) : TruncSerQ N :=
  ⟨fun i => ∑ j : Fin (i.1 + 1), a.coeff ⟨j.1, by omega⟩ * b.coeff ⟨i.1 - j.1, by omega⟩⟩

instance (N : ℕ) : Zero (TruncSerQ N) := ⟨zero N⟩
instance (N : ℕ) : One (TruncSerQ N) := ⟨ofConst N 1⟩
instance (N : ℕ) : Add (TruncSerQ N) := ⟨sum⟩
instance (N : ℕ) : Neg (TruncSerQ N) := ⟨neg⟩
instance (N : ℕ) : Sub (TruncSerQ N) := ⟨fun a b => sum a (neg b)⟩
instance (N : ℕ) : Mul (TruncSerQ N) := ⟨prod⟩

private def toPS {N : ℕ} (a : TruncSerQ N) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if hk : k < N then a.coeff ⟨k, hk⟩ else 0

private lemma coeff_mul_toPS_eq {N : ℕ} (f g : PowerSeries ℚ) (a b : TruncSerQ N)
    (hf : ∀ i : Fin N, PowerSeries.coeff i.1 f = a.coeff i)
    (hg : ∀ i : Fin N, PowerSeries.coeff i.1 g = b.coeff i) (i : Fin N) :
    PowerSeries.coeff i.1 (f * g) = (a * b).coeff i := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by
    rw [hf ⟨j.1, by omega⟩, hg ⟨i.1 - j.1, by omega⟩]

instance (N : ℕ) : CommRing (TruncSerQ N) := {
  zero_add := fun a => by apply TruncSerQ.ext; funext i; exact zero_add _, add_assoc := fun a b c => by apply TruncSerQ.ext; funext i; exact add_assoc _ _ _, add_zero := fun a => by apply TruncSerQ.ext; funext i; exact add_zero _,
  nsmul := nsmulRec,
  zsmul := zsmulRec,
  neg_add_cancel := fun a => by apply TruncSerQ.ext; funext i; exact neg_add_cancel _, add_comm := fun a b => by apply TruncSerQ.ext; funext i; exact add_comm _ _,
  mul_assoc := fun a b c => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a * toPS b) (toPS c) (a * b) c
          (fun j => coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]) j)
          (fun k => by simp [toPS, k.2]),
      mul_assoc,
      coeff_mul_toPS_eq (toPS a) (toPS b * toPS c) a (b * c) (fun k => by simp [toPS, k.2])
          (fun j => coeff_mul_toPS_eq (toPS b) (toPS c) b c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]) j)],
  one_mul := fun a => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq 1 (toPS a) 1 a (fun k => by simp [PowerSeries.coeff_one]; rfl) (fun k => by simp [toPS, k.2]), one_mul]
    simp [toPS, i.2],
  mul_one := fun a => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) 1 a 1 (fun k => by simp [toPS, k.2]) (fun k => by simp [PowerSeries.coeff_one]; rfl), mul_one]
    simp [toPS, i.2],
  left_distrib := fun a b c => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) (toPS b + toPS c) a (b + c) (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]; rfl),
      mul_add, map_add,
      coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      coeff_mul_toPS_eq (toPS a) (toPS c) a c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])]; rfl,
  right_distrib := fun a b c => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a + toPS b) (toPS c) (a + b) c (fun k => by simp [toPS, k.2]; rfl) (fun k => by simp [toPS, k.2]), add_mul, map_add,
      coeff_mul_toPS_eq (toPS a) (toPS c) a c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      coeff_mul_toPS_eq (toPS b) (toPS c) b c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])]; rfl,
  zero_mul := fun a => by apply TruncSerQ.ext; funext i; change ∑ j : Fin (i.1 + 1), 0 * _ = 0; simp,
  mul_zero := fun a => by apply TruncSerQ.ext; funext i; change ∑ j : Fin (i.1 + 1), _ * 0 = 0; simp,
  mul_comm := fun a b => by
    apply TruncSerQ.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      mul_comm,
      coeff_mul_toPS_eq (toPS b) (toPS a) b a (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])] }

end TruncSerQ

/-- Truncated formal power series modulo `T^N` over `ℚ_[7]` with Cauchy product. -/
structure TruncSerQ7 (N : ℕ) where
  coeff : Fin N → ℚ_[7]

theorem TruncSerQ7.ext {N : ℕ} {x y : TruncSerQ7 N} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

namespace TruncSerQ7

noncomputable section

def ofConst (N : ℕ) (c : ℚ_[7]) : TruncSerQ7 N := ⟨fun i => if i.1 = 0 then c else 0⟩
def lin (N : ℕ) (a : ℚ_[7]) : TruncSerQ7 N := ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then 1 else 0⟩
def prod {N : ℕ} (a b : TruncSerQ7 N) : TruncSerQ7 N :=
  ⟨fun i => ∑ j : Fin (i.1 + 1), a.coeff ⟨j.1, by omega⟩ * b.coeff ⟨i.1 - j.1, by omega⟩⟩

instance (N : ℕ) : Zero (TruncSerQ7 N) := ⟨⟨fun _ => 0⟩⟩
instance (N : ℕ) : One (TruncSerQ7 N) := ⟨ofConst N 1⟩
instance (N : ℕ) : Add (TruncSerQ7 N) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩
instance (N : ℕ) : Neg (TruncSerQ7 N) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance (N : ℕ) : Sub (TruncSerQ7 N) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩
instance (N : ℕ) : Mul (TruncSerQ7 N) := ⟨prod⟩

private def toPS {N : ℕ} (a : TruncSerQ7 N) : PowerSeries ℚ_[7] :=
  PowerSeries.mk fun k => if hk : k < N then a.coeff ⟨k, hk⟩ else 0

private lemma coeff_mul_toPS_eq {N : ℕ} (f g : PowerSeries ℚ_[7]) (a b : TruncSerQ7 N)
    (hf : ∀ i : Fin N, PowerSeries.coeff i.1 f = a.coeff i)
    (hg : ∀ i : Fin N, PowerSeries.coeff i.1 g = b.coeff i) (i : Fin N) :
    PowerSeries.coeff i.1 (f * g) = (a * b).coeff i := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by
    rw [hf ⟨j.1, by omega⟩, hg ⟨i.1 - j.1, by omega⟩]

instance (N : ℕ) : CommRing (TruncSerQ7 N) := {
  zero_add := fun a => by apply TruncSerQ7.ext; funext i; exact zero_add _, add_assoc := fun a b c => by apply TruncSerQ7.ext; funext i; exact add_assoc _ _ _, add_zero := fun a => by apply TruncSerQ7.ext; funext i; exact add_zero _,
  nsmul := nsmulRec,
  zsmul := zsmulRec,
  neg_add_cancel := fun a => by apply TruncSerQ7.ext; funext i; exact neg_add_cancel _, add_comm := fun a b => by apply TruncSerQ7.ext; funext i; exact add_comm _ _,
  sub_eq_add_neg := fun a b => by apply TruncSerQ7.ext; funext i; exact sub_eq_add_neg _ _,
  mul_assoc := fun a b c => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a * toPS b) (toPS c) (a * b) c
          (fun j => coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]) j)
          (fun k => by simp [toPS, k.2]),
      mul_assoc,
      coeff_mul_toPS_eq (toPS a) (toPS b * toPS c) a (b * c) (fun k => by simp [toPS, k.2])
          (fun j => coeff_mul_toPS_eq (toPS b) (toPS c) b c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]) j)],
  one_mul := fun a => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq 1 (toPS a) 1 a (fun k => by simp [PowerSeries.coeff_one]; rfl) (fun k => by simp [toPS, k.2]), one_mul]
    simp [toPS, i.2],
  mul_one := fun a => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) 1 a 1 (fun k => by simp [toPS, k.2]) (fun k => by simp [PowerSeries.coeff_one]; rfl), mul_one]
    simp [toPS, i.2],
  left_distrib := fun a b c => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) (toPS b + toPS c) a (b + c) (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]; rfl),
      mul_add, map_add,
      coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      coeff_mul_toPS_eq (toPS a) (toPS c) a c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])]; rfl,
  right_distrib := fun a b c => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a + toPS b) (toPS c) (a + b) c (fun k => by simp [toPS, k.2]; rfl) (fun k => by simp [toPS, k.2]), add_mul, map_add,
      coeff_mul_toPS_eq (toPS a) (toPS c) a c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      coeff_mul_toPS_eq (toPS b) (toPS c) b c (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])]; rfl,
  zero_mul := fun a => by apply TruncSerQ7.ext; funext i; change ∑ j : Fin (i.1 + 1), 0 * _ = 0; simp,
  mul_zero := fun a => by apply TruncSerQ7.ext; funext i; change ∑ j : Fin (i.1 + 1), _ * 0 = 0; simp,
  mul_comm := fun a b => by
    apply TruncSerQ7.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a) (toPS b) a b (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2]),
      mul_comm,
      coeff_mul_toPS_eq (toPS b) (toPS a) b a (fun k => by simp [toPS, k.2]) (fun k => by simp [toPS, k.2])] }

end

end TruncSerQ7

noncomputable def toTruncSerQ7Hom (N : ℕ) : PowerSeries ℤ_[7] →+* TruncSerQ7 N where
  toFun f := ⟨fun i => algebraMap ℤ_[7] ℚ_[7] (PowerSeries.coeff i.1 f)⟩
  map_one' := by
    apply TruncSerQ7.ext; funext i; change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.coeff i.1 (1 : PowerSeries ℤ_[7])) = (TruncSerQ7.ofConst N 1).coeff i
    by_cases h : i.1 = 0 <;> simp [h, PowerSeries.coeff_one, TruncSerQ7.ofConst]
  map_mul' f g := by
    apply TruncSerQ7.ext; funext i; change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.coeff i.1 (f * g)) = _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
      ← Fin.sum_univ_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
  map_zero' := by apply TruncSerQ7.ext; funext i; simp; rfl
  map_add' f g := by apply TruncSerQ7.ext; funext i; simp; rfl

noncomputable def truncSerQToQ7 (N : ℕ) : TruncSerQ N →+* TruncSerQ7 N where
  toFun a := ⟨fun i => (a.coeff i : ℚ_[7])⟩
  map_one' := by
    apply TruncSerQ7.ext; funext i; change ((TruncSerQ.ofConst N 1).coeff i : ℚ_[7]) = (TruncSerQ7.ofConst N 1).coeff i
    by_cases h : i.1 = 0 <;> simp [h, TruncSerQ.ofConst, TruncSerQ7.ofConst]
  map_mul' a b := by apply TruncSerQ7.ext; funext i; change ((∑ j : Fin (i.1 + 1), _ : ℚ) : ℚ_[7]) = _; simp; rfl
  map_zero' := by apply TruncSerQ7.ext; funext i; simp; rfl
  map_add' a b := by apply TruncSerQ7.ext; funext i; simp; rfl

/-- Exact uniqueness of rational Taylor expansion of `S.implicitPS` in `TruncSerQ N`! -/
theorem toTruncSerQ7_implicitPS_eq {N : ℕ} (hN : 0 < N) (S : DiskSpec) (wQ : TruncSerQ N)
    (hc0 : (wQ.coeff ⟨0, hN⟩ : ℚ_[7]) = (S.w0 : ℚ_[7]))
    (hQQ :
      match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ.lin N (S.y0.toZMod.val : ℚ)) wQ = 0
      | .chartXParamZ => qfPoly 1 wQ (TruncSerQ.lin N (S.z0.toZMod.val : ℚ)) = 0
      | .chartYParamZ => qfPoly wQ 1 (TruncSerQ.lin N (S.z0.toZMod.val : ℚ)) = 0)
    (hparam :
      match S.chart with
      | .chartXParamY => ((S.y0.toZMod.val : ℚ) : ℚ_[7]) = (S.y0 : ℚ_[7])
      | .chartXParamZ => ((S.z0.toZMod.val : ℚ) : ℚ_[7]) = (S.z0 : ℚ_[7])
      | .chartYParamZ => ((S.z0.toZMod.val : ℚ) : ℚ_[7]) = (S.z0 : ℚ_[7])) :
    toTruncSerQ7Hom N S.implicitPS = truncSerQToQ7 N wQ := by
  -- Use exact `PowerSeries ℚ_[7]` induction on `k < N` via `coeff_qfPoly_sub_X/Y/Z`!
  set a := toTruncSerQ7Hom N S.implicitPS
  set b := truncSerQToQ7 N wQ
  have hQa : match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ7.lin N (S.y0 : ℚ_[7])) a = 0
      | .chartXParamZ => qfPoly 1 a (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0
      | .chartYParamZ => qfPoly a 1 (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0 := by
    have h0 := congrArg (toTruncSerQ7Hom N) S.qfPoly_PS
    rw [Stage2.map_qfPoly, map_zero] at h0
    have hlin : ∀ c : ℤ_[7], toTruncSerQ7Hom N (PowerSeries.C c + PowerSeries.X) = TruncSerQ7.lin N (c : ℚ_[7]) := fun c => by
      apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
      rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
      by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1, TruncSerQ7.lin]
    cases hc : S.chart <;>
      simpa only [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc, map_one, hlin, a] using h0
  have hQb : match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ7.lin N (S.y0 : ℚ_[7])) b = 0
      | .chartXParamZ => qfPoly 1 b (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0
      | .chartYParamZ => qfPoly b 1 (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0 := by
    have hlinQ : ∀ r : ℚ, truncSerQToQ7 N (TruncSerQ.lin N r) = TruncSerQ7.lin N (r : ℚ_[7]) := fun r => by
      apply TruncSerQ7.ext; funext i; change ((if i.1 = 0 then r else if i.1 = 1 then 1 else 0 : ℚ) : ℚ_[7]) = _
      by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1, TruncSerQ7.lin]
    cases hc : S.chart <;> simp only [hc] at hQQ hparam ⊢
    · have h := congrArg (truncSerQToQ7 N) hQQ; rw [Stage2.map_qfPoly, map_zero, map_one, hlinQ, hparam] at h; exact h
    · have h := congrArg (truncSerQToQ7 N) hQQ; rw [Stage2.map_qfPoly, map_zero, map_one, hlinQ, hparam] at h; exact h
    · have h := congrArg (truncSerQToQ7 N) hQQ; rw [Stage2.map_qfPoly, map_zero, map_one, hlinQ, hparam] at h; exact h
  have hdQ_ne : ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
    have h1 := congrArg (algebraMap ℤ_[7] ℚ_[7]) S.dQImp_mul_invDQ0
    rw [map_mul, map_one] at h1; change ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) * _ = 1 at h1
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let lift (u : TruncSerQ7 N) : PowerSeries ℚ_[7] := PowerSeries.mk fun k => if hk : k < N then u.coeff ⟨k, hk⟩ else 0
  have hlift : ∀ (u : TruncSerQ7 N) (i : Fin N), PowerSeries.coeff i.1 (lift u) = u.coeff i := fun u i => by simp [lift, i.2]
  have hqf_lift : ∀ (u1 u2 u3 : TruncSerQ7 N) (i : Fin N),
      PowerSeries.coeff i.1 (qfPoly (lift u1) (lift u2) (lift u3)) = (qfPoly u1 u2 u3).coeff i := by
    intro u1 u2 u3 i
    let proj : PowerSeries ℚ_[7] →+* TruncSerQ7 N :=
      { toFun := fun f => ⟨fun j => PowerSeries.coeff j.1 f⟩
        map_one' := by
          apply TruncSerQ7.ext; funext j; change PowerSeries.coeff j.1 (1 : PowerSeries ℚ_[7]) = (TruncSerQ7.ofConst N 1).coeff j
          by_cases h0 : j.1 = 0 <;> simp [h0, PowerSeries.coeff_one, TruncSerQ7.ofConst]
        map_mul' := fun f g => by
          apply TruncSerQ7.ext; funext j; change PowerSeries.coeff j.1 (f * g) = _
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
            ← Fin.sum_univ_eq_sum_range]; rfl
        map_zero' := by apply TruncSerQ7.ext; funext j; simp; rfl
        map_add' := fun f g => by apply TruncSerQ7.ext; funext j; simp; rfl }
    have hpl : ∀ u : TruncSerQ7 N, proj (lift u) = u := fun u => by apply TruncSerQ7.ext; funext j; exact hlift u j
    have h := congrArg (fun x => x.coeff i) (Stage2.map_qfPoly proj (lift u1) (lift u2) (lift u3))
    rwa [hpl, hpl, hpl] at h
  have ha0 : a.coeff ⟨0, hN⟩ = b.coeff ⟨0, hN⟩ := by
    change ((PowerSeries.coeff 0 S.implicitPS : ℤ_[7]) : ℚ_[7]) = (wQ.coeff ⟨0, hN⟩ : ℚ_[7])
    rw [hc0, DiskSpec.implicitPS, PowerSeries.coeff_mk, DiskSpec.implicitCoeff_zero]
  have hall : ∀ k : ℕ, (hk : k < N) → a.coeff ⟨k, hk⟩ = b.coeff ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; cases k with
      | zero => exact ha0
      | succ m =>
        have hagree : ∀ j < m + 1, PowerSeries.coeff j (lift a) = PowerSeries.coeff j (lift b) := fun j hj => by
          rw [hlift a ⟨j, by omega⟩, hlift b ⟨j, by omega⟩]; exact ih j hj (by omega)
        have hhc := S.hChart
        cases hc : S.chart
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_Z (X := lift 1) (Y := lift (TruncSerQ7.lin N (S.y0 : ℚ_[7])))
            (Z1 := lift a) (Z2 := lift b) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.x0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hy0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.y0 : ℚ_[7]))) = (S.y0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          have hz0 : PowerSeries.coeff 0 (lift a) = (S.z0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdz : qfDz (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDz]; norm_cast
          rw [hdz] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_Y (X := lift 1) (Y1 := lift a) (Y2 := lift b)
            (Z := lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.x0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hy0 : PowerSeries.coeff 0 (lift a) = (S.y0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          have hz0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) = (S.z0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdy : qfDy (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDy]; norm_cast
          rw [hdy] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_X (X1 := lift a) (X2 := lift b) (Y := lift 1)
            (Z := lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift a) = (S.x0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          have hy0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.y0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hz0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) = (S.z0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdx : qfDx (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDx]; norm_cast
          rw [hdx] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
  apply TruncSerQ7.ext; funext i; exact hall i.1 i.2

/-! ### Zero-Coupling `IsChowWDiv` Predicate, `chow_le_divHom_v3`, and `chow_direct_split_3` -/

/-- Zero-coupling Chow-form specification for an effective divisor `E` of degree `d` over `ℚ_[7]`
disjoint from `L1 = X + Y + Z`. -/
structure IsChowWDiv (d : ℕ) (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7])
    (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]) : Prop where
  nonneg : 0 ≤ E
  deg : Stage2.degDiv E = d
  disjL1 : Disjoint (Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne).support E.support
  den_ne : denW ≠ 0
  eval_eq : ∀ (a b c : ℚ_[7]) (hL : Stage2.linFormV1 a (a + b) (a + c) ≠ 0),
    Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a (a + b) (a + c)) hL).support E.support →
    Stage2.evalDiv
      (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + b) (a + c)) hL /
       Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) E =
      chowW a b c / denW

private lemma nonneg_of_mapDiv_nonneg {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {D : Stage2.Div F} (h : 0 ≤ Stage2.mapDiv φ D) : 0 ≤ D := by
  have hdisj : Disjoint (Stage2.divPosPart D).support (Stage2.divNegPart D).support := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finsupp.mem_support_iff, Stage2.divPosPart, Stage2.divNegPart, Finsupp.mapRange_apply] at h1 h2
    omega
  have hdisjL := disjoint_mapDiv φ hdisj
  have hle : Stage2.mapDiv φ (Stage2.divNegPart D) ≤ Stage2.mapDiv φ (Stage2.divPosPart D) := by
    have hsub : Stage2.mapDiv φ D = Stage2.mapDiv φ (Stage2.divPosPart D) - Stage2.mapDiv φ (Stage2.divNegPart D) := by
      conv_lhs => rw [← Stage2.divPosPart_sub_divNegPart D, map_sub]
    rw [hsub] at h; exact sub_nonneg.mp h
  have hN0 : Stage2.mapDiv φ (Stage2.divNegPart D) = 0 := by
    ext v; by_cases hv : v ∈ (Stage2.mapDiv φ (Stage2.divNegPart D)).support
    · have hp0 : Stage2.mapDiv φ (Stage2.divPosPart D) v = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL hv)
      have h1 := hle v; have h2 := mapDiv_nonneg φ (Stage2.divNegPart_nonneg D) v
      rw [hp0] at h1; exact le_antisymm h1 h2
    · exact Finsupp.notMem_support_iff.mp hv
  have hdeg : Stage2.degDiv (Stage2.divNegPart D) = 0 := by rw [← Stage2.degDiv_mapDiv φ, hN0, map_zero]
  have hN : Stage2.divNegPart D = 0 :=
    (Stage2.eq_of_le_of_degDiv_eq (Stage2.divNegPart_nonneg D) (by rw [map_zero, hdeg])).symm
  rw [← Stage2.divPosPart_sub_divNegPart D, hN, sub_zero]; exact Stage2.divPosPart_nonneg D

private lemma eval_finset_sum_p {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma eval_finset_prod_p {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

private lemma poly_eq_of_infinite_eval {K : Type*} [Field K] {p q : Polynomial K}
    (S : Set K) (hS : S.Infinite) (heq : ∀ t ∈ S, p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : S ⊆ (p - q).roots.toFinset := fun t ht => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
      Polynomial.eval_sub, heq t ht, sub_self]
  exact hS ((p - q).roots.toFinset.finite_toSet.subset hsub)

private lemma deriv_prod_linear_C {K : Type*} [CommRing K] {d : ℕ}
    (u v : Fin d → K) (S : Finset (Fin d)) :
    Polynomial.derivative (∏ i ∈ S,
      (Polynomial.C (-Polynomial.X + Polynomial.C (u i)) + Polynomial.C (Polynomial.C (v i)) * Polynomial.X)) =
    ∑ i ∈ S, Polynomial.C (Polynomial.C (v i)) *
      ∏ j ∈ S.erase i, (Polynomial.C (-Polynomial.X + Polynomial.C (u j)) + Polynomial.C (Polynomial.C (v j)) * Polynomial.X) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul, ih, Finset.mul_sum, Finset.erase_insert ha]
    have hda : Polynomial.derivative (Polynomial.C (-Polynomial.X + Polynomial.C (u a)) + Polynomial.C (Polynomial.C (v a)) * Polynomial.X) =
        Polynomial.C (Polynomial.C (v a)) := by
      simp [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X]
    rw [hda]; congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    exact mul_left_comm _ _ _

private lemma chow_poly_eval_deriv {K : Type*} [Field K] {d : ℕ}
    (φ : ℚ_[7] →+* K) (denW : ℚ_[7]) (lam : ℤ)
    (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
    (chowP : Polynomial (Polynomial ℚ_[7]))
    (Pw Qv : Fin d → ℚ_[7]) (u v : Fin d → K)
    (hchow_ev : ∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t)
    (hPw_eq : ∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) = evalMonic Pw t)
    (hQv_eq : ∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
      ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW = evalQuot Qv t)
    (hpoly_c : ∀ c : ℚ_[7],
      (∏ i : Fin d, (-Polynomial.X + Polynomial.C (u i + φ c * v i))) =
        Polynomial.C (φ denW)⁻¹ * ((chowP.eval (Polynomial.C c)).map φ)) :
    (∀ t : K, ((-1 : K) ^ d) * ∏ i : Fin d, (-t + u i + (lam : K) * v i) = evalMonic (φ ∘ Pw) t) ∧
    (∀ t : K, ((-1 : K) ^ (d - 1)) *
      ∑ i : Fin d, v i * ∏ j ∈ Finset.univ.erase i, (-t + u j + (lam : K) * v j) = evalQuot (φ ∘ Qv) t) := by
  let P_uv : Polynomial (Polynomial K) :=
    ∏ i : Fin d, (Polynomial.C (-Polynomial.X + Polynomial.C (u i)) + Polynomial.C (Polynomial.C (v i)) * Polynomial.X)
  let Q_chow : Polynomial (Polynomial K) :=
    Polynomial.C (Polynomial.C (φ denW)⁻¹) * chowP.map (Polynomial.mapRingHom φ)
  have hPQ_eq : P_uv = Q_chow := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    change P_uv.coeff n = Q_chow.coeff n
    refine poly_eq_of_infinite_eval (φ '' Set.univ) (Set.Infinite.image (fun _ _ _ _ h => φ.injective h) Set.infinite_univ) ?_
    rintro _ ⟨t, -, rfl⟩
    let evT : Polynomial K →+* K := Polynomial.evalRingHom (φ t)
    have h1 : P_uv.map evT = Q_chow.map evT := by
      refine poly_eq_of_infinite_eval (φ '' Set.univ) (Set.Infinite.image (fun _ _ _ _ h => φ.injective h) Set.infinite_univ) ?_
      rintro _ ⟨c, -, rfl⟩
      have hc := congrArg (Polynomial.eval (φ t)) (hpoly_c c)
      rw [eval_finset_prod_p] at hc
      simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul] at hc
      have hL : (P_uv.map evT).eval (φ c) = ∏ i : Fin d, (-(φ t) + (u i + φ c * v i)) := by
        dsimp only [P_uv]; rw [Polynomial.map_prod, eval_finset_prod_p]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [evT]; ring
      have hR : (Q_chow.map evT).eval (φ c) = (φ denW)⁻¹ * ((chowP.eval (Polynomial.C c)).map φ).eval (φ t) := by
        dsimp only [Q_chow]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.map_map, Polynomial.eval_map]
        have hcomp2 : ∀ q : Polynomial (Polynomial ℚ_[7]),
            q.eval₂ (evT.comp (Polynomial.mapRingHom φ)) (φ c) = ((q.eval (Polynomial.C c)).map φ).eval (φ t) := fun q => by
          induction q using Polynomial.induction_on' with
          | add p1 p2 ih1 ih2 => simp [Polynomial.eval₂_add, Polynomial.eval_add, Polynomial.map_add, ih1, ih2]
          | monomial k a =>
            simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, RingHom.comp_apply,
              Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, evT, Polynomial.eval_C,
              Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_map_apply]
        rw [hcomp2 chowP]; simp [evT]
      rw [hL, hR, hc]
    have hcn := congrArg (fun p => p.coeff n) h1
    simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evT] using hcn
  have hmap_eval : ∀ q : Polynomial (Polynomial ℚ_[7]),
      (q.map (Polynomial.mapRingHom φ)).eval (Polynomial.C (lam : K)) =
      (q.eval (Polynomial.C (lam : ℚ_[7]))).map φ := fun q => by
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.map_add, ih1, ih2]
    | monomial k a =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_intCast φ lam, Polynomial.coe_mapRingHom]
  constructor
  · intro t
    have h0 := congrArg (fun P => (P.eval (Polynomial.C (lam : K))).eval t) hPQ_eq
    have hP0 : (P_uv.eval (Polynomial.C (lam : K))).eval t = ∏ i : Fin d, (-t + u i + (lam : K) * v i) := by
      dsimp only [P_uv]; rw [eval_finset_prod_p, eval_finset_prod_p]
      refine Finset.prod_congr rfl fun i _ => ?_; simp; ring
    have hQ0 : ((-1 : K) ^ d) * (Q_chow.eval (Polynomial.C (lam : K))).eval t = evalMonic (φ ∘ Pw) t := by
      have hpoly : Polynomial.C ((-1 : K) ^ d) * (Q_chow.eval (Polynomial.C (lam : K))) =
          Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1 := by
        refine poly_eq_of_infinite_eval (φ '' Set.univ) (Set.Infinite.image (fun _ _ _ _ h => φ.injective h) Set.infinite_univ) ?_
        rintro _ ⟨s, -, rfl⟩
        have h1 := congrArg φ (hPw_eq s)
        rw [map_mul, map_pow, map_neg, map_one, map_div₀, hchow_ev s (lam : ℚ_[7])] at h1
        have hevM : φ (evalMonic Pw s) = (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (φ (Pw i)) * Polynomial.X ^ i.1).eval (φ s) := by
          rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_p]
          simp [evalMonic, map_add, map_pow, map_sum, map_mul]
        rw [hevM] at h1; rw [← h1]
        dsimp only [Q_chow]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
          hmap_eval chowP, Polynomial.eval_map_apply, div_eq_inv_mul]
      have ht := congrArg (Polynomial.eval t) hpoly
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_p] at ht
      simpa [evalMonic] using ht
    rw [← hP0, h0, hQ0]
  · intro t
    have hderiv := congrArg (fun P => ((Polynomial.derivative P).eval (Polynomial.C (lam : K))).eval t) hPQ_eq
    have hPd : ((Polynomial.derivative P_uv).eval (Polynomial.C (lam : K))).eval t =
        ∑ i : Fin d, v i * ∏ j ∈ Finset.univ.erase i, (-t + u j + (lam : K) * v j) := by
      dsimp only [P_uv]
      rw [deriv_prod_linear_C u v Finset.univ, eval_finset_sum_p, eval_finset_sum_p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_prod_p, eval_finset_prod_p]
      congr 1; refine Finset.prod_congr rfl fun j _ => by simp; ring
    have hQd : ((-1 : K) ^ (d - 1)) * ((Polynomial.derivative Q_chow).eval (Polynomial.C (lam : K))).eval t =
        evalQuot (φ ∘ Qv) t := by
      have hpoly : Polynomial.C ((-1 : K) ^ (d - 1)) * ((Polynomial.derivative Q_chow).eval (Polynomial.C (lam : K))) =
          ∑ i : Fin d, Polynomial.C (φ (Qv i)) * Polynomial.X ^ i.1 := by
        refine poly_eq_of_infinite_eval (φ '' Set.univ) (Set.Infinite.image (fun _ _ _ _ h => φ.injective h) Set.infinite_univ) ?_
        rintro _ ⟨s, -, rfl⟩
        have h1 := congrArg φ (hQv_eq s)
        rw [map_div₀, map_mul, map_pow, map_neg, map_one] at h1
        have hevQ : φ (evalQuot Qv s) = (∑ i : Fin d, Polynomial.C (φ (Qv i)) * Polynomial.X ^ i.1).eval (φ s) := by
          rw [eval_finset_sum_p]; simp [evalQuot, map_sum, map_mul, map_pow]
        rw [hevQ] at h1; rw [← h1]
        dsimp only [Q_chow]
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_map, hmap_eval (Polynomial.derivative chowP),
          Polynomial.eval_map_apply, div_eq_inv_mul]; ring
      have ht := congrArg (Polynomial.eval t) hpoly
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum_p] at ht
      simpa [evalQuot] using ht
    rw [← hPd, hderiv, hQd]

/-- **Bridge from `IsChowWDiv` over `ℚ_[7]` to `chow_div_le_divHom3` over `AlgebraicClosure ℚ_[7]`**:
if `chowW (-t) 1 (lam + ε) / denW` equals the exact monic `Pw` (at `ε = 0`) and linear `ε`-coeff `Qv`
for all `t, ε : ℚ_[7]`, then ANY `f : V 3 ℤ_[7]` vanishing in `ℚ_[7][w]/(Pw)` satisfies `E ≤ divHom 3 f`! -/
theorem chow_le_divHom_v3 {d : ℕ} (hd : 2 ≤ d)
    (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7]) (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
    (hE : IsChowWDiv d E denW chowW)
    (lam : ℤ) (Pw Qv vA : Fin d → ℚ_[7])
    (hchow_poly : ∃ (chowP : Polynomial (Polynomial ℚ_[7])),
      (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) = evalMonic Pw t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
        ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW = evalQuot Qv t))
    (hdisc : (quotMulMat Pw (quotDeriv Pw)).det ≠ 0)
    (hvA : quotMul Pw (quotDeriv Pw) vA = Qv)
    (f : Stage2.V 3 ℚ_[7]) (hf : f ≠ 0)
    (hf_van : evalV3_quot Pw f (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • vA)
      (quotW - (lam : ℚ_[7]) • vA) vA = 0) :
    E ≤ Stage2.divHom 3 f hf := by
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  have hL1_K : Stage2.mapV 1 φ (L1_V1_b ℚ_[7]) = Stage2.linFormV1 (1 : K) 1 1 := by
    ext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
  have hdisjL1_K : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K).support
      (Stage2.mapDiv φ E).support := by
    have h1 := disjoint_mapDiv φ hE.disjL1
    rw [Stage2.mapDiv_divHom φ (L1_V1_b ℚ_[7]) L1_V1_Q7_ne] at h1
    rw [divHom_congr_K hL1_K (mapV_ne_zero_of_inj φ.injective L1_V1_Q7_ne) linFormV1_111_ne_zero_K] at h1
    exact h1
  rcases hchow_poly with ⟨chowP, hchow_ev, hPw_eq, hQv_eq⟩
  have hPw_eval : ∀ (u v : Fin d → K),
      (∀ (a b c : K), (∀ i : Fin d, a + b * u i + c * v i ≠ 0) →
        ∀ (hL : Stage2.linFormV1 a (a + b) (a + c) ≠ 0),
          Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a (a + b) (a + c)) hL).support (Stage2.mapDiv φ E).support →
          Stage2.evalDiv (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + b) (a + c)) hL /
            Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K) (Stage2.mapDiv φ E) =
          ∏ i : Fin d, (a + b * u i + c * v i)) →
      (∀ t : K, ((-1 : K) ^ d) * ∏ i : Fin d, (-t + u i + (lam : K) * v i) = evalMonic (φ ∘ Pw) t) ∧
      (∀ t : K, ((-1 : K) ^ (d - 1)) *
        ∑ i : Fin d, v i * ∏ j ∈ Finset.univ.erase i, (-t + u j + (lam : K) * v j) = evalQuot (φ ∘ Qv) t) := by
    intro u v hev
    -- First show that for all `c : ℚ_[7]` and cofinitely many `t : ℚ_[7]`, `∏ (-t + u i + c * v i) = φ (chowW (-t) 1 c / denW)`!
    have hfin_bad : ∀ c : ℚ_[7], ∃ B : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ B →
        (∀ i : Fin d, -(φ t) + u i + (φ c) * v i ≠ 0) ∧
        ∃ hL : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0,
          Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL).support E.support := by
      intro c
      -- For fixed `c`, `L_t = (-t)*(X+Y+Z) + (Y + c*Z) = (-t)*L1 + (Y + c*Z)`.
      -- At any place `pl ∈ E.support`, `L1` doesn't vanish at `pl` (by `hE.disjL1`), so `L_t` vanishes at `pl` for AT MOST ONE `t ∈ ℚ_[7]`!
      have hbad_pt : ∀ pl ∈ E.support, ∃ S : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ S →
          ∀ hL : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0,
            pl ∉ (Stage2.divHom 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL).support := fun pl hpl => by
        by_cases h1 : ∃ t0 : ℚ_[7], ∃ hL0 : Stage2.linFormV1 (-t0) (-t0 + 1) (-t0 + c) ≠ 0,
            pl ∈ (Stage2.divHom 1 (Stage2.linFormV1 (-t0) (-t0 + 1) (-t0 + c)) hL0).support
        · rcases h1 with ⟨t0, hL0, hmem0⟩
          refine ⟨{t0}, fun t ht hL hmem => ?_⟩
          have hne : t ≠ t0 := Finset.notMem_singleton.mp ht
          -- Since `L_t` and `L_{t0}` both vanish at `pl`, their linear combination `L_{t0} - L_t = (t - t0) * L1` vanishes at `pl`!
          have hpos0 : (0 : ℤ) < Stage2.divHom 1 _ hL0 pl :=
            lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL0 pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem0))
          have hpos : (0 : ℤ) < Stage2.divHom 1 _ hL pl :=
            lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
          have hmem_comb : Stage2.linFormV1 (-t0) (-t0 + 1) (-t0 + c) - Stage2.linFormV1 (-t) (-t + 1) (-t + c) ∈
              Stage2.homSpace 1 (Finsupp.single pl 1) := by
            have hm0 : Stage2.linFormV1 (-t0) (-t0 + 1) (-t0 + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ v => by
              simp only [Finsupp.single_apply]; split_ifs with hv
              · subst hv; omega
              · exact Stage2.divHom_nonneg 1 _ _ v
            have hm : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ v => by
              simp only [Finsupp.single_apply]; split_ifs with hv
              · subst hv; omega
              · exact Stage2.divHom_nonneg 1 _ _ v
            exact Submodule.sub_mem _ hm0 hm
          have hcomb_eq : Stage2.linFormV1 (-t0) (-t0 + 1) (-t0 + c) - Stage2.linFormV1 (-t) (-t + 1) (-t + c) =
              (t - t0) • L1_V1_b ℚ_[7] := by
            ext m; simp only [L1_V1_b, Stage2.linFormV1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hcomb_eq] at hmem_comb
          have hL1_mem : L1_V1_b ℚ_[7] ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := by
            simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using Submodule.smul_mem _ (t - t0)⁻¹ hmem_comb
          have hle1 := hL1_mem L1_V1_Q7_ne pl
          simp only [Finsupp.single_eq_same] at hle1
          exact Finset.disjoint_right.mp hE.disjL1 hpl (Finsupp.mem_support_iff.mpr (by omega))
        · push Not at h1
          exact ⟨∅, fun t _ hL => h1 t hL⟩
      -- Also exclude the at-most-1 `t` where `L_t = 0` (`t = 0` can't make `(-t, -t+1, -t+c) = 0` since `(-t) ≠ -t + 1`!)
      -- and the at-most-`d` values of `t` where `φ t = u i + φ c * v i`!
      have hbad_i : ∀ i : Fin d, ∃ S : Finset ℚ_[7], ∀ t : ℚ_[7], t ∉ S → -(φ t) + u i + φ c * v i ≠ 0 := fun i => by
        by_cases hex : ∃ t0 : ℚ_[7], φ t0 = u i + φ c * v i
        · rcases hex with ⟨t0, ht0⟩
          refine ⟨{t0}, fun t ht h0 => Finset.notMem_singleton.mp ht (φ.injective ?_)⟩
          rw [ht0]; linear_combination -h0
        · push Not at hex
          exact ⟨∅, fun t _ h0 => hex t (by linear_combination -h0)⟩
      choose SE hSE using hbad_pt
      choose SI hSI using hbad_i
      refine ⟨(E.support.attach.biUnion fun x => SE x.1 x.2) ∪ (Finset.univ.biUnion SI), fun t ht => ?_⟩
      rw [Finset.mem_union, not_or] at ht
      refine ⟨fun i => hSI i t (fun hi => ht.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)), ?_⟩
      have hL_ne : Stage2.linFormV1 (-t) (-t + 1) (-t + c) ≠ 0 := fun h0 => by
        have h1 := Stage2.evalV_linFormV1 (-t) (-t + 1) (-t + c) 1 0 0 (by unfold qfPoly; ring)
        have h2 := Stage2.evalV_linFormV1 (-t) (-t + 1) (-t + c) 0 1 0 (by unfold qfPoly; ring)
        rw [h0, Stage2.evalV_zero] at h1 h2; exact one_ne_zero (by linear_combination h1 - h2)
      refine ⟨hL_ne, Finset.disjoint_right.mpr fun pl hpl => ?_⟩
      exact hSE pl hpl t (fun hmem => ht.1 (Finset.mem_biUnion.mpr ⟨⟨pl, hpl⟩, Finset.mem_attach _ _, hmem⟩)) hL_ne
    -- Deduce exact 2-variable polynomial identity in `K[X][Y]`!
    have hpoly_c : ∀ c : ℚ_[7],
        (∏ i : Fin d, (-Polynomial.X + Polynomial.C (u i + φ c * v i))) =
          Polynomial.C (φ denW)⁻¹ * ((chowP.eval (Polynomial.C c)).map φ) := by
      intro c
      rcases hfin_bad c with ⟨B, hB⟩
      have hinf : (Set.image φ (Set.univ \ (B : Set ℚ_[7]))).Infinite :=
        Set.Infinite.image (fun _ _ _ _ h => φ.injective h)
          (Set.Infinite.sdiff Set.infinite_univ B.finite_toSet)
      refine poly_eq_of_infinite_eval _ hinf ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases hB t ht.2 with ⟨hnz, hL_ne, hdisj⟩
      have hL_K : Stage2.mapV 1 φ (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) =
          Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c) := by
        ext m; simp [Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      have hLK_ne : Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c) ≠ 0 :=
        hL_K ▸ mapV_ne_zero_of_inj φ.injective hL_ne
      have hdisjK : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c)) hLK_ne).support
          (Stage2.mapDiv φ E).support := by
        have h1 := disjoint_mapDiv φ hdisj
        rw [Stage2.mapDiv_divHom φ _ hL_ne] at h1
        rw [divHom_congr_K hL_K (mapV_ne_zero_of_inj φ.injective hL_ne) hLK_ne] at h1
        exact h1
      have hLHS := hev (-(φ t)) 1 (φ c) (by simpa using hnz) hLK_ne hdisjK
      have hdisj_u : Disjoint (Stage2.divFuncRaw (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
          Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne)).support E.support := by
        have hraw := Stage2.divHomRatio_val 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) (L1_V1_b ℚ_[7]) hL_ne L1_V1_Q7_ne
        change Stage2.divFuncRaw _ = _ at hraw; rw [hraw]
        exact Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hdisj, hE.disjL1⟩)
      have hRHS := evalDiv_mapDiv φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
          Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) hdisj_u
      rw [hE.eval_eq (-t) 1 c hL_ne hdisj, map_div₀] at hRHS
      have hmap_u : mapFuncFieldUnit φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-t) (-t + 1) (-t + c)) hL_ne /
          Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) =
          Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (-(φ t)) (-(φ t) + 1) (-(φ t) + φ c)) hLK_ne /
          Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K := by
        apply Units.ext
        simp only [mapFuncFieldUnit, Units.coe_map, Units.val_div_eq_div_val, Units.val_mk0, Stage2.toFuncFieldUnit]
        change mapFuncField φ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
        rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField, hL_K, hL1_K]
      rw [hmap_u, hLHS] at hRHS
      rw [eval_finset_prod_p]
      simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_map_apply, ← hchow_ev t c]
      have hLHS' : ∏ i : Fin d, (-φ t + (u i + φ c * v i)) = ∏ i : Fin d, (-φ t + 1 * u i + φ c * v i) :=
        Finset.prod_congr rfl fun i _ => by ring
      rw [hLHS', hRHS, div_eq_inv_mul]
    exact chow_poly_eval_deriv φ denW lam chowW chowP Pw Qv u v hchow_ev hPw_eq hQv_eq hpoly_c
  have hdiscK : (quotMulMat (φ ∘ Pw) (quotDeriv (φ ∘ Pw))).det ≠ 0 := by
    have h1 : (quotMulMat (φ ∘ Pw) (quotDeriv (φ ∘ Pw))).det = φ (quotMulMat Pw (quotDeriv Pw)).det := by
      have hm := map_quotMulMat φ Pw (quotDeriv Pw)
      have hd_eq : φ ∘ quotDeriv Pw = quotDeriv (φ ∘ Pw) := by
        ext i; simp only [quotDeriv, Function.comp]; split_ifs <;> simp
      rw [hd_eq] at hm; rw [← hm]
      change (φ.mapMatrix (quotMulMat Pw (quotDeriv Pw))).det = _; exact (RingHom.map_det φ _).symm
    rw [h1]; exact (map_ne_zero φ).mpr hdisc
  have hvAK : quotMul (φ ∘ Pw) (quotDeriv (φ ∘ Pw)) (φ ∘ vA) = φ ∘ Qv := by
    have hm := congrArg (fun g => φ ∘ g) hvA
    have hqm : φ ∘ quotMul Pw (quotDeriv Pw) vA = quotMul (φ ∘ Pw) (quotDeriv (φ ∘ Pw)) (φ ∘ vA) := by
      have h1 := map_quotMul φ Pw (quotDeriv Pw) vA
      have hd_eq : φ ∘ quotDeriv Pw = quotDeriv (φ ∘ Pw) := by
        ext i; simp only [quotDeriv, Function.comp]; split_ifs <;> simp
      rwa [hd_eq] at h1
    rwa [hqm] at hm
  have hfK_ne : Stage2.mapV 3 φ f ≠ 0 := mapV_ne_zero_of_inj φ.injective hf
  have hfK_van : evalV3_quot (φ ∘ Pw) (Stage2.mapV 3 φ f)
      (quotOne - quotW + ((lam : K) - 1) • (φ ∘ vA)) (quotW - (lam : K) • (φ ∘ vA)) (φ ∘ vA) = 0 := by
    have h1 := map_evalV3_quot φ Pw f (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • vA) (quotW - (lam : ℚ_[7]) • vA) vA
    rw [hf_van] at h1
    have hx : φ ∘ (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • vA) = quotOne - quotW + ((lam : K) - 1) • (φ ∘ vA) := by
      ext i; simp [Function.comp, quotOne, quotConst, quotW]
    have hy : φ ∘ (quotW - (lam : ℚ_[7]) • vA) = quotW - (lam : K) • (φ ∘ vA) := by
      ext i; simp [Function.comp, quotW]
    rw [hx, hy] at h1; exact h1.symm.trans (by funext i; simp)
  have hleK := chow_div_le_divHom3 hd (Stage2.mapDiv φ E) (mapDiv_nonneg φ hE.nonneg)
    (by rw [Stage2.degDiv_mapDiv, hE.deg]) hdisjL1_K (lam : K) (φ ∘ Pw) (φ ∘ Qv) (φ ∘ vA)
    hPw_eval hdiscK hvAK (Stage2.mapV 3 φ f) hfK_ne hfK_van
  have hsub_nn : 0 ≤ Stage2.mapDiv φ (Stage2.divHom 3 f hf - E) := by
    rw [map_sub, Stage2.mapDiv_divHom φ f hf]; exact sub_nonneg.mpr hleK
  exact sub_nonneg.mp (nonneg_of_mapDiv_nonneg φ hsub_nn)

/-- **Direct 3-Point Splitting Theorem (`chow_direct_split_3`)** for `T2(P4) = [P5(m1)] + [V0(m2)] + [V2(m3)]`:
if `IsChowWDiv 3 E denW chowW` and 3 points `Q : Fin 3 → QfPoint ℚ_[7]` (with `L1(Q i) ≠ 0`, normalized
`(u i, v i) = (y/L1, z/L1)`) satisfy `chowW a b c = denW * ∏ (a + b * u i + c * v i)` for all `a, b, c : ℚ_[7]`,
then `E = ∑ i : Fin 3, [Q i]`! -/
theorem chow_direct_split_3 (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7])
    (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7]) (hE : IsChowWDiv 3 E denW chowW)
    (Q : Fin 3 → Stage2.QfPoint ℚ_[7])
    (u v : Fin 3 → ℚ_[7])
    (hQ_norm : ∀ i : Fin 3, ∃ (hne : (1 - u i - v i) ≠ 0 ∨ u i ≠ 0 ∨ v i ≠ 0)
      (hQf : qfPoly (1 - u i - v i) (u i) (v i) = 0),
      Q i = Stage2.mkPt (1 - u i - v i) (u i) (v i) hne hQf)
    (hchow_fac : ∀ a b c : ℚ_[7], chowW a b c = denW * ∏ i : Fin 3, (a + b * u i + c * v i)) :
    E = ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ) := by
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  -- Over `K`, `mapDiv φ E` splits as `∑ j : Fin 3, [R j]` (via `effDiv_eq_sum_ptPlace`), and comparing Chow forms
  -- `∏ (a + b * uR j + c * vR j) = ∏ (a + b * φ(u i) + c * φ(v i))` over UFD `K[X, Y]` gives a bijection `σ` with `R j = mapPt φ (Q (σ j))`!
  obtain ⟨R, hR_eq⟩ := effDiv_eq_sum_ptPlace 3 (Stage2.mapDiv φ E) (mapDiv_nonneg φ hE.nonneg)
    (by rw [Stage2.degDiv_mapDiv, hE.deg])
  have hL1_K : Stage2.mapV 1 φ (L1_V1_b ℚ_[7]) = Stage2.linFormV1 (1 : K) 1 1 := by
    ext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
  have hdisjL1_K : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K).support
      (Stage2.mapDiv φ E).support := by
    have h1 := disjoint_mapDiv φ hE.disjL1
    rw [Stage2.mapDiv_divHom φ (L1_V1_b ℚ_[7]) L1_V1_Q7_ne] at h1
    rw [divHom_congr_K hL1_K (mapV_ne_zero_of_inj φ.injective L1_V1_Q7_ne) linFormV1_111_ne_zero_K] at h1
    exact h1
  -- Extract normalized coords `(uR j, vR j)` of each `R j` just as in `chow_div_le_divHom3`!
  let Wval : Fin 3 → K := fun j => (Quotient.out (R j)).x + (Quotient.out (R j)).y + (Quotient.out (R j)).z
  have hW_ne : ∀ j : Fin 3, Wval j ≠ 0 := fun j h0 => by
    have hmemE : Stage2.ptPlace (R j) ∈ (Stage2.mapDiv φ E).support := by
      rw [Finsupp.mem_support_iff, hR_eq]
      have hpos : (1 : ℤ) ≤ (∑ k : Fin 3, Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ)) (Stage2.ptPlace (R j)) := by
        rw [Finset.sum_apply']
        calc (1 : ℤ) = Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ) (Stage2.ptPlace (R j)) := by simp
          _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin 3)), Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)) :=
            Finset.single_le_sum (f := fun k : Fin 3 => Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)))
              (fun k _ => by simp only [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ j)
      omega
    have hposL : (0 : ℤ) < Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K (Stage2.ptPlace (R j)) := by
      have hq : R j = Stage2.mkPt (Quotient.out (R j)).x (Quotient.out (R j)).y (Quotient.out (R j)).z
          (Quotient.out (R j)).hne (Quotient.out (R j)).hQ := (Quotient.out_eq (R j)).symm
      rw [hq, Stage2.divHom_ptPlace_pos_iff, Stage2.evalV_linFormV1 _ _ _ _ _ _ (Quotient.out (R j)).hQ]
      simpa [Wval] using h0
    exact Finset.disjoint_left.mp hdisjL1_K (Finsupp.mem_support_iff.mpr (by omega)) hmemE
  let uR : Fin 3 → K := fun j => (Quotient.out (R j)).y / Wval j
  let vR : Fin 3 → K := fun j => (Quotient.out (R j)).z / Wval j
  have hR_mk : ∀ j : Fin 3, ∃ (hne : (1 - uR j - vR j) ≠ 0 ∨ uR j ≠ 0 ∨ vR j ≠ 0)
      (hQf : qfPoly (1 - uR j - vR j) (uR j) (vR j) = 0),
      R j = Stage2.mkPt (1 - uR j - vR j) (uR j) (vR j) hne hQf := fun j => by
    have hw := hW_ne j
    have hx : (Quotient.out (R j)).x / Wval j = 1 - uR j - vR j := by
      dsimp only [uR, vR, Wval] at hw ⊢; field_simp [hw]; ring
    have hne : (1 - uR j - vR j) ≠ 0 ∨ uR j ≠ 0 ∨ vR j ≠ 0 := by
      by_contra h; push Not at h; exact one_ne_zero (by linear_combination h.1 + h.2.1 + h.2.2)
    have hQf : qfPoly (1 - uR j - vR j) (uR j) (vR j) = 0 := by
      have hh := Stage2.qfPoly_homog (Wval j)⁻¹ (Quotient.out (R j)).x (Quotient.out (R j)).y (Quotient.out (R j)).z
      rw [(Quotient.out (R j)).hQ, mul_zero] at hh
      have h1 : (Wval j)⁻¹ * (Quotient.out (R j)).x = 1 - uR j - vR j := by rw [← hx, div_eq_inv_mul]
      have h2 : (Wval j)⁻¹ * (Quotient.out (R j)).y = uR j := by dsimp only [uR]; rw [div_eq_inv_mul]
      have h3 : (Wval j)⁻¹ * (Quotient.out (R j)).z = vR j := by dsimp only [vR]; rw [div_eq_inv_mul]
      rwa [h1, h2, h3] at hh
    refine ⟨hne, hQf, ?_⟩
    have hq : R j = Stage2.mkPt (Quotient.out (R j)).x (Quotient.out (R j)).y (Quotient.out (R j)).z
        (Quotient.out (R j)).hne (Quotient.out (R j)).hQ := (Quotient.out_eq (R j)).symm
    rw [hq]
    exact Stage2.mkPt_eq_iff.mpr ⟨Wval j, hw,
      by rw [← hx]; field_simp [hw], by dsimp only [uR]; field_simp [hw], by dsimp only [vR]; field_simp [hw]⟩
  -- For EVERY `c : ℚ_[7]`, the degree-3 polynomials `∏ (X + uR j + φ c * vR j)` and `∏ (X + φ(u i) + φ c * φ(v i))` are EQUAL!
  have hprod_c : ∀ c : ℚ_[7],
      (∏ j : Fin 3, (Polynomial.X + Polynomial.C (uR j + φ c * vR j))) =
      (∏ i : Fin 3, (Polynomial.X + Polynomial.C (φ (u i) + φ c * φ (v i)))) := by
    intro c
    -- Show equality at cofinitely many `a ∈ ℚ_[7]`!
    have hbad_pt : ∀ pl ∈ E.support, ∃ S : Finset ℚ_[7], ∀ a : ℚ_[7], a ∉ S →
        ∀ hL : Stage2.linFormV1 a (a + 1) (a + c) ≠ 0,
          pl ∉ (Stage2.divHom 1 (Stage2.linFormV1 a (a + 1) (a + c)) hL).support := fun pl hpl => by
      by_cases h1 : ∃ a0 : ℚ_[7], ∃ hL0 : Stage2.linFormV1 a0 (a0 + 1) (a0 + c) ≠ 0,
          pl ∈ (Stage2.divHom 1 (Stage2.linFormV1 a0 (a0 + 1) (a0 + c)) hL0).support
      · rcases h1 with ⟨a0, hL0, hmem0⟩
        refine ⟨{a0}, fun a ha hL hmem => ?_⟩
        have hne : a ≠ a0 := Finset.notMem_singleton.mp ha
        have hpos0 : (0 : ℤ) < Stage2.divHom 1 _ hL0 pl :=
          lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL0 pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem0))
        have hpos : (0 : ℤ) < Stage2.divHom 1 _ hL pl :=
          lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ hL pl) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
        have hm0 : Stage2.linFormV1 a0 (a0 + 1) (a0 + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ w => by
          simp only [Finsupp.single_apply]; split_ifs with hw; subst hw; omega; exact Stage2.divHom_nonneg 1 _ _ w
        have hm : Stage2.linFormV1 a (a + 1) (a + c) ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := fun _ w => by
          simp only [Finsupp.single_apply]; split_ifs with hw; subst hw; omega; exact Stage2.divHom_nonneg 1 _ _ w
        have hsub_mem := Submodule.sub_mem _ hm hm0
        have heq : Stage2.linFormV1 a (a + 1) (a + c) - Stage2.linFormV1 a0 (a0 + 1) (a0 + c) = (a - a0) • L1_V1_b ℚ_[7] := by
          ext m; simp only [L1_V1_b, Stage2.linFormV1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq] at hsub_mem
        have hL1m : L1_V1_b ℚ_[7] ∈ Stage2.homSpace 1 (Finsupp.single pl 1) := by
          simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using Submodule.smul_mem _ (a - a0)⁻¹ hsub_mem
        have hle1 := hL1m L1_V1_Q7_ne pl; simp only [Finsupp.single_eq_same] at hle1
        exact Finset.disjoint_right.mp hE.disjL1 hpl (Finsupp.mem_support_iff.mpr (by omega))
      · push Not at h1; exact ⟨∅, fun a _ hL => h1 a hL⟩
    choose SE hSE using hbad_pt
    let B : Finset ℚ_[7] := E.support.attach.biUnion fun x => SE x.1 x.2
    have hinf : (Set.image φ (Set.univ \ (B : Set ℚ_[7]))).Infinite :=
      Set.Infinite.image (fun _ _ _ _ h => φ.injective h) (Set.Infinite.sdiff Set.infinite_univ B.finite_toSet)
    refine poly_eq_of_infinite_eval _ hinf ?_
    rintro _ ⟨a, ha, rfl⟩
    have hL_ne : Stage2.linFormV1 a (a + 1) (a + c) ≠ 0 := fun h0 => by
      have h1 := Stage2.evalV_linFormV1 a (a + 1) (a + c) 1 0 0 (by unfold qfPoly; ring)
      have h2 := Stage2.evalV_linFormV1 a (a + 1) (a + c) 0 1 0 (by unfold qfPoly; ring)
      rw [h0, Stage2.evalV_zero] at h1 h2; exact one_ne_zero (by linear_combination h1 - h2)
    have hdisj : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a (a + 1) (a + c)) hL_ne).support E.support :=
      Finset.disjoint_right.mpr fun pl hpl =>
        hSE pl hpl a (fun hm => ha.2 (Finset.mem_biUnion.mpr ⟨⟨pl, hpl⟩, Finset.mem_attach _ _, hm⟩)) hL_ne
    have hL_K : Stage2.mapV 1 φ (Stage2.linFormV1 a (a + 1) (a + c)) =
        Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c) := by ext m; simp [Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hLK_ne : Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c) ≠ 0 := hL_K ▸ mapV_ne_zero_of_inj φ.injective hL_ne
    have hdisjK : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c)) hLK_ne).support
        (Stage2.mapDiv φ E).support := by
      have h1 := disjoint_mapDiv φ hdisj
      rw [Stage2.mapDiv_divHom φ _ hL_ne] at h1
      rw [divHom_congr_K hL_K (mapV_ne_zero_of_inj φ.injective hL_ne) hLK_ne] at h1
      exact h1
    let gK := Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c)) hLK_ne /
        Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_K
    have hord0 : ∀ j : Fin 3, Stage2.ordAt (Stage2.ptPlace (R j)) gK = 0 := fun j => by
      have hmemE : Stage2.ptPlace (R j) ∈ (Stage2.mapDiv φ E).support := by
        rw [Finsupp.mem_support_iff, hR_eq]
        have hpos : (1 : ℤ) ≤ (∑ k : Fin 3, Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ)) (Stage2.ptPlace (R j)) := by
          rw [Finset.sum_apply']
          calc (1 : ℤ) = Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ) (Stage2.ptPlace (R j)) := by simp
            _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin 3)), Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)) :=
              Finset.single_le_sum (f := fun k : Fin 3 => Finsupp.single (Stage2.ptPlace (R k)) (1 : ℤ) (Stage2.ptPlace (R j)))
                (fun k _ => by simp only [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ j)
        omega
      have h1 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjK hmemE)
      have h2 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL1_K hmemE)
      have hdiv := Stage2.divHomRatio_val 1 (Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c))
        (Stage2.linFormV1 (1 : K) 1 1) hLK_ne linFormV1_111_ne_zero_K
      have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (R j))
      change Stage2.ordAt (Stage2.ptPlace (R j)) gK = _ at hpl; rw [hpl, Finsupp.sub_apply, h1, h2, sub_self]
    have hev_gK : Stage2.evalDiv gK (Stage2.mapDiv φ E) = ∏ j : Fin 3, (φ a + uR j + φ c * vR j) := by
      rw [hR_eq]
      have hsum : ∀ (S : Finset (Fin 3)),
          (∀ pl ∈ (∑ j ∈ S, Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ)).support, Stage2.ordAt pl gK = 0) ∧
          Stage2.evalDiv gK (∑ j ∈ S, Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ)) =
            ∏ j ∈ S, Stage2.evalDiv gK (Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ)) := fun S => by
        induction S using Finset.induction_on with
        | empty => exact ⟨by simp, by simp [Stage2.evalDiv_zero]⟩
        | insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj]
          have hord_j : ∀ pl ∈ (Finsupp.single (Stage2.ptPlace (R j)) (1 : ℤ)).support, Stage2.ordAt pl gK = 0 :=
            fun pl hpl => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hpl)]; exact hord0 j
          refine ⟨fun pl hpl => ?_, ?_⟩
          · rcases Finset.mem_union.mp (Finsupp.support_add hpl) with ha | hb
            · exact hord_j pl ha
            · exact ih.1 pl hb
          · rw [Stage2.evalDiv_add gK hord_j ih.1, ih.2]
      rw [(hsum Finset.univ).2]; refine Finset.prod_congr rfl fun j _ => ?_
      rcases hR_mk j with ⟨hne, hQf, hRj⟩
      rw [hRj, Stage2.evalDiv_single, zpow_one]
      have hden : Stage2.evalV 1 (Stage2.linFormV1 (1 : K) 1 1) (1 - uR j - vR j) (uR j) (vR j) = 1 := by
        rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQf]; ring
      have hnr := Stage2.normRes_ptPlace_divHomRatio (Stage2.linFormV1 (φ a) (φ a + 1) (φ a + φ c))
        (Stage2.linFormV1 (1 : K) 1 1) hne hQf (hden.symm ▸ one_ne_zero)
      change Stage2.normRes _ gK.val = _ at hnr
      rw [hnr, hden, div_one, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQf]; ring
    have hdisj_u : Disjoint (Stage2.divFuncRaw (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + 1) (a + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne)).support E.support := by
      have hraw := Stage2.divHomRatio_val 1 (Stage2.linFormV1 a (a + 1) (a + c)) (L1_V1_b ℚ_[7]) hL_ne L1_V1_Q7_ne
      change Stage2.divFuncRaw _ = _ at hraw; rw [hraw]
      exact Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hdisj, hE.disjL1⟩)
    have hRHS := evalDiv_mapDiv φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + 1) (a + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) hdisj_u
    have hmap_u : mapFuncFieldUnit φ (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + 1) (a + c)) hL_ne /
        Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) = gK := by
      apply Units.ext
      simp only [mapFuncFieldUnit, gK, Units.coe_map, Units.val_div_eq_div_val, Units.val_mk0, Stage2.toFuncFieldUnit]
      change mapFuncField φ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
      rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField, hL_K, hL1_K]
    rw [hmap_u, hev_gK, hE.eval_eq a 1 c hL_ne hdisj, hchow_fac a 1 c, mul_div_cancel_left₀ _ hE.den_ne, map_prod] at hRHS
    rw [eval_finset_prod_p, eval_finset_prod_p]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    calc ∏ j : Fin 3, (φ a + (uR j + φ c * vR j))
        = ∏ j : Fin 3, (φ a + uR j + φ c * vR j) := Finset.prod_congr rfl fun j _ => by ring
      _ = ∏ i : Fin 3, φ (a + 1 * u i + c * v i) := hRHS
      _ = ∏ i : Fin 3, (φ a + (φ (u i) + φ c * φ (v i))) := Finset.prod_congr rfl fun i _ => by simp; ring
  -- Pick `c0 : ℚ_[7]` separating all pairs `(uR j, vR j)` and `(φ(u i), φ(v i))`!
  let pairs : Fin 6 → K × K := fun k => if hk : k.1 < 3 then (uR ⟨k.1, hk⟩, vR ⟨k.1, hk⟩) else (φ (u ⟨k.1 - 3, by omega⟩), φ (v ⟨k.1 - 3, by omega⟩))
  have hex_c : ∃ c0 : ℚ_[7], ∀ a b : Fin 6, (pairs a).1 + φ c0 * (pairs a).2 = (pairs b).1 + φ c0 * (pairs b).2 → pairs a = pairs b := by
    have hbad : ∀ ab : Fin 6 × Fin 6, ∃ S : Finset ℚ_[7], ∀ c : ℚ_[7], c ∉ S →
        (pairs ab.1).1 + φ c * (pairs ab.1).2 = (pairs ab.2).1 + φ c * (pairs ab.2).2 → pairs ab.1 = pairs ab.2 := fun ⟨a, b⟩ => by
      by_cases hv : (pairs a).2 = (pairs b).2
      · refine ⟨∅, fun c _ h => Prod.ext (by rw [hv] at h; linear_combination h) hv⟩
      · by_cases hex : ∃ c0 : ℚ_[7], φ c0 = ((pairs b).1 - (pairs a).1) / ((pairs a).2 - (pairs b).2)
        · rcases hex with ⟨c0, hc0⟩
          refine ⟨{c0}, fun c hc h => absurd (φ.injective ?_) (Finset.notMem_singleton.mp hc)⟩
          rw [hc0]; exact eq_div_of_mul_eq (sub_ne_zero.mpr hv) (by linear_combination h)
        · push Not at hex
          refine ⟨∅, fun c _ h => absurd ?_ (hex c)⟩
          exact eq_div_of_mul_eq (sub_ne_zero.mpr hv) (by linear_combination h)
    choose S hS using hbad
    obtain ⟨c0, hc0⟩ := Set.Infinite.nonempty (Set.Infinite.sdiff Set.infinite_univ (Finset.univ.biUnion S).finite_toSet)
    exact ⟨c0, fun a b h => hS (a, b) c0 (fun hm => hc0.2 (Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, hm⟩)) h⟩
  rcases hex_c with ⟨c0, hc0⟩
  -- Matching roots multiset of `∏ (X + (uR j + φ c0 * vR j)) = ∏ (X + (φ(u i) + φ c0 * φ(v i)))` gives equality of point multisets!
  have hroots :
      (-(uR 0 + φ c0 * vR 0)) ::ₘ (-(uR 1 + φ c0 * vR 1)) ::ₘ (-(uR 2 + φ c0 * vR 2)) ::ₘ (0 : Multiset K) =
      (-(φ (u 0) + φ c0 * φ (v 0))) ::ₘ (-(φ (u 1) + φ c0 * φ (v 1))) ::ₘ (-(φ (u 2) + φ c0 * φ (v 2))) ::ₘ 0 := by
    have h1 := congrArg Polynomial.roots (hprod_c c0)
    have hmul_r : ∀ f : Fin 3 → K, (∏ j : Fin 3, (Polynomial.X + Polynomial.C (f j))).roots =
        (-f 0) ::ₘ (-f 1) ::ₘ (-f 2) ::ₘ 0 := fun f => by
      have hlin : ∀ a : K, Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := fun a => by
        simp [sub_eq_add_neg]
      rw [Fin.prod_univ_three, hlin, hlin, hlin,
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp
    rwa [hmul_r, hmul_r] at h1
  -- Map through `Stage2.mapDiv φ` injectivity: prove `mapDiv φ E = mapDiv φ (∑ [Q i])`!
  have hmap_eq : Stage2.mapDiv φ E = Stage2.mapDiv φ (∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) := by
    rw [hR_eq, map_sum]
    have hmapQ : ∀ i : Fin 3, Stage2.mapDiv φ (Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) =
        Finsupp.single (Stage2.ptPlace (Stage2.mapPt φ (Q i))) (1 : ℤ) := fun i => Stage2.mapDiv_ptPlace φ (Q i)
    simp_rw [hmapQ]
    -- Show the multisets `{R 0, R 1, R 2}` and `{mapPt φ (Q 0), mapPt φ (Q 1), mapPt φ (Q 2)}` are equal!
    have hpt_of_val : ∀ (j i : Fin 3), -(uR j + φ c0 * vR j) = -(φ (u i) + φ c0 * φ (v i)) →
        R j = Stage2.mapPt φ (Q i) := fun j i heq => by
      have hpair := hc0 ⟨j.1, by omega⟩ ⟨i.1 + 3, by omega⟩ (by
        simp only [pairs, j.2, show ¬ (i.1 + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel]
        linear_combination -heq)
      simp only [pairs, j.2, show ¬ (i.1 + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel, Prod.mk.injEq] at hpair
      rcases hR_mk j with ⟨hneR, hQfR, hRj⟩
      rcases hQ_norm i with ⟨hneQ, hQfQ, hQi⟩
      rw [hRj, hQi]
      change Stage2.mkPt (1 - uR j - vR j) (uR j) (vR j) hneR hQfR =
        Stage2.mkPt (φ (1 - u i - v i)) (φ (u i)) (φ (v i)) _ _
      exact Stage2.mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp [hpair.1, hpair.2], by simp [hpair.1], by simp [hpair.2]⟩
    -- Use `Fin 3` multiset equality `a0 ::ₘ a1 ::ₘ a2 ::ₘ 0 = b0 ::ₘ b1 ::ₘ b2 ::ₘ 0`!
    have hM3 : ∀ {α : Type} (a0 a1 a2 b0 b1 b2 : α),
        (a0 ::ₘ a1 ::ₘ a2 ::ₘ (0 : Multiset α)) = b0 ::ₘ b1 ::ₘ b2 ::ₘ 0 →
        ∃ σ : Equiv.Perm (Fin 3), ∀ j : Fin 3, (![a0, a1, a2] : Fin 3 → α) j = (![b0, b1, b2] : Fin 3 → α) (σ j) := by
      intro α a0 a1 a2 b0 b1 b2 hm
      have h0 : a0 ∈ (b0 ::ₘ b1 ::ₘ b2 ::ₘ (0 : Multiset α)) := hm ▸ Multiset.mem_cons_self a0 _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h0
      have h2 : ∀ (x0 x1 y0 y1 : α), (x0 ::ₘ x1 ::ₘ (0 : Multiset α)) = y0 ::ₘ y1 ::ₘ 0 →
          (x0 = y0 ∧ x1 = y1) ∨ (x0 = y1 ∧ x1 = y0) := fun x0 x1 y0 y1 h => by
        have hx : x0 ∈ (y0 ::ₘ y1 ::ₘ (0 : Multiset α)) := h ▸ Multiset.mem_cons_self x0 _
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp (Multiset.cons_inj_right x0 |>.mp h)⟩
        · rw [Multiset.cons_swap y0 x0] at h
          exact Or.inr ⟨rfl, Multiset.singleton_inj.mp (Multiset.cons_inj_right x0 |>.mp h)⟩
      rcases h0 with rfl | rfl | rfl
      · have hrest : a1 ::ₘ a2 ::ₘ (0 : Multiset α) = b1 ::ₘ b2 ::ₘ 0 := Multiset.cons_inj_right a0 |>.mp hm
        rcases h2 a1 a2 b1 b2 hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Equiv.refl _, fun j => by fin_cases j <;> rfl⟩
        · exact ⟨Equiv.swap 1 2, fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]⟩
      · have hm' : a0 ::ₘ a1 ::ₘ a2 ::ₘ (0 : Multiset α) = a0 ::ₘ b0 ::ₘ b2 ::ₘ 0 :=
          hm.trans (Multiset.cons_swap b0 a0 _)
        have hrest : a1 ::ₘ a2 ::ₘ (0 : Multiset α) = b0 ::ₘ b2 ::ₘ 0 := Multiset.cons_inj_right a0 |>.mp hm'
        rcases h2 a1 a2 b0 b2 hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Equiv.swap 0 1, fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun j => by fin_cases j <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · have hm' : a0 ::ₘ a1 ::ₘ a2 ::ₘ (0 : Multiset α) = a0 ::ₘ b0 ::ₘ b1 ::ₘ 0 :=
          hm.trans (by rw [Multiset.cons_swap b1 a0, Multiset.cons_swap b0 a0])
        have hrest : a1 ::ₘ a2 ::ₘ (0 : Multiset α) = b0 ::ₘ b1 ::ₘ 0 := Multiset.cons_inj_right a0 |>.mp hm'
        rcases h2 a1 a2 b0 b1 hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun j => by fin_cases j <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 2, fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]⟩
    obtain ⟨σ, hσ⟩ := hM3 _ _ _ _ _ _ hroots
    have hR_eq_Q : ∀ j : Fin 3, R j = Stage2.mapPt φ (Q (σ j)) := fun j =>
      hpt_of_val j (σ j) (by
        have h := hσ j
        fin_cases j <;> (generalize σ _ = k at h ⊢; fin_cases k <;> exact h))
    simp_rw [hR_eq_Q]
    exact Equiv.sum_comp σ (fun i => Finsupp.single (Stage2.ptPlace (Stage2.mapPt φ (Q i))) (1 : ℤ))
  exact Stage2.mapDiv_injective φ hmap_eq

end BdmtvSplitCartan13.Stage4
