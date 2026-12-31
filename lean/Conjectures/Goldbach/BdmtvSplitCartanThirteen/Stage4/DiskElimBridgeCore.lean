import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination Bridge (`DiskElimBridge`)

Zero-coupling bridge (ZERO imports from `AwayInter*`) connecting `DiskElimSeries`,
`DiskElimChowEngine`, and `LocalPsiPoly` to the 11 residue-disk elimination certificates:
1. Universal `normRes` via `ptLaurentEmb` (`normRes_ptPlace_eq_ptLaurentEmb_coeff0`,
   `normRes_diskParamPt_of_divXPowPS`, `h7LocQ7_divFunc_tinyDiv1_of_divXPowPS`) and
   `ModSerN 9` disk coordinate truncations for all 11 disks.
2. Local defeq copies (`qcF4Prim`, `qcG5Prim`, `qcHessPrim`, `qcPsi1/2`, `qcT2ChowW`,
   `qcT3ChowW`), exact tangent-secant / tangent-cubic `normRes` cancellation in all 3 charts,
   and exact `F4_prim` `T₂`-fixed-point syzygies for `V1`.
3. `D0_altQ7`, `baseAltQ7`, `baseOffsetQ7`, exact `wAlt_Q` decompositions on `P0..P6`
   (`QcSeries` with `c 0 = 0` and mod `7^5`), and the 6 vacant degree-1 lines covering
   all 36 `(Vacant V, B ≠ V, P0)` pairs collision-free.
4. `homSpace` verifiers (`pt_smul_le_divHom_of_coeff_zero`, `RLineQ7_le_divHom_of_eval_quot_zero`),
   tangent-residual moving cubics (`tanCubic_moving_v3`), exact rational 5-term series
   (`TruncSerQ5`), and the `IsChowWDiv` / `chow_le_divHom_v3` / `chow_direct_split_3` bridge.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

/-! ## Section 1: Universal `normRes` via `ptLaurentEmb`, `divXPowPS`, and `ModSerN 9` Disk Coords -/

private lemma laurent_order_div_zero {A B : LaurentSeries ℚ_[7]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAo : A.order = 0) (hBo : B.order = 0) :
    (A / B).order = 0 := by
  have h1 := HahnSeries.order_mul (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ A hB, hAo, hBo, add_zero] at h1
  exact h1.symm

/-- **Universal `normRes` Formula**: at any `diskParamPt Q m`, if `(ptLaurentEmb Q m f.val).order = 0`,
then `Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) f.val = (ptLaurentEmb Q m f.val).coeff 0`. -/
theorem normRes_ptPlace_eq_ptLaurentEmb_coeff0 (Q : Disk11) (m : ℤ_[7])
    (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hord : (ptLaurentEmb Q m f.val).order = 0) :
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) f.val = (ptLaurentEmb Q m f.val).coeff 0 := by
  let v := Stage2.ptPlace (diskParamPt Q m)
  let s := ptLaurentEmb Q m f.val
  have hs_ne : s ≠ 0 := fun h0 => f.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
  have hc_ne : s.coeff 0 ≠ 0 := by
    have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hs_ne).symm
    rwa [hord] at htop
  let c := s.coeff 0
  let uC : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
      (fun h0 => hc_ne ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm)))
  have hnorm_uC : Stage2.normRes v uC.val = c := by
    change Stage2.normRes v (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c) = c
    rw [Stage2.normRes_const, Stage2.placeDeg_ptPlace, pow_one]
  by_cases hfeq : f.val = uC.val
  · rw [hfeq, hnorm_uC]
    change c = (ptLaurentEmb Q m (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)).coeff 0
    rw [ptLaurentEmb_algebraMap_Q7, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · have hg_ne : f.val - uC.val ≠ 0 := sub_ne_zero.mpr hfeq
    let g : (Stage2.QfFuncField ℚ_[7])ˣ := Units.mk0 (f.val - uC.val) hg_ne
    have hsg_ne : ptLaurentEmb Q m g.val ≠ 0 :=
      fun h0 => hg_ne ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
    have hsg_le0 : ∀ j : ℤ, j ≤ 0 → (ptLaurentEmb Q m g.val).coeff j = 0 := by
      intro j hj
      change (ptLaurentEmb Q m (f.val - algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)).coeff j = 0
      rw [map_sub, ptLaurentEmb_algebraMap_Q7, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      by_cases hj0 : j = 0
      · subst hj0; simp [c, s]
      · simp only [hj0, ↓reduceIte, sub_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs_ne, hord]
          exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hj hj0))
    have hord_g : 0 < Stage2.ordAt v g := by
      rw [ordAt_ptPlace_eq_ptLaurentEmb_order]
      by_contra hle; push Not at hle
      have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hsg_ne).symm
      exact htop (hsg_le0 _ hle)
    have hord_uC : Stage2.ordAt v uC = 0 := by
      rw [ordAt_ptPlace_eq_ptLaurentEmb_order]
      change (ptLaurentEmb Q m (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)).order = 0
      rw [ptLaurentEmb_algebraMap_Q7, HahnSeries.C_apply, HahnSeries.order_single hc_ne]
    obtain ⟨_, _, hres⟩ := Stage2.normRes_add_of_ord_pos v hord_uC hord_g
    have hsum : uC.val + g.val = f.val := by change uC.val + (f.val - uC.val) = f.val; ring
    rw [hsum, hnorm_uC] at hres
    exact hres

/-- Local Laurent embedding of a ratio `A / B` of `ℤ_[7]`-forms in `V d`. -/
theorem ptLaurentEmb_toFuncField_div_Z7 (Q : Disk11) (m : ℤ_[7]) (d : ℕ)
    (A B : Stage2.V d ℤ_[7])
    (hA : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0) :
    ptLaurentEmb Q m
      (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA /
       Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB).val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d A Q))) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) := by
  have hz_ne : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ d ≠ 0 :=
    pow_ne_zero d (disk_zPS_shift_Q7_ne_zero Q m)
  change ptLaurentEmb Q m (Stage2.toFuncField d _ / Stage2.toFuncField d _) = _
  rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7,
    div_div_div_cancel_right₀ hz_ne]

private lemma ofPS_shiftPS_X_ne_zero (m : ℤ_[7]) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m PowerSeries.X)) ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff ((1 : ℕ) : ℤ)) h0
  rw [ofPS_coeff_nat, PowerSeries.coeff_map, shiftPS_X, map_add, PowerSeries.coeff_X,
    PowerSeries.coeff_C, HahnSeries.coeff_zero] at hc1
  simp at hc1

private lemma ofPS_unit_order_and_coeff0 (p : PowerSeries ℤ_[7])
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0) (m : ℤ_[7]) :
    let L := HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m p))
    L ≠ 0 ∧ L.order = 0 ∧ L.coeff 0 = (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ∧
    (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ≠ 0 := by
  intro L
  have hc0_eq : L.coeff 0 = (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) := by
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] _).coeff ((0 : ℕ) : ℤ) = _
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_shiftPS]; rfl
  have hev_ne : (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ≠ 0 := by
    intro h0; apply hp
    have hz : evalPS (7 * m) (dvd_mul_right 7 m) p = 0 := PadicInt.coe_eq_zero.mp h0
    have hm := congrArg PadicInt.toZMod hz
    rwa [toZMod_evalPS, map_zero] at hm
  have hL_ne : L ≠ 0 := fun h0 => hev_ne (by rw [← hc0_eq, h0, HahnSeries.coeff_zero])
  have hord : L.order = 0 := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (hc0_eq.symm ▸ hev_ne)) (ofPS_order_nonneg _)
  exact ⟨hL_ne, hord, hc0_eq, hev_ne⟩

/-- **Universal `divXPowPS` Cancellation Theorem for `ordAt` and `normRes`**:
if `ptLaurentEmb Q m u.val = ofPS(shiftPS m pNum) / ofPS(shiftPS m pDen)` where both `pNum`
and `pDen` vanish to exact order `r` with mod-7 unit `r`-th coefficients, then `(X + 7m)^r`
cancels identically for EVERY `m : ℤ_[7]` (including `m = 0`!). -/
theorem normRes_diskParamPt_of_divXPowPS (Q : Disk11) (m : ℤ_[7])
    (u : (Stage2.QfFuncField ℚ_[7])ˣ) (r : ℕ) (pNum pDen : PowerSeries ℤ_[7])
    (hN : ∀ j < r, PowerSeries.coeff j pNum = 0)
    (hD : ∀ j < r, PowerSeries.coeff j pDen = 0)
    (huN : PadicInt.toZMod (PowerSeries.coeff r pNum) ≠ 0)
    (huD : PadicInt.toZMod (PowerSeries.coeff r pDen) ≠ 0)
    (hemb : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m pNum)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m pDen))) :
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val =
      (evalPS (7 * m) (dvd_mul_right 7 m) (divXPowPS r pNum hN) : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (divXPowPS r pDen hD) : ℚ_[7]) := by
  let qN := divXPowPS r pNum hN
  let qD := divXPowPS r pDen hD
  have hqN_u : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huN
  have hqD_u : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huD
  let LN := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m qN))
  let LD := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m qD))
  have hXr_ne : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m PowerSeries.X))) ^ r ≠ 0 :=
    pow_ne_zero r (ofPS_shiftPS_X_ne_zero m)
  have hfacN : pNum = PowerSeries.X ^ r * qN := eq_X_pow_mul_divXPowPS r pNum hN
  have hfacD : pDen = PowerSeries.X ^ r * qD := eq_X_pow_mul_divXPowPS r pDen hD
  have hemb_q : ptLaurentEmb Q m u.val = LN / LD := by
    rw [hemb, hfacN, hfacD]
    simp only [map_mul, map_pow]
    exact mul_div_mul_left _ _ hXr_ne
  rcases ofPS_unit_order_and_coeff0 qN hqN_u m with ⟨hLN_ne, hLN_ord, hLN_c0, _⟩
  rcases ofPS_unit_order_and_coeff0 qD hqD_u m with ⟨hLD_ne, hLD_ord, hLD_c0, hLD_ev_ne⟩
  have hord_div : (LN / LD).order = 0 := laurent_order_div_zero hLN_ne hLD_ne hLN_ord hLD_ord
  have hord_u : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 := by
    rw [ordAt_ptPlace_eq_ptLaurentEmb_order, hemb_q, hord_div]
  refine ⟨hord_u, ?_⟩
  rw [normRes_ptPlace_eq_ptLaurentEmb_coeff0 Q m u (by rw [hemb_q, hord_div]), hemb_q]
  have hmul : (LN / LD) * LD = LN := div_mul_cancel₀ LN hLD_ne
  have hc0_mul : ((LN / LD) * LD).coeff 0 = (LN / LD).coeff 0 * LD.coeff 0 :=
    Stage2.laurent_coeff_zero_mul
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg (div_ne_zero hLN_ne hLD_ne) (le_of_eq hord_div.symm))
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg hLD_ne (le_of_eq hLD_ord.symm))
  have hc0_eq : (LN / LD).coeff 0 * LD.coeff 0 = LN.coeff 0 := by rw [← hc0_mul, hmul]
  rw [hLN_c0, hLD_c0] at hc0_eq
  exact eq_div_of_mul_eq hLD_ev_ne hc0_eq

/-- **Universal `h7LocQ7` of a Principal Divisor Against a Tiny Divisor via `divXPowPS`**:
gives exact disjointness AND `h7LocQ7 (divFunc u) (tinyDiv [(Q, m1, m0)]) = intPS dlog m1 - intPS dlog m0`! -/
theorem h7LocQ7_divFunc_tinyDiv1_of_divXPowPS (Q : Disk11) (u : (Stage2.QfFuncField ℚ_[7])ˣ)
    (r : ℕ) (pNum pDen : PowerSeries ℤ_[7])
    (hN : ∀ j < r, PowerSeries.coeff j pNum = 0)
    (hD : ∀ j < r, PowerSeries.coeff j pDen = 0)
    (huN : PadicInt.toZMod (PowerSeries.coeff r pNum) ≠ 0)
    (huD : PadicInt.toZMod (PowerSeries.coeff r pDen) ≠ 0)
    (hemb : ∀ m : ℤ_[7], ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m pNum)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m pDen)))
    (m1 m0 : ℤ_[7]) :
    let qN := divXPowPS r pNum hN
    let qD := divXPowPS r pDen hD
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huN
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huD
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    Disjoint (Stage2.divFuncRaw u).support (tinyDiv [(Q, m1, m0)]).support ∧
    h7LocQ7 (Stage2.divFunc u) ⟨tinyDiv [(Q, m1, m0)], degDiv_tinyDiv _⟩ =
      intPS dlog m1 - intPS dlog m0 := by
  intro qN qD hqN hqD dlog
  have h1 := normRes_diskParamPt_of_divXPowPS Q m1 u r pNum pDen hN hD huN huD (hemb m1)
  have h0 := normRes_diskParamPt_of_divXPowPS Q m0 u r pNum pDen hN hD huN huD (hemb m0)
  have hdisj : Disjoint (Stage2.divFuncRaw u).support (tinyDiv [(Q, m1, m0)]).support := by
    rw [Finset.disjoint_right]; intro v hv hmem
    have hsub : v = Stage2.ptPlace (diskParamPt Q m1) ∨ v = Stage2.ptPlace (diskParamPt Q m0) := by
      simp only [tinyDiv, add_zero] at hv
      rcases Finset.mem_union.mp (Finsupp.support_sub hv) with ha | hb
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
    rw [Finsupp.mem_support_iff, Stage2.divFuncRaw_apply] at hmem
    rcases hsub with rfl | rfl
    · exact hmem h1.1
    · exact hmem h0.1
  refine ⟨hdisj, ?_⟩
  rw [h7LocQ7_divFunc u _ hdisj]
  have hev_div : Stage2.evalDiv u (tinyDiv [(Q, m1, m0)]) =
      ((evalPS (7 * m1) (dvd_mul_right 7 m1) qN : ℚ_[7]) /
       (evalPS (7 * m1) (dvd_mul_right 7 m1) qD : ℚ_[7])) /
      ((evalPS (7 * m0) (dvd_mul_right 7 m0) qN : ℚ_[7]) /
       (evalPS (7 * m0) (dvd_mul_right 7 m0) qD : ℚ_[7])) := by
    have hord1 : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q m1)) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
      fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact h1.1
    have hord0 : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q m0)) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
      fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact h0.1
    have hord0n : ∀ v ∈ (-(Finsupp.single (Stage2.ptPlace (diskParamPt Q m0)) (1 : ℤ))).support, Stage2.ordAt v u = 0 :=
      fun v hv => hord0 v (by rwa [Finsupp.support_neg] at hv)
    simp only [tinyDiv, add_zero, sub_eq_add_neg]
    rw [Stage2.evalDiv_add u hord1 hord0n,
      show -(Finsupp.single (Stage2.ptPlace (diskParamPt Q m0)) (1 : ℤ)) =
        (-1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m0)) (1 : ℤ) by simp,
      Stage2.evalDiv_zsmul u (-1) hord0, Stage2.evalDiv_single, Stage2.evalDiv_single,
      zpow_one, zpow_one, zpow_neg_one, ← div_eq_mul_inv, h1.2, h0.2]
  rw [hev_div]
  have hnz1 := (ofPS_unit_order_and_coeff0 qN hqN m1).2.2.2
  have hdz1 := (ofPS_unit_order_and_coeff0 qD hqD m1).2.2.2
  have hnz0 := (ofPS_unit_order_and_coeff0 qN hqN m0).2.2.2
  have hdz0 := (ofPS_unit_order_and_coeff0 qD hqD m0).2.2.2
  rw [log7_div (div_ne_zero hnz1 hdz1) (div_ne_zero hnz0 hdz0),
    log7_evalPS_unit_div_eq_intPS qN qD hqN hqD m1,
    log7_evalPS_unit_div_eq_intPS qN qD hqN hqD m0]
  ring

/-- **Universal `h7LocQ7` of a Principal Divisor Against `baseDiv0Q7 Q` via `divXPowPS`**. -/
theorem h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS (Q : Disk11) (u : (Stage2.QfFuncField ℚ_[7])ˣ)
    (rQ r0 : ℕ) (pNQ pDQ pN0 pD0 : PowerSeries ℤ_[7])
    (hNQ : ∀ j < rQ, PowerSeries.coeff j pNQ = 0)
    (hDQ : ∀ j < rQ, PowerSeries.coeff j pDQ = 0)
    (huNQ : PadicInt.toZMod (PowerSeries.coeff rQ pNQ) ≠ 0)
    (huDQ : PadicInt.toZMod (PowerSeries.coeff rQ pDQ) ≠ 0)
    (hN0 : ∀ j < r0, PowerSeries.coeff j pN0 = 0)
    (hD0 : ∀ j < r0, PowerSeries.coeff j pD0 = 0)
    (huN0 : PadicInt.toZMod (PowerSeries.coeff r0 pN0) ≠ 0)
    (huD0 : PadicInt.toZMod (PowerSeries.coeff r0 pD0) ≠ 0)
    (hembQ : ptLaurentEmb Q 0 u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 pNQ)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 pDQ)))
    (hemb0 : ptLaurentEmb .P0 0 u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 pN0)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 pD0))) :
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 Q).1.support ∧
    h7LocQ7 (Stage2.divFunc u) (baseDiv0Q7 Q) =
      log7 (((PowerSeries.coeff rQ pNQ : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff rQ pDQ : ℤ_[7]) : ℚ_[7])) -
      log7 (((PowerSeries.coeff r0 pN0 : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff r0 pD0 : ℤ_[7]) : ℚ_[7])) := by
  have hQ := normRes_diskParamPt_of_divXPowPS Q 0 u rQ pNQ pDQ hNQ hDQ huNQ huDQ hembQ
  have h0 := normRes_diskParamPt_of_divXPowPS .P0 0 u r0 pN0 pD0 hN0 hD0 huN0 huD0 hemb0
  have hP0 : Stage2.Place.inf .P0 = Stage2.ptPlace (diskParamPt .P0 0) := (ptPlace_diskParamPt_inf .P0).symm
  have hdisj : Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 Q).1.support := by
    rw [Finset.disjoint_right]; intro v hv hmem
    have hsub : v = Stage2.ptPlace (diskParamPt Q 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
      change v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ) -
        Finsupp.single (Stage2.Place.inf .P0) 1).support at hv
      rcases Finset.mem_union.mp (Finsupp.support_sub hv) with ha | hb
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
      · rw [← hP0]; exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
    rw [Finsupp.mem_support_iff, Stage2.divFuncRaw_apply] at hmem
    rcases hsub with rfl | rfl
    · exact hmem hQ.1
    · exact hmem h0.1
  refine ⟨hdisj, ?_⟩
  rw [h7LocQ7_divFunc u _ hdisj]
  have hev0 : ∀ (f : PowerSeries ℤ_[7]), evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f :=
    fun f => by change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  have hQ_nr : Stage2.normRes (Stage2.ptPlace (diskParamPt Q 0)) u.val =
      ((PowerSeries.coeff rQ pNQ : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff rQ pDQ : ℤ_[7]) : ℚ_[7]) := by
    rw [hQ.2, hev0, hev0, coeff_divXPowPS, coeff_divXPowPS, zero_add]
  have h0_nr : Stage2.normRes (Stage2.ptPlace (diskParamPt .P0 0)) u.val =
      ((PowerSeries.coeff r0 pN0 : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff r0 pD0 : ℤ_[7]) : ℚ_[7]) := by
    rw [h0.2, hev0, hev0, coeff_divXPowPS, coeff_divXPowPS, zero_add]
  have hordQ : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
    fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hQ.1
  have hord0 : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
    fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact h0.1
  have hord0n : ∀ v ∈ (-(Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) (1 : ℤ))).support, Stage2.ordAt v u = 0 :=
    fun v hv => hord0 v (by rwa [Finsupp.support_neg] at hv)
  have hev_base : Stage2.evalDiv u (baseDiv0Q7 Q).1 =
      (((PowerSeries.coeff rQ pNQ : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff rQ pDQ : ℤ_[7]) : ℚ_[7])) /
      (((PowerSeries.coeff r0 pN0 : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff r0 pD0 : ℤ_[7]) : ℚ_[7])) := by
    change Stage2.evalDiv u (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 -
      Finsupp.single (Stage2.Place.inf .P0) 1) = _
    rw [hP0, sub_eq_add_neg, Stage2.evalDiv_add u hordQ hord0n,
      show -(Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) (1 : ℤ)) =
        (-1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) (1 : ℤ) by simp,
      Stage2.evalDiv_zsmul u (-1) hord0, Stage2.evalDiv_single, Stage2.evalDiv_single,
      zpow_one, zpow_one, zpow_neg_one, ← div_eq_mul_inv, hQ_nr, h0_nr]
  rw [hev_base]
  have hnz : ∀ x : ℤ_[7], PadicInt.toZMod x ≠ 0 → (x : ℚ_[7]) ≠ 0 := fun x hx h0 =>
    hx (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  rw [log7_div (div_ne_zero (hnz _ huNQ) (hnz _ huDQ)) (div_ne_zero (hnz _ huN0) (hnz _ huD0))]

/-- Exact evaluation of `linFormV1 a b c` along `diskSpec Q`. -/
theorem evalV_PS_linFormV1 (a b c : ℤ_[7]) (Q : Disk11) :
    evalV_PS 1 (Stage2.linFormV1 a b c) Q =
      PowerSeries.C a * (diskSpec Q).xPS + PowerSeries.C b * (diskSpec Q).yPS +
      PowerSeries.C c * (diskSpec Q).zPS := by
  unfold evalV_PS
  have hmap : Stage2.mapV 1 PowerSeries.C (Stage2.linFormV1 a b c) =
      Stage2.linFormV1 (PowerSeries.C a) (PowerSeries.C b) (PowerSeries.C c) := by
    simp [Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV]
  rw [hmap, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskSpec Q).qfPoly_PS]

/-- Exact product rule for `evalV_PS` under `Stage2.mulV`. -/
theorem evalV_PS_mulV (d1 d2 : ℕ) (A : Stage2.V d1 ℤ_[7]) (B : Stage2.V d2 ℤ_[7]) (Q : Disk11) :
    evalV_PS (d1 + d2) (Stage2.mulV d1 d2 A B) Q = evalV_PS d1 A Q * evalV_PS d2 B Q := by
  let φ : ℤ_[7] →+* PowerSeries ℤ_[7] := algebraMap ℤ_[7] (PowerSeries ℤ_[7])
  have hφ : ∀ d (v : Stage2.V d ℤ_[7]), Stage2.mapV d PowerSeries.C v = Stage2.mapV d φ v := fun _ _ => rfl
  unfold evalV_PS
  rw [hφ (d1 + d2), hφ d1, hφ d2, Stage2.mapV_mulV d1 d2 φ A B,
    Stage2.evalV_mulV d1 d2 _ _ _ _ _ (diskSpec Q).qfPoly_PS]

/-- Fast list representation for `ModSerN 9` arithmetic (kernel `decide +kernel` in <10 ms). -/
def ofList9 (l : List ℕ) : ModSerN 9 := ⟨fun i => (l.getD i.1 0 : ZMod (7 ^ 5))⟩

def add9L (a b : List ℕ) : List ℕ :=
  (List.range 9).map fun i => Nat.mod (a.getD i 0 + b.getD i 0) 16807

def sub9L (a b : List ℕ) : List ℕ :=
  (List.range 9).map fun i => Nat.mod (a.getD i 0 + (16807 - Nat.mod (b.getD i 0) 16807)) 16807

def scale9L (c : ℕ) (a : List ℕ) : List ℕ :=
  (List.range 9).map fun i => Nat.mod (c * a.getD i 0) 16807

def mul9L (a b : List ℕ) : List ℕ :=
  (List.range 9).map fun i =>
    Nat.mod ((List.range (i + 1)).foldl (fun acc j => acc + a.getD j 0 * b.getD (i - j) 0) 0) 16807

private lemma natCast_natMod16807 (a : ℕ) :
    ((Nat.mod a 16807 : ℕ) : ZMod (7 ^ 5)) = (a : ZMod (7 ^ 5)) :=
  ZMod.natCast_mod a (7 ^ 5)

private lemma foldl_add_eq_sum {n : ℕ} (f : ℕ → ℕ) :
    ∀ acc : ℕ, (List.range n).foldl (fun a j => a + f j) acc = acc + ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    ring

lemma ofList9_add (a b : List ℕ) : ofList9 (add9L a b) = ofList9 a + ofList9 b := by
  apply ModSerN.ext; funext i
  simp only [ofList9, add9L, ModSerN.add_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]
  rw [natCast_natMod16807, Nat.cast_add]

lemma ofList9_sub (a b : List ℕ) : ofList9 (sub9L a b) = ofList9 a - ofList9 b := by
  apply ModSerN.ext; funext i
  simp only [ofList9, sub9L, ModSerN.sub_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]
  have hle : Nat.mod (b[i.1]?.getD 0) 16807 ≤ 16807 := le_of_lt (Nat.mod_lt _ (by decide))
  rw [natCast_natMod16807, Nat.cast_add, Nat.cast_sub hle,
    show ((16807 : ℕ) : ZMod (7 ^ 5)) = 0 from ZMod.natCast_self (7 ^ 5),
    zero_sub, natCast_natMod16807, sub_eq_add_neg]

lemma ofList9_scale (c : ℕ) (a : List ℕ) :
    ofList9 (scale9L c a) = (c : ModSerN 9) * ofList9 a := by
  apply ModSerN.ext; funext i
  have hc : (c : ModSerN 9) = ModSerN.ofConst 9 (c : ZMod (7 ^ 5)) := by
    induction c with
    | zero => apply ModSerN.ext; funext j; simp
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      apply ModSerN.ext; funext j; by_cases hj : j.1 = 0 <;> simp [hj]
  rw [hc]
  simp only [ofList9, scale9L, ModSerN.mul_coeff, ModSerN.ofConst_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
  · simp only [↓reduceIte, Nat.sub_zero, natCast_natMod16807, Nat.cast_mul]
  · intro j _ hj; have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ofList9_mul (a b : List ℕ) : ofList9 (mul9L a b) = ofList9 a * ofList9 b := by
  apply ModSerN.ext; funext i
  simp only [ofList9, mul9L, ModSerN.mul_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]
  rw [foldl_add_eq_sum, zero_add, natCast_natMod16807, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul]

private def qfPoly9L (x y z : List ℕ) : List ℕ :=
  let x2 := mul9L x x; let x3 := mul9L x2 x
  let y2 := mul9L y y; let y3 := mul9L y2 y
  let z2 := mul9L z z; let z3 := mul9L z2 z; let z4 := mul9L z3 z
  let t1 := sub9L (mul9L x3 z) (mul9L x2 y2)
  let t2 := sub9L t1 (scale9L 3 (mul9L x2 z2))
  let t3 := add9L t2 (mul9L x y3)
  let t4 := add9L t3 (scale9L 2 (mul9L (mul9L x y) z2))
  let t5 := add9L t4 (mul9L x z3)
  let t6 := add9L t5 (mul9L y2 z2)
  let t7 := sub9L t6 (scale9L 3 (mul9L y z3))
  add9L t7 z4

private lemma ofList9_qfPoly9L (x y z : List ℕ) :
    ofList9 (qfPoly9L x y z) = qfPoly (ofList9 x) (ofList9 y) (ofList9 z) := by
  simp only [qfPoly9L, ofList9_add, ofList9_sub, ofList9_scale, ofList9_mul, qfPoly]
  ring

private lemma ofList9_one : ofList9 [1] = (1 : ModSerN 9) := by
  apply ModSerN.ext; funext i; fin_cases i <;> rfl

private lemma ofList9_lin (a : ℕ) : ofList9 [a, 1] = ModSerN.lin 9 (a : ZMod (7 ^ 5)) := by
  apply ModSerN.ext; funext i; fin_cases i <;> rfl

private lemma ofList9_zero : ofList9 [0, 0, 0, 0, 0, 0, 0, 0, 0] = (0 : ModSerN 9) := by
  apply ModSerN.ext; funext i; fin_cases i <;> rfl

/-- Exact `ModSerN 9` implicit coordinate lists for all 11 disks (suffices for `r ≤ 4` cancellation). -/
def w9List : Disk11 → List ℕ
  | .P0 => [0, 0, 1, 16806, 3, 16799, 23, 16735, 228]
  | .P1 => [0, 0, 16806, 3, 2, 16796, 1, 37, 16758]
  | .P2 => [0, 16806, 16805, 16800, 16774, 16639, 15880, 11478, 1896]
  | .P3 => [1, 8404, 8404, 13655, 7353, 14314, 3149, 11552, 95]
  | .P4 => [1, 2, 1, 0, 2, 5, 16, 47, 160]
  | .P5 => [1, 9337, 10490, 9148, 5694, 5205, 5865, 5453, 5129]
  | .P6 => [3362, 13447, 4427, 1739, 5926, 8435, 14155, 10732, 292]
  | .V0 => [4566, 13383, 12419, 12307, 12260, 10270, 7565, 3172, 14380]
  | .V1 => [12239, 11830, 12790, 7653, 13998, 9038, 6070, 2155, 2104]
  | .V2 => [11995, 9312, 10536, 11193, 1036, 14660, 16527, 3, 13134]
  | .V3 => [14920, 16119, 6454, 1922, 11565, 4520, 2267, 6270, 9965]

/-- Exact `ModSerN 9` implicit coordinates for all 11 disks (suffices for `r ≤ 4` cancellation). -/
def w9Disk (Q : Disk11) : ModSerN 9 := ofList9 (w9List Q)

private lemma qfPoly_ofList9_zero {x y z : List ℕ}
    (h : qfPoly9L x y z = [0, 0, 0, 0, 0, 0, 0, 0, 0]) :
    qfPoly (ofList9 x) (ofList9 y) (ofList9 z) = 0 := by
  rw [← ofList9_qfPoly9L, h, ofList9_zero]

lemma toModSerN9_implicitPS (Q : Disk11) : toModSerN 9 (diskSpec Q).implicitPS = w9Disk Q := by
  cases Q with
  | P0 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [0, 1]) (z := w9List .P0) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_zero, Nat.cast_zero] using hq
  | P1 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hq := qfPoly_ofList9_zero (x := w9List .P1) (y := [1]) (z := [0, 1]) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_zero, Nat.cast_zero] using hq
  | P2 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [1, 1]) (z := w9List .P2) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_one, Nat.cast_one] using hq
  | P3 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [0, 1]) (z := w9List .P3) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_zero, Nat.cast_zero] using hq
  | P4 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [1, 1]) (z := w9List .P4) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_one, Nat.cast_one] using hq
  | P5 =>
    refine toModSerN_implicitPS_eq (by omega) _ _ (by simp [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9]) ?_
    have hneg : PadicInt.toZModPow 5 (-1 : ℤ_[7]) = ((16806 : ℕ) : ZMod (7 ^ 5)) := by rw [map_neg, map_one]; decide
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [16806, 1]) (z := w9List .P5) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, hneg] using hq
  | P6 =>
    refine toModSerN_implicitPS_eq (by omega) _ _
      (by simp only [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9, map_mul, map_ofNat, toZModPow5_inv5Z7]; decide) ?_
    have hz : PadicInt.toZModPow 5 (2 * inv5Z7) = ((13446 : ℕ) : ZMod (7 ^ 5)) := by
      rw [map_mul, map_ofNat, toZModPow5_inv5Z7]; decide
    have hq := qfPoly_ofList9_zero (x := [1]) (y := w9List .P6) (z := [13446, 1]) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, hz] using hq
  | V0 =>
    refine toModSerN_implicitPS_eq (by omega) _ _
      (by simp only [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9, toZModPow5_vacZ_V0]; rfl) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [0, 1]) (z := w9List .V0) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_zero, Nat.cast_zero] using hq
  | V1 =>
    refine toModSerN_implicitPS_eq (by omega) _ _
      (by simp only [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9, toZModPow5_vacZ_V1]; rfl) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [0, 1]) (z := w9List .V1) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_zero, Nat.cast_zero] using hq
  | V2 =>
    refine toModSerN_implicitPS_eq (by omega) _ _
      (by simp only [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9, toZModPow5_vacZ_V2]; rfl) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [3, 1]) (z := w9List .V2) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_ofNat, Nat.cast_ofNat] using hq
  | V3 =>
    refine toModSerN_implicitPS_eq (by omega) _ _
      (by simp only [diskSpec, DiskSpec.w0, w9Disk, w9List, ofList9, toZModPow5_vacZ_V3]; rfl) ?_
    have hq := qfPoly_ofList9_zero (x := [1]) (y := [6, 1]) (z := w9List .V3) (by decide +kernel)
    rw [ofList9_one, ofList9_lin] at hq; simpa only [diskSpec, w9Disk, map_ofNat, Nat.cast_ofNat] using hq

/-- Computable `ModSerN 9` coordinate triple `(x9, y9, z9)` for all 11 disks. -/
def coordsN9 (Q : Disk11) : ModSerN 9 × ModSerN 9 × ModSerN 9 :=
  let w := w9Disk Q
  match Q with
  | .P0 => (ModSerN.one 9, ModSerN.lin 9 0, w)
  | .P1 => (w, ModSerN.one 9, ModSerN.lin 9 0)
  | .P2 => (ModSerN.one 9, ModSerN.lin 9 1, w)
  | .P3 => (ModSerN.one 9, ModSerN.lin 9 0, w)
  | .P4 => (ModSerN.one 9, ModSerN.lin 9 1, w)
  | .P5 => (ModSerN.one 9, ModSerN.lin 9 16806, w)
  | .P6 => (ModSerN.one 9, w, ModSerN.lin 9 13446)
  | .V0 => (ModSerN.one 9, ModSerN.lin 9 0, w)
  | .V1 => (ModSerN.one 9, ModSerN.lin 9 0, w)
  | .V2 => (ModSerN.one 9, ModSerN.lin 9 3, w)
  | .V3 => (ModSerN.one 9, ModSerN.lin 9 6, w)

theorem toModSerN9_coords (Q : Disk11) :
    toModSerN 9 (diskSpec Q).xPS = (coordsN9 Q).1 ∧
    toModSerN 9 (diskSpec Q).yPS = (coordsN9 Q).2.1 ∧
    toModSerN 9 (diskSpec Q).zPS = (coordsN9 Q).2.2 := by
  have hS : ∀ S : DiskSpec,
      match S.chart with
      | .chartXParamY =>
          toModSerN 9 S.xPS = ModSerN.one 9 ∧
          toModSerN 9 S.yPS = ModSerN.lin 9 (PadicInt.toZModPow 5 S.y0) ∧
          toModSerN 9 S.zPS = toModSerN 9 S.implicitPS
      | .chartXParamZ =>
          toModSerN 9 S.xPS = ModSerN.one 9 ∧
          toModSerN 9 S.yPS = toModSerN 9 S.implicitPS ∧
          toModSerN 9 S.zPS = ModSerN.lin 9 (PadicInt.toZModPow 5 S.z0)
      | .chartYParamZ =>
          toModSerN 9 S.xPS = toModSerN 9 S.implicitPS ∧
          toModSerN 9 S.yPS = ModSerN.one 9 ∧
          toModSerN 9 S.zPS = ModSerN.lin 9 (PadicInt.toZModPow 5 S.z0) := by
    intro S
    cases hc : S.chart <;>
      simp [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc, toModSerN_C_add_X] <;>
      rfl
  have hQ := hS (diskSpec Q)
  have hw := toModSerN9_implicitPS Q
  cases Q <;>
    simp only [diskSpec, coordsN9] at hQ hw ⊢ <;>
    rcases hQ with ⟨hx, hy, hz⟩ <;>
    rw [hx, hy, hz, hw] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [map_zero, map_one, map_neg, map_ofNat, map_mul, toZModPow5_inv5Z7] <;>
    decide

/-- Shift-truncation `ModSerN 9 → ModSerN 5` for `r ≤ 4` (no dependent casts). -/
def modSerN9_shift (r : ℕ) (hr : r ≤ 4) (p : ModSerN 9) : ModSerN 5 :=
  ⟨fun i => p.coeff ⟨i.1 + r, by omega⟩⟩

/-- Computable `dlog` integral `intPS (derivPS qN * inv qN - derivPS qD * inv qD) m mod 7^5`
from `ModSerN 9` numerator and denominator with exact cancellation order `r ≤ 4`. -/
def dlogModSerN4_of_N9 (r : ℕ) (hr : r ≤ 4) (pN pD : ModSerN 9) : ModSerN 4 :=
  let qN5 : ModSerN 5 := modSerN9_shift r hr pN
  let qD5 : ModSerN 5 := modSerN9_shift r hr pD
  let qN4 : ModSerN 4 := modSerN_trunc (by omega : 4 ≤ 5) qN5
  let qD4 : ModSerN 4 := modSerN_trunc (by omega : 4 ≤ 5) qD5
  modSerN_deriv qN5 * ModSerN.invUnit (by omega : 0 < 4) qN4 -
  modSerN_deriv qD5 * ModSerN.invUnit (by omega : 0 < 4) qD4

theorem toModSerN4_dlog_divXPowPS (r : ℕ) (hr : r ≤ 4) (pN pD : PowerSeries ℤ_[7])
    (hN : ∀ j < r, PowerSeries.coeff j pN = 0) (hD : ∀ j < r, PowerSeries.coeff j pD = 0)
    (huN : PadicInt.toZMod (PowerSeries.coeff r pN) ≠ 0)
    (huD : PadicInt.toZMod (PowerSeries.coeff r pD) ≠ 0) :
    let qN := divXPowPS r pN hN
    let qD := divXPowPS r pD hD
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huN
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact huD
    toModSerN 4 (derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD) =
      dlogModSerN4_of_N9 r hr (toModSerN 9 pN) (toModSerN 9 pD) := by
  intro qN qD hqN hqD
  have hq5 : ∀ (p : PowerSeries ℤ_[7]) (hp : ∀ j < r, PowerSeries.coeff j p = 0),
      toModSerN 5 (divXPowPS r p hp) = modSerN9_shift r hr (toModSerN 9 p) := by
    intro p hp; apply ModSerN.ext; funext i
    change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (divXPowPS r p hp)) =
      PadicInt.toZModPow 5 (PowerSeries.coeff (i.1 + r) p)
    rw [coeff_divXPowPS]
  have hinv4 : ∀ (q : PowerSeries ℤ_[7]) (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0),
      toModSerN 4 (invUnitPS q hq) = ModSerN.invUnit (by omega : 0 < 4) (toModSerN 4 q) := by
    intro q hq
    have h1 : toModSerN 4 q * toModSerN 4 (invUnitPS q hq) = 1 := by
      rw [← map_mul, mul_invUnitPS, map_one]
    have hu4 : mod5To7 ((toModSerN 4 q).coeff ⟨0, by omega⟩) ≠ 0 := by
      change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 (PowerSeries.coeff 0 q)) ≠ 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, toZMod_comp_toZModPow 5 (by omega)]; exact hq
    have h2 : toModSerN 4 q * ModSerN.invUnit (by omega : 0 < 4) (toModSerN 4 q) = 1 :=
      ModSerN.mul_invUnit (by omega) _ hu4
    calc toModSerN 4 (invUnitPS q hq)
        = (ModSerN.invUnit (by omega) (toModSerN 4 q) * toModSerN 4 q) * toModSerN 4 (invUnitPS q hq) := by
          rw [mul_comm (ModSerN.invUnit _ _), h2, one_mul]
      _ = ModSerN.invUnit (by omega) (toModSerN 4 q) * (toModSerN 4 q * toModSerN 4 (invUnitPS q hq)) := by ring
      _ = ModSerN.invUnit (by omega) (toModSerN 4 q) := by rw [h1, mul_one]
  rw [map_sub, map_mul, map_mul, toModSerN_derivPS, toModSerN_derivPS, hinv4 qN hqN, hinv4 qD hqD,
    toModSerN_trunc (by omega : 4 ≤ 5) qN, toModSerN_trunc (by omega : 4 ≤ 5) qD,
    hq5 pN hN, hq5 pD hD]
  rfl

/-! ## Section 2: Local Defeq Copies, Tangent-Secant/Cubic `normRes` Cancellation & `F4_prim` Syzygies -/

/-- Defeq local copy of `F4_prim` (`9 * qcF4Prim = F4 + 10 * qfPoly`). -/
def qcF4Prim {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 4 - 4 * x ^ 3 * y + 2 * x ^ 2 * y ^ 2 + 4 * x ^ 2 * y * z - x ^ 2 * z ^ 2 +
  x * y ^ 3 - x * y ^ 2 * z + 3 * x * y * z ^ 2 - 6 * x * z ^ 3 +
  y ^ 2 * z ^ 2 - 4 * y * z ^ 3 + 4 * z ^ 4

/-- Defeq local copy of `G5_prim` (`4 * qcG5Prim = G5 - (17*y - 16*z)*qfPoly`). -/
def qcG5Prim {R : Type*} [CommRing R] (x y z : R) : R :=
  -x ^ 4 * y + 4 * x ^ 3 * y ^ 2 - 2 * x ^ 2 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z +
  6 * x ^ 2 * y * z ^ 2 - 4 * x ^ 2 * z ^ 3 - x * y ^ 4 - 9 * x * y ^ 2 * z ^ 2 +
  3 * x * z ^ 4 - y ^ 3 * z ^ 2 + 3 * y ^ 2 * z ^ 3 - 5 * y * z ^ 4 + 4 * z ^ 5

/-- Defeq local copy of `Hess_prim` (`18 * qcHessPrim = hessQf + (6xy-6y²-6z²)*qfPoly`). -/
def qcHessPrim {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 6 - 3 * x ^ 5 * y - 4 * x ^ 5 * z + 4 * x ^ 4 * y ^ 2 + 7 * x ^ 4 * y * z + 9 * x ^ 4 * z ^ 2 -
  7 * x ^ 3 * y ^ 3 - 7 * x ^ 3 * y ^ 2 * z + x ^ 3 * y * z ^ 2 - 11 * x ^ 3 * z ^ 3 +
  5 * x ^ 2 * y ^ 4 + 24 * x ^ 2 * y ^ 3 * z - 15 * x ^ 2 * y ^ 2 * z ^ 2 - 29 * x ^ 2 * y * z ^ 3 +
  14 * x ^ 2 * z ^ 4 - x * y ^ 5 - 15 * x * y ^ 4 * z - 18 * x * y ^ 3 * z ^ 2 +
  44 * x * y ^ 2 * z ^ 3 + 18 * x * y * z ^ 4 - 14 * x * z ^ 5 - y ^ 6 + 9 * y ^ 5 * z -
  y ^ 4 * z ^ 2 + y ^ 3 * z ^ 3 - 6 * y ^ 2 * z ^ 4 - 15 * y * z ^ 5 + 9 * z ^ 6

def qcDxxHalf {R : Type*} [CommRing R] (x y z : R) : R := 3 * x * z - y ^ 2 - 3 * z ^ 2
def qcDyyHalf {R : Type*} [CommRing R] (x y z : R) : R := -x ^ 2 + 3 * x * y + z ^ 2
def qcDzzHalf {R : Type*} [CommRing R] (x y z : R) : R :=
  -3 * x ^ 2 + 2 * x * y + 3 * x * z + y ^ 2 - 9 * y * z + 6 * z ^ 2

theorem qcCurvX_half_eq {R : Type*} [CommRing R] (x y z : R) :
    qcDyyHalf x y z * (qfDz x y z) ^ 2 - qfDyz x y z * qfDy x y z * qfDz x y z +
      qcDzzHalf x y z * (qfDy x y z) ^ 2 =
    -(x ^ 2 * qcHessPrim x y z) +
      (8 * x ^ 4 - 29 * x ^ 3 * y - 8 * x ^ 3 * z + 13 * x ^ 2 * y ^ 2 + 48 * x ^ 2 * y * z -
        35 * x ^ 2 * z ^ 2 + 8 * x * y ^ 3 - 72 * x * y ^ 2 * z + 32 * x * y * z ^ 2 + 56 * x * z ^ 3 -
        8 * y ^ 2 * z ^ 2 + 24 * y * z ^ 3 - 38 * z ^ 4) * qfPoly x y z := by
  simp only [qcDyyHalf, qfDyz, qcDzzHalf, qfDy, qfDz, qcHessPrim, qfPoly]; ring

theorem qcCurvY_half_eq {R : Type*} [CommRing R] (x y z : R) :
    qcDxxHalf x y z * (qfDz x y z) ^ 2 - qfDxz x y z * qfDx x y z * qfDz x y z +
      qcDzzHalf x y z * (qfDx x y z) ^ 2 =
    -(y ^ 2 * qcHessPrim x y z) +
      (-6 * x ^ 4 + 24 * x ^ 3 * z + 8 * x ^ 2 * y ^ 2 - 60 * x ^ 2 * z ^ 2 - 5 * x * y ^ 3 -
        24 * x * y * z ^ 2 + 72 * x * z ^ 3 - 3 * y ^ 4 + 24 * y ^ 3 * z - 35 * y ^ 2 * z ^ 2 +
        56 * y * z ^ 3 - 54 * z ^ 4) * qfPoly x y z := by
  simp only [qcDxxHalf, qfDxz, qcDzzHalf, qfDx, qfDz, qcHessPrim, qfPoly]; ring

def qcPsi1Num {R : Type*} [CommRing R] (x y z : R) : R :=
  (qcF4Prim x y z) ^ 3 * qfDx x y z * (lineL0 x y z) ^ 13
def qcPsi1Den {R : Type*} [CommRing R] (x y z : R) : R :=
  z ^ 9 * qcHessPrim x y z * (lineL1 x y z) ^ 13
def qcPsi2Num {R : Type*} [CommRing R] (x y z : R) : R :=
  -(qcG5Prim x y z * (x - y - z))
def qcPsi2Den {R : Type*} [CommRing R] (x y z : R) : R :=
  qcF4Prim x y z * (x - z) * z

/-- Defeq local copies of `t2M11w`, `t2M21w`, `t2M12w`, `t2ChowW`. -/
def qcT2M11w {R : Type*} [CommRing R] (x y z : R) : R :=
  194 * x ^ 2 * y ^ 2 - 1512 * x ^ 2 * y * z + 1828 * x ^ 2 * z ^ 2 + 1672 * x * y ^ 3
    - 5210 * x * y ^ 2 * z + 6780 * x * y * z ^ 2 - 5256 * x * z ^ 3 + 1462 * y ^ 4
    - 3290 * y ^ 3 * z + 4864 * y ^ 2 * z ^ 2 - 4844 * y * z ^ 3 + 2960 * z ^ 4

def qcT2M21w {R : Type*} [CommRing R] (x y z : R) : R :=
  -208 * x ^ 2 * y * z + 264 * x ^ 2 * z ^ 2 + 208 * x * y ^ 3 - 647 * x * y ^ 2 * z
    + 1062 * x * y * z ^ 2 - 822 * x * z ^ 3 + 272 * y ^ 4 - 671 * y ^ 3 * z
    + 922 * y ^ 2 * z ^ 2 - 940 * y * z ^ 3 + 480 * z ^ 4

def qcT2M12w {R : Type*} [CommRing R] (x y z : R) : R :=
  -48 * x ^ 2 * y * z + 188 * x ^ 2 * z ^ 2 + 48 * x * y ^ 3 - 314 * x * y ^ 2 * z
    + 117 * x * y * z ^ 2 - 410 * x * z ^ 3 + 272 * y ^ 4 - 42 * y ^ 3 * z
    - 319 * y ^ 2 * z ^ 2 + 426 * y * z ^ 3 + 66 * z ^ 4

def qcT2ChowW {R : Type*} [CommRing R] (a b c x y z : R) : R :=
  a ^ 3 * t2DenW x y z + a ^ 2 * b * t2E1yw x y z + a ^ 2 * c * t2E1w x y z
    + a * b ^ 2 * t2E2yw x y z + a * c ^ 2 * t2E2w x y z + a * b * c * qcT2M11w x y z
    + b ^ 3 * t2E3yw x y z + b ^ 2 * c * qcT2M12w x y z + b * c ^ 2 * qcT2M21w x y z
    + c ^ 3 * t2E3w x y z

/-- Defeq local copies of `mon5Val`, `evalDeg5`, `t3CwVec`, `t3DenW`, `t3ChowW`. -/
def qcMon5Val {R : Type*} [CommRing R] (x y z : R) : Fin 18 → R :=
  ![x ^ 5, x ^ 4 * y, x ^ 3 * y ^ 2, x ^ 2 * y ^ 3, x ^ 2 * y ^ 2 * z, x ^ 2 * y * z ^ 2, x ^ 2 * z ^ 3,
    x * y ^ 4, x * y ^ 3 * z, x * y ^ 2 * z ^ 2, x * y * z ^ 3, x * z ^ 4,
    y ^ 5, y ^ 4 * z, y ^ 3 * z ^ 2, y ^ 2 * z ^ 3, y * z ^ 4, z ^ 5]

def qcEvalDeg5 {R : Type*} [CommRing R] (cs : Fin 18 → ℤ) (x y z : R) : R :=
  ∑ i : Fin 18, (cs i : R) * qcMon5Val x y z i

def qcT3CwVec : Fin 15 → Fin 18 → ℤ :=
  ![![83, -1831, 14481, -47844, 66049, 266133, 68756, -16613, -155110, -547952, -504967, -158119, 54240, 157426, 446904, 482432, -66201, -75120],
    ![0, -498, 7251, -35616, 117189, 238272, 61328, -45141, -227148, -557355, -470350, -147864, 74448, 210867, 475893, 412488, -63002, -68744],
    ![0, 0, 996, -8526, 43158, 76998, 23304, -17106, -89502, -179529, -160740, -59352, 24192, 81432, 157470, 136641, -7884, -28032],
    ![0, 0, 83, -752, 5185, 9944, 4384, -2721, -11237, -23231, -22358, -11752, 3168, 11802, 16993, 23096, 1776, -5352],
    ![0, 0, 0, 0, 144, 408, 312, -144, -408, -855, -1110, -880, 144, 519, 375, 1467, 366, -392],
    ![0, -498, 7998, -36076, 74907, 244233, 97464, -25966, -174426, -508215, -535935, -199716, 62016, 145276, 447928, 499869, -14685, -98268],
    ![0, -249, 3750, -17193, 77325, 168741, 68388, -49662, -147204, -394455, -375843, -144672, 66240, 137076, 326520, 358617, -22605, -66276],
    ![0, 0, 249, -2007, 17334, 37443, 17064, -11700, -38598, -80961, -90891, -36804, 13680, 35049, 73632, 77559, 4095, -18060],
    ![0, 0, 0, 0, 975, 2385, 1548, -975, -2191, -5280, -6507, -3480, 864, 2634, 3865, 6534, 1080, -1668],
    ![0, 249, -264, -6174, 32781, 84879, 43836, -14223, -87084, -161448, -214167, -85752, 27072, 51204, 172551, 179619, 20001, -46644],
    ![0, 0, 249, -1509, 19086, 38340, 21804, -16968, -35265, -92922, -93126, -44868, 20448, 28482, 74196, 101358, -2355, -19056],
    ![0, 0, 0, 0, 1794, 4620, 2640, -1794, -4593, -8904, -12273, -5412, 2016, 3522, 8826, 10620, 1242, -2628],
    ![0, 83, -420, 37, 5637, 15042, 6948, -2612, -21381, -17501, -41519, -13248, 5280, 8230, 31301, 23541, 10680, -10260],
    ![0, 0, 0, 0, 1716, 3018, 1944, -1716, -3213, -7515, -7003, -4308, 2160, 1737, 5727, 9513, -518, -1596],
    ![0, 0, 0, 0, 171, 1398, 180, -88, -2031, 87, -3726, -300, 384, 520, 2310, 453, 1629, -960]]

def qcT3DenW {R : Type*} [CommRing R] (x y z : R) : R := qcEvalDeg5 (qcT3CwVec 0) x y z

def qcT3ChowW {R : Type*} [CommRing R] (a b c x y z : R) : R :=
  a ^ 4 * qcEvalDeg5 (qcT3CwVec 0) x y z + a ^ 3 * c * qcEvalDeg5 (qcT3CwVec 1) x y z +
  a ^ 2 * c ^ 2 * qcEvalDeg5 (qcT3CwVec 2) x y z + a * c ^ 3 * qcEvalDeg5 (qcT3CwVec 3) x y z +
  c ^ 4 * qcEvalDeg5 (qcT3CwVec 4) x y z + a ^ 3 * b * qcEvalDeg5 (qcT3CwVec 5) x y z +
  a ^ 2 * b * c * qcEvalDeg5 (qcT3CwVec 6) x y z + a * b * c ^ 2 * qcEvalDeg5 (qcT3CwVec 7) x y z +
  b * c ^ 3 * qcEvalDeg5 (qcT3CwVec 8) x y z + a ^ 2 * b ^ 2 * qcEvalDeg5 (qcT3CwVec 9) x y z +
  a * b ^ 2 * c * qcEvalDeg5 (qcT3CwVec 10) x y z + b ^ 2 * c ^ 2 * qcEvalDeg5 (qcT3CwVec 11) x y z +
  a * b ^ 3 * qcEvalDeg5 (qcT3CwVec 12) x y z + b ^ 3 * c * qcEvalDeg5 (qcT3CwVec 13) x y z +
  b ^ 4 * qcEvalDeg5 (qcT3CwVec 14) x y z

/-! ### Exact Local Taylor Expansion of `qfPoly` and Tangent-Secant / Tangent-Cubic `normRes` -/

private lemma qfPoly_ps_coeff12 {R : Type*} [CommRing R] (xS yS zS : PowerSeries R)
    (hQ : qfPoly xS yS zS = 0) :
    let x0 := PowerSeries.coeff 0 xS; let x1 := PowerSeries.coeff 1 xS; let x2 := PowerSeries.coeff 2 xS
    let y0 := PowerSeries.coeff 0 yS; let y1 := PowerSeries.coeff 1 yS; let y2 := PowerSeries.coeff 2 yS
    let z0 := PowerSeries.coeff 0 zS; let z1 := PowerSeries.coeff 1 zS; let z2 := PowerSeries.coeff 2 zS
    qfPoly x0 y0 z0 = 0 ∧
    qfDx x0 y0 z0 * x1 + qfDy x0 y0 z0 * y1 + qfDz x0 y0 z0 * z1 = 0 ∧
    (qfDx x0 y0 z0 * x2 + qfDy x0 y0 z0 * y2 + qfDz x0 y0 z0 * z2) +
    (qcDxxHalf x0 y0 z0 * x1 ^ 2 + qfDxy x0 y0 z0 * x1 * y1 + qfDxz x0 y0 z0 * x1 * z1 +
     qcDyyHalf x0 y0 z0 * y1 ^ 2 + qfDyz x0 y0 z0 * y1 * z1 + qcDzzHalf x0 y0 z0 * z1 ^ 2) = 0 := by
  have hc0 := congrArg (PowerSeries.coeff 0) hQ
  have hc1 := congrArg (PowerSeries.coeff 1) hQ
  have hc2 := congrArg (PowerSeries.coeff 2) hQ
  have hm0 : ∀ a b : PowerSeries R, PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b :=
    fun a b => by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b)]
      simp
  have hm1 : ∀ a b : PowerSeries R, PowerSeries.coeff 1 (a * b) =
      PowerSeries.coeff 0 a * PowerSeries.coeff 1 b + PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := fun a b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b),
      Finset.sum_range_succ, Finset.sum_range_one]
  have hm2 : ∀ a b : PowerSeries R, PowerSeries.coeff 2 (a * b) =
      PowerSeries.coeff 0 a * PowerSeries.coeff 2 b + PowerSeries.coeff 1 a * PowerSeries.coeff 1 b +
      PowerSeries.coeff 2 a * PowerSeries.coeff 0 b := fun a b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hpow : ∀ (a : PowerSeries R),
      a ^ 2 = a * a ∧ a ^ 3 = a * (a * a) ∧ a ^ 4 = (a * a) * (a * a) :=
    fun a => ⟨by ring, by ring, by ring⟩
  have h3 : ∀ (a : PowerSeries R) (n : ℕ), PowerSeries.coeff n (3 * a) = 3 * PowerSeries.coeff n a := fun a n => by
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  have h2 : ∀ (a : PowerSeries R) (n : ℕ), PowerSeries.coeff n (2 * a) = 2 * PowerSeries.coeff n a := fun a n => by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  simp only [qfPoly, (hpow xS).1, (hpow xS).2.1, (hpow yS).1, (hpow yS).2.1, (hpow zS).1,
    (hpow zS).2.1, (hpow zS).2.2, map_add, map_sub, map_zero, h2, h3, hm0, hm1, hm2] at hc0 hc1 hc2
  refine ⟨by unfold qfPoly; linear_combination hc0,
          by simp only [qfDx, qfDy, qfDz]; linear_combination hc1,
          by simp only [qfDx, qfDy, qfDz, qcDxxHalf, qfDxy, qfDxz, qcDyyHalf, qfDyz, qcDzzHalf]
             linear_combination hc2⟩

/-- Exact order-`≥ 2` vanishing and exact `coeff 2` formula for `tanLineCoordsV1` at `diskParamPt Q m`
across all 3 charts (`XY, YZ, XZ`). -/
theorem tanLine_coeffs_disk (Q : Disk11) (m : ℤ_[7]) :
    let p := diskParam Q m
    let Ltan := tanLineCoordsV1 p.1 p.2.1 p.2.2
    let fPS := shiftPS m (evalV_PS 1 Ltan Q)
    PowerSeries.coeff 0 fPS = 0 ∧
    PowerSeries.coeff 1 fPS = 0 ∧
    match (diskSpec Q).chart with
    | .chartXParamY => (qfDz p.1 p.2.1 p.2.2) ^ 2 * PowerSeries.coeff 2 fPS = qcHessPrim p.1 p.2.1 p.2.2
    | .chartYParamZ => (qfDx p.1 p.2.1 p.2.2) ^ 2 * PowerSeries.coeff 2 fPS = qcHessPrim p.1 p.2.1 p.2.2
    | .chartXParamZ => (qfDy p.1 p.2.1 p.2.2) ^ 2 * PowerSeries.coeff 2 fPS = qcHessPrim p.1 p.2.1 p.2.2 := by
  intro p Ltan fPS
  let xS := shiftPS m (diskSpec Q).xPS
  let yS := shiftPS m (diskSpec Q).yPS
  let zS := shiftPS m (diskSpec Q).zPS
  have hQ_S : qfPoly xS yS zS = 0 := by
    have h := congrArg (shiftPS m) (diskSpec Q).qfPoly_PS
    rwa [Stage2.map_qfPoly, map_zero] at h
  have hfPS_eq : fPS = PowerSeries.C (qfDx p.1 p.2.1 p.2.2) * xS +
      PowerSeries.C (qfDy p.1 p.2.1 p.2.2) * yS + PowerSeries.C (qfDz p.1 p.2.1 p.2.2) * zS := by
    dsimp only [fPS, Ltan, tanLineCoordsV1]
    rw [evalV_PS_linFormV1, map_add, map_add, map_mul, map_mul, map_mul, shiftPS_C, shiftPS_C, shiftPS_C]
  have hx0 : PowerSeries.coeff 0 xS = p.1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hy0 : PowerSeries.coeff 0 yS = p.2.1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hz0 : PowerSeries.coeff 0 zS = p.2.2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  rcases qfPoly_ps_coeff12 xS yS zS hQ_S with ⟨hQ0, hQ1, hQ2⟩
  rw [hx0, hy0, hz0] at hQ0 hQ1 hQ2
  have hc_f : ∀ n : ℕ, PowerSeries.coeff n fPS =
      qfDx p.1 p.2.1 p.2.2 * PowerSeries.coeff n xS +
      qfDy p.1 p.2.1 p.2.2 * PowerSeries.coeff n yS +
      qfDz p.1 p.2.1 p.2.2 * PowerSeries.coeff n zS := fun n => by
    rw [hfPS_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc_f 0, hx0, hy0, hz0]
    have heul := euler_qfPoly p.1 p.2.1 p.2.2
    rw [hQ0, mul_zero] at heul; linear_combination heul
  · rw [hc_f 1]; exact hQ1
  · rw [hc_f 2]
    have hcoeff2 : qfDx p.1 p.2.1 p.2.2 * PowerSeries.coeff 2 xS +
        qfDy p.1 p.2.1 p.2.2 * PowerSeries.coeff 2 yS +
        qfDz p.1 p.2.1 p.2.2 * PowerSeries.coeff 2 zS =
        -(qcDxxHalf p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 xS ^ 2 +
          qfDxy p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 xS * PowerSeries.coeff 1 yS +
          qfDxz p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 xS * PowerSeries.coeff 1 zS +
          qcDyyHalf p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 yS ^ 2 +
          qfDyz p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 yS * PowerSeries.coeff 1 zS +
          qcDzzHalf p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 zS ^ 2) := by linear_combination hQ2
    rw [hcoeff2]
    have hcurvX := qcCurvX_half_eq p.1 p.2.1 p.2.2
    have hcurvY := qcCurvY_half_eq p.1 p.2.1 p.2.2
    rw [hQ0, mul_zero, add_zero] at hcurvX hcurvY
    cases hch : (diskSpec Q).chart with
    | chartXParamY =>
      have hxS : xS = 1 := by simp [xS, DiskSpec.xPS, DiskSpec.coordsFromW, hch]
      have hyS : yS = PowerSeries.C (diskSpec Q).y0 + PowerSeries.X + PowerSeries.C (7 * m) := by
        simp only [yS, DiskSpec.yPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
      have hp1 : p.1 = 1 := by rw [← hx0, hxS, PowerSeries.coeff_one]; simp
      have hx1 : PowerSeries.coeff 1 xS = 0 := by rw [hxS, PowerSeries.coeff_one]; simp
      have hy1 : PowerSeries.coeff 1 yS = 1 := by
        rw [hyS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
      rw [hx1, hy1] at hQ1 ⊢
      have hz1 : qfDz p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 zS = -qfDy p.1 p.2.1 p.2.2 := by
        linear_combination hQ1
      rw [hp1] at hcurvX hz1 ⊢
      linear_combination -hcurvX +
        (-qfDyz 1 p.2.1 p.2.2 * qfDz 1 p.2.1 p.2.2 -
         qcDzzHalf 1 p.2.1 p.2.2 * (qfDz 1 p.2.1 p.2.2 * PowerSeries.coeff 1 zS - qfDy 1 p.2.1 p.2.2)) * hz1
    | chartYParamZ =>
      have hyS : yS = 1 := by simp [yS, DiskSpec.yPS, DiskSpec.coordsFromW, hch]
      have hzS : zS = PowerSeries.C (diskSpec Q).z0 + PowerSeries.X + PowerSeries.C (7 * m) := by
        simp only [zS, DiskSpec.zPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
      have hp2 : p.2.1 = 1 := by rw [← hy0, hyS, PowerSeries.coeff_one]; simp
      have hy1 : PowerSeries.coeff 1 yS = 0 := by rw [hyS, PowerSeries.coeff_one]; simp
      have hz1 : PowerSeries.coeff 1 zS = 1 := by
        rw [hzS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
      rw [hy1, hz1] at hQ1 ⊢
      have hx1 : qfDx p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 xS = -qfDz p.1 p.2.1 p.2.2 := by
        linear_combination hQ1
      rw [hp2] at hcurvY hx1 ⊢
      linear_combination -hcurvY +
        (-qfDxz p.1 1 p.2.2 * qfDx p.1 1 p.2.2 -
         qcDxxHalf p.1 1 p.2.2 * (qfDx p.1 1 p.2.2 * PowerSeries.coeff 1 xS - qfDz p.1 1 p.2.2)) * hx1
    | chartXParamZ =>
      have hxS : xS = 1 := by simp [xS, DiskSpec.xPS, DiskSpec.coordsFromW, hch]
      have hzS : zS = PowerSeries.C (diskSpec Q).z0 + PowerSeries.X + PowerSeries.C (7 * m) := by
        simp only [zS, DiskSpec.zPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
      have hp1 : p.1 = 1 := by rw [← hx0, hxS, PowerSeries.coeff_one]; simp
      have hx1 : PowerSeries.coeff 1 xS = 0 := by rw [hxS, PowerSeries.coeff_one]; simp
      have hz1 : PowerSeries.coeff 1 zS = 1 := by
        rw [hzS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
      rw [hx1, hz1] at hQ1 ⊢
      have hy1 : qfDy p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 yS = -qfDz p.1 p.2.1 p.2.2 := by
        linear_combination hQ1
      rw [hp1] at hcurvX hy1 ⊢
      linear_combination -hcurvX +
        (-qfDyz 1 p.2.1 p.2.2 * qfDy 1 p.2.1 p.2.2 -
         qcDyyHalf 1 p.2.1 p.2.2 * (qfDy 1 p.2.1 p.2.2 * PowerSeries.coeff 1 yS - qfDz 1 p.2.1 p.2.2)) * hy1

/-- Exact order-`≥ 2` vanishing of the tangent line `tanLineCoordsV1 (diskParam Q m)` at `diskParamPt Q m`. -/
theorem tanLine_ord_ge_two_disk (Q : Disk11) (m : ℤ_[7])
    (hL : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0) :
    (2 : ℤ) ≤ Stage2.divHom 1
      (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
        (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2))
      hL (Stage2.ptPlace (diskParamPt Q m)) := by
  let Ltan := tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2
  let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) Ltan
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
    have hnn := Stage2.divHom_nonneg 1 Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m))
    exact le_antisymm (not_lt.mp hnot) hnn
  let u := Stage2.toFuncFieldUnit 1 LtanQ hL / Stage2.toFuncFieldUnit 1 Lch hLch_ne
  have hemb : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS 1 Ltan Q))) := by
    rw [ptLaurentEmb_toFuncField_div_Z7 Q m 1 Ltan (diskLchZ Q) hL hLch_ne, hLch_ps, map_one, map_one, div_one]
  have hord_u : (2 : ℤ) ≤ Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u := by
    rw [ordAt_ptPlace_eq_ptLaurentEmb_order, hemb]
    have h01 := tanLine_coeffs_disk Q m
    have hne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS 1 Ltan Q))) ≠ 0 := by
      rw [← hemb]; exact fun h0 => u.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
    by_contra hlt; push Not at hlt
    have htop := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne).symm
    cases ho : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS 1 Ltan Q)))).order with
    | ofNat k =>
      rw [ho, Int.ofNat_eq_natCast] at hlt htop
      rw [ofPS_coeff_nat, PowerSeries.coeff_map] at htop
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · rw [h01.1, map_zero] at htop; exact htop rfl
      · rw [h01.2.1, map_zero] at htop; exact htop rfl
    | negSucc k => rw [ho] at htop; exact htop (ofPS_coeff_neg _ (by omega))
  have hdiv_u := Stage2.divHomRatio_val 1 LtanQ Lch hL hLch_ne
  have hpl := congrFun (congrArg DFunLike.coe hdiv_u) (Stage2.ptPlace (diskParamPt Q m))
  change Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u =
    Stage2.divHom 1 LtanQ hL (Stage2.ptPlace (diskParamPt Q m)) -
    Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskParamPt Q m)) at hpl
  rw [hLch_ord, sub_zero] at hpl
  change (2 : ℤ) ≤ Stage2.divHom 1 LtanQ hL (Stage2.ptPlace (diskParamPt Q m))
  omega

private lemma laurent_cancel_X2 (a b : PowerSeries ℤ_[7]) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X ^ 2 * a)) /
    HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X ^ 2 * b)) =
    HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) a) /
    HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) b) := by
  let psi : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
  have hX_ne : psi PowerSeries.X ≠ 0 := by
    intro h0; have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff ((1 : ℕ) : ℤ)) h0
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) PowerSeries.X)).coeff ((1 : ℕ) : ℤ) = 0 at hc
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, PowerSeries.coeff_X] at hc; simp at hc
  have hX2_ne : psi (PowerSeries.X ^ 2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 2 hX_ne
  change psi (PowerSeries.X ^ 2 * a) / psi (PowerSeries.X ^ 2 * b) = psi a / psi b
  rw [map_mul, map_mul]
  exact mul_div_mul_left (psi a) (psi b) hX2_ne

private lemma tan_sec_ratio_disk (Q : Disk11) (m : ℤ_[7]) (ax ay az : ℤ_[7])
    (hHess_ne : (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hLA_ne : ((ax * qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 +
      ay * qfDy (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 +
      az * qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (_hch_ne : match (diskSpec Q).chart with
      | .chartXParamY => (qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0
      | .chartYParamZ => (qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0
      | .chartXParamZ => (qfDy (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0) :
    let p := diskParam Q m
    let fTan := shiftPS m (evalV_PS 1 (tanLineCoordsV1 p.1 p.2.1 p.2.2) Q)
    let fSec := shiftPS m (evalV_PS 1 (secLineV1 ax ay az p.1 p.2.1 p.2.2) Q)
    ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) / ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 =
      ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) /
      ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 ∧
      ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) ≠ 0 ∧ ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
  intro p fTan fSec
  let xS := shiftPS m (diskSpec Q).xPS
  let yS := shiftPS m (diskSpec Q).yPS
  let zS := shiftPS m (diskSpec Q).zPS
  have hQ_S : qfPoly xS yS zS = 0 := by
    have h := congrArg (shiftPS m) (diskSpec Q).qfPoly_PS; rwa [Stage2.map_qfPoly, map_zero] at h
  have hx0 : PowerSeries.coeff 0 xS = p.1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hy0 : PowerSeries.coeff 0 yS = p.2.1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hz0 : PowerSeries.coeff 0 zS = p.2.2 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  rcases qfPoly_ps_coeff12 xS yS zS hQ_S with ⟨hQ0, hQ1, _⟩
  rw [hx0, hy0, hz0] at hQ0 hQ1
  have hfSec_eq : fSec = PowerSeries.C (ay * p.2.2 - az * p.2.1) * xS +
      PowerSeries.C (az * p.1 - ax * p.2.2) * yS + PowerSeries.C (ax * p.2.1 - ay * p.1) * zS := by
    dsimp only [fSec, secLineV1]
    rw [evalV_PS_linFormV1, map_add, map_add, map_mul, map_mul, map_mul, shiftPS_C, shiftPS_C, shiftPS_C]
  have hfSec1 : PowerSeries.coeff 1 fSec =
      (ay * p.2.2 - az * p.2.1) * PowerSeries.coeff 1 xS +
      (az * p.1 - ax * p.2.2) * PowerSeries.coeff 1 yS +
      (ax * p.2.1 - ay * p.1) * PowerSeries.coeff 1 zS := by
    rw [hfSec_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have heul := euler_qfPoly p.1 p.2.1 p.2.2
  rw [hQ0, mul_zero] at heul
  have hTanC := (tanLine_coeffs_disk Q m).2.2
  cases hch : (diskSpec Q).chart with
  | chartXParamY =>
    rw [hch] at hTanC
    have hxS : xS = 1 := by simp [xS, DiskSpec.xPS, DiskSpec.coordsFromW, hch]
    have hyS : yS = PowerSeries.C (diskSpec Q).y0 + PowerSeries.X + PowerSeries.C (7 * m) := by
      simp only [yS, DiskSpec.yPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
    have hp1 : p.1 = 1 := by rw [← hx0, hxS, PowerSeries.coeff_one]; simp
    have hx1 : PowerSeries.coeff 1 xS = 0 := by rw [hxS, PowerSeries.coeff_one]; simp
    have hy1 : PowerSeries.coeff 1 yS = 1 := by
      rw [hyS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
    rw [hx1, hy1] at hQ1 hfSec1
    have hsec_rel : qfDz p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 fSec =
        ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 := by
      have h1 : qfDz p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 zS = -qfDy p.1 p.2.1 p.2.2 := by linear_combination hQ1
      rw [hfSec1]; rw [hp1] at heul h1 ⊢
      linear_combination (ax * p.2.1 - ay) * h1 - ax * heul
    have h1Q : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) =
        ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul, map_pow] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hTanC
    have h2Q : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) =
        ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hsec_rel
    have hc2_ne : ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1Q; exact hHess_ne h1Q.symm
    have hc1_ne : ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h2Q; exact hLA_ne h2Q.symm
    refine ⟨?_, hc2_ne, hc1_ne⟩
    rw [div_eq_div_iff (pow_ne_zero 2 hc1_ne) (pow_ne_zero 2 hLA_ne)]
    have hsq : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 =
        ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
      linear_combination (congrArg (· ^ 2) h2Q)
    linear_combination ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) * hsq.symm +
      ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 * h1Q
  | chartYParamZ =>
    rw [hch] at hTanC
    have hyS : yS = 1 := by simp [yS, DiskSpec.yPS, DiskSpec.coordsFromW, hch]
    have hzS : zS = PowerSeries.C (diskSpec Q).z0 + PowerSeries.X + PowerSeries.C (7 * m) := by
      simp only [zS, DiskSpec.zPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
    have hp2 : p.2.1 = 1 := by rw [← hy0, hyS, PowerSeries.coeff_one]; simp
    have hy1 : PowerSeries.coeff 1 yS = 0 := by rw [hyS, PowerSeries.coeff_one]; simp
    have hz1 : PowerSeries.coeff 1 zS = 1 := by
      rw [hzS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
    rw [hy1, hz1] at hQ1 hfSec1
    have hsec_rel : qfDx p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 fSec =
        ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 := by
      have h1 : qfDx p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 xS = -qfDz p.1 p.2.1 p.2.2 := by linear_combination hQ1
      rw [hfSec1]; rw [hp2] at heul h1 ⊢
      linear_combination (ay * p.2.2 - az) * h1 - ay * heul
    have h1Q : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) =
        ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul, map_pow] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hTanC
    have h2Q : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) =
        ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hsec_rel
    have hc2_ne : ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1Q; exact hHess_ne h1Q.symm
    have hc1_ne : ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h2Q; exact hLA_ne h2Q.symm
    refine ⟨?_, hc2_ne, hc1_ne⟩
    rw [div_eq_div_iff (pow_ne_zero 2 hc1_ne) (pow_ne_zero 2 hLA_ne)]
    have hsq : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 =
        ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
      linear_combination (congrArg (· ^ 2) h2Q)
    linear_combination ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) * hsq.symm +
      ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 * h1Q
  | chartXParamZ =>
    rw [hch] at hTanC
    have hxS : xS = 1 := by simp [xS, DiskSpec.xPS, DiskSpec.coordsFromW, hch]
    have hzS : zS = PowerSeries.C (diskSpec Q).z0 + PowerSeries.X + PowerSeries.C (7 * m) := by
      simp only [zS, DiskSpec.zPS, DiskSpec.coordsFromW, hch, map_add, shiftPS_C, shiftPS_X]; ring
    have hp1 : p.1 = 1 := by rw [← hx0, hxS, PowerSeries.coeff_one]; simp
    have hx1 : PowerSeries.coeff 1 xS = 0 := by rw [hxS, PowerSeries.coeff_one]; simp
    have hz1 : PowerSeries.coeff 1 zS = 1 := by
      rw [hzS, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C]; simp
    rw [hx1, hz1] at hQ1 hfSec1
    have hsec_rel : qfDy p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 fSec =
        -(ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2) := by
      have h1 : qfDy p.1 p.2.1 p.2.2 * PowerSeries.coeff 1 yS = -qfDz p.1 p.2.1 p.2.2 := by linear_combination hQ1
      rw [hfSec1]; rw [hp1] at heul h1 ⊢
      linear_combination (az - ax * p.2.2) * h1 + ax * heul
    have h1Q : ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) =
        ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul, map_pow] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hTanC
    have h2Q : ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) =
        -((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa [map_mul, map_neg] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hsec_rel
    have hc2_ne : ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1Q; exact hHess_ne h1Q.symm
    have hc1_ne : ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h2Q; exact neg_ne_zero.mpr hLA_ne h2Q.symm
    refine ⟨?_, hc2_ne, hc1_ne⟩
    rw [div_eq_div_iff (pow_ne_zero 2 hc1_ne) (pow_ne_zero 2 hLA_ne)]
    have hsq : ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 =
        ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
      linear_combination (congrArg (· ^ 2) h2Q)
    linear_combination ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) * hsq.symm +
      ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 * h1Q

/-- **Projective-Invariant Tangent-Secant `normRes` Identity** (ALL 3 charts `XY, YZ, XZ`!):
`normRes (Q(m)) (L_tan * L_1 / L_sec(A, Q(m))^2) = qcHessPrim(Q(m)) * L_1(Q(m)) / (L_tan(A))^2`,
cancelling `qcHessPrim` identically against `psi1PrimDen`! -/
theorem normRes_tanLine_div_secLine_sq (Q : Disk11) (m : ℤ_[7]) (ax ay az : ℤ_[7])
    (hLtan : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0)
    (hLsec : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (secLineV1 ax ay az (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0)
    (hL1 : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 (1 : ℤ_[7]) 1 1) ≠ 0)
    (hHess_ne : (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hL1_ne : (((diskParam Q m).1 + (diskParam Q m).2.1 + (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hLA_ne : ((ax * qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 +
      ay * qfDy (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 +
      az * qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (_hch_ne : match (diskSpec Q).chart with
      | .chartXParamY => (qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0
      | .chartYParamZ => (qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0
      | .chartXParamZ => (qfDy (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0) :
    let p := diskParam Q m
    let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2)
    let LsecQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (secLineV1 ax ay az p.1 p.2.1 p.2.2)
    let L1Q := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 (1 : ℤ_[7]) 1 1)
    let u := Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 LtanQ L1Q) (Stage2.mulV_ne_zero hLtan hL1) /
             Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 LsecQ LsecQ) (Stage2.mulV_ne_zero hLsec hLsec)
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val =
      ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) *
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
      ((ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 := by
  intro p LtanQ LsecQ L1Q u
  let fTan := shiftPS m (evalV_PS 1 (tanLineCoordsV1 p.1 p.2.1 p.2.2) Q)
  let fSec := shiftPS m (evalV_PS 1 (secLineV1 ax ay az p.1 p.2.1 p.2.2) Q)
  let fL1 := shiftPS m (evalV_PS 1 (Stage2.linFormV1 (1 : ℤ_[7]) 1 1) Q)
  let xS := shiftPS m (diskSpec Q).xPS
  let yS := shiftPS m (diskSpec Q).yPS
  let zS := shiftPS m (diskSpec Q).zPS
  have hx0 : PowerSeries.coeff 0 xS = p.1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hy0 : PowerSeries.coeff 0 yS = p.2.1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hz0 : PowerSeries.coeff 0 zS = p.2.2 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hfSec0 : PowerSeries.coeff 0 fSec = 0 := by
    have hfSec_eq : fSec = PowerSeries.C (ay * p.2.2 - az * p.2.1) * xS +
        PowerSeries.C (az * p.1 - ax * p.2.2) * yS + PowerSeries.C (ax * p.2.1 - ay * p.1) * zS := by
      dsimp only [fSec, secLineV1]
      rw [evalV_PS_linFormV1, map_add, map_add, map_mul, map_mul, map_mul, shiftPS_C, shiftPS_C, shiftPS_C]
    rw [hfSec_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      hx0, hy0, hz0]; ring
  have hfL1_0 : PowerSeries.coeff 0 fL1 = p.1 + p.2.1 + p.2.2 := by
    have hfL1_eq : fL1 = PowerSeries.C (1 : ℤ_[7]) * xS + PowerSeries.C 1 * yS + PowerSeries.C 1 * zS := by
      dsimp only [fL1]
      rw [evalV_PS_linFormV1, map_add, map_add, map_mul, map_mul, map_mul, shiftPS_C]
    rw [hfL1_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      hx0, hy0, hz0]; ring
  have hTan := tanLine_coeffs_disk Q m
  have hTan01 : ∀ j < 2, PowerSeries.coeff j fTan = 0 := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl; exact hTan.1; exact hTan.2.1
  have hSec01 : ∀ j < 1, PowerSeries.coeff j fSec = 0 := fun j hj => by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact hfSec0
  set qTan := divXPowPS 2 fTan hTan01
  set qSec := divXPowPS 1 fSec hSec01
  have hfTan_fac : fTan = PowerSeries.X ^ 2 * qTan := eq_X_pow_mul_divXPowPS 2 fTan hTan01
  have hfSec_fac : fSec = PowerSeries.X ^ 1 * qSec := eq_X_pow_mul_divXPowPS 1 fSec hSec01
  have hemb_u : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (fTan * fL1)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (fSec * fSec)) := by
    have hmul_eq : ∀ (A B : Stage2.V 1 ℤ_[7]),
        Stage2.mulV 1 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A) (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) B) =
        Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mulV 1 1 A B) := fun A B =>
      (Stage2.mapV_mulV 1 1 (algebraMap ℤ_[7] ℚ_[7]) A B).symm
    have hu_eq : u = Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7])
        (Stage2.mulV 1 1 (tanLineCoordsV1 p.1 p.2.1 p.2.2) (Stage2.linFormV1 1 1 1)))
        (hmul_eq _ _ ▸ Stage2.mulV_ne_zero hLtan hL1) /
      Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7])
        (Stage2.mulV 1 1 (secLineV1 ax ay az p.1 p.2.1 p.2.2) (secLineV1 ax ay az p.1 p.2.1 p.2.2)))
        (hmul_eq _ _ ▸ Stage2.mulV_ne_zero hLsec hLsec) := by
      ext; simp only [u, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0]
      rw [hmul_eq, hmul_eq]
    rw [hu_eq, ptLaurentEmb_toFuncField_div_Z7, evalV_PS_mulV 1 1, evalV_PS_mulV 1 1,
      map_mul (shiftPS m), map_mul (shiftPS m)]
  have hemb_red : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (qTan * fL1)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (qSec * qSec)) := by
    have h1 : fTan * fL1 = PowerSeries.X ^ 2 * (qTan * fL1) := by rw [hfTan_fac]; ring
    have h2 : fSec * fSec = PowerSeries.X ^ 2 * (qSec * qSec) := by rw [hfSec_fac]; ring
    rw [hemb_u, h1, h2]
    exact laurent_cancel_X2 (qTan * fL1) (qSec * qSec)
  have hratio := tan_sec_ratio_disk Q m ax ay az hHess_ne hLA_ne _hch_ne
  let LN := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (qTan * fL1))
  let LD := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (qSec * qSec))
  have hLN0 : LN.coeff 0 = ((PowerSeries.coeff 2 fTan : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] _).coeff ((0 : ℕ) : ℤ) = _
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hfL1_0]
    have hq0 : PowerSeries.coeff 0 qTan = PowerSeries.coeff 2 fTan := by
      dsimp only [qTan]; rw [coeff_divXPowPS, zero_add]
    rw [hq0, map_mul]; rfl
  have hLD0 : LD.coeff 0 = ((PowerSeries.coeff 1 fSec : ℤ_[7]) : ℚ_[7]) ^ 2 := by
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] _).coeff ((0 : ℕ) : ℤ) = _
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hq0 : PowerSeries.coeff 0 qSec = PowerSeries.coeff 1 fSec := by
      dsimp only [qSec]; rw [coeff_divXPowPS, zero_add]
    rw [hq0, map_mul, sq]; rfl
  have hLN_ne0 : LN.coeff 0 ≠ 0 := by rw [hLN0]; exact mul_ne_zero hratio.2.1 hL1_ne
  have hLD_ne0 : LD.coeff 0 ≠ 0 := by rw [hLD0]; exact pow_ne_zero 2 hratio.2.2
  have hLN_ne : LN ≠ 0 := fun h0 => hLN_ne0 (by rw [h0, HahnSeries.coeff_zero])
  have hLD_ne : LD ≠ 0 := fun h0 => hLD_ne0 (by rw [h0, HahnSeries.coeff_zero])
  have hLN_ord : LN.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLN_ne0) (ofPS_order_nonneg _)
  have hLD_ord : LD.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLD_ne0) (ofPS_order_nonneg _)
  have hord_div : (LN / LD).order = 0 := laurent_order_div_zero hLN_ne hLD_ne hLN_ord hLD_ord
  refine ⟨by rw [ordAt_ptPlace_eq_ptLaurentEmb_order, hemb_red, hord_div], ?_⟩
  rw [normRes_ptPlace_eq_ptLaurentEmb_coeff0 Q m u (by rw [hemb_red, hord_div]), hemb_red]
  have hc0_mul : ((LN / LD) * LD).coeff 0 = (LN / LD).coeff 0 * LD.coeff 0 :=
    Stage2.laurent_coeff_zero_mul
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg (div_ne_zero hLN_ne hLD_ne) (le_of_eq hord_div.symm))
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg hLD_ne (le_of_eq hLD_ord.symm))
  have hc0_eq : (LN / LD).coeff 0 = LN.coeff 0 / LD.coeff 0 :=
    eq_div_of_mul_eq hLD_ne0 (by rw [← hc0_mul, div_mul_cancel₀ _ hLD_ne])
  rw [hc0_eq, hLN0, hLD0, mul_div_right_comm, hratio.1, mul_div_right_comm]

/-- **XY-Chart Tangent-Cubic `normRes` Identity** (`V0, V3`):
cancels `qcHessPrim` identically against `psi1PrimDen` even on `V3` where `7 ∣ qcHessPrim`! -/
theorem normRes_tanLine_div_tanCubic_XY (Q : Disk11) (hXY : (diskSpec Q).chart = .chartXParamY) (m : ℤ_[7])
    (fTan3 : Stage2.V 3 ℤ_[7])
    (hLtan : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0)
    (hf3 : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3 ≠ 0)
    (hX2 : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0) ≠ 0)
    (hf0 : PowerSeries.coeff 0 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf1 : PowerSeries.coeff 1 (shiftPS m (evalV_PS 3 fTan3 Q)) = 0)
    (hf2_ne : ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7]) ≠ 0)
    (hDz_ne : (qfDz (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0)
    (hHess_ne : (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0) :
    let p := diskParam Q m
    let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2)
    let X2Q := Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.monToV 2 2 0 0)
    let fQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTan3
    let u := Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 LtanQ X2Q) (Stage2.mulV_ne_zero hLtan hX2) /
             Stage2.toFuncFieldUnit 3 fQ hf3
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val =
      ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) /
      (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 *
       ((PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTan3 Q)) : ℤ_[7]) : ℚ_[7])) := by
  intro p LtanQ X2Q fQ u
  let gTan := shiftPS m (evalV_PS 1 (tanLineCoordsV1 p.1 p.2.1 p.2.2) Q)
  let gF := shiftPS m (evalV_PS 3 fTan3 Q)
  have hTan := tanLine_coeffs_disk Q m
  have hTan2 := hTan.2.2; rw [hXY] at hTan2
  have hX2_ps : evalV_PS 2 (Stage2.monToV 2 2 0 0) Q = 1 := by
    unfold evalV_PS; rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec Q).qfPoly_PS]
    simp [DiskSpec.xPS, DiskSpec.coordsFromW, hXY]
  have hmul_eq : Stage2.mulV 1 2 LtanQ X2Q =
      Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mulV 1 2 (tanLineCoordsV1 p.1 p.2.1 p.2.2) (Stage2.monToV 2 2 0 0)) :=
    (Stage2.mapV_mulV 1 2 (algebraMap ℤ_[7] ℚ_[7]) _ _).symm
  have hps_mul : evalV_PS 3 (Stage2.mulV 1 2 (tanLineCoordsV1 p.1 p.2.1 p.2.2) (Stage2.monToV 2 2 0 0)) Q =
      evalV_PS 1 (tanLineCoordsV1 p.1 p.2.1 p.2.2) Q := by
    rw [evalV_PS_mulV 1 2, hX2_ps, mul_one]
  have hemb : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) gTan) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) gF) := by
    have hu_eq : u = Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7])
        (Stage2.mulV 1 2 (tanLineCoordsV1 p.1 p.2.1 p.2.2) (Stage2.monToV 2 2 0 0)))
        (hmul_eq ▸ Stage2.mulV_ne_zero hLtan hX2) / Stage2.toFuncFieldUnit 3 fQ hf3 := by
      ext; simp only [u, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0]; rw [hmul_eq]
    rw [hu_eq, ptLaurentEmb_toFuncField_div_Z7, hps_mul]
  have hN01 : ∀ j < 2, PowerSeries.coeff j gTan = 0 := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl; exact hTan.1; exact hTan.2.1
  have hD01 : ∀ j < 2, PowerSeries.coeff j gF = 0 := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl; exact hf0; exact hf1
  set qN := divXPowPS 2 gTan hN01
  set qD := divXPowPS 2 gF hD01
  have hX2_ne : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7])) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by
      intro h0; have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff ((1 : ℕ) : ℤ)) h0
      rw [ofPS_coeff_nat, PowerSeries.coeff_X, HahnSeries.coeff_zero] at hc; simp at hc)
  have hemb_red : ptLaurentEmb Q m u.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) qN) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) qD) := by
    have hX2 : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X ^ 2)) =
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7])) ^ 2 := by
      rw [map_pow, PowerSeries.map_X, map_pow]
    rw [hemb, eq_X_pow_mul_divXPowPS 2 gTan hN01, eq_X_pow_mul_divXPowPS 2 gF hD01,
      map_mul, map_mul, map_mul, map_mul, hX2]
    exact mul_div_mul_left _ _ hX2_ne
  let LN := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) qN)
  let LD := HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) qD)
  have hLN0 : LN.coeff 0 = ((PowerSeries.coeff 2 gTan : ℤ_[7]) : ℚ_[7]) := by
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] _).coeff ((0 : ℕ) : ℤ) = _
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, coeff_divXPowPS, zero_add]; rfl
  have hLD0 : LD.coeff 0 = ((PowerSeries.coeff 2 gF : ℤ_[7]) : ℚ_[7]) := by
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] _).coeff ((0 : ℕ) : ℤ) = _
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, coeff_divXPowPS, zero_add]; rfl
  have hTan2Q : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 2 gTan : ℤ_[7]) : ℚ_[7]) =
      ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    simpa [map_mul, map_pow] using congrArg (algebraMap ℤ_[7] ℚ_[7]) hTan2
  have hc2_ne : ((PowerSeries.coeff 2 gTan : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hTan2Q; exact hHess_ne hTan2Q.symm
  have hLN_ne0 : LN.coeff 0 ≠ 0 := hLN0.symm ▸ hc2_ne
  have hLD_ne0 : LD.coeff 0 ≠ 0 := hLD0.symm ▸ hf2_ne
  have hLN_ne : LN ≠ 0 := fun h0 => hLN_ne0 (by rw [h0, HahnSeries.coeff_zero])
  have hLD_ne : LD ≠ 0 := fun h0 => hLD_ne0 (by rw [h0, HahnSeries.coeff_zero])
  have hLN_ord : LN.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLN_ne0) (ofPS_order_nonneg _)
  have hLD_ord : LD.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLD_ne0) (ofPS_order_nonneg _)
  have hord_div : (LN / LD).order = 0 := laurent_order_div_zero hLN_ne hLD_ne hLN_ord hLD_ord
  refine ⟨by rw [ordAt_ptPlace_eq_ptLaurentEmb_order, hemb_red, hord_div], ?_⟩
  rw [normRes_ptPlace_eq_ptLaurentEmb_coeff0 Q m u (by rw [hemb_red, hord_div]), hemb_red]
  have hc0_mul : ((LN / LD) * LD).coeff 0 = (LN / LD).coeff 0 * LD.coeff 0 :=
    Stage2.laurent_coeff_zero_mul
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg (div_ne_zero hLN_ne hLD_ne) (le_of_eq hord_div.symm))
      (Stage2.laurent_coeff_lt_zero_of_order_nonneg hLD_ne (le_of_eq hLD_ord.symm))
  have hc0_eq : (LN / LD).coeff 0 = LN.coeff 0 / LD.coeff 0 :=
    eq_div_of_mul_eq hLD_ne0 (by rw [← hc0_mul, div_mul_cancel₀ _ hLD_ne])
  rw [hc0_eq, hLN0, hLD0]
  have hf2_ne' : ((PowerSeries.coeff 2 gF : ℤ_[7]) : ℚ_[7]) ≠ 0 := hf2_ne
  have hden_ne' : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * ((PowerSeries.coeff 2 gF : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hDz_ne) hf2_ne'
  refine (div_eq_div_iff hf2_ne' hden_ne').mpr ?_
  linear_combination ((PowerSeries.coeff 2 gF : ℤ_[7]) : ℚ_[7]) * hTan2Q

private lemma qcF4Prim_T2_fixed_syzygy_P {R : Type*} [CommRing R] (x y z : R)
    (hQ : qfPoly x y z = 0) (hF4 : qcF4Prim x y z = 0) :
    z ^ 4 * (y - z) * (t2DenW x y z * (y + z) ^ 3 + -(t2E1yw x y z + t2E1w x y z) * (y + z) ^ 2 * (x + y + z) +
      (t2E2yw x y z + qcT2M11w x y z + t2E2w x y z) * (y + z) * (x + y + z) ^ 2 +
      -(t2E3yw x y z + qcT2M12w x y z + qcT2M21w x y z + t2E3w x y z) * (x + y + z) ^ 3) = 0 := by
  have hP : z ^ 4 * (y - z) * (t2DenW x y z * (y + z) ^ 3 - (t2E1yw x y z + t2E1w x y z) * (y + z) ^ 2 * (x + y + z) +
      (t2E2yw x y z + qcT2M11w x y z + t2E2w x y z) * (y + z) * (x + y + z) ^ 2 -
      (t2E3yw x y z + qcT2M12w x y z + qcT2M21w x y z + t2E3w x y z) * (x + y + z) ^ 3) =
    (-34 * x ^ 3 * y ^ 5 + 52 * x ^ 3 * y ^ 4 * z - 151 * x ^ 3 * y ^ 3 * z ^ 2 +
      294 * x ^ 3 * y ^ 2 * z ^ 3 - 390 * x ^ 3 * y * z ^ 4 + 341 * x ^ 3 * z ^ 5 +
      136 * x ^ 2 * y ^ 6 - 208 * x ^ 2 * y ^ 5 * z + 638 * x ^ 2 * y ^ 4 * z ^ 2 -
      1650 * x ^ 2 * y ^ 3 * z ^ 3 + 2382 * x ^ 2 * y ^ 2 * z ^ 4 - 2171 * x ^ 2 * y * z ^ 5 +
      537 * x ^ 2 * z ^ 6 - 68 * x * y ^ 7 - 32 * x * y ^ 6 * z - 196 * x * y ^ 5 * z ^ 2 +
      1508 * x * y ^ 4 * z ^ 3 - 2660 * x * y ^ 3 * z ^ 4 - 86 * x * y ^ 2 * z ^ 5 +
      3976 * x * y * z ^ 6 - 2218 * x * z ^ 7 - 34 * y ^ 8 + 86 * y ^ 7 * z -
      237 * y ^ 6 * z ^ 2 + 953 * y ^ 5 * z ^ 3 - 1764 * y ^ 4 * z ^ 4 + 5238 * y ^ 3 * z ^ 5 -
      2342 * y ^ 2 * z ^ 6 - 2706 * y * z ^ 7 + 694 * z ^ 8) * qfPoly x y z +
    (34 * x ^ 2 * y ^ 5 * z - 52 * x ^ 2 * y ^ 4 * z ^ 2 + 151 * x ^ 2 * y ^ 3 * z ^ 3 -
      294 * x ^ 2 * y ^ 2 * z ^ 4 + 390 * x ^ 2 * y * z ^ 5 - 341 * x ^ 2 * z ^ 6 -
      34 * x * y ^ 7 + 52 * x * y ^ 6 * z - 253 * x * y ^ 5 * z ^ 2 + 416 * x * y ^ 4 * z ^ 3 -
      466 * x * y ^ 3 * z ^ 4 + 773 * x * y ^ 2 * z ^ 5 - 1258 * x * y * z ^ 6 + 1106 * x * z ^ 7 +
      34 * y ^ 8 - 52 * y ^ 7 * z + 253 * y ^ 6 * z ^ 2 - 838 * y ^ 5 * z ^ 3 +
      1626 * y ^ 4 * z ^ 4 - 1799 * y ^ 3 * z ^ 5 + 694 * y ^ 2 * z ^ 6 + 618 * y * z ^ 7 -
      648 * z ^ 8) * qcF4Prim x y z := by
    simp only [t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
      qfPoly, qcF4Prim]; ring
  rw [hQ, hF4, mul_zero, mul_zero, add_zero] at hP
  linear_combination hP

private lemma qcF4Prim_T2_fixed_syzygy_Q {R : Type*} [CommRing R] (x y z : R)
    (hQ : qfPoly x y z = 0) (hF4 : qcF4Prim x y z = 0) :
    z ^ 4 * (y - z) * ((x + y + z) * (t2E1w x y z * (y + z) ^ 2 +
      -(qcT2M11w x y z + 2 * t2E2w x y z) * (y + z) * (x + y + z) +
      (qcT2M12w x y z + 2 * qcT2M21w x y z + 3 * t2E3w x y z) * (x + y + z) ^ 2) -
      z * (3 * t2DenW x y z * (y + z) ^ 2 + 2 * -(t2E1yw x y z + t2E1w x y z) * (y + z) * (x + y + z) +
      (t2E2yw x y z + qcT2M11w x y z + t2E2w x y z) * (x + y + z) ^ 2)) = 0 := by
  have hQQ : z ^ 4 * (y - z) * ((x + y + z) * (t2E1w x y z * (y + z) ^ 2 -
      (qcT2M11w x y z + 2 * t2E2w x y z) * (y + z) * (x + y + z) +
      (qcT2M12w x y z + 2 * qcT2M21w x y z + 3 * t2E3w x y z) * (x + y + z) ^ 2) -
      z * (3 * t2DenW x y z * (y + z) ^ 2 - 2 * (t2E1yw x y z + t2E1w x y z) * (y + z) * (x + y + z) +
      (t2E2yw x y z + qcT2M11w x y z + t2E2w x y z) * (x + y + z) ^ 2)) =
    (-102 * x ^ 3 * y ^ 5 + 641 * x ^ 3 * y ^ 4 * z - 1406 * x ^ 3 * y ^ 3 * z ^ 2 +
      787 * x ^ 3 * y ^ 2 * z ^ 3 + 983 * x ^ 3 * y * z ^ 4 - 951 * x ^ 3 * z ^ 5 +
      408 * x ^ 2 * y ^ 6 - 2436 * x ^ 2 * y ^ 5 * z + 5430 * x ^ 2 * y ^ 4 * z ^ 2 -
      4191 * x ^ 2 * y ^ 3 * z ^ 3 - 1749 * x ^ 2 * y ^ 2 * z ^ 4 + 3345 * x ^ 2 * y * z ^ 5 -
      663 * x ^ 2 * z ^ 6 - 204 * x * y ^ 7 + 490 * x * y ^ 6 * z + 462 * x * y ^ 5 * z ^ 2 -
      783 * x * y ^ 4 * z ^ 3 - 4840 * x * y ^ 3 * z ^ 4 + 15395 * x * y ^ 2 * z ^ 5 -
      16968 * x * y * z ^ 6 + 6352 * x * z ^ 7 - 102 * y ^ 8 + 615 * y ^ 7 * z -
      1597 * y ^ 6 * z ^ 2 + 2618 * y ^ 5 * z ^ 3 - 3934 * y ^ 4 * z ^ 4 + 7044 * y ^ 3 * z ^ 5 -
      15792 * y ^ 2 * z ^ 6 + 13606 * y * z ^ 7 - 2410 * z ^ 8) * qfPoly x y z +
    (102 * x ^ 2 * y ^ 5 * z - 641 * x ^ 2 * y ^ 4 * z ^ 2 + 1406 * x ^ 2 * y ^ 3 * z ^ 3 -
      787 * x ^ 2 * y ^ 2 * z ^ 4 - 983 * x ^ 2 * y * z ^ 5 + 951 * x ^ 2 * z ^ 6 -
      102 * x * y ^ 7 + 641 * x * y ^ 6 * z - 1840 * x * y ^ 5 * z ^ 2 + 2904 * x * y ^ 4 * z ^ 3 -
      2192 * x * y ^ 3 * z ^ 4 - 1410 * x * y ^ 2 * z ^ 5 + 5109 * x * y * z ^ 6 - 3254 * x * z ^ 7 +
      102 * y ^ 8 - 513 * y ^ 7 * z + 1288 * y ^ 6 * z ^ 2 - 2458 * y ^ 5 * z ^ 3 +
      3593 * y ^ 4 * z ^ 4 - 4528 * y ^ 3 * z ^ 5 + 5876 * y ^ 2 * z ^ 6 - 5732 * y * z ^ 7 +
      2420 * z ^ 8) * qcF4Prim x y z := by
    simp only [t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, qcT2M12w, qcT2M21w, t2E3w,
      qfPoly, qcF4Prim]; ring
  rw [hQ, hF4, mul_zero, mul_zero, add_zero] at hQQ
  linear_combination hQQ

/-- Exact `T₂` `lam = 1` fixed-point syzygy for `qcF4Prim` (`P_val` and `Q_val` at `w = (y+z)/(x+y+z)`),
proving `evalV 3 (fA_T2(m_*)) (V1(m_*)) = 0` at the unique root `m_*` of `qcF4Prim(V1)`! -/
theorem qcF4Prim_T2_fixed_syzygy {R : Type*} [CommRing R] (x y z : R)
    (hQ : qfPoly x y z = 0) (hF4 : qcF4Prim x y z = 0) :
    let W := x + y + z; let wt := y + z
    let den := t2DenW x y z
    let c2 := -(t2E1yw x y z + t2E1w x y z)
    let c1 := t2E2yw x y z + qcT2M11w x y z + t2E2w x y z
    let c0 := -(t2E3yw x y z + qcT2M12w x y z + qcT2M21w x y z + t2E3w x y z)
    let q2 := t2E1w x y z
    let q1 := -(qcT2M11w x y z + 2 * t2E2w x y z)
    let q0 := qcT2M12w x y z + 2 * qcT2M21w x y z + 3 * t2E3w x y z
    z ^ 4 * (y - z) * (den * wt ^ 3 + c2 * wt ^ 2 * W + c1 * wt * W ^ 2 + c0 * W ^ 3) = 0 ∧
    z ^ 4 * (y - z) * (W * (q2 * wt ^ 2 + q1 * wt * W + q0 * W ^ 2) -
      z * (3 * den * wt ^ 2 + 2 * c2 * wt * W + c1 * W ^ 2)) = 0 :=
  ⟨qcF4Prim_T2_fixed_syzygy_P x y z hQ hF4, qcF4Prim_T2_fixed_syzygy_Q x y z hQ hF4⟩


end BdmtvSplitCartan13.Stage4
