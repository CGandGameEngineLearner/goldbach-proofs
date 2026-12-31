import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalReadoutSpec
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindRecip

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Readout & Mod-`7^5` Evaluation Bridge

Certified readout lifting (`readout_lift_mod5`), combined 14-flip + dual-readout result
(`ChainReadoutResult`, `chainReadoutResult_of_certs`), all 9 verified `ModBiv4` bidifferentials
on `{P1, P2, P3} × {V0, V1, V2}`, and computable mod-`7^5` formulas for `log7Pic0` and `h7Loc`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

/-! ## Section 3: Certified Readout Lifting (`readout_lift_mod5`) and `ChainReadoutResult` -/

/-- Mod-7 vector of `u0^2 = (X + Y + Z)^4` in `V 4 (ZMod 7)`. -/
def u0_sq_list7 : List ℕ := [1, 4, 3, 5, 4, 0, 5, 4, 0, 1, 4, 2, 2, 4]

private theorem u0_sq_ZMod7_eq :
    Stage2.mulV 2 2 (Stage2.u0_conic (ZMod 7)) (Stage2.u0_conic (ZMod 7)) =
      vecOfFin 4 fun i => ((u0_sq_list7.getD i.1 0 : ℕ) : ZMod 7) := by
  decide +kernel

/-- Pure-`Nat` certificate lifting the unique readout quartic `f_W ∈ homSpace 4 E_norm ∩ homSpace 4 S5`. -/
structure ReadoutCert where
  cU0Sq : List ℕ
  alpha5 : List ℕ
  rows5 : List ℕ
  piv5 : List ℕ
  free1 : ℕ
  inv5_7 : List (List ℕ)
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ

def ReadoutCert.fW_5 (B_norm_5 : List (List ℕ)) (rc : ReadoutCert) : List ℕ :=
  linCombMod M5 14 rc.alpha5 B_norm_5

/-- Mod-7 dual-number evaluation of a degree-4 list `f5` along `diskSpec Q`. -/
def evalDualZ7_4 (f5 : List ℕ) (Q : Disk11) : DualZ7 :=
  Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom
    (vecOfFin 4 fun i => ((f5.getD i.1 0 : ℕ) : ZMod 7)))
    (modSer5ToDualZ7 (diskX5 Q)) (modSer5ToDualZ7 (diskY5 Q)) (modSer5ToDualZ7 (diskZ5 Q))

/-- Mod-`7^5` series evaluation of a degree-`d` list `L5` along `diskSpec Q`. -/
def evalListModSer5 (d : ℕ) (L5 : List ℕ) (Q : Disk11) : ModSer5 :=
  Stage2.evalV d (Stage2.mapV d modSer5OfConstHom
    (vecOfFin d fun i => (L5.getD i.1 0 : ZMod (7 ^ 5))))
    (diskX5 Q) (diskY5 Q) (diskZ5 Q)

private theorem list_map_mod7_getD (L : List (List ℕ)) (r j : ℕ) :
    ((((L.map fun row => row.map fun x => Nat.mod x 7).getD r []).getD j 0 : ℕ) : ZMod 7) =
      (((L.getD r []).getD j 0 : ℕ) : ZMod 7) := by
  by_cases hr : r < L.length
  · have hgetR : L.getD r [] = L[r] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    have hmapR : (L.map fun row => row.map fun x => Nat.mod x 7).getD r [] =
        (L.getD r []).map fun x => Nat.mod x 7 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr,
        Option.map_some, Option.getD_some, hgetR]
    rw [hmapR]
    by_cases hj : j < (L.getD r []).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some, natCast_natMod_zmod]
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    · have hle : (L.getD r []).length ≤ j := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hle,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl
  · have hle : L.length ≤ r := by omega
    have hmapR : (L.map fun row => row.map fun x => Nat.mod x 7).getD r [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hle]; rfl
    have hgetR : L.getD r [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl
    rw [hmapR, hgetR]

def ReadoutCert.check (sc : ReadoutSpecCert) (B_norm_5 : List (List ℕ)) (rc : ReadoutCert) : Bool :=
  checkIndexPartition 5 1 6 rc.piv5 [rc.free1] &&
  (rc.rows5.length == 5) && (rc.rows5.all fun r => decide (r < 24)) &&
  (rc.alpha5.length == 6) && (rc.cU0Sq.length == 6) &&
  decide (0 < rc.c0 && rc.c0 < 7 ^ 4) &&
  decide (0 < rc.c1 && rc.c1 < 7 ^ 4) &&
  decide (0 < rc.c2 && rc.c2 < 7 ^ 4) &&
  (Nat.mod (rc.alpha5.getD rc.free1 0) M5 == 1) &&
  (let B7 := B_norm_5.map fun row => row.map fun x => Nat.mod x 7
   let comb7 := linCombMod 7 14 rc.cU0Sq B7
   (List.range 14).all fun i => comb7.getD i 0 == u0_sq_list7.getD i 0) &&
  (let K6 := sc.K6_list
   let f5 := rc.fW_5 B_norm_5
   ((List.range 3).all fun a =>
     let v := mulSpec42.mulMod M5 f5 (sc.W_B3_5.getD a [])
     (List.range 8).all fun s =>
       let rowK := K6.getD s []
       let rhs := Nat.mod ((List.range 14).foldl
         (fun acc k => acc + rowK.getD k 0 * v.getD (sc.piv6_14.getD k 0) 0) 0) M5
       Nat.mod (v.getD (sc.rest6_8.getD s 0) 0) M5 == rhs) &&
   (let K6_7 := K6.map fun row => row.map fun x => Nat.mod x 7
    let cols42 := (List.range 3).map fun a =>
      let wa7 := (sc.W_B3_5.getD a []).map fun x => Nat.mod x 7
      (List.range 5).map fun jIdx =>
        let bj7 := (B_norm_5.getD (rc.piv5.getD jIdx 0) []).map fun x => Nat.mod x 7
        mulSpec42.mulMod 7 bj7 wa7
    let A5_7 := (List.range 5).map fun iIdx =>
      let rowId := rc.rows5.getD iIdx 0
      let a := Nat.div rowId 8
      let s := Nat.mod rowId 8
      let rowK := K6_7.getD s []
      let colsA := cols42.getD a []
      (List.range 5).map fun jIdx =>
        let v := colsA.getD jIdx []
        let lhs := v.getD (sc.rest6_8.getD s 0) 0
        let rhs := Nat.mod ((List.range 14).foldl
          (fun acc k => acc + rowK.getD k 0 * v.getD (sc.piv6_14.getD k 0) 0) 0) 7
        Nat.mod (lhs + 7 - rhs) 7
    checkMatMulId 7 5 A5_7 rc.inv5_7))

/-- **Certified Readout Quartic Lifting Theorem (`readout_lift_mod5`)**:
Lifts `f_W ∈ homSpace 4 E_norm ∩ homSpace 4 S5`, finds its 3 Hensel readout roots `m0, m1, m2`,
and proves `E_norm - D0_Q7 = tinyDiv [(T.q0, 0, m0), (T.q1, 0, m1), (T.q2, 0, m2)] + divFuncRaw (f_W / (u0 * qRef))`! -/
theorem readout_lift_mod5 {sc : ReadoutSpecCert} (spec : ReadoutSpec sc)
    {E_norm : Stage2.Div ℚ_[7]} (hE_nn : 0 ≤ E_norm) (hE_deg : Stage2.degDiv E_norm = 8)
    (b_norm : Fin 6 → Stage2.V 4 ℤ_[7])
    (hb_span : Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (b_norm r)) =
      Stage2.homSpace 4 E_norm)
    (B_norm_5 : List (List ℕ))
    (hb5 : ∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
      PadicInt.toZModPow 5 (finOfVec 4 (b_norm r) i) = ((B_norm_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)))
    (rc : ReadoutCert) (hchk : rc.check sc B_norm_5 = true)
    (hdual0 : (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q0).c0 = 0 ∧ (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q0).c1 ≠ 0)
    (hdual1 : (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q1).c0 = 0 ∧ (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q1).c1 ≠ 0)
    (hdual2 : (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q2).c0 = 0 ∧ (evalDualZ7_4 (rc.fW_5 B_norm_5) sc.T.q2).c1 ≠ 0)
    (hroot0 : evalModSer5AtSevenMul (evalListModSer5 4 (rc.fW_5 B_norm_5) sc.T.q0) (rc.c0 : ZMod (7 ^ 5)) = 0)
    (hroot1 : evalModSer5AtSevenMul (evalListModSer5 4 (rc.fW_5 B_norm_5) sc.T.q1) (rc.c1 : ZMod (7 ^ 5)) = 0)
    (hroot2 : evalModSer5AtSevenMul (evalListModSer5 4 (rc.fW_5 B_norm_5) sc.T.q2) (rc.c2 : ZMod (7 ^ 5)) = 0) :
    ∃ (fW : Stage2.V 4 ℤ_[7]) (hfW_ne : Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fW ≠ 0)
      (m0 m1 m2 : ℤ_[7]),
      (∀ i : Fin (Stage2.reducedMonList 4).length,
        PadicInt.toZModPow 5 (finOfVec 4 fW i) = ((rc.fW_5 B_norm_5).getD i.1 0 : ZMod (7 ^ 5))) ∧
      PadicInt.toZModPow 4 m0 = (rc.c0 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m1 = (rc.c1 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m2 = (rc.c2 : ZMod (7 ^ 4)) ∧
      E_norm - D0_Q7 = tinyDiv [(sc.T.q0, 0, m0), (sc.T.q1, 0, m1), (sc.T.q2, 0, m2)] +
        Stage2.divFuncRaw (
          Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fW) hfW_ne /
          Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
            (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) spec.qRef))
            (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero spec.hq_ne)) := by
  have hlen2 : (Stage2.reducedMonList 2).length = 6 := by decide
  have hlen4 : (Stage2.reducedMonList 4).length = 14 := by decide
  have hlen6 : (Stage2.reducedMonList 6).length = 22 := by decide
  unfold ReadoutCert.check at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpart5, hr5_len⟩, hr5_lt⟩, ha5_len⟩, hcU_len⟩, hc0_b⟩, hc1_b⟩, hc2_b⟩, ha_free1⟩, hu0sq_chk⟩, ⟨hRO_ker_chk, hA5_id⟩⟩
  simp only [List.all_eq_true, decide_eq_true_eq] at hr5_lt
  obtain ⟨e5, he5_inl, he5_inr⟩ := exists_equiv_of_checkIndexPartition hpart5
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 : ZMod (7 ^ 5) →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
  -- Build the `24 × 6` readout matrix `M_RO` over `ℤ_[7]`!
  let M_RO : Matrix (Fin 24) (Fin 6) ℤ_[7] := Matrix.of fun row r =>
    let a : Fin 3 := ⟨row.1 / 8, by omega⟩
    let s : Fin 8 := ⟨Nat.mod row.1 8, Nat.mod_lt _ (by decide)⟩
    (spec.C6_Z7 *ᵥ fun t : Fin 22 => finOfVec 6 (Stage2.mulV 4 2 (b_norm r) (spec.wB3 a)) (t.cast hlen6.symm)) s
  have hMRO_apply : ∀ {R : Type} [CommRing R] (ψ : ℤ_[7] →+* R) (α : Fin 6 → R) (a : Fin 3) (s : Fin 8),
      (M_RO.map ψ *ᵥ α) ⟨a.1 * 8 + s.1, by omega⟩ =
        (spec.C6_Z7.map ψ *ᵥ fun t : Fin 22 =>
          finOfVec 6 (Stage2.mulV 4 2 (∑ r : Fin 6, α r • Stage2.mapV 4 ψ (b_norm r))
            (Stage2.mapV 2 ψ (spec.wB3 a))) (t.cast hlen6.symm)) s := by
    intro R _ ψ α a s
    have ha_div : (a.1 * 8 + s.1) / 8 = a.1 := by omega
    have hs_mod : Nat.mod (a.1 * 8 + s.1) 8 = s.1 := nat_add_mul_mod a.1 s.1 8 s.2
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      M_RO, Matrix.of_apply, ha_div, hs_mod, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, finOfVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmv := mapV_mulV_fin 4 2 ψ (b_norm r) (spec.wB3 a) (t.cast hlen6.symm)
    simp only [finOfVec] at hmv; rw [hmv]; ring
  -- Check `1 ≤ finrank ker(M_RO_Q7)` since `E_norm + S5` has degree `8 + 5 = 13`, so `homSpace 4 (E_norm + S5)` has `dim ≥ 16 - 13 + 1 - 3 = 1`!
  have hdim_RO : 1 ≤ Module.finrank ℚ_[7] (LinearMap.ker (M_RO.map φQ).mulVecLin) := by
    let S5 := Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne - sc.T.divQ7 0 0 0
    have hS5_deg : Stage2.degDiv S5 = 5 := by
      simp only [S5, map_sub, Stage2.degDiv_divHom, sc.T.degDiv_divQ7]; norm_num
    have hdim_ES : 1 ≤ Module.finrank ℚ_[7] (Stage2.homSpace 4 (E_norm + S5)) := by
      have hrr := Stage2.finrank_homSpace_ge 4 (by omega) (add_nonneg hE_nn spec.S5_nn)
      dsimp only [S5, φQ] at hS5_deg
      rw [map_add, hE_deg, hS5_deg] at hrr
      have hrr' : 1 ≤ (Module.finrank ℚ_[7] (Stage2.homSpace 4 (E_norm + S5)) : ℤ) := by
        dsimp only [S5, φQ]; omega
      exact Int.ofNat_le.mp hrr'
    have hne_bot : Stage2.homSpace 4 (E_norm + S5) ≠ ⊥ := fun h0 => by
      rw [h0, finrank_bot] at hdim_ES; omega
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hv0_E : v0 ∈ Stage2.homSpace 4 E_norm := fun h0 =>
      (le_add_of_nonneg_right spec.S5_nn).trans (hv0_mem h0)
    rw [← hb_span, Submodule.mem_span_range_iff_exists_fun] at hv0_E
    rcases hv0_E with ⟨α0, hα0⟩
    have hα0_ne : α0 ≠ 0 := fun h0 => hv0_ne (by rw [← hα0, h0]; simp)
    have hα0_ker : α0 ∈ LinearMap.ker (M_RO.map φQ).mulVecLin := by
      change M_RO.map φQ *ᵥ α0 = 0
      ext row
      let a : Fin 3 := ⟨row.1 / 8, by omega⟩
      let s : Fin 8 := ⟨Nat.mod row.1 8, Nat.mod_lt _ (by decide)⟩
      have hrow_eq : row = ⟨a.1 * 8 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 8).symm
      rw [hrow_eq, hMRO_apply φQ α0 a s, hα0]
      let eV6 : Stage2.V 6 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 22 → ℚ_[7]) :=
        (finEquivV 6 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen6.symm))
      have hmul_mem : Stage2.mulV 4 2 v0 (Stage2.mapV 2 φQ (spec.wB3 a)) ∈
          Stage2.principalMulRight 4 2 (Stage2.mapV 2 φQ spec.qRef) := by
        by_cases hwa0 : Stage2.mapV 2 φQ (spec.wB3 a) = 0
        · rw [hwa0, map_zero]; exact Submodule.zero_mem _
        · have hwa_mem : Stage2.mapV 2 φQ (spec.wB3 a) ∈ Stage2.homSpace 2 (sc.T.divQ7 0 0 0) := by
            rw [← spec.wB3_span]; exact Submodule.subset_span ⟨a, rfl⟩
          have hvw_ne : Stage2.mulV 4 2 v0 (Stage2.mapV 2 φQ (spec.wB3 a)) ≠ 0 :=
            Stage2.mulV_ne_zero hv0_ne hwa0
          have hge_q : Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne ≤
              Stage2.divHom 6 (Stage2.mulV 4 2 v0 (Stage2.mapV 2 φQ (spec.wB3 a))) hvw_ne := by
            rw [Stage2.divHom_mulV 4 2 v0 _ hv0_ne hwa0 hvw_ne]
            have h1 := hv0_mem hv0_ne
            have h2 := hwa_mem hwa0
            have h3 : Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne ≤
                (E_norm + S5) + sc.T.divQ7 0 0 0 := by
              have : (E_norm + S5) + sc.T.divQ7 0 0 0 =
                  E_norm + Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne := by
                simp only [S5]; abel
              rw [this]; exact le_add_of_nonneg_left hE_nn
            exact h3.trans (add_le_add h1 h2)
          have hmem_rr : Stage2.toFuncField 6 (Stage2.mulV 4 2 v0 (Stage2.mapV 2 φQ (spec.wB3 a))) /
              Stage2.toFuncField 2 (Stage2.mapV 2 φQ spec.qRef) ∈ Stage2.rrSpace (4 • Stage2.H_Z ℚ_[7]) := by
            intro h0 p
            have hu : Units.mk0 _ h0 = Stage2.toFuncFieldUnit 6 _ hvw_ne / Stage2.toFuncFieldUnit 2 _ spec.hq_ne := by
              ext; rfl
            rw [hu, Stage2.ordAt_div]
            have hp := hge_q p
            dsimp only [φQ] at hp ⊢
            simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
              nsmul_eq_mul] at hp ⊢
            omega
          obtain ⟨g, hg⟩ := Stage2.toFuncField_surj_rrSpace 4 hmem_rr
          refine ⟨g, ?_⟩
          apply Stage2.toFuncField_injective 6
          rw [LinearMap.flip_apply, Stage2.toFuncField_mulV 4 2, hg]
          exact div_mul_cancel₀ _ (Stage2.toFuncFieldUnit 2 _ spec.hq_ne).ne_zero
      have hker_mem : eV6 (Stage2.mulV 4 2 v0 (Stage2.mapV 2 φQ (spec.wB3 a))) ∈
          LinearMap.ker (spec.C6_Z7.map φQ).mulVecLin := by
        rw [spec.hC6_ker]; exact Submodule.mem_map_of_mem hmul_mem
      exact congrFun hker_mem s
    have hsp : Submodule.span ℚ_[7] {α0} ≤ LinearMap.ker (M_RO.map φQ).mulVecLin := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hα0_ker
    have h1 : Module.finrank ℚ_[7] (Submodule.span ℚ_[7] {α0}) = 1 := finrank_span_singleton hα0_ne
    exact h1 ▸ Submodule.finrank_mono hsp
  -- Check `5 × 5` submatrix invertible mod 7
  let pivR5 : Fin 5 → Fin 24 := fun i =>
    ⟨rc.rows5.getD i.1 0, hr5_lt _ (by
      have hi : i.1 < rc.rows5.length := by rw [hr5_len]; exact i.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi)⟩
  have hA5_eq : (M_RO.submatrix pivR5 (e5 ∘ Sum.inl)).map φ7 =
      matOfRows 7 5 5
        (let K6_7 := sc.K6_list.map fun row => row.map fun x => Nat.mod x 7
         let cols42 := (List.range 3).map fun a =>
           let wa7 := (sc.W_B3_5.getD a []).map fun x => Nat.mod x 7
           (List.range 5).map fun jIdx =>
             let bj7 := (B_norm_5.getD (rc.piv5.getD jIdx 0) []).map fun x => Nat.mod x 7
             mulSpec42.mulMod 7 bj7 wa7
         (List.range 5).map fun iIdx =>
           let rowId := rc.rows5.getD iIdx 0
           let a := Nat.div rowId 8
           let s := Nat.mod rowId 8
           let rowK := K6_7.getD s []
           let colsA := cols42.getD a []
           (List.range 5).map fun jIdx =>
             let v := colsA.getD jIdx []
             let lhs := v.getD (sc.rest6_8.getD s 0) 0
             let rhs := Nat.mod ((List.range 14).foldl
               (fun acc k => acc + rowK.getD k 0 * v.getD (sc.piv6_14.getD k 0) 0) 0) 7
             Nat.mod (lhs + 7 - rhs) 7) := by
    ext iIdx jIdx
    set rowId := rc.rows5.getD iIdx.1 0
    have hrowId_lt : rowId < 24 := (pivR5 iIdx).2
    let a : Fin 3 := ⟨rowId / 8, by omega⟩
    let s : Fin 8 := ⟨Nat.mod rowId 8, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : pivR5 iIdx = ⟨a.1 * 8 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq rowId 8).symm
    have hlhs : (M_RO.submatrix pivR5 (e5 ∘ Sum.inl)).map φ7 iIdx jIdx =
        (spec.C6_Z7.map φ7 *ᵥ fun t : Fin 22 =>
          finOfVec 6 (Stage2.mulV 4 2 (Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))))
            (Stage2.mapV 2 φ7 (spec.wB3 a))) (t.cast hlen6.symm)) s := by
      let ej : Fin 6 → ZMod 7 := Pi.single (e5 (Sum.inl jIdx)) 1
      have h1 : (M_RO.submatrix pivR5 (e5 ∘ Sum.inl)).map φ7 iIdx jIdx =
          (M_RO.map φ7 *ᵥ ej) (pivR5 iIdx) := by
        simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, hrow_eq, hMRO_apply φ7 ej a s]
      have hsum_single : (∑ r : Fin 6, ej r • Stage2.mapV 4 φ7 (b_norm r)) =
          Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))) := by
        simp [ej, Pi.single_apply]
      rw [hsum_single]
    rw [hlhs]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Equiv.sum_comp spec.e6, Fintype.sum_sum_type]
    let wa7 := (sc.W_B3_5.getD a.1 []).map fun x => Nat.mod x 7
    let bj7 := (B_norm_5.getD (rc.piv5.getD jIdx.1 0) []).map fun x => Nat.mod x 7
    have hmap7_list : ∀ {d : ℕ} (v : Stage2.V d ℤ_[7]) (L : List ℕ),
        (∀ i : Fin (Stage2.reducedMonList d).length, φ5 (finOfVec d v i) = (L.getD i.1 0 : ZMod (7 ^ 5))) →
        Stage2.mapV d φ7 v = vecOfFin d fun i => (((L.map fun x => Nat.mod x 7).getD i.1 0 : ℕ) : ZMod 7) := by
      intro d v L hL; ext m
      simp only [Stage2.mapV, vecOfFin]
      rw [← cast57_toZModPow5]
      have hm := hL (Stage2.reducedMonEquivFin d m)
      simp only [finOfVec, Equiv.symm_apply_apply] at hm
      rw [hm, map_natCast]
      by_cases hj : (Stage2.reducedMonEquivFin d m).1 < L.length
      · conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          Option.map_some, Option.getD_some, natCast_natMod_zmod]
        conv_lhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      · have hle : L.length ≤ (Stage2.reducedMonEquivFin d m).1 := by omega
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hle]
        conv_lhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
        rfl
    have hv_eq : ∀ t : Fin 22,
        finOfVec 6 (Stage2.mulV 4 2 (Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))))
          (Stage2.mapV 2 φ7 (spec.wB3 a))) (t.cast hlen6.symm) =
        ((mulSpec42.mulMod 7 bj7 wa7).getD t.1 0 : ZMod 7) := fun t => by
      have hb7 := hmap7_list (b_norm (e5 (Sum.inl jIdx))) (B_norm_5.getD (rc.piv5.getD jIdx.1 0) [])
        (fun i => by rw [← he5_inl jIdx]; exact hb5 (e5 (Sum.inl jIdx)) i)
      have hw7 := hmap7_list (spec.wB3 a) (sc.W_B3_5.getD a.1 []) (spec.wB3_mod5 a)
      rw [hb7, hw7]
      exact mulSpec42_eq (M := 7) (by decide) bj7 wa7 t hlen6
    have hK6_7 : ∀ (s' : Fin 8) (k : Fin 14),
        φ7 (spec.K6_Z7 s' k) = ((sc.K6_list.getD s'.1 []).getD k.1 0 : ZMod 7) := fun s' k => by
      rw [← cast57_toZModPow5]
      have h5 := congrFun (congrFun spec.hK6_mod5 s') k
      simp only [Matrix.map_apply, matOfRows, Matrix.of_apply] at h5
      rw [h5, map_natCast]
    have hsum_inl : (∑ k : Fin 14, φ7 (spec.C6_Z7 s (spec.e6 (Sum.inl k))) *
        finOfVec 6 (Stage2.mulV 4 2 (Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))))
          (Stage2.mapV 2 φ7 (spec.wB3 a))) ((spec.e6 (Sum.inl k)).cast hlen6.symm)) =
        -(∑ k : Fin 14, ((sc.K6_list.getD s.1 []).getD k.1 0 : ZMod 7) *
          ((mulSpec42.mulMod 7 bj7 wa7).getD (sc.piv6_14.getD k.1 0) 0 : ZMod 7)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [spec.hC6_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK6_7, hv_eq, spec.he6_inl k]
    have hsum_inr : (∑ s' : Fin 8, φ7 (spec.C6_Z7 s (spec.e6 (Sum.inr s'))) *
        finOfVec 6 (Stage2.mulV 4 2 (Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))))
          (Stage2.mapV 2 φ7 (spec.wB3 a))) ((spec.e6 (Sum.inr s')).cast hlen6.symm)) =
        ((mulSpec42.mulMod 7 bj7 wa7).getD (sc.rest6_8.getD s.1 0) 0 : ZMod 7) := by
      have hterm : ∀ s' : Fin 8, φ7 (spec.C6_Z7 s (spec.e6 (Sum.inr s'))) *
          finOfVec 6 (Stage2.mulV 4 2 (Stage2.mapV 4 φ7 (b_norm (e5 (Sum.inl jIdx))))
            (Stage2.mapV 2 φ7 (spec.wB3 a))) ((spec.e6 (Sum.inr s')).cast hlen6.symm) =
          if s = s' then ((mulSpec42.mulMod 7 bj7 wa7).getD (sc.rest6_8.getD s'.1 0) 0 : ZMod 7) else 0 := fun s' => by
        simp only [spec.hC6_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · subst hss; simp only [↓reduceIte, map_one, one_mul, hv_eq, spec.he6_inr s]
        · simp [hss]
      simp_rw [hterm]; simp
    rw [hsum_inl, hsum_inr]
    have hK6_len : sc.K6_list.length = 8 := by simp [ReadoutSpecCert.K6_list, matMulMod]
    have hK6_row_len : ∀ s' : Fin 8, (sc.K6_list.getD s'.1 []).length = 14 := fun s' => by
      simp [ReadoutSpecCert.K6_list, matMulMod, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hK6_7_get : ∀ k : Fin 14,
        ((sc.K6_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k.1 0 =
        Nat.mod ((sc.K6_list.getD s.1 []).getD k.1 0) 7 := fun k => by
      have hs' : s.1 < sc.K6_list.length := by rw [hK6_len]; exact s.2
      have hk' : k.1 < (sc.K6_list.getD s.1 []).length := by rw [hK6_row_len s]; exact k.2
      have hget : sc.K6_list.getD s.1 [] = sc.K6_list[s.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
      conv_lhs =>
        rw [List.getD_eq_getElem?_getD]
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs',
          Option.map_some, Option.getD_some, ← hget]
      rw [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some]
      conv_rhs =>
        arg 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    have hrhs_unfold :
        matOfRows 7 5 5
          (let K6_7 := sc.K6_list.map fun row => row.map fun x => Nat.mod x 7
           let cols42 := (List.range 3).map fun a' =>
             let wa7' := (sc.W_B3_5.getD a' []).map fun x => Nat.mod x 7
             (List.range 5).map fun j' =>
               let bj7' := (B_norm_5.getD (rc.piv5.getD j' 0) []).map fun x => Nat.mod x 7
               mulSpec42.mulMod 7 bj7' wa7'
           (List.range 5).map fun i' =>
             let rowId' := rc.rows5.getD i' 0
             let a' := Nat.div rowId' 8
             let s' := Nat.mod rowId' 8
             let rowK := K6_7.getD s' []
             let colsA := cols42.getD a' []
             (List.range 5).map fun j' =>
               let v := colsA.getD j' []
               let lhs := v.getD (sc.rest6_8.getD s' 0) 0
               let rhs := Nat.mod ((List.range 14).foldl
                 (fun acc k => acc + rowK.getD k 0 * v.getD (sc.piv6_14.getD k 0) 0) 0) 7
               Nat.mod (lhs + 7 - rhs) 7) iIdx jIdx =
        ((Nat.mod ((mulSpec42.mulMod 7 bj7 wa7).getD (sc.rest6_8.getD s.1 0) 0 + 7 -
          Nat.mod ((List.range 14).foldl (fun acc k =>
            acc + ((sc.K6_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k 0 *
              (mulSpec42.mulMod 7 bj7 wa7).getD (sc.piv6_14.getD k 0) 0) 0) 7) 7 : ℕ) : ZMod 7) := by
      have ha_val : Nat.div rowId 8 = a.1 := rfl
      have hs_val : Nat.mod rowId 8 = s.1 := rfl
      simp only [matOfRows, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range iIdx.2, List.getElem?_range jIdx.2, Option.map_some, Option.getD_some]
      simp only [show rc.rows5[iIdx.1]?.getD 0 = rowId from rfl, ha_val, hs_val, wa7, bj7,
        List.getElem?_map, List.getElem?_range a.2, List.getElem?_range jIdx.2,
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
    rw [hrhs_unfold, natCast_natMod_zmod]
    set rhsN := Nat.mod ((List.range 14).foldl (fun acc k =>
      acc + ((sc.K6_list.map fun row => row.map fun x => Nat.mod x 7).getD s.1 []).getD k 0 *
        (mulSpec42.mulMod 7 bj7 wa7).getD (sc.piv6_14.getD k 0) 0) 0) 7
    have hrhs_le : rhsN ≤ 7 := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have hrhs_eq : (rhsN : ZMod 7) = ∑ k : Fin 14, ((sc.K6_list.getD s.1 []).getD k.1 0 : ZMod 7) *
        ((mulSpec42.mulMod 7 bj7 wa7).getD (sc.piv6_14.getD k.1 0) 0 : ZMod 7) := by
      simp only [rhsN, natCast_natMod_zmod, foldl_range_natCast]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, hK6_7_get k, natCast_natMod_zmod]
    rw [hrhs_eq]; ring
  have hA5_unit : IsUnit (M_RO.submatrix pivR5 (e5 ∘ Sum.inl)).det :=
    isUnit_det_of_mod7_inv _ (matOfRows 7 5 5 rc.inv5_7)
      (by rw [hA5_eq]; exact checkMatMulId_sound _ _ hA5_id)
  -- Check `M_RO_5 *ᵥ α_cert = 0` and `α_cert[free1] = 1`
  let α_cert : Fin 1 → (Fin 6 → ZMod (7 ^ 5)) := fun _ r => (rc.alpha5.getD r.1 0 : ZMod (7 ^ 5))
  have hα_ker5 : ∀ i : Fin 1, M_RO.map φ5 *ᵥ α_cert i = 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hRO_ker_chk
    intro _; ext row
    let a : Fin 3 := ⟨row.1 / 8, by omega⟩
    let s : Fin 8 := ⟨Nat.mod row.1 8, Nat.mod_lt _ (by decide)⟩
    have hrow_eq : row = ⟨a.1 * 8 + s.1, by omega⟩ := Fin.ext (nat_div_add_mod_eq row.1 8).symm
    rw [hrow_eq, hMRO_apply φ5 (α_cert 0) a s]
    have hfW_sum : (∑ r : Fin 6, α_cert 0 r • Stage2.mapV 4 φ5 (b_norm r)) =
        vecOfFin 4 fun i => (((rc.fW_5 B_norm_5).getD i.1 0 : ℕ) : ZMod (7 ^ 5)) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, α_cert, vecOfFin]
      have hlin := linCombMod_getD_zmod (M := 7 ^ 5) (n := 14) rc.alpha5 B_norm_5
        ((Stage2.reducedMonEquivFin 4 m).cast hlen4)
      simp only [Fin.val_cast] at hlin
      rw [ReadoutCert.fW_5, M5_eq_pow, hlin]
      refine Fintype.sum_equiv (finCongr ha5_len.symm) _ _ fun r => ?_
      simp only [finCongr_apply, Fin.val_cast]
      congr 1
      have h := hb5 r (Stage2.reducedMonEquivFin 4 m)
      simpa only [finOfVec, Equiv.symm_apply_apply] using h
    have hv_eq : ∀ t : Fin 22,
        finOfVec 6 (Stage2.mulV 4 2 (∑ r : Fin 6, α_cert 0 r • Stage2.mapV 4 φ5 (b_norm r))
          (Stage2.mapV 2 φ5 (spec.wB3 a))) (t.cast hlen6.symm) =
        ((mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD t.1 0 : ZMod (7 ^ 5)) := fun t => by
      have hw5 : Stage2.mapV 2 φ5 (spec.wB3 a) =
          vecOfFin 2 fun j => ((sc.W_B3_5.getD a.1 []).getD j.1 0 : ZMod (7 ^ 5)) := by
        ext m; simp only [Stage2.mapV, vecOfFin]
        simpa only [finOfVec, Equiv.symm_apply_apply] using spec.wB3_mod5 a (Stage2.reducedMonEquivFin 2 m)
      rw [hfW_sum, hw5, M5_eq_pow]
      exact mulSpec42_eq (M := 7 ^ 5) (by decide) _ _ t hlen6
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp spec.e6, Fintype.sum_sum_type]
    have hK6_5 : ∀ k : Fin 14, φ5 (spec.K6_Z7 s k) = ((sc.K6_list.getD s.1 []).getD k.1 0 : ZMod (7 ^ 5)) := fun k => by
      have h5 := congrFun (congrFun spec.hK6_mod5 s) k
      simpa only [Matrix.map_apply, matOfRows, Matrix.of_apply] using h5
    have h1 : (∑ k : Fin 14, φ5 (spec.C6_Z7 s (spec.e6 (Sum.inl k))) *
        finOfVec 6 (Stage2.mulV 4 2 (∑ r : Fin 6, α_cert 0 r • Stage2.mapV 4 φ5 (b_norm r))
          (Stage2.mapV 2 φ5 (spec.wB3 a))) ((spec.e6 (Sum.inl k)).cast hlen6.symm)) =
        -(∑ k : Fin 14, ((sc.K6_list.getD s.1 []).getD k.1 0 : ZMod (7 ^ 5)) *
          ((mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD
            (sc.piv6_14.getD k.1 0) 0 : ZMod (7 ^ 5))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [spec.hC6_def, Equiv.symm_apply_apply, map_neg, neg_mul, hK6_5, hv_eq, spec.he6_inl k]
    have h2 : (∑ s' : Fin 8, φ5 (spec.C6_Z7 s (spec.e6 (Sum.inr s'))) *
        finOfVec 6 (Stage2.mulV 4 2 (∑ r : Fin 6, α_cert 0 r • Stage2.mapV 4 φ5 (b_norm r))
          (Stage2.mapV 2 φ5 (spec.wB3 a))) ((spec.e6 (Sum.inr s')).cast hlen6.symm)) =
        ((mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD
          (sc.rest6_8.getD s.1 0) 0 : ZMod (7 ^ 5)) := by
      have hterm : ∀ s' : Fin 8, φ5 (spec.C6_Z7 s (spec.e6 (Sum.inr s'))) *
          finOfVec 6 (Stage2.mulV 4 2 (∑ r : Fin 6, α_cert 0 r • Stage2.mapV 4 φ5 (b_norm r))
            (Stage2.mapV 2 φ5 (spec.wB3 a))) ((spec.e6 (Sum.inr s')).cast hlen6.symm) =
          if s = s' then ((mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD
            (sc.rest6_8.getD s'.1 0) 0 : ZMod (7 ^ 5)) else 0 := fun s' => by
        simp only [spec.hC6_def, Equiv.symm_apply_apply]
        by_cases hss : s = s'
        · subst hss; simp only [↓reduceIte, map_one, one_mul, hv_eq, spec.he6_inr s]
        · simp [hss]
      simp_rw [hterm]; simp
    rw [h1, h2]
    have hchk_as := hRO_ker_chk a.1 a.2 s.1 s.2
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hchk_as
    have hmod5 : ∀ x : ℕ, ((Nat.mod x M5 : ℕ) : ZMod (7 ^ 5)) = (x : ZMod (7 ^ 5)) := fun x => by
      rw [M5_eq_pow, natCast_natMod_zmod]
    change ((Nat.mod ((mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD (sc.rest6_8.getD s.1 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) =
      ((Nat.mod ((List.range 14).foldl (fun acc k =>
        acc + (sc.K6_list.getD s.1 []).getD k 0 *
          (mulSpec42.mulMod M5 (rc.fW_5 B_norm_5) (sc.W_B3_5.getD a.1 [])).getD (sc.piv6_14.getD k 0) 0) 0) M5 : ℕ) : ZMod (7 ^ 5)) at hcast
    rw [hmod5, hmod5, foldl_range_natCast] at hcast
    simp only [Nat.cast_mul] at hcast
    rw [hcast, neg_add_cancel]
  have hα_id5 : ∀ a b : Fin 1, α_cert a (e5 (Sum.inr b)) = if a = b then 1 else 0 := by
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    have ha0 : a.1 = 0 := Subsingleton.elim a 0 ▸ rfl
    have hfree : (e5 (Sum.inr a)).1 = rc.free1 := by rw [he5_inr a, ha0]; rfl
    simp only [α_cert, hfree, ↓reduceIte]
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) ha_free1
    rw [M5_eq_pow, natCast_natMod_zmod, Nat.cast_one] at hcast
    exact hcast
  -- LIFT `α : Fin 6 → ℤ_[7]` and `fW = ∑ r, α r • b_norm r`!
  obtain ⟨α_lift, hα_ker, hα_mod5, _⟩ :=
    span_ker_lift_mod5 M_RO pivR5 e5 hA5_unit hdim_RO α_cert hα_ker5 hα_id5
  let fW : Stage2.V 4 ℤ_[7] := ∑ r : Fin 6, (α_lift 0 r) • b_norm r
  have hfW_mod5 : ∀ i : Fin (Stage2.reducedMonList 4).length,
      φ5 (finOfVec 4 fW i) = ((rc.fW_5 B_norm_5).getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i
    simp only [fW, finOfVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hlin := linCombMod_getD_zmod (M := 7 ^ 5) (n := 14) rc.alpha5 B_norm_5 (i.cast hlen4)
    simp only [Fin.val_cast] at hlin
    rw [ReadoutCert.fW_5, M5_eq_pow, hlin]
    refine Fintype.sum_equiv (finCongr ha5_len.symm) _ _ fun r => ?_
    simp only [finCongr_apply, Fin.val_cast]
    have hαr : φ5 (α_lift 0 r) = (rc.alpha5.getD r.1 0 : ZMod (7 ^ 5)) := hα_mod5 0 r
    rw [hαr]; congr 1; simpa only [finOfVec] using hb5 r i
  have hfW7_eq : Stage2.mapV 4 φ7 fW = vecOfFin 4 fun i => (((rc.fW_5 B_norm_5).getD i.1 0 : ℕ) : ZMod 7) := by
    ext m; simp only [Stage2.mapV, vecOfFin]; rw [← cast57_toZModPow5]
    have h := hfW_mod5 (Stage2.reducedMonEquivFin 4 m)
    simp only [finOfVec, Equiv.symm_apply_apply] at h; rw [h, map_natCast]
  have hfW_ne : Stage2.mapV 4 φQ fW ≠ 0 := fun h0 => by
    have h70 : Stage2.mapV 4 φ7 fW = 0 := by
      ext m; have hm : ((fW m : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 m
      simp [Stage2.mapV, PadicInt.coe_eq_zero.mp hm]
    have h1 := hdual0.2
    unfold evalDualZ7_4 at h1
    rw [← hfW7_eq, h70, Stage2.mapV_zero, Stage2.evalV_zero] at h1
    exact h1 rfl
  -- Membership `fW ∈ homSpace 4 E_norm` and `fW ∈ homSpace 4 S5`!
  have hfW_mem_E : Stage2.mapV 4 φQ fW ∈ Stage2.homSpace 4 E_norm := by
    rw [← hb_span]
    have hfQ : Stage2.mapV 4 φQ fW = ∑ r : Fin 6, φQ (α_lift 0 r) • Stage2.mapV 4 φQ (b_norm r) := by
      ext m; simp [fW, Stage2.mapV, Finset.sum_apply, map_sum]
    rw [hfQ]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  let S5 := Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne - sc.T.divQ7 0 0 0
  have hfW_mem_S5 : Stage2.mapV 4 φQ fW ∈ Stage2.homSpace 4 S5 := by
    apply colonSubspace_le_homSpace_S5 sc.T spec.hq_ne spec.qRef_ord0 spec.qRef_ord1 spec.qRef_ord2
    intro w hw
    rw [← spec.wB3_span] at hw
    refine Submodule.span_induction (p := fun w _ =>
      Stage2.mulV 4 2 (Stage2.mapV 4 φQ fW) w ∈ Stage2.principalMulRight 4 2 (Stage2.mapV 2 φQ spec.qRef))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, rfl⟩
      let eV6 : Stage2.V 6 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 22 → ℚ_[7]) :=
        (finEquivV 6 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen6.symm))
      have hC0 : spec.C6_Z7.map φQ *ᵥ eV6 (Stage2.mulV 4 2 (Stage2.mapV 4 φQ fW) (Stage2.mapV 2 φQ (spec.wB3 a))) = 0 := by
        ext s
        have hrow := congrArg φQ (congrFun (hα_ker 0) ⟨a.1 * 8 + s.1, by omega⟩)
        have hrowQ : (M_RO.map φQ *ᵥ (fun r => φQ (α_lift 0 r))) ⟨a.1 * 8 + s.1, by omega⟩ = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hrow ⊢
          exact hrow
        rw [hMRO_apply φQ _ a s] at hrowQ
        have hfQ : (∑ r : Fin 6, φQ (α_lift 0 r) • Stage2.mapV 4 φQ (b_norm r)) = Stage2.mapV 4 φQ fW := by
          ext m; simp [fW, Stage2.mapV, Finset.sum_apply, map_sum]
        rw [hfQ] at hrowQ; exact hrowQ
      have hmem : eV6 (Stage2.mulV 4 2 (Stage2.mapV 4 φQ fW) (Stage2.mapV 2 φQ (spec.wB3 a))) ∈
          (Stage2.principalMulRight 4 2 (Stage2.mapV 2 φQ spec.qRef)).map eV6.toLinearMap := by
        rw [← spec.hC6_ker]; exact hC0
      rcases hmem with ⟨v6, hv6, hv6_eq⟩
      rwa [← eV6.injective hv6_eq]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c' x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c' hx
  -- Hensel roots `m0, m1, m2` on `sc.T.q0, sc.T.q1, sc.T.q2`!
  have hroot_of : ∀ (Q : Disk11) (ci : ℕ),
      ((evalDualZ7_4 (rc.fW_5 B_norm_5) Q).c0 = 0 ∧ (evalDualZ7_4 (rc.fW_5 B_norm_5) Q).c1 ≠ 0) →
      evalModSer5AtSevenMul (evalListModSer5 4 (rc.fW_5 B_norm_5) Q) (ci : ZMod (7 ^ 5)) = 0 →
      ∃ m : ℤ_[7], Stage2.evalV 4 fW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 ∧
        PadicInt.toZModPow 4 m = (ci : ZMod (7 ^ 4)) := by
    intro Q ci hd hrt
    have hdual : toDualZ7 (evalV_PS 4 fW Q) = Stage2.evalV 4 (Stage2.mapV 4 DualZ7.ofConstHom
        (vecOfFin 4 fun i => (((rc.fW_5 B_norm_5).getD i.1 0 : ℕ) : ZMod 7)))
        (modSer5ToDualZ7 (diskX5 Q)) (modSer5ToDualZ7 (diskY5 Q)) (modSer5ToDualZ7 (diskZ5 Q)) := by
      rw [toDualZ7_evalV_PS, hfW7_eq]
    have h0dvd : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS 4 fW Q) :=
      (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [← toDualZ7_c0, hdual]; exact hd.1)
    have h1ne : PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 4 fW Q)) ≠ 0 := by
      rw [← toDualZ7_c1, hdual]; exact hd.2
    obtain ⟨m, hm, _⟩ := powerSeries_hensel_unique_root (evalV_PS 4 fW Q) h0dvd h1ne
    have hfW5 : Stage2.mapV 4 φ5 fW = vecOfFin 4 fun i => (((rc.fW_5 B_norm_5).getD i.1 0 : ℕ) : ZMod (7 ^ 5)) := by
      ext m'; simp only [Stage2.mapV, vecOfFin]
      simpa only [finOfVec, Equiv.symm_apply_apply] using hfW_mod5 (Stage2.reducedMonEquivFin 4 m')
    have hm0 : PadicInt.toZModPow 5 (evalPS (7 * (ci : ℤ_[7])) (dvd_mul_right 7 _) (evalV_PS 4 fW Q)) = 0 := by
      rw [toZModPow5_evalPS_seven_mul, toModSer5_evalV_PS, hfW5, map_natCast]; exact hrt
    have hmod4 := powerSeries_hensel_root_toZModPow4 (evalV_PS 4 fW Q) h1ne hm hm0
    rw [evalPS_evalV_PS] at hm
    exact ⟨m, hm, by simpa [map_natCast] using hmod4⟩
  obtain ⟨m0, hm0_van, hm0_4⟩ := hroot_of sc.T.q0 rc.c0 hdual0 hroot0
  obtain ⟨m1, hm1_van, hm1_4⟩ := hroot_of sc.T.q1 rc.c1 hdual1 hroot1
  obtain ⟨m2, hm2_van, hm2_4⟩ := hroot_of sc.T.q2 rc.c2 hdual2 hroot2
  -- Show `E_norm, S5, B3_new` are pairwise disjoint, hence `divHom 4 fW = E_norm + S5 + B3_new`!
  let B3_new := sc.T.divQ7 m0 m1 m2
  have hB3_le_fW : B3_new ≤ Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne := by
    have hpos_m : ∀ (Q : Disk11) (m : ℤ_[7]),
        Stage2.evalV 4 fW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 →
        1 ≤ Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne (Stage2.ptPlace (diskParamPt Q m)) := fun Q m hvan => by
      have hpos : 0 < Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne (Stage2.ptPlace (diskParamPt Q m)) := by
        rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
        have h := congrArg φQ hvan; rw [map_zero, Stage2.mapV_evalV] at h; exact h
      omega
    have h01_pl : Stage2.ptPlace (diskParamPt sc.T.q0 m0) ≠ Stage2.ptPlace (diskParamPt sc.T.q1 m1) :=
      fun h => sc.T.h01 (ptPlace_diskParamPt_inj h).1
    have h02_pl : Stage2.ptPlace (diskParamPt sc.T.q0 m0) ≠ Stage2.ptPlace (diskParamPt sc.T.q2 m2) :=
      fun h => sc.T.h02 (ptPlace_diskParamPt_inj h).1
    have h12_pl : Stage2.ptPlace (diskParamPt sc.T.q1 m1) ≠ Stage2.ptPlace (diskParamPt sc.T.q2 m2) :=
      fun h => sc.T.h12 (ptPlace_diskParamPt_inj h).1
    intro v
    by_cases hv0 : v = Stage2.ptPlace (diskParamPt sc.T.q0 m0)
    · subst hv0; simp only [B3_new, DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01_pl, Finsupp.single_eq_of_ne h02_pl, add_zero]; exact hpos_m _ _ hm0_van
    · by_cases hv1 : v = Stage2.ptPlace (diskParamPt sc.T.q1 m1)
      · subst hv1; simp only [B3_new, DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm h01_pl), Finsupp.single_eq_of_ne h12_pl, zero_add, add_zero]; exact hpos_m _ _ hm1_van
      · by_cases hv2 : v = Stage2.ptPlace (diskParamPt sc.T.q2 m2)
        · subst hv2; simp only [B3_new, DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (Ne.symm h02_pl), Finsupp.single_eq_of_ne (Ne.symm h12_pl), zero_add]; exact hpos_m _ _ hm2_van
        · simp only [B3_new, DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_of_ne hv0,
            Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2, add_zero]
          exact Stage2.divHom_nonneg 4 _ _ _
  -- Show `redDiv7 E_norm ≤ 4 • divHom 1 L1_7` via `u_sq = ∑ r, cU0Sq[r] • b_norm r`!
  have hL1_7_ne : Stage2.L1_V1 (ZMod 7) ≠ 0 := by
    intro h0; have h := Stage2.evalV_L1_V1 (R := ZMod 7) 1 0 0 (by decide)
    rw [h0, Stage2.evalV_zero] at h; exact absurd h (by decide)
  have hredE_le_L1 : redDiv7 E_norm ≤ 4 • Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne := by
    let uSq : Stage2.V 4 ℤ_[7] := ∑ r : Fin 6, (rc.cU0Sq.getD r.1 0 : ℤ_[7]) • b_norm r
    have huSq7 : Stage2.mapV 4 φ7 uSq = Stage2.mulV 2 2 (Stage2.u0_conic (ZMod 7)) (Stage2.u0_conic (ZMod 7)) := by
      rw [u0_sq_ZMod7_eq]
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hu0sq_chk
      ext m
      have hi := hu0sq_chk (Stage2.reducedMonEquivFin 4 m).1 (by rw [← hlen4]; exact (Stage2.reducedMonEquivFin 4 m).2)
      simp only [Stage2.mapV, uSq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        map_natCast, vecOfFin]
      have hlin := linCombMod_getD_zmod (M := 7) (n := 14) rc.cU0Sq
        (B_norm_5.map fun row => row.map fun x => Nat.mod x 7) ((Stage2.reducedMonEquivFin 4 m).cast hlen4)
      have hhi : ((linCombMod 7 14 rc.cU0Sq (B_norm_5.map fun row => row.map fun x => Nat.mod x 7)).getD
          (Stage2.reducedMonEquivFin 4 m).1 0 : ZMod 7) =
          ((u0_sq_list7.getD (Stage2.reducedMonEquivFin 4 m).1 0 : ℕ) : ZMod 7) := by rw [hi]
      rw [← hhi]
      dsimp only [Fin.cast] at hlin
      rw [hlin]
      refine Fintype.sum_equiv (finCongr hcU_len.symm) _ _ fun r => ?_
      simp only [finCongr_apply, Fin.val_cast]
      congr 1
      rw [← cast57_toZModPow5]
      have h5 := hb5 r (Stage2.reducedMonEquivFin 4 m)
      simp only [finOfVec, Equiv.symm_apply_apply] at h5
      rw [h5, map_natCast]
      exact (list_map_mod7_getD B_norm_5 r.1 (Stage2.reducedMonEquivFin 4 m).1).symm
    have hu0_7_ne : Stage2.u0_conic (ZMod 7) ≠ 0 := by
      intro h0; have h := Stage2.evalV_u0_conic (R := ZMod 7) 1 0 0 (by decide)
      rw [h0, Stage2.evalV_zero] at h; exact absurd h (by decide)
    have huSq7_ne : Stage2.mapV 4 φ7 uSq ≠ 0 := by
      rw [huSq7]; exact Stage2.mulV_ne_zero hu0_7_ne hu0_7_ne
    have huSqQ_ne : Stage2.mapV 4 φQ uSq ≠ 0 := fun h0 => huSq7_ne (by
      ext m; have hm : ((uSq m : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 m
      simp [Stage2.mapV, PadicInt.coe_eq_zero.mp hm])
    have huSq_mem : Stage2.mapV 4 φQ uSq ∈ Stage2.homSpace 4 E_norm := by
      rw [← hb_span]
      have hQ : Stage2.mapV 4 φQ uSq = ∑ r : Fin 6, (rc.cU0Sq.getD r.1 0 : ℚ_[7]) • Stage2.mapV 4 φQ (b_norm r) := by
        ext m; simp [uSq, Stage2.mapV, Finset.sum_apply, map_sum]
      rw [hQ]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hE_le := huSq_mem huSqQ_ne
    have hred_le : redDiv7 E_norm ≤ redDiv7 (Stage2.divHom 4 (Stage2.mapV 4 φQ uSq) huSqQ_ne) := by
      have hsub_nn : 0 ≤ Stage2.divHom 4 (Stage2.mapV 4 φQ uSq) huSqQ_ne - E_norm := sub_nonneg.mpr hE_le
      have hred_nn := redDiv7_nonneg hsub_nn
      rw [map_sub] at hred_nn; exact sub_nonneg.mp hred_nn
    have hspec_u := Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod uSq huSq7_ne
    change redDiv7 (Stage2.divHom 4 (Stage2.mapV 4 φQ uSq) huSqQ_ne) = _ at hspec_u
    rw [hspec_u] at hred_le
    have hdiv4_eq : Stage2.divHom 4 (Stage2.mapV 4 φ7 uSq) huSq7_ne =
        4 • Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne := by
      have hcongr : ∀ {u1 u2 : Stage2.V 4 (ZMod 7)} (h : u1 = u2) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0),
          Stage2.divHom 4 u1 h1 = Stage2.divHom 4 u2 h2 := by rintro _ _ rfl _ _; rfl
      have hu0_div : Stage2.divHom 2 (Stage2.u0_conic (ZMod 7)) hu0_7_ne =
          2 • Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne := by
        have h := Stage2.divHom_mulV 1 1 (Stage2.L1_V1 (ZMod 7)) (Stage2.L1_V1 (ZMod 7)) hL1_7_ne hL1_7_ne hu0_7_ne
        change Stage2.divHom 2 (Stage2.u0_conic (ZMod 7)) hu0_7_ne = _ at h
        rw [h, two_smul]
      rw [hcongr huSq7 huSq7_ne (Stage2.mulV_ne_zero hu0_7_ne hu0_7_ne),
        Stage2.divHom_mulV 2 2 _ _ hu0_7_ne hu0_7_ne (Stage2.mulV_ne_zero hu0_7_ne hu0_7_ne), hu0_div]
      rw [← two_smul ℕ, smul_smul]; rfl
    exact hred_le.trans (le_of_eq hdiv4_eq)
  -- Helper: if `A, B ≥ 0` and `redDiv7 A ⊥ redDiv7 B` then `A ⊥ B`!
  have hdisj_of_red : ∀ {A B : Stage2.Div ℚ_[7]}, 0 ≤ A → 0 ≤ B →
      Disjoint (redDiv7 A).support (redDiv7 B).support → Disjoint A.support B.support := by
    intro A B hA hB hred_d
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rw [Finsupp.mem_support_iff] at hvA hvB
    have hAv : 1 ≤ A v := by have := hA v; simp only [Finsupp.zero_apply] at this; omega
    have hBv : 1 ≤ B v := by have := hB v; simp only [Finsupp.zero_apply] at this; omega
    have hv_le_A : Finsupp.single v (1 : ℤ) ≤ A := fun u => by
      by_cases huv : u = v
      · subst huv; simp [hAv]
      · rw [Finsupp.single_eq_of_ne huv]; exact hA u
    have hv_le_B : Finsupp.single v (1 : ℤ) ≤ B := fun u => by
      by_cases huv : u = v
      · subst huv; simp [hBv]
      · rw [Finsupp.single_eq_of_ne huv]; exact hB u
    have hred_v_nn : 0 ≤ redDiv7 (Finsupp.single v (1 : ℤ)) :=
      redDiv7_nonneg (Finsupp.single_nonneg.mpr (by norm_num))
    have hred_v_deg : 0 < Stage2.degDiv (redDiv7 (Finsupp.single v (1 : ℤ))) := by
      rw [degDiv_redDiv7, Stage2.degDiv_single, mul_one]
      exact Nat.cast_pos.mpr (Stage2.placeDeg_pos v)
    have hsupp_ne : (redDiv7 (Finsupp.single v (1 : ℤ))).support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      rw [hempty, map_zero] at hred_v_deg; omega
    obtain ⟨w, hw⟩ := hsupp_ne
    have hred_v_pos : 0 < redDiv7 (Finsupp.single v (1 : ℤ)) w := by
      have h1 := hred_v_nn w; simp only [Finsupp.zero_apply] at h1
      have h2 := Finsupp.mem_support_iff.mp hw; omega
    have hleA : redDiv7 (Finsupp.single v (1 : ℤ)) w ≤ redDiv7 A w := by
      have := redDiv7_nonneg (sub_nonneg.mpr hv_le_A) w
      rw [map_sub, Finsupp.sub_apply, Finsupp.zero_apply] at this; omega
    have hleB : redDiv7 (Finsupp.single v (1 : ℤ)) w ≤ redDiv7 B w := by
      have := redDiv7_nonneg (sub_nonneg.mpr hv_le_B) w
      rw [map_sub, Finsupp.sub_apply, Finsupp.zero_apply] at this; omega
    have hAw : (redDiv7 A) w ≠ 0 := by omega
    have hBw : (redDiv7 B) w ≠ 0 := by omega
    exact Finset.disjoint_left.mp hred_d (Finsupp.mem_support_iff.mpr hAw)
      (Finsupp.mem_support_iff.mpr hBw)
  -- 1. `E_norm ⊥ S5`
  have hE_disj_S5 : Disjoint E_norm.support S5.support := by
    apply hdisj_of_red hE_nn spec.S5_nn
    have hredS5_le : redDiv7 S5 ≤ Stage2.divHom 2 (Stage2.mapV 2 φ7 spec.qRef) spec.hq7_ne := by
      have hS5_le : S5 ≤ Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne := by
        simp only [S5]; exact sub_le_self _ (sc.T.divQ7_nonneg 0 0 0)
      have h1 := redDiv7_nonneg (sub_nonneg.mpr hS5_le)
      have hspec_q := Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod spec.qRef spec.hq7_ne
      change redDiv7 (Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne) = _ at hspec_q
      rw [map_sub, hspec_q] at h1
      exact sub_nonneg.mp h1
    rw [Finset.disjoint_left]
    intro v hvE hvS
    have hL1_pos : v ∈ (Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne).support := by
      have h1 := hredE_le_L1 v; have hnn := redDiv7_nonneg hE_nn v
      simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.zero_apply] at h1 hnn
      have hne := Finsupp.mem_support_iff.mp hvE
      exact Finsupp.mem_support_iff.mpr (by omega)
    have hq_pos : v ∈ (Stage2.divHom 2 (Stage2.mapV 2 φ7 spec.qRef) spec.hq7_ne).support := by
      have h1 := hredS5_le v; have hnn := redDiv7_nonneg spec.S5_nn v
      dsimp only [S5, φQ] at h1 hnn hvS
      simp only [Finsupp.zero_apply] at hnn
      have hne := Finsupp.mem_support_iff.mp hvS
      exact Finsupp.mem_support_iff.mpr (by omega)
    exact Finset.disjoint_left.mp (spec.qRef_disj_L1 hL1_7_ne) hL1_pos hq_pos
  -- 2. `E_norm ⊥ B3_new`
  have hE_disj_B3 : Disjoint E_norm.support B3_new.support := by
    apply hdisj_of_red hE_nn (sc.T.divQ7_nonneg m0 m1 m2)
    rw [sc.T.redDiv7_divQ7, Finset.disjoint_left]
    intro v hvE hvB
    have hL1_pos : 0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne v := by
      have h1 := hredE_le_L1 v; have hnn := redDiv7_nonneg hE_nn v
      simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.zero_apply] at h1 hnn
      have hne := Finsupp.mem_support_iff.mp hvE; omega
    have hv_in : v = Stage2.ptPlace (diskPt7 sc.T.q0) ∨ v = Stage2.ptPlace (diskPt7 sc.T.q1) ∨
        v = Stage2.ptPlace (diskPt7 sc.T.q2) := by
      by_contra hnot; push Not at hnot
      exact Finsupp.mem_support_iff.mp hvB (by
        simp [DiskTriple.divMod7, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2.1,
          Finsupp.single_eq_of_ne hnot.2.2])
    have hL1_no_disk : ∀ Q : Disk11, ¬ (0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1_7_ne (Stage2.ptPlace (diskPt7 Q))) := by
      intro Q hpos
      rw [diskPt7, Stage2.divHom_ptPlace_pos_iff, Stage2.evalV_L1_V1 _ _ _ (diskF7Pt_qfPoly Q)] at hpos
      cases Q <;> exact absurd hpos (by decide)
    rcases hv_in with rfl | rfl | rfl
    · exact hL1_no_disk sc.T.q0 hL1_pos
    · exact hL1_no_disk sc.T.q1 hL1_pos
    · exact hL1_no_disk sc.T.q2 hL1_pos
  -- 3. `S5 ⊥ B3_new` (since `m_i ≠ 0` and `qRef` has unique Hensel root `0` on each disk `sc.T.q_i`!)
  have hS5_disj_B3 : Disjoint S5.support B3_new.support := by
    have hq_ne_m : ∀ (Q : Disk11) (hQ : Q ∈ ({sc.T.q0, sc.T.q1, sc.T.q2} : Finset Disk11))
        (m : ℤ_[7]) (ci : ℕ), 0 < ci → ci < 7 ^ 4 → PadicInt.toZModPow 4 m = (ci : ZMod (7 ^ 4)) →
        S5 (Stage2.ptPlace (diskParamPt Q m)) = 0 := by
      intro Q hQ m ci hci_pos hci_lt hm4
      have hm_ne0 : m ≠ 0 := by
        intro h0; rw [h0, map_zero] at hm4
        have hv := congrArg ZMod.val hm4
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hci_lt] at hv; omega
      have huniq := powerSeries_hensel_unique_root (evalV_PS 2 spec.qRef Q)
        (spec.qRef_c0_zero Q hQ) (spec.qRef_c1_ne Q hQ)
      have h0_root : evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) (evalV_PS 2 spec.qRef Q) = 0 := by
        rw [evalPS_evalV_PS]; exact spec.qRef_van0 Q hQ
      have hq_ev_ne : Stage2.evalV 2 spec.qRef (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
        intro h0
        have hm_root : evalPS (7 * m) (dvd_mul_right 7 m) (evalV_PS 2 spec.qRef Q) = 0 := by
          rw [evalPS_evalV_PS]; exact h0
        exact hm_ne0 (huniq.unique hm_root h0_root)
      have hq_div0 : Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 := by
        have hnn : 0 ≤ Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne (Stage2.ptPlace (diskParamPt Q m)) :=
          Stage2.divHom_nonneg 2 _ _ _
        have hnot : ¬ (0 < Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne (Stage2.ptPlace (diskParamPt Q m))) := by
          rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
          intro h0; apply hq_ev_ne; apply PadicInt.coe_inj.mp; rw [PadicInt.coe_zero]
          change φQ (Stage2.evalV 2 spec.qRef _ _ _) = 0
          rwa [Stage2.mapV_evalV 2 φQ]
        omega
      have hS5_nn_v : 0 ≤ S5 (Stage2.ptPlace (diskParamPt Q m)) := spec.S5_nn _
      have hB3_nn_v : 0 ≤ sc.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt Q m)) := sc.T.divQ7_nonneg 0 0 0 _
      have hS5_def : S5 (Stage2.ptPlace (diskParamPt Q m)) =
          Stage2.divHom 2 (Stage2.mapV 2 φQ spec.qRef) spec.hq_ne (Stage2.ptPlace (diskParamPt Q m)) -
          sc.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt Q m)) := rfl
      omega
    rw [Finset.disjoint_right]
    intro v hvB hvS
    have hv_in : v = Stage2.ptPlace (diskParamPt sc.T.q0 m0) ∨
        v = Stage2.ptPlace (diskParamPt sc.T.q1 m1) ∨
        v = Stage2.ptPlace (diskParamPt sc.T.q2 m2) := by
      by_contra hnot; push Not at hnot
      exact Finsupp.mem_support_iff.mp hvB (by
        simp [B3_new, DiskTriple.divQ7, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2.1,
          Finsupp.single_eq_of_ne hnot.2.2])
    rcases hv_in with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mp hvS (hq_ne_m sc.T.q0 (by simp) m0 rc.c0 hc0_b.1 hc0_b.2 hm0_4)
    · exact Finsupp.mem_support_iff.mp hvS (hq_ne_m sc.T.q1 (by simp) m1 rc.c1 hc1_b.1 hc1_b.2 hm1_4)
    · exact Finsupp.mem_support_iff.mp hvS (hq_ne_m sc.T.q2 (by simp) m2 rc.c2 hc2_b.1 hc2_b.2 hm2_4)
  -- Conclude `divHom 4 fW_Q7 = E_norm + S5 + B3_new` by degree count `8 + 5 + 3 = 16`!
  have hsum_le : E_norm + S5 + B3_new ≤ Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne := by
    intro v
    have hE := hfW_mem_E hfW_ne v
    have hS := hfW_mem_S5 hfW_ne v
    have hB := hB3_le_fW v
    simp only [Finsupp.add_apply]
    by_cases hvE : E_norm v = 0
    · by_cases hvS : S5 v = 0
      · rw [hvE, hvS, zero_add, zero_add]; exact hB
      · have hvB : B3_new v = 0 := Finsupp.notMem_support_iff.mp
          (Finset.disjoint_left.mp hS5_disj_B3 (Finsupp.mem_support_iff.mpr hvS))
        rw [hvE, hvB, zero_add, add_zero]; exact hS
    · have hvS : S5 v = 0 := Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp hE_disj_S5 (Finsupp.mem_support_iff.mpr hvE))
      have hvB : B3_new v = 0 := Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp hE_disj_B3 (Finsupp.mem_support_iff.mpr hvE))
      rw [hvS, hvB, add_zero, add_zero]; exact hE
  have hdiv_fW_eq : Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne = E_norm + S5 + B3_new := by
    have hdiff_nn : 0 ≤ Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne - (E_norm + S5 + B3_new) :=
      sub_nonneg.mpr hsum_le
    have hdiff_deg : Stage2.degDiv (Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne - (E_norm + S5 + B3_new)) = 0 := by
      have hS5_deg : Stage2.degDiv S5 = 5 := by
        simp only [S5, map_sub, Stage2.degDiv_divHom, sc.T.degDiv_divQ7]; norm_num
      rw [map_sub, map_add, map_add, Stage2.degDiv_divHom, hE_deg, hS5_deg, sc.T.degDiv_divQ7]
      norm_num
    have hdiff0 : Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne - (E_norm + S5 + B3_new) = 0 :=
      Stage2.degDiv_eq_zero_of_nonneg hdiff_nn hdiff_deg
    exact sub_eq_zero.mp hdiff0
  refine ⟨fW, hfW_ne, m0, m1, m2, hfW_mod5, hm0_4, hm1_4, hm2_4, ?_⟩
  have hdiv_uq : Stage2.divHom 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 φQ spec.qRef))
      (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero spec.hq_ne) = D0_Q7 + (S5 + sc.T.divQ7 0 0 0) := by
    rw [Stage2.divHom_mulV 2 2 _ _ u0_conic_Q7_ne_zero spec.hq_ne]
    simp only [D0_Q7, S5]; abel
  have hratio : Stage2.divFuncRaw (
      Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 φQ fW) hfW_ne /
      Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 φQ spec.qRef))
        (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero spec.hq_ne)) =
      (E_norm - D0_Q7) + (B3_new - sc.T.divQ7 0 0 0) := by
    have hsub : Stage2.divFuncRaw (
        Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 φQ fW) hfW_ne /
        Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 φQ spec.qRef))
          (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero spec.hq_ne)) =
        Stage2.divHom 4 (Stage2.mapV 4 φQ fW) hfW_ne -
        Stage2.divHom 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.mapV 2 φQ spec.qRef))
          (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero spec.hq_ne) := by
      ext v; simp only [Stage2.divHom, Finsupp.sub_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply,
        Stage2.ordAt_div]; ring
    rw [hsub, hdiv_fW_eq, hdiv_uq]; abel
  rw [hratio]
  have htiny : tinyDiv [(sc.T.q0, 0, m0), (sc.T.q1, 0, m1), (sc.T.q2, 0, m2)] =
      sc.T.divQ7 0 0 0 - B3_new := by
    simp only [tinyDiv, DiskTriple.divQ7, B3_new, add_zero]; abel
  rw [htiny]; abel

/-- Combined exact 7-adic result of a 14-flip chain + dual readouts `A` (`B3_A`) and `B` (`B3_B`)
for a rational point `P = (px : py : pz)`. -/
structure ChainReadoutResult (px py pz : ℤ)
    (hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0)
    (hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0)
    (fSteps5 : Fin 14 → List ℕ) (fWA5 fWB5 : List ℕ)
    (cA0 cA1 cA2 cB0 cB1 cB2 : ℕ) where
  fSteps : Fin 14 → Stage2.V 6 ℤ_[7]
  hfSteps_ne : ∀ k : Fin 14, Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k) ≠ 0
  hfSteps_mod5 : ∀ (k : Fin 14) (i : Fin (Stage2.reducedMonList 6).length),
    PadicInt.toZModPow 5 (finOfVec 6 (fSteps k) i) = ((fSteps5 k).getD i.1 0 : ZMod (7 ^ 5))
  fWA : Stage2.V 4 ℤ_[7]
  hfWA_ne : Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fWA ≠ 0
  hfWA_mod5 : ∀ i : Fin (Stage2.reducedMonList 4).length,
    PadicInt.toZModPow 5 (finOfVec 4 fWA i) = (fWA5.getD i.1 0 : ZMod (7 ^ 5))
  mA0 : ℤ_[7]
  mA1 : ℤ_[7]
  mA2 : ℤ_[7]
  hmA0 : PadicInt.toZModPow 4 mA0 = (cA0 : ZMod (7 ^ 4))
  hmA1 : PadicInt.toZModPow 4 mA1 = (cA1 : ZMod (7 ^ 4))
  hmA2 : PadicInt.toZModPow 4 mA2 = (cA2 : ZMod (7 ^ 4))
  fWB : Stage2.V 4 ℤ_[7]
  hfWB_ne : Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fWB ≠ 0
  hfWB_mod5 : ∀ i : Fin (Stage2.reducedMonList 4).length,
    PadicInt.toZModPow 5 (finOfVec 4 fWB i) = (fWB5.getD i.1 0 : ZMod (7 ^ 5))
  mB0 : ℤ_[7]
  mB1 : ℤ_[7]
  mB2 : ℤ_[7]
  hmB0 : PadicInt.toZModPow 4 mB0 = (cB0 : ZMod (7 ^ 4))
  hmB1 : PadicInt.toZModPow 4 mB1 = (cB1 : ZMod (7 ^ 4))
  hmB2 : PadicInt.toZModPow 4 mB2 = (cB2 : ZMod (7 ^ 4))
  hdecompA : 659 • (Finsupp.single (Stage2.ptPlace (Stage2.mkPt (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) hne hQ)) (1 : ℤ) -
      Finsupp.single (Stage2.Place.inf .P0) 1) =
    tinyDiv [(.P1, 0, mA0), (.P2, 0, mA1), (.P3, 0, mA2)] +
    Stage2.divFuncRaw (
      (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
       Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) ^ (659 : ℕ) *
      (∏ k : Fin 14,
        (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k)) (hfSteps_ne k) /
         Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero) ^
        (hExps14 k)) *
      (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fWA) hfWA_ne /
       Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
         (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecA.qRef))
         (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecA.hq_ne)))
  hdecompB : 659 • (Finsupp.single (Stage2.ptPlace (Stage2.mkPt (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) hne hQ)) (1 : ℤ) -
      Finsupp.single (Stage2.Place.inf .P0) 1) =
    tinyDiv [(.V0, 0, mB0), (.V1, 0, mB1), (.V2, 0, mB2)] +
    Stage2.divFuncRaw (
      (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
       Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) ^ (659 : ℕ) *
      (∏ k : Fin 14,
        (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k)) (hfSteps_ne k) /
         Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero) ^
        (hExps14 k)) *
      (Stage2.toFuncFieldUnit 4 (Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) fWB) hfWB_ne /
       Stage2.toFuncFieldUnit 4 (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])
         (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) readoutSpecB.qRef))
         (Stage2.mulV_ne_zero u0_conic_Q7_ne_zero readoutSpecB.hq_ne)))

/-! ## Section 4: All 9 Verified `ModBiv4` Bidifferential Certs (`{P1, P2, P3} × {V0, V1, V2}`) -/

private theorem toModBiv4_bidiffBivPS_mc0 (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (hmc : minorChartMod7 Q₁ Q₂ = 0)
    (hs1 : (diskSpec Q₁).sign = 1) (hs2 : (diskSpec Q₂).sign = 1)
    (invM2 B4 : ModBiv4)
    (hinv : invM2 * (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)) -
      ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))) ^ 2 = 1)
    (hB4 : (phi0XY (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) +
            (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)) -
             ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))) ^ 2 *
            (ModBiv4.ofConst 16616 * bilAWNum
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))))) * invM2 *
            ModBiv4.ofT1 (ModSer4.ofModSer5 (diskInvDQ5 Q₁)) *
            ModBiv4.ofT2 (ModSer4.ofModSer5 (diskInvDQ5 Q₂)) = B4) :
    toModBiv4 (bidiffBivPS Q₁ Q₂ hne) = B4 := by
  have hx1 : toModSer4 (diskSpec Q₁).xPS = ModSer4.ofModSer5 (diskX5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).1]
  have hy1 : toModSer4 (diskSpec Q₁).yPS = ModSer4.ofModSer5 (diskY5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).2.1]
  have hz1 : toModSer4 (diskSpec Q₁).zPS = ModSer4.ofModSer5 (diskZ5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).2.2]
  have hx2 : toModSer4 (diskSpec Q₂).xPS = ModSer4.ofModSer5 (diskX5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).1]
  have hy2 : toModSer4 (diskSpec Q₂).yPS = ModSer4.ofModSer5 (diskY5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).2.1]
  have hz2 : toModSer4 (diskSpec Q₂).zPS = ModSer4.ofModSer5 (diskZ5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).2.2]
  have hd1 : toModSer4 (diskSpec Q₁).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₁) := by rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS Q₁]
  have hd2 : toModSer4 (diskSpec Q₂).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₂) := by rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS Q₂]
  have hinv_m2 : toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 = invM2 := by
    have hsec_sq : toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.1 =
        (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)) -
         ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))) ^ 2 := by
      have h1 : (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.1 =
          (liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).yPS -
           liftT1 (diskSpec Q₁).yPS * liftT2 (diskSpec Q₂).xPS) ^ 2 := by
        rw [IsUnit.unit_spec, hmc]
      rw [h1, map_pow, map_sub, map_mul, map_mul,
        toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT2, toModBiv4_liftT2, hx1, hy1, hx2, hy2]
    have hm1 := congrArg toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.inv_mul
    rw [map_mul, map_one, hsec_sq] at hm1
    exact modBiv4_eq_of_mul_eq_one hm1 hinv
  have hmap_C : ∀ c : ℤ_[7], toModBiv4 ((liftT1.comp PowerSeries.C) c) = ModBiv4.ofConst (PadicInt.toZModPow 5 c) := fun c => by
    change toModBiv4 (liftT1 (PowerSeries.C c)) = _
    rw [toModBiv4_liftT1]
    have hcs : toModSer4 (PowerSeries.C c) = ModSer4.ofConst (PadicInt.toZModPow 5 c) := by
      apply ModSer4.ext <;> simp [toModSer4, ModSer4.ofConst]
    rw [hcs]; rfl
  have hmap_phi : toModBiv4 (phiWXY_hom (liftT1.comp PowerSeries.C)
      (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
      (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
      phi0XY (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) +
      (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)) -
       ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))) ^ 2 *
      (ModBiv4.ofConst 16616 * bilAWNum
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂)))) := by
    unfold phiWXY_hom
    rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C,
      DiskSpec.toZModPow5_invEtaDenZ7, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT2, toModBiv4_liftT2,
      hx1, hy1, hx2, hy2]
    have h0 : toModBiv4 (phi0XY (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
        (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
        phi0XY (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) := by
      simp only [phi0XY, map_add, map_sub, map_mul, map_pow, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx2, hy2, hz2]
    have hb : toModBiv4 (bilAWNum (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
        (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
        bilAWNum (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) := by
      simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx2, hy2, hz2]
    rw [h0, hb]
  unfold bidiffBivPS
  rw [map_mul, map_mul, map_mul, hinv_m2, toModBiv4_liftT1, toModBiv4_liftT2, map_mul, map_mul, hd1, hd2]
  simp only [hmc, hmap_phi, hs1, hs2, map_one, one_mul]
  exact hB4

private theorem toModBiv4_bidiffBivPS_mc2 (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (hmc : minorChartMod7 Q₁ Q₂ = 2)
    (hs1 : (diskSpec Q₁).sign = 1) (hs2 : (diskSpec Q₂).sign = 1)
    (invM2 B4 : ModBiv4)
    (hinv : invM2 * (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)) -
      ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) ^ 2 = 1)
    (hB4 : (phi0ZX (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) +
            (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)) -
             ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) ^ 2 *
            (ModBiv4.ofConst 16616 * bilAWNum
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                   (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                   (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))))) * invM2 *
            ModBiv4.ofT1 (ModSer4.ofModSer5 (diskInvDQ5 Q₁)) *
            ModBiv4.ofT2 (ModSer4.ofModSer5 (diskInvDQ5 Q₂)) = B4) :
    toModBiv4 (bidiffBivPS Q₁ Q₂ hne) = B4 := by
  have hx1 : toModSer4 (diskSpec Q₁).xPS = ModSer4.ofModSer5 (diskX5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).1]
  have hy1 : toModSer4 (diskSpec Q₁).yPS = ModSer4.ofModSer5 (diskY5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).2.1]
  have hz1 : toModSer4 (diskSpec Q₁).zPS = ModSer4.ofModSer5 (diskZ5 Q₁) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₁).2.2]
  have hx2 : toModSer4 (diskSpec Q₂).xPS = ModSer4.ofModSer5 (diskX5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).1]
  have hy2 : toModSer4 (diskSpec Q₂).yPS = ModSer4.ofModSer5 (diskY5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).2.1]
  have hz2 : toModSer4 (diskSpec Q₂).zPS = ModSer4.ofModSer5 (diskZ5 Q₂) := by rw [toModSer4_eq_ofModSer5, (toModSer5_coords Q₂).2.2]
  have hd1 : toModSer4 (diskSpec Q₁).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₁) := by rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS Q₁]
  have hd2 : toModSer4 (diskSpec Q₂).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₂) := by rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS Q₂]
  have hinv_m2 : toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 = invM2 := by
    have hsec_sq : toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.1 =
        (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)) -
         ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) ^ 2 := by
      have h1 : (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.1 =
          (liftT1 (diskSpec Q₁).zPS * liftT2 (diskSpec Q₂).xPS -
           liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).zPS) ^ 2 := by
        rw [IsUnit.unit_spec, hmc]
      rw [h1, map_pow, map_sub, map_mul, map_mul,
        toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT2, toModBiv4_liftT2, hz1, hx1, hz2, hx2]
    have hm1 := congrArg toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit.inv_mul
    rw [map_mul, map_one, hsec_sq] at hm1
    exact modBiv4_eq_of_mul_eq_one hm1 hinv
  have hmap_C : ∀ c : ℤ_[7], toModBiv4 ((liftT1.comp PowerSeries.C) c) = ModBiv4.ofConst (PadicInt.toZModPow 5 c) := fun c => by
    change toModBiv4 (liftT1 (PowerSeries.C c)) = _
    rw [toModBiv4_liftT1]
    have hcs : toModSer4 (PowerSeries.C c) = ModSer4.ofConst (PadicInt.toZModPow 5 c) := by
      apply ModSer4.ext <;> simp [toModSer4, ModSer4.ofConst]
    rw [hcs]; rfl
  have hmap_phi : toModBiv4 (phiWZX_hom (liftT1.comp PowerSeries.C)
      (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
      (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
      phi0ZX (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) +
      (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)) -
       ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) ^ 2 *
      (ModBiv4.ofConst 16616 * bilAWNum
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂)))) := by
    unfold phiWZX_hom
    rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C,
      DiskSpec.toZModPow5_invEtaDenZ7, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT2, toModBiv4_liftT2,
      hz1, hx1, hz2, hx2]
    have h0 : toModBiv4 (phi0ZX (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
        (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
        phi0ZX (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) := by
      simp only [phi0ZX, map_add, map_sub, map_mul, map_pow, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx2, hy2, hz2]
    have hb : toModBiv4 (bilAWNum (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
        (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
        bilAWNum (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))) := by
      simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx2, hy2, hz2]
    rw [h0, hb]
  unfold bidiffBivPS
  rw [map_mul, map_mul, map_mul, hinv_m2, toModBiv4_liftT1, toModBiv4_liftT2, map_mul, map_mul, hd1, hd2]
  simp only [hmc, hmap_phi, hs1, hs2, map_one, one_mul]
  exact hB4

/-- Table of the 9 verified `ModBiv4` bidifferentials on `{P1, P2, P3} × {V0, V1, V2}`. -/
def bidiff4_AB (i j : Fin 3) : ModBiv4 :=
  match i, j with
  | 0, 0 => ⟨⟨8585, 2120, 14992, 1079⟩, ⟨8593, 1842, 12241, 13792⟩, ⟨13693, 9987, 12004, 5326⟩, ⟨10747, 16103, 1355, 14101⟩⟩
  | 0, 1 => ⟨⟨4363, 11514, 10848, 11517⟩, ⟨15312, 5662, 10209, 15623⟩, ⟨1142, 10652, 7802, 954⟩, ⟨14932, 1796, 12936, 2605⟩⟩
  | 0, 2 => ⟨⟨7596, 4383, 12776, 16326⟩, ⟨446, 7596, 3589, 16502⟩, ⟨4405, 9618, 13943, 14000⟩, ⟨4044, 9641, 13478, 11123⟩⟩
  | 1, 0 => ⟨⟨6247, 1487, 7584, 16021⟩, ⟨12761, 14372, 10310, 1808⟩, ⟨5621, 904, 1008, 1146⟩, ⟨4576, 12463, 13106, 5511⟩⟩
  | 1, 1 => ⟨⟨4697, 6231, 710, 1855⟩, ⟨10724, 10432, 9342, 4731⟩, ⟨15154, 11132, 11134, 15175⟩, ⟨9157, 3702, 4733, 14688⟩⟩
  | 1, 2 => ⟨⟨3351, 7129, 14459, 15867⟩, ⟨14170, 5974, 3660, 8031⟩, ⟨6283, 14693, 12470, 9623⟩, ⟨9038, 13415, 12577, 2801⟩⟩
  | 2, 0 => ⟨⟨10681, 5076, 2789, 9766⟩, ⟨11164, 5323, 14413, 9433⟩, ⟨1155, 6410, 14204, 5592⟩, ⟨16502, 2246, 16725, 13600⟩⟩
  | 2, 1 => ⟨⟨1437, 6099, 13784, 7476⟩, ⟨4976, 3059, 8760, 1384⟩, ⟨15292, 7941, 9239, 14637⟩, ⟨8529, 13808, 15853, 13984⟩⟩
  | 2, 2 => ⟨⟨3015, 11485, 13722, 4059⟩, ⟨16311, 4614, 13519, 12933⟩, ⟨9819, 548, 1371, 13843⟩, ⟨6195, 13809, 6470, 11784⟩⟩

theorem toModBiv4_bidiffBivPS_P1_V0 : toModBiv4 (bidiffBivPS .P1 .V0 (by decide)) = bidiff4_AB 0 0 :=
  toModBiv4_bidiffBivPS_mc0 .P1 .V0 (by decide) (by decide) rfl rfl
    ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 16805, 6⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P1_V1 : toModBiv4 (bidiffBivPS .P1 .V1 (by decide)) = bidiff4_AB 0 1 :=
  toModBiv4_bidiffBivPS_mc0 .P1 .V1 (by decide) (by decide) rfl rfl
    ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 16805, 6⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P1_V2 : toModBiv4 (bidiffBivPS .P1 .V2 (by decide)) = bidiff4_AB 0 2 :=
  toModBiv4_bidiffBivPS_mc0 .P1 .V2 (by decide) (by decide) rfl rfl
    ⟨⟨1, 0, 16801, 18⟩, ⟨0, 0, 16805, 6⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P2_V0 : toModBiv4 (bidiffBivPS .P2 .V0 (by decide)) = bidiff4_AB 1 0 :=
  toModBiv4_bidiffBivPS_mc0 .P2 .V0 (by decide) (by decide) rfl rfl
    ⟨⟨1, 16805, 3, 16803⟩, ⟨2, 16801, 12, 16787⟩, ⟨3, 16795, 30, 16747⟩, ⟨4, 16787, 60, 16667⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P2_V1 : toModBiv4 (bidiffBivPS .P2 .V1 (by decide)) = bidiff4_AB 1 1 :=
  toModBiv4_bidiffBivPS_mc0 .P2 .V1 (by decide) (by decide) rfl rfl
    ⟨⟨1, 16805, 3, 16803⟩, ⟨2, 16801, 12, 16787⟩, ⟨3, 16795, 30, 16747⟩, ⟨4, 16787, 60, 16667⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P2_V2 : toModBiv4 (bidiffBivPS .P2 .V2 (by decide)) = bidiff4_AB 1 2 :=
  toModBiv4_bidiffBivPS_mc0 .P2 .V2 (by decide) (by decide) rfl rfl
    ⟨⟨4202, 4202, 11555, 2101⟩, ⟨12605, 10504, 10504, 3151⟩, ⟨11555, 6303, 3677, 3677⟩, ⟨14706, 3151, 13130, 9716⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P3_V0 : toModBiv4 (bidiffBivPS .P3 .V0 (by decide)) = bidiff4_AB 2 0 :=
  toModBiv4_bidiffBivPS_mc2 .P3 .V0 (by decide) (by decide) rfl rfl
    ⟨⟨12972, 13014, 13839, 411⟩, ⟨9158, 4896, 13446, 10885⟩, ⟨14624, 4385, 8789, 12329⟩, ⟨7479, 8304, 15497, 1057⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P3_V1 : toModBiv4 (bidiffBivPS .P3 .V1 (by decide)) = bidiff4_AB 2 1 :=
  toModBiv4_bidiffBivPS_mc2 .P3 .V1 (by decide) (by decide) rfl rfl
    ⟨⟨3838, 3788, 9272, 5904⟩, ⟨7651, 14007, 9667, 3570⟩, ⟨9525, 8248, 1697, 5987⟩, ⟨5134, 14270, 16533, 11323⟩⟩ _ (by decide +kernel) (by decide +kernel)

theorem toModBiv4_bidiffBivPS_P3_V2 : toModBiv4 (bidiffBivPS .P3 .V2 (by decide)) = bidiff4_AB 2 2 :=
  toModBiv4_bidiffBivPS_mc0 .P3 .V2 (by decide) (by decide) rfl rfl
    ⟨⟨3735, 2490, 1245, 11758⟩, ⟨14317, 14317, 15147, 8415⟩, ⟨1245, 1660, 12588, 8392⟩, ⟨5049, 8415, 8415, 6545⟩⟩ _ (by decide +kernel) (by decide +kernel)

/-- Mod-`7^5` formula for `pairThirdKindAll` when `m₁ = 0`, `n₁ = 0`, `m₀ mod 7^4 = c`, `n₀ mod 7^4 = d`. -/
theorem toZModPow5_pairThirdKindAll_zero_left_right (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    {m n : ℤ_[7]} {c d : ℕ}
    (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4)))
    (hn : PadicInt.toZModPow 4 n = (d : ZMod (7 ^ 4))) :
    PadicInt.toZModPow 5 (pairThirdKindAll Q₁ 0 m Q₂ hne 0 n) =
      ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)) 0 (c : ZMod (7 ^ 5)) 0 (d : ZMod (7 ^ 5)) := by
  rw [pairThirdKindAll_eq_doubleIntBidiff, toZModPow5_doubleIntBidiff, map_zero]
  have h75 : (7 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 4 = 0 := by decide
  have hd_lift : ∀ (x : ℤ_[7]) (k : ℕ), PadicInt.toZModPow 4 x = (k : ZMod (7 ^ 4)) →
      ∃ e : ZMod (7 ^ 5), PadicInt.toZModPow 5 x = (k : ZMod (7 ^ 5)) + (7 : ZMod (7 ^ 5)) ^ 4 * e := fun x k hx => by
    rcases (toZModPow_eq_zero_iff_dvd_seven_pow 4 (x - (k : ℤ_[7]))).mp (by rw [map_sub, map_natCast, hx, sub_self]) with ⟨e, he⟩
    refine ⟨PadicInt.toZModPow 5 e, ?_⟩
    have hx_eq : x = (k : ℤ_[7]) + (7 : ℤ_[7]) ^ 4 * e := by linear_combination he
    rw [hx_eq, map_add, map_natCast, map_mul, map_pow, map_ofNat]
  obtain ⟨em, hem⟩ := hd_lift m c hm
  obtain ⟨en, hen⟩ := hd_lift n d hn
  have hModSer4_shift : ∀ (S : ModSer4) (k : ZMod (7 ^ 5)) (e : ZMod (7 ^ 5)),
      ModSer4.evalInt5 S (k + 7 ^ 4 * e) = ModSer4.evalInt5 S k := fun S k e => by
    have h1 : (7 : ZMod (7 ^ 5)) * (k + 7 ^ 4 * e) = 7 * k := by linear_combination e * h75
    have h2 : (8428 : ZMod (7 ^ 5)) * (k + 7 ^ 4 * e) ^ 2 = 8428 * k ^ 2 := by
      have h8428 : (8428 : ZMod (7 ^ 5)) = 1204 * 7 := by decide
      rw [h8428]; linear_combination (1204 * (2 * k * e + 7 ^ 4 * e ^ 2)) * h75
    have h3 : (11319 : ZMod (7 ^ 5)) * (k + 7 ^ 4 * e) ^ 3 = 11319 * k ^ 3 := by
      have h11319 : (11319 : ZMod (7 ^ 5)) = 1617 * 7 := by decide
      rw [h11319]; linear_combination (1617 * (3 * k ^ 2 * e + 3 * k * 7 ^ 4 * e ^ 2 + 7 ^ 8 * e ^ 3)) * h75
    have h4 : (4802 : ZMod (7 ^ 5)) * (k + 7 ^ 4 * e) ^ 4 = 4802 * k ^ 4 := by
      have h4802 : (4802 : ZMod (7 ^ 5)) = 686 * 7 := by decide
      rw [h4802]; linear_combination (686 * (4 * k ^ 3 * e + 6 * k ^ 2 * 7 ^ 4 * e ^ 2 +
        4 * k * 7 ^ 8 * e ^ 3 + 7 ^ 12 * e ^ 4)) * h75
    unfold ModSer4.evalInt5
    calc 7 * S.c0 * (k + 7 ^ 4 * e) + 8428 * S.c1 * (k + 7 ^ 4 * e) ^ 2 +
            11319 * S.c2 * (k + 7 ^ 4 * e) ^ 3 + 4802 * S.c3 * (k + 7 ^ 4 * e) ^ 4
        = S.c0 * (7 * (k + 7 ^ 4 * e)) + S.c1 * (8428 * (k + 7 ^ 4 * e) ^ 2) +
            S.c2 * (11319 * (k + 7 ^ 4 * e) ^ 3) + S.c3 * (4802 * (k + 7 ^ 4 * e) ^ 4) := by ring
      _ = S.c0 * (7 * k) + S.c1 * (8428 * k ^ 2) +
            S.c2 * (11319 * k ^ 3) + S.c3 * (4802 * k ^ 4) := by rw [h1, h2, h3, h4]
      _ = 7 * S.c0 * k + 8428 * S.c1 * k ^ 2 + 11319 * S.c2 * k ^ 3 + 4802 * S.c3 * k ^ 4 := by ring
  rw [hem, hen]
  dsimp only [ModBiv4.evalDoubleInt5]
  rw [hModSer4_shift, hModSer4_shift, hModSer4_shift, hModSer4_shift, hModSer4_shift]

/-! ## Section 5: Mod-`7^5` `log7Pic0` and `h7Loc` Evaluation Helpers -/

/-- Mod-`7^5` value of `log7 (normRes (ptPlace P) (A / B))` at a primitive `ℤ_[7]`-point `P`. -/
theorem toZModPow5_log7_normRes_divHomRatio_pt {d : ℕ} {A B : Stage2.V d ℤ_[7]}
    {A5 B5 : Stage2.V d (ZMod (7 ^ 5))}
    (hA5 : Stage2.mapV d (PadicInt.toZModPow 5) A = A5)
    (hB5 : Stage2.mapV d (PadicInt.toZModPow 5) B = B5)
    {x y z : ℤ_[7]} (hQ : qfPoly (x : ℚ_[7]) (y : ℚ_[7]) (z : ℚ_[7]) = 0)
    (hne : (x : ℚ_[7]) ≠ 0 ∨ (y : ℚ_[7]) ≠ 0 ∨ (z : ℚ_[7]) ≠ 0)
    (hA_u : PadicInt.toZMod (Stage2.evalV d A x y z) ≠ 0)
    (hB_u : PadicInt.toZMod (Stage2.evalV d B x y z) ≠ 0)
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0) :
    let u := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
      Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
    let P := Stage2.mkPt (x : ℚ_[7]) (y : ℚ_[7]) (z : ℚ_[7]) hne hQ
    Stage2.ordAt (Stage2.ptPlace P) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace P) u.val ≠ 0 ∧
    PadicInt.toZModPow 5 (log7 (Stage2.normRes (Stage2.ptPlace P) u.val)) =
      log7Mod5 (Stage2.evalV d A5 (PadicInt.toZModPow 5 x) (PadicInt.toZModPow 5 y) (PadicInt.toZModPow 5 z)) -
      log7Mod5 (Stage2.evalV d B5 (PadicInt.toZModPow 5 x) (PadicInt.toZModPow 5 y) (PadicInt.toZModPow 5 z)) := by
  intro u P
  have hAQ : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) (x : ℚ_[7]) (y : ℚ_[7]) (z : ℚ_[7]) =
      ((Stage2.evalV d A x y z : ℤ_[7]) : ℚ_[7]) := (Stage2.mapV_evalV d (algebraMap ℤ_[7] ℚ_[7]) A x y z).symm
  have hBQ : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) (x : ℚ_[7]) (y : ℚ_[7]) (z : ℚ_[7]) =
      ((Stage2.evalV d B x y z : ℤ_[7]) : ℚ_[7]) := (Stage2.mapV_evalV d (algebraMap ℤ_[7] ℚ_[7]) B x y z).symm
  have hAe_ne : ((Stage2.evalV d A x y z : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 =>
    hA_u (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hBe_ne : ((Stage2.evalV d B x y z : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 =>
    hB_u (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hordA : Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne (Stage2.ptPlace P) = 0 := by
    have hnn := Stage2.divHom_nonneg d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne (Stage2.ptPlace P)
    simp only [Finsupp.zero_apply] at hnn
    have hnot := (Stage2.divHom_ptPlace_pos_iff d _ hA_ne _ _ _ hne hQ).not.mpr (by rw [hAQ]; exact hAe_ne)
    change ¬ (0 < Stage2.divHom d _ hA_ne (Stage2.ptPlace P)) at hnot; omega
  have hordB : Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne (Stage2.ptPlace P) = 0 := by
    have hnn := Stage2.divHom_nonneg d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne (Stage2.ptPlace P)
    simp only [Finsupp.zero_apply] at hnn
    have hnot := (Stage2.divHom_ptPlace_pos_iff d _ hB_ne _ _ _ hne hQ).not.mpr (by rw [hBQ]; exact hBe_ne)
    change ¬ (0 < Stage2.divHom d _ hB_ne (Stage2.ptPlace P)) at hnot; omega
  have hord_u : Stage2.ordAt (Stage2.ptPlace P) u = 0 := by
    have h1 : Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne (Stage2.ptPlace P) -
        Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne (Stage2.ptPlace P) =
        Stage2.ordAt (Stage2.ptPlace P) u := by
      simp [u, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
    omega
  have hnr : Stage2.normRes (Stage2.ptPlace P) u.val =
      ((Stage2.evalV d A x y z : ℤ_[7]) : ℚ_[7]) / ((Stage2.evalV d B x y z : ℤ_[7]) : ℚ_[7]) := by
    rw [← hAQ, ← hBQ]
    exact Stage2.normRes_ptPlace_divHomRatio _ _ hne hQ (by rw [hBQ]; exact hBe_ne)
  refine ⟨hord_u, by rw [hnr]; exact div_ne_zero hAe_ne hBe_ne, ?_⟩
  rw [hnr, log7_div hAe_ne hBe_ne, map_sub, toZModPow5_log7_unit hA_u, toZModPow5_log7_unit hB_u]
  rw [Stage2.mapV_evalV d (PadicInt.toZModPow 5) A, Stage2.mapV_evalV d (PadicInt.toZModPow 5) B, hA5, hB5]

/-- Computable mod-`7^5` value of `log7Pic0Q7 (jEmb P)` from the 3 `B3_A` readout roots `(cA0, cA1, cA2)`. -/
def log7Pic0Mod5OfRoots (cA0 cA1 cA2 : ℕ) (i : Fin 3) : ZMod (7 ^ 5) :=
  let evalOm := fun (Q : Disk11) (c : ℕ) =>
    let om := diskOmega5 Q i
    let cc : ZMod (7 ^ 5) := (c : ZMod (7 ^ 5))
    (7 * om.c0) * cc + (8428 * om.c1) * cc ^ 2 + (11319 * om.c2) * cc ^ 3 + (4802 * om.c3) * cc ^ 4
  (10074 : ZMod (7 ^ 5)) * (-(evalOm .P1 cA0 + evalOm .P2 cA1 + evalOm .P3 cA2))

/-- **Exact Mod-`7^5` `log7Pic0` Formula from `ChainReadoutResult`**! -/
theorem toZModPow5_log7Pic0_of_chain {px py pz : ℤ}
    {hne : (px : ℚ_[7]) ≠ 0 ∨ (py : ℚ_[7]) ≠ 0 ∨ (pz : ℚ_[7]) ≠ 0}
    {hQ : qfPoly (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) = 0}
    {fSteps5 : Fin 14 → List ℕ} {fWA5 fWB5 : List ℕ} {cA0 cA1 cA2 cB0 cB1 cB2 : ℕ}
    (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2)
    (i : Fin 3) :
    let P : Stage2.QfPoint ℚ_[7] := Stage2.mkPt (px : ℚ_[7]) (py : ℚ_[7]) (pz : ℚ_[7]) hne hQ
    PadicInt.toZModPow 5 (log7Pic0Q7 (Stage2.jEmb P) i) = log7Pic0Mod5OfRoots cA0 cA1 cA2 i := by
  intro P
  have h659 : 659 • Stage2.jEmb P =
      Stage2.mkPic0 (tinyDiv [(.P1, 0, res.mA0), (.P2, 0, res.mA1), (.P3, 0, res.mA2)]) (degDiv_tinyDiv _) := by
    have h1 : 659 • Stage2.jEmb P = Stage2.mkPic0
        (659 • (Finsupp.single (Stage2.ptPlace P) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1))
        (by rw [map_nsmul, map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
            have : Stage2.placeDeg (Stage2.Place.inf .P0 : Stage2.Place ℚ_[7]) = 1 := rfl; rw [this]; simp) := by
      have hns : ∀ (n : ℕ) (D : Stage2.Div ℚ_[7]) (hD : Stage2.degDiv D = 0),
          n • Stage2.mkPic0 D hD = Stage2.mkPic0 (n • D) (by rw [map_nsmul, hD, smul_zero]) := by
        intro n D hD; induction n with
        | zero =>
          rw [zero_nsmul]; symm; rw [Stage2.mkPic0_eq_zero_iff]; exact ⟨1, by simp [Stage2.divFuncRaw_one]⟩
        | succ k ih =>
          rw [succ_nsmul', ih, ← Stage2.mkPic0_add]; exact mkPic0_congr (succ_nsmul' D k).symm _ _
      exact hns 659 _ _
    rw [h1, mkPic0_congr res.hdecompA _ (by
      rw [map_add, degDiv_tinyDiv, Stage2.degDiv_divFuncRaw, add_zero]),
      Stage2.mkPic0_add (degDiv_tinyDiv _) (Stage2.degDiv_divFuncRaw _)]
    have hpr : ∀ u : (Stage2.QfFuncField ℚ_[7])ˣ,
        Stage2.mkPic0 (Stage2.divFuncRaw u) (Stage2.degDiv_divFuncRaw u) = 0 := fun u =>
      (Stage2.mkPic0_eq_zero_iff _).mpr ⟨u, rfl⟩
    rw [hpr, add_zero]
  rw [log7Pic0Q7_eq_of_tinyList _ h659 i]
  simp only [tinyIntOmega, intOmega_zero, zero_sub, add_zero, map_mul, toZModPow5_inv659Z7,
    map_add, map_neg, toZModPow5_intOmega_of_toZModPow4 .P1 i res.hmA0,
    toZModPow5_intOmega_of_toZModPow4 .P2 i res.hmA1,
    toZModPow5_intOmega_of_toZModPow4 .P3 i res.hmA2, log7Pic0Mod5OfRoots]
  ring

/-- Assemble a `ChainReadoutResult` from `BaseE1Cert`, 14 `KmFlipCert`s, and 2 `ReadoutCert`s! -/
theorem chainReadoutResult_of_certs (base : BaseE1Cert) (hbase : base.check = true)
    (heval : ∀ r : Fin 6, Stage2.evalV 3 (base.gVec r) base.px base.py base.pz = 0)
    (hmulZ : ∀ r : Fin 6, Stage2.mulV 1 3 (Z_V1 ℤ) (base.gVec r) = Stage2.mulV 1 3 (Stage2.L0_V1 ℤ) (base.hVec r))
    (hne : (base.px : ℚ_[7]) ≠ 0 ∨ (base.py : ℚ_[7]) ≠ 0 ∨ (base.pz : ℚ_[7]) ≠ 0)
    (hQ : qfPoly (base.px : ℚ_[7]) (base.py : ℚ_[7]) (base.pz : ℚ_[7]) = 0)
    (hL0_ne : (base.py : ℚ_[7]) + 3 * (base.pz : ℚ_[7]) ≠ 0)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 : KmFlipCert)
    (h0 : s0.check base.B1_5 base.B1_5 = true)
    (h1 : s1.check s0.Bflip_5 s0.Bflip_5 = true)
    (h2 : s2.check base.B1_5 s1.Bflip_5 = true)
    (h3 : s3.check s2.Bflip_5 s2.Bflip_5 = true)
    (h4 : s4.check s3.Bflip_5 s3.Bflip_5 = true)
    (h5 : s5.check s4.Bflip_5 s4.Bflip_5 = true)
    (h6 : s6.check base.B1_5 s5.Bflip_5 = true)
    (h7 : s7.check s6.Bflip_5 s6.Bflip_5 = true)
    (h8 : s8.check s7.Bflip_5 s7.Bflip_5 = true)
    (h9 : s9.check s8.Bflip_5 s8.Bflip_5 = true)
    (h10 : s10.check s9.Bflip_5 s9.Bflip_5 = true)
    (h11 : s11.check s0.Bflip_5 s10.Bflip_5 = true)
    (h12 : s12.check base.B1_5 s11.Bflip_5 = true)
    (h13 : s13.check s12.Bflip_5 W0_list5 = true)
    (rcA rcB : ReadoutCert)
    (hrcA : rcA.check readoutSpecCertA s13.Bflip_5 = true)
    (hrcB : rcB.check readoutSpecCertB s13.Bflip_5 = true)
    (hdA0 : (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P1).c0 = 0 ∧ (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P1).c1 ≠ 0)
    (hdA1 : (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P2).c0 = 0 ∧ (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P2).c1 ≠ 0)
    (hdA2 : (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P3).c0 = 0 ∧ (evalDualZ7_4 (rcA.fW_5 s13.Bflip_5) .P3).c1 ≠ 0)
    (hrA0 : evalModSer5AtSevenMul (evalListModSer5 4 (rcA.fW_5 s13.Bflip_5) .P1) (rcA.c0 : ZMod (7 ^ 5)) = 0)
    (hrA1 : evalModSer5AtSevenMul (evalListModSer5 4 (rcA.fW_5 s13.Bflip_5) .P2) (rcA.c1 : ZMod (7 ^ 5)) = 0)
    (hrA2 : evalModSer5AtSevenMul (evalListModSer5 4 (rcA.fW_5 s13.Bflip_5) .P3) (rcA.c2 : ZMod (7 ^ 5)) = 0)
    (hdB0 : (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V0).c0 = 0 ∧ (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V0).c1 ≠ 0)
    (hdB1 : (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V1).c0 = 0 ∧ (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V1).c1 ≠ 0)
    (hdB2 : (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V2).c0 = 0 ∧ (evalDualZ7_4 (rcB.fW_5 s13.Bflip_5) .V2).c1 ≠ 0)
    (hrB0 : evalModSer5AtSevenMul (evalListModSer5 4 (rcB.fW_5 s13.Bflip_5) .V0) (rcB.c0 : ZMod (7 ^ 5)) = 0)
    (hrB1 : evalModSer5AtSevenMul (evalListModSer5 4 (rcB.fW_5 s13.Bflip_5) .V1) (rcB.c1 : ZMod (7 ^ 5)) = 0)
    (hrB2 : evalModSer5AtSevenMul (evalListModSer5 4 (rcB.fW_5 s13.Bflip_5) .V2) (rcB.c2 : ZMod (7 ^ 5)) = 0) :
    Nonempty (ChainReadoutResult base.px base.py base.pz hne hQ
      (fun k => ((![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] : Fin 14 → KmFlipCert) k).fVec5)
      (rcA.fW_5 s13.Bflip_5) (rcB.fW_5 s13.Bflip_5)
      rcA.c0 rcA.c1 rcA.c2 rcB.c0 rcB.c1 rcB.c2) := by
  obtain ⟨E_norm, b_norm, fSteps, hfSteps_ne, hE_nn, hE_deg, hb_span, hb_5, hf_5, hchain⟩ :=
    kmChain14_lift base hbase heval hmulZ hne hQ hL0_ne
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨fWA, hfWA_ne, mA0, mA1, mA2, hfWA_5, hmA0, hmA1, hmA2, hroA⟩ :=
    readout_lift_mod5 readoutSpecA hE_nn hE_deg b_norm hb_span s13.Bflip_5 hb_5
      rcA hrcA hdA0 hdA1 hdA2 hrA0 hrA1 hrA2
  obtain ⟨fWB, hfWB_ne, mB0, mB1, mB2, hfWB_5, hmB0, hmB1, hmB2, hroB⟩ :=
    readout_lift_mod5 readoutSpecB hE_nn hE_deg b_norm hb_span s13.Bflip_5 hb_5
      rcB hrcB hdB0 hdB1 hdB2 hrB0 hrB1 hrB2
  refine ⟨⟨fSteps, hfSteps_ne, hf_5, fWA, hfWA_ne, hfWA_5, mA0, mA1, mA2, hmA0, hmA1, hmA2,
    fWB, hfWB_ne, hfWB_5, mB0, mB1, mB2, hmB0, hmB1, hmB2, ?_, ?_⟩⟩
  · rw [hchain, hroA]
    have hA_eq : tinyDiv [(readoutSpecCertA.T.q0, 0, mA0), (readoutSpecCertA.T.q1, 0, mA1),
        (readoutSpecCertA.T.q2, 0, mA2)] = tinyDiv [(.P1, 0, mA0), (.P2, 0, mA1), (.P3, 0, mA2)] := rfl
    rw [hA_eq]; simp only [Stage2.divFuncRaw_mul]; abel
  · rw [hchain, hroB]
    have hB_eq : tinyDiv [(readoutSpecCertB.T.q0, 0, mB0), (readoutSpecCertB.T.q1, 0, mB1),
        (readoutSpecCertB.T.q2, 0, mB2)] = tinyDiv [(.V0, 0, mB0), (.V1, 0, mB1), (.V2, 0, mB2)] := rfl
    rw [hB_eq]; simp only [Stage2.divFuncRaw_mul]; abel

end BdmtvSplitCartan13.Stage4
