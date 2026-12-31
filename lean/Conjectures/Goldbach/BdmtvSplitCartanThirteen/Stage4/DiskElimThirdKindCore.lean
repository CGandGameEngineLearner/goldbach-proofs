import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocal
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRT
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ColemanGrossHeight

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination: Third-Kind Core & Global Ratios `ν₁, ν₂, ν₄`

1. **Universal Unit Power-Series Extraction (`exists_unit_ps_on_disk`)**:
   Any rational function `f ∈ (QfFuncField ℚ_[7])ˣ` whose zeros and poles avoid disk `Q` mod `7`
   admits a unit power series `fQ_ps ∈ PowerSeries ℤ_[7]` matching `dlogRatio f` and
   `log7 (evalDiv f (tinyDiv [(Q, m, 0)]))` on disk `Q`.
2. **Universal Local Residue Formula (`ptLaurentEmb_dlogRatio_sub_ord_invT`)**.
3. **Global Third-Kind Differential Ratios `ν₁, ν₂, ν₄`** (`nuFunc`, `nuPullPS`), their disk
   pullbacks, exact residues at `P0, P1, P2, P4`, and regularity at all other places.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

/-! ## Section 1: Universal Unit Power-Series Extraction & Local Residue of `dlogRatio` -/

lemma coeff0_mul_ps {R : Type*} [CommRing R] (a b : PowerSeries R) :
    PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
  rw [ps_coeff_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero]

lemma coeff1_mul_ps {R : Type*} [CommRing R] (a b : PowerSeries R) :
    PowerSeries.coeff 1 (a * b) =
      PowerSeries.coeff 0 a * PowerSeries.coeff 1 b + PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
  rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ]

lemma coeff_succ_X_mul_ps {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [ps_coeff_mul_eq_sum, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro b _ hb; simp [PowerSeries.coeff_X, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma ptPlace_mkPt_fin {x y z : ℚ_[7]} (hz : z ≠ 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0) :
    let a := x / z; let b := y / z
    have hQ1 : qfPoly a b 1 = 0 := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      have hh := Stage2.qfPoly_homog z⁻¹ x y z
      rw [hQ, mul_zero] at hh
      simpa only [a, b, div_eq_inv_mul, h1] using hh
    Stage2.ptPlace (Stage2.mkPt x y z hne hQ) = Stage2.Place.fin (Stage2.affPtSpectrum a b hQ1) := by
  intro a b hQ1
  have hpt : Stage2.mkPt x y z hne hQ = Stage2.mkAffPt a b hQ1 :=
    Stage2.mkPt_eq_iff.mpr ⟨z, hz, (mul_div_cancel₀ x hz).symm, (mul_div_cancel₀ y hz).symm, (mul_one z).symm⟩
  rw [hpt, Stage2.ptPlace_mkAffPt]

/-- For any `f : (QfFuncField ℚ_[7])ˣ` whose zeros `Dp` and poles `Dm` avoid disk `Q` mod `7`,
extracts a unit power series `fQ_ps : PowerSeries ℤ_[7]` matching `dlogRatio f` and
`log7 (evalDiv f (tinyDiv [(Q, m, 0)]))` on disk `Q`. -/
theorem exists_unit_ps_on_disk (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (Dp Dm : Stage2.Div ℚ_[7]) (hDp : 0 ≤ Dp) (hDm : 0 ≤ Dm)
    (hf_sub : Stage2.divFuncRaw f = Dp - Dm)
    (Q : Disk11)
    (hQp : redDiv7 Dp (Stage2.ptPlace (diskPt7 Q)) = 0)
    (hQm : redDiv7 Dm (Stage2.ptPlace (diskPt7 Q)) = 0) :
    ∃ (fQ_ps : PowerSeries ℤ_[7]) (hfQ : PadicInt.toZMod (PowerSeries.constantCoeff fQ_ps) ≠ 0),
      let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ)).unit⁻¹.1
      let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
        (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
      ptLaurentEmb Q 0 (dlogRatio f.val) * ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (derivPS fQ_ps * invFQ) ∧
      ∀ m : ℤ_[7],
        log7 (Stage2.evalDiv f (tinyDiv [(Q, m, 0)])) = intPS (derivPS fQ_ps * invFQ) m := by
  let D0 : Stage2.Div (ZMod 7) := redDiv7 Dm
  have hD0_nn : 0 ≤ D0 := redDiv7_nonneg hDm
  have hD0_deg : Stage2.degDiv D0 = Stage2.degDiv Dm := degDiv_redDiv7 Dm
  have hDm_deg_nn : 0 ≤ Stage2.degDiv Dm := Stage2.degDiv_nonneg_of_nonneg hDm
  let S : Finset (Stage2.Place (ZMod 7)) := {Stage2.ptPlace (diskPt7 Q)}
  let d : ℕ := (Stage2.degDiv Dm).toNat + 3
  have hd_bnd : (Stage2.degDiv D0).toNat + (∑ v ∈ S, Stage2.placeDeg v) + 7 ≤ 4 * d := by
    simp only [S, Finset.sum_singleton, Stage2.placeDeg_ptPlace, hD0_deg]; omega
  obtain ⟨gbar, hgbar_ne, hgbar_mem, hgbar_ord⟩ := exists_avoiding_hom_mod7 D0 hD0_nn S d hd_bnd
  have hsp_eq : Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d Dm) = Stage2.homSpace d D0 := by
    have h1 := Stage2.specSubspace_homSpace_eq (R := ℤ_[7]) (d := d) PadicInt.toZMod hDm (by omega)
    rwa [← Stage2.specDiv_of_nonneg (R := ℤ_[7]) PadicInt.toZMod hDm] at h1
  have hlift : ∃ B : Stage2.V d ℤ_[7],
      B ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d Dm) ∧ Stage2.mapV d PadicInt.toZMod B = gbar := by
    refine Submodule.span_induction (p := fun w _ =>
      ∃ B : Stage2.V d ℤ_[7], B ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d Dm) ∧
        Stage2.mapV d PadicInt.toZMod B = w) ?_ ?_ ?_ ?_ (hsp_eq.symm ▸ hgbar_mem)
    · rintro _ ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, Stage2.mapV_zero d _⟩
    · rintro _ _ _ _ ⟨B1, hB1, rfl⟩ ⟨B2, hB2, rfl⟩
      exact ⟨B1 + B2, Submodule.add_mem _ hB1 hB2, Stage2.mapV_add d _ B1 B2⟩
    · rintro c _ _ ⟨B, hB, rfl⟩
      refine ⟨(c.val : ℤ_[7]) • B, Submodule.smul_mem _ _ hB, ?_⟩
      rw [Stage2.mapV_smul, map_natCast, ZMod.natCast_zmod_val]
  rcases hlift with ⟨B, hB_lat, hB_red⟩
  set BQ7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B
  have hB_ne : BQ7 ≠ 0 := by
    intro h0; apply hgbar_ne; rw [← hB_red]; ext t
    simp [Stage2.mapV, PadicInt.coe_eq_zero.mp (congrFun h0 t)]
  have hfB_mem : f.val * Stage2.toFuncField d BQ7 ∈ Stage2.rrSpace (d • Stage2.H_Z ℚ_[7]) := by
    intro h0 p
    have hu : Units.mk0 (f.val * Stage2.toFuncField d BQ7) h0 = f * Stage2.toFuncFieldUnit d BQ7 hB_ne := by ext; rfl
    rw [hu, Stage2.ordAt_mul]
    have h1 : Dm p ≤ Stage2.divHom d BQ7 hB_ne p := hB_lat hB_ne p
    have h2 := congrFun (congrArg DFunLike.coe hf_sub) p
    have h3 : 0 ≤ Dp p := hDp p
    simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢; omega
  obtain ⟨A0, hA0_eq⟩ := Stage2.toFuncField_surj_rrSpace d hfB_mem
  have hA0_ne : A0 ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (Stage2.toFuncFieldUnit d BQ7 hB_ne).ne_zero
    (by change f.val * Stage2.toFuncField d BQ7 = 0; rw [← hA0_eq, h0, map_zero])
  obtain ⟨c, A, hc_ne, hA_eq, hA_red_ne⟩ := Stage2.exists_primitive_rep_V (R := ℤ_[7]) d PadicInt.toZMod hA0_ne
  set AQ7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A
  have hA_ne : AQ7 ≠ 0 := by rw [← hA_eq]; exact smul_ne_zero hc_ne hA0_ne
  let cU : (Stage2.QfFuncField ℚ_[7])ˣ := Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
    (fun h0 => hc_ne ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm)))
  have hB_ordQ : Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    rw [hgbar_ord _ (Finset.mem_singleton_self _)]; exact hQm
  have hA_ordQ : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod A) hA_red_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    have hrA : redDiv7 (Stage2.divHom d AQ7 hA_ne) =
        Stage2.divHom d (Stage2.mapV d PadicInt.toZMod A) hA_red_ne :=
      Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod A hA_red_ne
    have hrB : redDiv7 (Stage2.divHom d BQ7 hB_ne) = Stage2.divHom d gbar hgbar_ne := by
      have h1 : redDiv7 (Stage2.divHom d BQ7 hB_ne) =
          Stage2.divHom d (Stage2.mapV d PadicInt.toZMod B) (by rwa [hB_red]) :=
        Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod B (by rwa [hB_red])
      exact h1.trans (by subst hB_red; rfl)
    have hdiv_A : Stage2.divHom d AQ7 hA_ne = Stage2.divFuncRaw f + Stage2.divHom d BQ7 hB_ne := by
      ext p; simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply]
      have hu : Stage2.toFuncFieldUnit d AQ7 hA_ne = cU * f * Stage2.toFuncFieldUnit d BQ7 hB_ne := by
        ext; simp only [Units.val_mul, Units.val_mk0, Stage2.toFuncFieldUnit, cU]
        rw [← hA_eq, map_smul, Algebra.smul_def, hA0_eq, mul_assoc]
      rw [hu, Stage2.ordAt_mul, Stage2.ordAt_mul, Stage2.ordAt_const p hc_ne, zero_add]; ring
    rw [← hrA, hdiv_A, map_add, hrB, hf_sub, map_sub]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, hQp, hQm, hB_ordQ, sub_self, zero_add]
  have huA_nz : PadicInt.toZMod (PowerSeries.constantCoeff (evalV_PS d A Q)) ≠ 0 :=
    isUnit_cofactor_of_mod7_ord (∅ : Finset Unit) (fun _ => 0) d A
      (Stage2.mapV d PadicInt.toZMod A) rfl hA_red_ne Q (by simpa using hA_ordQ) (evalV_PS d A Q) (by simp)
  have huB_nz : PadicInt.toZMod (PowerSeries.constantCoeff (evalV_PS d B Q)) ≠ 0 :=
    isUnit_cofactor_of_mod7_ord (∅ : Finset Unit) (fun _ => 0) d B gbar hB_red hgbar_ne Q
      (by simpa using hB_ordQ) (evalV_PS d B Q) (by simp)
  let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr huB_nz)).unit⁻¹.1
  have huB_inv : evalV_PS d B Q * uBInv = 1 :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr huB_nz)).mul_val_inv
  let fQ_ps : PowerSeries ℤ_[7] := evalV_PS d A Q * uBInv
  have hfQ_nz : PadicInt.toZMod (PowerSeries.constantCoeff fQ_ps) ≠ 0 := by
    have hprod1 : PadicInt.toZMod (PowerSeries.constantCoeff (evalV_PS d B Q)) *
        PadicInt.toZMod (PowerSeries.constantCoeff uBInv) = 1 := by
      rw [← map_mul, ← map_mul, huB_inv, map_one, map_one]
    have hinv_nz : PadicInt.toZMod (PowerSeries.constantCoeff uBInv) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hprod1; exact zero_ne_one hprod1
    dsimp only [fQ_ps]; rw [map_mul, map_mul]; exact mul_ne_zero huA_nz hinv_nz
  let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).unit⁻¹.1
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
  let fUnit : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d AQ7 hA_ne / Stage2.toFuncFieldUnit d BQ7 hB_ne
  have hfUnit_eq : fUnit = cU * f := by
    ext; simp only [fUnit, cU, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, Stage2.toFuncFieldUnit]
    have hB_ff : Stage2.toFuncField d BQ7 ≠ 0 := (Stage2.toFuncFieldUnit d BQ7 hB_ne).ne_zero
    rw [← hA_eq, map_smul, Algebra.smul_def, hA0_eq, div_eq_iff hB_ff]; ring
  have hfQ_emb : ptLaurentEmb Q 0 fUnit.val = ψ fQ_ps := by
    have h1 : ptLaurentEmb Q 0 fUnit.val = ψ (evalV_PS d A Q) / ψ (evalV_PS d B Q) := by
      change ptLaurentEmb Q 0 (Stage2.toFuncField d AQ7 / Stage2.toFuncField d BQ7) = _
      rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7,
        shiftPS_zero, shiftPS_zero, shiftPS_zero]
      exact div_div_div_cancel_right₀ (by simpa [shiftPS_zero] using pow_ne_zero d (disk_zPS_shift_Q7_ne_zero Q 0)) _ _
    have huBL : ψ (evalV_PS d B Q) * ψ uBInv = 1 := by rw [← map_mul, huB_inv, map_one]
    have huB_ne : ψ (evalV_PS d B Q) ≠ 0 := fun h0 => by rw [h0, zero_mul] at huBL; exact zero_ne_one huBL
    rw [h1, div_eq_iff huB_ne]; dsimp only [fQ_ps]; rw [map_mul, mul_assoc, mul_comm (ψ uBInv), huBL, mul_one]
  refine ⟨fQ_ps, hfQ_nz, ?_, ?_⟩
  · have hdlog_c : dlogRatio fUnit.val = dlogRatio f.val := by
      have h1 := ptLaurentEmb_dlogRatio Q 0 fUnit.ne_zero
      have h2 := ptLaurentEmb_dlogRatio Q 0 f.ne_zero
      have hc_emb : ptLaurentEmb Q 0 fUnit.val = HahnSeries.C c * ptLaurentEmb Q 0 f.val := by
        rw [hfUnit_eq, Units.val_mul, map_mul]; dsimp only [cU]; rw [Units.val_mk0, ptLaurentEmb_algebraMap_Q7]
      rw [hc_emb, laurentDeriv_mul, laurentDeriv_C, zero_mul, zero_add] at h1
      have hcL : HahnSeries.C (Γ := ℤ) c ≠ 0 := fun h0 =>
        hc_ne (by simpa using congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0)
      rw [mul_div_mul_left _ _ hcL, ← h2] at h1
      have hω_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec Q).omegaPullPS 2))) ≠ 0 := by
        rw [shiftPS_zero]
        have hz_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (diskSpec Q).zPS) ≠ 0 := by
          simpa [shiftPS_zero] using disk_zPS_shift_Q7_ne_zero Q 0
        have hs_ne : ((diskSpec Q).sign : ℚ_[7]) ≠ 0 := by dsimp [DiskSpec.sign]; cases (diskSpec Q).chart <;> norm_num
        have hi_ne : ((PowerSeries.coeff 0 (diskSpec Q).invDQPS : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
          intro h0; have hz := PadicInt.coe_eq_zero.mp h0
          have hm := congrArg (PowerSeries.coeff 0) (diskSpec Q).invDQPS_mul
          rw [coeff0_mul_ps, hz, zero_mul, PowerSeries.coeff_one] at hm; simp at hm
        have hu_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C (diskSpec Q).sign * (diskSpec Q).invDQPS)) ≠ 0 := by
          intro h0; have hc0 := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hc0
          exact (mul_ne_zero hs_ne hi_ne) hc0
        have hωs : (diskSpec Q).omegaPullPS 2 = (PowerSeries.C (diskSpec Q).sign * (diskSpec Q).invDQPS) * (diskSpec Q).zPS := by
          dsimp [DiskSpec.omegaPullPS]; ring
        rw [hωs, map_mul, map_mul]; exact mul_ne_zero hu_ne hz_ne
      exact (ptLaurentEmb Q 0).injective (mul_right_cancel₀ hω_ne h1)
    rw [← hdlog_c]
    have hdl := ptLaurentEmb_dlogRatio Q 0 fUnit.ne_zero
    rw [shiftPS_zero, hfQ_emb] at hdl
    change ptLaurentEmb Q 0 (dlogRatio fUnit.val) * ψ ((diskSpec Q).omegaPullPS 2) = laurentDeriv (ψ fQ_ps) / ψ fQ_ps at hdl
    rw [hdl]
    have hfL : ψ fQ_ps * ψ invFQ = 1 := by
      rw [← map_mul, (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).mul_val_inv, map_one]
    have hf_ne' : ψ fQ_ps ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfL; exact zero_ne_one hfL
    have hder : laurentDeriv (ψ fQ_ps) = ψ (derivPS fQ_ps) := by
      change laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) fQ_ps)) = _
      rw [laurentDeriv_ofPS, psDeriv_map, psDeriv_eq_derivPS]; rfl
    rw [hder, div_eq_iff hf_ne', map_mul, mul_assoc, mul_comm (ψ invFQ), hfL, mul_one]
  · intro m
    have hlog := log7_evalPS_div_eq_intPS_logDeriv fQ_ps hfQ_nz m 0
    dsimp only at hlog; rw [intPS_zero, sub_zero] at hlog
    rw [← hlog]; congr 1
    have hev_AB : ∀ (g : Stage2.V d ℤ_[7]) (n : ℤ_[7]),
        Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g)
          ((diskParam Q n).1 : ℚ_[7]) ((diskParam Q n).2.1 : ℚ_[7]) ((diskParam Q n).2.2 : ℚ_[7]) =
        ((evalPS (7 * n) (dvd_mul_right 7 n) (evalV_PS d g Q) : ℤ_[7]) : ℚ_[7]) := fun g n => by
      rw [evalV_PS, Stage2.mapV_evalV]
      have hmc : Stage2.mapV d (evalPS (7 * n) (dvd_mul_right 7 n)) (Stage2.mapV d PowerSeries.C g) = g := by
        funext t; simp [Stage2.mapV, evalPS_C]
      rw [hmc]; exact (Stage2.mapV_evalV d (algebraMap ℤ_[7] ℚ_[7]) g _ _ _).symm
    have hev_nz : ∀ (u : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0 →
        ∀ n : ℤ_[7], ((evalPS (7 * n) (dvd_mul_right 7 n) u : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun u hu n h0 => by
      have hz := PadicInt.coe_eq_zero.mp h0
      have hm := toZMod_evalPS (dvd_mul_right 7 n) u
      rw [hz, map_zero] at hm; exact hu hm.symm
    have hA1 : Stage2.evalV d AQ7 ((diskParam Q m).1 : ℚ_[7])
        ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
      rw [hev_AB]; exact hev_nz _ huA_nz m
    have hB1 : Stage2.evalV d BQ7 ((diskParam Q m).1 : ℚ_[7])
        ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
      rw [hev_AB]; exact hev_nz _ huB_nz m
    have hA0' : Stage2.evalV d AQ7 ((diskParam Q 0).1 : ℚ_[7])
        ((diskParam Q 0).2.1 : ℚ_[7]) ((diskParam Q 0).2.2 : ℚ_[7]) ≠ 0 := by
      rw [hev_AB]; exact hev_nz _ huA_nz 0
    have hB0' : Stage2.evalV d BQ7 ((diskParam Q 0).1 : ℚ_[7])
        ((diskParam Q 0).2.1 : ℚ_[7]) ((diskParam Q 0).2.2 : ℚ_[7]) ≠ 0 := by
      rw [hev_AB]; exact hev_nz _ huB_nz 0
    have hev_fUnit : Stage2.evalDiv fUnit (tinyDiv [(Q, m, 0)]) =
        ((evalPS (7 * m) (dvd_mul_right 7 m) fQ_ps : ℤ_[7]) : ℚ_[7]) /
        ((evalPS (7 * 0) (dvd_mul_right 7 0) fQ_ps : ℤ_[7]) : ℚ_[7]) := by
      have hdiv := Stage2.evalDiv_divHomRatio_ptPlace (d := d) (F := ℚ_[7])
        (hne1 := diskParam_coe_ne Q m) (hQ1 := diskParam_coe_qfPoly Q m)
        (hne2 := diskParam_coe_ne Q 0) (hQ2 := diskParam_coe_qfPoly Q 0) hA1 hB1 hA0' hB0'
      have hu_eq : Stage2.toFuncFieldUnit d AQ7 (fun h => hA1 (by rw [h, Stage2.evalV_zero])) /
          Stage2.toFuncFieldUnit d BQ7 (fun h => hB1 (by rw [h, Stage2.evalV_zero])) = fUnit := by ext; rfl
      dsimp only at hdiv; rw [hu_eq] at hdiv
      change Stage2.evalDiv fUnit
          (Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 -
           Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1) = _ at hdiv
      have ht : tinyDiv [(Q, m, 0)] =
          Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 -
          Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 := by simp [tinyDiv]
      rw [ht, hdiv, hev_AB A m, hev_AB B m, hev_AB A 0, hev_AB B 0]
      have hq_ev : ∀ n : ℤ_[7],
          ((evalPS (7 * n) (dvd_mul_right 7 n) (evalV_PS d A Q) : ℤ_[7]) : ℚ_[7]) /
          ((evalPS (7 * n) (dvd_mul_right 7 n) (evalV_PS d B Q) : ℤ_[7]) : ℚ_[7]) =
          ((evalPS (7 * n) (dvd_mul_right 7 n) fQ_ps : ℤ_[7]) : ℚ_[7]) := fun n => by
        have hinv : ((evalPS (7 * n) (dvd_mul_right 7 n) (evalV_PS d B Q) : ℤ_[7]) : ℚ_[7]) *
            ((evalPS (7 * n) (dvd_mul_right 7 n) uBInv : ℤ_[7]) : ℚ_[7]) = 1 := by
          rw [← PadicInt.coe_mul, ← map_mul, huB_inv, map_one, PadicInt.coe_one]
        dsimp only [fQ_ps]; rw [map_mul, PadicInt.coe_mul, div_eq_iff (hev_nz _ huB_nz n),
          mul_assoc, mul_comm ((evalPS (7 * n) (dvd_mul_right 7 n) uBInv : ℤ_[7]) : ℚ_[7]), hinv, mul_one]
      rw [hq_ev m, hq_ev 0]
    have hzero_of_red0 : ∀ (D : Stage2.Div ℚ_[7]) (_ : 0 ≤ D),
        redDiv7 D (Stage2.ptPlace (diskPt7 Q)) = 0 → ∀ n : ℤ_[7], D (Stage2.ptPlace (diskParamPt Q n)) = 0 := by
      intro D hD hred0 n; by_contra hne
      have hle : Finsupp.single (Stage2.ptPlace (diskParamPt Q n)) (1 : ℤ) ≤ D := by
        intro u
        by_cases hu : u = Stage2.ptPlace (diskParamPt Q n)
        · subst hu; rw [Finsupp.single_eq_same]; have hDu := hD (Stage2.ptPlace (diskParamPt Q n))
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hDu; omega
        · rw [Finsupp.single_eq_of_ne hu]; exact hD u
      have hsub_nn : 0 ≤ D - Finsupp.single (Stage2.ptPlace (diskParamPt Q n)) (1 : ℤ) := sub_nonneg.mpr hle
      have hred_nn : 0 ≤ redDiv7 (D - Finsupp.single (Stage2.ptPlace (diskParamPt Q n)) (1 : ℤ)) :=
        redDiv7_nonneg hsub_nn
      rw [map_sub] at hred_nn
      have h1' := (sub_nonneg.mp hred_nn) (Stage2.ptPlace (diskPt7 Q))
      rw [redDiv7_ptPlace, redPt7_diskParamPt, Finsupp.single_eq_same, hred0] at h1'; omega
    have hord_f : ∀ v ∈ (tinyDiv [(Q, m, 0)]).support, Stage2.ordAt v f = 0 := by
      intro v hv
      have hmem : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
        by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv
        apply hv
        simp only [tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2, sub_self]
      rcases hmem with rfl | rfl
      · have h1 := congrFun (congrArg DFunLike.coe hf_sub) (Stage2.ptPlace (diskParamPt Q m))
        simp only [Stage2.divFuncRaw_apply, Finsupp.sub_apply] at h1
        rw [h1, hzero_of_red0 Dp hDp hQp, hzero_of_red0 Dm hDm hQm, sub_self]
      · have h1 := congrFun (congrArg DFunLike.coe hf_sub) (Stage2.ptPlace (diskParamPt Q 0))
        simp only [Stage2.divFuncRaw_apply, Finsupp.sub_apply] at h1
        rw [h1, hzero_of_red0 Dp hDp hQp, hzero_of_red0 Dm hDm hQm, sub_self]
    have hdeg_c : Stage2.evalDiv cU (tinyDiv [(Q, m, 0)]) = 1 := by
      have ht : tinyDiv [(Q, m, 0)] =
          Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 - Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 := by
        simp [tinyDiv]
      rw [ht, sub_eq_add_neg,
        Stage2.evalDiv_add cU (fun p _ => Stage2.ordAt_const p hc_ne) (fun p _ => Stage2.ordAt_const p hc_ne),
        show -(Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ)) =
          (-1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ) by simp,
        Stage2.evalDiv_zsmul cU (-1) (fun p _ => Stage2.ordAt_const p hc_ne),
        Stage2.evalDiv_single cU _ 1, Stage2.evalDiv_single cU _ 1]
      have hnr : ∀ P : Stage2.QfPoint ℚ_[7], Stage2.normRes (Stage2.ptPlace P) cU.val = c := fun P => by
        change Stage2.normRes (Stage2.ptPlace P) (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c) = c
        rw [Stage2.normRes_const, Stage2.placeDeg_ptPlace, pow_one]
      rw [hnr, hnr, zpow_one, zpow_neg_one, mul_inv_cancel₀ hc_ne]
    rw [← hev_fUnit, hfUnit_eq, Stage2.evalDiv_mul cU f (fun p _ => Stage2.ordAt_const p hc_ne) hord_f,
      hdeg_c, one_mul]

/-- Universal local residue formula for `dlogRatio f` at ANY `ℚ_[7]`-point `diskParamPt Q m`. -/
theorem ptLaurentEmb_dlogRatio_sub_ord_invT (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (Q : Disk11) (m : ℤ_[7]) :
    ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb Q m (dlogRatio f.val) *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) -
      HahnSeries.C (Γ := ℤ) ((Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) f : ℤ) : ℚ_[7]) *
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]))⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
  let L := ptLaurentEmb Q m f.val
  have hL_ne : L ≠ 0 := fun h0 => f.ne_zero ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
  let e : ℤ := L.order
  have he_eq : e = Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) f :=
    (ordAt_ptPlace_eq_ptLaurentEmb_order Q m f).symm
  let T : LaurentSeries ℚ_[7] := HahnSeries.single (1 : ℤ) (1 : ℚ_[7])
  have hT_eq : T = HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]) := by
    ext n; cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, ofPS_coeff_nat, PowerSeries.coeff_X]
      by_cases hk : k = 1
      · subst hk; simp [T]
      · simp [T, hk]
    | negSucc k =>
      rw [ofPS_coeff_neg _ (Int.negSucc_lt_zero k)]
      have hne : Int.negSucc k ≠ 1 := by omega
      simp [T, hne]
  have hT_ne : T ≠ 0 := fun h0 => (one_ne_zero : (1 : ℚ_[7]) ≠ 0)
    (by simpa [T] using congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff (1 : ℤ)) h0)
  have hT_zpow : ∀ z : ℤ, T ^ z = HahnSeries.single z (1 : ℚ_[7]) := by
    intro z
    have hnat : ∀ n : ℕ, T ^ n = HahnSeries.single (n : ℤ) (1 : ℚ_[7]) := fun n => by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ k ih => rw [pow_succ, ih]; simp [T, HahnSeries.single_mul_single]
    cases z with
    | ofNat n => exact hnat n
    | negSucc n =>
      have hm : HahnSeries.single (Int.negSucc n) (1 : ℚ_[7]) * T ^ (n + 1) = 1 := by
        rw [hnat (n + 1), HahnSeries.single_mul_single, one_mul,
          show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
      rw [zpow_negSucc]; exact (eq_inv_of_mul_eq_one_left hm).symm
  let uPS : PowerSeries ℚ_[7] := PowerSeries.mk fun n => L.coeff (e + (n : ℤ))
  have huPS0 : PowerSeries.constantCoeff uPS ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [uPS]; rw [PowerSeries.coeff_mk, Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hL_ne).symm
  have hu_unit : IsUnit uPS := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr huPS0)
  let invUPS : PowerSeries ℚ_[7] := hu_unit.unit⁻¹.1
  have hL_fac : L = T ^ e * HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS := by
    rw [hT_zpow e]; ext k; rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases hk : e ≤ k
    · have hk_eq : k - e = ((k - e).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hk_eq, ofPS_coeff_nat]; dsimp only [uPS]; rw [PowerSeries.coeff_mk, ← hk_eq, add_sub_cancel]
    · rw [ofPS_coeff_neg _ (by omega)]; exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hdT_zpow : laurentDeriv (T ^ e) = HahnSeries.C (Γ := ℤ) (e : ℚ_[7]) * T ^ (e - 1) := by
    rw [hT_zpow e, hT_zpow (e - 1)]; ext k
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_single]
    change ((k + 1 : ℤ) : ℚ_[7]) * (HahnSeries.single e (1 : ℚ_[7])).coeff (k + 1) = _
    rw [HahnSeries.coeff_single]
    by_cases h1 : k + 1 = e
    · have h2 : k = e - 1 := by omega
      simp [h2]
    · have h2 : k ≠ e - 1 := by omega
      simp [h2]; exact fun h => absurd h h1
  have huL_inv : HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS * HahnSeries.ofPowerSeries ℤ ℚ_[7] invUPS = 1 := by
    rw [← map_mul, hu_unit.mul_val_inv, map_one]
  have huL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at huL_inv; exact zero_ne_one huL_inv
  refine ⟨psDeriv uPS * invUPS, ?_⟩
  rw [ptLaurentEmb_dlogRatio Q m f.ne_zero, ← he_eq, ← hT_eq]
  change laurentDeriv L / L - HahnSeries.C (Γ := ℤ) (e : ℚ_[7]) * T⁻¹ = _
  rw [hL_fac, laurentDeriv_mul, hdT_zpow, laurentDeriv_ofPS]
  have hTe_ne : T ^ e ≠ 0 := zpow_ne_zero e hT_ne
  have hsub : T ^ (e - 1) / T ^ e = T⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hT_ne, zpow_neg_one, mul_div_cancel_left₀ _ hTe_ne]
  have h1 : (HahnSeries.C (e : ℚ_[7]) * T ^ (e - 1) * HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS +
      T ^ e * HahnSeries.ofPowerSeries ℤ ℚ_[7] (psDeriv uPS)) /
      (T ^ e * HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS) =
      HahnSeries.C (e : ℚ_[7]) * (T ^ (e - 1) / T ^ e) +
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (psDeriv uPS) / HahnSeries.ofPowerSeries ℤ ℚ_[7] uPS := by
    field_simp [hTe_ne, huL_ne]
  rw [h1, hsub, add_sub_cancel_left, div_eq_iff huL_ne, map_mul, mul_assoc,
    mul_comm (HahnSeries.ofPowerSeries ℤ ℚ_[7] invUPS), huL_inv, mul_one]

/-! ## Section 2: Basis Divisors and Global Third-Kind Differential Ratios `ν₁, ν₂, ν₄` -/

/-- The 3 Mordell–Weil basis disks `P1, P2, P4`. -/
def basisDisk : Fin 3 → Disk11 := ![.P1, .P2, .P4]

/-- The 3 Mordell–Weil basis points over `ℚ_[7]`. -/
noncomputable def basisPtQ7 : Fin 3 → Stage2.QfPoint ℚ_[7] :=
  ![Stage2.P1_pt ℚ_[7], Stage2.P2_pt ℚ_[7], Stage2.P4_pt ℚ_[7]]

theorem basisPtQ7_eq_diskParamPt (k : Fin 3) :
    basisPtQ7 k = diskParamPt (basisDisk k) 0 := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  fin_cases k
  · exact Stage2.ptPlace_injective ℚ_[7] (by
      change Stage2.ptPlace (Stage2.P1_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt (infPlaceToDisk .P1) 0)
      rw [ptPlace_diskParamPt_inf, Stage2.ptPlace_P1])
  · exact Stage2.ptPlace_injective ℚ_[7] (by
      change Stage2.ptPlace (Stage2.P2_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt (infPlaceToDisk .P2) 0)
      rw [ptPlace_diskParamPt_inf, Stage2.ptPlace_P2])
  · change Stage2.P4_pt ℚ_[7] = diskParamPt .P4 0
    unfold Stage2.P4_pt diskParamPt; rw [Stage2.mkPt_eq_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
    · change (1 : ℚ_[7]) = 1 * ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P4).xPS : ℤ_[7]) : ℚ_[7])
      rw [hev0, (diskSpec .P4).coeff0_coords.1]; simp [diskSpec]
    · change (1 : ℚ_[7]) = 1 * ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P4).yPS : ℤ_[7]) : ℚ_[7])
      rw [hev0, (diskSpec .P4).coeff0_coords.2.1]; simp [diskSpec]
    · change (1 : ℚ_[7]) = 1 * ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P4).zPS : ℤ_[7]) : ℚ_[7])
      rw [hev0, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]

/-- The 3 basis degree-0 divisors `D₁, D₂, D₄` over `ℚ_[7]`. -/
noncomputable def basisDiv0Q7 (k : Fin 3) : Stage2.Div0 ℚ_[7] :=
  ⟨Finsupp.single (Stage2.ptPlace (basisPtQ7 k)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1, by
    change Stage2.degDiv _ = 0
    rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
      ← Stage2.ptPlace_P0, Stage2.placeDeg_ptPlace, sub_self]⟩

/-- Global rational third-kind ratios `ν_k / ω₂ ∈ QfFuncField ℚ_[7]` for `D₁, D₂, D₄`. -/
noncomputable def nuFunc (k : Fin 3) : Stage2.QfFuncField ℚ_[7] :=
  let x := Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])
  let y := Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])
  match k with
  | 0 => y * (y - x)
  | 1 => -(x * y)
  | 2 => -(x ^ 2 - 3 * x + 1) / (y - 1)

private noncomputable def nu4DualNumAff : Stage2.QfAffRing ℚ_[7] :=
  let x := Stage2.affX ℚ_[7]; let y := Stage2.affY ℚ_[7];
  -x ^ 2 * y - x ^ 2 + x * y ^ 2 + x * y + 3 * x + y - 2

private lemma nu4_aff_identity :
    (Stage2.affX ℚ_[7] - 1) * (Stage2.affX ℚ_[7] ^ 2 - 3 * Stage2.affX ℚ_[7] + 1) +
      (Stage2.affY ℚ_[7] - 1) * nu4DualNumAff = 0 := by
  have hQ := Stage2.qfPoly_affX_affY ℚ_[7]
  unfold qfPoly at hQ; dsimp only [nu4DualNumAff]; linear_combination hQ

private lemma nuFunc_two_dual :
    nuFunc 2 = Stage2.affToFuncField ℚ_[7] nu4DualNumAff /
      (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7]) - 1) := by
  have hx1_ne : Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7]) - 1 ≠ 0 := by
    intro h0
    have ha : Stage2.affX ℚ_[7] - 1 = 0 := Stage2.affToFuncField_injective ℚ_[7] (by simpa using h0)
    have hP6 : qfPoly ((5 : ℚ_[7]) / 2) ((3 : ℚ_[7]) / 2) 1 = 0 := by unfold qfPoly; ring
    have hev := congrArg (Stage2.evAffPt ((5 : ℚ_[7]) / 2) ((3 : ℚ_[7]) / 2) hP6) ha
    rw [map_sub, Stage2.evAffPt_affX, map_one, map_zero] at hev
    norm_num at hev
  have hy1_ne : Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7]) - 1 ≠ 0 := by
    intro h0
    have ha : Stage2.affY ℚ_[7] - 1 = 0 := Stage2.affToFuncField_injective ℚ_[7] (by simpa using h0)
    have hP6 : qfPoly ((5 : ℚ_[7]) / 2) ((3 : ℚ_[7]) / 2) 1 = 0 := by unfold qfPoly; ring
    have hev := congrArg (Stage2.evAffPt ((5 : ℚ_[7]) / 2) ((3 : ℚ_[7]) / 2) hP6) ha
    rw [map_sub, Stage2.evAffPt_affY, map_one, map_zero] at hev
    norm_num at hev
  have hid := congrArg (Stage2.affToFuncField ℚ_[7]) nu4_aff_identity
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] at hid
  dsimp only [nuFunc]; rw [div_eq_div_iff hy1_ne hx1_ne]; linear_combination -hid

noncomputable def psInv7 (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) : PowerSeries ℤ_[7] :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hu)).unit⁻¹.1

lemma psInv7_mul (u : PowerSeries ℤ_[7]) (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    u * psInv7 u hu = 1 :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hu)).mul_val_inv

noncomputable def psDivX (f : PowerSeries ℤ_[7]) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f

lemma X_mul_psDivX (f : PowerSeries ℤ_[7]) (h0 : PowerSeries.coeff 0 f = 0) :
    PowerSeries.X * psDivX f = f := by
  ext n; cases n with
  | zero => rw [coeff0_mul_ps, PowerSeries.coeff_X]; simp [h0]
  | succ k => rw [coeff_succ_X_mul_ps]; simp [psDivX]

lemma disk_zPS_unit_of_ne_inf (Q : Disk11) (h0 : Q ≠ .P0) (h1 : Q ≠ .P1) (h2 : Q ≠ .P2) :
    PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec Q).zPS) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
  have h5 := congrArg ModSer5.c0 (toModSer5_coords Q).2.2
  change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).zPS) = (diskZ5 Q).c0 at h5
  rw [h5]; cases Q <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | decide

lemma disk_ymz_unit_of_ne_P0_P4 (Q : Disk11) (h0 : Q ≠ .P0) (h4 : Q ≠ .P4) :
    PadicInt.toZMod (PowerSeries.constantCoeff ((diskSpec Q).yPS - (diskSpec Q).zPS)) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, ← toZMod_comp_toZModPow 5 (by omega), map_sub]
  have hy5 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).yPS) = (diskY5 Q).c0 :=
    congrArg ModSer5.c0 (toModSer5_coords Q).2.1
  have hz5 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).zPS) = (diskZ5 Q).c0 :=
    congrArg ModSer5.c0 (toModSer5_coords Q).2.2
  rw [hy5, hz5]; cases Q <;> first | exact absurd rfl h0 | exact absurd rfl h4 | decide

lemma zPS_P2_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (diskSpec .P2).zPS)) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psDivX, PowerSeries.coeff_mk, ← toZMod_comp_toZModPow 5 (by omega)]
  have h1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P2).zPS) = (diskZ5 .P2).c1 :=
    congrArg ModSer5.c1 (toModSer5_coords .P2).2.2
  rw [h1]; decide

/-- Exact integral `PowerSeries ℤ_[7]` pullback of `ν_k = nuFunc k * ω₂` onto any valid disk. -/
noncomputable def nuPullPS (k : Fin 3) (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k) :
    PowerSeries ℤ_[7] :=
  let S := diskSpec Q
  let u := PowerSeries.C S.sign * S.invDQPS
  match k with
  | 0 =>
    if hP2 : Q = .P2 then
      (diskSpec .P2).yPS * psInv7 (psDivX (diskSpec .P2).zPS) zPS_P2_divX_unit *
        (PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).invDQPS)
    else
      S.yPS * (S.yPS - S.xPS) * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hQ.2 hP2) * u
  | 1 =>
    if hP1 : Q = .P1 then
      -(psDivX (diskSpec .P1).xPS) * (PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).invDQPS)
    else
      -(S.xPS * S.yPS * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hP1 hQ.2) * u)
  | 2 =>
    -((S.xPS ^ 2 - 3 * S.xPS * S.zPS + S.zPS ^ 2) *
      psInv7 (S.yPS - S.zPS) (disk_ymz_unit_of_ne_P0_P4 Q hQ.1 hQ.2) * u)

private lemma ofPSQ_X_eq :
    HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]) =
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) PowerSeries.X := by
  simp only [RingHom.comp_apply, PowerSeries.map_X]

private lemma ofPSQ_X_ne_zero :
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) PowerSeries.X ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff (1 : ℤ)) h0
  rw [← ofPSQ_X_eq, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ofPS_coeff_nat, PowerSeries.coeff_X,
    HahnSeries.coeff_zero] at hc
  simp at hc

/-- Pullback of `nuFunc k * ω₂` onto any valid disk `Q ∉ {P0, basisDisk k}` equals `nuPullPS k Q hQ`. -/
theorem ptLaurentEmb_nuFunc_mul_omega2 (k : Fin 3) (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ptLaurentEmb Q 0 (nuFunc k) * ψ ((diskSpec Q).omegaPullPS 2) = ψ (nuPullPS k Q hQ) := by
  intro ψ
  set S := diskSpec Q
  set u := PowerSeries.C S.sign * S.invDQPS
  have hz_ne : ψ S.zPS ≠ 0 := by simpa [ψ, S, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero Q 0
  have hx : ptLaurentEmb Q 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = ψ S.xPS / ψ S.zPS := by
    have h := ptLaurentEmb_affX Q 0; rw [shiftPS_zero, shiftPS_zero] at h; exact h
  have hy : ptLaurentEmb Q 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ S.yPS / ψ S.zPS := by
    have h := ptLaurentEmb_affY Q 0; rw [shiftPS_zero, shiftPS_zero] at h; exact h
  have hω2 : ψ (S.omegaPullPS 2) = ψ u * ψ S.zPS := by
    rw [← map_mul]; congr 1; dsimp [DiskSpec.omegaPullPS, u]; ring
  match k with
  | 0 =>
    dsimp only [nuFunc, nuPullPS]
    rw [map_mul, map_sub, hx, hy, hω2]
    split_ifs with hP2
    · subst hP2
      have hX_ne : ψ PowerSeries.X ≠ 0 := ofPSQ_X_ne_zero
      have hz_fac : S.zPS = PowerSeries.X * psDivX S.zPS :=
        (X_mul_psDivX _ (by rw [S.coeff0_coords.2.2]; simp [S, diskSpec])).symm
      have hyx : S.yPS - S.xPS = PowerSeries.X := by
        have hx1 : S.xPS = 1 := by simp [S, diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
        have hy1 : S.yPS = 1 + PowerSeries.X := by simp [S, diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
        rw [hx1, hy1]; ring
      have hinv : ψ (psDivX S.zPS) * ψ (psInv7 (psDivX S.zPS) zPS_P2_divX_unit) = 1 := by
        rw [← map_mul, psInv7_mul, map_one]
      have hd_ne : ψ (psDivX S.zPS) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
      have hsub : ψ S.yPS / ψ S.zPS - ψ S.xPS / ψ S.zPS = ψ PowerSeries.X / ψ S.zPS := by
        rw [← sub_div, ← map_sub, hyx]
      have hzL : ψ S.zPS = ψ PowerSeries.X * ψ (psDivX S.zPS) := by rw [← map_mul, ← hz_fac]
      have hrhs : ψ (S.yPS * psInv7 (psDivX S.zPS) zPS_P2_divX_unit * u) =
          ψ S.yPS * ψ (psInv7 (psDivX S.zPS) zPS_P2_divX_unit) * ψ u := by
        rw [map_mul, map_mul]
      change (ψ S.yPS / ψ S.zPS) * (ψ S.yPS / ψ S.zPS - ψ S.xPS / ψ S.zPS) * (ψ u * ψ S.zPS) =
        ψ (S.yPS * psInv7 (psDivX S.zPS) zPS_P2_divX_unit * u)
      rw [hsub, hrhs, hzL]
      field_simp [hX_ne, hd_ne]
      linear_combination -ψ S.yPS * ψ u * hinv
    · have h1 : Q ≠ .P1 := hQ.2
      have hinv : ψ S.zPS * ψ (psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 h1 hP2)) = 1 := by
        rw [← map_mul, psInv7_mul, map_one]
      have hrhs : ψ (S.yPS * (S.yPS - S.xPS) * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 h1 hP2) * u) =
          ψ S.yPS * (ψ S.yPS - ψ S.xPS) * ψ (psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 h1 hP2)) * ψ u := by
        rw [map_mul, map_mul, map_mul, map_sub]
      change (ψ S.yPS / ψ S.zPS) * (ψ S.yPS / ψ S.zPS - ψ S.xPS / ψ S.zPS) * (ψ u * ψ S.zPS) =
        ψ (S.yPS * (S.yPS - S.xPS) * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 h1 hP2) * u)
      rw [hrhs]
      field_simp [hz_ne]
      linear_combination -ψ S.yPS * (ψ S.yPS - ψ S.xPS) * ψ u * hinv
  | 1 =>
    dsimp only [nuFunc, nuPullPS]
    rw [map_neg, map_mul, hx, hy, hω2]
    split_ifs with hP1
    · subst hP1
      have hx_fac : S.xPS = PowerSeries.X * psDivX S.xPS :=
        (X_mul_psDivX _ (by rw [S.coeff0_coords.1]; simp [S, diskSpec])).symm
      have hy1 : S.yPS = 1 := by simp [S, diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hzX : S.zPS = PowerSeries.X := by simp [S, diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
      have hX_ne : ψ PowerSeries.X ≠ 0 := ofPSQ_X_ne_zero
      have hxL : ψ S.xPS = ψ PowerSeries.X * ψ (psDivX S.xPS) := by rw [← map_mul, ← hx_fac]
      have hrhs : ψ (-(psDivX S.xPS) * u) = -ψ (psDivX S.xPS) * ψ u := by rw [map_mul, map_neg]
      change -(ψ S.xPS / ψ S.zPS * (ψ S.yPS / ψ S.zPS)) * (ψ u * ψ S.zPS) = ψ (-(psDivX S.xPS) * u)
      rw [hrhs, hxL, hy1, hzX, map_one]; field_simp [hX_ne]
    · have h2 : Q ≠ .P2 := hQ.2
      have hinv : ψ S.zPS * ψ (psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hP1 h2)) = 1 := by
        rw [← map_mul, psInv7_mul, map_one]
      have hrhs : ψ (-(S.xPS * S.yPS * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hP1 h2) * u)) =
          -(ψ S.xPS * ψ S.yPS * ψ (psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hP1 h2)) * ψ u) := by
        rw [map_neg, map_mul, map_mul, map_mul]
      change -(ψ S.xPS / ψ S.zPS * (ψ S.yPS / ψ S.zPS)) * (ψ u * ψ S.zPS) =
        ψ (-(S.xPS * S.yPS * psInv7 S.zPS (disk_zPS_unit_of_ne_inf Q hQ.1 hP1 h2) * u))
      rw [hrhs]
      field_simp [hz_ne]
      linear_combination ψ S.xPS * ψ S.yPS * ψ u * hinv
  | 2 =>
    dsimp only [nuFunc, nuPullPS]
    rw [map_div₀, map_neg, map_add, map_sub, map_pow, map_mul, map_sub, map_one, map_ofNat, hx, hy, hω2]
    have h4 : Q ≠ .P4 := hQ.2
    have hinv : (ψ S.yPS - ψ S.zPS) * ψ (psInv7 (S.yPS - S.zPS) (disk_ymz_unit_of_ne_P0_P4 Q hQ.1 h4)) = 1 := by
      rw [← map_sub, ← map_mul, psInv7_mul, map_one]
    have hyz_ne : ψ S.yPS - ψ S.zPS ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    set num := S.xPS ^ 2 - 3 * S.xPS * S.zPS + S.zPS ^ 2
    have hnum_eq : (ψ S.xPS / ψ S.zPS) ^ 2 - 3 * (ψ S.xPS / ψ S.zPS) + 1 = ψ num / (ψ S.zPS) ^ 2 := by
      simp only [num, map_add, map_sub, map_pow, map_mul, map_ofNat]; field_simp [hz_ne]
    have hrhs : ψ (-(num * psInv7 (S.yPS - S.zPS) (disk_ymz_unit_of_ne_P0_P4 Q hQ.1 h4) * u)) =
        -(ψ num * ψ (psInv7 (S.yPS - S.zPS) (disk_ymz_unit_of_ne_P0_P4 Q hQ.1 h4)) * ψ u) := by
      rw [map_neg, map_mul, map_mul]
    rw [hnum_eq, div_sub_one hz_ne]
    change -(ψ num / ψ S.zPS ^ 2) / ((ψ S.yPS - ψ S.zPS) / ψ S.zPS) * (ψ u * ψ S.zPS) =
      ψ (-(num * psInv7 (S.yPS - S.zPS) (disk_ymz_unit_of_ne_P0_P4 Q hQ.1 h4) * u))
    rw [hrhs]
    field_simp [hz_ne, hyz_ne]
    linear_combination ψ num * ψ u * hinv

private lemma coeff0_pow_eq_zero {f : PowerSeries ℤ_[7]} (h0 : PowerSeries.coeff 0 f = 0)
    {n : ℕ} (hn : 1 ≤ n) : PowerSeries.coeff 0 (f ^ n) = 0 := by
  cases n with
  | zero => omega
  | succ k => rw [pow_succ, coeff0_mul_ps, h0, mul_zero]

private lemma coeff1_mul_eq_zero {a b : PowerSeries ℤ_[7]}
    (ha : PowerSeries.coeff 0 a = 0) (hb : PowerSeries.coeff 0 b = 0) :
    PowerSeries.coeff 1 (a * b) = 0 := by
  rw [coeff1_mul_ps, ha, hb]; ring

private lemma coeff1_pow_eq_zero {f : PowerSeries ℤ_[7]} (h0 : PowerSeries.coeff 0 f = 0)
    {n : ℕ} (hn : 2 ≤ n) : PowerSeries.coeff 1 (f ^ n) = 0 := by
  rcases n with _ | _ | k
  · omega
  · omega
  · rw [pow_succ]; exact coeff1_mul_eq_zero (coeff0_pow_eq_zero h0 (by omega)) h0

private lemma coeff2_mul_eq_zero {a b : PowerSeries ℤ_[7]}
    (ha0 : PowerSeries.coeff 0 a = 0) (ha1 : PowerSeries.coeff 1 a = 0) (hb0 : PowerSeries.coeff 0 b = 0) :
    PowerSeries.coeff 2 (a * b) = 0 := by
  rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha0, ha1, hb0]

private lemma coeff_two_mul (n : ℕ) (f : PowerSeries ℤ_[7]) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]

private lemma coeff_three_mul (n : ℕ) (f : PowerSeries ℤ_[7]) :
    PowerSeries.coeff n (3 * f) = 3 * PowerSeries.coeff n f := by
  rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]

/-- Exact leading coefficients of `(diskSpec .P0).zPS`. -/
lemma coeff_P0_zPS :
    PowerSeries.coeff 0 (diskSpec .P0).zPS = 0 ∧
    PowerSeries.coeff 1 (diskSpec .P0).zPS = 0 ∧
    PowerSeries.coeff 2 (diskSpec .P0).zPS = 1 := by
  set z := (diskSpec .P0).zPS
  have hx1 : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hyX : (diskSpec .P0).yPS = PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hz0 : PowerSeries.coeff 0 z = 0 := by rw [(diskSpec .P0).coeff0_coords.2.2]; simp [diskSpec]
  have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by simp
  have hQ : qfPoly 1 PowerSeries.X z = 0 := by
    have h := (diskSpec .P0).qfPoly_PS; rw [hx1, hyX] at h; exact h
  have hz1 : PowerSeries.coeff 1 z = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hQ
    unfold qfPoly at h
    simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, coeff_two_mul, coeff_three_mul] at h
    rw [coeff1_pow_eq_zero hX0 (by omega), coeff1_pow_eq_zero hz0 (by omega),
      coeff1_pow_eq_zero hX0 (by omega),
      coeff1_mul_eq_zero hX0 (coeff0_pow_eq_zero hz0 (by omega)),
      coeff1_pow_eq_zero hz0 (by omega),
      coeff1_mul_eq_zero (coeff0_pow_eq_zero hX0 (by omega)) (coeff0_pow_eq_zero hz0 (by omega)),
      coeff1_mul_eq_zero hX0 (coeff0_pow_eq_zero hz0 (by omega)),
      coeff1_pow_eq_zero hz0 (by omega)] at h
    linear_combination h
  have hz2 : PowerSeries.coeff 2 z = 1 := by
    have h := congrArg (PowerSeries.coeff 2) hQ
    unfold qfPoly at h
    simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, coeff_two_mul, coeff_three_mul] at h
    have hX2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 1 := by
      rw [PowerSeries.coeff_X_pow]; simp
    have hX3 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 0 := by
      rw [PowerSeries.coeff_X_pow]; simp
    have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := coeff0_pow_eq_zero hX0 (by omega)
    have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := coeff1_pow_eq_zero hX0 (by omega)
    have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 0 := coeff0_pow_eq_zero hz0 (by omega)
    have hz2_1 : PowerSeries.coeff 1 (z ^ 2) = 0 := coeff1_pow_eq_zero hz0 (by omega)
    have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 0 := coeff0_pow_eq_zero hz0 (by omega)
    have hz3_1 : PowerSeries.coeff 1 (z ^ 3) = 0 := coeff1_pow_eq_zero hz0 (by omega)
    rw [hX2, hX3,
      show PowerSeries.coeff 2 (z ^ 2) = 0 from by rw [sq]; exact coeff2_mul_eq_zero hz0 hz1 hz0,
      show PowerSeries.coeff 2 (PowerSeries.X * z ^ 2) = 0 from by rw [mul_comm]; exact coeff2_mul_eq_zero hz2_0 hz2_1 hX0,
      show PowerSeries.coeff 2 (z ^ 3) = 0 from by rw [pow_succ]; exact coeff2_mul_eq_zero hz2_0 hz2_1 hz0,
      coeff2_mul_eq_zero hX2_0 hX2_1 hz2_0,
      show PowerSeries.coeff 2 (PowerSeries.X * z ^ 3) = 0 from by rw [mul_comm]; exact coeff2_mul_eq_zero hz3_0 hz3_1 hX0,
      show PowerSeries.coeff 2 (z ^ 4) = 0 from by rw [pow_succ]; exact coeff2_mul_eq_zero hz3_0 hz3_1 hz0] at h
    linear_combination h
  exact ⟨hz0, hz1, hz2⟩

private lemma coeff0_dQImpPS_eq (Q : Disk11) :
    PowerSeries.coeff 0 ((diskSpec Q).dQImpPS (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      (diskSpec Q).dQImp (diskSpec Q).x0 (diskSpec Q).y0 (diskSpec Q).z0 := by
  have hx := (diskSpec Q).coeff0_coords.1
  have hy := (diskSpec Q).coeff0_coords.2.1
  have hz := (diskSpec Q).coeff0_coords.2.2
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at hx hy hz ⊢
  cases hc : (diskSpec Q).chart <;>
    simp [DiskSpec.dQImpPS, DiskSpec.dQImp, hc, qfDx, qfDy, qfDz, hx, hy, hz, map_ofNat]

lemma ptLaurentEmb_nuFunc_P0_res (k : Fin 3) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb .P0 0 (nuFunc k) * ψ ((diskSpec .P0).omegaPullPS 2) +
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]))⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
  intro ψ
  have hx1 : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hyX : (diskSpec .P0).yPS = PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hs1 : (diskSpec .P0).sign = 1 := by simp [diskSpec, DiskSpec.sign]
  rcases coeff_P0_zPS with ⟨hz0, hz1, hz2⟩
  have hinv0 : PowerSeries.coeff 0 (diskSpec .P0).invDQPS = 1 := by
    have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P0).invDQPS_mul
    rw [coeff0_mul_ps, PowerSeries.coeff_one, coeff0_dQImpPS_eq .P0] at hm
    have hd0 : (diskSpec .P0).dQImp (diskSpec .P0).x0 (diskSpec .P0).y0 (diskSpec .P0).z0 = 1 := by
      simp [diskSpec, DiskSpec.dQImp, qfDz]
    rw [hd0, mul_one] at hm; simpa using hm
  set zt : PowerSeries ℤ_[7] := psDivX (psDivX (diskSpec .P0).zPS)
  have hzt0 : PowerSeries.coeff 0 zt = 1 := by simp [zt, psDivX, hz2]
  have hz_fac : (diskSpec .P0).zPS = PowerSeries.X ^ 2 * zt := by
    rw [sq, mul_assoc, X_mul_psDivX _ (by simp [psDivX, hz1]), X_mul_psDivX _ hz0]
  have hzt_u : PadicInt.toZMod (PowerSeries.constantCoeff zt) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hzt0, map_one]; decide
  have hX_ne : ψ PowerSeries.X ≠ 0 := ofPSQ_X_ne_zero
  have hzt_inv : ψ zt * ψ (psInv7 zt hzt_u) = 1 := by rw [← map_mul, psInv7_mul, map_one]
  have hzt_ne : ψ zt ≠ 0 := fun h0 => by rw [h0, zero_mul] at hzt_inv; exact zero_ne_one hzt_inv
  have hzi0 : PowerSeries.coeff 0 (psInv7 zt hzt_u) = 1 := by
    have hm := congrArg (PowerSeries.coeff 0) (psInv7_mul zt hzt_u)
    rw [coeff0_mul_ps, hzt0, one_mul, PowerSeries.coeff_one] at hm; simpa using hm
  have hz_ne : ψ (diskSpec .P0).zPS ≠ 0 := by rw [hz_fac, map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hX_ne) hzt_ne
  have hx : ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = 1 / ψ (diskSpec .P0).zPS := by
    have h := ptLaurentEmb_affX .P0 0
    change ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
      ψ (shiftPS 0 (diskSpec .P0).xPS) / ψ (shiftPS 0 (diskSpec .P0).zPS) at h
    rw [shiftPS_zero, shiftPS_zero, hx1, map_one] at h; exact h
  have hy : ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ PowerSeries.X / ψ (diskSpec .P0).zPS := by
    have h := ptLaurentEmb_affY .P0 0
    change ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
      ψ (shiftPS 0 (diskSpec .P0).yPS) / ψ (shiftPS 0 (diskSpec .P0).zPS) at h
    rw [shiftPS_zero, shiftPS_zero, hyX] at h; exact h
  have hω2 : ψ ((diskSpec .P0).omegaPullPS 2) = ψ (diskSpec .P0).invDQPS * ψ (diskSpec .P0).zPS := by
    rw [← map_mul]; congr 1; dsimp [DiskSpec.omegaPullPS]; rw [hs1, map_one, one_mul]; ring
  have hdivX_of : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 0 g = 0 →
      ψ g * (ψ PowerSeries.X)⁻¹ = ψ (psDivX g) := fun g hg0 => by
    conv_lhs => rw [← X_mul_psDivX g hg0, map_mul]
    rw [mul_comm (ψ PowerSeries.X), mul_assoc, mul_inv_cancel₀ hX_ne, mul_one]
  match k with
  | 0 =>
    set g : PowerSeries ℤ_[7] := (PowerSeries.X - 1) * (diskSpec .P0).invDQPS * psInv7 zt hzt_u + 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      simp only [g, map_add, coeff0_mul_ps, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_one, hinv0, hzi0]
      norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P0 0 (nuFunc 0) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]; rw [map_mul, map_sub, hx, hy, hω2, hz_fac, map_mul, map_pow]
    simp only [g, map_add, map_mul, map_sub, map_one]
    field_simp [hX_ne, hzt_ne]
    linear_combination -(ψ PowerSeries.X - 1) * ψ (diskSpec .P0).invDQPS * hzt_inv
  | 1 =>
    set g : PowerSeries ℤ_[7] := -(diskSpec .P0).invDQPS * psInv7 zt hzt_u + 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      simp only [g, map_add, coeff0_mul_ps, map_neg, PowerSeries.coeff_one, hinv0, hzi0]; norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P0 0 (nuFunc 1) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]; rw [map_neg, map_mul, hx, hy, hω2, hz_fac, map_mul, map_pow]
    simp only [g, map_add, map_mul, map_neg, map_one]
    field_simp [hX_ne, hzt_ne]
    linear_combination ψ (diskSpec .P0).invDQPS * hzt_inv
  | 2 =>
    set den : PowerSeries ℤ_[7] := 1 - PowerSeries.X * zt
    have hden0 : PowerSeries.coeff 0 den = 1 := by
      simp only [den, map_sub, coeff0_mul_ps, PowerSeries.coeff_one, PowerSeries.coeff_X]; norm_num
    have hden_u : PadicInt.toZMod (PowerSeries.constantCoeff den) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hden0, map_one]; decide
    have hden_inv : ψ den * ψ (psInv7 den hden_u) = 1 := by rw [← map_mul, psInv7_mul, map_one]
    have hden_ne : ψ den ≠ 0 := fun h0 => by rw [h0, zero_mul] at hden_inv; exact zero_ne_one hden_inv
    have hdi0 : PowerSeries.coeff 0 (psInv7 den hden_u) = 1 := by
      have hm := congrArg (PowerSeries.coeff 0) (psInv7_mul den hden_u)
      rw [coeff0_mul_ps, hden0, one_mul, PowerSeries.coeff_one] at hm; simpa using hm
    set num : PowerSeries ℤ_[7] := 1 - 3 * (diskSpec .P0).zPS + (diskSpec .P0).zPS ^ 2
    set g : PowerSeries ℤ_[7] := -num * (diskSpec .P0).invDQPS * psInv7 den hden_u + 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      have hnum0 : PowerSeries.coeff 0 num = 1 := by
        simp only [num, map_add, map_sub, sq, coeff0_mul_ps, PowerSeries.coeff_one, hz0]; norm_num
      simp only [g, map_add, coeff0_mul_ps, map_neg, PowerSeries.coeff_one, hnum0, hinv0, hdi0]; norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P0 0 (nuFunc 2) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]
    rw [map_div₀, map_neg, map_add, map_sub, map_pow, map_mul, map_sub, map_one, map_ofNat, hx, hy, hω2]
    have hyz_eq : ψ PowerSeries.X / ψ (diskSpec .P0).zPS - 1 = (ψ PowerSeries.X * ψ den) / ψ (diskSpec .P0).zPS := by
      rw [div_sub_one hz_ne, hz_fac]; simp only [den, map_sub, map_mul, map_pow, map_one]; ring
    have hnum_eq : (1 / ψ (diskSpec .P0).zPS) ^ 2 - 3 * (1 / ψ (diskSpec .P0).zPS) + 1 =
        ψ num / (ψ (diskSpec .P0).zPS) ^ 2 := by
      simp only [num, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; field_simp [hz_ne]
    rw [hyz_eq, hnum_eq]; simp only [g, map_add, map_mul, map_neg, map_one]
    field_simp [hz_ne, hX_ne, hden_ne]
    linear_combination ψ num * ψ (diskSpec .P0).invDQPS * hden_inv

lemma ptLaurentEmb_nuFunc_basisDisk_res (k : Fin 3) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb (basisDisk k) 0 (nuFunc k) * ψ ((diskSpec (basisDisk k)).omegaPullPS 2) -
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]))⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
  intro ψ
  have hX_ne : ψ PowerSeries.X ≠ 0 := ofPSQ_X_ne_zero
  have hdivX_of : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 0 g = 0 →
      ψ g * (ψ PowerSeries.X)⁻¹ = ψ (psDivX g) := fun g hg0 => by
    conv_lhs => rw [← X_mul_psDivX g hg0, map_mul]
    rw [mul_comm (ψ PowerSeries.X), mul_assoc, mul_inv_cancel₀ hX_ne, mul_one]
  match k with
  | 0 =>
    have hx0 : PowerSeries.coeff 0 (diskSpec .P1).xPS = 0 := by rw [(diskSpec .P1).coeff0_coords.1]; simp [diskSpec]
    have hy1 : (diskSpec .P1).yPS = 1 := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    have hzX : (diskSpec .P1).zPS = PowerSeries.X := by simp [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
    have hs1 : (diskSpec .P1).sign = 1 := by simp [diskSpec, DiskSpec.sign]
    have hinv0 : PowerSeries.coeff 0 (diskSpec .P1).invDQPS = 1 := by
      have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P1).invDQPS_mul
      rw [coeff0_mul_ps, PowerSeries.coeff_one, coeff0_dQImpPS_eq .P1] at hm
      have hd0 : (diskSpec .P1).dQImp (diskSpec .P1).x0 (diskSpec .P1).y0 (diskSpec .P1).z0 = 1 := by
        simp [diskSpec, DiskSpec.dQImp, qfDx]
      rw [hd0, mul_one] at hm; simpa using hm
    have hx : ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = ψ (diskSpec .P1).xPS / ψ PowerSeries.X := by
      have h := ptLaurentEmb_affX .P1 0
      change ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P1).xPS) / ψ (shiftPS 0 (diskSpec .P1).zPS) at h
      rw [shiftPS_zero, shiftPS_zero, hzX] at h; exact h
    have hy : ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = 1 / ψ PowerSeries.X := by
      have h := ptLaurentEmb_affY .P1 0
      change ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P1).yPS) / ψ (shiftPS 0 (diskSpec .P1).zPS) at h
      rw [shiftPS_zero, shiftPS_zero, hy1, hzX, map_one] at h; exact h
    have hω2 : ψ ((diskSpec .P1).omegaPullPS 2) = ψ (diskSpec .P1).invDQPS * ψ PowerSeries.X := by
      rw [← map_mul]; congr 1; dsimp [DiskSpec.omegaPullPS]; rw [hs1, hzX, map_one, one_mul]; ring
    set g : PowerSeries ℤ_[7] := (1 - (diskSpec .P1).xPS) * (diskSpec .P1).invDQPS - 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      simp only [g, map_sub, coeff0_mul_ps, PowerSeries.coeff_one, hx0, hinv0]; norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P1 0 (nuFunc 0) * ψ ((diskSpec .P1).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]
    rw [map_mul, map_sub, hx, hy, hω2]; simp only [g, map_sub, map_mul, map_one]; field_simp [hX_ne]
  | 1 =>
    set z := (diskSpec .P2).zPS
    have hx1 : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hy1 : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    have hs1 : (diskSpec .P2).sign = 1 := by simp [diskSpec, DiskSpec.sign]
    have hz0 : PowerSeries.coeff 0 z = 0 := by rw [(diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]
    have hz1 : PowerSeries.coeff 1 z = -1 := by
      have hQ : qfPoly 1 (1 + PowerSeries.X) z = 0 := by
        have h := (diskSpec .P2).qfPoly_PS; rw [hx1, hy1] at h; exact h
      have h := congrArg (PowerSeries.coeff 1) hQ
      unfold qfPoly at h
      have h1X0 : PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
      have h1X1 : PowerSeries.coeff 1 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
      have h1X2_0 : PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 1 := by
        rw [sq, coeff0_mul_ps, h1X0, mul_one]
      have h1X2_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 2 := by
        rw [sq, coeff1_mul_ps, h1X0, h1X1]; norm_num
      have h1X3_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 3) = 3 := by
        rw [pow_succ, coeff1_mul_ps, h1X2_0, h1X2_1, h1X0, h1X1]; norm_num
      have h_z2_0 : PowerSeries.coeff 0 (z ^ 2) = 0 := coeff0_pow_eq_zero hz0 (by omega)
      have h_z3_0 : PowerSeries.coeff 0 (z ^ 3) = 0 := coeff0_pow_eq_zero hz0 (by omega)
      simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, coeff_two_mul, coeff_three_mul] at h
      rw [h1X2_1, h1X3_1, coeff1_pow_eq_zero hz0 (by omega), coeff1_pow_eq_zero hz0 (by omega),
        coeff1_pow_eq_zero hz0 (by omega),
        coeff1_mul_ps, h1X0, h_z2_0, coeff1_pow_eq_zero hz0 (by omega),
        coeff1_mul_ps, h1X2_0, h_z2_0, coeff1_pow_eq_zero hz0 (by omega),
        coeff1_mul_ps, h1X0, h_z3_0, coeff1_pow_eq_zero hz0 (by omega)] at h
      linear_combination h
    have hinv0 : PowerSeries.coeff 0 (diskSpec .P2).invDQPS = 1 := by
      have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P2).invDQPS_mul
      rw [coeff0_mul_ps, PowerSeries.coeff_one, coeff0_dQImpPS_eq .P2] at hm
      have hd0 : (diskSpec .P2).dQImp (diskSpec .P2).x0 (diskSpec .P2).y0 (diskSpec .P2).z0 = 1 := by
        simp [diskSpec, DiskSpec.dQImp, qfDz]
      rw [hd0, mul_one] at hm; simpa using hm
    set zt : PowerSeries ℤ_[7] := psDivX z
    have hzt0 : PowerSeries.coeff 0 zt = -1 := by simp [zt, psDivX, hz1]
    have hz_fac : z = PowerSeries.X * zt := (X_mul_psDivX _ hz0).symm
    have hzt_inv : ψ zt * ψ (psInv7 zt zPS_P2_divX_unit) = 1 := by rw [← map_mul, psInv7_mul, map_one]
    have hzt_ne : ψ zt ≠ 0 := fun h0 => by rw [h0, zero_mul] at hzt_inv; exact zero_ne_one hzt_inv
    have hzi0 : PowerSeries.coeff 0 (psInv7 zt zPS_P2_divX_unit) = -1 := by
      have hm := congrArg (PowerSeries.coeff 0) (psInv7_mul zt zPS_P2_divX_unit)
      rw [coeff0_mul_ps, hzt0, PowerSeries.coeff_one] at hm; simp only [↓reduceIte] at hm; linear_combination -hm
    have hx : ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = 1 / ψ z := by
      have h := ptLaurentEmb_affX .P2 0
      change ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P2).xPS) / ψ (shiftPS 0 z) at h
      rw [shiftPS_zero, shiftPS_zero, hx1, map_one] at h; exact h
    have hy : ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ (1 + PowerSeries.X) / ψ z := by
      have h := ptLaurentEmb_affY .P2 0
      change ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P2).yPS) / ψ (shiftPS 0 z) at h
      rw [shiftPS_zero, shiftPS_zero, hy1] at h; exact h
    have hω2 : ψ ((diskSpec .P2).omegaPullPS 2) = ψ (diskSpec .P2).invDQPS * ψ z := by
      rw [← map_mul]; congr 1; dsimp [DiskSpec.omegaPullPS]; rw [hs1, map_one, one_mul]; ring
    set g : PowerSeries ℤ_[7] := -(1 + PowerSeries.X) * (diskSpec .P2).invDQPS * psInv7 zt zPS_P2_divX_unit - 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      simp only [g, map_sub, coeff0_mul_ps, map_neg, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
        hinv0, hzi0]; norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P2 0 (nuFunc 1) * ψ ((diskSpec .P2).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]
    rw [map_neg, map_mul, hx, hy, hω2, hz_fac, map_mul]
    simp only [g, map_sub, map_mul, map_neg, map_add, map_one]
    field_simp [hX_ne, hzt_ne]
    linear_combination (1 + ψ PowerSeries.X) * ψ (diskSpec .P2).invDQPS * hzt_inv
  | 2 =>
    set z := (diskSpec .P4).zPS
    have hx1 : (diskSpec .P4).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hy1 : (diskSpec .P4).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    have hs1 : (diskSpec .P4).sign = 1 := by simp [diskSpec, DiskSpec.sign]
    have hz0 : PowerSeries.coeff 0 z = 1 := by rw [(diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]
    have hz1 : PowerSeries.coeff 1 z = 2 := by
      have hQ : qfPoly 1 (1 + PowerSeries.X) z = 0 := by
        have h := (diskSpec .P4).qfPoly_PS; rw [hx1, hy1] at h; exact h
      have h := congrArg (PowerSeries.coeff 1) hQ
      unfold qfPoly at h
      have h1X0 : PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
      have h1X1 : PowerSeries.coeff 1 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
      have h1X2_0 : PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 1 := by
        rw [sq, coeff0_mul_ps, h1X0, mul_one]
      have h1X2_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 2 := by
        rw [sq, coeff1_mul_ps, h1X0, h1X1]; norm_num
      have h1X3_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 3) = 3 := by
        rw [pow_succ, coeff1_mul_ps, h1X2_0, h1X2_1, h1X0, h1X1]; norm_num
      have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 1 := by rw [sq, coeff0_mul_ps, hz0, mul_one]
      have hz2_1 : PowerSeries.coeff 1 (z ^ 2) = 2 * PowerSeries.coeff 1 z := by
        rw [sq, coeff1_mul_ps, hz0]; ring
      have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 1 := by rw [pow_succ, coeff0_mul_ps, hz2_0, hz0, mul_one]
      have hz3_1 : PowerSeries.coeff 1 (z ^ 3) = 3 * PowerSeries.coeff 1 z := by
        rw [pow_succ, coeff1_mul_ps, hz2_0, hz2_1, hz0]; ring
      have hz4_1 : PowerSeries.coeff 1 (z ^ 4) = 4 * PowerSeries.coeff 1 z := by
        rw [pow_succ, coeff1_mul_ps, hz3_0, hz3_1, hz0]; ring
      simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, coeff_two_mul, coeff_three_mul] at h
      rw [h1X2_1, h1X3_1, hz2_1, hz3_1, hz4_1,
        coeff1_mul_ps, h1X0, h1X1, hz2_0, hz2_1,
        coeff1_mul_ps, h1X2_0, h1X2_1, hz2_0, hz2_1,
        coeff1_mul_ps, h1X0, h1X1, hz3_0, hz3_1] at h
      linear_combination -h
    have hinv0 : PowerSeries.coeff 0 (diskSpec .P4).invDQPS = -1 := by
      have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P4).invDQPS_mul
      rw [coeff0_mul_ps, PowerSeries.coeff_one, coeff0_dQImpPS_eq .P4] at hm
      have hd0 : (diskSpec .P4).dQImp (diskSpec .P4).x0 (diskSpec .P4).y0 (diskSpec .P4).z0 = -1 := by
        simp [diskSpec, DiskSpec.dQImp, qfDz]; norm_num
      rw [hd0] at hm; simp only [↓reduceIte] at hm; linear_combination -hm
    set ymz : PowerSeries ℤ_[7] := (diskSpec .P4).yPS - z
    have hymz0 : PowerSeries.coeff 0 ymz = 0 := by
      dsimp only [ymz]; rw [map_sub, hy1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hz0]; simp
    set dt : PowerSeries ℤ_[7] := psDivX ymz
    have hdt0 : PowerSeries.coeff 0 dt = -1 := by
      simp only [dt, psDivX, PowerSeries.coeff_mk, ymz, hy1, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hz1]
      norm_num
    have hdt_u : PadicInt.toZMod (PowerSeries.constantCoeff dt) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hdt0, map_neg, map_one]; decide
    have hdt_inv : ψ dt * ψ (psInv7 dt hdt_u) = 1 := by rw [← map_mul, psInv7_mul, map_one]
    have hdt_ne : ψ dt ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdt_inv; exact zero_ne_one hdt_inv
    have hdi0 : PowerSeries.coeff 0 (psInv7 dt hdt_u) = -1 := by
      have hm := congrArg (PowerSeries.coeff 0) (psInv7_mul dt hdt_u)
      rw [coeff0_mul_ps, hdt0, PowerSeries.coeff_one] at hm; simp only [↓reduceIte] at hm; linear_combination -hm
    have hymz_fac : ymz = PowerSeries.X * dt := (X_mul_psDivX _ hymz0).symm
    have hz_ne : ψ z ≠ 0 := by simpa [ψ, z, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero .P4 0
    have hx : ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = 1 / ψ z := by
      have h := ptLaurentEmb_affX .P4 0
      change ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P4).xPS) / ψ (shiftPS 0 z) at h
      rw [shiftPS_zero, shiftPS_zero, hx1, map_one] at h; exact h
    have hy : ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ (diskSpec .P4).yPS / ψ z := by
      have h := ptLaurentEmb_affY .P4 0
      change ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
        ψ (shiftPS 0 (diskSpec .P4).yPS) / ψ (shiftPS 0 z) at h
      rw [shiftPS_zero, shiftPS_zero] at h; exact h
    have hω2 : ψ ((diskSpec .P4).omegaPullPS 2) = ψ (diskSpec .P4).invDQPS * ψ z := by
      rw [← map_mul]; congr 1; dsimp [DiskSpec.omegaPullPS]; rw [hs1, map_one, one_mul]; ring
    set num : PowerSeries ℤ_[7] := 1 - 3 * z + z ^ 2
    have hnum0 : PowerSeries.coeff 0 num = -1 := by
      simp only [num, map_add, map_sub, sq, coeff0_mul_ps, PowerSeries.coeff_one, hz0,
        PowerSeries.coeff_zero_eq_constantCoeff, map_ofNat]; norm_num
    set g : PowerSeries ℤ_[7] := -num * (diskSpec .P4).invDQPS * psInv7 dt hdt_u - 1
    have hg0 : PowerSeries.coeff 0 g = 0 := by
      simp only [g, map_sub, coeff0_mul_ps, map_neg, PowerSeries.coeff_one, hnum0, hinv0, hdi0]; norm_num
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (psDivX g), ?_⟩
    rw [ofPSQ_X_eq]; change ptLaurentEmb .P4 0 (nuFunc 2) * ψ ((diskSpec .P4).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ = ψ (psDivX g)
    rw [← hdivX_of g hg0]
    dsimp only [nuFunc]
    rw [map_div₀, map_neg, map_add, map_sub, map_pow, map_mul, map_sub, map_one, map_ofNat, hx, hy, hω2]
    have hyz_eq : ψ (diskSpec .P4).yPS / ψ z - 1 = (ψ PowerSeries.X * ψ dt) / ψ z := by
      rw [div_sub_one hz_ne, ← map_sub]; change ψ ymz / _ = _; rw [hymz_fac, map_mul]
    have hnum_eq : (1 / ψ z) ^ 2 - 3 * (1 / ψ z) + 1 = ψ num / (ψ z) ^ 2 := by
      simp only [num, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; field_simp [hz_ne]
    rw [hyz_eq, hnum_eq]; simp only [g, map_sub, map_mul, map_neg, map_one]
    field_simp [hz_ne, hX_ne, hdt_ne]
    linear_combination ψ num * ψ (diskSpec .P4).invDQPS * hdt_inv

/-- Regularity of `nuFunc k` at all finite places `w` (except `P4` when `k = 2`). -/
lemma ordAt_nuFunc_fin_nonneg (k : Fin 3) (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]))
    (hw : k = 2 → Stage2.Place.fin w ≠ Stage2.ptPlace (Stage2.P4_pt ℚ_[7]))
    (h0 : nuFunc k ≠ 0) :
    0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (nuFunc k) h0) := by
  have hord_aff : ∀ a : Stage2.QfAffRing ℚ_[7], ∀ ha : Stage2.affToFuncField ℚ_[7] a ≠ 0,
      0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (Stage2.affToFuncField ℚ_[7] a) ha) := fun a ha => by
    have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
    rw [show Units.mk0 (Stage2.affToFuncField ℚ_[7] a) ha =
        Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) ha from rfl,
      Stage2.ordAt_fin_algebraMap w ha0]
    exact Nat.cast_nonneg _
  have hord_div : ∀ a b : Stage2.QfAffRing ℚ_[7], b ∉ w.asIdeal →
      ∀ hq : Stage2.affToFuncField ℚ_[7] a / Stage2.affToFuncField ℚ_[7] b ≠ 0,
      0 ≤ Stage2.ordAt (Stage2.Place.fin w)
        (Units.mk0 (Stage2.affToFuncField ℚ_[7] a / Stage2.affToFuncField ℚ_[7] b) hq) := by
    intro a b hb hq
    have ha0 : a ≠ 0 := fun h => hq (by rw [h, map_zero, zero_div])
    have hb0 : b ≠ 0 := fun h => hb (h ▸ w.asIdeal.zero_mem)
    have haF : Stage2.affToFuncField ℚ_[7] a ≠ 0 := fun h => ha0 (Stage2.affToFuncField_injective ℚ_[7] (h.trans (map_zero _).symm))
    have hbF : Stage2.affToFuncField ℚ_[7] b ≠ 0 := fun h => hb0 (Stage2.affToFuncField_injective ℚ_[7] (h.trans (map_zero _).symm))
    have hu : Units.mk0 (Stage2.affToFuncField ℚ_[7] a / Stage2.affToFuncField ℚ_[7] b) hq =
        Units.mk0 (Stage2.affToFuncField ℚ_[7] a) haF / Units.mk0 (Stage2.affToFuncField ℚ_[7] b) hbF := by ext; rfl
    rw [hu, Stage2.ordAt_div]
    have hmult0 : multiplicity w.asIdeal (Ideal.span ({b} : Set (Stage2.QfAffRing ℚ_[7]))) = 0 := by
      by_contra hpos
      have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
        (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hb0)
      have hd := (hfm.pow_dvd_iff_le_multiplicity).mpr (show 1 ≤ multiplicity _ _ by omega)
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd; exact hb hd
    rw [show Units.mk0 (Stage2.affToFuncField ℚ_[7] b) hbF =
        Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b) hbF from rfl,
      Stage2.ordAt_fin_algebraMap w hb0, hmult0, Nat.cast_zero, sub_zero]
    exact hord_aff a haF
  match k with
  | 0 =>
    have heq : nuFunc 0 = Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7] * (Stage2.affY ℚ_[7] - Stage2.affX ℚ_[7])) := by
      simp [nuFunc, map_mul, map_sub]
    have h0' : Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7] * (Stage2.affY ℚ_[7] - Stage2.affX ℚ_[7])) ≠ 0 := heq ▸ h0
    rw [show Units.mk0 (nuFunc 0) h0 = Units.mk0 _ h0' from by ext; exact heq]; exact hord_aff _ h0'
  | 1 =>
    have heq : nuFunc 1 = Stage2.affToFuncField ℚ_[7] (-(Stage2.affX ℚ_[7] * Stage2.affY ℚ_[7])) := by
      simp [nuFunc, map_neg, map_mul]
    have h0' : Stage2.affToFuncField ℚ_[7] (-(Stage2.affX ℚ_[7] * Stage2.affY ℚ_[7])) ≠ 0 := heq ▸ h0
    rw [show Units.mk0 (nuFunc 1) h0 = Units.mk0 _ h0' from by ext; exact heq]; exact hord_aff _ h0'
  | 2 =>
    by_cases hy1 : Stage2.affY ℚ_[7] - 1 ∉ w.asIdeal
    · have heq : nuFunc 2 = Stage2.affToFuncField ℚ_[7] (-(Stage2.affX ℚ_[7] ^ 2 - 3 * Stage2.affX ℚ_[7] + 1)) /
          Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7] - 1) := by
        simp [nuFunc, map_neg, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat]
      have h0' : Stage2.affToFuncField ℚ_[7] (-(Stage2.affX ℚ_[7] ^ 2 - 3 * Stage2.affX ℚ_[7] + 1)) /
          Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7] - 1) ≠ 0 := heq ▸ h0
      rw [show Units.mk0 (nuFunc 2) h0 = Units.mk0 _ h0' from by ext; exact heq]; exact hord_div _ _ hy1 h0'
    · push Not at hy1
      have hx1 : Stage2.affX ℚ_[7] - 1 ∉ w.asIdeal := by
        intro hx1_mem; apply hw rfl
        have hP4 : Stage2.ptPlace (Stage2.P4_pt ℚ_[7]) =
            Stage2.Place.fin (Stage2.affPtSpectrum (1 : ℚ_[7]) 1 (by unfold qfPoly; ring)) := by
          have h := ptPlace_mkPt_fin (x := (1 : ℚ_[7])) (y := 1) (z := 1) one_ne_zero (Or.inl one_ne_zero) (by unfold qfPoly; ring)
          simpa [Stage2.P4_pt] using h
        rw [hP4]; congr 1
        let w4 := Stage2.affPtSpectrum (1 : ℚ_[7]) 1 (by unfold qfPoly; ring)
        have hle : w4.asIdeal ≤ w.asIdeal := by
          intro r hr
          have hev0 : Stage2.evAffPt (1 : ℚ_[7]) 1 (by unfold qfPoly; ring) r = 0 := hr
          let pbA := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic ℚ_[7])
          have hdim : pbA.dim = 3 := by simp [pbA, Stage2.qfPolyY_natDegree]
          let p0 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨0, by omega⟩
          let p1 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨1, by omega⟩
          let p2 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨2, by omega⟩
          have hr_eq : r = AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 +
              AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 * Stage2.affX ℚ_[7] +
              AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 * (Stage2.affX ℚ_[7]) ^ 2 := by
            have hsum := (pbA.basis.sum_repr r).symm
            have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr r i • pbA.basis i) =
                ∑ i : Fin 3, pbA.basis.repr r ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
              Finset.sum_equiv (finCongr hdim) (fun _ => by simp) (fun _ _ => rfl)
            rw [h3, Fin.sum_univ_three] at hsum
            have hgen : pbA.gen = Stage2.affX ℚ_[7] := AdjoinRoot.powerBasis'_gen (Stage2.qfPolyY_monic ℚ_[7])
            simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
          have hpoly_sub : ∀ p : Polynomial ℚ_[7],
              AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p -
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p.eval 1) ∈ w.asIdeal := fun p => by
            have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (1 : ℚ_[7]))
            rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
            have hmap := congrArg (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])) hdiv
            rw [map_add, map_mul, map_sub] at hmap
            have heq : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p -
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p.eval 1) =
                (Stage2.affY ℚ_[7] - 1) * AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (p /ₘ (Polynomial.X - Polynomial.C 1)) := by
              change AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p - AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (p.eval 1)) =
                (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X - AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C 1)) * _
              linear_combination -hmap
            rw [heq]; exact Ideal.mul_mem_right _ _ hy1
          have hev_p : ∀ p : Polynomial ℚ_[7],
              Stage2.evAffPt (1 : ℚ_[7]) 1 (by unfold qfPoly; ring) (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p) = p.eval 1 := fun p => by
            induction p using Polynomial.induction_on' with
            | add q1 q2 ih1 ih2 => simp [map_add, ih1, ih2]
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              change Stage2.evAffPt 1 1 _ (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) c) *
                  Stage2.evAffPt 1 1 _ (Stage2.affY ℚ_[7]) ^ n = c * 1 ^ n
              rw [AlgHom.commutes, Stage2.evAffPt_affY]; rfl
          have hev_r : p0.eval 1 + p1.eval 1 + p2.eval 1 = 0 := by
            rw [hr_eq, map_add, map_add, map_mul, map_mul, map_pow, hev_p, hev_p, hev_p, Stage2.evAffPt_affX] at hev0
            simpa using hev0
          have hdecomp : r =
              (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p0.eval 1)) +
              (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p1.eval 1)) * Stage2.affX ℚ_[7] +
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p1.eval 1) * (Stage2.affX ℚ_[7] - 1) +
              (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p2.eval 1)) * (Stage2.affX ℚ_[7]) ^ 2 +
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p2.eval 1) * (Stage2.affX ℚ_[7] + 1) * (Stage2.affX ℚ_[7] - 1) := by
            have hz : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p0.eval 1 + p1.eval 1 + p2.eval 1) = 0 := by
              rw [hev_r, map_zero]
            simp only [map_add] at hz; rw [hr_eq]; linear_combination hz
          rw [hdecomp]
          exact w.asIdeal.add_mem (w.asIdeal.add_mem (w.asIdeal.add_mem (w.asIdeal.add_mem
            (hpoly_sub p0) (Ideal.mul_mem_right _ _ (hpoly_sub p1)))
            (Ideal.mul_mem_left _ _ hx1_mem))
            (Ideal.mul_mem_right _ _ (hpoly_sub p2)))
            (Ideal.mul_mem_left _ _ hx1_mem)
        have hmax : w4.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w4.ne_bot w4.isPrime
        exact IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm
      have heq : nuFunc 2 = Stage2.affToFuncField ℚ_[7] nu4DualNumAff /
          Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7] - 1) := by
        rw [nuFunc_two_dual, map_sub, map_one]
      have h0' : Stage2.affToFuncField ℚ_[7] nu4DualNumAff /
          Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7] - 1) ≠ 0 := heq ▸ h0
      rw [show Units.mk0 (nuFunc 2) h0 = Units.mk0 _ h0' from by ext; exact heq]; exact hord_div _ _ hx1 h0'

/-- Local holomorphy of `nuFunc k * ω₂` at any point `(D, m) ∉ {(.P0, 0), (basisDisk k, 0)}`. -/
lemma ptLaurentEmb_nuFunc_holo_of_ne_poles (k : Fin 3) (D : Disk11) (m : ℤ_[7])
    (hP0 : ¬ (D = .P0 ∧ m = 0)) (hBk : ¬ (D = basisDisk k ∧ m = 0)) :
    ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb D m (nuFunc k) *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2))) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
  by_cases hm0 : m = 0
  · subst hm0
    have hD : D ≠ .P0 ∧ D ≠ basisDisk k := ⟨fun h => hP0 ⟨h, rfl⟩, fun h => hBk ⟨h, rfl⟩⟩
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (nuPullPS k D hD), ?_⟩
    rw [shiftPS_zero]; exact ptLaurentEmb_nuFunc_mul_omega2 k D hD
  · have hz_ne : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec D).zPS ≠ 0 := by
      intro hz0; rcases (evalPS_zPS_eq_zero_iff D m).mp hz0 with ⟨_, _, hm⟩; exact hm0 hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hω0, _, _⟩ := disk_aff_ps_spec D m hz_ne
    let ωL : LaurentSeries ℚ_[7] := HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2)))
    have hω_ord : ωL.order = 0 :=
      le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by dsimp only [ωL]; rw [ofPS_coeff_zero]; exact hω0))
        (ofPS_order_nonneg _)
    have hω_ne : ωL ≠ 0 := fun h => hω0 (by have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h; simpa [ωL, ofPS_coeff_zero] using this)
    by_cases hnu0 : nuFunc k = 0
    · exact ⟨0, by rw [hnu0, map_zero, zero_mul, map_zero]⟩
    · have hz_coe : ((diskParam D m).2.2 : ℚ_[7]) ≠ 0 := fun h0 => hz_ne (PadicInt.coe_eq_zero.mp h0)
      have hw_eq := ptPlace_mkPt_fin hz_coe (diskParam_coe_ne D m) (diskParam_coe_qfPoly D m)
      set w := Stage2.affPtSpectrum (((diskParam D m).1 : ℚ_[7]) / ((diskParam D m).2.2 : ℚ_[7]))
        (((diskParam D m).2.1 : ℚ_[7]) / ((diskParam D m).2.2 : ℚ_[7])) _
      have hw_pl : Stage2.ptPlace (diskParamPt D m) = Stage2.Place.fin w := hw_eq
      have hw_ne_P4 : k = 2 → Stage2.Place.fin w ≠ Stage2.ptPlace (Stage2.P4_pt ℚ_[7]) := by
        rintro rfl heq; rw [← hw_pl] at heq
        have h4 : Stage2.P4_pt ℚ_[7] = diskParamPt .P4 0 := basisPtQ7_eq_diskParamPt 2
        rw [h4] at heq; exact hm0 (ptPlace_diskParamPt_inj heq).2
      have hord_nn : 0 ≤ (ptLaurentEmb D m (nuFunc k)).order := by
        have h1 := ordAt_ptPlace_eq_ptLaurentEmb_order D m (Units.mk0 (nuFunc k) hnu0)
        simp only [Units.val_mk0] at h1
        rw [hw_pl] at h1; rw [← h1]; exact ordAt_nuFunc_fin_nonneg k w hw_ne_P4 hnu0
      have h1_ne : ptLaurentEmb D m (nuFunc k) ≠ 0 :=
        fun h => hnu0 ((ptLaurentEmb D m).injective (h.trans (map_zero _).symm))
      have hprod_nn : 0 ≤ (ptLaurentEmb D m (nuFunc k) * ωL).order := by
        rw [HahnSeries.order_mul h1_ne hω_ne, hω_ord, add_zero]; exact hord_nn
      refine ⟨PowerSeries.mk fun n => (ptLaurentEmb D m (nuFunc k) * ωL).coeff (n : ℤ), ?_⟩
      ext r; cases r with
      | ofNat n => rw [Int.ofNat_eq_natCast, ofPS_coeff_nat, PowerSeries.coeff_mk]
      | negSucc n =>
        rw [ofPS_coeff_neg _ (Int.negSucc_lt_zero n)]
        exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (Int.negSucc_lt_zero n) hprod_nn)

end BdmtvSplitCartan13.Stage4
