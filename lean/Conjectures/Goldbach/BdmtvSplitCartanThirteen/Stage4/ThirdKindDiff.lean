import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCerts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindBidiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindRecip

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6: Third-Kind Differentials, Reciprocity, and Exactness

Top-level Stage 4 third-kind differential module transitively exporting the full Coleman-Gross
7-adic local pairing stack (`ThirdKindCore`, `ThirdKindCerts`, `ThirdKindPairing`,
`ThirdKindBidiff`, `ThirdKindRecip`) and proving:
- exact logarithmic derivative integration `log7_evalPS_div_eq_intPS_logDeriv`,
- the `r = 7^{-1/2}` weighted-annulus residue limit `Ann7.annulus_log_residue_eq_neg_intEta`,
- the infinity-divisor residue limit `inf_log_residue_eq_cupInf2Z7`, and
- exactness `sum_thirdKindAll_eq_logDeriv` / `sum_thirdKind_eq_logDeriv`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 5: Logarithmic Derivative Integration, `r = 7^{-1/2}` Annulus Limit, and Exactness -/

/-! ### 5a. Exact Logarithmic Derivative Integration `log7_evalPS_div_eq_intPS_logDeriv` -/

private lemma log7_coe_principal_unit {u : ℤ_[7]} (hu : PadicInt.toZMod u = 1) :
    log7 (u : ℚ_[7]) = log7Unit u := by
  have hu_ne : PadicInt.toZMod u ≠ 0 := by rw [hu]; decide
  have hu0 : (u : ℚ_[7]) ≠ 0 := by
    intro h0; have hz : u = 0 := PadicInt.coe_eq_zero.mp h0; rw [hz, map_zero] at hu_ne; exact hu_ne rfl
  unfold log7
  split_ifs with h
  · exact absurd h hu0
  · rw [unitPart7_coe_unit hu_ne, log7Unit_pow hu 6, Nat.cast_ofNat, ← mul_assoc, inv6Z7_mul_six, one_mul]

private lemma norm_log7OneAdd_sub_seven_mul (a : ℤ_[7]) :
    ‖log7OneAdd a - 7 * a‖ ≤ ‖a‖ ^ 2 * ((7 : ℝ)⁻¹) ^ 2 := by
  rw [log7OneAdd, (summable_log7OneAddTerm a).tsum_eq_zero_add]
  have h0 : log7OneAddTerm a 0 = 7 * a := by
    apply PadicInt.coe_inj.mp
    simp [log7OneAddTerm, coe_scaleDiv7Pow, padicInt_coe_ofNat 7]; ring
  rw [h0, add_sub_cancel_left]
  refine norm_tsum_le_of_forall_norm_le (by positivity) ((summable_nat_add_iff 1).mpr (summable_log7OneAddTerm a)) fun n => ?_
  unfold log7OneAddTerm
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_scaleDiv7Pow, norm_pow]
  have ha_pow : ‖a‖ ^ (n + 2) ≤ ‖a‖ ^ 2 := by
    rw [show n + 2 = 2 + n by omega, pow_add]
    calc ‖a‖ ^ 2 * ‖a‖ ^ n ≤ ‖a‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg a) (PadicInt.norm_le_one a)) (by positivity)
      _ = ‖a‖ ^ 2 := mul_one _
  have h7_pow : (7 : ℝ) ^ (-(n + 2 - multiplicity 7 (n + 2) : ℤ)) ≤ ((7 : ℝ)⁻¹) ^ 2 := by
    have hm := multiplicity_seven_add_le (k := n + 2) (N := 2) (by omega) (by norm_num) (by omega)
    rw [inv_pow, ← zpow_natCast (7 : ℝ) 2, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (by omega)
  exact mul_le_mul ha_pow h7_pow (by positivity) (by positivity)

private lemma log7_evalPS_div_eq_tsum (f : PowerSeries ℤ_[7])
    (hf : PadicInt.toZMod (PowerSeries.constantCoeff f) ≠ 0) :
    ∃ cLog : ℕ → ℚ_[7],
      cLog 0 = 0 ∧
      (∀ k : ℕ, ‖cLog k‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) ∧
      (∀ m : ℤ_[7],
        (log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) / (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) : ℚ_[7]) =
        ∑' k : ℕ, cLog k * (m : ℚ_[7]) ^ k) := by
  have hf_ne : ∀ m : ℤ_[7], (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) ≠ 0 := fun m h0 => by
    have hz : evalPS (7 * m) (dvd_mul_right 7 m) f = 0 := PadicInt.coe_eq_zero.mp h0
    have hm := congrArg PadicInt.toZMod hz
    rw [toZMod_evalPS, map_zero] at hm
    exact hf hm
  let c0Inv : ℤ_[7] := invOfToZModNeZero (PowerSeries.constantCoeff f) hf
  let u : PowerSeries ℤ_[7] := PowerSeries.C c0Inv * f
  let v : PowerSeries ℤ_[7] := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) u
  have hu_eq : u = 1 + PowerSeries.X * v := by
    apply PowerSeries.ext; intro k
    cases k with
    | zero =>
      simp only [u, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul,
        PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, zero_mul, add_zero]
      exact invOfToZModNeZero_mul _ hf
    | succ r =>
      simp [v, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul]
  have hu_ev : ∀ m : ℤ_[7],
      ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) / (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) =
        (evalPS (7 * m) (dvd_mul_right 7 m) u : ℚ_[7]) := fun m => by
    have h0' : evalPS (7 * 0) (dvd_mul_right 7 0) f = PowerSeries.constantCoeff f := by
      simp [evalPS, evalPSFun_zero_arg]
    have hmul : (c0Inv : ℚ_[7]) * ((PowerSeries.constantCoeff f : ℤ_[7]) : ℚ_[7]) = 1 := by
      have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) (invOfToZModNeZero_mul (PowerSeries.constantCoeff f) hf)
      simpa using this
    rw [h0']
    simp only [u, map_mul, evalPS_C, PadicInt.coe_mul]
    have hfc : ((PowerSeries.constantCoeff f : ℤ_[7]) : ℚ_[7]) ≠ 0 := by rw [← h0']; exact hf_ne 0
    rw [div_eq_iff hfc]
    linear_combination (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) * hmul.symm
  let g : PowerSeries ℤ_[7] := PowerSeries.X * v
  have hg_pow_coeff0 : ∀ n k : ℕ, k < n + 1 → PowerSeries.coeff k (g ^ (n + 1)) = 0 := by
    intro n k hk
    have hX : g ^ (n + 1) = PowerSeries.X ^ (n + 1) * v ^ (n + 1) := by dsimp only [g]; ring
    rw [hX, PowerSeries.coeff_X_pow_mul']
    simp [not_le_of_gt hk]
  let cLog : ℕ → ℚ_[7] := fun k =>
    (7 : ℚ_[7]) ^ k * ∑ n ∈ Finset.range k,
      (-1 : ℚ_[7]) ^ n * (((n + 1 : ℕ) : ℚ_[7])⁻¹) * ((PowerSeries.coeff k (g ^ (n + 1)) : ℤ_[7]) : ℚ_[7])
  refine ⟨cLog, by simp [cLog], ?_, ?_⟩
  · intro k
    dsimp only [cLog]
    rw [norm_mul, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsum_le : ∀ (s : Finset ℕ) (F : ℕ → ℚ_[7]) {M : ℝ}, 0 ≤ M → (∀ i ∈ s, ‖F i‖ ≤ M) → ‖∑ i ∈ s, F i‖ ≤ M := by
      intro s F M hM hF
      induction s using Finset.induction_on with
      | empty => simpa using hM
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF a (Finset.mem_insert_self a s))
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))
    refine hsum_le _ _ (by positivity) fun n hn => ?_
    have hn_lt : n < k := Finset.mem_range.mp hn
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, PadicInt.norm_coe]
    calc ‖(((n + 1 : ℕ) : ℚ_[7])⁻¹)‖ * ‖PowerSeries.coeff k (g ^ (n + 1))‖
        ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul (padic_norm_natCast_inv_le (n + 1) (Nat.succ_pos n)) (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
      _ ≤ ((k + 1 : ℕ) : ℝ) := by rw [mul_one]; exact_mod_cast (show n + 1 ≤ k + 1 by omega)
  · intro m
    rw [hu_ev m]
    have hu1 : PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) u) = 1 := by
      rw [toZMod_evalPS, hu_eq, map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero, map_one]
    rw [log7_coe_principal_unit hu1]
    have hu_val : evalPS (7 * m) (dvd_mul_right 7 m) u = 1 + 7 * (m * evalPS (7 * m) (dvd_mul_right 7 m) v) := by
      rw [hu_eq, map_add, map_one, map_mul, evalPS_X]; ring
    rw [hu_val, log7Unit_one_add_seven_mul]
    let T : ℕ × ℕ → ℚ_[7] := fun p =>
      (-1 : ℚ_[7]) ^ p.1 * (((p.1 + 1 : ℕ) : ℚ_[7])⁻¹) *
        ((PowerSeries.coeff p.2 (g ^ (p.1 + 1)) : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ p.2 * (m : ℚ_[7]) ^ p.2
    have hT_norm : ∀ p : ℕ × ℕ,
        ‖T p‖ ≤ if p.2 < p.1 + 1 then 0 else ((p.1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ p.2 := fun p => by
      dsimp only [T]
      split_ifs with hlt
      · rw [hg_pow_coeff0 p.1 p.2 hlt, PadicInt.coe_zero, mul_zero, zero_mul, zero_mul, norm_zero]
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          PadicInt.norm_coe, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow, norm_pow, PadicInt.norm_coe]
        calc ‖(((p.1 + 1 : ℕ) : ℚ_[7])⁻¹)‖ * ‖PowerSeries.coeff p.2 (g ^ (p.1 + 1))‖ *
              ((7 : ℝ)⁻¹) ^ p.2 * ‖m‖ ^ p.2
            ≤ ((p.1 + 1 : ℕ) : ℝ) * 1 * ((7 : ℝ)⁻¹) ^ p.2 * 1 := by
              gcongr
              · exact padic_norm_natCast_inv_le (p.1 + 1) (Nat.succ_pos p.1)
              · exact PadicInt.norm_le_one _
              · exact pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)
          _ = _ := by ring
    have hmaj_sum : Summable (fun p : ℕ × ℕ => if p.2 < p.1 + 1 then (0 : ℝ) else ((p.1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ p.2) := by
      rw [summable_prod_of_nonneg (fun p => by split_ifs <;> positivity)]
      constructor
      · intro n
        have hs : Summable (fun k : ℕ => ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) :=
          summable_geom_seven_inv.mul_left _
        refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hs
        split_ifs <;> [positivity; exact le_rfl]
      · have hbound_n : ∀ n : ℕ,
            (∑' k : ℕ, if k < n + 1 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) ≤
            (2 : ℝ) * (((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) := by
          intro n
          have hsum_k : Summable (fun k : ℕ => if k < n + 1 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) := by
            refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
              (summable_geom_seven_inv.mul_left ((n + 1 : ℕ) : ℝ))
            split_ifs <;> [positivity; exact le_rfl]
          rw [← hsum_k.sum_add_tsum_nat_add (n + 1)]
          have h0f : ∑ k ∈ Finset.range (n + 1), (if k < n + 1 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.mp hk]
          rw [h0f, zero_add]
          have htail : (∑' k : ℕ, if k + (n + 1) < n + 1 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (k + (n + 1))) =
              (((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) * ∑' k : ℕ, ((7 : ℝ)⁻¹) ^ k := by
            rw [← tsum_mul_left]
            congr 1; ext k
            simp only [show ¬ (k + (n + 1) < n + 1) by omega, ↓reduceIte, pow_add]; ring
          rw [htail, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          have h76 : (1 - (7 : ℝ)⁻¹)⁻¹ ≤ 2 := by norm_num
          calc (((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) * (1 - (7 : ℝ)⁻¹)⁻¹
              ≤ (((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) * 2 :=
                mul_le_mul_of_nonneg_left h76 (by positivity)
            _ = _ := by ring
        refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun k => by split_ifs <;> positivity)
          hbound_n (summable_nat_mul_geom_seven_inv.mul_left 2)
    have hT_sum : Summable T := Summable.of_norm_bounded hmaj_sum hT_norm
    let hcoe_hom : ℤ_[7] →+ ℚ_[7] := { toFun := fun x => (x : ℚ_[7]), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
    have hcoe_cont : Continuous hcoe_hom :=
      Isometry.continuous fun x y => by
        simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PadicInt.coe_sub]
    have hL : (log7OneAdd (m * evalPS (7 * m) (dvd_mul_right 7 m) v) : ℚ_[7]) = ∑' n : ℕ, ∑' k : ℕ, T (n, k) := by
      have hs := ((summable_log7OneAddTerm (m * evalPS (7 * m) (dvd_mul_right 7 m) v)).hasSum).map hcoe_hom hcoe_cont
      change hcoe_hom (∑' n, log7OneAddTerm (m * evalPS (7 * m) (dvd_mul_right 7 m) v) n) = _
      rw [← hs.tsum_eq]
      congr 1; funext n
      have hgn : evalPS (7 * m) (dvd_mul_right 7 m) (g ^ (n + 1)) =
          (7 : ℤ_[7]) ^ (n + 1) * (m * evalPS (7 * m) (dvd_mul_right 7 m) v) ^ (n + 1) := by
        rw [map_pow, show g = PowerSeries.X * v from rfl, map_mul, evalPS_X, ← mul_pow]; ring_nf
      have hs_g := ((summable_powerSeries_term (g ^ (n + 1)) (dvd_mul_right 7 m)).hasSum).map hcoe_hom hcoe_cont
      have hterm_eq : (log7OneAddTerm (m * evalPS (7 * m) (dvd_mul_right 7 m) v) n : ℚ_[7]) =
          (-1 : ℚ_[7]) ^ n * (((n + 1 : ℕ) : ℚ_[7])⁻¹) * (evalPS (7 * m) (dvd_mul_right 7 m) (g ^ (n + 1)) : ℚ_[7]) := by
        unfold log7OneAddTerm
        rw [hgn]
        simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one, coe_scaleDiv7Pow,
          padicInt_coe_ofNat 7, div_eq_mul_inv]
        ring
      change (log7OneAddTerm (m * evalPS (7 * m) (dvd_mul_right 7 m) v) n : ℚ_[7]) = _
      rw [hterm_eq]
      change _ * hcoe_hom (∑' k, PowerSeries.coeff k (g ^ (n + 1)) * (7 * m) ^ k) = _
      rw [← hs_g.tsum_eq, ← tsum_mul_left]
      congr 1; funext k
      simp only [hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, T,
        PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_ofNat 7, mul_pow]
      ring
    have hR : ∑' k : ℕ, cLog k * (m : ℚ_[7]) ^ k = ∑' k : ℕ, ∑' n : ℕ, T (n, k) := by
      congr 1; funext k
      have hTk : Summable (fun n : ℕ => T (n, k)) :=
        Summable.comp_injective hT_sum (i := fun n => (n, k)) (fun _ _ h => (Prod.mk.inj h).1)
      rw [← hTk.sum_add_tsum_nat_add k]
      have htail0 : ∑' n : ℕ, T (n + k, k) = 0 := by
        have hz : ∀ n : ℕ, T (n + k, k) = 0 := fun n => by
          dsimp only [T]; rw [hg_pow_coeff0 (n + k) k (by omega), PadicInt.coe_zero, mul_zero, zero_mul, zero_mul]
        simp_rw [hz]; exact tsum_zero
      rw [htail0, add_zero]
      dsimp only [cLog, T]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hL, hR]
    have hT_unc : Summable (Function.uncurry fun n k => T (n, k)) := hT_sum
    exact (hT_unc.tsum_comm' (fun n => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
      (fun k => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1))).symm

private lemma tendsto_log7_evalPS_diffQuot (f : PowerSeries ℤ_[7])
    (hf : PadicInt.toZMod (PowerSeries.constantCoeff f) ≠ 0) (m : ℤ_[7]) :
    let invF := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hf)).unit⁻¹.1
    Tendsto (fun h : ℕ =>
        ((log7 ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f : ℚ_[7]) /
                (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) -
          log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
                (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds ((evalPS (7 * m) (dvd_mul_right 7 m) (derivPS f * invF) : ℤ_[7]) : ℚ_[7])) := by
  intro invF
  have hf_ne : ∀ x : ℤ_[7], (evalPS (7 * x) (dvd_mul_right 7 x) f : ℚ_[7]) ≠ 0 := fun x h0 => by
    have hz : evalPS (7 * x) (dvd_mul_right 7 x) f = 0 := PadicInt.coe_eq_zero.mp h0
    have hm := congrArg PadicInt.toZMod hz
    rw [toZMod_evalPS, map_zero] at hm
    exact hf hm
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] := { toFun := fun x => (x : ℚ_[7]), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by
      simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PadicInt.coe_sub]
  have hf_deriv : Tendsto (fun h : ℕ =>
      ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f -
        evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds ((evalPS (7 * m) (dvd_mul_right 7 m) (derivPS f) : ℤ_[7]) : ℚ_[7])) := by
    let cf : ℕ → ℚ_[7] := fun k => ((PowerSeries.coeff k f : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ k
    have hcf_b : ∀ k, ‖cf k‖ ≤ 1 * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun k => by
      rw [one_mul]; dsimp only [cf]
      rw [norm_mul, PadicInt.norm_coe, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ‖PowerSeries.coeff k f‖ * ((7 : ℝ)⁻¹) ^ k ≤ 1 * ((7 : ℝ)⁻¹) ^ k :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hlim := ((tendsto_analytic_diffQuot (by norm_num) hcf_b m).2.2).div_const (7 : ℚ_[7])
    have hev : ∀ x : ℤ_[7], (evalPS (7 * x) (dvd_mul_right 7 x) f : ℚ_[7]) = ∑' k : ℕ, cf k * (x : ℚ_[7]) ^ k := fun x => by
      have hs := ((summable_powerSeries_term f (dvd_mul_right 7 x)).hasSum).map hcoe_hom hcoe_cont
      change hcoe_hom (∑' k, PowerSeries.coeff k f * (7 * x) ^ k) = _
      rw [← hs.tsum_eq]; congr 1; funext k
      simp [hcoe_hom, Function.comp_apply, cf, PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_ofNat 7, mul_pow]; ring
    have hev_d : (∑' k : ℕ, ((k + 1 : ℕ) : ℚ_[7]) * cf (k + 1) * (m : ℚ_[7]) ^ k) / (7 : ℚ_[7]) =
        ((evalPS (7 * m) (dvd_mul_right 7 m) (derivPS f) : ℤ_[7]) : ℚ_[7]) := by
      have hs := ((summable_powerSeries_term (derivPS f) (dvd_mul_right 7 m)).hasSum).map hcoe_hom hcoe_cont
      change _ = hcoe_hom (∑' k, PowerSeries.coeff k (derivPS f) * (7 * m) ^ k)
      rw [← hs.tsum_eq, div_eq_mul_inv, ← tsum_mul_right]
      congr 1; funext k
      have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
      simp only [hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, cf, coeff_derivPS,
        PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow, padicInt_coe_ofNat 7, mul_pow, pow_succ]
      field_simp [h7ne]
    rw [hev_d] at hlim
    refine hlim.congr fun h => ?_
    rw [PadicInt.coe_sub, hev, hev, div_div, mul_comm]
  have hinv_ev : (evalPS (7 * m) (dvd_mul_right 7 m) invF : ℚ_[7]) =
      ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]))⁻¹ := by
    have hm1 := congrArg (fun x => (evalPS (7 * m) (dvd_mul_right 7 m) x : ℚ_[7]))
      (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hf)).mul_val_inv
    rw [map_mul, map_one, PadicInt.coe_mul, PadicInt.coe_one] at hm1
    exact eq_inv_of_mul_eq_one_right hm1
  have htarget : ((evalPS (7 * m) (dvd_mul_right 7 m) (derivPS f) : ℤ_[7]) : ℚ_[7]) *
      ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]))⁻¹ =
      ((evalPS (7 * m) (dvd_mul_right 7 m) (derivPS f * invF) : ℤ_[7]) : ℚ_[7]) := by
    rw [map_mul, PadicInt.coe_mul, hinv_ev]
  have hlin := hf_deriv.mul_const ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]))⁻¹
  rw [htarget] at hlin
  let a_h : ℕ → ℤ_[7] := fun h =>
    let diff := evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f - evalPS (7 * m) (dvd_mul_right 7 m) f
    divSeven (show (7 : ℤ_[7]) ∣ (diff * evalPS (7 * m) (dvd_mul_right 7 m) invF) by
      rw [← toZMod_eq_zero_iff_dvd_seven, map_mul, map_sub, toZMod_evalPS, toZMod_evalPS, sub_self, zero_mul])
  have ha_dvd : ∀ h : ℕ, (7 : ℤ_[7]) ^ h ∣ a_h h := fun h => by
    have hd_diff : (7 : ℤ_[7]) ^ (h + 1) ∣
        (evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f - evalPS (7 * m) (dvd_mul_right 7 m) f) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      change ‖evalPSFun (7 * (m + (7 : ℤ_[7]) ^ h)) f - evalPSFun (7 * m) f‖ ≤ _
      rw [evalPSFun, evalPSFun,
        (summable_powerSeries_term f (dvd_mul_right 7 _)).tsum_eq_zero_add,
        (summable_powerSeries_term f (dvd_mul_right 7 m)).tsum_eq_zero_add]
      simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
      have hs1 := (summable_nat_add_iff 1).mpr (summable_powerSeries_term f (dvd_mul_right 7 (m + (7 : ℤ_[7]) ^ h)))
      have hs2 := (summable_nat_add_iff 1).mpr (summable_powerSeries_term f (dvd_mul_right 7 m))
      rw [← hs1.tsum_sub hs2]
      refine norm_tsum_le_of_forall_norm_le (by positivity) (hs1.sub hs2) fun k => ?_
      rw [norm_le_seven_neg_pow_iff_dvd, ← mul_sub, mul_pow, mul_pow, ← mul_sub]
      have hsub : ((m + (7 : ℤ_[7]) ^ h) - m) ∣ ((m + (7 : ℤ_[7]) ^ h) ^ (k + 1) - m ^ (k + 1)) :=
        sub_dvd_pow_sub_pow _ _ (k + 1)
      simp only [add_sub_cancel_left] at hsub
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_pow_self 7 (Nat.succ_ne_zero k)) hsub) _
    have h7_mul : (7 : ℤ_[7]) * a_h h =
        (evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f - evalPS (7 * m) (dvd_mul_right 7 m) f) *
          evalPS (7 * m) (dvd_mul_right 7 m) invF :=
      seven_mul_divSeven _
    rcases dvd_mul_of_dvd_left hd_diff (evalPS (7 * m) (dvd_mul_right 7 m) invF) with ⟨q, hq⟩
    rw [pow_succ'] at hq
    have h7ne : (7 : ℤ_[7]) ≠ 0 := by
      intro h0; have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) h0; norm_num at this
    refine ⟨q, mul_left_cancel₀ h7ne ?_⟩
    rw [h7_mul, hq]; ring
  have hlog_sub_eq : ∀ h : ℕ,
      log7 ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f : ℚ_[7]) /
            (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) -
      log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
            (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) =
      log7OneAdd (a_h h) := fun h => by
    have hdiv : ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f : ℚ_[7]) /
            (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) /
        ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
            (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) =
        ((1 + 7 * a_h h : ℤ_[7]) : ℚ_[7]) := by
      rw [div_div_div_cancel_right₀ (hf_ne 0), PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul, padicInt_coe_ofNat 7]
      have h7_eq : (7 : ℚ_[7]) * (a_h h : ℚ_[7]) =
          ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f : ℚ_[7]) -
           (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7])) *
          ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]))⁻¹ := by
        have hm := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) (seven_mul_divSeven (show (7 : ℤ_[7]) ∣
            ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f -
              evalPS (7 * m) (dvd_mul_right 7 m) f) * evalPS (7 * m) (dvd_mul_right 7 m) invF) by
          rw [← toZMod_eq_zero_iff_dvd_seven, map_mul, map_sub, toZMod_evalPS, toZMod_evalPS, sub_self, zero_mul]))
        simpa [a_h, PadicInt.coe_mul, PadicInt.coe_sub, padicInt_coe_ofNat 7, hinv_ev] using hm
      rw [h7_eq]
      field_simp [hf_ne m]
      ring
    rw [← log7_div (div_ne_zero (hf_ne _) (hf_ne 0)) (div_ne_zero (hf_ne m) (hf_ne 0)), hdiv,
      log7_coe_principal_unit (by simp [map_add, map_mul, show PadicInt.toZMod (7 : ℤ_[7]) = 0 by rw [toZMod_eq_zero_iff_dvd_seven]]),
      log7Unit_one_add_seven_mul]
  have hrem_zero : Tendsto (fun h : ℕ =>
      ((log7OneAdd (a_h h) - 7 * a_h h : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun h : ℕ => ((7 : ℝ)⁻¹) ^ h) atTop (nhds 0) :=
      summable_geom_seven_inv.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    rcases ht0 ε hε with ⟨N, hN⟩
    refine ⟨N, fun h hh => ?_⟩
    rw [dist_zero_right, norm_div, PadicInt.norm_coe, norm_mul,
      show ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ by rw [← pow_one (7 : ℚ_[7]), padic_norm_seven_pow]; norm_num,
      padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow]
    have ha_norm : ‖a_h h‖ ≤ ((7 : ℝ)⁻¹) ^ h := by
      have h1 := (norm_le_seven_neg_pow_iff_dvd h _).mpr (ha_dvd h)
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1
    have hle : ‖log7OneAdd (a_h h) - 7 * a_h h‖ / ((7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ h) ≤ ((7 : ℝ)⁻¹) ^ h := by
      have hnum := (norm_log7OneAdd_sub_seven_mul (a_h h)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha_norm 2) (by positivity))
      rw [div_le_iff₀ (by positivity)]
      calc ‖log7OneAdd (a_h h) - 7 * a_h h‖
          ≤ (((7 : ℝ)⁻¹) ^ h) ^ 2 * ((7 : ℝ)⁻¹) ^ 2 := hnum
        _ = (((7 : ℝ)⁻¹) ^ h * ((7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ h)) * (7 : ℝ)⁻¹ := by ring
        _ ≤ (((7 : ℝ)⁻¹) ^ h * ((7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ h)) * 1 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = ((7 : ℝ)⁻¹) ^ h * ((7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ h) := mul_one _
    have hlt : ((7 : ℝ)⁻¹) ^ h < ε := by
      have h1 := hN h hh; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htot := hlin.add hrem_zero
  rw [add_zero] at htot
  refine htot.congr fun h => ?_
  rw [hlog_sub_eq h]
  have h7a : ((7 * a_h h : ℤ_[7]) : ℚ_[7]) =
      ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f -
        evalPS (7 * m) (dvd_mul_right 7 m) f : ℤ_[7]) : ℚ_[7]) *
      ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]))⁻¹ := by
    have hm := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) (seven_mul_divSeven (show (7 : ℤ_[7]) ∣
        ((evalPS (7 * (m + (7 : ℤ_[7]) ^ h)) (dvd_mul_right 7 _) f -
          evalPS (7 * m) (dvd_mul_right 7 m) f) * evalPS (7 * m) (dvd_mul_right 7 m) invF) by
      rw [← toZMod_eq_zero_iff_dvd_seven, map_mul, map_sub, toZMod_evalPS, toZMod_evalPS, sub_self, zero_mul]))
    simpa [a_h, PadicInt.coe_mul, PadicInt.coe_sub, padicInt_coe_ofNat 7, hinv_ev] using hm
  rw [PadicInt.coe_sub, PadicInt.coe_sub, h7a, PadicInt.coe_sub]
  ring

/-- **Exact Logarithmic Derivative Integration Formula**:
  For ANY unit power series `f ∈ ℤ_[7][[T]]ˣ` (`f(0) ≢ 0 mod 7`) and ALL `m₁, m₀ ∈ ℤ_[7]`,
  `log7 (f(7 m₁) / f(7 m₀)) = ∫_{7 m₀}^{7 m₁} (f'(T) / f(T)) dT`. -/
theorem log7_evalPS_div_eq_intPS_logDeriv (f : PowerSeries ℤ_[7])
    (hf : PadicInt.toZMod (PowerSeries.constantCoeff f) ≠ 0) (m₁ m₀ : ℤ_[7]) :
    let invF := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hf)).unit⁻¹.1
    log7 ((evalPS (7 * m₁) (dvd_mul_right 7 m₁) f : ℚ_[7]) /
          (evalPS (7 * m₀) (dvd_mul_right 7 m₀) f : ℚ_[7])) =
      intPS (derivPS f * invF) m₁ - intPS (derivPS f * invF) m₀ := by
  intro invF
  have hf_ne : ∀ m : ℤ_[7], (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) ≠ 0 := fun m h0 => by
    have hz : evalPS (7 * m) (dvd_mul_right 7 m) f = 0 := PadicInt.coe_eq_zero.mp h0
    have hm := congrArg PadicInt.toZMod hz
    rw [toZMod_evalPS, map_zero] at hm
    exact hf hm
  suffices h0 : ∀ m : ℤ_[7],
      log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
            (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) =
        intPS (derivPS f * invF) m by
    have hdiv : (evalPS (7 * m₁) (dvd_mul_right 7 m₁) f : ℚ_[7]) / (evalPS (7 * m₀) (dvd_mul_right 7 m₀) f : ℚ_[7]) =
        ((evalPS (7 * m₁) (dvd_mul_right 7 m₁) f : ℚ_[7]) / (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) /
        ((evalPS (7 * m₀) (dvd_mul_right 7 m₀) f : ℚ_[7]) / (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) :=
      (div_div_div_cancel_right₀ (hf_ne 0) _ _).symm
    rw [hdiv, log7_div (div_ne_zero (hf_ne m₁) (hf_ne 0)) (div_ne_zero (hf_ne m₀) (hf_ne 0)), h0 m₁, h0 m₀]
  rcases log7_evalPS_div_eq_tsum f hf with ⟨cLog, hcLog0, hcLog_bound, hlog_eq_tsum⟩
  let c : ℕ → ℚ_[7] := fun k => cLog k - (intPSCoeff (derivPS f * invF) k : ℚ_[7])
  have hc_bound : ∀ k : ℕ, ‖c k‖ ≤ 1 * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun k => by
    rw [one_mul]
    have h2 : ‖-(intPSCoeff (derivPS f * invF) k : ℚ_[7])‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := by
      rw [norm_neg, PadicInt.norm_coe]
      cases k with
      | zero => simp [intPSCoeff]
      | succ r =>
        exact (norm_scaleDiv7Pow_le_linear_geom (r + 1) (Nat.succ_pos r) _).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (r + 1)) (by positivity))
    dsimp only [c]; rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcLog_bound k) h2)
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] := { toFun := fun x => (x : ℚ_[7]), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by
      simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PadicInt.coe_sub]
  have hH_eq : ∀ m : ℤ_[7],
      ((log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) / (evalPS (7 * 0) (dvd_mul_right 7 0) f : ℚ_[7])) -
        intPS (derivPS f * invF) m : ℤ_[7]) : ℚ_[7]) = ∑' k : ℕ, c k * (m : ℚ_[7]) ^ k := fun m => by
    rw [PadicInt.coe_sub, hlog_eq_tsum m]
    have hs1 : Summable (fun k => cLog k * (m : ℚ_[7]) ^ k) :=
      (tendsto_analytic_diffQuot (by norm_num : (0 : ℝ) ≤ 1) (fun k => by simpa using hcLog_bound k) m).1
    have hs2 : HasSum (fun k => (intPSCoeff (derivPS f * invF) k : ℚ_[7]) * (m : ℚ_[7]) ^ k)
        (intPS (derivPS f * invF) m : ℚ_[7]) := by
      have hs := ((summable_intPS_term (derivPS f * invF) m).hasSum).map hcoe_hom hcoe_cont
      refine hs.congr_fun fun k => by simp [hcoe_hom, PadicInt.coe_mul, PadicInt.coe_pow]
    rw [← hs2.tsum_eq, ← hs1.tsum_sub hs2.summable]
    congr 1; funext k; dsimp only [c]; ring
  have hc0 : c 0 = 0 := by
    simp [c, hcLog0, intPSCoeff]
  have hderiv0 : ∀ m : ℤ_[7],
      Tendsto (fun h : ℕ =>
        ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
         (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds 0) := fun m => by
    have hdiff := (tendsto_log7_evalPS_diffQuot f hf m).sub (tendsto_intPS_diffQuot (derivPS f * invF) m)
    rw [sub_self] at hdiff
    refine hdiff.congr fun h => ?_
    rw [← hH_eq (m + (7 : ℤ_[7]) ^ h), ← hH_eq m]
    simp only [PadicInt.coe_sub]
    ring
  intro m
  have hzero := analytic_eq_zero_of_diffQuot_zero (by norm_num) hc0 hc_bound hderiv0 m
  rw [← hH_eq m] at hzero
  exact sub_eq_zero.mp (PadicInt.coe_eq_zero.mp hzero)

/-! ### 5b. The `r = 7^{-1/2}` Annulus Algebra `Ann7` and Annulus Log Residue -/

/-- Exact weight `(√7)^n` for the `r = 7^{-1/2}` annulus (`|t|^n = wAnn (-n)`). -/
noncomputable def wAnn (n : ℤ) : ℝ := (Real.sqrt 7) ^ n

theorem wAnn_pos (n : ℤ) : 0 < wAnn n := zpow_pos (Real.sqrt_pos.mpr (by norm_num)) n

theorem wAnn_nonneg (n : ℤ) : 0 ≤ wAnn n := le_of_lt (wAnn_pos n)

theorem wAnn_zero : wAnn 0 = 1 := zpow_zero _

theorem wAnn_add (a b : ℤ) : wAnn (a + b) = wAnn a * wAnn b :=
  zpow_add₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) a b

theorem wAnn_neg (n : ℤ) : wAnn (-n) = (wAnn n)⁻¹ := zpow_neg _ n

theorem wAnn_two_mul (k : ℤ) : wAnn (2 * k) = (7 : ℝ) ^ k := by
  unfold wAnn
  rw [zpow_mul, zpow_two, Real.mul_self_sqrt (by norm_num)]

/-- The `r = 7^{-1/2}` annulus Laurent series ring `Ann7`: bilateral series `∑_{n ∈ ℤ} a_n t^n`
  over `ℚ_[7]` with `∑_{n ∈ ℤ} ‖a_n‖₇ * (√7)^{-n} < ∞`. -/
structure Ann7 where
  coeff : ℤ → ℚ_[7]
  summable_weighted : Summable (fun n : ℤ => ‖coeff n‖ * wAnn (-n))

theorem Ann7.ext {x y : Ann7} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

namespace Ann7
noncomputable section

/-- Ultrametric `r = 7^{-1/2}` sup-norm predicate `∀ n : ℤ, ‖a_n‖₇ * (√7)^{-n} ≤ B`. -/
def BoundedBy (a : Ann7) (B : ℝ) : Prop :=
  ∀ n : ℤ, ‖a.coeff n‖ * wAnn (-n) ≤ B

theorem summable_coeff_mul (a b : Ann7) (n : ℤ) :
    Summable (fun k : ℤ => a.coeff k * b.coeff (n - k)) := by
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℤ, ‖b.coeff j‖ * wAnn (-j) ≤ M := by
    refine ⟨∑' j : ℤ, ‖b.coeff j‖ * wAnn (-j), tsum_nonneg (fun j => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)), fun j => ?_⟩
    exact b.summable_weighted.le_tsum j (fun i _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _))
  rcases hB with ⟨M, hM, hbM⟩
  refine Summable.of_norm_bounded (a.summable_weighted.mul_right (M * wAnn n)) fun k => ?_
  rw [norm_mul]
  have hw : wAnn (-k) * wAnn (-(n - k)) * wAnn n = 1 := by
    rw [← wAnn_add, ← wAnn_add, show -k + -(n - k) + n = 0 by ring, wAnn_zero]
  calc ‖a.coeff k‖ * ‖b.coeff (n - k)‖
      = (‖a.coeff k‖ * wAnn (-k)) * (‖b.coeff (n - k)‖ * wAnn (-(n - k))) * wAnn n := by
        rw [show (‖a.coeff k‖ * wAnn (-k)) * (‖b.coeff (n - k)‖ * wAnn (-(n - k))) * wAnn n =
          (‖a.coeff k‖ * ‖b.coeff (n - k)‖) * (wAnn (-k) * wAnn (-(n - k)) * wAnn n) by ring, hw, mul_one]
    _ ≤ (‖a.coeff k‖ * wAnn (-k)) * M * wAnn n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbM (n - k)) (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))) (wAnn_nonneg n)
    _ = (‖a.coeff k‖ * wAnn (-k)) * (M * wAnn n) := by ring

def zero : Ann7 := ⟨fun _ => 0, by simp [summable_zero]⟩

def one : Ann7 :=
  ⟨fun n => if n = 0 then 1 else 0, by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [Finset.mem_singleton.not.mp hn]⟩

def neg (a : Ann7) : Ann7 :=
  ⟨fun n => -a.coeff n, by simpa [norm_neg] using a.summable_weighted⟩

def sum (a b : Ann7) : Ann7 :=
  ⟨fun n => a.coeff n + b.coeff n, by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun n => ?_)
      (a.summable_weighted.add b.summable_weighted)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wAnn_nonneg (-n))⟩

def diff (a b : Ann7) : Ann7 := sum a (neg b)

private lemma padic_norm_tsum_int_le {f : ℤ → ℚ_[7]} {B : ℝ} (hB : 0 ≤ B)
    (hsum : Summable f) (hb : ∀ k : ℤ, ‖f k‖ ≤ B) : ‖∑' k : ℤ, f k‖ ≤ B := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  rw [← e.tsum_eq]
  exact padic_norm_tsum_le_of_forall hB (e.summable_iff.mpr hsum) (fun n => hb (e n))

private lemma summable_prod_weighted (a b : Ann7) :
    Summable (fun p : ℤ × ℤ => ‖a.coeff p.1‖ * wAnn (-p.1) * (‖b.coeff p.2‖ * wAnn (-p.2))) := by
  let f : ℤ → ℝ := fun i => ‖a.coeff i‖ * wAnn (-i)
  let g : ℤ → ℝ := fun j => ‖b.coeff j‖ * wAnn (-j)
  have hf : Summable f := a.summable_weighted
  have hg : Summable g := b.summable_weighted
  change Summable (fun p : ℤ × ℤ => f p.1 * g p.2)
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))
    (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)))]
  refine ⟨fun i => hg.mul_left (f i), ?_⟩
  have hts : ∀ i : ℤ, (∑' j : ℤ, f i * g j) = f i * ∑' j : ℤ, g j := fun i => tsum_mul_left
  exact (hf.mul_right (∑' j : ℤ, g j)).congr fun i => (hts i).symm

def mul (a b : Ann7) : Ann7 :=
  ⟨fun n => ∑' k : ℤ, a.coeff k * b.coeff (n - k), by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 + p.2, p.1)
        invFun := fun p => (p.2, p.1 - p.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨n, k⟩ => by ext <;> simp }
    have hs_e : Summable (fun p : ℤ × ℤ => ‖a.coeff p.2‖ * wAnn (-p.2) * (‖b.coeff (p.1 - p.2)‖ * wAnn (-(p.1 - p.2)))) :=
      (e.symm.summable_iff.mpr (summable_prod_weighted a b)).congr fun ⟨n, k⟩ => by simp [e]
    have hsplit := (summable_prod_of_nonneg (fun _ : ℤ × ℤ => mul_nonneg (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))
      (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)))).mp hs_e
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun n => ?_) hsplit.2
    have hinner : Summable (fun k : ℤ => ‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k)))) := hsplit.1 n
    have hS_nn : 0 ≤ ∑' k : ℤ, ‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k))) :=
      tsum_nonneg fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))
    have hle_n : ‖∑' k : ℤ, a.coeff k * b.coeff (n - k)‖ ≤
        (∑' k : ℤ, ‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k)))) * wAnn n := by
      refine padic_norm_tsum_int_le (mul_nonneg hS_nn (wAnn_nonneg n)) (summable_coeff_mul a b n) fun k => ?_
      have hw : wAnn (-k) * wAnn (-(n - k)) * wAnn n = 1 := by
        rw [← wAnn_add, ← wAnn_add, show -k + -(n - k) + n = 0 by ring, wAnn_zero]
      have hterm : ‖a.coeff k * b.coeff (n - k)‖ =
          (‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k)))) * wAnn n := by
        rw [norm_mul, show (‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k)))) * wAnn n =
          (‖a.coeff k‖ * ‖b.coeff (n - k)‖) * (wAnn (-k) * wAnn (-(n - k)) * wAnn n) by ring, hw, mul_one]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right
        (hinner.le_tsum k fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))
          (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)))
        (wAnn_nonneg n)
    calc ‖∑' k : ℤ, a.coeff k * b.coeff (n - k)‖ * wAnn (-n)
        ≤ ((∑' k : ℤ, ‖a.coeff k‖ * wAnn (-k) * (‖b.coeff (n - k)‖ * wAnn (-(n - k)))) * wAnn n) * wAnn (-n) :=
          mul_le_mul_of_nonneg_right hle_n (wAnn_nonneg (-n))
      _ = _ := by rw [mul_assoc, ← wAnn_add, add_neg_cancel, wAnn_zero, mul_one]⟩

def ofQ7 (q : ℚ_[7]) : Ann7 :=
  ⟨fun n => if n = 0 then q else 0, by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [Finset.mem_singleton.not.mp hn]⟩

instance : Zero Ann7 := ⟨zero⟩
instance : One Ann7 := ⟨one⟩
instance : Add Ann7 := ⟨sum⟩
instance : Neg Ann7 := ⟨neg⟩
instance : Sub Ann7 := ⟨diff⟩
instance : Mul Ann7 := ⟨mul⟩
instance : NatCast Ann7 := ⟨fun n => ofQ7 n⟩
instance : IntCast Ann7 := ⟨fun z => ofQ7 z⟩

@[simp] lemma zero_coeff (n : ℤ) : (0 : Ann7).coeff n = 0 := rfl
@[simp] lemma one_coeff (n : ℤ) : (1 : Ann7).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] lemma sum_coeff (a b : Ann7) (n : ℤ) : (a + b).coeff n = a.coeff n + b.coeff n := rfl
@[simp] lemma neg_coeff (a : Ann7) (n : ℤ) : (-a).coeff n = -a.coeff n := rfl
@[simp] lemma sub_coeff (a b : Ann7) (n : ℤ) : (a - b).coeff n = a.coeff n - b.coeff n := by
  change a.coeff n + (-b.coeff n) = _; ring
@[simp] lemma mul_coeff (a b : Ann7) (n : ℤ) : (a * b).coeff n = ∑' k : ℤ, a.coeff k * b.coeff (n - k) := rfl
@[simp] lemma ofQ7_coeff (q : ℚ_[7]) (n : ℤ) : (ofQ7 q).coeff n = if n = 0 then q else 0 := rfl
@[simp] lemma natCast_coeff (m : ℕ) (n : ℤ) : (m : Ann7).coeff n = if n = 0 then (m : ℚ_[7]) else 0 := rfl
@[simp] lemma intCast_coeff (z : ℤ) (n : ℤ) : (z : Ann7).coeff n = if n = 0 then (z : ℚ_[7]) else 0 := rfl

private lemma mul_comm_ann (a b : Ann7) : a * b = b * a := by
  apply Ann7.ext; funext n
  simp only [mul_coeff]
  let e : ℤ ≃ ℤ := Equiv.subLeft n
  rw [← e.tsum_eq]
  congr 1; ext k; simp [e, mul_comm]

private lemma mul_assoc_ann (a b c : Ann7) : a * b * c = a * (b * c) := by
  apply Ann7.ext; funext n
  simp only [mul_coeff]
  let F : ℤ × ℤ → ℚ_[7] := fun p => a.coeff p.1 * b.coeff (p.2 - p.1) * c.coeff (n - p.2)
  have hF_sum : Summable F := by
    have hC : ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℤ, ‖c.coeff j‖ * wAnn (-j) ≤ M :=
      ⟨∑' j : ℤ, ‖c.coeff j‖ * wAnn (-j), tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)),
        fun j => c.summable_weighted.le_tsum j (fun _ _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _))⟩
    rcases hC with ⟨M, hM, hcM⟩
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1, p.1 + p.2), invFun := fun p => (p.1, p.2 - p.1),
        left_inv := fun ⟨x, y⟩ => by ext <;> simp, right_inv := fun ⟨x, y⟩ => by ext <;> simp }
    have hmaj : Summable (fun p : ℤ × ℤ => (‖a.coeff p.1‖ * wAnn (-p.1) * (‖b.coeff (p.2 - p.1)‖ * wAnn (-(p.2 - p.1)))) * (M * wAnn n)) :=
      ((e.symm.summable_iff.mpr (summable_prod_weighted a b)).congr fun ⟨x, y⟩ => by simp [e]).mul_right (M * wAnn n)
    refine Summable.of_norm_bounded hmaj fun p => ?_
    dsimp only [F]
    rw [norm_mul, norm_mul]
    have hw : wAnn (-p.1) * wAnn (-(p.2 - p.1)) * wAnn (-(n - p.2)) * wAnn n = 1 := by
      rw [← wAnn_add, ← wAnn_add, ← wAnn_add, show -p.1 + -(p.2 - p.1) + -(n - p.2) + n = 0 by ring, wAnn_zero]
    calc ‖a.coeff p.1‖ * ‖b.coeff (p.2 - p.1)‖ * ‖c.coeff (n - p.2)‖
        = (‖a.coeff p.1‖ * wAnn (-p.1) * (‖b.coeff (p.2 - p.1)‖ * wAnn (-(p.2 - p.1)))) *
          (‖c.coeff (n - p.2)‖ * wAnn (-(n - p.2))) * wAnn n := by
          rw [show (‖a.coeff p.1‖ * wAnn (-p.1) * (‖b.coeff (p.2 - p.1)‖ * wAnn (-(p.2 - p.1)))) *
            (‖c.coeff (n - p.2)‖ * wAnn (-(n - p.2))) * wAnn n =
            (‖a.coeff p.1‖ * ‖b.coeff (p.2 - p.1)‖ * ‖c.coeff (n - p.2)‖) *
            (wAnn (-p.1) * wAnn (-(p.2 - p.1)) * wAnn (-(n - p.2)) * wAnn n) by ring, hw, mul_one]
      _ ≤ (‖a.coeff p.1‖ * wAnn (-p.1) * (‖b.coeff (p.2 - p.1)‖ * wAnn (-(p.2 - p.1)))) * M * wAnn n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcM (n - p.2))
              (mul_nonneg (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (mul_nonneg (norm_nonneg _) (wAnn_nonneg _))))
            (wAnn_nonneg n)
      _ = _ := by ring
  have hL : (∑' j : ℤ, (∑' i : ℤ, a.coeff i * b.coeff (j - i)) * c.coeff (n - j)) = ∑' j : ℤ, ∑' i : ℤ, F (i, j) := by
    congr 1; funext j; rw [← tsum_mul_right]
  have hR : (∑' i : ℤ, a.coeff i * ∑' k : ℤ, b.coeff k * c.coeff (n - i - k)) = ∑' i : ℤ, ∑' j : ℤ, F (i, j) := by
    congr 1; funext i; rw [← tsum_mul_left]
    let e : ℤ ≃ ℤ := Equiv.subRight i
    rw [← e.tsum_eq]
    congr 1; funext j; simp [e, F, show n - i - (j - i) = n - j by ring, mul_assoc]
  rw [hL, hR]
  have hF_unc : Summable (Function.uncurry fun i j => F (i, j)) := hF_sum
  exact hF_unc.tsum_comm' (fun i => hF_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
    (fun j => hF_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1))

instance : CommRing Ann7 :=
  { zero_add := fun a => by apply Ann7.ext; funext n; simp, add_zero := fun a => by apply Ann7.ext; funext n; simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ann7.ext; funext n; simp [add_assoc],
    zsmul := zsmulRec, add_comm := fun a b => by apply Ann7.ext; funext n; simp [add_comm],
    natCast := Nat.cast, natCast_zero := by apply Ann7.ext; funext n; simp,
    natCast_succ := fun m => by apply Ann7.ext; funext n; simp; split_ifs <;> simp,
    intCast := Int.cast, intCast_ofNat := fun m => by apply Ann7.ext; funext n; simp,
    intCast_negSucc := fun m => by apply Ann7.ext; funext n; simp; split_ifs <;> simp,
    neg_add_cancel := fun a => by apply Ann7.ext; funext n; simp,
    left_distrib := fun a b c => by
      apply Ann7.ext; funext n; simp only [mul_coeff, sum_coeff]
      rw [← (summable_coeff_mul a b n).tsum_add (summable_coeff_mul a c n)]
      congr 1; ext k; ring
    right_distrib := fun a b c => by
      apply Ann7.ext; funext n; simp only [mul_coeff, sum_coeff]
      rw [← (summable_coeff_mul a c n).tsum_add (summable_coeff_mul b c n)]
      congr 1; ext k; ring
    zero_mul := fun a => by apply Ann7.ext; funext n; simp, mul_zero := fun a => by apply Ann7.ext; funext n; simp,
    mul_assoc := mul_assoc_ann,
    one_mul := fun a => by
      apply Ann7.ext; funext n; simp only [mul_coeff, one_coeff]
      rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual
    mul_one := fun a => by rw [mul_comm_ann]; apply Ann7.ext; funext n; simp only [mul_coeff, one_coeff]; rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual,
    mul_comm := mul_comm_ann,
    sub_eq_add_neg := fun a b => by apply Ann7.ext; funext n; simp [sub_eq_add_neg] }

theorem boundedBy_add {a b : Ann7} {A B : ℝ} (ha : a.BoundedBy A) (hb : b.BoundedBy B) :
    (a + b).BoundedBy (max A B) := fun n => by
  rw [sum_coeff]
  calc ‖a.coeff n + b.coeff n‖ * wAnn (-n)
      ≤ max ‖a.coeff n‖ ‖b.coeff n‖ * wAnn (-n) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (le_of_lt (wAnn_pos (-n)))
    _ = max (‖a.coeff n‖ * wAnn (-n)) (‖b.coeff n‖ * wAnn (-n)) := max_mul_of_nonneg _ _ (le_of_lt (wAnn_pos (-n)))
    _ ≤ max A B := max_le_max (ha n) (hb n)

theorem boundedBy_neg {a : Ann7} {A : ℝ} (ha : a.BoundedBy A) : (-a).BoundedBy A := fun n => by
  simpa [norm_neg] using ha n

theorem boundedBy_mul {a b : Ann7} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.BoundedBy A) (hb : b.BoundedBy B) : (a * b).BoundedBy (A * B) := fun n => by
  rw [mul_coeff]
  have hle : ‖∑' k : ℤ, a.coeff k * b.coeff (n - k)‖ ≤ A * B * wAnn n := by
    refine padic_norm_tsum_int_le (mul_nonneg (mul_nonneg hA hB) (wAnn_nonneg n)) (summable_coeff_mul a b n) fun k => ?_
    rw [norm_mul]
    have hw : wAnn (-k) * wAnn (-(n - k)) * wAnn n = 1 := by
      rw [← wAnn_add, ← wAnn_add, show -k + -(n - k) + n = 0 by ring, wAnn_zero]
    calc ‖a.coeff k‖ * ‖b.coeff (n - k)‖
        = (‖a.coeff k‖ * wAnn (-k)) * (‖b.coeff (n - k)‖ * wAnn (-(n - k))) * wAnn n := by
          rw [show (‖a.coeff k‖ * wAnn (-k)) * (‖b.coeff (n - k)‖ * wAnn (-(n - k))) * wAnn n =
            (‖a.coeff k‖ * ‖b.coeff (n - k)‖) * (wAnn (-k) * wAnn (-(n - k)) * wAnn n) by ring, hw, mul_one]
      _ ≤ A * B * wAnn n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (ha k) (hb (n - k)) (mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) hA) (wAnn_nonneg n)
  calc ‖∑' k : ℤ, a.coeff k * b.coeff (n - k)‖ * wAnn (-n)
      ≤ (A * B * wAnn n) * wAnn (-n) := mul_le_mul_of_nonneg_right hle (wAnn_nonneg (-n))
    _ = A * B := by rw [mul_assoc, ← wAnn_add, add_neg_cancel, wAnn_zero, mul_one]

theorem boundedBy_pow {a : Ann7} {A : ℝ} (hA : 0 ≤ A) (ha : a.BoundedBy A) (N : ℕ) :
    (a ^ N).BoundedBy (A ^ N) := by
  induction N with
  | zero =>
    intro n; rw [pow_zero, pow_zero, one_coeff]
    split_ifs with h
    · subst h; simp [wAnn_zero]
    · simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact boundedBy_mul (pow_nonneg hA k) hA ih ha

/-- Residue `res0 a = coeff (-1) a` (the `t^{-1}` coefficient in `Ann7`). -/
def res0 (a : Ann7) : ℚ_[7] := a.coeff (-1)

theorem res0_add (a b : Ann7) : res0 (a + b) = res0 a + res0 b := rfl
theorem res0_neg (a : Ann7) : res0 (-a) = -res0 a := rfl
theorem res0_sub (a b : Ann7) : res0 (a - b) = res0 a - res0 b := sub_coeff a b (-1)

theorem norm_res0_le {a : Ann7} {B : ℝ} (ha : a.BoundedBy B) :
    ‖res0 a‖ ≤ B / Real.sqrt 7 := by
  have h1 := ha (-1)
  rw [neg_neg, show wAnn 1 = Real.sqrt 7 by simp [wAnn]] at h1
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr h1

/-- Formal derivative `(derivAnn a)_n = (n + 1) * a_{n + 1}` on `Ann7`. -/
def derivAnn (a : Ann7) : Ann7 :=
  ⟨fun n => ((n + 1 : ℤ) : ℚ_[7]) * a.coeff (n + 1), by
    let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    have hs : Summable (fun n : ℤ => (‖a.coeff (n + 1)‖ * wAnn (-(n + 1))) * wAnn 1) :=
      (e.summable_iff.mpr a.summable_weighted).mul_right (wAnn 1)
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun n => ?_) hs
    rw [norm_mul]
    have hzn : ‖((n + 1 : ℤ) : ℚ_[7])‖ ≤ 1 := by
      have h : ((n + 1 : ℤ) : ℚ_[7]) = (((n + 1 : ℤ) : ℤ_[7]) : ℚ_[7]) := (PadicInt.coe_intCast _).symm
      rw [h, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
    have hw : wAnn (-n) = wAnn (-(n + 1)) * wAnn 1 := by rw [← wAnn_add]; congr 1; ring
    rw [hw]
    calc ‖((n + 1 : ℤ) : ℚ_[7])‖ * ‖a.coeff (n + 1)‖ * (wAnn (-(n + 1)) * wAnn 1)
        ≤ 1 * ‖a.coeff (n + 1)‖ * (wAnn (-(n + 1)) * wAnn 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzn (norm_nonneg _))
            (mul_nonneg (wAnn_nonneg _) (wAnn_nonneg _))
      _ = (‖a.coeff (n + 1)‖ * wAnn (-(n + 1))) * wAnn 1 := by ring⟩

theorem res0_derivAnn (a : Ann7) : res0 (derivAnn a) = 0 := by
  simp [res0, derivAnn]

theorem derivAnn_add (a b : Ann7) : derivAnn (a + b) = derivAnn a + derivAnn b := by
  apply Ann7.ext; funext n; simp [derivAnn, mul_add]

theorem derivAnn_sub (a b : Ann7) : derivAnn (a - b) = derivAnn a - derivAnn b := by
  apply Ann7.ext; funext n; simp [derivAnn, mul_sub]

theorem derivAnn_one : derivAnn 1 = 0 := by
  apply Ann7.ext; funext n; simp only [derivAnn, one_coeff, zero_coeff]
  split_ifs with h
  · have : n = -1 := by omega
    subst this; simp
  · simp

theorem derivAnn_ofQ7_mul (q : ℚ_[7]) (a : Ann7) : derivAnn (ofQ7 q * a) = ofQ7 q * derivAnn a := by
  apply Ann7.ext; funext n; simp only [derivAnn, mul_coeff, ofQ7_coeff]
  rw [tsum_eq_single (0 : ℤ), tsum_eq_single (0 : ℤ)] <;> simp +contextual [mul_left_comm]

theorem derivAnn_mul (a b : Ann7) : derivAnn (a * b) = derivAnn a * b + a * derivAnn b := by
  apply Ann7.ext; funext n
  simp only [derivAnn, mul_coeff, sum_coeff]
  have hs1 : Summable (fun k : ℤ => ((k : ℤ) : ℚ_[7]) * a.coeff k * b.coeff (n + 1 - k)) := by
    have hs := summable_coeff_mul (derivAnn a) b n
    let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
    refine (e.summable_iff.mpr hs).congr fun k => ?_
    simp [e, derivAnn, show n - (k - 1) = n + 1 - k by ring]
  have hs2 : Summable (fun k : ℤ => ((n + 1 - k : ℤ) : ℚ_[7]) * a.coeff k * b.coeff (n + 1 - k)) := by
    refine (summable_coeff_mul a (derivAnn b) n).congr fun k => ?_
    simp [derivAnn, show n - k + 1 = n + 1 - k by ring]; ring
  rw [← tsum_mul_left]
  have hsplit : (∑' k : ℤ, ((n + 1 : ℤ) : ℚ_[7]) * (a.coeff k * b.coeff (n + 1 - k))) =
      (∑' k : ℤ, ((k : ℤ) : ℚ_[7]) * a.coeff k * b.coeff (n + 1 - k)) +
      (∑' k : ℤ, ((n + 1 - k : ℤ) : ℚ_[7]) * a.coeff k * b.coeff (n + 1 - k)) := by
    rw [← hs1.tsum_add hs2]
    congr 1; ext k; push_cast; ring
  rw [hsplit]
  congr 1
  · let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    rw [← e.tsum_eq]
    congr 1; ext k; simp [e, show n + 1 - (k + 1) = n - k by ring]
  · congr 1; ext k; simp [show n - k + 1 = n + 1 - k by ring]; ring

theorem derivAnn_pow (a : Ann7) (k : ℕ) :
    derivAnn (a ^ k) = (k : Ann7) * a ^ (k - 1) * derivAnn a := by
  induction k with
  | zero => simp [derivAnn_one]
  | succ m ih =>
    rw [pow_succ, derivAnn_mul, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ]; ring

/-- Truncated logarithm polynomial `L_N(f) = ∑_{k=0}^{N-1} ((-1)^k / (k+1)) * (f - 1)^{k+1}` in `Ann7`. -/
def logTruncAnn (N : ℕ) (f : Ann7) : Ann7 :=
  ∑ k ∈ Finset.range N, ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (f - 1) ^ (k + 1)

theorem mul_derivAnn_logTruncAnn (N : ℕ) (f : Ann7) :
    f * derivAnn (logTruncAnn N f) = (1 - (-(f - 1)) ^ N) * derivAnn f := by
  have hsum_d : ∀ (s : Finset ℕ) (g : ℕ → Ann7), derivAnn (∑ k ∈ s, g k) = ∑ k ∈ s, derivAnn (g k) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp; apply Ann7.ext; funext n; simp [derivAnn]
    | insert a s ha ih => rw [Finset.sum_insert ha, derivAnn_add, ih, Finset.sum_insert ha]
  unfold logTruncAnn
  rw [hsum_d]
  have hterm : ∀ k : ℕ,
      derivAnn (ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (f - 1) ^ (k + 1)) =
      (-(f - 1)) ^ k * derivAnn f := fun k => by
    rw [derivAnn_ofQ7_mul, derivAnn_pow, Nat.add_sub_cancel, derivAnn_sub, derivAnn_one, sub_zero]
    have hk0 : ((k : ℚ_[7]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hc : ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * ((k + 1 : ℕ) : Ann7) =
        ofQ7 ((-1 : ℚ_[7]) ^ k) := by
      apply Ann7.ext; funext n; simp only [mul_coeff, ofQ7_coeff, natCast_coeff]
      rw [tsum_eq_single (0 : ℤ)]
      · split_ifs <;> simp_all
      · intro b hb; simp [hb]
    have hpow : ofQ7 ((-1 : ℚ_[7]) ^ k) * (f - 1) ^ k = (-(f - 1)) ^ k := by
      have h1 : ofQ7 (-1 : ℚ_[7]) = -1 := by apply Ann7.ext; funext n; simp; split_ifs <;> simp
      have hp : ∀ j, ofQ7 ((-1 : ℚ_[7]) ^ j) = (-1 : Ann7) ^ j := fun j => by
        induction j with
        | zero => apply Ann7.ext; funext n; simp
        | succ r ih =>
          rw [pow_succ, pow_succ, ← ih, ← h1]
          apply Ann7.ext; funext n; simp only [mul_coeff, ofQ7_coeff]
          rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual
      rw [hp k, ← mul_pow, neg_one_mul]
    calc ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (((k + 1 : ℕ) : Ann7) * (f - 1) ^ k * derivAnn f)
        = (ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * ((k + 1 : ℕ) : Ann7)) * (f - 1) ^ k * derivAnn f := by ring
      _ = (ofQ7 ((-1 : ℚ_[7]) ^ k) * (f - 1) ^ k) * derivAnn f := by rw [hc]
      _ = (-(f - 1)) ^ k * derivAnn f := by rw [hpow]
  simp_rw [hterm, ← Finset.sum_mul]
  have hgeom := geom_sum_mul (-(f - 1)) N
  have hf_rew : f = -((-(f - 1)) - 1) := by ring
  calc f * ((∑ k ∈ Finset.range N, (-(f - 1)) ^ k) * derivAnn f)
      = -((∑ k ∈ Finset.range N, (-(f - 1)) ^ k) * ((-(f - 1)) - 1)) * derivAnn f := by rw [hf_rew]; ring
    _ = -((-(f - 1)) ^ N - 1) * derivAnn f := by rw [hgeom]
    _ = (1 - (-(f - 1)) ^ N) * derivAnn f := by ring

/-- Embed a power series `f ∈ ℤ_[7][[T]]` into `Ann7`. -/
def ofPS (f : PowerSeries ℤ_[7]) : Ann7 :=
  ⟨fun n => if 0 ≤ n then ((PowerSeries.coeff n.toNat f : ℤ_[7]) : ℚ_[7]) else 0, by
    have hs : Summable (fun k : ℕ => ((Real.sqrt 7)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num))
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun k => ?_) hs
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, PadicInt.norm_coe, wAnn,
        zpow_neg, zpow_natCast, inv_pow]
      calc ‖PowerSeries.coeff k f‖ * ((Real.sqrt 7) ^ k)⁻¹ ≤ 1 * ((Real.sqrt 7) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ = ((Real.sqrt 7) ^ k)⁻¹ := one_mul _
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := Finset.mem_singleton.not.mp hk
      have hneg : ¬ (0 ≤ -(k : ℤ)) := by omega
      simp only [hneg, ↓reduceIte, norm_zero, zero_mul]⟩

/-- Antiderivative `F_η(t) = ∑_{k ≥ 1} (coeff (k-1) η / k) t^k` in `Ann7`. -/
def intAnnPS (η : PowerSeries ℤ_[7]) : Ann7 :=
  ⟨fun n => if 1 ≤ n then ((PowerSeries.coeff (n.toNat - 1) η : ℤ_[7]) : ℚ_[7]) / ((n.toNat : ℕ) : ℚ_[7]) else 0, by
    have hlt1 : (2 : ℝ) / Real.sqrt 7 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs : Summable (fun k : ℕ => ((2 : ℝ) / Real.sqrt 7) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hlt1
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun k => ?_) hs
      cases k with
      | zero => simp
      | succ r =>
        simp only [show (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) by omega, ↓reduceIte, Int.toNat_natCast,
          div_eq_mul_inv, norm_mul, PadicInt.norm_coe, wAnn, zpow_neg, zpow_natCast]
        have h2pow : ((r + 1 : ℕ) : ℝ) ≤ 2 ^ (r + 1) := by
          have : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
        calc ‖PowerSeries.coeff r η‖ * ‖(((r + 1 : ℕ) : ℚ_[7])⁻¹)‖ * ((Real.sqrt 7) ^ (r + 1))⁻¹
            ≤ 1 * ((r + 1 : ℕ) : ℝ) * ((Real.sqrt 7) ^ (r + 1))⁻¹ := by
              gcongr
              · exact PadicInt.norm_le_one _
              · exact padic_norm_natCast_inv_le (r + 1) (Nat.succ_pos r)
          _ ≤ 2 ^ (r + 1) * ((Real.sqrt 7) ^ (r + 1))⁻¹ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = ((2 : ℝ) / Real.sqrt 7) ^ (r + 1) := by rw [div_pow, div_eq_mul_inv]
    · refine summable_of_ne_finset_zero (s := ∅) fun k _ => ?_
      have hneg : ¬ ((1 : ℤ) ≤ -(k : ℤ)) := by omega
      simp [hneg]⟩

theorem derivAnn_intAnnPS (η : PowerSeries ℤ_[7]) : derivAnn (intAnnPS η) = ofPS η := by
  apply Ann7.ext; funext n
  simp only [derivAnn, intAnnPS, ofPS]
  by_cases hn : 0 ≤ n
  · have h1 : (1 : ℤ) ≤ n + 1 := by omega
    simp only [h1, hn, ↓reduceIte]
    have hnat : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
    have hsub : (n + 1).toNat - 1 = n.toNat := by omega
    have hne : (((n + 1).toNat : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub, show ((n + 1 : ℤ) : ℚ_[7]) = (((n + 1).toNat : ℕ) : ℚ_[7]) by rw [← Int.cast_natCast, hnat],
      mul_div_cancel₀ _ hne]
  · simp only [show ¬ ((1 : ℤ) ≤ n + 1) by omega, hn, ↓reduceIte, mul_zero]

/-- Polar Laurent series `(t - 7 m)⁻¹ = ∑_{k ≥ 0} (7 m)^k t^{-(k + 1)}` in `Ann7`. -/
def invSubSevenMul (m : ℤ_[7]) : Ann7 :=
  ⟨fun n => if n ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-n - 1).toNat) else 0, by
    have hlt1 : (Real.sqrt 7)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs : Summable (fun k : ℕ => (7 : ℝ) * ((Real.sqrt 7)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := ∅) fun k _ => ?_
      simp [show ¬ ((k : ℤ) ≤ -1) by omega]
    · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)) (fun k => ?_) hs
      cases k with
      | zero => simp
      | succ r =>
        simp only [show -((r + 1 : ℕ) : ℤ) ≤ -1 by omega, ↓reduceIte, neg_neg,
          show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega, Int.toNat_natCast, norm_pow, PadicInt.norm_coe]
        have h7m : ‖(7 : ℤ_[7]) * m‖ ≤ (7 : ℝ)⁻¹ :=
          (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 m))
        have hw : wAnn ((r + 1 : ℕ) : ℤ) = Real.sqrt 7 * (Real.sqrt 7) ^ r := by
          rw [wAnn, zpow_natCast, pow_succ']
        rw [hw]
        have h7s : (7 : ℝ)⁻¹ * Real.sqrt 7 = (Real.sqrt 7)⁻¹ := by
          have hs0 : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
        have h7mul : (7 : ℝ) * (Real.sqrt 7)⁻¹ = Real.sqrt 7 := by
          have hs0 : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
        calc ‖(7 : ℤ_[7]) * m‖ ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r)
            ≤ ((7 : ℝ)⁻¹) ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h7m r) (by positivity)
          _ = Real.sqrt 7 * ((7 : ℝ)⁻¹ * Real.sqrt 7) ^ r := by rw [mul_pow]; ring
          _ = Real.sqrt 7 * ((Real.sqrt 7)⁻¹) ^ r := by rw [h7s]
          _ = (7 : ℝ) * ((Real.sqrt 7)⁻¹) ^ (r + 1) := by rw [pow_succ', ← mul_assoc, h7mul]⟩

/-- Linear factor `t - 7 m` in `Ann7`. -/
def linSubSevenMul (m : ℤ_[7]) : Ann7 :=
  ⟨fun n => if n = 1 then 1 else if n = 0 then -((7 * m : ℤ_[7]) : ℚ_[7]) else 0, by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]⟩

theorem linSubSevenMul_mul_inv (m : ℤ_[7]) : linSubSevenMul m * invSubSevenMul m = 1 := by
  apply Ann7.ext; funext n
  simp only [mul_coeff, linSubSevenMul, invSubSevenMul, one_coeff]
  have hts : (∑' k : ℤ, (if k = 1 then (1 : ℚ_[7]) else if k = 0 then -((7 * m : ℤ_[7]) : ℚ_[7]) else 0) *
        (if n - k ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-(n - k) - 1).toNat) else 0)) =
      (if n - 1 ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-(n - 1) - 1).toNat) else 0) +
      (-((7 * m : ℤ_[7]) : ℚ_[7])) * (if n ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-n - 1).toNat) else 0) := by
    have hs := summable_coeff_mul (linSubSevenMul m) (invSubSevenMul m) n
    simp only [linSubSevenMul, invSubSevenMul] at hs
    rw [hs.tsum_eq_add_tsum_ite (0 : ℤ)]
    have h2 : (∑' k : ℤ, if k = 0 then (0 : ℚ_[7]) else
        (if k = 1 then (1 : ℚ_[7]) else if k = 0 then -((7 * m : ℤ_[7]) : ℚ_[7]) else 0) *
          (if n - k ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-(n - k) - 1).toNat) else 0)) =
        (if n - 1 ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-(n - 1) - 1).toNat) else 0) := by
      rw [tsum_eq_single (1 : ℤ)]
      · simp
      · intro b hb; split_ifs <;> simp_all
    rw [h2]; simp [add_comm]
  rw [hts]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n ≤ -1
    · have h1 : n - 1 ≤ -1 := by omega
      simp only [h1, hn1, hn0, ↓reduceIte]
      have hpow : (-(n - 1) - 1).toNat = (-n - 1).toNat + 1 := by omega
      rw [hpow, pow_succ']; ring
    · simp only [show ¬ (n - 1 ≤ -1) by omega, hn1, hn0, ↓reduceIte]; ring

theorem derivAnn_linSubSevenMul (m : ℤ_[7]) : derivAnn (linSubSevenMul m) = 1 := by
  apply Ann7.ext; funext n; simp only [derivAnn, linSubSevenMul, one_coeff]
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hn1 : n = -1
    · subst hn1; simp
    · simp only [show ¬ (n + 1 = 1) by omega, show ¬ (n + 1 = 0) by omega, hn, ↓reduceIte, mul_zero]

theorem ofPS_mul (f g : PowerSeries ℤ_[7]) : ofPS (f * g) = ofPS f * ofPS g := by
  apply Ann7.ext; funext n
  simp only [ofPS, mul_coeff]
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    have hfin : (∑' k : ℤ, (if 0 ≤ k then ((PowerSeries.coeff k.toNat f : ℤ_[7]) : ℚ_[7]) else 0) *
        (if 0 ≤ n - k then ((PowerSeries.coeff (n - k).toNat g : ℤ_[7]) : ℚ_[7]) else 0)) =
        ∑ k ∈ Finset.Icc (0 : ℤ) n, ((PowerSeries.coeff k.toNat f : ℤ_[7]) : ℚ_[7]) *
          ((PowerSeries.coeff (n - k).toNat g : ℤ_[7]) : ℚ_[7]) := by
      rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) n)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        simp only [h1, show 0 ≤ n - k by omega, ↓reduceIte]
      · intro k hk
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with h1 | h2
        · simp only [show ¬ (0 ≤ k) by omega, ↓reduceIte, zero_mul]
        · simp only [show ¬ (0 ≤ n - k) by omega, ↓reduceIte, mul_zero]
    rw [hfin, PowerSeries.coeff_mul,
      show (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.toNat, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) =
        ∑ k ∈ Finset.range (n.toNat + 1), PowerSeries.coeff k f * PowerSeries.coeff (n.toNat - k) g from
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n.toNat,
      PadicInt.coe_sum]
    refine Finset.sum_bij (fun k _ => (k : ℤ)) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hk; omega⟩) (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun k hk => ⟨k.toNat, Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega),
        Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1⟩) (fun k hk => ?_)
    have hsub : (n - (k : ℤ)).toNat = n.toNat - k := by
      have := Finset.mem_range.mp hk; omega
    simp [hsub, PadicInt.coe_mul]
  · simp only [hn, ↓reduceIte]
    have hz : ∀ k : ℤ, (if 0 ≤ k then ((PowerSeries.coeff k.toNat f : ℤ_[7]) : ℚ_[7]) else 0) *
        (if 0 ≤ n - k then ((PowerSeries.coeff (n - k).toNat g : ℤ_[7]) : ℚ_[7]) else 0) = 0 := fun k => by
      by_cases hk : 0 ≤ k
      · simp only [show ¬ (0 ≤ n - k) by omega, ↓reduceIte, mul_zero]
      · simp only [hk, ↓reduceIte, zero_mul]
    simp_rw [hz]; exact tsum_zero.symm

theorem ofPS_one : ofPS 1 = 1 := by
  apply Ann7.ext; funext n; simp only [ofPS, one_coeff]
  by_cases hn : n = 0
  · subst hn; simp [PowerSeries.coeff_one]
  · by_cases hpos : 0 ≤ n
    · simp only [hpos, hn, ↓reduceIte, PowerSeries.coeff_one, show ¬ (n.toNat = 0) by omega, PadicInt.coe_zero]
    · simp only [hpos, hn, ↓reduceIte]

theorem derivAnn_ofPS (f : PowerSeries ℤ_[7]) : derivAnn (ofPS f) = ofPS (derivPS f) := by
  apply Ann7.ext; funext n; simp only [derivAnn, ofPS, coeff_derivPS]
  by_cases hn : 0 ≤ n
  · simp only [show 0 ≤ n + 1 by omega, hn, ↓reduceIte]
    have h1 : (n + 1).toNat = n.toNat + 1 := by omega
    have h2 : ((n + 1 : ℤ) : ℚ_[7]) = ((n.toNat + 1 : ℕ) : ℚ_[7]) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [h1, h2, PadicInt.coe_mul, PadicInt.coe_natCast]
  · by_cases h1 : n = -1
    · subst h1; simp
    · simp only [show ¬ (0 ≤ n + 1) by omega, hn, ↓reduceIte, mul_zero]

theorem res0_ofPS_mul_intAnnPS (u η : PowerSeries ℤ_[7]) : res0 (ofPS u * intAnnPS η) = 0 := by
  simp only [res0, mul_coeff, ofPS, intAnnPS]
  have hz : ∀ k : ℤ, (if 0 ≤ k then ((PowerSeries.coeff k.toNat u : ℤ_[7]) : ℚ_[7]) else 0) *
      (if 1 ≤ -1 - k then ((PowerSeries.coeff ((-1 - k).toNat - 1) η : ℤ_[7]) : ℚ_[7]) / (((-1 - k).toNat : ℕ) : ℚ_[7]) else 0) = 0 := fun k => by
    by_cases hk : 0 ≤ k
    · simp [show ¬ (1 ≤ -1 - k) by omega]
    · simp [hk]
  simp_rw [hz]; exact tsum_zero

/-- Exact Cauchy integral evaluation in `Ann7`: `res0 ((t - 7 m)⁻¹ * ∫ η) = intPS η m`! -/
theorem res0_invSubSevenMul_mul_intAnnPS (m : ℤ_[7]) (η : PowerSeries ℤ_[7]) :
    res0 (invSubSevenMul m * intAnnPS η) = (intPS η m : ℚ_[7]) := by
  simp only [res0, mul_coeff, invSubSevenMul, intAnnPS]
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] := { toFun := fun x => (x : ℚ_[7]), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by
      simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PadicInt.coe_sub]
  have hs := ((summable_intPS_term η m).hasSum).map hcoe_hom hcoe_cont
  change _ = hcoe_hom (∑' k, intPSCoeff η k * m ^ k)
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have h0 : (hcoe_hom ∘ fun k => intPSCoeff η k * m ^ k) 0 = 0 := by simp [intPSCoeff]
  rw [h0, zero_add]
  have hts : (∑' z : ℤ, (if z ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-z - 1).toNat) else 0) *
      (if 1 ≤ -1 - z then ((PowerSeries.coeff ((-1 - z).toNat - 1) η : ℤ_[7]) : ℚ_[7]) / (((-1 - z).toNat : ℕ) : ℚ_[7]) else 0)) =
      ∑' k : ℕ, ((7 * m : ℤ_[7]) : ℚ_[7]) ^ (k + 1) * ((PowerSeries.coeff k η : ℤ_[7]) : ℚ_[7]) / ((k + 1 : ℕ) : ℚ_[7]) := by
    let f : ℤ → ℚ_[7] := fun z =>
      (if z ≤ -1 then ((7 * m : ℤ_[7]) : ℚ_[7]) ^ ((-z - 1).toNat) else 0) *
      (if 1 ≤ -1 - z then ((PowerSeries.coeff ((-1 - z).toNat - 1) η : ℤ_[7]) : ℚ_[7]) / (((-1 - z).toNat : ℕ) : ℚ_[7]) else 0)
    have hsupp : ∀ z : ℤ, ¬ (z ≤ -2) → f z = 0 := fun z hz => by
      dsimp only [f]; simp [show ¬ (1 ≤ -1 - z) by omega]
    have hinj : Function.Injective (fun k : ℕ => -((k + 2 : ℕ) : ℤ)) := fun a b h => by
      dsimp only at h; omega
    have hts' : ∑' z : ℤ, f z = ∑' k : ℕ, f (-((k + 2 : ℕ) : ℤ)) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun k => -((k.1 + 2 : ℕ) : ℤ))
        (fun a b h => Subtype.ext (hinj h)) ?_ (fun _ => rfl)
      intro z hz
      have hle2 : z ≤ -2 := by by_contra hc; exact hz (hsupp z hc)
      refine ⟨⟨(-z - 2).toNat, ?_⟩, by dsimp only; omega⟩
      simp only [Function.mem_support, ne_eq] at hz ⊢
      rwa [show -(((-z - 2).toNat + 2 : ℕ) : ℤ) = z by omega]
    rw [hts']
    congr 1; funext k
    dsimp only [f]
    have h1 : -((k + 2 : ℕ) : ℤ) ≤ -1 := by omega
    have h2 : (1 : ℤ) ≤ -1 - -((k + 2 : ℕ) : ℤ) := by omega
    simp only [h1, h2, ↓reduceIte]
    have he1 : (- -((k + 2 : ℕ) : ℤ) - 1).toNat = k + 1 := by omega
    have he2 : (-1 - -((k + 2 : ℕ) : ℤ)).toNat = k + 1 := by omega
    rw [he1, he2, Nat.add_sub_cancel]; ring
  rw [hts]
  congr 1; funext k
  simp only [hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, intPSCoeff,
    PadicInt.coe_mul, PadicInt.coe_pow, coe_scaleDiv7Pow, padicInt_coe_ofNat 7, mul_pow]
  ring

/-- **Annulus Log Residue Theorem (`r = 7^{-1/2}`)**:
  For `f = ((t - 7 m₁) / (t - 7 m₀)) * u` with `u ∈ ℤ_[7][[T]]`, `u(0) ≡ 1 (mod 7)`,
  the residue of `L_N(f) * η` in `Ann7` converges to `-(intPS η m₁ - intPS η m₀)` as `N → ∞`! -/
theorem annulus_log_residue_eq_neg_intEta (m₁ m₀ : ℤ_[7]) (u η : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) = 1) :
    let f : Ann7 := linSubSevenMul m₁ * invSubSevenMul m₀ * ofPS u
    Tendsto (fun N : ℕ => res0 (logTruncAnn N f * ofPS η))
      atTop (nhds (-((intPS η m₁ - intPS η m₀ : ℤ_[7]) : ℚ_[7]))) := by
  intro f
  have hu_unit : IsUnit u :=
    PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (by rw [hu]; decide))
  let invU : PowerSeries ℤ_[7] := hu_unit.unit⁻¹.1
  let invF : Ann7 := linSubSevenMul m₀ * invSubSevenMul m₁ * ofPS invU
  have hf_inv : f * invF = 1 := by
    have hu1 : ofPS u * ofPS invU = 1 := by rw [← ofPS_mul, hu_unit.mul_val_inv, ofPS_one]
    calc f * invF
        = (linSubSevenMul m₁ * invSubSevenMul m₁) * (linSubSevenMul m₀ * invSubSevenMul m₀) * (ofPS u * ofPS invU) := by
          dsimp only [f, invF]; ring
      _ = 1 := by rw [linSubSevenMul_mul_inv, linSubSevenMul_mul_inv, hu1, mul_one, mul_one]
  -- Compute `derivAnn f * invF = invSubSevenMul m₁ - invSubSevenMul m₀ + ofPS (derivPS u * invU)`!
  have hdlog : derivAnn f * invF = invSubSevenMul m₁ - invSubSevenMul m₀ + ofPS (derivPS u * invU) := by
    have hinv_d : derivAnn (invSubSevenMul m₀) = -(invSubSevenMul m₀ * invSubSevenMul m₀) := by
      have h0 := congrArg derivAnn (linSubSevenMul_mul_inv m₀)
      rw [derivAnn_mul, derivAnn_linSubSevenMul, one_mul, derivAnn_one] at h0
      have h1 := congrArg (fun x => x * invSubSevenMul m₀) h0
      have h2 := linSubSevenMul_mul_inv m₀
      linear_combination h1 - derivAnn (invSubSevenMul m₀) * h2
    have hdu : derivAnn f =
        invSubSevenMul m₀ * ofPS u - linSubSevenMul m₁ * (invSubSevenMul m₀ * invSubSevenMul m₀) * ofPS u +
        linSubSevenMul m₁ * invSubSevenMul m₀ * ofPS (derivPS u) := by
      dsimp only [f]
      rw [derivAnn_mul, derivAnn_mul, derivAnn_linSubSevenMul, one_mul, hinv_d, derivAnn_ofPS]
      ring
    have hu1 : ofPS u * ofPS invU = 1 := by rw [← ofPS_mul, hu_unit.mul_val_inv, ofPS_one]
    have h1 := linSubSevenMul_mul_inv m₁
    have h0 := linSubSevenMul_mul_inv m₀
    rw [hdu, ofPS_mul]
    dsimp only [invF]
    calc (invSubSevenMul m₀ * ofPS u - linSubSevenMul m₁ * (invSubSevenMul m₀ * invSubSevenMul m₀) * ofPS u +
            linSubSevenMul m₁ * invSubSevenMul m₀ * ofPS (derivPS u)) * (linSubSevenMul m₀ * invSubSevenMul m₁ * ofPS invU)
        = (linSubSevenMul m₀ * invSubSevenMul m₀) * (ofPS u * ofPS invU) * invSubSevenMul m₁ -
          (linSubSevenMul m₁ * invSubSevenMul m₁) * (linSubSevenMul m₀ * invSubSevenMul m₀) * (ofPS u * ofPS invU) * invSubSevenMul m₀ +
          (linSubSevenMul m₁ * invSubSevenMul m₁) * (linSubSevenMul m₀ * invSubSevenMul m₀) * (ofPS (derivPS u) * ofPS invU) := by ring
      _ = invSubSevenMul m₁ - invSubSevenMul m₀ + ofPS (derivPS u) * ofPS invU := by
          rw [h1, h0, hu1]; ring
  -- Bound `f - 1` by `(Real.sqrt 7)⁻¹` in `Ann7`!
  have hδ_b : (linSubSevenMul m₁ * invSubSevenMul m₀ - 1).BoundedBy (Real.sqrt 7)⁻¹ := by
    have hrew : linSubSevenMul m₁ * invSubSevenMul m₀ - 1 =
        ofQ7 ((7 * (m₀ - m₁) : ℤ_[7]) : ℚ_[7]) * invSubSevenMul m₀ := by
      have hlin : linSubSevenMul m₁ - linSubSevenMul m₀ = ofQ7 ((7 * (m₀ - m₁) : ℤ_[7]) : ℚ_[7]) := by
        apply Ann7.ext; funext n; simp only [sub_coeff, linSubSevenMul, ofQ7_coeff]
        by_cases h1 : n = 1
        · subst h1; simp
        · by_cases h0 : n = 0
          · subst h0; simp [PadicInt.coe_mul, PadicInt.coe_sub, padicInt_coe_ofNat 7]; ring
          · simp [h1, h0]
      calc linSubSevenMul m₁ * invSubSevenMul m₀ - 1
          = (linSubSevenMul m₁ - linSubSevenMul m₀) * invSubSevenMul m₀ := by
            rw [sub_mul, linSubSevenMul_mul_inv]
        _ = _ := by rw [hlin]
    rw [hrew]
    intro n
    simp only [mul_coeff, ofQ7_coeff]
    rw [tsum_eq_single (0 : ℤ)]
    · simp only [↓reduceIte, sub_zero, invSubSevenMul]
      split_ifs with hn
      · rw [norm_mul, PadicInt.norm_coe, norm_pow, PadicInt.norm_coe]
        have h7d : ‖(7 : ℤ_[7]) * (m₀ - m₁)‖ ≤ (7 : ℝ)⁻¹ :=
          (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 _))
        have h7m : ‖(7 : ℤ_[7]) * m₀‖ ≤ (7 : ℝ)⁻¹ :=
          (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 m₀))
        let r : ℕ := (-n - 1).toNat
        have hw : wAnn (-n) = Real.sqrt 7 * (Real.sqrt 7) ^ r := by
          have hn' : -n = ((r + 1 : ℕ) : ℤ) := by omega
          rw [hn', wAnn, zpow_natCast, pow_succ']
        rw [hw]
        have h7s : (7 : ℝ)⁻¹ * Real.sqrt 7 = (Real.sqrt 7)⁻¹ := by
          have hs0 : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
        have hpow1 : ((Real.sqrt 7)⁻¹) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by
          rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num))
        calc ‖(7 : ℤ_[7]) * (m₀ - m₁)‖ * ‖(7 : ℤ_[7]) * m₀‖ ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r)
            ≤ (7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r) := by
              gcongr
          _ = ((7 : ℝ)⁻¹ * Real.sqrt 7) * ((7 : ℝ)⁻¹ * Real.sqrt 7) ^ r := by rw [mul_pow]; ring
          _ = (Real.sqrt 7)⁻¹ * ((Real.sqrt 7)⁻¹) ^ r := by rw [h7s]
          _ ≤ (Real.sqrt 7)⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow1 (by positivity)
          _ = (Real.sqrt 7)⁻¹ := mul_one _
      · simp
    · intro k hk; simp [hk]
  have hε_b : (ofPS u - 1).BoundedBy (Real.sqrt 7)⁻¹ := fun n => by
    simp only [sub_coeff, ofPS, one_coeff]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        neg_zero, wAnn_zero, mul_one, ← PadicInt.coe_one, ← PadicInt.coe_sub, PadicInt.norm_coe]
      have hd7 : (7 : ℤ_[7]) ∣ (PowerSeries.constantCoeff u - 1) :=
        (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hu, map_one, sub_self])
      have hle7 : ‖PowerSeries.constantCoeff u - 1‖ ≤ (7 : ℝ)⁻¹ :=
        (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr hd7)
      have h7s : (7 : ℝ)⁻¹ ≤ (Real.sqrt 7)⁻¹ := by
        rw [inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact hle7.trans h7s
    · by_cases hpos : 0 ≤ n
      · simp only [hpos, hn0, ↓reduceIte, sub_zero, PadicInt.norm_coe]
        have hge1 : 1 ≤ n.toNat := by omega
        have hw : wAnn (-n) = ((Real.sqrt 7)⁻¹) ^ n.toNat := by
          have hn' : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
          rw [hn', wAnn, zpow_neg, zpow_natCast, ← inv_pow, Int.toNat_natCast]
        rw [hw]
        have hpow : ((Real.sqrt 7)⁻¹) ^ n.toNat ≤ (Real.sqrt 7)⁻¹ := by
          calc ((Real.sqrt 7)⁻¹) ^ n.toNat ≤ ((Real.sqrt 7)⁻¹) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (by rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)) hge1
            _ = (Real.sqrt 7)⁻¹ := pow_one _
        calc ‖PowerSeries.coeff n.toNat u‖ * ((Real.sqrt 7)⁻¹) ^ n.toNat
            ≤ 1 * (Real.sqrt 7)⁻¹ := mul_le_mul (PadicInt.norm_le_one _) hpow (by positivity) (by norm_num)
          _ = (Real.sqrt 7)⁻¹ := one_mul _
      · simp only [hpos, hn0, ↓reduceIte, sub_zero, norm_zero, zero_mul]; positivity
  have hf1_b : (-(f - 1)).BoundedBy (Real.sqrt 7)⁻¹ := by
    have hsplit : f - 1 = (linSubSevenMul m₁ * invSubSevenMul m₀ - 1) + (ofPS u - 1) +
        (linSubSevenMul m₁ * invSubSevenMul m₀ - 1) * (ofPS u - 1) := by dsimp only [f]; ring
    apply boundedBy_neg
    rw [hsplit]
    have hprod := boundedBy_mul (by positivity) (by positivity) hδ_b hε_b
    have hsq_le : (Real.sqrt 7)⁻¹ * (Real.sqrt 7)⁻¹ ≤ (Real.sqrt 7)⁻¹ := by
      have h1 : (Real.sqrt 7)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)
      calc (Real.sqrt 7)⁻¹ * (Real.sqrt 7)⁻¹ ≤ (Real.sqrt 7)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt 7)⁻¹ := mul_one _
    have h12 := boundedBy_add hδ_b hε_b
    rw [max_self] at h12
    have h123 := boundedBy_add h12 (fun n => (hprod n).trans hsq_le)
    rwa [max_self] at h123
  -- Integration by parts on `L_N(f) * ofPS η`!
  let F : Ann7 := intAnnPS η
  have hIBP : ∀ N : ℕ,
      res0 (logTruncAnn N f * ofPS η) =
      -((intPS η m₁ - intPS η m₀ : ℤ_[7]) : ℚ_[7]) +
      res0 ((-(f - 1)) ^ N * ((derivAnn f * invF) * F)) := fun N => by
    have h0 : res0 (derivAnn (logTruncAnn N f * F)) = 0 := res0_derivAnn _
    rw [derivAnn_mul, res0_add, derivAnn_intAnnPS] at h0
    have hdL : derivAnn (logTruncAnn N f) = (1 - (-(f - 1)) ^ N) * (derivAnn f * invF) := by
      have hm := mul_derivAnn_logTruncAnn N f
      calc derivAnn (logTruncAnn N f) = (f * invF) * derivAnn (logTruncAnn N f) := by rw [hf_inv, one_mul]
        _ = invF * (f * derivAnn (logTruncAnn N f)) := by ring
        _ = invF * ((1 - (-(f - 1)) ^ N) * derivAnn f) := by rw [hm]
        _ = _ := by ring
    have hmain : res0 ((derivAnn f * invF) * F) = ((intPS η m₁ - intPS η m₀ : ℤ_[7]) : ℚ_[7]) := by
      rw [hdlog, add_mul, sub_mul, res0_add, res0_sub,
        res0_invSubSevenMul_mul_intAnnPS m₁ η, res0_invSubSevenMul_mul_intAnnPS m₀ η,
        res0_ofPS_mul_intAnnPS, add_zero, PadicInt.coe_sub]
    have hres_d : res0 (derivAnn (logTruncAnn N f) * F) =
        ((intPS η m₁ - intPS η m₀ : ℤ_[7]) : ℚ_[7]) - res0 ((-(f - 1)) ^ N * ((derivAnn f * invF) * F)) := by
      rw [hdL, sub_mul, one_mul, sub_mul, res0_sub, hmain, mul_assoc]
    linear_combination h0 - hres_d
  -- Bound `(derivAnn f * invF) * F` by some constant `C ≥ 0`!
  let G : Ann7 := (derivAnn f * invF) * F
  have hG_b : ∃ C : ℝ, 0 ≤ C ∧ G.BoundedBy C :=
    ⟨∑' n : ℤ, ‖G.coeff n‖ * wAnn (-n), tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)),
      fun n => G.summable_weighted.le_tsum n (fun _ _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _))⟩
  rcases hG_b with ⟨C, hC, hGb⟩
  have hrem0 : Tendsto (fun N : ℕ => res0 ((-(f - 1)) ^ N * G)) atTop (nhds 0) := by
    have hlt1 : (Real.sqrt 7)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have ht0 : Tendsto (fun N : ℕ => (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N) atTop (nhds 0) := by
      simpa using ((summable_geometric_of_lt_one (by positivity) hlt1).tendsto_atTop_zero.const_mul (C / Real.sqrt 7))
    rw [Metric.tendsto_atTop] at ht0 ⊢
    intro ε hε
    rcases ht0 ε hε with ⟨M, hM⟩
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hbn := boundedBy_mul (by positivity) hC (boundedBy_pow (by positivity) hf1_b N) hGb
    have hle : ‖res0 ((-(f - 1)) ^ N * G)‖ ≤ (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N := by
      have h1 := norm_res0_le hbn
      calc ‖res0 ((-(f - 1)) ^ N * G)‖ ≤ ((Real.sqrt 7)⁻¹) ^ N * C / Real.sqrt 7 := h1
        _ = (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N := by ring
    have hlt : (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N < ε := by
      have h1 := hM N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htot := hrem0.const_add (-((intPS η m₁ - intPS η m₀ : ℤ_[7]) : ℚ_[7]))
  rw [add_zero] at htot
  exact htot.congr (fun N => (hIBP N).symm)

end

end Ann7

/-! ### 5c. Infinity Log Residue Theorem `inf_log_residue_eq_cupInf2Z7` (via `DeRhamBasis.eta_res_zero`) -/

noncomputable def Ser5Z7.ofAInf (a : AInfZ7) : Ser5Z7 := ⟨a, 0, 0, 0, 0⟩
noncomputable def Ser5Z7.ofZ7 (c : ℤ_[7]) : Ser5Z7 := Ser5Z7.ofAInf (AInfZ7.ofZ7 c)
noncomputable def Ser5Q7.ofAInf (a : AInfQ7) : Ser5Q7 := ⟨a, 0, 0, 0, 0⟩
noncomputable def Ser5Q7.ofQ7 (q : ℚ_[7]) : Ser5Q7 := Ser5Q7.ofAInf (AInfQ7.ofQ7 q)

/-- Formal `s`-derivative `Ser5Z7 → Ser2Z7` (`⟨a.s1, 2 * a.s2⟩`). -/
noncomputable def derivSer5Z7 (a : Ser5Z7) : Ser2Z7 :=
  ⟨a.s1, AInfZ7.scale 2 a.s2⟩

/-- Formal `s`-derivative `Ser5Q7 → Ser2Q7` (`⟨a.s1, 2 * a.s2⟩`). -/
noncomputable def derivSer5Q7 (a : Ser5Q7) : Ser2Q7 :=
  ⟨a.s1, AInfQ7.scale 2 a.s2⟩

/-- Residue trace at infinity `L_1 = 0` of `G * η_j` (`s^{-1}` coefficient = `s2` of `G * etaSerQ7 j`). -/
noncomputable def resInfM3 (G : Ser5Q7) (j : Fin 3) : ℚ_[7] :=
  (G * ofSer5Q7 (etaSer j)).s2.trace

/-- Truncated log polynomial `L_N(F) = ∑_{k=0}^{N-1} ((-1)^k / (k+1)) * (F - 1)^{k+1}` in `Ser5Q7`. -/
noncomputable def logTruncSer5Q7 (N : ℕ) (F : Ser5Q7) : Ser5Q7 :=
  ∑ k ∈ Finset.range N, Ser5Q7.ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (F - 1) ^ (k + 1)

theorem derivSer5Q7_add (a b : Ser5Q7) : derivSer5Q7 (a + b) = derivSer5Q7 a + derivSer5Q7 b := by
  apply Ser2Q7.ext
  · rfl
  · apply AInfQ7.ext <;> simp [derivSer5Q7, AInfQ7.scale] <;> ring

theorem derivSer5Q7_sub (a b : Ser5Q7) : derivSer5Q7 (a - b) = derivSer5Q7 a - derivSer5Q7 b := by
  apply Ser2Q7.ext
  · rfl
  · apply AInfQ7.ext <;> simp [derivSer5Q7, AInfQ7.scale] <;> ring

theorem derivSer5Q7_one : derivSer5Q7 1 = 0 := by
  apply Ser2Q7.ext
  · rfl
  · apply AInfQ7.ext <;> simp [derivSer5Q7, AInfQ7.scale]

theorem derivSer5Q7_mul (a b : Ser5Q7) :
    derivSer5Q7 (a * b) = derivSer5Q7 a * ⟨b.s0, b.s1⟩ + ⟨a.s0, a.s1⟩ * derivSer5Q7 b := by
  have hsc : ∀ (q : ℚ_[7]) (x : AInfQ7), AInfQ7.scale q x = AInfQ7.ofQ7 q * x := fun _ _ => by
    apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  have h2 : AInfQ7.ofQ7 (2 : ℚ_[7]) = 1 + 1 := by apply AInfQ7.ext <;> simp [AInfQ7.ofQ7]; norm_num
  apply Ser2Q7.ext
  · simp [derivSer5Q7]; ring
  · simp only [derivSer5Q7, Ser5Q7.mul_s2, Ser2Q7.sum_s1, Ser2Q7.mul_s1, hsc, h2]; ring

theorem derivSer5Q7_pow (a : Ser5Q7) (k : ℕ) :
    derivSer5Q7 (a ^ k) = Ser2Q7.ofQ7 (k : ℚ_[7]) * ⟨a.s0, a.s1⟩ ^ (k - 1) * derivSer5Q7 a := by
  have hto : ∀ x y : Ser5Q7, (⟨(x * y).s0, (x * y).s1⟩ : Ser2Q7) = ⟨x.s0, x.s1⟩ * ⟨y.s0, y.s1⟩ := fun _ _ => rfl
  have hto_pow : ∀ (x : Ser5Q7) (j : ℕ), (⟨(x ^ j).s0, (x ^ j).s1⟩ : Ser2Q7) = ⟨x.s0, x.s1⟩ ^ j := fun x j => by
    induction j with
    | zero => rfl
    | succ r ih => rw [pow_succ, pow_succ, hto, ih]
  have hof_nat : ∀ m : ℕ, Ser2Q7.ofQ7 (m : ℚ_[7]) = (m : Ser2Q7) := fun m => by
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;> simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7]
  rw [hof_nat]
  induction k with
  | zero => simp [derivSer5Q7_one]
  | succ m ih =>
    rw [pow_succ, derivSer5Q7_mul, ih, hto_pow]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ]; ring

/-- Exact identity `resInfM3 G j = cupInf2Q7 (derivSer5Q7 G) j` (powered by `DeRhamBasis.eta_res_zero`!). -/
theorem resInfM3_eq_cupInf2Q7_deriv (G : Ser5Q7) (j : Fin 3) :
    resInfM3 G j = cupInf2Q7 (derivSer5Q7 G) j := by
  have he2 : (etaSer j).s2 = 0 := by
    have h := eta_res_zero j
    simpa [resAtInf, Fin.sum_univ_five, Ser5.coeff] using h
  have he2q : (ofSer5Q7 (etaSer j)).s2 = 0 := by
    simp [ofSer5Q7, he2]
  have hhalf2 : AInfQ7.scale (1 / 2) (AInfQ7.scale 2 G.s2 * ofAInfQ7 (etaSer j).s0) =
      G.s2 * ofAInfQ7 (etaSer j).s0 := by
    apply AInfQ7.ext <;>
      simp [AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
  unfold resInfM3 cupInf2Q7 derivSer5Q7
  rw [Ser5Q7.mul_s2, he2q, mul_zero, zero_add, hhalf2]
  rfl

/-- **Infinity Log Residue Limit Theorem**:
  For `F : Ser5Z7` with `F = 1 + 7 * U` (`F ≡ 1 mod 7` at `L_1 = 0`), the infinity residue
  `resInfM3 (logTruncSer5Q7 N F.coeQ7) j` converges to `cupInf2Z7 (derivSer5Z7 F * (F.toSer2)⁻¹) j`! -/
theorem inf_log_residue_eq_cupInf2Z7 (F U : Ser5Z7) (hFU : F = 1 + Ser5Z7.ofZ7 7 * U) (j : Fin 3) :
    let hF0 : toAInfF7 F.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ := by
      have h1 : toAInfF7 F.s0 = ⟨1, 0, 0, 0⟩ := by
        rw [hFU]
        have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by rw [toZMod_eq_zero_iff_dvd_seven]
        have h0 : toAInfF7 (Ser5Z7.ofZ7 7 * U).s0 = ⟨0, 0, 0, 0⟩ := by
          rw [Ser5Z7.mul_s0, toAInfF7_mul]
          simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, h7, AInfF7.mul]
        have hadd : ∀ a b : AInfZ7, toAInfF7 (a + b) =
            ⟨(toAInfF7 a).c0 + (toAInfF7 b).c0, (toAInfF7 a).c1 + (toAInfF7 b).c1,
             (toAInfF7 a).c2 + (toAInfF7 b).c2, (toAInfF7 a).c3 + (toAInfF7 b).c3⟩ := fun _ _ => by simp [toAInfF7]
        rw [Ser5Z7.sum_s0, hadd, h0]
        simp [toAInfF7]
      change toAInfF7 F.s0 ≠ ⟨0, 0, 0, 0⟩
      rw [h1]; decide
    let dlogInf : Ser2Z7 := derivSer5Z7 F * Ser2Z7.inv F.toSer2 hF0
    Tendsto (fun N : ℕ => resInfM3 (logTruncSer5Q7 N F.coeQ7) j)
      atTop (nhds ((cupInf2Z7 dlogInf j : ℤ_[7]) : ℚ_[7])) := by
  intro hF0 dlogInf
  have hF_geom : ∀ N : ℕ,
      ⟨F.coeQ7.s0, F.coeQ7.s1⟩ * derivSer5Q7 (logTruncSer5Q7 N F.coeQ7) =
        (1 - (-(⟨F.coeQ7.s0, F.coeQ7.s1⟩ - 1)) ^ N) * derivSer5Q7 F.coeQ7 := by
    intro N
    have hsum_d : ∀ (s : Finset ℕ) (g : ℕ → Ser5Q7),
        derivSer5Q7 (∑ k ∈ s, g k) = ∑ k ∈ s, derivSer5Q7 (g k) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp; apply Ser2Q7.ext <;> apply AInfQ7.ext <;> simp [derivSer5Q7, AInfQ7.scale]
      | insert a s ha ih => rw [Finset.sum_insert ha, derivSer5Q7_add, ih, Finset.sum_insert ha]
    unfold logTruncSer5Q7
    rw [hsum_d]
    have hterm : ∀ k : ℕ,
        derivSer5Q7 (Ser5Q7.ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (F.coeQ7 - 1) ^ (k + 1)) =
        (-(⟨F.coeQ7.s0, F.coeQ7.s1⟩ - 1)) ^ k * derivSer5Q7 F.coeQ7 := fun k => by
      have hsc_d : ∀ (q : ℚ_[7]) (x : Ser5Q7), derivSer5Q7 (Ser5Q7.ofQ7 q * x) = Ser2Q7.ofQ7 q * derivSer5Q7 x := fun q x => by
        rw [derivSer5Q7_mul]
        have hq0 : derivSer5Q7 (Ser5Q7.ofQ7 q) = 0 := by
          apply Ser2Q7.ext <;> apply AInfQ7.ext <;> simp [derivSer5Q7, Ser5Q7.ofQ7, Ser5Q7.ofAInf, AInfQ7.scale]
        rw [hq0, zero_mul, zero_add]; rfl
      rw [hsc_d, derivSer5Q7_pow, Nat.add_sub_cancel, derivSer5Q7_sub, derivSer5Q7_one, sub_zero]
      have hk0 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hof_mul : ∀ a b : ℚ_[7], Ser2Q7.ofQ7 a * Ser2Q7.ofQ7 b = Ser2Q7.ofQ7 (a * b) := fun a b => by
        apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
          simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
      have hof_pow : ∀ (a : ℚ_[7]) (r : ℕ), Ser2Q7.ofQ7 (a ^ r) = Ser2Q7.ofQ7 a ^ r := fun a r => by
        induction r with
        | zero => apply Ser2Q7.ext <;> apply AInfQ7.ext <;> simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7]
        | succ m ih => rw [pow_succ, pow_succ, ← ih, hof_mul]
      have hc : Ser2Q7.ofQ7 ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * Ser2Q7.ofQ7 ((k + 1 : ℕ) : ℚ_[7]) =
          (-1 : Ser2Q7) ^ k := by
        rw [hof_mul, mul_assoc, inv_mul_cancel₀ hk0, mul_one, hof_pow]
        congr 1
      have hsub2 : (⟨(F.coeQ7 - 1).s0, (F.coeQ7 - 1).s1⟩ : Ser2Q7) = ⟨F.coeQ7.s0, F.coeQ7.s1⟩ - 1 := rfl
      rw [hsub2, ← mul_assoc, ← mul_assoc, hc, ← mul_pow, neg_one_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    have hgeom := geom_sum_mul (-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) N
    have hrew : (⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) = -((-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) - 1) := by ring
    calc (⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) * ((∑ k ∈ Finset.range N, (-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) ^ k) * derivSer5Q7 F.coeQ7)
        = -((∑ k ∈ Finset.range N, (-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) ^ k) * ((-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) - 1)) * derivSer5Q7 F.coeQ7 := by
          rw [hrew]; ring
      _ = -((-((⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) - 1)) ^ N - 1) * derivSer5Q7 F.coeQ7 := by rw [hgeom]
      _ = _ := by ring
  -- Now multiply by `(F.toSer2)⁻¹` and take `cupInf2Q7`!
  have hdiff_Z7 : ∀ N : ℕ,
      resInfM3 (logTruncSer5Q7 N F.coeQ7) j =
      ((cupInf2Z7 dlogInf j : ℤ_[7]) : ℚ_[7]) -
      ((7 : ℚ_[7]) ^ N) * ((cupInf2Z7 ((-U.toSer2) ^ N * dlogInf) j : ℤ_[7]) : ℚ_[7]) := fun N => by
    rw [resInfM3_eq_cupInf2Q7_deriv]
    have hF2 : (⟨F.coeQ7.s0, F.coeQ7.s1⟩ : Ser2Q7) = Ser2Z7.coeQ7 F.toSer2 := rfl
    have hdF : derivSer5Q7 F.coeQ7 = Ser2Z7.coeQ7 (derivSer5Z7 F) := by
      apply Ser2Q7.ext
      · rfl
      · apply AInfQ7.ext <;> simp [derivSer5Q7, derivSer5Z7, Ser5Z7.coeQ7, Ser2Z7.coeQ7, AInfZ7.coeQ7, AInfQ7.scale, AInfZ7.scale,
          PadicInt.coe_mul, padicInt_coe_ofNat 2]
    have hinv_mul : Ser2Z7.coeQ7 F.toSer2 * Ser2Z7.coeQ7 (Ser2Z7.inv F.toSer2 hF0) = 1 := by
      change Ser2Z7.coeHom F.toSer2 * Ser2Z7.coeHom (Ser2Z7.inv F.toSer2 hF0) = 1
      rw [← map_mul, Ser2Z7.mul_inv, map_one]
    have hU2 : -(⟨F.coeQ7.s0, F.coeQ7.s1⟩ - 1 : Ser2Q7) = Ser2Z7.coeQ7 (Ser2Z7.ofZ7 7 * (-U.toSer2)) := by
      have hFU2 : F.toSer2 - 1 = Ser2Z7.ofZ7 7 * U.toSer2 := by
        rw [hFU]; apply Ser2Z7.ext <;> simp [Ser5Z7.toSer2, Ser5Z7.ofZ7, Ser5Z7.ofAInf, Ser2Z7.ofZ7, Ser2Z7.ofAInf]
      change Ser2Z7.coeHom (-(F.toSer2 - 1)) = Ser2Z7.coeHom (Ser2Z7.ofZ7 7 * (-U.toSer2))
      rw [hFU2, mul_neg]
    have hdL : derivSer5Q7 (logTruncSer5Q7 N F.coeQ7) =
        Ser2Z7.coeQ7 (dlogInf - (Ser2Z7.ofZ7 ((7 : ℤ_[7]) ^ N) * ((-U.toSer2) ^ N * dlogInf))) := by
      have hm := hF_geom N
      rw [hU2, hF2, hdF] at hm
      have h7pow : Ser2Z7.ofZ7 7 ^ N = Ser2Z7.ofZ7 ((7 : ℤ_[7]) ^ N) :=
        (map_pow Ser2Z7.ofZ7Hom (7 : ℤ_[7]) N).symm
      calc derivSer5Q7 (logTruncSer5Q7 N F.coeQ7)
          = Ser2Z7.coeQ7 (Ser2Z7.inv F.toSer2 hF0) * (Ser2Z7.coeQ7 F.toSer2 * derivSer5Q7 (logTruncSer5Q7 N F.coeQ7)) := by
            rw [← mul_assoc, mul_comm (Ser2Z7.coeQ7 (Ser2Z7.inv F.toSer2 hF0)), hinv_mul, one_mul]
        _ = (1 - (Ser2Z7.coeQ7 (Ser2Z7.ofZ7 7 * (-U.toSer2))) ^ N) *
              (Ser2Z7.coeQ7 (derivSer5Z7 F) * Ser2Z7.coeQ7 (Ser2Z7.inv F.toSer2 hF0)) := by rw [hm]; ring
        _ = Ser2Z7.coeHom ((1 - (Ser2Z7.ofZ7 7 * (-U.toSer2)) ^ N) * dlogInf) := by
            change (1 - (Ser2Z7.coeHom (Ser2Z7.ofZ7 7 * (-U.toSer2))) ^ N) *
              (Ser2Z7.coeHom (derivSer5Z7 F) * Ser2Z7.coeHom (Ser2Z7.inv F.toSer2 hF0)) = _
            rw [← map_pow, ← map_one Ser2Z7.coeHom, ← map_sub, ← map_mul, ← map_mul]
        _ = _ := by rw [mul_pow, h7pow, sub_mul, one_mul, mul_assoc]; rfl
    rw [hdL, ← coe_cupInf2Z7, cupInf2Z7_sub, cupInf2Z7_ofZ7_mul, PadicInt.coe_sub, PadicInt.coe_mul,
      PadicInt.coe_pow, padicInt_coe_ofNat 7]
  have hrem0 : Tendsto (fun N : ℕ => ((7 : ℚ_[7]) ^ N) * ((cupInf2Z7 ((-U.toSer2) ^ N * dlogInf) j : ℤ_[7]) : ℚ_[7]))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 := summable_geom_seven_inv.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    rcases ht0 ε hε with ⟨M, hM⟩
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right, norm_mul, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow, PadicInt.norm_coe]
    have hle : ((7 : ℝ)⁻¹) ^ N * ‖cupInf2Z7 ((-U.toSer2) ^ N * dlogInf) j‖ ≤ ((7 : ℝ)⁻¹) ^ N := by
      calc ((7 : ℝ)⁻¹) ^ N * ‖cupInf2Z7 ((-U.toSer2) ^ N * dlogInf) j‖
          ≤ ((7 : ℝ)⁻¹) ^ N * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = ((7 : ℝ)⁻¹) ^ N := mul_one _
    have hlt : ((7 : ℝ)⁻¹) ^ N < ε := by
      have h1 := hM N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htot := hrem0.const_sub ((cupInf2Z7 dlogInf j : ℤ_[7]) : ℚ_[7])
  rw [sub_zero] at htot
  exact htot.congr (fun N => (hdiff_Z7 N).symm)

/-! ### 5d. Exactness Theorem `sum_thirdKind_eq_logDeriv` (Principal Divisors → `log7`) -/

/-- **Exactness Theorem for Principal Divisors (`∑_k ω^{(W)}_{R_k - P_k} = df/f`)**:
  Given a finite family `I` of tiny pairs `(Q_d k, m₁ k, m₀ k)` disjoint from a target disk `Q`,
  and a rational function `f` whose normalized local expansions are:
  - `fInf = 1 + 7 * U_inf` in `Ser5Z7` at `L_1 = 0`,
  - `f_k = ((t - 7 m₁ k) / (t - 7 m₀ k)) * u_k` (`u_k(0) ≡ 1 mod 7`) in `Ann7` on each `Q_d k`,
  - `fQ ∈ ℤ_[7][[T]]ˣ` (`fQ(0) ≢ 0 mod 7`) on the target disk `Q`,
  satisfying:
  1. Algebraic holomorphic difference `df/f - ∑_k ω^{\mathrm{raw}}_{R_k - P_k} = ∑_j a_j ω_j`
     both at `L_1 = 0` (`Ser2Z7`) and on `Q` (`PowerSeries ℤ_[7]`), and
  2. Algebraic Global Residue Theorem `resInfM3 (L_N(fInf) * η_j) + ∑_k res0 (L_N(f_k) * η_j) = 0`
     for every `N : ℕ` and `j : Fin 3`,
  then for ALL `n₁, n₀ ∈ ℤ_[7]`:
  `∑ k ∈ I, pairThirdKindAll (Q_d k) (m₁ k) (m₀ k) Q (hne k) n₁ n₀ = log7 (fQ(7 n₁) / fQ(7 n₀))`! -/
theorem sum_thirdKindAll_eq_logDeriv {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (Q : Disk11) (hne : ∀ k ∈ I, Q ≠ Q_d k)
    (fInf U_inf : Ser5Z7) (hFU : fInf = 1 + Ser5Z7.ofZ7 7 * U_inf)
    (uDisk : ι → PowerSeries ℤ_[7]) (huDisk : ∀ k ∈ I, PadicInt.toZMod (PowerSeries.constantCoeff (uDisk k)) = 1)
    (fQ : PowerSeries ℤ_[7]) (hfQ : PadicInt.toZMod (PowerSeries.constantCoeff fQ) ≠ 0)
    (a : Fin 3 → ℤ_[7])
    (hInfDecomp :
      let hF0 : toAInfF7 fInf.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ := by
        have h1 : toAInfF7 fInf.s0 = ⟨1, 0, 0, 0⟩ := by
          rw [hFU]
          have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by rw [toZMod_eq_zero_iff_dvd_seven]
          have h0 : toAInfF7 (Ser5Z7.ofZ7 7 * U_inf).s0 = ⟨0, 0, 0, 0⟩ := by
            rw [Ser5Z7.mul_s0, toAInfF7_mul]
            simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, h7, AInfF7.mul]
          have hadd : ∀ x y : AInfZ7, toAInfF7 (x + y) =
              ⟨(toAInfF7 x).c0 + (toAInfF7 y).c0, (toAInfF7 x).c1 + (toAInfF7 y).c1,
               (toAInfF7 x).c2 + (toAInfF7 y).c2, (toAInfF7 x).c3 + (toAInfF7 y).c3⟩ := fun _ _ => by simp [toAInfF7]
          rw [Ser5Z7.sum_s0, hadd, h0]; simp [toAInfF7]
        change toAInfF7 fInf.s0 ≠ ⟨0, 0, 0, 0⟩; rw [h1]; decide
      derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0 -
        (∑ k ∈ I,
          let S := diskSpec (Q_d k)
          let uvw := toUVW S.chart xSer2Z7 ySer2Z7 zSer2Z7
          let lSer := secantLineHom Ser2Z7.ofZ7Hom S (m₁ k) (m₀ k) xSer2Z7 ySer2Z7 zSer2Z7
          (normConic S (m₁ k) (m₀ k)).eval Ser2Z7.ofZ7Hom uvw.1 uvw.2.1 *
            Ser2Z7.inv lSer (secantLine_inf_ne_zero (Q_d k) (m₁ k) (m₀ k)) * invDQSer2Z7) =
      ∑ j : Fin 3, Ser2Z7.ofZ7 (a j) * omegaSer2Z7 j)
    (hDiskDecomp :
      let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ)).unit⁻¹.1
      derivPS fQ * invFQ - ∑ k ∈ I.attach, rawThirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) =
        ∑ j : Fin 3, PowerSeries.C (a j) * (diskSpec Q).omegaPullPS j)
    (hGRT : ∀ (j : Fin 3) (N : ℕ),
      resInfM3 (logTruncSer5Q7 N fInf.coeQ7) j +
        ∑ k ∈ I, Ann7.res0 (Ann7.logTruncAnn N (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k) * Ann7.ofPS (uDisk k)) *
          Ann7.ofPS ((diskSpec (Q_d k)).etaPullPS j)) = 0)
    (n₁ n₀ : ℤ_[7]) :
    ∑ k ∈ I.attach, pairThirdKindAll (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) n₁ n₀ =
      log7 ((evalPS (7 * n₁) (dvd_mul_right 7 n₁) fQ : ℚ_[7]) /
            (evalPS (7 * n₀) (dvd_mul_right 7 n₀) fQ : ℚ_[7])) := by
  classical
  -- Step 1: Take `N → ∞` in `hGRT` using `inf_log_residue_eq_cupInf2Z7` + `annulus_log_residue_eq_neg_intEta`!
  have hF0 : toAInfF7 fInf.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ := by
    have h1 : toAInfF7 fInf.s0 = ⟨1, 0, 0, 0⟩ := by
      rw [hFU]
      have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by rw [toZMod_eq_zero_iff_dvd_seven]
      have h0 : toAInfF7 (Ser5Z7.ofZ7 7 * U_inf).s0 = ⟨0, 0, 0, 0⟩ := by
        rw [Ser5Z7.mul_s0, toAInfF7_mul]
        simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, h7, AInfF7.mul]
      have hadd : ∀ x y : AInfZ7, toAInfF7 (x + y) =
          ⟨(toAInfF7 x).c0 + (toAInfF7 y).c0, (toAInfF7 x).c1 + (toAInfF7 y).c1,
           (toAInfF7 x).c2 + (toAInfF7 y).c2, (toAInfF7 x).c3 + (toAInfF7 y).c3⟩ := fun _ _ => by simp [toAInfF7]
      rw [Ser5Z7.sum_s0, hadd, h0]; simp [toAInfF7]
    change toAInfF7 fInf.s0 ≠ ⟨0, 0, 0, 0⟩; rw [h1]; decide
  have hcup_dlog : ∀ j : Fin 3,
      cupInf2Z7 (derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0) j =
        ∑ k ∈ I, (intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k)) := by
    intro j
    have hlim_inf := inf_log_residue_eq_cupInf2Z7 fInf U_inf hFU j
    have hlim_disk : Tendsto (fun N : ℕ =>
        ∑ k ∈ I, Ann7.res0 (Ann7.logTruncAnn N (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k) * Ann7.ofPS (uDisk k)) *
          Ann7.ofPS ((diskSpec (Q_d k)).etaPullPS j)))
        atTop (nhds (∑ k ∈ I, -((intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k) : ℤ_[7]) : ℚ_[7]))) := by
      have hsum_t : ∀ (s : Finset ι) (F : ι → ℕ → ℚ_[7]) (L : ι → ℚ_[7]),
          (∀ k ∈ s, Tendsto (F k) atTop (nhds (L k))) →
          Tendsto (fun N => ∑ k ∈ s, F k N) atTop (nhds (∑ k ∈ s, L k)) := by
        intro s F L hF
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          simp_rw [Finset.sum_insert hx]
          exact (hF x (Finset.mem_insert_self x s)).add
            (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
      exact hsum_t I _ _ fun k hk =>
        Ann7.annulus_log_residue_eq_neg_intEta (m₁ k) (m₀ k) (uDisk k) ((diskSpec (Q_d k)).etaPullPS j) (huDisk k hk)
    have hlim_sum := hlim_inf.add hlim_disk
    have hlim_zero : Tendsto (fun N : ℕ =>
        resInfM3 (logTruncSer5Q7 N fInf.coeQ7) j +
        ∑ k ∈ I, Ann7.res0 (Ann7.logTruncAnn N (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k) * Ann7.ofPS (uDisk k)) *
          Ann7.ofPS ((diskSpec (Q_d k)).etaPullPS j)))
        atTop (nhds 0) := by
      simp_rw [hGRT j]; exact tendsto_const_nhds
    have heq0 : ((cupInf2Z7 (derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0) j : ℤ_[7]) : ℚ_[7]) +
        ∑ k ∈ I, -((intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k) : ℤ_[7]) : ℚ_[7]) = 0 :=
      tendsto_nhds_unique hlim_sum hlim_zero
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_sum]
    rw [Finset.sum_neg_distrib] at heq0
    linear_combination heq0
  -- Step 2: Apply `cupInf2Z7` to `hInfDecomp` to identify `a j = - ∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j`!
  have ha_eq : ∀ j : Fin 3, a j = -∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j := by
    intro j
    have hcup_sum : ∀ (s : Finset ι) (g : ι → Ser2Z7), cupInf2Z7 (∑ k ∈ s, g k) j = ∑ k ∈ s, cupInf2Z7 (g k) j := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [cupInf2Z7_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, cupInf2Z7_add, ih, Finset.sum_insert hx]
    have hc := congrArg (fun w => cupInf2Z7 w j) hInfDecomp
    rw [cupInf2Z7_sub, hcup_sum, Fin.sum_univ_three, cupInf2Z7_add, cupInf2Z7_add,
      cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul,
      cupInf2Z7_omega_eta, cupInf2Z7_omega_eta, cupInf2Z7_omega_eta, hcup_dlog j] at hc
    have hrhs : (a 0 * if (0 : Fin 3) = j then 1 else 0) + (a 1 * if (1 : Fin 3) = j then 1 else 0) +
        (a 2 * if (2 : Fin 3) = j then 1 else 0) = a j := by
      fin_cases j <;> simp
    rw [hrhs] at hc
    rw [← hc]
    simp only [hCoeffs, hInfCoeffs, Finset.sum_sub_distrib]
    ring
  -- Step 3: Match `derivPS fQ * invFQ = ∑ k ∈ I.attach, thirdKindPullPS ...` and integrate from `n₀` to `n₁`!
  let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ)).unit⁻¹.1
  have hpull_eq : ∑ k ∈ I.attach, thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) =
      derivPS fQ * invFQ := by
    unfold thirdKindPullPS
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have hsum_h : ∑ j : Fin 3, ∑ k ∈ I.attach, PowerSeries.C (hCoeffs (Q_d k.1) (m₁ k.1) (m₀ k.1) j) * (diskSpec Q).omegaPullPS j =
        -(∑ j : Fin 3, PowerSeries.C (a j) * (diskSpec Q).omegaPullPS j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← map_sum, ha_eq j, map_neg, neg_mul, neg_neg]
      congr 2
      exact Finset.sum_attach I (fun k => hCoeffs (Q_d k) (m₁ k) (m₀ k) j)
    rw [hsum_h]
    linear_combination -hDiskDecomp
  have hint_sum : ∀ (s : Finset {x // x ∈ I}) (g : {x // x ∈ I} → PowerSeries ℤ_[7]) (n : ℤ_[7]),
      intPS (∑ k ∈ s, g k) n = ∑ k ∈ s, intPS (g k) n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty =>
      have hz : ∀ k : ℕ, intPSCoeff 0 k * n ^ k = 0 := fun k => by cases k <;> simp [intPSCoeff, scaleDiv7Pow_zero]
      simp [intPS, hz]
    | insert x s hx ih => rw [Finset.sum_insert hx, intPS_add, ih, Finset.sum_insert hx]
  rw [log7_evalPS_div_eq_intPS_logDeriv fQ hfQ n₁ n₀]
  change ∑ k ∈ I.attach, (intPS (thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₁ -
    intPS (thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₀) = _
  have h1 := (hint_sum I.attach (fun k => thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₁).symm
  have h0 := (hint_sum I.attach (fun k => thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₀).symm
  rw [Finset.sum_sub_distrib, h1, h0, hpull_eq]

/-- **Exactness Theorem for Good Disks (`pairThirdKind`)**. -/
theorem sum_thirdKind_eq_logDeriv {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (hGood : ∀ k ∈ I, IsGoodDisk (Q_d k)) (m₁ m₀ : ι → ℤ_[7])
    (Q : Disk11) (hne : ∀ k ∈ I, Q ≠ Q_d k)
    (fInf U_inf : Ser5Z7) (hFU : fInf = 1 + Ser5Z7.ofZ7 7 * U_inf)
    (uDisk : ι → PowerSeries ℤ_[7]) (huDisk : ∀ k ∈ I, PadicInt.toZMod (PowerSeries.constantCoeff (uDisk k)) = 1)
    (fQ : PowerSeries ℤ_[7]) (hfQ : PadicInt.toZMod (PowerSeries.constantCoeff fQ) ≠ 0)
    (a : Fin 3 → ℤ_[7])
    (hInfDecomp :
      let hF0 : toAInfF7 fInf.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ := by
        have h1 : toAInfF7 fInf.s0 = ⟨1, 0, 0, 0⟩ := by
          rw [hFU]
          have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by rw [toZMod_eq_zero_iff_dvd_seven]
          have h0 : toAInfF7 (Ser5Z7.ofZ7 7 * U_inf).s0 = ⟨0, 0, 0, 0⟩ := by
            rw [Ser5Z7.mul_s0, toAInfF7_mul]
            simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, h7, AInfF7.mul]
          have hadd : ∀ x y : AInfZ7, toAInfF7 (x + y) =
              ⟨(toAInfF7 x).c0 + (toAInfF7 y).c0, (toAInfF7 x).c1 + (toAInfF7 y).c1,
               (toAInfF7 x).c2 + (toAInfF7 y).c2, (toAInfF7 x).c3 + (toAInfF7 y).c3⟩ := fun _ _ => by simp [toAInfF7]
          rw [Ser5Z7.sum_s0, hadd, h0]; simp [toAInfF7]
        change toAInfF7 fInf.s0 ≠ ⟨0, 0, 0, 0⟩; rw [h1]; decide
      derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0 -
        (∑ k ∈ I,
          let S := diskSpec (Q_d k)
          let uvw := toUVW S.chart xSer2Z7 ySer2Z7 zSer2Z7
          let lSer := secantLineHom Ser2Z7.ofZ7Hom S (m₁ k) (m₀ k) xSer2Z7 ySer2Z7 zSer2Z7
          (normConic S (m₁ k) (m₀ k)).eval Ser2Z7.ofZ7Hom uvw.1 uvw.2.1 *
            Ser2Z7.inv lSer (secantLine_inf_ne_zero (Q_d k) (m₁ k) (m₀ k)) * invDQSer2Z7) =
      ∑ j : Fin 3, Ser2Z7.ofZ7 (a j) * omegaSer2Z7 j)
    (hDiskDecomp :
      let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ)).unit⁻¹.1
      derivPS fQ * invFQ - ∑ k ∈ I.attach, rawThirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) =
        ∑ j : Fin 3, PowerSeries.C (a j) * (diskSpec Q).omegaPullPS j)
    (hGRT : ∀ (j : Fin 3) (N : ℕ),
      resInfM3 (logTruncSer5Q7 N fInf.coeQ7) j +
        ∑ k ∈ I, Ann7.res0 (Ann7.logTruncAnn N (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k) * Ann7.ofPS (uDisk k)) *
          Ann7.ofPS ((diskSpec (Q_d k)).etaPullPS j)) = 0)
    (n₁ n₀ : ℤ_[7]) :
    ∑ k ∈ I.attach, pairThirdKind (Q_d k.1) (hGood k.1 k.2) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) n₁ n₀ =
      log7 ((evalPS (7 * n₁) (dvd_mul_right 7 n₁) fQ : ℚ_[7]) /
            (evalPS (7 * n₀) (dvd_mul_right 7 n₀) fQ : ℚ_[7])) :=
  sum_thirdKindAll_eq_logDeriv I Q_d m₁ m₀ Q hne fInf U_inf hFU uDisk huDisk fQ hfQ a hInfDecomp hDiskDecomp hGRT n₁ n₀

end BdmtvSplitCartan13.Stage4
