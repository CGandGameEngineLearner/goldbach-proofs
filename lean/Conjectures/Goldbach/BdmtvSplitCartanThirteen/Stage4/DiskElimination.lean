import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ColemanGrossHeight
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterAlgebra
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterThirteen
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsVacant1
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsVacant2
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP0
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP1
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP2
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP3
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP4
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP5
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP6

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Facade: Quadratic Chabauty Disk Elimination & `Q_f(ℚ) = {P_0, ..., P_6}`

Assembles:
1. All good-prime (`interGood_Eclean1/2`) and bad-prime `q = 13` (`inter13_Eclean1/2`)
   away-height evaluations into `hAwaySum (ptDiff P P0) (Eclean_i P) = log7 (psi_iPrimVal P)`.
2. Global-to-local Coleman–Gross height decomposition (`hGlob_eq_decomp`, `hGlob_alpha1/2_eq`,
   `mkPic0_Eclean1/2`) showing that any non-known rational point `P ∈ Q_f(ℚ)` lying in
   residue disk `(Q, m)` satisfies `qcH1 Q m T2_div _ = 0` and `qcH2 Q m T2_div T3_div _ _ = 0`.
3. Universal `IsChowWDiv` witnesses for `T₂(P)` and `T₃(P)` over `ℚ_[7]` from
   `evalDiv_T2Place_chowW`, `evalDiv_T3DivPt_chowW`, and `specDiv_sum_chow_spec`.
4. Case split over all 11 mod-7 residue disks (`V0..V3`, `P0..P6`) eliminating every
   `NotKnownRatPt P`, yielding `qf_rational_points`.
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Classical

private instance fact13_elim (F : Type*) [Field F] [CharZero F] : Fact ((13 : F) ≠ 0) :=
  ⟨by norm_num⟩

private lemma fact13_zmod {q : ℕ} (hq : q.Prime) (hq13 : q ≠ 13) :
    Fact ((13 : ZMod q) ≠ 0) := ⟨by
  intro h0
  have hd : q ∣ 13 := (ZMod.natCast_eq_zero_iff 13 q).mp h0
  rcases (by decide : Nat.Prime 13).eq_one_or_self_of_dvd q hd with h1 | h13
  · exact hq.ne_one h1
  · exact hq13 h13⟩

private lemma interGoodSafe_eq_good {q : ℕ} (hq : q.Prime) (hq7 : q ≠ 7) (hq13 : q ≠ 13)
    (D E : Div0 ℚ) :
    have : Fact q.Prime := ⟨hq⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact13_zmod hq hq13
    interGoodSafe q D E = interGood q D E := by
  unfold interGoodSafe; split_ifs with h
  · rfl
  · exact absurd ⟨hq, hq7, hq13⟩ h

private lemma interGoodSafe_eq_zero {q : ℕ} (hnot : ¬ (q.Prime ∧ q ≠ 7 ∧ q ≠ 13))
    (D E : Div0 ℚ) : interGoodSafe q D E = 0 := by
  unfold interGoodSafe; split_ifs; rfl

private lemma interGoodSafe_ev_zero {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → interGoodSafe q D E = 0 := by
  obtain ⟨B, hB⟩ := interGood_eventually_zero hDE
  refine ⟨B, fun q hqB => ?_⟩
  by_cases hq : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
  · have : Fact q.Prime := ⟨hq.1⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact13_zmod hq.1 hq.2.2
    rw [interGoodSafe_eq_good hq.1 hq.2.1 hq.2.2]; exact hB q hqB
  · exact interGoodSafe_eq_zero hq D E

/-! ## Section 1: Away-Height Formula for `Eclean1` and `Eclean2` -/

private lemma padicValRat_eq_fact_sub (p : ℕ) [Fact p.Prime] {r : ℚ} (_hr : r ≠ 0) :
    padicValRat p r = (r.num.natAbs.factorization p : ℤ) - (r.den.factorization p : ℤ) := by
  have hp : p.Prime := Fact.out
  rw [padicValRat_def, padicValInt, Nat.factorization_def _ hp, Nat.factorization_def _ hp]

private lemma hAwayFin_eq_log7_of_padicValRat' {D E : Div0 ℚ} {r : ℚ} (hr : r ≠ 0)
    (hgood : ∀ (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)], interGood q D E = padicValRat q r)
    (h13 : inter13 D E = padicValRat 13 r)
    {B : ℕ} (hB13 : 13 ≤ B) (hBnum : r.num.natAbs ≤ B) (hBden : r.den ≤ B) :
    hAwayFin B D E = log7 (r : ℚ_[7]) := by
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p ≠ 7)
  have h7S : 7 ∉ S := by simp [S]
  have hnum_sub : r.num.natAbs.factorization.support.erase 7 ⊆ S := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp7, hps⟩
    have hpf : p ∈ r.num.natAbs.primeFactors := by rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : p ∣ r.num.natAbs := Nat.dvd_of_mem_primeFactors hpf
    have hpos : 0 < r.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr)
    have hle : p ≤ B := (Nat.le_of_dvd hpos hdvd).trans hBnum
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hp7⟩
  have hden_sub : r.den.factorization.support.erase 7 ⊆ S := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp7, hps⟩
    have hpf : p ∈ r.den.primeFactors := by rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : p ∣ r.den := Nat.dvd_of_mem_primeFactors hpf
    have hle : p ≤ B := (Nat.le_of_dvd r.pos hdvd).trans hBden
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hp7⟩
  rw [log7_rat_primeFactors_formula r hr S h7S hnum_sub hden_sub]
  have h13S : 13 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩
  rw [← Finset.add_sum_erase _ _ h13S]
  have h13_term : (((r.num.natAbs.factorization 13 : ℤ) - (r.den.factorization 13 : ℤ)) : ℤ_[7]) *
      log7 ((13 : ℕ) : ℚ_[7]) = (inter13 D E : ℤ_[7]) * log7 (13 : ℚ_[7]) := by
    rw [h13, padicValRat_eq_fact_sub 13 hr]; simp
  rw [h13_term, add_comm]
  unfold hAwayFin
  congr 1
  have hsub : S.erase 13 ⊆ Finset.range (B + 1) :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  symm
  refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
  · intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqR, hqnot⟩
    have hnot : ¬ (q.Prime ∧ q ≠ 7 ∧ q ≠ 13) := by
      rintro ⟨h1, h2, h3⟩
      exact hqnot (Finset.mem_erase.mpr ⟨h3, Finset.mem_filter.mpr ⟨hqR, h1, h2⟩⟩)
    rw [interGoodSafe_eq_zero hnot, Int.cast_zero, zero_mul]
  · intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hq13, hqS⟩
    rcases Finset.mem_filter.mp hqS with ⟨_, hqp, hq7⟩
    have : Fact q.Prime := ⟨hqp⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact13_zmod hqp hq13
    rw [interGoodSafe_eq_good hqp hq7 hq13, hgood q, padicValRat_eq_fact_sub q hr]
    simp

private theorem hAwaySum_Eclean1 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    hAwaySum (ptDiff P (P0_pt ℚ)) (Eclean1 P) = log7 ((psi1PrimVal P : ℚ) : ℚ_[7]) := by
  have hdisj := disjoint_ptDiff_Eclean1 P hNK
  set r := psi1PrimVal P
  have hr : r ≠ 0 := psi1PrimVal_ne_zero hNK
  obtain ⟨B0, hB0⟩ := interGoodSafe_ev_zero hdisj
  set B := max B0 (max 13 (max r.num.natAbs r.den))
  rw [hAwaySum_eq_hAwayFin hdisj (fun q hq => hB0 q (lt_of_le_of_lt (le_max_left _ _) hq))]
  exact hAwayFin_eq_log7_of_padicValRat' hr
    (fun q _ _ => interGood_Eclean1 q P hNK)
    (inter13_Eclean1 P hNK)
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private theorem hAwaySum_Eclean2 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    hAwaySum (ptDiff P (P0_pt ℚ)) (Eclean2 P) = log7 ((psi2PrimVal P : ℚ) : ℚ_[7]) := by
  have hdisj := disjoint_ptDiff_Eclean2 P hNK
  set r := psi2PrimVal P
  have hr : r ≠ 0 := psi2PrimVal_ne_zero hNK
  obtain ⟨B0, hB0⟩ := interGoodSafe_ev_zero hdisj
  set B := max B0 (max 13 (max r.num.natAbs r.den))
  rw [hAwaySum_eq_hAwayFin hdisj (fun q hq => hB0 q (lt_of_le_of_lt (le_max_left _ _) hq))]
  exact hAwayFin_eq_log7_of_padicValRat' hr
    (fun q _ _ => interGood_Eclean2 q P hNK)
    (inter13_Eclean2 P hNK)
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-! ## Section 2: Polynomial Matching & `IsChowWDiv` Witnesses for `T₂(P)` and `T₃(P)` -/

private lemma qcF4Prim_eq {R : Type*} [CommRing R] (x y z : R) : qcF4Prim x y z = F4_prim x y z := by
  simp only [qcF4Prim, F4_prim]

private lemma qcG5Prim_eq {R : Type*} [CommRing R] (x y z : R) : qcG5Prim x y z = G5_prim x y z := by
  simp only [qcG5Prim, G5_prim]

private lemma qcHessPrim_eq {R : Type*} [CommRing R] (x y z : R) : qcHessPrim x y z = Hess_prim x y z := by
  simp only [qcHessPrim, Hess_prim]

private lemma qcT2ChowW_eq {R : Type*} [CommRing R] (a b c x y z : R) :
    qcT2ChowW a b c x y z = t2ChowW a b c x y z := by
  simp only [qcT2ChowW, t2ChowW, qcT2M11w, t2M11w, qcT2M21w, t2M21w, qcT2M12w, t2M12w]

private lemma qcMon5Val_eq {R : Type*} [CommRing R] (x y z : R) :
    qcMon5Val x y z = mon5Val x y z := by
  funext i; fin_cases i <;> rfl

private lemma qcT3CwVec_eq : qcT3CwVec = t3CwVec := by
  funext i j; revert i j; decide

private lemma qcT3DenW_eq {R : Type*} [CommRing R] (x y z : R) : qcT3DenW x y z = t3DenW x y z := by
  simp only [qcT3DenW, t3DenW, qcEvalDeg5, evalDeg5, qcMon5Val_eq, qcT3CwVec_eq]

private lemma qcT3ChowW_eq {R : Type*} [CommRing R] (a b c x y z : R) :
    qcT3ChowW a b c x y z = t3ChowW a b c x y z := by
  simp only [qcT3ChowW, t3ChowW, qcEvalDeg5, evalDeg5, qcMon5Val_eq, qcT3CwVec_eq]

private lemma map_t2DenW_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2DenW x y z) = t2DenW (φ x) (φ y) (φ z) := by
  simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_t2ChowW_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c x y z : R) :
    φ (t2ChowW a b c x y z) = t2ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z) := by
  simp only [t2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, t2M11w, t2E3yw, t2M12w, t2M21w, t2E3w,
    map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma map_t3DenW_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t3DenW x y z) = t3DenW (φ x) (φ y) (φ z) := by
  simp only [t3DenW, evalDeg5, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [mon5Val, map_mul, map_pow]

private lemma map_t3ChowW_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c x y z : R) :
    φ (t3ChowW a b c x y z) = t3ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z) := by
  have hev : ∀ (cs : Fin 18 → ℤ), φ (evalDeg5 cs x y z) = evalDeg5 cs (φ x) (φ y) (φ z) := fun cs => by
    simp only [evalDeg5, map_sum, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp [mon5Val, map_mul, map_pow]
  simp only [t3ChowW, map_add, map_mul, map_pow, hev]

private lemma t2DenW_diskParam_ne_zero (Q : Disk11) (m : ℤ_[7]) :
    t2DenW ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
  have h1 : t2DenW ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) =
      ((t2DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) := by
    exact (map_t2DenW_hom (algebraMap ℤ_[7] ℚ_[7]) _ _ _).symm
  rw [h1]; intro h0
  have hz : t2DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := PadicInt.coe_eq_zero.mp h0
  have hev : evalPS (7 * m) (dvd_mul_right 7 m)
      (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = 0 := by
    rw [map_t2DenW_hom]; exact hz
  have hm := congrArg PadicInt.toZMod hev
  rw [toZMod_evalPS, map_zero] at hm
  exact t2DenW_toZMod_ne_zero Q hm

private lemma qcT3DenW_diskParam_ne_zero (Q : Disk11) (m : ℤ_[7]) :
    qcT3DenW ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by
  rw [qcT3DenW_eq]
  have h1 : t3DenW ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) =
      ((t3DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℤ_[7]) : ℚ_[7]) :=
    (map_t3DenW_hom (algebraMap ℤ_[7] ℚ_[7]) _ _ _).symm
  rw [h1]; intro h0
  have hz : t3DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := PadicInt.coe_eq_zero.mp h0
  have hev : evalPS (7 * m) (dvd_mul_right 7 m)
      (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = 0 := by
    rw [qcT3DenW_eq, map_t3DenW_hom]; exact hz
  have hm := congrArg PadicInt.toZMod hev
  rw [toZMod_evalPS, map_zero] at hm
  exact t3DenW_toZMod_ne_zero Q hm

private lemma disjoint_of_mapDiv_eff_disjoint {F L : Type*} [Field F] [Field L]
    [CharZero F] [CharZero L] (φ : F →+* L) {D1 D2 : Stage2.Div F}
    (h1 : 0 ≤ D1) (h2 : 0 ≤ D2)
    (hdisj : Disjoint (mapDiv φ D1).support (mapDiv φ D2).support) :
    Disjoint D1.support D2.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hinf := mapDiv_inf φ h1 h2
  have hinf0 : mapDiv φ (D1 ⊓ D2) = 0 := by
    rw [hinf]; ext u
    have ha := mapDiv_nonneg φ h1 u; have hb := mapDiv_nonneg φ h2 u
    by_cases hu : u ∈ (mapDiv φ D1).support
    · have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hu)
      simp only [Finsupp.inf_apply, Finsupp.zero_apply] at *; omega
    · have h0 := Finsupp.notMem_support_iff.mp hu
      simp only [Finsupp.inf_apply, Finsupp.zero_apply] at *; omega
  have h0' : D1 ⊓ D2 = 0 := mapDiv_injective φ (hinf0.trans (map_zero _).symm)
  have hpos : 0 < (D1 ⊓ D2) v := by
    have ha := h1 v; have hb := h2 v
    have h1' := Finsupp.mem_support_iff.mp hv1; have h2' := Finsupp.mem_support_iff.mp hv2
    simp only [Finsupp.inf_apply, Finsupp.zero_apply] at *; omega
  rw [h0', Finsupp.zero_apply] at hpos
  exact lt_irrefl 0 hpos

private lemma isChowWDiv_T2 (P : QfPoint ℚ) (Q : Disk11) (m : ℤ_[7])
    (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    IsChowWDiv 3 (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1)))
      (t2DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let L := AlgebraicClosure ℚ_[7]
  let ιL : ℚ_[7] →+* L := algebraMap ℚ_[7] L
  let p := diskParam Q m
  let E := mapDiv ιQ7 (T2Div (Finsupp.single (ptPlace P) 1))
  have hE_nn : 0 ≤ E := mapDiv_nonneg ιQ7 (T2Div_nonneg (Finsupp.single_nonneg.mpr (by norm_num)))
  have hE_deg : degDiv E = 3 := by
    dsimp only [E]; rw [degDiv_mapDiv, degDiv_T2Div, degDiv_single, placeDeg_ptPlace]; norm_num
  have hden_ne : t2DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0 := t2DenW_diskParam_ne_zero Q m
  have hneL : ιL p.1 ≠ 0 ∨ ιL p.2.1 ≠ 0 ∨ ιL p.2.2 ≠ 0 := by
    rcases diskParam_prim Q m with h | h | h
    · exact Or.inl fun e => h (by rw [PadicInt.coe_eq_zero.mp (ιL.injective (e.trans (map_zero _).symm)), map_zero])
    · exact Or.inr (Or.inl fun e => h (by rw [PadicInt.coe_eq_zero.mp (ιL.injective (e.trans (map_zero _).symm)), map_zero]))
    · exact Or.inr (Or.inr fun e => h (by rw [PadicInt.coe_eq_zero.mp (ιL.injective (e.trans (map_zero _).symm)), map_zero]))
  have hQL : qfPoly (ιL p.1) (ιL p.2.1) (ιL p.2.2) = 0 := by
    have hq := congrArg (ιL.comp (algebraMap ℤ_[7] ℚ_[7])) (qfPoly_diskParam Q m)
    change qfPoly (ιL (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).1))
      (ιL (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).2.1))
      (ιL (algebraMap ℤ_[7] ℚ_[7] (diskParam Q m).2.2)) = 0
    simpa only [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, RingHom.comp_apply] using hq
  have hWL : t2DenW (ιL p.1) (ιL p.2.1) (ιL p.2.2) ≠ 0 := by
    rw [← map_t2DenW_hom ιL]; exact fun h0 => hden_ne (ιL.injective (h0.trans (map_zero _).symm))
  have hmapE : mapDiv ιL E = T2Place (ptPlace (mkPt (ιL p.1) (ιL p.2.1) (ιL p.2.2) hneL hQL)) := by
    dsimp only [E]
    rw [← mapDiv_comp, mapDiv_T2Div, mapDiv_ptPlace, T2Div_single_one]
    congr 2
    rw [mapPt_comp, hPQ]
    exact mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp [p], by simp [p], by simp [p]⟩
  have hchow := evalDiv_T2Place_chowW hneL hQL hWL
  have hL1_map : mapV 1 ιL (L1_V1_b ℚ_[7]) = linFormV1 (1 : L) 1 1 := by
    ext t; simp [L1_V1_b, mapV, linFormV1, monToV]
  have hdivL1_map : mapDiv ιL (divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) =
      divHom 1 (linFormV1 (1 : L) 1 1) linFormV1_111_ne_zero := by
    rw [mapDiv_divHom]; exact divHom_congr hL1_map _ _
  have hdisjL1 : Disjoint (divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne).support E.support := by
    refine disjoint_of_mapDiv_eff_disjoint ιL (divHom_nonneg 1 _ _) hE_nn ?_
    rw [hdivL1_map, hmapE]; exact hchow.1
  refine ⟨hE_nn, hE_deg, hdisjL1, hden_ne, fun a b c hL hdisj => ιL.injective ?_⟩
  have hdisj_u : Disjoint (divFuncRaw (toFuncFieldUnit 1 (linFormV1 a (a + b) (a + c)) hL /
      toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne)).support E.support := by
    rw [Finset.disjoint_right]; intro v hv
    have h1 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
    have h2 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL1 hv)
    rw [Finsupp.notMem_support_iff, divFuncRaw_apply, ordAt_div]
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply] at h1 h2; omega
  rw [← evalDiv_mapDiv ιL _ hdisj_u]
  have hL_L : linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c)) ≠ 0 := fun h0 => hL (by
    have hm : mapV 1 ιL (linFormV1 a (a + b) (a + c)) = linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c)) := by
      ext t; simp [mapV, linFormV1, monToV]
    ext t; exact ιL.injective ((congrFun (hm.trans h0) t).trans (map_zero _).symm))
  have hu_map : mapFuncFieldUnit ιL (toFuncFieldUnit 1 (linFormV1 a (a + b) (a + c)) hL /
      toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) =
      toFuncFieldUnit 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L /
      toFuncFieldUnit 1 (linFormV1 (1 : L) 1 1) linFormV1_111_ne_zero := by
    rw [map_div]; congr 1 <;> apply Units.ext <;>
      [change mapFuncField ιL (toFuncField 1 _) = toFuncField 1 _;
       change mapFuncField ιL (toFuncField 1 _) = toFuncField 1 _] <;>
      rw [mapFuncField_toFuncField] <;> congr 1 <;> ext t <;> simp [L1_V1_b, mapV, linFormV1, monToV]
  have hdisj_L : Disjoint (divHom 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L).support
      (T2Place (ptPlace (mkPt (ιL p.1) (ιL p.2.1) (ιL p.2.2) hneL hQL))).support := by
    rw [← hmapE]
    have hdiv_eq : divHom 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L =
        mapDiv ιL (divHom 1 (linFormV1 a (a + b) (a + c)) hL) := by
      rw [mapDiv_divHom]; exact divHom_congr (by ext t; simp [mapV, linFormV1, monToV]) _ _
    rw [hdiv_eq]; exact disjoint_mapDiv_eff ιL (divHom_nonneg 1 _ hL) hE_nn hdisj
  rw [hu_map, hmapE, hchow.2 (ιL a) (ιL (a + b)) (ιL (a + c)) hL_L hdisj_L]
  rw [qcT2ChowW_eq, map_div₀, map_t2ChowW_hom, map_t2DenW_hom]
  simp only [map_add, add_sub_cancel_left]; rfl

private lemma isChowWDiv_T3 (P : QfPoint ℚ) (Q : Disk11) (m : ℤ_[7])
    (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    IsChowWDiv 4 (mapDiv (algebraMap ℚ ℚ_[7]) (T3DivPt P))
      (qcT3DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let L := AlgebraicClosure ℚ_[7]
  let ιL : ℚ_[7] →+* L := algebraMap ℚ_[7] L
  let p := diskParam Q m
  let E := mapDiv ιQ7 (T3DivPt P)
  have hE_nn : 0 ≤ E := mapDiv_nonneg ιQ7 (T3DivPt_nonneg P)
  have hE_deg : degDiv E = 4 := by dsimp only [E]; rw [degDiv_mapDiv, degDiv_T3DivPt]
  have hden_ne : qcT3DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0 := qcT3DenW_diskParam_ne_zero Q m
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  let Qbar := AlgebraicClosure ℚ
  let ιQbar : ℚ →+* Qbar := Rat.castHom Qbar
  let : Algebra ℚ L := (ιL.comp ιQ7).toAlgebra
  let eL : Qbar →ₐ[ℚ] L := IsAlgClosed.lift
  have heL_comp : eL.toRingHom.comp ιQbar = ιL.comp ιQ7 := RingHom.ext fun q => eL.commutes q
  have hchowQbar := evalDiv_T3DivPt_chowW t.hne t.hQ
  obtain ⟨Qs, hQs⟩ := effDiv_eq_sum_ptPlace 4 (mapDiv ιQbar (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)))
    (mapDiv_nonneg ιQbar (T3DivPt_nonneg _)) (by rw [degDiv_mapDiv, degDiv_T3DivPt]; rfl)
  -- Check `t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) ≠ 0` by comparing with `p` in `L`!
  rcases mkPt_eq_iff.mp hPQ with ⟨s0, hs0, hcx, hcy, hcz⟩
  have hdenQbar_ne : t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) ≠ 0 := fun h0 => by
    have h1 := congrArg eL.toRingHom h0
    rw [map_zero, map_t3DenW_hom] at h1
    have hx : eL.toRingHom (ιQbar t.x) = ιL (ιQ7 t.x) := RingHom.congr_fun heL_comp t.x
    have hy : eL.toRingHom (ιQbar t.y) = ιL (ιQ7 t.y) := RingHom.congr_fun heL_comp t.y
    have hz : eL.toRingHom (ιQbar t.z) = ιL (ιQ7 t.z) := RingHom.congr_fun heL_comp t.z
    rw [hx, hy, hz, ← map_t3DenW_hom ιL] at h1
    have h2 : t3DenW (ιQ7 t.x) (ιQ7 t.y) (ιQ7 t.z) = 0 := ιL.injective (h1.trans (map_zero _).symm)
    change ιQ7 t.x = s0 * (p.1 : ℚ_[7]) at hcx
    change ιQ7 t.y = s0 * (p.2.1 : ℚ_[7]) at hcy
    change ιQ7 t.z = s0 * (p.2.2 : ℚ_[7]) at hcz
    rw [hcx, hcy, hcz, t3DenW_homog] at h2
    exact hden_ne (by rw [qcT3DenW_eq]; exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 5 hs0))
  let HS : MvPolynomial (Fin 3) Qbar :=
    t3ChowW (MvPolynomial.X 0) (MvPolynomial.X 1 - MvPolynomial.X 0) (MvPolynomial.X 2 - MvPolynomial.X 0)
      (MvPolynomial.C (ιQbar t.x)) (MvPolynomial.C (ιQbar t.y)) (MvPolynomial.C (ιQbar t.z))
  have hev_HS : ∀ {A : Type} [CommRing A] (φ : Qbar →+* A) (a b c : A),
      MvPolynomial.eval₂ φ ![a, b, c] HS =
        t3ChowW a (b - a) (c - a) (φ (ιQbar t.x)) (φ (ιQbar t.y)) (φ (ιQbar t.z)) := fun φ a b c => by
    rw [← MvPolynomial.coe_eval₂Hom]; dsimp only [HS]
    rw [map_t3ChowW_hom]
    simp only [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hL1_Qbar : linFormV1 ((1 : ℤ) : Qbar) ((1 : ℤ) : Qbar) ((1 : ℤ) : Qbar) ≠ 0 := by
    simpa using linFormV1_111_ne_zero (F := Qbar)
  have hL1_L : linFormV1 ((1 : ℤ) : L) ((1 : ℤ) : L) ((1 : ℤ) : L) ≠ 0 := by
    simpa using linFormV1_111_ne_zero (F := L)
  have hmap_id : ∀ q : QfPoint Qbar, mapPt (RingHom.id Qbar) q = q := fun q => by
    rcases Quotient.exists_rep q with ⟨u, rfl⟩
    exact Quotient.sound ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have hspec_id : ∀ q : QfPoint Qbar, specPt Qbar (RingHom.id Qbar) q = q := fun q => by
    rcases Quotient.exists_rep q with ⟨u, rfl⟩
    exact specPt_mkPt_primitive (R := Qbar) (RingHom.id Qbar) u.hQ u.hne
  have hQs_id : (∑ i : Fin 4, Finsupp.single (ptPlace (mapPt (RingHom.id Qbar) (Qs i))) (1 : ℤ)) =
      mapDiv ιQbar (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)) := by
    rw [hQs]; exact Finset.sum_congr rfl fun i _ => by rw [hmap_id]
  have hQs_L : (∑ i : Fin 4, Finsupp.single (ptPlace (mapPt eL.toRingHom (specPt Qbar (RingHom.id Qbar) (Qs i)))) (1 : ℤ)) =
      mapDiv ιL E := by
    dsimp only [E]
    rw [← mapDiv_comp, ← heL_comp, mapDiv_comp]
    change _ = mapDiv eL.toRingHom (mapDiv ιQbar (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ)))
    rw [hQs, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hspec_id, mapDiv_ptPlace]
  have hspec := specDiv_sum_chow_spec (S := Qbar) (M := Qbar) (kS := Qbar) (LM := Qbar) (L := L)
    (RingHom.id Qbar) (RingHom.id Qbar) eL.toRingHom (by omega : 0 < 4) Qs 1 1 1 hL1_Qbar hL1_L
    (t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z)) hdenQbar_ne HS
    (by rw [hQs_id]; simpa using hchowQbar.1)
    (fun a b c hL hdisj => by
      rw [hQs_id] at hdisj ⊢
      have h1 := hchowQbar.2 a b c hL hdisj
      have h2 := hev_HS ((RingHom.id Qbar).comp (algebraMap Qbar Qbar)) a b c
      refine h1.trans (congrArg₂ (· / ·) ?_ ?_).symm
      · exact h2.trans (by simp)
      · simp)
  have hL1_map : mapV 1 ιL (L1_V1_b ℚ_[7]) = linFormV1 ((1 : ℤ) : L) ((1 : ℤ) : L) ((1 : ℤ) : L) := by
    ext u; simp [L1_V1_b, mapV, linFormV1, monToV]
  have hdivL1_map : mapDiv ιL (divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) =
      divHom 1 (linFormV1 ((1 : ℤ) : L) ((1 : ℤ) : L) ((1 : ℤ) : L)) hL1_L := by
    rw [mapDiv_divHom]; exact divHom_congr hL1_map _ _
  have hdisjL1 : Disjoint (divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne).support E.support := by
    refine disjoint_of_mapDiv_eff_disjoint ιL (divHom_nonneg 1 _ _) hE_nn ?_
    rw [hdivL1_map, ← hQs_L]; exact hspec.1
  refine ⟨hE_nn, hE_deg, hdisjL1, hden_ne, fun a b c hL hdisj => ιL.injective ?_⟩
  have hdisj_u : Disjoint (divFuncRaw (toFuncFieldUnit 1 (linFormV1 a (a + b) (a + c)) hL /
      toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne)).support E.support := by
    rw [Finset.disjoint_right]; intro v hv
    have h1 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
    have h2 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjL1 hv)
    rw [Finsupp.notMem_support_iff, divFuncRaw_apply, ordAt_div]
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply] at h1 h2; omega
  rw [← evalDiv_mapDiv ιL _ hdisj_u]
  have hL_L : linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c)) ≠ 0 := fun h0 => hL (by
    have hm : mapV 1 ιL (linFormV1 a (a + b) (a + c)) = linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c)) := by
      ext u; simp [mapV, linFormV1, monToV]
    ext u; exact ιL.injective ((congrFun (hm.trans h0) u).trans (map_zero _).symm))
  have hu_map : mapFuncFieldUnit ιL (toFuncFieldUnit 1 (linFormV1 a (a + b) (a + c)) hL /
      toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne) =
      toFuncFieldUnit 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L /
      toFuncFieldUnit 1 (linFormV1 ((1 : ℤ) : L) ((1 : ℤ) : L) ((1 : ℤ) : L)) hL1_L := by
    rw [map_div]; congr 1 <;> apply Units.ext <;>
      [change mapFuncField ιL (toFuncField 1 _) = toFuncField 1 _;
       change mapFuncField ιL (toFuncField 1 _) = toFuncField 1 _] <;>
      rw [mapFuncField_toFuncField] <;> congr 1 <;> ext u <;> simp [L1_V1_b, mapV, linFormV1, monToV]
  have hdisj_L : Disjoint (divHom 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L).support
      (∑ i : Fin 4, Finsupp.single (ptPlace (mapPt eL.toRingHom (specPt Qbar (RingHom.id Qbar) (Qs i)))) (1 : ℤ)).support := by
    rw [hQs_L]
    have hdiv_eq : divHom 1 (linFormV1 (ιL a) (ιL (a + b)) (ιL (a + c))) hL_L =
        mapDiv ιL (divHom 1 (linFormV1 a (a + b) (a + c)) hL) := by
      rw [mapDiv_divHom]; exact divHom_congr (by ext u; simp [mapV, linFormV1, monToV]) _ _
    rw [hdiv_eq]; exact disjoint_mapDiv_eff ιL (divHom_nonneg 1 _ hL) hE_nn hdisj
  rw [hu_map, ← hQs_L, hspec.2 (ιL a) (ιL (a + b)) (ιL (a + c)) hL_L hdisj_L]
  have h2 := hev_HS (eL.toRingHom.comp (RingHom.id Qbar)) (ιL a) (ιL (a + b)) (ιL (a + c))
  trans (t3ChowW (ιL a) (ιL (a + b) - ιL a) (ιL (a + c) - ιL a)
      (eL.toRingHom (ιQbar t.x)) (eL.toRingHom (ιQbar t.y)) (eL.toRingHom (ιQbar t.z)) /
    eL.toRingHom (t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z)))
  · exact congrArg₂ (· / ·) h2 rfl
  simp only [map_t3DenW_hom, map_add, add_sub_cancel_left]
  have hx : eL.toRingHom (ιQbar t.x) = ιL s0 * ιL p.1 := by
    rw [show eL.toRingHom (ιQbar t.x) = ιL (ιQ7 t.x) from RingHom.congr_fun heL_comp t.x]
    change ιL (ιQ7 t.x) = _; rw [hcx, map_mul]
  have hy : eL.toRingHom (ιQbar t.y) = ιL s0 * ιL p.2.1 := by
    rw [show eL.toRingHom (ιQbar t.y) = ιL (ιQ7 t.y) from RingHom.congr_fun heL_comp t.y]
    change ιL (ιQ7 t.y) = _; rw [hcy, map_mul]
  have hz : eL.toRingHom (ιQbar t.z) = ιL s0 * ιL p.2.2 := by
    rw [show eL.toRingHom (ιQbar t.z) = ιL (ιQ7 t.z) from RingHom.congr_fun heL_comp t.z]
    change ιL (ιQ7 t.z) = _; rw [hcz, map_mul]
  have hcL : ιL s0 ≠ 0 := fun h0 => hs0 (ιL.injective (h0.trans (map_zero _).symm))
  rw [hx, hy, hz, t3ChowW_homog, t3DenW_homog, mul_div_mul_left _ _ (pow_ne_zero 5 hcL)]
  rw [qcT3ChowW_eq, qcT3DenW_eq, map_div₀, map_t3ChowW_hom, map_t3DenW_hom]

/-! ## Section 3: Exact Global-to-Local Identities `qcH1 = 0` and `qcH2 = 0` -/

private lemma mapDiv_D0_alt_eq : mapDiv (algebraMap ℚ ℚ_[7]) D0_alt = D0_altQ7 := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  unfold D0_alt D0_altQ7 RLineF
  rw [map_sub, map_sub, mapDiv_divHom, mapDiv_divHom, mapDiv_ptPlace, mapPt_P0, ← diskParamPt_P0_zero]
  refine congrArg₂ (· - ·) ?_ (congrArg₂ (· - ·) ?_ (congrArg (fun Q => Finsupp.single (ptPlace Q) (1 : ℤ)) (by simp [goldBasePt, diskParamPt_P0_zero])))
  · exact divHom_congr (by ext u; simp [L1_V1, L1_V1_b, mapV, linFormV1, monToV]) _ _
  · exact divHom_congr (by ext u; simp [L0_V1, goldLine, goldLineZ, mapV, linFormV1, monToV]) _ _

private lemma mapDiv_tanResDiv_eq (P : QfPoint ℚ) (Q : Disk11) (m : ℤ_[7])
    (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    mapDiv (algebraMap ℚ ℚ_[7]) (tanResDiv P) = tanResDivQ7 Q m := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let p := diskParam Q m
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  unfold tanResDiv tanResDivQ7
  rw [map_sub, map_zsmul, mapDiv_ptPlace, hPQ, mapDiv_divHom]
  refine congrArg₂ (· - ·) ?_ rfl
  have hrep := Quotient.out_eq (mkPt t.x t.y t.z t.hne t.hQ)
  set o := Quotient.out (mkPt t.x t.y t.z t.hne t.hQ)
  have hmap_o : mapPt ιQ7 (mkPt o.x o.y o.z o.hne o.hQ) = diskParamPt Q m := by
    rw [← hPQ]; congr 1
  rcases mkPt_eq_iff.mp hmap_o with ⟨c, hc, hcx, hcy, hcz⟩
  have hsc : mapV 1 ιQ7 (tanLineV1 (mkPt t.x t.y t.z t.hne t.hQ)) =
      c ^ 3 • mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2) := by
    have hdx : qfDx (ιQ7 o.x) (ιQ7 o.y) (ιQ7 o.z) = c ^ 3 * ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      have h1 : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
        change algebraMap ℤ_[7] ℚ_[7] (qfDx p.1 p.2.1 p.2.2) = qfDx (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
        simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [h1]; change ιQ7 o.x = c * (p.1 : ℚ_[7]) at hcx; change ιQ7 o.y = c * (p.2.1 : ℚ_[7]) at hcy; change ιQ7 o.z = c * (p.2.2 : ℚ_[7]) at hcz
      rw [hcx, hcy, hcz]; simp only [qfDx]; ring
    have hdy : qfDy (ιQ7 o.x) (ιQ7 o.y) (ιQ7 o.z) = c ^ 3 * ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      have h1 : ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = qfDy (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
        change algebraMap ℤ_[7] ℚ_[7] (qfDy p.1 p.2.1 p.2.2) = qfDy (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
        simp only [qfDy, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      rw [h1]; change ιQ7 o.x = c * (p.1 : ℚ_[7]) at hcx; change ιQ7 o.y = c * (p.2.1 : ℚ_[7]) at hcy; change ιQ7 o.z = c * (p.2.2 : ℚ_[7]) at hcz
      rw [hcx, hcy, hcz]; simp only [qfDy]; ring
    have hdz : qfDz (ιQ7 o.x) (ιQ7 o.y) (ιQ7 o.z) = c ^ 3 * ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      have h1 : ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = qfDz (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
        change algebraMap ℤ_[7] ℚ_[7] (qfDz p.1 p.2.1 p.2.2) = qfDz (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
        simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [h1]; change ιQ7 o.x = c * (p.1 : ℚ_[7]) at hcx; change ιQ7 o.y = c * (p.2.1 : ℚ_[7]) at hcy; change ιQ7 o.z = c * (p.2.2 : ℚ_[7]) at hcz
      rw [hcx, hcy, hcz]; simp only [qfDz]; ring
    ext u
    simp only [tanLineV1, tanLineCoordsV1, mapV, linFormV1, monToV, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat]
    have hdx' : ιQ7 (qfDx o.x o.y o.z) = c ^ 3 * ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat] using hdx
    have hdy' : ιQ7 (qfDy o.x o.y o.z) = c ^ 3 * ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa only [qfDy, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using hdy
    have hdz' : ιQ7 (qfDz o.x o.y o.z) = c ^ 3 * ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
      simpa only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat] using hdz
    change ιQ7 (qfDx o.x o.y o.z) * _ + ιQ7 (qfDy o.x o.y o.z) * _ + ιQ7 (qfDz o.x o.y o.z) * _ =
      c ^ 3 * (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * _ + ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * _ +
        ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * _)
    rw [hdx', hdy', hdz']; simp only [map_intCast]; ring
  exact (divHom_congr hsc _ (smul_ne_zero (pow_ne_zero 3 hc) (tanLineCoordsV1_ne_zero Q m))).trans
    (divHom_smul 1 (pow_ne_zero 3 hc) (tanLineCoordsV1_ne_zero Q m))

private lemma psi1PrimVal_eq_qcPsi1Q7 (P : QfPoint ℚ) (Q : Disk11) (m : ℤ_[7])
    (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    ((psi1PrimVal P : ℚ) : ℚ_[7]) = qcPsi1Q7 Q m := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let p := diskParam Q m
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  rcases mkPt_eq_iff.mp hPQ with ⟨c, hc, hcx, hcy, hcz⟩
  change ιQ7 t.x = c * (p.1 : ℚ_[7]) at hcx
  change ιQ7 t.y = c * (p.2.1 : ℚ_[7]) at hcy
  change ιQ7 t.z = c * (p.2.2 : ℚ_[7]) at hcz
  change ((psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ) : ℚ) : ℚ_[7]) = _
  rw [psi1PrimVal_mkPt]; unfold qcPsi1Q7
  have hnum : ιQ7 (psi1PrimNum t.x t.y t.z) = c ^ 28 * ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        psi1PrimNum (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (qcPsi1Num p.1 p.2.1 p.2.2) =
        psi1PrimNum (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [qcPsi1Num, psi1PrimNum, qcF4Prim_eq, F4_prim, qfDx, lineL0,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [h1, ← psi1PrimNum_homog c, ← hcx, ← hcy, ← hcz]
    simp only [psi1PrimNum, F4_prim, qfDx, lineL0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  have hden : ιQ7 (psi1PrimDen t.x t.y t.z) = c ^ 28 * ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        psi1PrimDen (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (qcPsi1Den p.1 p.2.1 p.2.2) =
        psi1PrimDen (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [qcPsi1Den, psi1PrimDen, qcHessPrim_eq, Hess_prim, lineL1,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [h1, ← psi1PrimDen_homog c, ← hcx, ← hcy, ← hcz]
    simp only [psi1PrimDen, Hess_prim, lineL1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  change ιQ7 (psi1PrimNum t.x t.y t.z / psi1PrimDen t.x t.y t.z) = _
  rw [map_div₀, hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 28 hc)]

private lemma psi2PrimVal_eq_qcPsi2Q7 (P : QfPoint ℚ) (Q : Disk11) (m : ℤ_[7])
    (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    ((psi2PrimVal P : ℚ) : ℚ_[7]) = qcPsi2Q7 Q m := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let p := diskParam Q m
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  rcases mkPt_eq_iff.mp hPQ with ⟨c, hc, hcx, hcy, hcz⟩
  change ιQ7 t.x = c * (p.1 : ℚ_[7]) at hcx
  change ιQ7 t.y = c * (p.2.1 : ℚ_[7]) at hcy
  change ιQ7 t.z = c * (p.2.2 : ℚ_[7]) at hcz
  change ((psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ) : ℚ) : ℚ_[7]) = _
  rw [psi2PrimVal_mkPt]; unfold qcPsi2Q7
  have hnum : ιQ7 (psi2PrimNum t.x t.y t.z) = c ^ 6 * ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        psi2PrimNum (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (qcPsi2Num p.1 p.2.1 p.2.2) =
        psi2PrimNum (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [qcPsi2Num, psi2PrimNum, qcG5Prim_eq, G5_prim,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [h1, ← psi2PrimNum_homog c, ← hcx, ← hcy, ← hcz]
    simp only [psi2PrimNum, G5_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  have hden : ιQ7 (psi2PrimDen t.x t.y t.z) = c ^ 6 * ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        psi2PrimDen (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (qcPsi2Den p.1 p.2.1 p.2.2) =
        psi2PrimDen (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [qcPsi2Den, psi2PrimDen, qcF4Prim_eq, F4_prim,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [h1, ← psi2PrimDen_homog c, ← hcx, ← hcy, ← hcz]
    simp only [psi2PrimDen, F4_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  change ιQ7 (psi2PrimNum t.x t.y t.z / psi2PrimDen t.x t.y t.z) = _
  rw [map_div₀, hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 6 hc)]

private lemma qcH1_eq_zero_of_ratPt (P : QfPoint ℚ) (hNK : NotKnownRatPt P)
    (Q : Disk11) (m : ℤ_[7]) (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m)
    (hdeg2 : degDiv (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1))) = 3) :
    qcH1 Q m (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1))) hdeg2 = 0 := by
  have hD_sm : SmoothAt13 (ptDiff P (P0_pt ℚ)).1 := fun hS => by
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hS) with h1 | h2
    · exact smoothAt13_ratPt P h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  have hdecomp := hGlob_eq_decomp hD_sm (disjoint_ptDiff_Eclean1 P hNK)
  have hptD : mkPic0 (ptDiff P (P0_pt ℚ)).1 (ptDiff P (P0_pt ℚ)).2 = jEmb P := by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; congr 1; apply Subtype.ext
    change Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1 =
      Finsupp.single (ptPlace P) 1 - Finsupp.single (Place.inf .P0) 1
    rw [ptPlace_P0]
  have hE1_pic : mkPic0 (Eclean1 P).1 (Eclean1 P).2 = alpha1Endo (jEmb P) + C1_pic0 := mkPic0_Eclean1 P
  rw [hptD, hE1_pic, hGlob_alpha1_eq, hAwaySum_Eclean1 P hNK, psi1PrimVal_eq_qcPsi1Q7 P Q m hPQ] at hdecomp
  have ha : aCoords (jEmb P) = aCoordsQ7 (jEmb (diskParamPt Q m)) := by
    rw [← aCoordsQ7_mapPic0, mapPic0_jEmb, hPQ]
  have hD_map : mapDiv0Q7 (ptDiff P (P0_pt ℚ)) = ptDiv0Q7 Q m := by
    apply Subtype.ext
    change mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1) =
      Finsupp.single (ptPlace (diskParamPt Q m)) 1 - Finsupp.single (Place.inf .P0) 1
    rw [map_sub, mapDiv_ptPlace, mapDiv_ptPlace, hPQ, mapPt_P0, ptPlace_P0]
  have hE_map : mapDiv0Q7 (Eclean1 P) =
      Eclean1Q7 Q m (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1))) hdeg2 := by
    apply Subtype.ext
    change mapDiv (algebraMap ℚ ℚ_[7]) ((3 : ℤ) • T2Div (Finsupp.single (ptPlace P) 1) - tanResDiv P +
        (3 : ℤ) • Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (3 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 -
        (13 : ℤ) • D0_alt) = _
    simp only [Eclean1Q7, map_sub, map_add, map_zsmul, mapDiv_tanResDiv_eq P Q m hPQ,
      mapDiv_ptPlace, mapPt_P1, mapPt_P4, ← diskParamPt_P1_zero, ← diskParamPt_P4_zero, mapDiv_D0_alt_eq]
  unfold qcH1
  rw [← hD_map, ← hE_map, ← ha]
  change -h7Loc (ptDiff P (P0_pt ℚ)) (Eclean1 P) + log7 (qcPsi1Q7 Q m) - trueGlobalQ1 (aCoords (jEmb P)) = 0
  linear_combination -hdecomp

private lemma qcH2_eq_zero_of_ratPt (P : QfPoint ℚ) (hNK : NotKnownRatPt P)
    (Q : Disk11) (m : ℤ_[7]) (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m)
    (hdeg2 : degDiv (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1))) = 3)
    (hdeg3 : degDiv (mapDiv (algebraMap ℚ ℚ_[7]) (T3DivPt P)) = 4) :
    qcH2 Q m (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1)))
      (mapDiv (algebraMap ℚ ℚ_[7]) (T3DivPt P)) hdeg2 hdeg3 = 0 := by
  have hD_sm : SmoothAt13 (ptDiff P (P0_pt ℚ)).1 := fun hS => by
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hS) with h1 | h2
    · exact smoothAt13_ratPt P h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  have hdecomp := hGlob_eq_decomp hD_sm (disjoint_ptDiff_Eclean2 P hNK)
  have hptD : mkPic0 (ptDiff P (P0_pt ℚ)).1 (ptDiff P (P0_pt ℚ)).2 = jEmb P := by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; congr 1; apply Subtype.ext
    change Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1 =
      Finsupp.single (ptPlace P) 1 - Finsupp.single (Place.inf .P0) 1
    rw [ptPlace_P0]
  have hE2_pic : mkPic0 (Eclean2 P).1 (Eclean2 P).2 = alpha2Endo (jEmb P) + C2_pic0 := mkPic0_Eclean2 P
  rw [hptD, hE2_pic, hGlob_alpha2_eq, hAwaySum_Eclean2 P hNK, psi2PrimVal_eq_qcPsi2Q7 P Q m hPQ] at hdecomp
  have ha : aCoords (jEmb P) = aCoordsQ7 (jEmb (diskParamPt Q m)) := by
    rw [← aCoordsQ7_mapPic0, mapPic0_jEmb, hPQ]
  have hD_map : mapDiv0Q7 (ptDiff P (P0_pt ℚ)) = ptDiv0Q7 Q m := by
    apply Subtype.ext
    change mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1) =
      Finsupp.single (ptPlace (diskParamPt Q m)) 1 - Finsupp.single (Place.inf .P0) 1
    rw [map_sub, mapDiv_ptPlace, mapDiv_ptPlace, hPQ, mapPt_P0, ptPlace_P0]
  have hE_map : mapDiv0Q7 (Eclean2 P) =
      Eclean2Q7 (mapDiv (algebraMap ℚ ℚ_[7]) (T2Div (Finsupp.single (ptPlace P) 1)))
        (mapDiv (algebraMap ℚ ℚ_[7]) (T3DivPt P)) hdeg2 hdeg3 := by
    apply Subtype.ext
    change mapDiv (algebraMap ℚ ℚ_[7]) (T3DivPt P - T2Div (Finsupp.single (ptPlace P) 1) -
        Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ)) 1 -
        (2 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1) = _
    simp only [Eclean2Q7, map_sub, map_add, map_zsmul, mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P4,
      ← diskParamPt_P1_zero, ← diskParamPt_P2_zero, ← diskParamPt_P4_zero]
  unfold qcH2
  rw [← hD_map, ← hE_map, ← ha]
  change -h7Loc (ptDiff P (P0_pt ℚ)) (Eclean2 P) + log7 (qcPsi2Q7 Q m) - trueGlobalQ2 (aCoords (jEmb P)) = 0
  linear_combination -hdecomp

/-! ## Section 4: Master 11-Disk Elimination & `qf_rational_points` -/

private lemma diskParam_factors_ne_zero (P : QfPoint ℚ) (hNK : NotKnownRatPt P)
    (Q : Disk11) (m : ℤ_[7]) (hPQ : mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m) :
    qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 ∧
    qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 ∧
    qcF4Prim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
  let ιQ7 : ℚ →+* ℚ_[7] := algebraMap ℚ ℚ_[7]
  let p := diskParam Q m
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  obtain ⟨_, _, _, _, hH, _, hDx, hF4, _⟩ := nine_factors_ne_zero t.hne t.hQ hNK
  rcases mkPt_eq_iff.mp hPQ with ⟨c, hc, hcx, hcy, hcz⟩
  change ιQ7 t.x = c * (p.1 : ℚ_[7]) at hcx
  change ιQ7 t.y = c * (p.2.1 : ℚ_[7]) at hcy
  change ιQ7 t.z = c * (p.2.2 : ℚ_[7]) at hcz
  refine ⟨fun h0 => hH (ιQ7.injective ?_), fun h0 => hDx (ιQ7.injective ?_), fun h0 => hF4 (ιQ7.injective ?_)⟩
  · have hq : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = 0 := by rw [h0, PadicInt.coe_zero]
    rw [qcHessPrim_eq] at hq
    have hmap : ((Hess_prim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        Hess_prim (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (Hess_prim p.1 p.2.1 p.2.2) =
        Hess_prim (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [Hess_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [hmap] at hq
    have hsc : ιQ7 (Hess_prim t.x t.y t.z) = c ^ 6 * Hess_prim (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      rw [← Hess_prim_homog c, ← hcx, ← hcy, ← hcz]
      simp only [Hess_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [hsc, hq, mul_zero, map_zero]
  · have hq : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = 0 := by rw [h0, PadicInt.coe_zero]
    have hmap : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (qfDx p.1 p.2.1 p.2.2) =
        qfDx (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hmap] at hq
    have hsc : ιQ7 (qfDx t.x t.y t.z) = c ^ 3 * qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      have hh : qfDx (c * (p.1 : ℚ_[7])) (c * (p.2.1 : ℚ_[7])) (c * (p.2.2 : ℚ_[7])) =
          c ^ 3 * qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by simp only [qfDx]; ring
      rw [← hh, ← hcx, ← hcy, ← hcz]
      simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hsc, hq, mul_zero, map_zero]
  · have hq : ((qcF4Prim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = 0 := by rw [h0, PadicInt.coe_zero]
    rw [qcF4Prim_eq] at hq
    have hmap : ((F4_prim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        F4_prim (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (F4_prim p.1 p.2.1 p.2.2) =
        F4_prim (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2)
      simp only [F4_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [hmap] at hq
    have hsc : ιQ7 (F4_prim t.x t.y t.z) = c ^ 4 * F4_prim (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) := by
      rw [← F4_prim_homog c, ← hcx, ← hcy, ← hcz]
      simp only [F4_prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    rw [hsc, hq, mul_zero, map_zero]

/-- **Stage 4 Main Contract**: Every rational point `(x : y : z) ∈ Q_f(ℚ)` is one of the
seven known rational points `P₀, P₁, P₂, P₃, P₄, P₅, P₆`. -/
theorem qf_rational_points :
    ∀ (x y z : ℚ), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → qfPoly x y z = 0 → IsSevenPt x y z := by
  intro x y z hne hQ
  let P : QfPoint ℚ := mkPt x y z hne hQ
  by_contra hnot7
  have hNK : NotKnownRatPt P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hnot7 (Or.inl (mkPt_eq_iff.mp h))
    · intro h; exact hnot7 (Or.inr (Or.inl (mkPt_eq_iff.mp h)))
    · intro h; exact hnot7 (Or.inr (Or.inr (Or.inl (mkPt_eq_iff.mp h))))
    · intro h; exact hnot7 (Or.inr (Or.inr (Or.inr (Or.inl (mkPt_eq_iff.mp h)))))
    · intro h; exact hnot7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkPt_eq_iff.mp h))))))
    · intro h; exact hnot7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkPt_eq_iff.mp h)))))))
    · intro h; exact hnot7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkPt_eq_iff.mp h)))))))
  obtain ⟨⟨Q, m⟩, hPQ, _⟩ := existsUnique_diskParamPt (mapPt (algebraMap ℚ ℚ_[7]) P)
  have hT2 := isChowWDiv_T2 P Q m hPQ
  have hT3 := isChowWDiv_T3 P Q m hPQ
  have h1 := qcH1_eq_zero_of_ratPt P hNK Q m hPQ hT2.deg
  have h2 := qcH2_eq_zero_of_ratPt P hNK Q m hPQ hT2.deg hT3.deg
  obtain ⟨hHess, hDx, hF4⟩ := diskParam_factors_ne_zero P hNK Q m hPQ
  cases Q with
  | V0 => exact disk_V0_elim m _ _ hT2 hT3 h1 h2
  | V1 => exact disk_V1_elim m _ _ hT2 hT3 hF4 h2
  | V2 => exact disk_V2_elim m _ hT2 h1
  | V3 => exact disk_V3_elim m _ _ hT2 hT3 hHess h1 h2
  | P0 =>
    have hm : m ≠ 0 := fun hm0 => hNK.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P0_zero, mapPt_P0]))
    exact disk_P0_elim m hm _ _ hT2 hT3 h2
  | P1 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P1_zero, mapPt_P1]))
    have hP1 : mapPt (algebraMap ℚ ℚ_[7]) (P1_pt ℚ) = diskParamPt .P1 0 := by rw [mapPt_P1, diskParamPt_P1_zero]
    exact disk_P1_elim m hm _ _ _ _ hT2 hT3 (isChowWDiv_T2 _ .P1 0 hP1) (isChowWDiv_T3 _ .P1 0 hP1) hHess hDx h1 h2
  | P2 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.2.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P2_zero, mapPt_P2]))
    have hP2 : mapPt (algebraMap ℚ ℚ_[7]) (P2_pt ℚ) = diskParamPt .P2 0 := by rw [mapPt_P2, diskParamPt_P2_zero]
    exact disk_P2_elim m hm _ _ _ _ hT2 hT3 (isChowWDiv_T2 _ .P2 0 hP2) (isChowWDiv_T3 _ .P2 0 hP2) h1 h2
  | P3 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.2.2.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P3_zero, mapPt_P3]))
    have hP3 : mapPt (algebraMap ℚ ℚ_[7]) (P3_pt ℚ) = diskParamPt .P3 0 := by rw [mapPt_P3, diskParamPt_P3_zero]
    exact disk_P3_elim m hm _ _ _ _ hT2 hT3 (isChowWDiv_T2 _ .P3 0 hP3) (isChowWDiv_T3 _ .P3 0 hP3) hHess hDx h1 h2
  | P4 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.2.2.2.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P4_zero, mapPt_P4]))
    have hP4 : mapPt (algebraMap ℚ ℚ_[7]) (P4_pt ℚ) = diskParamPt .P4 0 := by rw [mapPt_P4, diskParamPt_P4_zero]
    exact disk_P4_elim m hm _ _ _ hT2 hT3 (isChowWDiv_T2 _ .P4 0 hP4) hHess hDx h1 h2
  | P5 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.2.2.2.2.1 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P5_zero, mapPt_P5]))
    exact disk_P5_elim m hm _ _ hT2 hT3 hHess h1 h2
  | P6 =>
    have hm : m ≠ 0 := fun hm0 => hNK.2.2.2.2.2.2 (mapPt_injective (algebraMap ℚ ℚ_[7]) (by
      rw [hPQ, hm0, diskParamPt_P6_zero, mapPt_P6]))
    exact disk_P6_elim m hm _ _ hT2 hT3 hHess hDx h1 h2

end BdmtvSplitCartan13.Stage4
