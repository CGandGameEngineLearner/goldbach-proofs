import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.KummerMap
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`, Core): `13`-Adic Valuation Subring on `ℚ̄`, Reduction, and Weil-Reciprocity Non-Vanishing

Constructs a fixed valuation subring `O13 : ValuationSubring (AlgebraicClosure ℚ)` lying over
`13 ℤ`, with infinite characteristic-13 residue field `k13 := IsLocalRing.ResidueField O13`,
canonical point reduction `redPt13 : QfPoint Qbar → QfPoint k13`, singular point
`S13_pt : QfPoint k13 := [6 : 11 : 1]`, and divisor reduction support
`redPts13 (D : Stage2.Div ℚ) : Finset (QfPoint k13)`.

Proves:
1. `padicValRat_13_eq_zero_of_v13_eq_one`: any `r : ℚ` with `v13 (r : Qbar) = 1` has `padicValRat 13 r = 0`.
2. `finite_zeros_evalV_k13`: any nonzero `A_bar : V d k13` has only finitely many zeros on `Q_f(k13)`.
3. `qf_smooth_mod13_of_ne_S13`: `S13_pt` is the unique singular point of `Q_f` over `k13`.
4. `evalV_ne_zero_of_notMem_redPts13_divHom`: Weil-reciprocity non-vanishing lemma (works even at `S13_pt`!).
5. `exists_int_basis_O13_span`: saturated-lattice `O13`-span lift lemma.
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Classical

abbrev Qbar := AlgebraicClosure ℚ

instance factThirteenNeZeroQbar : Fact ((13 : Qbar) ≠ 0) :=
  ⟨by norm_num⟩

instance factPrimeThirteen : Fact (Nat.Prime 13) :=
  ⟨by norm_num⟩

/-! ## Section 1: Valuation Subring `O13` on `Qbar` and Infinite Residue Field `k13` -/

private lemma exists_O13_valuationSubring :
    ∃ B : ValuationSubring Qbar, (13 : Qbar) ∈ B ∧ (13 : Qbar) ∈ B.nonunits := by
  let A : Subring Qbar := (Int.castRingHom Qbar).range
  let p13 : A := ⟨(13 : Qbar), ⟨13, by simp⟩⟩
  let I : Ideal A := Ideal.span {p13}
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨⟨q, n, hn⟩, hmul⟩
    have hval : (1 : Qbar) = (13 : Qbar) * q := congrArg Subtype.val hmul
    rw [← hn] at hval
    have hZ : (1 : ℤ) = 13 * n := by
      apply Int.cast_injective (α := Qbar)
      simpa [map_mul, map_ofNat] using hval
    omega
  obtain ⟨B, hAB, hI_nonunits⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  exact ⟨B, hAB ⟨13, by simp⟩, hI_nonunits ⟨p13, Ideal.subset_span (Set.mem_singleton _), rfl⟩⟩

/-- Fixed valuation subring `O13` of `Qbar = AlgebraicClosure ℚ` lying over `13 ℤ`. -/
noncomputable def O13 : ValuationSubring Qbar :=
  Classical.choose exists_O13_valuationSubring

/-- Multiplicative valuation `v13` associated to `O13`. -/
noncomputable abbrev v13 : Valuation Qbar O13.ValueGroup := O13.valuation

/-- Residue field `k13` of `O13` (characteristic `13`, infinite). -/
noncomputable abbrev k13 : Type := IsLocalRing.ResidueField O13

/-- Residue homomorphism `ψ13 : O13 →+* k13`. -/
noncomputable abbrev ψ13 : O13 →+* k13 := IsLocalRing.residue O13

theorem thirteen_mem_O13 : (13 : Qbar) ∈ O13 :=
  (Classical.choose_spec exists_O13_valuationSubring).1

theorem thirteen_mem_maximalIdeal_O13 : (13 : O13) ∈ IsLocalRing.maximalIdeal O13 := by
  have hnu : (13 : Qbar) ∈ (O13.nonunits : Set Qbar) :=
    (Classical.choose_spec exists_O13_valuationSubring).2
  rw [← O13.image_maximalIdeal] at hnu
  rcases hnu with ⟨a, ha, ha13⟩
  have h13 : a = (13 : O13) := Subtype.ext ha13
  rwa [← h13]

theorem v13_thirteen_lt_one : v13 (13 : Qbar) < 1 :=
  (O13.valuation_lt_one_iff (13 : O13)).mp thirteen_mem_maximalIdeal_O13

theorem v13_thirteen_ne_zero : v13 (13 : Qbar) ≠ 0 := by
  rw [Valuation.ne_zero_iff]
  norm_num

theorem intCast_mem_O13 (n : ℤ) : (n : Qbar) ∈ O13 := by
  have h1 : (n : Qbar) = (Int.castRingHom O13 n : Qbar) := by simp
  rw [h1]; exact (Int.castRingHom O13 n).2

theorem isUnit_intCast_O13 {n : ℤ} (hndvd : ¬ ((13 : ℤ) ∣ n)) : IsUnit (n : O13) := by
  have hcop : IsCoprime (13 : ℤ) n :=
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨a, b, hab⟩
  by_contra hnu
  have hn_max : (n : O13) ∈ IsLocalRing.maximalIdeal O13 :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have h1_max : (1 : O13) ∈ IsLocalRing.maximalIdeal O13 := by
    have h1 : (1 : O13) = (a : O13) * (13 : O13) + (b : O13) * (n : O13) := by
      have := congrArg (Int.castRingHom O13) hab
      simpa [map_add, map_mul, map_ofNat] using this.symm
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ thirteen_mem_maximalIdeal_O13)
      (Ideal.mul_mem_left _ _ hn_max)
  exact (IsLocalRing.maximalIdeal.isMaximal O13).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)

theorem v13_intCast_eq_one {n : ℤ} (hndvd : ¬ ((13 : ℤ) ∣ n)) : v13 (n : Qbar) = 1 := by
  have hu := isUnit_intCast_O13 hndvd
  have hle : v13 (n : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr (intCast_mem_O13 n)
  have hnotlt : ¬ v13 (n : Qbar) < 1 := by
    intro hlt
    have hm : (n : O13) ∈ IsLocalRing.maximalIdeal O13 := (O13.valuation_lt_one_iff (n : O13)).mpr hlt
    exact (IsLocalRing.mem_maximalIdeal _).mp hm hu
  exact le_antisymm hle (not_lt.mp hnotlt)

theorem v13_natCast_eq_one {n : ℕ} (hndvd : ¬ (13 ∣ n)) : v13 (n : Qbar) = 1 := by
  simpa using v13_intCast_eq_one (n := (n : ℤ)) (by exact_mod_cast hndvd)

instance charP_k13 : CharP k13 13 := by
  refine (CharP.charP_iff_prime_eq_zero (by norm_num)).mpr ?_
  have h : ψ13 (13 : O13) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr thirteen_mem_maximalIdeal_O13
  rw [show (13 : O13) = ((13 : ℕ) : O13) by norm_num, map_natCast] at h
  exact h

theorem ψ13_eq_zero_iff (a : O13) : ψ13 a = 0 ↔ v13 (a : Qbar) < 1 := by
  rw [show ψ13 a = 0 ↔ a ∈ IsLocalRing.maximalIdeal O13 from Ideal.Quotient.eq_zero_iff_mem,
    O13.valuation_lt_one_iff]

theorem isUnit_O13_iff_v13_eq_one (a : O13) : IsUnit a ↔ v13 (a : Qbar) = 1 := by
  constructor
  · intro hu
    have hle : v13 (a : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr a.2
    have hnotlt : ¬ v13 (a : Qbar) < 1 := fun hlt =>
      (IsLocalRing.mem_maximalIdeal a).mp ((O13.valuation_lt_one_iff a).mpr hlt) hu
    exact le_antisymm hle (not_lt.mp hnotlt)
  · intro heq
    by_contra hnu
    have hlt := (O13.valuation_lt_one_iff a).mp ((IsLocalRing.mem_maximalIdeal a).mpr hnu)
    rw [heq] at hlt
    exact lt_irrefl _ hlt

theorem isUnit_O13_iff_ψ13_ne_zero (a : O13) : IsUnit a ↔ ψ13 a ≠ 0 := by
  rw [← not_iff_not, not_not, ψ13_eq_zero_iff, isUnit_O13_iff_v13_eq_one]
  have hle : v13 (a : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr a.2
  exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => ne_of_lt hlt⟩

theorem v13_rat_eq_pow (r : ℚ) (hr : r ≠ 0) :
    v13 (r : Qbar) = v13 (13 : Qbar) ^ padicValRat 13 r := by
  have hnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hden_ne : r.den ≠ 0 := r.den_nz
  have hrat_eq : (r : Qbar) = (r.num : Qbar) / (r.den : Qbar) := by
    have h := congrArg (Rat.castHom Qbar) (Rat.num_div_den r).symm
    simpa [map_div₀] using h
  have hv_int : ∀ z : ℤ, z ≠ 0 → v13 (z : Qbar) = v13 (13 : Qbar) ^ (padicValInt 13 z : ℤ) := by
    intro z hz
    set k := padicValInt 13 z
    have hdvd : (13 : ℤ) ^ k ∣ z := padicValInt_dvd z
    rcases hdvd with ⟨u, hu⟩
    have hu_ndvd : ¬ ((13 : ℤ) ∣ u) := by
      intro ⟨w, hw⟩
      have hdvd1 : (13 : ℤ) ^ (k + 1) ∣ z := ⟨w, by rw [hu, hw]; ring⟩
      have hdvd_nat : 13 ^ (k + 1) ∣ z.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd1
        simpa [Int.natAbs_pow] using this
      have hle : k + 1 ≤ multiplicity 13 z.natAbs :=
        (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)).mp hdvd_nat
      have hk_eq : k = multiplicity 13 z.natAbs := rfl
      omega
    have hcast : (z : Qbar) = (13 : Qbar) ^ k * (u : Qbar) := by
      have := congrArg (Int.castRingHom Qbar) hu
      simpa [map_mul, map_pow, map_ofNat] using this
    rw [hcast, map_mul, map_pow, v13_intCast_eq_one hu_ndvd, mul_one, zpow_natCast]
  rw [hrat_eq, map_div₀, hv_int r.num hnum_ne,
    show (r.den : Qbar) = ((r.den : ℤ) : Qbar) by simp,
    hv_int (r.den : ℤ) (Int.natCast_ne_zero.mpr hden_ne),
    padicValRat_def, ← zpow_sub₀ v13_thirteen_ne_zero]
  simp [padicValInt]

theorem padicValRat_13_eq_zero_of_v13_eq_one {r : ℚ} (hv : v13 (r : Qbar) = 1) :
    padicValRat 13 r = 0 := by
  by_cases hr : r = 0
  · subst hr; simp
  rw [v13_rat_eq_pow r hr] at hv
  set k := padicValRat 13 r
  by_contra hk
  have hlt1 := v13_thirteen_lt_one
  have hpos := zero_lt_iff.mpr v13_thirteen_ne_zero
  rcases lt_or_gt_of_ne hk with hneg | hpos_k
  · have hlt : (1 : O13.ValueGroup) < v13 (13 : Qbar) ^ k := by
      have h1 : v13 (13 : Qbar) ^ (-k) < 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hmpos : 0 < m := by omega
        rw [hm, zpow_natCast]
        exact pow_lt_one₀ (le_of_lt hpos) hlt1 (Nat.ne_of_gt hmpos)
      have hinv : v13 (13 : Qbar) ^ k = (v13 (13 : Qbar) ^ (-k))⁻¹ := by
        rw [zpow_neg, inv_inv]
      rw [hinv]
      exact (one_lt_inv₀ (zpow_pos hpos (-k))).mpr h1
    rw [hv] at hlt; exact lt_irrefl _ hlt
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos_k)
    have hmpos : 0 < m := by omega
    have hlt : v13 (13 : Qbar) ^ k < 1 := by
      rw [hm, zpow_natCast]
      exact pow_lt_one₀ (le_of_lt hpos) hlt1 (Nat.ne_of_gt hmpos)
    rw [hv] at hlt; exact lt_irrefl _ hlt

/-- `k13` is infinite: for every `n ≥ 1`, `X^(13^n - 1) - 1` has `13^n - 1` distinct roots in `Qbar`,
all units in `O13` with pairwise distinct images in `k13`. -/
instance infinite_k13 : Infinite k13 := by
  refine Infinite.of_not_fintype fun hfin => ?_
  have := hfin
  set N := Fintype.card k13
  let m : ℕ := 13 ^ (N + 1) - 1
  have hm_gt : N < m := by
    have hpow : N + 2 ≤ 13 ^ (N + 1) := by
      induction N with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    omega
  have hm_pos : 0 < m := by omega
  have hm_cop : ¬ (13 ∣ m) := by
    intro hdvd
    have h1 : 13 ∣ 13 ^ (N + 1) := dvd_pow_self 13 (Nat.succ_ne_zero N)
    have hsub : 13 ^ (N + 1) - m = 1 := by
      have : 1 ≤ 13 ^ (N + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hdvd1 : 13 ∣ 1 := hsub ▸ Nat.dvd_sub h1 hdvd
    omega
  let P : Polynomial Qbar := Polynomial.X ^ m - Polynomial.C 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hm_pos)
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C (a := (1 : Qbar))
  have hP_sep : P.Separable :=
    Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast (Nat.ne_of_gt hm_pos)) one_ne_zero
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hcard_roots : P.roots.card = m := by
    rw [← hP_splits.natDegree_eq_card_roots, hP_deg]
  have hroot_mem : ∀ α ∈ P.roots, α ∈ O13 := by
    intro α hα
    have hpow : α ^ m = 1 := by
      have hev := (Polynomial.mem_roots hP_monic.ne_zero).mp hα
      simpa [P, sub_eq_zero] using hev
    have hvpow : v13 α ^ m = 1 := by rw [← map_pow, hpow, map_one]
    rw [← O13.valuation_le_one_iff]
    by_contra hgt; push Not at hgt
    have hgt1 : (1 : O13.ValueGroup) < v13 α ^ m := one_lt_pow₀ hgt (Nat.ne_of_gt hm_pos)
    rw [hvpow] at hgt1; exact lt_irrefl _ hgt1
  let Pk : Polynomial k13 := Polynomial.X ^ m - Polynomial.C 1
  have hPk_sep : Pk.Separable :=
    Polynomial.separable_X_pow_sub_C 1 (by
      intro h0
      have hd := (CharP.cast_eq_zero_iff k13 13 m).mp h0
      exact hm_cop hd) one_ne_zero
  have hP_prod : P = (P.roots.map fun α => Polynomial.X - Polynomial.C α).prod :=
    hP_splits.eq_prod_roots_of_monic hP_monic
  let PO : Polynomial O13 := Polynomial.X ^ m - Polynomial.C 1
  have hPO_eq : PO = (P.roots.attach.map fun α =>
      Polynomial.X - Polynomial.C (⟨α.1, hroot_mem α.1 α.2⟩ : O13)).prod := by
    apply Polynomial.map_injective O13.subtype Subtype.val_injective
    have hL : PO.map O13.subtype = P := by simp [PO, P]
    rw [hL]
    conv_lhs => rw [hP_prod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    conv_lhs => rw [← Multiset.attach_map_val P.roots, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp
  have hPk_eq : Pk = (P.roots.attach.map fun α =>
      Polynomial.X - Polynomial.C (ψ13 ⟨α.1, hroot_mem α.1 α.2⟩)).prod := by
    have h1 := congrArg (Polynomial.map ψ13) hPO_eq
    have hL : PO.map ψ13 = Pk := by simp [PO, Pk]
    rw [hL, Polynomial.map_multiset_prod, Multiset.map_map] at h1
    rw [h1]
    congr 1
    exact Multiset.map_congr rfl fun α _ => by simp
  have hnodup_k : (P.roots.attach.map fun α => ψ13 ⟨α.1, hroot_mem α.1 α.2⟩).Nodup := by
    have hroots_k : Pk.roots = P.roots.attach.map fun α => ψ13 ⟨α.1, hroot_mem α.1 α.2⟩ := by
      rw [hPk_eq]
      have h0not : (0 : Polynomial k13) ∉ P.roots.attach.map fun α =>
          Polynomial.X - Polynomial.C (ψ13 ⟨α.1, hroot_mem α.1 α.2⟩) := by
        intro h; rcases Multiset.mem_map.mp h with ⟨α, _, hα⟩
        exact Polynomial.X_sub_C_ne_zero _ hα
      rw [Polynomial.roots_multiset_prod _ h0not, Multiset.bind_map]
      simp [Polynomial.roots_X_sub_C]
    rw [← hroots_k]
    exact Polynomial.nodup_roots hPk_sep
  have hcard_le : m ≤ N := by
    have hle : (P.roots.attach.map fun α => ψ13 ⟨α.1, hroot_mem α.1 α.2⟩) ≤
        (Finset.univ : Finset k13).val :=
      (Multiset.le_iff_subset hnodup_k).mpr fun x _ => Finset.mem_univ x
    have hc := Multiset.card_le_card hle
    simp only [Multiset.card_map, Multiset.card_attach, hcard_roots, Finset.card_val] at hc
    exact hc
  omega

/-! ## Section 2: Canonical `13`-Adic Point Reduction `redPt13`, `S13_pt`, `redPts13` -/

/-- Primitive `O13`-coordinate representative of `P : QfPoint Qbar`. -/
structure PrimPt13 (P : QfPoint Qbar) where
  x : O13
  y : O13
  z : O13
  hQ : qfPoly x y z = 0
  hred : ψ13 x ≠ 0 ∨ ψ13 y ≠ 0 ∨ ψ13 z ≠ 0
  hneK : (x : Qbar) ≠ 0 ∨ (y : Qbar) ≠ 0 ∨ (z : Qbar) ≠ 0
  hQK : qfPoly (x : Qbar) (y : Qbar) (z : Qbar) = 0
  hP : P = mkPt (x : Qbar) (y : Qbar) (z : Qbar) hneK hQK

/-- Every `P : QfPoint Qbar` admits a primitive `O13`-coordinate lift. -/
theorem exists_primPt13 (P : QfPoint Qbar) : Nonempty (PrimPt13 P) := by
  induction P using Quotient.inductionOn with
  | h t =>
    set M := max (v13 t.x) (max (v13 t.y) (v13 t.z)) with hM_def
    have hM_pos : 0 < M := by
      rcases t.hne with hx | hy | hz
      · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v13).mpr hx)) (le_max_left _ _)
      · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v13).mpr hy))
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v13).mpr hz))
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have hex_c : ∃ c : Qbar, c ≠ 0 ∧ v13 c = M ∧ (c = t.x ∨ c = t.y ∨ c = t.z) := by
      rcases max_choice (v13 t.x) (max (v13 t.y) (v13 t.z)) with h1 | h2
      · refine ⟨t.x, ?_, h1.symm.trans hM_def.symm, Or.inl rfl⟩
        intro h0; rw [h0, map_zero] at h1; rw [hM_def, h0, map_zero, h1] at hM_pos; exact lt_irrefl _ hM_pos
      · rcases max_choice (v13 t.y) (v13 t.z) with h3 | h4
        · refine ⟨t.y, ?_, (h2.trans h3).symm.trans hM_def.symm, Or.inr (Or.inl rfl)⟩
          intro h0; rw [h0, map_zero] at h3; rw [hM_def, h2, h0, map_zero, h3] at hM_pos; exact lt_irrefl _ hM_pos
        · refine ⟨t.z, ?_, (h2.trans h4).symm.trans hM_def.symm, Or.inr (Or.inr rfl)⟩
          intro h0; rw [h0, map_zero] at h4; rw [hM_def, h2, h0, map_zero, h4] at hM_pos; exact lt_irrefl _ hM_pos
    rcases hex_c with ⟨c, hc0, hvc, hcc⟩
    have hx_mem : c⁻¹ * t.x ∈ O13 := by
      rw [← O13.valuation_le_one_iff, map_mul, map_inv₀, hvc]
      exact (inv_mul_le_one₀ hM_pos).mpr (le_max_left _ _)
    have hy_mem : c⁻¹ * t.y ∈ O13 := by
      rw [← O13.valuation_le_one_iff, map_mul, map_inv₀, hvc]
      exact (inv_mul_le_one₀ hM_pos).mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    have hz_mem : c⁻¹ * t.z ∈ O13 := by
      rw [← O13.valuation_le_one_iff, map_mul, map_inv₀, hvc]
      exact (inv_mul_le_one₀ hM_pos).mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    let x : O13 := ⟨c⁻¹ * t.x, hx_mem⟩
    let y : O13 := ⟨c⁻¹ * t.y, hy_mem⟩
    let z : O13 := ⟨c⁻¹ * t.z, hz_mem⟩
    have hQ : qfPoly x y z = 0 := by
      apply Subtype.ext
      change qfPoly (c⁻¹ * t.x) (c⁻¹ * t.y) (c⁻¹ * t.z) = 0
      rw [qfPoly_homog, t.hQ, mul_zero]
    have hred : ψ13 x ≠ 0 ∨ ψ13 y ≠ 0 ∨ ψ13 z ≠ 0 := by
      rcases hcc with rfl | rfl | rfl
      · left; rw [show x = 1 from Subtype.ext (inv_mul_cancel₀ hc0), map_one]; exact one_ne_zero
      · right; left; rw [show y = 1 from Subtype.ext (inv_mul_cancel₀ hc0), map_one]; exact one_ne_zero
      · right; right; rw [show z = 1 from Subtype.ext (inv_mul_cancel₀ hc0), map_one]; exact one_ne_zero
    have hneK : (x : Qbar) ≠ 0 ∨ (y : Qbar) ≠ 0 ∨ (z : Qbar) ≠ 0 := by
      rcases hred with h | h | h
      · exact Or.inl fun h0 => h (by rw [show x = 0 from Subtype.ext h0, map_zero])
      · exact Or.inr (Or.inl fun h0 => h (by rw [show y = 0 from Subtype.ext h0, map_zero]))
      · exact Or.inr (Or.inr fun h0 => h (by rw [show z = 0 from Subtype.ext h0, map_zero]))
    have hQK : qfPoly (x : Qbar) (y : Qbar) (z : Qbar) = 0 := by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQ
    exact ⟨⟨x, y, z, hQ, hred, hneK, hQK, Quotient.sound ⟨c, hc0,
      by change t.x = c * (c⁻¹ * t.x); rw [mul_inv_cancel_left₀ hc0],
      by change t.y = c * (c⁻¹ * t.y); rw [mul_inv_cancel_left₀ hc0],
      by change t.z = c * (c⁻¹ * t.z); rw [mul_inv_cancel_left₀ hc0]⟩⟩⟩

theorem exists_primitive_pt_O13 (P : QfPoint Qbar) :
    ∃ (x y z : O13) (hQ : qfPoly x y z = 0) (hred : ψ13 x ≠ 0 ∨ ψ13 y ≠ 0 ∨ ψ13 z ≠ 0),
      P = mkPt (x : Qbar) (y : Qbar) (z : Qbar)
        (by rcases hred with h | h | h
            · exact Or.inl fun h0 => h (by rw [show x = 0 from Subtype.ext h0, map_zero])
            · exact Or.inr (Or.inl fun h0 => h (by rw [show y = 0 from Subtype.ext h0, map_zero]))
            · exact Or.inr (Or.inr fun h0 => h (by rw [show z = 0 from Subtype.ext h0, map_zero])))
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQ) := by
  obtain ⟨p⟩ := exists_primPt13 P
  exact ⟨p.x, p.y, p.z, p.hQ, p.hred, p.hP⟩

/-- Canonical `13`-adic reduction of a point `P : QfPoint Qbar` to `QfPoint k13`. -/
noncomputable def redPt13 (P : QfPoint Qbar) : QfPoint k13 :=
  let p := Classical.choice (exists_primPt13 P)
  mkPt (ψ13 p.x) (ψ13 p.y) (ψ13 p.z) p.hred
    (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 p.hQ)

/-- Independence of `redPt13` from the choice of primitive `O13`-coordinate lift. -/
theorem redPt13_mkPt_primitive {x y z : O13} (hQ : qfPoly x y z = 0)
    (hred : ψ13 x ≠ 0 ∨ ψ13 y ≠ 0 ∨ ψ13 z ≠ 0)
    {hneK : (x : Qbar) ≠ 0 ∨ (y : Qbar) ≠ 0 ∨ (z : Qbar) ≠ 0}
    {hQK : qfPoly (x : Qbar) (y : Qbar) (z : Qbar) = 0} :
    redPt13 (mkPt (x : Qbar) (y : Qbar) (z : Qbar) hneK hQK) =
      mkPt (ψ13 x) (ψ13 y) (ψ13 z) hred
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQ) := by
  unfold redPt13
  set p := Classical.choice (exists_primPt13 (mkPt (x : Qbar) (y : Qbar) (z : Qbar) hneK hQK))
  rcases mkPt_eq_iff.mp p.hP with ⟨c, hc0, hx, hy, hz⟩
  have hvc_eq : v13 c = 1 := by
    have hmax1 : ∀ a b e : O13, ψ13 a ≠ 0 ∨ ψ13 b ≠ 0 ∨ ψ13 e ≠ 0 →
        max (v13 (a : Qbar)) (max (v13 (b : Qbar)) (v13 (e : Qbar))) = 1 := by
      intro a b e hr
      have ha : v13 (a : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr a.2
      have hb : v13 (b : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr b.2
      have he : v13 (e : Qbar) ≤ 1 := (O13.valuation_le_one_iff _).mpr e.2
      refine le_antisymm (max_le ha (max_le hb he)) ?_
      rcases hr with h | h | h
      · rw [← (isUnit_O13_iff_v13_eq_one a).mp ((isUnit_O13_iff_ψ13_ne_zero a).mpr h)]; exact le_max_left _ _
      · rw [← (isUnit_O13_iff_v13_eq_one b).mp ((isUnit_O13_iff_ψ13_ne_zero b).mpr h)]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [← (isUnit_O13_iff_v13_eq_one e).mp ((isUnit_O13_iff_ψ13_ne_zero e).mpr h)]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hm1 := hmax1 x y z hred
    have hm2 := hmax1 p.x p.y p.z p.hred
    have hscale : max (v13 (x : Qbar)) (max (v13 (y : Qbar)) (v13 (z : Qbar))) =
        v13 c * max (v13 (p.x : Qbar)) (max (v13 (p.y : Qbar)) (v13 (p.z : Qbar))) := by
      have hx' : v13 (x : Qbar) = v13 c * v13 (p.x : Qbar) := by rw [← map_mul, ← hx]
      have hy' : v13 (y : Qbar) = v13 c * v13 (p.y : Qbar) := by rw [← map_mul, ← hy]
      have hz' : v13 (z : Qbar) = v13 c * v13 (p.z : Qbar) := by rw [← map_mul, ← hz]
      have hmul_max : ∀ a b : O13.ValueGroup, max (v13 c * a) (v13 c * b) = v13 c * max a b := by
        intro a b; rcases le_total a b with h | h
        · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
        · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
      rw [hx', hy', hz', hmul_max, hmul_max]
    rw [hm1, hm2, mul_one] at hscale
    exact hscale.symm
  have hc_mem : c ∈ O13 := (O13.valuation_le_one_iff c).mp (le_of_eq hvc_eq)
  let cO : O13 := ⟨c, hc_mem⟩
  have hψc : ψ13 cO ≠ 0 := (isUnit_O13_iff_ψ13_ne_zero cO).mp ((isUnit_O13_iff_v13_eq_one cO).mpr hvc_eq)
  apply mkPt_eq_iff.mpr
  refine ⟨(ψ13 cO)⁻¹, inv_ne_zero hψc, ?_, ?_, ?_⟩
  · have h1 : ψ13 x = ψ13 cO * ψ13 p.x := by rw [← map_mul]; exact congrArg ψ13 (Subtype.ext hx)
    rw [h1, inv_mul_cancel_left₀ hψc]
  · have h1 : ψ13 y = ψ13 cO * ψ13 p.y := by rw [← map_mul]; exact congrArg ψ13 (Subtype.ext hy)
    rw [h1, inv_mul_cancel_left₀ hψc]
  · have h1 : ψ13 z = ψ13 cO * ψ13 p.z := by rw [← map_mul]; exact congrArg ψ13 (Subtype.ext hz)
    rw [h1, inv_mul_cancel_left₀ hψc]

/-- The unique singular point `S₁₃ = (6 : 11 : 1)` of `Q_f` over `k13`. -/
noncomputable def S13_pt : QfPoint k13 :=
  mkPt (6 : k13) 11 1 (Or.inr (Or.inr one_ne_zero)) (by
    have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
    unfold qfPoly; linear_combination 305 * h13)

/-- Every place of `Q_f / Qbar` is `ptPlace` of a unique point in `QfPoint Qbar`. -/
noncomputable def ptOfPlaceQbar (v : Place Qbar) : QfPoint Qbar :=
  Classical.choose (Stage3.exists_ptPlace_of_isAlgClosed v)

theorem ptPlace_ptOfPlaceQbar (v : Place Qbar) : ptPlace (ptOfPlaceQbar v) = v :=
  Classical.choose_spec (Stage3.exists_ptPlace_of_isAlgClosed v)

theorem ptOfPlaceQbar_ptPlace (P : QfPoint Qbar) : ptOfPlaceQbar (ptPlace P) = P :=
  ptPlace_injective Qbar (ptPlace_ptOfPlaceQbar (ptPlace P))

/-- The finite set of `13`-adic reductions in `QfPoint k13` of all geometric points in the support
of `D : Stage2.Div ℚ` (counted without cancellation between `D_+` and `D_-`). -/
noncomputable def redPts13 (D : Stage2.Div ℚ) : Finset (QfPoint k13) :=
  ((mapDiv (Rat.castHom Qbar) (divPosPart D + divNegPart D)).support).image
    (fun v => redPt13 (ptOfPlaceQbar v))

/-- A `ℚ`-divisor `D` is smooth at `13` if none of its geometric points reduces to `S₁₃ = (6 : 11 : 1)`. -/
def SmoothAt13 (D : Stage2.Div ℚ) : Prop :=
  S13_pt ∉ redPts13 D

/-- Two `ℚ`-divisors have disjoint `13`-adic reductions if their geometric reduction sets are disjoint. -/
def DisjRed13 (D E : Stage2.Div ℚ) : Prop :=
  Disjoint (redPts13 D) (redPts13 E)

theorem redPts13_zero : redPts13 (0 : Stage2.Div ℚ) = ∅ := by
  simp [redPts13, divPosPart, divNegPart]

theorem redPts13_neg (D : Stage2.Div ℚ) : redPts13 (-D) = redPts13 D := by
  have h : divPosPart (-D) + divNegPart (-D) = divPosPart D + divNegPart D := by
    ext v; simp only [Finsupp.add_apply, divPosPart, divNegPart, Finsupp.mapRange_apply,
      Finsupp.neg_apply]; omega
  simp [redPts13, h]

theorem redPts13_add_subset (D E : Stage2.Div ℚ) :
    redPts13 (D + E) ⊆ redPts13 D ∪ redPts13 E := by
  have hle : divPosPart (D + E) + divNegPart (D + E) ≤
      (divPosPart D + divNegPart D) + (divPosPart E + divNegPart E) := by
    intro v; simp only [Finsupp.add_apply, divPosPart, divNegPart, Finsupp.mapRange_apply]; omega
  have hnn : 0 ≤ divPosPart (D + E) + divNegPart (D + E) := add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)
  have hDnn : 0 ≤ divPosPart D + divNegPart D := add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)
  have hEnn : 0 ≤ divPosPart E + divNegPart E := add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)
  have hmap_le : mapDiv (Rat.castHom Qbar) (divPosPart (D + E) + divNegPart (D + E)) ≤
      mapDiv (Rat.castHom Qbar) (divPosPart D + divNegPart D) +
      mapDiv (Rat.castHom Qbar) (divPosPart E + divNegPart E) := by
    rw [← map_add]
    have hsub := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr hle)
    rw [map_sub] at hsub; exact sub_nonneg.mp hsub
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
  rw [Finset.mem_union]
  have hv_ne := Finsupp.mem_support_iff.mp hv
  have hv_nn := mapDiv_nonneg (Rat.castHom Qbar) hnn v
  have hv_Dnn := mapDiv_nonneg (Rat.castHom Qbar) hDnn v
  have hv_Enn := mapDiv_nonneg (Rat.castHom Qbar) hEnn v
  have hv_le := hmap_le v
  simp only [Finsupp.zero_apply, Finsupp.add_apply] at hv_nn hv_Dnn hv_Enn hv_le
  by_cases hD0 : mapDiv (Rat.castHom Qbar) (divPosPart D + divNegPart D) v = 0
  · right; exact Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr (by omega), rfl⟩
  · left; exact Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr hD0, rfl⟩

theorem redPts13_of_nonneg {D : Stage2.Div ℚ} (hD : 0 ≤ D) :
    redPts13 D = ((mapDiv (Rat.castHom Qbar) D).support).image (fun v => redPt13 (ptOfPlaceQbar v)) := by
  have h : divPosPart D + divNegPart D = D := by
    ext v; have hv := hD v; simp only [Finsupp.add_apply, divPosPart, divNegPart,
      Finsupp.mapRange_apply, Finsupp.zero_apply] at hv ⊢; omega
  simp [redPts13, h]

theorem mem_redPts13_of_support {D : Stage2.Div ℚ} {v : Place Qbar}
    (hv : v ∈ (mapDiv (Rat.castHom Qbar) D).support) :
    redPt13 (ptOfPlaceQbar v) ∈ redPts13 D := by
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  have hsub : mapDiv (Rat.castHom Qbar) D =
      mapDiv (Rat.castHom Qbar) (divPosPart D) - mapDiv (Rat.castHom Qbar) (divNegPart D) := by
    conv_lhs => rw [← divPosPart_sub_divNegPart D, map_sub]
  rw [hsub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
  rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hp := mapDiv_nonneg (Rat.castHom Qbar) (divPosPart_nonneg D) v
  have hn := mapDiv_nonneg (Rat.castHom Qbar) (divNegPart_nonneg D) v
  simp only [Finsupp.zero_apply] at hp hn; omega

theorem disjoint_of_disjRed13 {D E : Stage2.Div ℚ} (h : DisjRed13 D E) :
    Disjoint D.support E.support := by
  rw [Finset.disjoint_left]; intro u huD huE
  have hu_pos : ∀ {X : Stage2.Div ℚ}, u ∈ X.support →
      Finsupp.single u (1 : ℤ) ≤ divPosPart X + divNegPart X := fun {X} huX x => by
    by_cases hx : x = u
    · subst hx; have hne := Finsupp.mem_support_iff.mp huX
      simp only [Finsupp.single_eq_same, Finsupp.add_apply, divPosPart, divNegPart,
        Finsupp.mapRange_apply]; omega
    · simp only [Finsupp.add_apply, divPosPart, divNegPart, Finsupp.mapRange_apply]
      rw [Finsupp.single_eq_of_ne hx]
      omega
  have hdeg : degDiv (mapDiv (Rat.castHom Qbar) (Finsupp.single u 1)) = (placeDeg u : ℤ) := by
    rw [degDiv_mapDiv, degDiv_single]; ring
  have hne0 : mapDiv (Rat.castHom Qbar) (Finsupp.single u 1) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdeg; have := placeDeg_pos u; omega
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hv_pos : 0 < mapDiv (Rat.castHom Qbar) (Finsupp.single u 1) v :=
    lt_of_le_of_ne (mapDiv_nonneg (Rat.castHom Qbar) (Finsupp.single_nonneg.mpr (by norm_num)) v)
      (Ne.symm (Finsupp.mem_support_iff.mp hv))
  have hmono : ∀ {X Y : Stage2.Div ℚ}, X ≤ Y →
      mapDiv (Rat.castHom Qbar) X ≤ mapDiv (Rat.castHom Qbar) Y := fun hle => by
    have hnn := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr hle)
    rw [map_sub] at hnn; exact sub_nonneg.mp hnn
  have hvD : v ∈ (mapDiv (Rat.castHom Qbar) (divPosPart D + divNegPart D)).support :=
    Finsupp.mem_support_iff.mpr (by have := hmono (hu_pos huD) v; omega)
  have hvE : v ∈ (mapDiv (Rat.castHom Qbar) (divPosPart E + divNegPart E)).support :=
    Finsupp.mem_support_iff.mpr (by have := hmono (hu_pos huE) v; omega)
  exact Finset.disjoint_left.mp h (Finset.mem_image.mpr ⟨v, hvD, rfl⟩)
    (Finset.mem_image.mpr ⟨v, hvE, rfl⟩)

/-! ## Section 3: Evaluating Homogeneous Forms on `QfPoint`, Finiteness of Zeros over `k13` -/

/-- Well-defined vanishing predicate for `A : V d F` at a projective point `P : QfPoint F`. -/
def evalVZero {d : ℕ} {F : Type*} [Field F] (A : V d F) (P : QfPoint F) : Prop :=
  Quotient.liftOn P (fun t => evalV d A t.x t.y t.z = 0) (fun t1 t2 ⟨c, hc0, hx, hy, hz⟩ => by
    have hh : evalV d A t1.x t1.y t1.z = c ^ d * evalV d A t2.x t2.y t2.z := by
      rw [hx, hy, hz]
      simp only [evalV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdeg := m.2.1
      calc A m * (c * t2.x) ^ m.1.1 * (c * t2.y) ^ m.1.2.1 * (c * t2.z) ^ m.1.2.2
          = c ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (A m * t2.x ^ m.1.1 * t2.y ^ m.1.2.1 * t2.z ^ m.1.2.2) := by
              rw [pow_add, pow_add]; ring
        _ = c ^ d * (A m * t2.x ^ m.1.1 * t2.y ^ m.1.2.1 * t2.z ^ m.1.2.2) := by rw [hdeg]
    exact propext ⟨fun h => (mul_eq_zero.mp (hh ▸ h)).resolve_left (pow_ne_zero d hc0),
      fun h => by rw [hh, h, mul_zero]⟩)

theorem evalVZero_mkPt {d : ℕ} {F : Type*} [Field F] (A : V d F) {x y z : F}
    {hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0} {hQ : qfPoly x y z = 0} :
    evalVZero A (mkPt x y z hne hQ) ↔ evalV d A x y z = 0 :=
  Iff.rfl

theorem evalVZero_redPt13_of_evalVZero {d : ℕ} (A : V d O13) {P : QfPoint Qbar}
    (h0 : evalVZero (mapV d O13.subtype A) P) :
    evalVZero (mapV d ψ13 A) (redPt13 P) := by
  obtain ⟨x, y, z, hQ, hred, rfl⟩ := exists_primitive_pt_O13 P
  rw [redPt13_mkPt_primitive hQ hred, evalVZero_mkPt]
  rw [evalVZero_mkPt] at h0
  have hO : evalV d A x y z = 0 := by
    apply Subtype.ext
    simpa [evalV, mapV, map_sum, map_mul, map_pow] using h0
  have h1 := congrArg ψ13 hO
  simpa [evalV, mapV, map_sum, map_mul, map_pow] using h1

/-- If `ptPlace P ∈ (divHom d A hA).support`, then `evalVZero A P`. -/
theorem evalVZero_of_ptPlace_mem_divHom {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A : V d F} (hA : A ≠ 0) {P : QfPoint F}
    (hmem : ptPlace P ∈ (divHom d A hA).support) :
    evalVZero A P := by
  induction P using Quotient.inductionOn with
  | h t =>
    change evalV d A t.x t.y t.z = 0
    have hpos : 0 < divHom d A hA (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) :=
      lt_of_le_of_ne (divHom_nonneg d A hA _) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
    exact (divHom_ptPlace_pos_iff d A hA t.x t.y t.z t.hne t.hQ).mp hpos

/-- Converse: if `evalVZero A P`, then `ptPlace P ∈ (divHom d A hA).support`. -/
theorem ptPlace_mem_divHom_of_evalVZero {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A : V d F} (hA : A ≠ 0) {P : QfPoint F} (h0 : evalVZero A P) :
    ptPlace P ∈ (divHom d A hA).support := by
  induction P using Quotient.inductionOn with
  | h t =>
    have h0' : evalV d A t.x t.y t.z = 0 := h0
    have hpos := (divHom_ptPlace_pos_iff d A hA t.x t.y t.z t.hne t.hQ).mpr h0'
    exact Finsupp.mem_support_iff.mpr (ne_of_gt hpos)

/-- **Finiteness of Zeros on `Q_f(k13)`**: any nonzero `A_bar : V d k13` vanishes at only finitely
many points of `QfPoint k13`. -/
theorem finite_zeros_evalV_k13 {d : ℕ} {A_bar : V d k13} (hA : A_bar ≠ 0) :
    Set.Finite { P : QfPoint k13 | evalVZero A_bar P } := by
  let a0 : QfAffRing k13 := toAffFunc d A_bar
  have ha0_ne : a0 ≠ 0 := fun h0 => hA (toFuncField_injective d (by
    rw [map_zero]
    change algebraMap (QfAffRing k13) (QfFuncField k13) a0 = 0
    rw [h0, map_zero]))
  let pb := AdjoinRoot.powerBasis' (qfPolyY_monic k13)
  let M : Matrix (Fin pb.dim) (Fin pb.dim) (Polynomial k13) :=
    Algebra.leftMulMatrix pb.basis a0
  let N : Polynomial k13 := M.det
  have hN_dvd_a0 : ∃ y : QfAffRing k13, a0 * y = algebraMap (Polynomial k13) (QfAffRing k13) N := by
    let y : QfAffRing k13 := pb.basis.equivFun.symm (M.adjugate.mulVec (pb.basis.repr 1))
    refine ⟨y, pb.basis.repr.injective ?_⟩
    have h1 : (pb.basis.repr (a0 * y) : Fin pb.dim → Polynomial k13) =
        M.mulVec (pb.basis.repr y) := (Algebra.leftMulMatrix_mulVec_repr pb.basis a0 y).symm
    have h2 : (pb.basis.repr y : Fin pb.dim → Polynomial k13) =
        M.adjugate.mulVec (pb.basis.repr 1) := by
      exact pb.basis.equivFun.apply_symm_apply _
    ext i
    have h3 := congrFun h1 i
    rw [h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
    rw [h3, Algebra.algebraMap_eq_smul_one, map_smul]
    rfl
  have hN_ne : N ≠ 0 := by
    intro hN0
    let φ : Polynomial k13 →+* RatFunc k13 := algebraMap (Polynomial k13) (RatFunc k13)
    have hMK_det : (M.map φ).det = 0 := by
      change (φ.mapMatrix M).det = 0
      rw [← φ.map_det M, show M.det = N from rfl, hN0, map_zero]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMK_det
    let D : Polynomial k13 := ∏ j : Fin pb.dim, (v j).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (v j)
    let w : Fin pb.dim → Polynomial k13 := fun j =>
      (v j).num * ∏ k ∈ Finset.univ.erase j, (v k).denom
    have hw_cast : ∀ j, φ (w j) = φ D * v j := by
      intro j
      have hDj : D = (v j).denom * ∏ k ∈ Finset.univ.erase j, (v k).denom :=
        (Finset.mul_prod_erase Finset.univ (fun k => (v k).denom) (Finset.mem_univ j)).symm
      have hden_ne : φ (v j).denom ≠ 0 := fun h0 =>
        RatFunc.denom_ne_zero (v j) (IsFractionRing.injective (Polynomial k13) (RatFunc k13)
          (by rwa [map_zero]))
      have hnum : φ (v j).denom * v j = φ (v j).num := by
        rw [mul_comm, ← eq_div_iff hden_ne]
        exact (RatFunc.num_div_denom (v j)).symm
      change φ ((v j).num * ∏ k ∈ Finset.univ.erase j, (v k).denom) = φ D * v j
      rw [hDj, map_mul, map_mul]
      calc φ (v j).num * φ (∏ k ∈ Finset.univ.erase j, (v k).denom)
          = (φ (v j).denom * v j) * φ (∏ k ∈ Finset.univ.erase j, (v k).denom) := by rw [hnum]
        _ = φ (v j).denom * φ (∏ k ∈ Finset.univ.erase j, (v k).denom) * v j := by ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne; funext j
      have h1 := hw_cast j
      rw [hw0, Pi.zero_apply, map_zero] at h1
      have hφD : φ D ≠ 0 := fun h0 =>
        hD_ne (IsFractionRing.injective (Polynomial k13) (RatFunc k13) (by rwa [map_zero]))
      exact (mul_eq_zero.mp h1.symm).resolve_left hφD
    have hw_mul : M.mulVec w = 0 := by
      funext i
      apply IsFractionRing.injective (Polynomial k13) (RatFunc k13)
      rw [Pi.zero_apply, map_zero]
      change φ (∑ j, M i j * w j) = 0
      rw [map_sum]
      calc ∑ j, φ (M i j * w j)
          = ∑ j, φ (M i j) * (φ D * v j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [map_mul, hw_cast j]
        _ = φ D * ∑ j, (M.map φ) i j * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Matrix.map_apply]; ring
        _ = φ D * ((M.map φ).mulVec v i) := rfl
        _ = 0 := by rw [hv_mul, Pi.zero_apply, mul_zero]
    let x : QfAffRing k13 := pb.basis.equivFun.symm w
    have hx_ne : x ≠ 0 := fun hx0 => hw_ne (by
      have h1 := pb.basis.equivFun.apply_symm_apply w
      rw [show pb.basis.equivFun.symm w = x from rfl, hx0, map_zero] at h1
      exact h1.symm)
    have hax0 : a0 * x = 0 := by
      apply pb.basis.repr.injective
      rw [map_zero]
      apply Finsupp.ext; intro i
      have h1 := congrFun (Algebra.leftMulMatrix_mulVec_repr pb.basis a0 x).symm i
      have h2 : (pb.basis.repr x : Fin pb.dim → Polynomial k13) = w :=
        pb.basis.equivFun.apply_symm_apply w
      rw [h2, hw_mul] at h1
      exact h1
    have hK0 : algebraMap (QfAffRing k13) (QfFuncField k13) a0 *
        algebraMap (QfAffRing k13) (QfFuncField k13) x = 0 := by
      rw [← map_mul, hax0, map_zero]
    rcases mul_eq_zero.mp hK0 with h1 | h2
    · exact ha0_ne (affToFuncField_injective k13 (h1.trans (map_zero _).symm))
    · exact hx_ne (affToFuncField_injective k13 (h2.trans (map_zero _).symm))
  have hN_root : ∀ (a b : k13) (hQ : qfPoly a b 1 = 0), evalV d A_bar a b 1 = 0 →
      b ∈ N.roots.toFinset := by
    intro a b hQ hev
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hN_ne, Polynomial.IsRoot]
    rcases hN_dvd_a0 with ⟨y, hy⟩
    have h1 := congrArg (evAffPt a b hQ) hy
    rw [map_mul, evAffPt_toAffFunc, hev, zero_mul] at h1
    have h2 : evAffPt a b hQ (algebraMap (Polynomial k13) (QfAffRing k13) N) = Polynomial.eval b N := by
      change evAffPt a b hQ (AdjoinRoot.of (qfPolyY k13) N) = _
      simp [evAffPt]
    exact h2.symm.trans h1.symm
  let rootsA (b : k13) : Finset k13 :=
    ((qfPolyY k13).map (Polynomial.evalRingHom b)).roots.toFinset
  let affPairs : Finset (k13 × k13) :=
    N.roots.toFinset.biUnion fun b => (rootsA b).image fun a => (a, b)
  let F_aff : Finset (QfPoint k13) :=
    affPairs.biUnion fun ab =>
      if h : qfPoly ab.1 ab.2 1 = 0 then {mkAffPt ab.1 ab.2 h} else ∅
  let F_all : Finset (QfPoint k13) := {P0_pt k13, P1_pt k13, P2_pt k13} ∪ F_aff
  refine F_all.finite_toSet.subset fun P hP => ?_
  induction P using Quotient.inductionOn with
  | h t =>
    have hP' : evalV d A_bar t.x t.y t.z = 0 := hP
    change mkPt t.x t.y t.z t.hne t.hQ ∈ F_all
    rw [Finset.mem_union]
    by_cases hz : t.z = 0
    · left
      have hxy : t.x ≠ 0 ∨ t.y ≠ 0 := by
        rcases t.hne with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hz h
      rcases (qfPoly_z_eq_zero_iff hxy).mp (hz ▸ t.hQ) with
          ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩
      · have : mkPt t.x t.y t.z t.hne t.hQ = P0_pt k13 :=
          mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩
        simp [this]
      · have : mkPt t.x t.y t.z t.hne t.hQ = P1_pt k13 :=
          mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩
        simp [this]
      · have : mkPt t.x t.y t.z t.hne t.hQ = P2_pt k13 :=
          mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩
        simp [this]
    · right
      set a := t.z⁻¹ * t.x
      set b := t.z⁻¹ * t.y
      have hQab : qfPoly a b 1 = 0 := by
        have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
        rw [← h1, qfPoly_homog, t.hQ, mul_zero]
      have hpt : mkPt t.x t.y t.z t.hne t.hQ = mkAffPt a b hQab :=
        mkPt_eq_iff.mpr ⟨t.z, hz, (mul_inv_cancel_left₀ hz _).symm,
          (mul_inv_cancel_left₀ hz _).symm, by ring⟩
      have hev_ab : evalV d A_bar a b 1 = 0 := by
        have h1 : evalVZero A_bar (mkAffPt a b hQab) := by rw [← hpt]; exact hP'
        exact h1
      have hb_mem : b ∈ N.roots.toFinset := hN_root a b hQab hev_ab
      have ha_mem : a ∈ rootsA b := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots
          ((qfPolyY_monic k13).map (Polynomial.evalRingHom b)).ne_zero, Polynomial.IsRoot]
        simp only [qfPolyY, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom,
          Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat]
        rw [← hQab]; unfold qfPoly; ring
      rw [hpt, Finset.mem_biUnion]
      refine ⟨(a, b), Finset.mem_biUnion.mpr ⟨b, hb_mem, Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩⟩, ?_⟩
      simp [hQab]

/-! ## Section 4: Unique Mod-13 Singularity, `powV`, Linear Pencils, and Saturated Lattice -/

/-- Over `k13` (characteristic `13`), `S13_pt = (6 : 11 : 1)` is the UNIQUE singular point of `Q_f`:
every `P = mkPt x y z ≠ S13_pt` has `(qfDx x y z, qfDy x y z, qfDz x y z) ≠ (0, 0, 0)`. -/
theorem qf_smooth_mod13_of_ne_S13 {x y z : k13} {hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0}
    {hQ : qfPoly x y z = 0} (hneS : mkPt x y z hne hQ ≠ S13_pt) :
    qfDx x y z ≠ 0 ∨ qfDy x y z ≠ 0 ∨ qfDz x y z ≠ 0 := by
  by_contra h0
  push Not at h0
  rcases h0 with ⟨hdx, hdy, hdz⟩
  have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
  by_cases hz : z = 0
  · subst hz
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl h
    rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with
        ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩
    · have : c ^ 3 = 0 := by rw [hx, hy] at hdz; unfold qfDz at hdz; linear_combination hdz
      exact pow_ne_zero 3 hc this
    · have : c ^ 3 = 0 := by rw [hx, hy] at hdx; unfold qfDx at hdx; linear_combination hdx
      exact pow_ne_zero 3 hc this
    · have : c ^ 3 = 0 := by rw [hx, hy] at hdy; unfold qfDy at hdy; linear_combination hdy
      exact pow_ne_zero 3 hc this
  · set a := z⁻¹ * x
    set b := z⁻¹ * y
    have hQa : qfPoly a b 1 = 0 := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hdxa : qfDx a b 1 = 0 := by
      have : z ^ 3 * qfDx a b 1 = qfDx x y z := by
        unfold qfDx; simp only [a, b]; field_simp [hz]
      rw [hdx] at this; exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hz)
    have hdya : qfDy a b 1 = 0 := by
      have : z ^ 3 * qfDy a b 1 = qfDy x y z := by
        unfold qfDy; simp only [a, b]; field_simp [hz]
      rw [hdy] at this; exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hz)
    have hb6 : (b + 2) ^ 6 = 0 := by
      have hid : (-6 * a + 4 * b ^ 2 + 4 * b + 4) * qfPoly a b 1 +
          (2 * a ^ 2 - 2 * a * b ^ 2 - 4 * a * b + a + b ^ 3 - b ^ 2 + 2 * b - 3) * qfDx a b 1 +
          (-4 * a - 5 * b ^ 2 - 4 * b + 5) * qfDy a b 1 - (b + 2) ^ 6 =
          13 * (a ^ 3 + a ^ 2 * b ^ 3 - a ^ 2 * b ^ 2 - 3 * a ^ 2 - a * b ^ 4 - a * b ^ 3 +
            a * b ^ 2 + 3 * a - b ^ 5 - 4 * b ^ 4 - 14 * b ^ 3 - 18 * b ^ 2 - 14 * b - 6) := by
        unfold qfPoly qfDx qfDy; ring
      rw [hQa, hdxa, hdya, h13] at hid
      linear_combination -hid
    have hb : b = -2 := by
      have hb0 : b + 2 = 0 := eq_zero_of_pow_eq_zero hb6
      linear_combination hb0
    have ha : a = 6 := by
      have hcomb : 4 * qfDx a (-2) 1 - 3 * qfDy a (-2) 1 =
          6 * (a - 6) + 13 * (-8 * a + 1) := by
        unfold qfDx qfDy; ring
      rw [← hb, hdxa, hdya, h13] at hcomb
      have h6ne : (6 : k13) ≠ 0 := by
        intro h6
        have hd := (CharP.cast_eq_zero_iff k13 13 6).mp h6
        omega
      have ha6 : a - 6 = 0 := (mul_eq_zero.mp (by linear_combination -hcomb)).resolve_left h6ne
      linear_combination ha6
    have hb11 : b = 11 := by linear_combination hb - h13
    apply hneS
    apply mkPt_eq_iff.mpr
    refine ⟨z, hz, ?_, ?_, by ring⟩
    · rw [← ha]; simp [a, mul_inv_cancel_left₀ hz]
    · rw [← hb11]; simp [b, mul_inv_cancel_left₀ hz]

/-- `n`-fold `mulV` power of a linear form `L : V 1 R` in `V n R`. -/
def powV {R : Type*} [CommRing R] : (n : ℕ) → V 1 R → V n R
  | 0, _ => fun _ => 1
  | n + 1, L => castV (Nat.add_comm 1 n) (mulV 1 n L (powV n L))

theorem evalV_powV {R : Type*} [CommRing R] (n : ℕ) (L : V 1 R) {x y z : R} (hQ : qfPoly x y z = 0) :
    evalV n (powV n L) x y z = (evalV 1 L x y z) ^ n := by
  induction n with
  | zero =>
    simp only [powV, evalV, pow_zero]
    let m0 : ReducedMon 0 := ⟨(0, 0, 0), ⟨by simp, by simp⟩⟩
    rw [Finset.sum_eq_single m0]
    · simp [m0]
    · intro b _ hb
      exfalso; apply hb; apply Subtype.ext
      rcases b with ⟨⟨a, b', c⟩, ⟨hsum, _⟩⟩
      simp only at hsum
      have : a = 0 ∧ b' = 0 ∧ c = 0 := by omega
      simp [m0, this.1, this.2.1, this.2.2]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    simp only [powV]
    have hcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (v : V d1 R),
        evalV d2 (castV h v) x y z = evalV d1 v x y z := by
      intro d1 d2 h v; subst h; rfl
    rw [hcast, evalV_mulV 1 k L (powV k L) x y z hQ, ih, pow_succ']

theorem mapV_powV {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (L : V 1 R) :
    mapV n φ (powV n L) = powV n (mapV 1 φ L) := by
  induction n with
  | zero => ext m; simp [powV, mapV]
  | succ k ih =>
    simp only [powV]
    have hcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (v : V d1 R),
        mapV d2 φ (castV h v) = castV h (mapV d1 φ v) := by
      intro d1 d2 h v; subst h; rfl
    rw [hcast, mapV_mulV, ih]

theorem powV_ne_zero {F : Type*} [Field F] (n : ℕ) {L : V 1 F} (hL : L ≠ 0) :
    powV n L ≠ 0 := by
  induction n with
  | zero =>
    intro h0
    let m0 : ReducedMon 0 := ⟨(0, 0, 0), ⟨by simp, by simp⟩⟩
    have := congrFun h0 m0
    simp [powV] at this
  | succ k ih =>
    intro h0
    have h1 : mulV 1 k L (powV k L) = 0 := by
      have := congrArg (castV (Nat.add_comm 1 k)).symm h0
      simpa [powV] using this
    have h2 : toFuncField (1 + k) (mulV 1 k L (powV k L)) = 0 := by rw [h1, map_zero]
    rw [toFuncField_mulV] at h2
    rcases mul_eq_zero.mp h2 with hL0 | hk0
    · exact hL (toFuncField_injective 1 (hL0.trans (map_zero _).symm))
    · exact ih (toFuncField_injective k (hk0.trans (map_zero _).symm))

theorem divHom_congr {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A B : V d F} (h : A = B) (hA : A ≠ 0) (hB : B ≠ 0) :
    divHom d A hA = divHom d B hB := by
  subst h; rfl

theorem divHom_powV {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (n : ℕ) (L : V 1 F) (hL : L ≠ 0) :
    divHom n (powV n L) (powV_ne_zero n hL) = n • divHom 1 L hL := by
  induction n with
  | zero =>
    ext v
    have htf : toFuncField 0 (powV 0 L) = 1 := by
      change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 0 (powV 0 L)) = 1
      rw [toAffFunc_apply]
      let m0 : ReducedMon 0 := ⟨(0, 0, 0), ⟨by simp, by simp⟩⟩
      rw [Finset.sum_eq_single m0]
      · simp [powV, m0]
      · intro b _ hb; exfalso; apply hb; apply Subtype.ext
        rcases b with ⟨⟨a, b', c⟩, ⟨hsum, _⟩⟩
        simp only at hsum
        have : a = 0 ∧ b' = 0 ∧ c = 0 := by omega
        simp [m0, this.1, this.2.1, this.2.2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu : toFuncFieldUnit 0 (powV 0 L) (powV_ne_zero 0 hL) = 1 := Units.ext htf
    simp [divHom, hu, divFuncRaw_one]
  | succ k ih =>
    have hcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (v : V d1 F) (hv : v ≠ 0)
        (hcv : castV h v ≠ 0), divHom d2 (castV h v) hcv = divHom d1 v hv := by
      intro d1 d2 h v hv hcv; subst h; rfl
    have hmul_ne : mulV 1 k L (powV k L) ≠ 0 := fun h =>
      powV_ne_zero (k + 1) hL (by simp [powV, h])
    calc divHom (k + 1) (powV (k + 1) L) (powV_ne_zero (k + 1) hL)
        = divHom (k + 1) (castV (Nat.add_comm 1 k) (mulV 1 k L (powV k L)))
            (by simpa [powV] using powV_ne_zero (k + 1) hL) := rfl
      _ = divHom (1 + k) (mulV 1 k L (powV k L)) hmul_ne := hcast (Nat.add_comm 1 k) _ hmul_ne _
      _ = divHom 1 L hL + divHom k (powV k L) (powV_ne_zero k hL) :=
            divHom_mulV 1 k L (powV k L) hL (powV_ne_zero k hL) hmul_ne
      _ = (k + 1) • divHom 1 L hL := by rw [ih, succ_nsmul']

theorem mapV_linFormV1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c : R) :
    mapV 1 φ (linFormV1 a b c) = linFormV1 (φ a) (φ b) (φ c) := by
  simp [linFormV1, mapV_add, mapV_smul, mapV_monToV]

theorem linFormV1_ne_zero_iff {F : Type*} [Field F] (a b c : F) :
    linFormV1 a b c ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  constructor
  · intro hne
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl, rfl⟩
    apply hne; simp [linFormV1]
  · intro hne h0
    have hev : ∀ x y z : F, qfPoly x y z = 0 → a * x + b * y + c * z = 0 := by
      intro x y z hQ
      have := congrArg (fun v => evalV 1 v x y z) h0
      rw [evalV_linFormV1 a b c x y z hQ, evalV_zero] at this
      exact this
    have ha := hev 1 0 0 (by unfold qfPoly; ring)
    have hb := hev 0 1 0 (by unfold qfPoly; ring)
    have hc := hev 1 0 1 (by unfold qfPoly; ring)
    simp only [mul_one, mul_zero, add_zero, zero_add] at ha hb hc
    rcases hne with h | h | h
    · exact h ha
    · exact h hb
    · rw [ha, zero_add] at hc; exact h hc

/-- Given any finite set `S : Finset (QfPoint k13)`, there exists a primitive linear form
`L : V 1 O13` whose reduction mod `13` avoids every point in `S`. -/
theorem exists_linForm_avoiding_O13 (S : Finset (QfPoint k13)) :
    ∃ L : V 1 O13, mapV 1 ψ13 L ≠ 0 ∧ ∀ P ∈ S, ¬ evalVZero (mapV 1 ψ13 L) P := by
  let badPoly (P : QfPoint k13) : Polynomial k13 :=
    let t := Quotient.out P
    Polynomial.C t.x + Polynomial.C t.y * Polynomial.X + Polynomial.C t.z * Polynomial.X ^ 2
  have hbad_ne : ∀ P : QfPoint k13, badPoly P ≠ 0 := by
    intro P h0
    set t := Quotient.out P
    have hc0 := congrArg (fun p : Polynomial k13 => p.coeff 0) h0
    have hc1 := congrArg (fun p : Polynomial k13 => p.coeff 1) h0
    have hc2 := congrArg (fun p : Polynomial k13 => p.coeff 2) h0
    simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add, ↓reduceIte,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_right (by decide : (0 : ℕ) ≠ 2),
      ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at hc0 hc1 hc2
    rcases t.hne with hx | hy | hz
    · exact hx hc0
    · exact hy hc1
    · exact hz hc2
  let bad : Finset k13 := S.biUnion fun P => (badPoly P).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hψ_surj : Function.Surjective ψ13 := Ideal.Quotient.mk_surjective
  obtain ⟨tO, htO⟩ := hψ_surj t
  refine ⟨linFormV1 1 tO (tO ^ 2), ?_, ?_⟩
  · rw [mapV_linFormV1, map_one, map_pow, htO, linFormV1_ne_zero_iff]
    exact Or.inl one_ne_zero
  · intro P hPS hev
    rw [mapV_linFormV1, map_one, map_pow, htO] at hev
    have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
        (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
    rw [hPeq, evalVZero_mkPt, evalV_linFormV1 1 t (t ^ 2) _ _ _ (Quotient.out P).hQ] at hev
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P)).mpr ?_)⟩
    simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination hev

/-- Given `Q : QfPoint Qbar` and a finite set `S : Finset (QfPoint k13)` with `redPt13 Q ∉ S`,
there exists a primitive linear form `L : V 1 O13` vanishing at `Q` whose reduction mod `13`
avoids every point in `S`. -/
theorem exists_linForm_through_avoiding_O13 (Q : QfPoint Qbar) (S : Finset (QfPoint k13))
    (hQS : redPt13 Q ∉ S) :
    ∃ L : V 1 O13, mapV 1 ψ13 L ≠ 0 ∧ evalVZero (mapV 1 O13.subtype L) Q ∧
      ∀ P ∈ S, ¬ evalVZero (mapV 1 ψ13 L) P := by
  obtain ⟨p⟩ := exists_primPt13 Q
  rcases p with ⟨xQ, yQ, zQ, hQQ, hredQ, hneQ, hQQK, rfl⟩
  rw [redPt13_mkPt_primitive hQQ hredQ] at hQS
  have hQred : qfPoly (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQQ
  have hbuild : ∀ (a1 b1 c1 a2 b2 c2 : O13),
      a1 * xQ + b1 * yQ + c1 * zQ = 0 →
      a2 * xQ + b2 * yQ + c2 * zQ = 0 →
      (ψ13 a1 ≠ 0 ∨ ψ13 b1 ≠ 0 ∨ ψ13 c1 ≠ 0) →
      (∀ (x y z : k13), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        ψ13 a1 * x + ψ13 b1 * y + ψ13 c1 * z = 0 →
        ψ13 a2 * x + ψ13 b2 * y + ψ13 c2 * z = 0 →
        ∃ u : k13, u ≠ 0 ∧ x = u * ψ13 xQ ∧ y = u * ψ13 yQ ∧ z = u * ψ13 zQ) →
      ∃ L : V 1 O13, mapV 1 ψ13 L ≠ 0 ∧
        evalVZero (mapV 1 O13.subtype L) (mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK) ∧
        ∀ P ∈ S, ¬ evalVZero (mapV 1 ψ13 L) P := by
    intro a1 b1 c1 a2 b2 c2 hv1 hv2 h1ne hspan
    let badPoly (P : QfPoint k13) : Polynomial k13 :=
      let p := Quotient.out P
      Polynomial.C (ψ13 a1 * p.x + ψ13 b1 * p.y + ψ13 c1 * p.z) +
      Polynomial.C (ψ13 a2 * p.x + ψ13 b2 * p.y + ψ13 c2 * p.z) * Polynomial.X
    have hbad_ne : ∀ P ∈ S, badPoly P ≠ 0 := by
      intro P hPS h0
      set p := Quotient.out P
      have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
      have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
      simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add,
        ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
      obtain ⟨u, hu, hx, hy, hz⟩ := hspan p.x p.y p.z p.hne hc0 hc1
      have hPeq : mkPt (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) hredQ hQred = P := by
        rw [← Quotient.out_eq P]
        exact (mkPt_eq_iff.mpr ⟨u, hu, hx, hy, hz⟩).symm
      exact hQS (hPeq ▸ hPS)
    let zeroPoly : Polynomial k13 :=
      if ψ13 a1 ≠ 0 then Polynomial.C (ψ13 a1) + Polynomial.C (ψ13 a2) * Polynomial.X
      else if ψ13 b1 ≠ 0 then Polynomial.C (ψ13 b1) + Polynomial.C (ψ13 b2) * Polynomial.X
      else Polynomial.C (ψ13 c1) + Polynomial.C (ψ13 c2) * Polynomial.X
    have hzp_ne : zeroPoly ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
      dsimp only [zeroPoly] at hc0
      split_ifs at hc0 with ha hb
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
          mul_zero, add_zero, ↓reduceIte] at hc0
        exact ha hc0
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
          mul_zero, add_zero, ↓reduceIte] at hc0
        exact hb hc0
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
          mul_zero, add_zero, ↓reduceIte] at hc0
        exact ((h1ne.resolve_left ha).resolve_left hb) hc0
    let bad : Finset k13 := zeroPoly.roots.toFinset ∪ S.biUnion fun P => (badPoly P).roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have hψ_surj : Function.Surjective ψ13 := Ideal.Quotient.mk_surjective
    obtain ⟨tO, htO⟩ := hψ_surj t
    let L : V 1 O13 := linFormV1 (a1 + tO * a2) (b1 + tO * b2) (c1 + tO * c2)
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [mapV_linFormV1, linFormV1_ne_zero_iff]
      simp only [map_add, map_mul, htO]
      by_contra h0; push Not at h0; rcases h0 with ⟨h0a, h0b, h0c⟩
      apply ht; rw [Finset.mem_union]; left
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hzp_ne, Polynomial.IsRoot]
      dsimp only [zeroPoly]
      split_ifs with ha hb
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0a
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0b
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0c
    · rw [evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by
        simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQQ)]
      have hO : (a1 + tO * a2) * xQ + (b1 + tO * b2) * yQ + (c1 + tO * c2) * zQ = 0 := by
        linear_combination hv1 + tO * hv2
      simpa [map_add, map_mul] using congrArg O13.subtype hO
    · intro P hPS hev
      rw [mapV_linFormV1] at hev
      have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
          (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
      rw [hPeq, evalVZero_mkPt, evalV_linFormV1 _ _ _ _ _ _ (Quotient.out P).hQ] at hev
      simp only [map_add, map_mul, htO] at hev
      apply ht; rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]
      refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P hPS)).mpr ?_)⟩
      simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hev
  rcases hredQ with hxQ | hyQ | hzQ
  · exact hbuild (-yQ) xQ 0 (-zQ) 0 xQ (by ring) (by ring) (Or.inr (Or.inl hxQ)) fun x y z hne h1 h2 => by
      refine ⟨x * (ψ13 xQ)⁻¹, ?_, ?_, ?_, ?_⟩
      · intro hu
        have hx0 : x = 0 := (mul_eq_zero.mp hu).resolve_right (inv_ne_zero hxQ)
        simp only [hx0, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1 h2
        have hy0 : y = 0 := (mul_eq_zero.mp h1).resolve_left hxQ
        have hz0 : z = 0 := (mul_eq_zero.mp h2).resolve_left hxQ
        rcases hne with h | h | h <;> contradiction
      · field_simp [hxQ]
      · simp only [map_neg, map_zero, zero_mul, add_zero] at h1
        have : ψ13 xQ * y = x * ψ13 yQ := by linear_combination h1
        field_simp [hxQ]; linear_combination this
      · simp only [map_neg, map_zero, zero_mul, add_zero] at h2
        have : ψ13 xQ * z = x * ψ13 zQ := by linear_combination h2
        field_simp [hxQ]; linear_combination this
  · exact hbuild yQ (-xQ) 0 0 (-zQ) yQ (by ring) (by ring) (Or.inl hyQ) fun x y z hne h1 h2 => by
      refine ⟨y * (ψ13 yQ)⁻¹, ?_, ?_, ?_, ?_⟩
      · intro hu
        have hy0 : y = 0 := (mul_eq_zero.mp hu).resolve_right (inv_ne_zero hyQ)
        simp only [hy0, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1 h2
        have hx0 : x = 0 := (mul_eq_zero.mp h1).resolve_left hyQ
        have hz0 : z = 0 := (mul_eq_zero.mp h2).resolve_left hyQ
        rcases hne with h | h | h <;> contradiction
      · simp only [map_neg, map_zero, zero_mul, add_zero] at h1
        have : ψ13 yQ * x = y * ψ13 xQ := by linear_combination h1
        field_simp [hyQ]; linear_combination this
      · field_simp [hyQ]
      · simp only [map_neg, map_zero, zero_mul, zero_add] at h2
        have : ψ13 yQ * z = y * ψ13 zQ := by linear_combination h2
        field_simp [hyQ]; linear_combination this
  · exact hbuild zQ 0 (-xQ) 0 zQ (-yQ) (by ring) (by ring) (Or.inl hzQ) fun x y z hne h1 h2 => by
      refine ⟨z * (ψ13 zQ)⁻¹, ?_, ?_, ?_, ?_⟩
      · intro hu
        have hz0 : z = 0 := (mul_eq_zero.mp hu).resolve_right (inv_ne_zero hzQ)
        rw [hz0, mul_zero, add_zero] at h1 h2
        simp only [map_zero, zero_mul, add_zero, zero_add] at h1 h2
        have hx0 : x = 0 := (mul_eq_zero.mp h1).resolve_left hzQ
        have hy0 : y = 0 := (mul_eq_zero.mp h2).resolve_left hzQ
        rcases hne with h | h | h <;> contradiction
      · simp only [map_neg, map_zero, zero_mul, add_zero] at h1
        have : ψ13 zQ * x = z * ψ13 xQ := by linear_combination h1
        field_simp [hzQ]; linear_combination this
      · simp only [map_neg, map_zero, zero_mul, zero_add] at h2
        have : ψ13 zQ * y = z * ψ13 yQ := by linear_combination h2
        field_simp [hzQ]; linear_combination this
      · field_simp [hzQ]

/-- **Saturated-Lattice `O13`-Span Lemma**:
For any `ℚ`-subspace `W ⊆ (ι → ℚ)` (with `Fintype ι`), the saturated `ℤ`-lattice
`L := { w : ι → ℤ | (fun i => (w i : ℚ)) ∈ W }` admits a finite `ℤ`-basis `e_1, ..., e_r` such that
EVERY `v : ι → O13` whose `Qbar`-cast lies in the `Qbar`-span of `W` is an `O13`-linear combination
`v = ∑ k, c_k • (fun i => (e_k i : O13))` with `c_k : O13`! -/
theorem exists_int_basis_O13_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (e : Fin r → (ι → ℤ)),
      (∀ k, (fun i => (e k i : ℚ)) ∈ W) ∧
      (∀ (v : ι → O13),
        (fun i => (v i : Qbar)) ∈ Submodule.span Qbar ((fun w : ι → ℚ => fun i => (w i : Qbar)) '' (W : Set (ι → ℚ))) →
        ∃ c : Fin r → O13, ∀ i, v i = ∑ k, c k * (e k i : O13)) := by
  let castZtoQ : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun w i => (w i : ℚ)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }
  let L : Submodule ℤ (ι → ℤ) := W.restrictScalars ℤ |>.comap castZtoQ
  have htf : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ L) := by
    refine ⟨fun a ha x y hxy => ?_⟩
    have ha0 : a ≠ 0 := ha.ne_zero
    have hsub : a • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
    rcases Submodule.Quotient.mk_surjective L (x - y) with ⟨u, hu⟩
    have hsub' : Submodule.Quotient.mk (p := L) (a • u) = 0 := by
      rw [Submodule.Quotient.mk_smul, hu, hsub]
    rw [Submodule.Quotient.mk_eq_zero] at hsub'
    have huL : u ∈ L := by
      change (fun i => (u i : ℚ)) ∈ W
      have h1 : (a : ℚ) • (fun i => (u i : ℚ)) ∈ W := by
        have hmem : (fun i => ((a • u) i : ℚ)) ∈ W := hsub'
        convert hmem using 1; ext i; simp
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      have h2 := W.smul_mem (a : ℚ)⁻¹ h1
      rwa [inv_smul_smul₀ haQ] at h2
    have hxy0 : x - y = 0 := by rw [← hu, Submodule.Quotient.mk_eq_zero]; exact huL
    exact sub_eq_zero.mp hxy0
  have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ L) := htf
  have : Module.Free ℤ ((ι → ℤ) ⧸ L) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ ((ι → ℤ) ⧸ L) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  let proj : (ι → ℤ) →ₗ[ℤ] L :=
    { toFun := fun u => ⟨u - s (L.mkQ u), by
        rw [← Submodule.Quotient.mk_eq_zero]
        change L.mkQ (u - s (L.mkQ u)) = 0
        rw [map_sub]
        have h1 : L.mkQ (s (L.mkQ u)) = L.mkQ u := LinearMap.congr_fun hs (L.mkQ u)
        exact sub_eq_zero.mpr h1.symm⟩
      map_add' := fun a b => by ext i; simp; ring
      map_smul' := fun c a => by
        ext i; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          map_smul, RingHom.id_apply]
        ring }
  have hproj_id : ∀ u : L, proj u.1 = u := fun u => by
    apply Subtype.ext
    change u.1 - s (L.mkQ u.1) = u.1
    have h0 : L.mkQ u.1 = 0 := (Submodule.Quotient.mk_eq_zero L).mpr u.2
    rw [h0, map_zero, sub_zero]
  obtain ⟨r, b⟩ := L.basisOfPid (Pi.basisFun ℤ ι)
  let π : (ι → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap.comp proj
  have hπ_b : ∀ j k : Fin r, π (b j).1 k = if j = k then 1 else 0 := by
    intro j k
    change b.equivFun (proj (b j).1) k = _
    rw [hproj_id (b j), Module.Basis.equivFun_self]
  refine ⟨r, fun k => (b k).1, fun k => (b k).2, ?_⟩
  intro v hv_span
  have hspan_e : Submodule.span Qbar ((fun w : ι → ℚ => fun i => (w i : Qbar)) '' (W : Set (ι → ℚ))) ≤
      Submodule.span Qbar (Set.range fun k : Fin r => fun i : ι => ((b k).1 i : Qbar)) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hwW, rfl⟩
    let D : ℕ := ∏ i : ι, (w i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (w i).pos
    let wZ : ι → ℤ := fun i => (w i).num * ↑(∏ j ∈ Finset.univ.erase i, (w j).den)
    have hwZ_eq : ∀ i, (wZ i : ℚ) = (D : ℚ) * w i := by
      intro i
      have hDi : D = (w i).den * ∏ j ∈ Finset.univ.erase i, (w j).den :=
        (Finset.mul_prod_erase Finset.univ (fun j => (w j).den) (Finset.mem_univ i)).symm
      have hden_ne : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
      have hnum : ((w i).den : ℚ) * w i = (w i).num := by
        rw [mul_comm, ← eq_div_iff hden_ne]
        exact (Rat.num_div_den (w i)).symm
      simp only [wZ, Int.cast_mul, Int.cast_natCast]
      rw [hDi, Nat.cast_mul]
      calc ((w i).num : ℚ) * (∏ j ∈ Finset.univ.erase i, (w j).den : ℕ)
          = (((w i).den : ℚ) * w i) * (∏ j ∈ Finset.univ.erase i, (w j).den : ℕ) := by rw [hnum]
        _ = ((w i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, (w j).den : ℕ) * w i := by ring
    have hwZ_mem : wZ ∈ L := by
      change (fun i => (wZ i : ℚ)) ∈ W
      have : (fun i => (wZ i : ℚ)) = (D : ℚ) • w := by ext i; exact hwZ_eq i
      rw [this]; exact W.smul_mem (D : ℚ) hwW
    let coords : Fin r → ℤ := b.equivFun ⟨wZ, hwZ_mem⟩
    have hwZ_sum : wZ = ∑ k : Fin r, coords k • (b k).1 := by
      have h1 := congrArg L.subtype (b.sum_repr ⟨wZ, hwZ_mem⟩)
      rw [map_sum] at h1
      simpa [coords] using h1.symm
    have hw_eq_K : (fun i => (w i : Qbar)) =
        ∑ k : Fin r, (((coords k : ℚ) / (D : ℚ) : ℚ) : Qbar) • (fun i => ((b k).1 i : Qbar)) := by
      ext i
      have h1 : (wZ i : Qbar) = (D : Qbar) * (w i : Qbar) := by
        have := congrArg (Rat.castHom Qbar) (hwZ_eq i)
        simpa [map_mul] using this
      have h2 : (wZ i : Qbar) = ∑ k : Fin r, (coords k : Qbar) * ((b k).1 i : Qbar) := by
        have := congrArg (fun f : ι → ℤ => (f i : Qbar)) hwZ_sum
        simpa [Finset.sum_apply, map_sum, map_mul] using this
      have hDK_ne : (D : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast]
      calc (w i : Qbar) = (wZ i : Qbar) / (D : Qbar) := by rw [h1, mul_div_cancel_left₀ _ hDK_ne]
        _ = (∑ k, (coords k : Qbar) * ((b k).1 i : Qbar)) / (D : Qbar) := by rw [h2]
        _ = ∑ k, (coords k : Qbar) / (D : Qbar) * ((b k).1 i : Qbar) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    dsimp only; rw [hw_eq_K]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hv_mem := hspan_e hv_span
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  rcases hv_mem with ⟨cK, hcK⟩
  let cO : Fin r → O13 := fun k => ∑ i : ι, (π (Pi.single i 1) k : O13) * v i
  have hcO_eq : ∀ k : Fin r, (cO k : Qbar) = cK k := by
    intro k
    have hv_at : ∀ i : ι, (v i : Qbar) = ∑ j : Fin r, cK j * ((b j).1 i : Qbar) := fun i => by
      have := congrFun hcK i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hπ_sum : ∀ (u : ι → ℤ), π u k = ∑ i : ι, π (Pi.single i 1) k * u i := by
      intro u
      have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    calc (cO k : Qbar)
        = ∑ i : ι, (π (Pi.single i 1) k : Qbar) * (v i : Qbar) := by
            simp [cO]
      _ = ∑ i : ι, (π (Pi.single i 1) k : Qbar) * ∑ j : Fin r, cK j * ((b j).1 i : Qbar) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hv_at i]
      _ = ∑ j : Fin r, cK j * ∑ i : ι, (π (Pi.single i 1) k : Qbar) * ((b j).1 i : Qbar) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin r, cK j * (π (b j).1 k : Qbar) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; rw [hπ_sum (b j).1]; simp
      _ = cK k := by
            rw [Finset.sum_eq_single k]
            · simp [hπ_b]
            · intro j _ hjk; simp [hπ_b, hjk]
            · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨cO, fun i => Subtype.ext ?_⟩
  have h1 := congrFun hcK i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  change (v i : Qbar) = ((∑ k, cO k * ((b k).1 i : O13) : O13) : Qbar)
  rw [show ((∑ k, cO k * ((b k).1 i : O13) : O13) : Qbar) =
      ∑ k, (cO k : Qbar) * ((b k).1 i : Qbar) by simp]
  simp_rw [hcO_eq]
  exact h1.symm

/-! ## Section 5: Weil-Reciprocity Non-Vanishing Lemma at `q = 13` -/

/-- Helper: if `A, B : V d O13` have `¬ evalVZero B_bar (redPt13 P)`, then
`v13 (normRes (ptPlace P) (AK / BK)) ≤ 1`, and `= 1` iff `¬ evalVZero A_bar (redPt13 P)`. -/
theorem v13_normRes_divHomRatio_O13 {d : ℕ} (A B : V d O13) (P : QfPoint Qbar)
    (hB_ne : ¬ evalVZero (mapV d ψ13 B) (redPt13 P)) :
    v13 (normRes (ptPlace P) (toFuncField d (mapV d O13.subtype A) /
      toFuncField d (mapV d O13.subtype B))) ≤ 1 ∧
    (v13 (normRes (ptPlace P) (toFuncField d (mapV d O13.subtype A) /
      toFuncField d (mapV d O13.subtype B))) = 1 ↔ ¬ evalVZero (mapV d ψ13 A) (redPt13 P)) := by
  obtain ⟨x, y, z, hQ, hred, rfl⟩ := exists_primitive_pt_O13 P
  rw [redPt13_mkPt_primitive hQ hred] at hB_ne ⊢
  have hQK : qfPoly (x : Qbar) (y : Qbar) (z : Qbar) = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQ
  have hB_ψ : ψ13 (evalV d B x y z) ≠ 0 := by
    intro h0; apply hB_ne; rw [evalVZero_mkPt]
    simpa [evalV, mapV, map_sum, map_mul, map_pow] using h0
  have hB_K : evalV d (mapV d O13.subtype B) (x : Qbar) (y : Qbar) (z : Qbar) ≠ 0 := by
    intro h0
    have hO : evalV d B x y z = 0 := by
      apply Subtype.ext; simpa [evalV, mapV, map_sum, map_mul, map_pow] using h0
    exact hB_ψ (by rw [hO, map_zero])
  rw [normRes_ptPlace_divHomRatio _ _ _ hQK hB_K]
  have hA_eq : evalV d (mapV d O13.subtype A) (x : Qbar) (y : Qbar) (z : Qbar) =
      ((evalV d A x y z : O13) : Qbar) := by
    simp [evalV, mapV]
  have hB_eq : evalV d (mapV d O13.subtype B) (x : Qbar) (y : Qbar) (z : Qbar) =
      ((evalV d B x y z : O13) : Qbar) := by
    simp [evalV, mapV]
  rw [hA_eq, hB_eq, map_div₀,
    (isUnit_O13_iff_v13_eq_one _).mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hB_ψ), div_one]
  refine ⟨(O13.valuation_le_one_iff _).mpr (evalV d A x y z).2, ?_⟩
  rw [← isUnit_O13_iff_v13_eq_one, isUnit_O13_iff_ψ13_ne_zero, evalVZero_mkPt]
  have hA_ψ : evalV d (mapV d ψ13 A) (ψ13 x) (ψ13 y) (ψ13 z) = ψ13 (evalV d A x y z) := by
    simp [evalV, mapV, map_sum, map_mul, map_pow]
  rw [hA_ψ]

/-- **Weil-Reciprocity Non-Vanishing Lemma at `13`** (works EVEN at `S13_pt`!):
If `A : V d O13` is primitive (`mapV d ψ13 A ≠ 0`) and `Q : QfPoint Qbar` has
`redPt13 Q ∉ ((divHom d AK hAK).support).image (fun v => redPt13 (ptOfPlaceQbar v))`,
then `¬ evalVZero (mapV d ψ13 A) (redPt13 Q)`. -/
theorem evalV_ne_zero_of_notMem_redPts13_divHom {d : ℕ} (A : V d O13)
    (hA_bar : mapV d ψ13 A ≠ 0) (hAK : mapV d O13.subtype A ≠ 0) (Q : QfPoint Qbar)
    (hnot : redPt13 Q ∉ ((divHom d (mapV d O13.subtype A) hAK).support).image
      (fun v => redPt13 (ptOfPlaceQbar v))) :
    ¬ evalVZero (mapV d ψ13 A) (redPt13 Q) := by
  let AK := mapV d O13.subtype A
  let SA : Finset (QfPoint k13) :=
    ((divHom d AK hAK).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  have hmap_ne : ∀ {m : ℕ} (X : V m O13), mapV m ψ13 X ≠ 0 → mapV m O13.subtype X ≠ 0 := by
    intro m X hXb hXK
    apply hXb; ext j
    have h0 : (X j : Qbar) = 0 := congrFun hXK j
    change ψ13 (X j) = 0
    rw [show X j = 0 from Subtype.ext h0, map_zero]
  obtain ⟨L1, hL1_bar, hL1Q, hL1_av⟩ := exists_linForm_through_avoiding_O13 Q SA hnot
  have hL1K : mapV 1 O13.subtype L1 ≠ 0 := hmap_ne L1 hL1_bar
  let SL1 : Finset (QfPoint k13) :=
    ((divHom 1 (mapV 1 O13.subtype L1) hL1K).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let ZA : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hA_bar).toFinset
  obtain ⟨L2, hL2_bar, hL2_av⟩ := exists_linForm_avoiding_O13 (ZA ∪ SA ∪ SL1)
  have hL2K : mapV 1 O13.subtype L2 ≠ 0 := hmap_ne L2 hL2_bar
  let SL2 : Finset (QfPoint k13) :=
    ((divHom 1 (mapV 1 O13.subtype L2) hL2K).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let ZL1 : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hL1_bar).toFinset
  let ZL2 : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hL2_bar).toFinset
  obtain ⟨L3, hL3_bar, hL3_av⟩ := exists_linForm_avoiding_O13 (ZL1 ∪ ZL2 ∪ SL1 ∪ SL2 ∪ SA)
  have hL3K : mapV 1 O13.subtype L3 ≠ 0 := hmap_ne L3 hL3_bar
  let L3d : V d O13 := powV d L3
  have hL3d_bar : mapV d ψ13 L3d ≠ 0 := by
    rw [mapV_powV]; exact powV_ne_zero d hL3_bar
  have hL3dK : mapV d O13.subtype L3d ≠ 0 := hmap_ne L3d hL3d_bar
  let f : (QfFuncField Qbar)ˣ := toFuncFieldUnit d AK hAK / toFuncFieldUnit d (mapV d O13.subtype L3d) hL3dK
  let g : (QfFuncField Qbar)ˣ := toFuncFieldUnit 1 (mapV 1 O13.subtype L1) hL1K /
      toFuncFieldUnit 1 (mapV 1 O13.subtype L2) hL2K
  have hdiv_f : divFuncRaw f = divHom d AK hAK - d • divHom 1 (mapV 1 O13.subtype L3) hL3K := by
    have hL3d_eq : divHom d (mapV d O13.subtype L3d) hL3dK = d • divHom 1 (mapV 1 O13.subtype L3) hL3K := by
      rw [divHom_congr (mapV_powV O13.subtype d L3) hL3dK (powV_ne_zero d hL3K)]
      exact divHom_powV d (mapV 1 O13.subtype L3) hL3K
    rw [← hL3d_eq]
    ext v; simp [f, divHom, divFuncRaw_apply, ordAt_div]
  have hdiv_g : divFuncRaw g = divHom 1 (mapV 1 O13.subtype L1) hL1K -
      divHom 1 (mapV 1 O13.subtype L2) hL2K := by
    ext v; simp [g, divHom, divFuncRaw_apply, ordAt_div]
  have hsupp_zero : ∀ {m : ℕ} (X : V m O13) (hXK : mapV m O13.subtype X ≠ 0) (v : Place Qbar),
      v ∈ (divHom m (mapV m O13.subtype X) hXK).support →
      evalVZero (mapV m ψ13 X) (redPt13 (ptOfPlaceQbar v)) := fun X hXK v hv => by
    rw [← ptPlace_ptOfPlaceQbar v] at hv
    exact evalVZero_redPt13_of_evalVZero X (evalVZero_of_ptPlace_mem_divHom hXK hv)
  have hL3_not_in : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L3) hL3K).support,
      redPt13 (ptOfPlaceQbar v) ∉ ZL1 ∪ ZL2 ∪ SL1 ∪ SL2 ∪ SA := fun v hv hmem =>
    hL3_av _ hmem (hsupp_zero L3 hL3K v hv)
  have hdisj : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
    rw [Finset.disjoint_left]; intro v hvf hvg
    have hvf' : v ∈ (divHom d AK hAK).support ∨ v ∈ (divHom 1 (mapV 1 O13.subtype L3) hL3K).support := by
      rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at hvf
      by_cases h1 : divHom d AK hAK v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvf; simp at hvf
      · left; exact Finsupp.mem_support_iff.mpr h1
    have hvg' : v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support ∨
        v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support := by
      rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply] at hvg
      by_cases h1 : divHom 1 (mapV 1 O13.subtype L1) hL1K v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvg; simp at hvg
      · left; exact Finsupp.mem_support_iff.mpr h1
    rcases hvf' with hvA | hv3
    · have hmemA : redPt13 (ptOfPlaceQbar v) ∈ SA := Finset.mem_image.mpr ⟨v, hvA, rfl⟩
      rcases hvg' with hv1 | hv2
      · exact hL1_av _ hmemA (hsupp_zero L1 hL1K v hv1)
      · exact hL2_av _ (by simp [hmemA]) (hsupp_zero L2 hL2K v hv2)
    · rcases hvg' with hv1 | hv2
      · exact hL3_not_in v hv3 (by simp [SL1, Finset.mem_image.mpr ⟨v, hv1, rfl⟩])
      · exact hL3_not_in v hv3 (by simp [SL2, Finset.mem_image.mpr ⟨v, hv2, rfl⟩])
  have hweil := weil_reciprocity hdisj
  have hg_val : ∀ v ∈ (divFuncRaw f).support, v13 (normRes v g.val) = 1 := by
    intro v hvf
    have hg_eq : g.val = toFuncField 1 (mapV 1 O13.subtype L1) /
        toFuncField 1 (mapV 1 O13.subtype L2) := by
      rw [Units.val_div_eq_div_val]; rfl
    rw [← ptPlace_ptOfPlaceQbar v, hg_eq]
    have hvf' : v ∈ (divHom d AK hAK).support ∨ v ∈ (divHom 1 (mapV 1 O13.subtype L3) hL3K).support := by
      rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul] at hvf
      by_cases h1 : divHom d AK hAK v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvf; simp at hvf
      · left; exact Finsupp.mem_support_iff.mpr h1
    rcases hvf' with hvA | hv3
    · have hmemA : redPt13 (ptOfPlaceQbar v) ∈ SA := Finset.mem_image.mpr ⟨v, hvA, rfl⟩
      exact (v13_normRes_divHomRatio_O13 L1 L2 (ptOfPlaceQbar v)
        (hL2_av _ (by simp [hmemA]))).2.mpr (hL1_av _ hmemA)
    · have h3 := hL3_not_in v hv3
      have hnot1 : ¬ evalVZero (mapV 1 ψ13 L1) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        h3 (by simp [ZL1, Set.Finite.mem_toFinset, h])
      have hnot2 : ¬ evalVZero (mapV 1 ψ13 L2) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        h3 (by simp [ZL2, Set.Finite.mem_toFinset, h])
      exact (v13_normRes_divHomRatio_O13 L1 L2 (ptOfPlaceQbar v) hnot2).2.mpr hnot1
  have hRHS1 : v13 (evalDiv g (divFuncRaw f)) = 1 := by
    change v13 (∏ v ∈ (divFuncRaw f).support, normRes v g.val ^ divFuncRaw f v) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun v hv => by rw [map_zpow₀, hg_val v hv, one_zpow]
  have hL3d_not0 : ∀ P : QfPoint k13, ¬ evalVZero (mapV 1 ψ13 L3) P → ¬ evalVZero (mapV d ψ13 L3d) P := by
    intro P hP h0
    induction P using Quotient.inductionOn with
    | h t =>
      have h0' : evalV d (mapV d ψ13 L3d) t.x t.y t.z = 0 := h0
      rw [mapV_powV, evalV_powV d _ t.hQ] at h0'
      exact hP (eq_zero_of_pow_eq_zero h0')
  have hf_val_le : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support,
      v13 (normRes v f.val) ≤ 1 := by
    intro v hv1
    have hf_eq : f.val = toFuncField d AK / toFuncField d (mapV d O13.subtype L3d) := by
      rw [Units.val_div_eq_div_val]; rfl
    rw [← ptPlace_ptOfPlaceQbar v, hf_eq]
    have hmem1 : redPt13 (ptOfPlaceQbar v) ∈ SL1 := Finset.mem_image.mpr ⟨v, hv1, rfl⟩
    exact (v13_normRes_divHomRatio_O13 A L3d (ptOfPlaceQbar v)
      (hL3d_not0 _ (hL3_av _ (by simp [hmem1])))).1
  have hf_val_L2 : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support,
      v13 (normRes v f.val) = 1 := by
    intro v hv2
    have hf_eq : f.val = toFuncField d AK / toFuncField d (mapV d O13.subtype L3d) := by
      rw [Units.val_div_eq_div_val]; rfl
    rw [← ptPlace_ptOfPlaceQbar v, hf_eq]
    have hmem2 : redPt13 (ptOfPlaceQbar v) ∈ SL2 := Finset.mem_image.mpr ⟨v, hv2, rfl⟩
    have hnotA : ¬ evalVZero (mapV d ψ13 A) (redPt13 (ptOfPlaceQbar v)) := fun h =>
      hL2_av _ (by simp [ZA, Set.Finite.mem_toFinset, h]) (hsupp_zero L2 hL2K v hv2)
    exact (v13_normRes_divHomRatio_O13 A L3d (ptOfPlaceQbar v)
      (hL3d_not0 _ (hL3_av _ (by simp [hmem2])))).2.mpr hnotA
  have hdisj12 : Disjoint (divHom 1 (mapV 1 O13.subtype L1) hL1K).support
      (divHom 1 (mapV 1 O13.subtype L2) hL2K).support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hL2_av _ (by simp [SL1, Finset.mem_image.mpr ⟨v, hv1, rfl⟩]) (hsupp_zero L2 hL2K v hv2)
  have hLHS_eq : v13 (evalDiv f (divFuncRaw g)) =
      ∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support,
        v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v) := by
    have hdisj_f1 : Disjoint (divFuncRaw f).support (divHom 1 (mapV 1 O13.subtype L1) hL1K).support := by
      rw [Finset.disjoint_left]; intro v hvf hv1
      exact Finset.disjoint_left.mp hdisj hvf (by
        rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply]
        have h2 : divHom 1 (mapV 1 O13.subtype L2) hL2K v = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj12 hv1)
        rw [h2, sub_zero]; exact Finsupp.mem_support_iff.mp hv1)
    have hdisj_f2 : Disjoint (divFuncRaw f).support (divHom 1 (mapV 1 O13.subtype L2) hL2K).support := by
      rw [Finset.disjoint_left]; intro v hvf hv2
      exact Finset.disjoint_left.mp hdisj hvf (by
        rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply]
        have h1 : divHom 1 (mapV 1 O13.subtype L1) hL1K v = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj12 hv2)
        rw [h1, zero_sub, neg_ne_zero]; exact Finsupp.mem_support_iff.mp hv2)
    have hord_f1 : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support, ordAt v f = 0 :=
      fun v hv1 => by
        have hnot := Finset.disjoint_right.mp hdisj_f1 hv1
        simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    have hord_f2 : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support, ordAt v f = 0 :=
      fun v hv2 => by
        have hnot := Finset.disjoint_right.mp hdisj_f2 hv2
        simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    have hev_sub : evalDiv f (divFuncRaw g) =
        evalDiv f (divHom 1 (mapV 1 O13.subtype L1) hL1K) /
        evalDiv f (divHom 1 (mapV 1 O13.subtype L2) hL2K) := by
      have hord_neg2 : ∀ v ∈ ((-1 : ℤ) • divHom 1 (mapV 1 O13.subtype L2) hL2K).support, ordAt v f = 0 :=
        fun v hv => hord_f2 v (Finsupp.mem_support_iff.mpr (by
          have h := Finsupp.mem_support_iff.mp hv
          simp only [Finsupp.smul_apply, smul_eq_mul, neg_mul, one_mul, neg_ne_zero] at h
          exact h))
      rw [hdiv_g, sub_eq_add_neg, show -(divHom 1 (mapV 1 O13.subtype L2) hL2K) =
          (-1 : ℤ) • divHom 1 (mapV 1 O13.subtype L2) hL2K by simp,
        evalDiv_add f hord_f1 hord_neg2,
        evalDiv_zsmul f (-1 : ℤ) hord_f2, zpow_neg_one, div_eq_mul_inv]
    rw [hev_sub, map_div₀]
    have hden1 : v13 (evalDiv f (divHom 1 (mapV 1 O13.subtype L2) hL2K)) = 1 := by
      change v13 (∏ v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support, normRes v f.val ^ _) = 1
      rw [map_prod]
      exact Finset.prod_eq_one fun v hv => by rw [map_zpow₀, hf_val_L2 v hv, one_zpow]
    rw [hden1, div_one]
    change v13 (∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support, normRes v f.val ^ _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ => map_zpow₀ v13 _ _
  have hprod1 : ∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support,
      v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v) = 1 := by
    rw [← hLHS_eq, hweil, hRHS1]
  have hQ_mem : ptPlace Q ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support :=
    ptPlace_mem_divHom_of_evalVZero hL1K hL1Q
  have hQ_pos : 0 < divHom 1 (mapV 1 O13.subtype L1) hL1K (ptPlace Q) :=
    lt_of_le_of_ne (divHom_nonneg _ _ _ _) (Ne.symm (Finsupp.mem_support_iff.mp hQ_mem))
  have hfac_le : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support,
      v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v) ≤ 1 := by
    intro v hv
    have hm_pos : 0 ≤ divHom 1 (mapV 1 O13.subtype L1) hL1K v := divHom_nonneg _ _ _ _
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm_pos
    rw [hm, zpow_natCast]
    exact pow_le_one₀ zero_le (hf_val_le v hv)
  have hQ_fac1 : v13 (normRes (ptPlace Q) f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K (ptPlace Q)) = 1 := by
    have hsplit := Finset.mul_prod_erase (divHom 1 (mapV 1 O13.subtype L1) hL1K).support
      (fun v => v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v)) hQ_mem
    rw [hprod1] at hsplit
    have hrest_le : ∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support.erase (ptPlace Q),
        v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v) ≤ 1 :=
      Finset.prod_le_one (fun v hv => hfac_le v (Finset.mem_of_mem_erase hv))
    have hQ_le := hfac_le (ptPlace Q) hQ_mem
    refine le_antisymm hQ_le ?_
    by_contra hlt; push Not at hlt
    have hmul_lt : v13 (normRes (ptPlace Q) f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K (ptPlace Q)) *
        ∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support.erase (ptPlace Q),
          v13 (normRes v f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K v) < 1 := by
      calc _ ≤ v13 (normRes (ptPlace Q) f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K (ptPlace Q)) * 1 :=
              mul_le_mul_of_nonneg_left hrest_le zero_le
        _ = v13 (normRes (ptPlace Q) f.val) ^ (divHom 1 (mapV 1 O13.subtype L1) hL1K (ptPlace Q)) := mul_one _
        _ < 1 := hlt
    rw [hsplit] at hmul_lt; exact lt_irrefl _ hmul_lt
  have hQ_val1 : v13 (normRes (ptPlace Q) f.val) = 1 := by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hQ_pos)
    have hm_pos : 0 < m := by omega
    rw [hm, zpow_natCast] at hQ_fac1
    refine le_antisymm (hf_val_le (ptPlace Q) hQ_mem) ?_
    by_contra hlt; push Not at hlt
    have := pow_lt_one₀ zero_le hlt (Nat.ne_of_gt hm_pos)
    rw [hQ_fac1] at this; exact lt_irrefl _ this
  have hf_eq : f.val = toFuncField d AK / toFuncField d (mapV d O13.subtype L3d) := by
    rw [Units.val_div_eq_div_val]; rfl
  rw [hf_eq] at hQ_val1
  have hQ_SL1 : redPt13 Q ∈ SL1 := by
    rw [← ptOfPlaceQbar_ptPlace Q]; exact Finset.mem_image.mpr ⟨ptPlace Q, hQ_mem, rfl⟩
  exact (v13_normRes_divHomRatio_O13 A L3d Q (hL3d_not0 _ (hL3_av _ (by simp [hQ_SL1])))).2.mp hQ_val1

end BdmtvSplitCartan13.Stage4
