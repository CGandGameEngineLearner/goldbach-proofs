import Mathlib
import Conjectures.CenterManuscripts.QuinticNormalParameter
import Conjectures.CenterManuscripts.QuinticCompleteFamily.DprmCore.BrFinal
import Conjectures.CenterManuscripts.QuinticFieldNormalization.Polys
import Conjectures.CenterManuscripts.QuinticFieldNormalization.RingJets

namespace QFN

open Polynomial
noncomputable section

/-! ### Section 8: Units `gUnit`, `f0Unit`, `fUnit`, `Uloc`, and jet expansions -/

def gUnit (K : Type) [Field K] (m : ℕ) : (LocF K m)ˣ where
  val := algebraMap (OK K)[X] (LocF K m) (mapOK K (gPoly m))
  inv := algebraMap (OK K)[X] (LocF K m) (mapOK K (f0Poly m * ∏ i : Fin (m + 1), fPoly i)) *
    IsLocalization.Away.invSelf (mapOK K (FPoly m))
  val_inv := by
    rw [← mul_assoc, ← map_mul, ← map_mul, show gPoly m * (f0Poly m * ∏ i : Fin (m + 1), fPoly i) = FPoly m by unfold FPoly; ring]
    exact IsLocalization.Away.mul_invSelf _
  inv_val := by
    rw [mul_comm, ← mul_assoc, ← map_mul, ← map_mul, show gPoly m * (f0Poly m * ∏ i : Fin (m + 1), fPoly i) = FPoly m by unfold FPoly; ring]
    exact IsLocalization.Away.mul_invSelf _

def f0Unit (K : Type) [Field K] (m : ℕ) : (LocF K m)ˣ where
  val := algebraMap (OK K)[X] (LocF K m) (mapOK K (f0Poly m))
  inv := algebraMap (OK K)[X] (LocF K m) (mapOK K (gPoly m * ∏ i : Fin (m + 1), fPoly i)) *
    IsLocalization.Away.invSelf (mapOK K (FPoly m))
  val_inv := by
    rw [← mul_assoc, ← map_mul, ← map_mul, show f0Poly m * (gPoly m * ∏ i : Fin (m + 1), fPoly i) = FPoly m by unfold FPoly; ring]
    exact IsLocalization.Away.mul_invSelf _
  inv_val := by
    rw [mul_comm, ← mul_assoc, ← map_mul, ← map_mul, show f0Poly m * (gPoly m * ∏ i : Fin (m + 1), fPoly i) = FPoly m by unfold FPoly; ring]
    exact IsLocalization.Away.mul_invSelf _

def fUnit (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : (LocF K m)ˣ where
  val := algebraMap (OK K)[X] (LocF K m) (mapOK K (fPoly i))
  inv := algebraMap (OK K)[X] (LocF K m)
    (mapOK K (gPoly m * f0Poly m * ∏ j ∈ Finset.univ.erase i, fPoly j)) *
    IsLocalization.Away.invSelf (mapOK K (FPoly m))
  val_inv := by
    rw [← mul_assoc, ← map_mul, ← map_mul]
    have hfac : fPoly i * (gPoly m * f0Poly m * ∏ j ∈ Finset.univ.erase i, fPoly j) = FPoly m := by
      unfold FPoly
      calc fPoly i * (gPoly m * f0Poly m * ∏ j ∈ Finset.univ.erase i, fPoly j)
          = gPoly m * f0Poly m * (fPoly i * ∏ j ∈ Finset.univ.erase i, fPoly j) := by ring
        _ = gPoly m * f0Poly m * ∏ j : Fin (m + 1), fPoly j := by rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hfac]; exact IsLocalization.Away.mul_invSelf _
  inv_val := by
    rw [mul_comm, ← mul_assoc, ← map_mul, ← map_mul]
    have hfac : fPoly i * (gPoly m * f0Poly m * ∏ j ∈ Finset.univ.erase i, fPoly j) = FPoly m := by
      unfold FPoly
      calc fPoly i * (gPoly m * f0Poly m * ∏ j ∈ Finset.univ.erase i, fPoly j)
          = gPoly m * f0Poly m * (fPoly i * ∏ j ∈ Finset.univ.erase i, fPoly j) := by ring
        _ = gPoly m * f0Poly m * ∏ j : Fin (m + 1), fPoly j := by rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hfac]; exact IsLocalization.Away.mul_invSelf _

def Uloc (K : Type) [Field K] {m : ℕ} (c : OK K) (k l : ℤ) (n : Fin (m + 1) → ℤ) : LocF K m :=
  algebraMap (OK K)[X] (LocF K m) (C c) *
    ((gUnit K m ^ k : (LocF K m)ˣ) : LocF K m) *
    ((f0Unit K m ^ l : (LocF K m)ˣ) : LocF K m) *
    ∏ i : Fin (m + 1), ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m)

lemma ringHom_map_unit_zpow_field {R F : Type*} [CommRing R] [Field F] (φ : R →+* F)
    (u : Rˣ) (z : ℤ) : φ ((u ^ z : Rˣ) : R) = (φ (u : R)) ^ z := by
  have hne : φ (u : R) ≠ 0 := (u.isUnit.map φ).ne_zero
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, zpow_add_one₀ hne]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, map_mul, ih, zpow_sub_one₀ hne]; congr 1
    apply mul_left_cancel₀ hne; rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ hne]

lemma ringHom_map_unit_zpow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ) (z : ℤ) :
    φ ((u ^ z : Rˣ) : R) = ((Units.map φ.toMonoidHom u ^ z : Sˣ) : S) := by
  rw [← map_zpow, Units.coe_map]; rfl

lemma locMap_Uloc (K : Type) [Field K] [CharZero K] {m : ℕ}
    (c : OK K) (k l : ℤ) (n : Fin (m + 1) → ℤ) :
    locMap K m (Uloc K c k l n) = algebraMap K (RatFunc K) (c : K) *
      embedIntK K (gPoly m) ^ k * embedIntK K (f0Poly m) ^ l *
      ∏ i : Fin (m + 1), embedIntK K (fPoly i) ^ n i := by
  unfold Uloc
  rw [map_mul, map_mul, map_mul, locMap_algebraMap, map_prod,
    ringHom_map_unit_zpow_field, ringHom_map_unit_zpow_field]
  have hC : embedOK K (C c) = algebraMap K (RatFunc K) (c : K) := by simp [embedOK, RatFunc.algebraMap_C]
  have hg : locMap K m (gUnit K m : LocF K m) = embedIntK K (gPoly m) := locMap_algebraMap K m _
  have hf0 : locMap K m (f0Unit K m : LocF K m) = embedIntK K (f0Poly m) := locMap_algebraMap K m _
  rw [hC, hg, hf0]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ringHom_map_unit_zpow_field]; exact congrArg (· ^ n i) (locMap_algebraMap K m _)

lemma eq_Uloc_of_locMap (K : Type) [Field K] [CharZero K] {m : ℕ}
    {u : LocF K m} {c : OK K} {k l : ℤ} {n : Fin (m + 1) → ℤ}
    (h : locMap K m u = algebraMap K (RatFunc K) (c : K) * embedIntK K (gPoly m) ^ k *
      embedIntK K (f0Poly m) ^ l * ∏ i : Fin (m + 1), embedIntK K (fPoly i) ^ n i) :
    u = Uloc K c k l n :=
  locMap_injective K m (h.trans (locMap_Uloc K c k l n).symm)

def L1PolyK (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) : K[X] :=
  C (k : K) - ∑ i : Fin (m + 1), Polynomial.monomial (sExp i) (3 * (n i : K))

lemma L1PolyK_one (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    L1PolyK K 1 n = L1Poly K n := by
  unfold L1PolyK L1Poly; simp

lemma natDegree_L1PolyK_lt (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) :
    (L1PolyK K k n).natDegree < dDeg m := by
  have hle : (L1PolyK K k n).natDegree ≤ 3 ^ m := by
    unfold L1PolyK
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; positivity) ?_)
    exact (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ =>
      (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)))
  have h2 := two_mul_sExp_lt_dDeg (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
  simp only [sExp] at h2; omega

lemma coeff_zero_L1PolyK (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) :
    (L1PolyK K k n).coeff 0 = (k : K) := by
  unfold L1PolyK; rw [coeff_sub, coeff_C_zero, finsetSum_coeff]
  have h0 : ∑ i : Fin (m + 1), (Polynomial.monomial (sExp i) (3 * (n i : K))).coeff 0 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [coeff_monomial_apply, ite_eq_right (sExp_pos i).ne']
  rw [h0, sub_zero]

def L2Poly (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) : K[X] :=
  C ((k : K) * (2 : K)⁻¹) + ∑ i : Fin (m + 1), Polynomial.monomial (sExp i) (3 * (n i : K))

lemma natDegree_L2Poly_lt (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) :
    (L2Poly K k n).natDegree < dDeg m := by
  have hle : (L2Poly K k n).natDegree ≤ 3 ^ m := by
    unfold L2Poly
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; positivity) ?_)
    exact (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ =>
      (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)))
  have h2 := two_mul_sExp_lt_dDeg (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
  simp only [sExp] at h2; omega

lemma coeff_zero_L2Poly (K : Type) [Field K] {m : ℕ} (k : ℤ) (n : Fin (m + 1) → ℤ) :
    (L2Poly K k n).coeff 0 = (k : K) * (2 : K)⁻¹ := by
  unfold L2Poly; rw [coeff_add, coeff_C_zero, finsetSum_coeff]
  have h0 : ∑ i : Fin (m + 1), (Polynomial.monomial (sExp i) (3 * (n i : K))).coeff 0 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [coeff_monomial_apply, ite_eq_right (sExp_pos i).ne']
  rw [h0, add_zero]

lemma jet1_one_add_zpow (K : Type) [Field K] (m : ℕ) (a b : Jet1 K m) (u : (Jet1 K m)ˣ)
    (hu : (u : Jet1 K m) = 1 + a * mkJet1 K m (tau1_T K m) + b * mkJet1 K m (tau1_T K m) ^ 2) (z : ℤ) :
    ∃ c : Jet1 K m,
      ((u ^ z : (Jet1 K m)ˣ) : Jet1 K m) =
        1 + (z : Jet1 K m) * a * mkJet1 K m (tau1_T K m) + c * mkJet1 K m (tau1_T K m) ^ 2 := by
  let t := mkJet1 K m (tau1_T K m)
  have ht3 : t ^ 3 = 0 := mkJet1_tau1_pow_three K m
  have huinv : ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) = 1 - a * t + (a ^ 2 - b) * t ^ 2 := by
    have hmul : (u : Jet1 K m) * (1 - a * t + (a ^ 2 - b) * t ^ 2) = 1 := by
      rw [hu]; linear_combination (a ^ 3 - 2 * a * b + b * (a ^ 2 - b) * t) * ht3
    calc ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m)
        = ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) * ((u : Jet1 K m) * (1 - a * t + (a ^ 2 - b) * t ^ 2)) := by rw [hmul, mul_one]
      _ = (((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) * (u : Jet1 K m)) * (1 - a * t + (a ^ 2 - b) * t ^ 2) := by rw [mul_assoc]
      _ = 1 - a * t + (a ^ 2 - b) * t ^ 2 := by rw [Units.inv_mul, one_mul]
  induction z using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + b + (k : Jet1 K m) * a ^ 2, ?_⟩
    rw [zpow_add_one, Units.val_mul, hc, hu]; push_cast
    linear_combination (c * a + (k : Jet1 K m) * a * b + c * b * t) * ht3
  | pred k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (a ^ 2 - b) + (k : Jet1 K m) * a ^ 2, ?_⟩
    rw [zpow_sub_one, Units.val_mul, hc, huinv]; push_cast
    linear_combination (-(c * a) - (k : Jet1 K m) * a * (a ^ 2 - b) + c * (a ^ 2 - b) * t) * ht3

lemma jet1_finset_prod_one_add (K : Type) [Field K] {m : ℕ} {ι : Type*} (s : Finset ι)
    (a b : ι → Jet1 K m) :
    ∃ B : Jet1 K m,
      ∏ i ∈ s, (1 + a i * mkJet1 K m (tau1_T K m) + b i * mkJet1 K m (tau1_T K m) ^ 2) =
        1 + (∑ i ∈ s, a i) * mkJet1 K m (tau1_T K m) + B * mkJet1 K m (tau1_T K m) ^ 2 := by
  classical
  have ht3 : mkJet1 K m (tau1_T K m) ^ 3 = 0 := mkJet1_tau1_pow_three K m
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x t hx ih =>
    obtain ⟨B, hB⟩ := ih; rw [Finset.prod_insert hx, hB, Finset.sum_insert hx]
    exact ⟨b x + B + a x * ∑ i ∈ t, a i,
      by linear_combination (a x * B + b x * ∑ i ∈ t, a i + b x * B * mkJet1 K m (tau1_T K m)) * ht3⟩

lemma jet1_C_unit_zpow (K : Type) [Field K] (m : ℕ) {r : K} (hr : r ≠ 0)
    (u : (Jet1 K m)ˣ) (hu : (u : Jet1 K m) = mkJet1 K m (C r)) (z : ℤ) :
    ((u ^ z : (Jet1 K m)ˣ) : Jet1 K m) = mkJet1 K m (C (r ^ z)) := by
  have huinv : ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) = mkJet1 K m (C r⁻¹) := by
    have hmul : (u : Jet1 K m) * mkJet1 K m (C r⁻¹) = 1 := by
      rw [hu, ← map_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, map_one]
    calc ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) = ((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) * ((u : Jet1 K m) * mkJet1 K m (C r⁻¹)) := by
          rw [hmul, mul_one]
      _ = (((u⁻¹ : (Jet1 K m)ˣ) : Jet1 K m) * (u : Jet1 K m)) * mkJet1 K m (C r⁻¹) := by rw [mul_assoc]
      _ = mkJet1 K m (C r⁻¹) := by rw [Units.inv_mul, one_mul]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu, ← map_mul, ← map_mul, zpow_add_one₀ hr]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, huinv, ← map_mul, ← map_mul, zpow_sub_one₀ hr]

lemma jet1_Uloc (K : Type) [Field K] [CharZero K] {m : ℕ}
    (c : OK K) (k l : ℤ) (n : Fin (m + 1) → ℤ) :
    ∃ z₂ : Jet1 K m,
      jetMap1 K m (Uloc K c k l n) =
        mkJet1 K m (C ((c : K) * (2 : K) ^ l) +
          C ((c : K) * (2 : K) ^ l) * L1PolyK K k n * tau1_T K m) +
        z₂ * mkJet1 K m (tau1_T K m) ^ 2 := by
  let t := mkJet1 K m (tau1_T K m)
  have ht3 : t ^ 3 = 0 := mkJet1_tau1_pow_three K m
  have hJ3 : mkJet1 K m (J_T K m) ^ 3 = 0 := by
    unfold J_T; rw [map_mul, mul_pow, ht3, zero_mul]
  let ug : (Jet1 K m)ˣ := Units.map (jetMap1 K m).toMonoidHom (gUnit K m)
  have hug : (ug : Jet1 K m) = 1 + 1 * t + 0 * t ^ 2 := by
    change jetMap1 K m (algebraMap (OK K)[X] _ (mapOK K (gPoly m))) = _
    rw [jetMap1_algebraMap, toT_gPoly, g_T_eq_one_add_tau1, map_add, map_one]; simp [t]
  obtain ⟨cg, hcg⟩ := jet1_one_add_zpow K m 1 0 ug hug k
  have hjet_g : jetMap1 K m ((gUnit K m ^ k : (LocF K m)ˣ) : LocF K m) =
      1 + (k : Jet1 K m) * t + cg * t ^ 2 := by
    rw [ringHom_map_unit_zpow]; simpa [ug, mul_one] using hcg
  let uf0 : (Jet1 K m)ˣ := Units.map (jetMap1 K m).toMonoidHom (f0Unit K m)
  have huf0 : (uf0 : Jet1 K m) = mkJet1 K m (C 2) := by
    change jetMap1 K m (algebraMap (OK K)[X] _ (mapOK K (f0Poly m))) = _
    rw [jetMap1_algebraMap, toT_f0Poly, map_add, map_mul, map_mul, map_pow, hJ3, mul_zero, zero_mul, add_zero]
  have hjet_f0 : jetMap1 K m ((f0Unit K m ^ l : (LocF K m)ˣ) : LocF K m) = mkJet1 K m (C ((2 : K) ^ l)) := by
    rw [ringHom_map_unit_zpow]; exact jet1_C_unit_zpow K m (by norm_num : (2 : K) ≠ 0) uf0 huf0 l
  have hjet_f : ∀ i : Fin (m + 1), ∃ ci : Jet1 K m,
      jetMap1 K m ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m) =
        1 + (n i : Jet1 K m) * (-mkJet1 K m (C 3 * X ^ sExp i)) * t + ci * t ^ 2 := fun i => by
    let uf : (Jet1 K m)ˣ := Units.map (jetMap1 K m).toMonoidHom (fUnit K i)
    have huf : (uf : Jet1 K m) = 1 + (-mkJet1 K m (C 3 * X ^ sExp i)) * t + mkJet1 K m (C 3 * X ^ sExp i) * t ^ 2 := by
      change jetMap1 K m (algebraMap (OK K)[X] _ (mapOK K (fPoly i))) = _
      rw [jetMap1_algebraMap, toT_fPoly, V_T_eq_tau1_sq_sub_tau1]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hJ3, mul_zero, zero_mul, add_zero]
      dsimp only [t]; ring
    obtain ⟨ci, hci⟩ := jet1_one_add_zpow K m (-mkJet1 K m (C 3 * X ^ sExp i)) (mkJet1 K m (C 3 * X ^ sExp i)) uf huf (n i)
    exact ⟨ci, by rw [ringHom_map_unit_zpow]; exact hci⟩
  choose cf hcf using hjet_f
  obtain ⟨B, hB⟩ := jet1_finset_prod_one_add K (m := m) Finset.univ
    (fun i => (n i : Jet1 K m) * (-mkJet1 K m (C 3 * X ^ sExp i))) cf
  have hprod_f : jetMap1 K m (∏ i : Fin (m + 1), ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m)) =
      1 + (∑ i : Fin (m + 1), (n i : Jet1 K m) * (-mkJet1 K m (C 3 * X ^ sExp i))) * t + B * t ^ 2 := by
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hcf i), hB]
  let A_f := ∑ i : Fin (m + 1), (n i : Jet1 K m) * (-mkJet1 K m (C 3 * X ^ sExp i))
  have hsum_L : (k : Jet1 K m) + A_f = mkJet1 K m (L1PolyK K k n) := by
    have hk : (k : Jet1 K m) = mkJet1 K m (C (k : K)) := by simp
    have hni : ∀ i : Fin (m + 1), (n i : Jet1 K m) * (-mkJet1 K m (C 3 * X ^ sExp i)) =
        -mkJet1 K m (Polynomial.monomial (sExp i) (3 * (n i : K))) := fun i => by
      have hn : (n i : Jet1 K m) = mkJet1 K m (C (n i : K)) := by simp
      rw [hn, ← map_neg, ← map_mul, ← map_neg]; congr 1
      rw [← C_mul_X_pow_eq_monomial, map_mul]; ring
    have hAf : A_f = -mkJet1 K m (∑ i : Fin (m + 1), Polynomial.monomial (sExp i) (3 * (n i : K))) := by
      dsimp only [A_f]
      rw [Finset.sum_congr rfl (fun i _ => hni i), Finset.sum_neg_distrib, ← map_sum]
    rw [hk, hAf, ← sub_eq_add_neg, ← map_sub]; rfl
  let u1 := mkJet1 K m (C ((c : K) * (2 : K) ^ l))
  refine ⟨u1 * (cg + B + (k : Jet1 K m) * A_f), ?_⟩
  unfold Uloc
  rw [map_mul, map_mul, map_mul, jetMap1_algebraMap, toT_C, hjet_g, hjet_f0, hprod_f]
  have hu1 : mkJet1 K m (C (c : K)) * mkJet1 K m (C ((2 : K) ^ l)) = u1 := by
    dsimp only [u1]; rw [← map_mul, ← map_mul]
  have hprod2 : (1 + (k : Jet1 K m) * t + cg * t ^ 2) * (1 + A_f * t + B * t ^ 2) =
      1 + ((k : Jet1 K m) + A_f) * t + (cg + B + (k : Jet1 K m) * A_f) * t ^ 2 := by
    linear_combination ((k : Jet1 K m) * B + cg * A_f + cg * B * t) * ht3
  have hlin : u1 * (mkJet1 K m (L1PolyK K k n) * t) =
      mkJet1 K m (C ((c : K) * (2 : K) ^ l) * L1PolyK K k n * tau1_T K m) := by
    dsimp only [u1, t]; rw [← map_mul, ← map_mul, mul_assoc]
  rw [map_add, ← hlin]
  calc mkJet1 K m (C (c : K)) * (1 + (k : Jet1 K m) * t + cg * t ^ 2) *
        mkJet1 K m (C ((2 : K) ^ l)) * (1 + A_f * t + B * t ^ 2)
      = (mkJet1 K m (C (c : K)) * mkJet1 K m (C ((2 : K) ^ l))) *
          ((1 + (k : Jet1 K m) * t + cg * t ^ 2) * (1 + A_f * t + B * t ^ 2)) := by ring
    _ = u1 * (1 + ((k : Jet1 K m) + A_f) * t + (cg + B + (k : Jet1 K m) * A_f) * t ^ 2) := by rw [hu1, hprod2]
    _ = u1 + u1 * (mkJet1 K m (L1PolyK K k n) * t) + u1 * (cg + B + (k : Jet1 K m) * A_f) * t ^ 2 := by
        rw [hsum_L]; ring

lemma jet2_one_add_sq_zpow (K : Type) [Field K] (m : ℕ) (a : Jet2 K m) (u : (Jet2 K m)ˣ)
    (hu : (u : Jet2 K m) = 1 + a * mkJet2 K m (tau2_T K m) ^ 2) (z : ℤ) :
    ((u ^ z : (Jet2 K m)ˣ) : Jet2 K m) = 1 + (z : Jet2 K m) * a * mkJet2 K m (tau2_T K m) ^ 2 := by
  let t := mkJet2 K m (tau2_T K m)
  have ht3 : t ^ 3 = 0 := mkJet2_tau2_pow_three K m
  have ht4 : t ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ht3, zero_mul]
  have huinv : ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) = 1 - a * t ^ 2 := by
    have hmul : (u : Jet2 K m) * (1 - a * t ^ 2) = 1 := by rw [hu]; linear_combination -(a ^ 2) * ht4
    calc ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m)
        = ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) * ((u : Jet2 K m) * (1 - a * t ^ 2)) := by rw [hmul, mul_one]
      _ = (((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) * (u : Jet2 K m)) * (1 - a * t ^ 2) := by rw [mul_assoc]
      _ = 1 - a * t ^ 2 := by rw [Units.inv_mul, one_mul]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu]; push_cast; linear_combination (k : Jet2 K m) * a ^ 2 * ht4
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, huinv]; push_cast; linear_combination (k : Jet2 K m) * a ^ 2 * ht4

lemma jet2_C_unit_zpow (K : Type) [Field K] (m : ℕ) {r : K} (hr : r ≠ 0)
    (u : (Jet2 K m)ˣ) (hu : (u : Jet2 K m) = mkJet2 K m (C r)) (z : ℤ) :
    ((u ^ z : (Jet2 K m)ˣ) : Jet2 K m) = mkJet2 K m (C (r ^ z)) := by
  have huinv : ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) = mkJet2 K m (C r⁻¹) := by
    have hmul : (u : Jet2 K m) * mkJet2 K m (C r⁻¹) = 1 := by
      rw [hu, ← map_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, map_one]
    calc ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) = ((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) * ((u : Jet2 K m) * mkJet2 K m (C r⁻¹)) := by
          rw [hmul, mul_one]
      _ = (((u⁻¹ : (Jet2 K m)ˣ) : Jet2 K m) * (u : Jet2 K m)) * mkJet2 K m (C r⁻¹) := by rw [mul_assoc]
      _ = mkJet2 K m (C r⁻¹) := by rw [Units.inv_mul, one_mul]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu, ← map_mul, ← map_mul, zpow_add_one₀ hr]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, huinv, ← map_mul, ← map_mul, zpow_sub_one₀ hr]

lemma jet2_finset_prod_one_add_sq (K : Type) [Field K] {m : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → Jet2 K m) :
    ∏ i ∈ s, (1 + a i * mkJet2 K m (tau2_T K m) ^ 2) =
      1 + (∑ i ∈ s, a i) * mkJet2 K m (tau2_T K m) ^ 2 := by
  classical
  have ht4 : mkJet2 K m (tau2_T K m) ^ 4 = 0 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, mkJet2_tau2_pow_three, zero_mul]
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_insert hx]
    linear_combination (a x * ∑ i ∈ t, a i) * ht4

lemma jet2_Uloc (K : Type) [Field K] [CharZero K] {m : ℕ}
    (c : OK K) (k l : ℤ) (n : Fin (m + 1) → ℤ) :
    jetMap2 K m (Uloc K c k l n) =
      mkJet2 K m (C ((c : K) * (2 : K) ^ k * (2 : K) ^ l) +
        C ((c : K) * (2 : K) ^ k * (2 : K) ^ l) * L2Poly K k n * tau2_T K m ^ 2) := by
  let t := mkJet2 K m (tau2_T K m)
  have ht3 : t ^ 3 = 0 := mkJet2_tau2_pow_three K m
  have ht4 : t ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ht3, zero_mul]
  have hJ3 : mkJet2 K m (J_T K m) ^ 3 = 0 := by
    unfold J_T; rw [map_mul, mul_pow, ht3, mul_zero]
  let u2 : (Jet2 K m)ˣ :=
    ⟨mkJet2 K m (C 2), mkJet2 K m (C (2 : K)⁻¹),
      by rw [← map_mul, ← map_mul]; norm_num, by rw [← map_mul, ← map_mul]; norm_num⟩
  let u1g : (Jet2 K m)ˣ :=
    ⟨1 + mkJet2 K m (C (2 : K)⁻¹) * t ^ 2, 1 - mkJet2 K m (C (2 : K)⁻¹) * t ^ 2,
      by linear_combination -(mkJet2 K m (C (2 : K)⁻¹) ^ 2) * ht4,
      by linear_combination -(mkJet2 K m (C (2 : K)⁻¹) ^ 2) * ht4⟩
  let ug : (Jet2 K m)ˣ := Units.map (jetMap2 K m).toMonoidHom (gUnit K m)
  have hug_eq : ug = u2 * u1g := Units.ext (by
    change jetMap2 K m (algebraMap (OK K)[X] _ (mapOK K (gPoly m))) =
      mkJet2 K m (C 2) * (1 + mkJet2 K m (C (2 : K)⁻¹) * t ^ 2)
    rw [jetMap2_algebraMap, toT_gPoly, g_T_eq_two_add_tau2_sq, map_add, mul_add, mul_one, ← mul_assoc]
    have h2 : mkJet2 K m (C (2 : K)) * mkJet2 K m (C (2 : K)⁻¹) = 1 := by rw [← map_mul, ← map_mul]; norm_num
    rw [h2, one_mul, map_pow])
  have hjet_g : jetMap2 K m ((gUnit K m ^ k : (LocF K m)ˣ) : LocF K m) =
      mkJet2 K m (C ((2 : K) ^ k)) * (1 + (k : Jet2 K m) * mkJet2 K m (C (2 : K)⁻¹) * t ^ 2) := by
    rw [ringHom_map_unit_zpow]
    change ((ug ^ k : (Jet2 K m)ˣ) : Jet2 K m) = _
    rw [hug_eq, Commute.mul_zpow (Commute.all u2 u1g) k, Units.val_mul,
      jet2_C_unit_zpow K m (by norm_num : (2 : K) ≠ 0) u2 rfl k,
      jet2_one_add_sq_zpow K m (mkJet2 K m (C (2 : K)⁻¹)) u1g rfl k]
  let uf0 : (Jet2 K m)ˣ := Units.map (jetMap2 K m).toMonoidHom (f0Unit K m)
  have huf0 : (uf0 : Jet2 K m) = mkJet2 K m (C 2) := by
    change jetMap2 K m (algebraMap (OK K)[X] _ (mapOK K (f0Poly m))) = _
    rw [jetMap2_algebraMap, toT_f0Poly, map_add, map_mul, map_mul, map_pow, hJ3, mul_zero, zero_mul, add_zero]
  have hjet_f0 : jetMap2 K m ((f0Unit K m ^ l : (LocF K m)ˣ) : LocF K m) = mkJet2 K m (C ((2 : K) ^ l)) := by
    rw [ringHom_map_unit_zpow]; exact jet2_C_unit_zpow K m (by norm_num : (2 : K) ≠ 0) uf0 huf0 l
  have hjet_f : ∀ i : Fin (m + 1),
      jetMap2 K m ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m) =
        1 + (n i : Jet2 K m) * mkJet2 K m (C 3 * X ^ sExp i) * t ^ 2 := fun i => by
    let uf : (Jet2 K m)ˣ := Units.map (jetMap2 K m).toMonoidHom (fUnit K i)
    have huf : (uf : Jet2 K m) = 1 + mkJet2 K m (C 3 * X ^ sExp i) * t ^ 2 := by
      change jetMap2 K m (algebraMap (OK K)[X] _ (mapOK K (fPoly i))) = _
      rw [jetMap2_algebraMap, toT_fPoly, V_T_eq_tau2_sq_add_tau2_pow4]
      simp only [map_add, map_mul, map_pow, map_one, hJ3, mul_zero, zero_mul, add_zero]
      dsimp only [t]; rw [ht4, add_zero]; ring
    rw [ringHom_map_unit_zpow]
    exact jet2_one_add_sq_zpow K m (mkJet2 K m (C 3 * X ^ sExp i)) uf huf (n i)
  have hprod_f : jetMap2 K m (∏ i : Fin (m + 1), ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m)) =
      1 + (∑ i : Fin (m + 1), (n i : Jet2 K m) * mkJet2 K m (C 3 * X ^ sExp i)) * t ^ 2 := by
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hjet_f i), jet2_finset_prod_one_add_sq]
  let A_g := (k : Jet2 K m) * mkJet2 K m (C (2 : K)⁻¹)
  let A_f := ∑ i : Fin (m + 1), (n i : Jet2 K m) * mkJet2 K m (C 3 * X ^ sExp i)
  have hsum_L2 : A_g + A_f = mkJet2 K m (L2Poly K k n) := by
    have hk : A_g = mkJet2 K m (C ((k : K) * (2 : K)⁻¹)) := by
      have hk' : (k : Jet2 K m) = mkJet2 K m (C (k : K)) := by simp
      dsimp only [A_g]; rw [hk', ← map_mul, ← map_mul]
    have hni : ∀ i : Fin (m + 1), (n i : Jet2 K m) * mkJet2 K m (C 3 * X ^ sExp i) =
        mkJet2 K m (Polynomial.monomial (sExp i) (3 * (n i : K))) := fun i => by
      have hn : (n i : Jet2 K m) = mkJet2 K m (C (n i : K)) := by simp
      rw [hn, ← map_mul]; congr 1
      rw [← C_mul_X_pow_eq_monomial, map_mul]; ring
    rw [hk, show A_f = ∑ i, mkJet2 K m (Polynomial.monomial (sExp i) (3 * (n i : K))) from
      Finset.sum_congr rfl fun i _ => hni i, ← map_sum, ← map_add]; rfl
  let u2c := mkJet2 K m (C ((c : K) * (2 : K) ^ k * (2 : K) ^ l))
  have hu2c : mkJet2 K m (C (c : K)) * mkJet2 K m (C ((2 : K) ^ k)) * mkJet2 K m (C ((2 : K) ^ l)) = u2c := by
    dsimp only [u2c]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  unfold Uloc
  rw [map_mul, map_mul, map_mul, jetMap2_algebraMap, toT_C, hjet_g, hjet_f0, hprod_f]
  have hprod2 : (1 + A_g * t ^ 2) * (1 + A_f * t ^ 2) = 1 + (A_g + A_f) * t ^ 2 := by
    linear_combination (A_g * A_f) * ht4
  calc mkJet2 K m (C (c : K)) * (mkJet2 K m (C ((2 : K) ^ k)) * (1 + A_g * t ^ 2)) *
        mkJet2 K m (C ((2 : K) ^ l)) * (1 + A_f * t ^ 2)
      = (mkJet2 K m (C (c : K)) * mkJet2 K m (C ((2 : K) ^ k)) * mkJet2 K m (C ((2 : K) ^ l))) *
          ((1 + A_g * t ^ 2) * (1 + A_f * t ^ 2)) := by ring
    _ = u2c * (1 + mkJet2 K m (L2Poly K k n) * t ^ 2) := by rw [hu2c, hprod2, hsum_L2]
    _ = mkJet2 K m (C ((c : K) * (2 : K) ^ k * (2 : K) ^ l) +
          C ((c : K) * (2 : K) ^ k * (2 : K) ^ l) * L2Poly K k n * tau2_T K m ^ 2) := by
        dsimp only [u2c, t]; simp only [map_add, map_mul, map_pow]; ring

/-! ### Section 9: Modulo-17 norm constraint (`k ≠ 0`), quadratic root exclusion, and parameter pinning -/

local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

lemma intCast_norm_eq_of_dvd (K : Type) [Field K] [NumberField K] {q : ℕ} {x y : OK K}
    (h : (q : OK K) ∣ x - y) :
    (Algebra.norm ℤ x : ZMod q) = (Algebra.norm ℤ y : ZMod q) := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  obtain ⟨w, hw⟩ := h
  have hxy : x = y + (q : OK K) * w := by linear_combination hw
  rw [Algebra.norm_eq_matrix_det b x, Algebra.norm_eq_matrix_det b y]
  change (Int.castRingHom (ZMod q)) (Algebra.leftMulMatrix b x).det =
    (Int.castRingHom (ZMod q)) (Algebra.leftMulMatrix b y).det
  rw [RingHom.map_det, RingHom.map_det]
  congr 1; ext i j
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
    hxy, map_add, map_mul, map_natCast, Matrix.add_apply, Matrix.mul_apply, map_add]
  have hzero : (Int.castRingHom (ZMod q)) (∑ k, (q : Matrix _ _ ℤ) i k * Algebra.leftMulMatrix b w k j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul]
    have hq : (Int.castRingHom (ZMod q)) ((q : Matrix _ _ ℤ) i k) = 0 := by
      rw [Matrix.natCast_apply]; split_ifs <;> simp
    rw [hq, zero_mul]
  rw [hzero, add_zero]

lemma coeff_zero_FPoly (m : ℕ) : (FPoly m).coeff 0 = 6 := by
  unfold FPoly
  rw [mul_coeff_zero, mul_coeff_zero, coeff_zero_gPoly, coeff_zero_f0Poly]
  have hprod : (∏ i : Fin (m + 1), fPoly i).coeff 0 = 1 := by
    have h1 : ∀ s : Finset (Fin (m + 1)), (∏ i ∈ s, fPoly i).coeff 0 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, mul_coeff_zero, coeff_zero_fPoly, ih, mul_one]
    exact h1 Finset.univ
  rw [hprod]; norm_num

def redMod17 (K : Type) [Field K] (m : ℕ) :
    LocF K m →+* OK K ⧸ Ideal.span {((17 : ℕ) : OK K)} :=
  IsLocalization.Away.lift
    (g := (Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : OK K)})).comp (Polynomial.evalRingHom 0))
    (mapOK K (FPoly m)) (by
      have h0 : (Polynomial.evalRingHom (0 : OK K)) (mapOK K (FPoly m)) = (6 : OK K) := by
        simp only [coe_evalRingHom, ← coeff_zero_eq_eval_zero, mapOK, coe_mapRingHom, coeff_map,
          coeff_zero_FPoly, map_ofNat]
      rw [RingHom.comp_apply, h0, map_ofNat]
      refine isUnit_iff_exists_inv.mpr ⟨3, ?_⟩
      rw [← sub_eq_zero]
      have h17 : Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : OK K)}) ((17 : ℕ) : OK K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have h18 : (6 : OK K ⧸ Ideal.span {((17 : ℕ) : OK K)}) * 3 - 1 =
          Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : OK K)}) ((17 : ℕ) : OK K) := by
        rw [map_natCast]; norm_num
      rw [h18, h17])

lemma redMod17_algebraMap (K : Type) [Field K] (m : ℕ) (P : (OK K)[X]) :
    redMod17 K m (algebraMap (OK K)[X] (LocF K m) P) =
      Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : OK K)}) (P.coeff 0) := by
  unfold redMod17
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero]

lemma ok_mod17_constraints (K : Type) [Field K] [NumberField K] {m : ℕ}
    (hodd : Odd (Module.finrank ℚ K)) {c : OK K} {k l : ℤ} {n : Fin (m + 1) → ℤ}
    (hc_dvd : c ∣ (4 : OK K))
    (h17 : (17 : LocF K m) ∣ Uloc K c k l n - 3) :
    k ≠ 0 ∧ ¬ (k = -1 ∧ (c : K) * (2 : K) ^ l = 2) := by
  let Q17 := OK K ⧸ Ideal.span {((17 : ℕ) : OK K)}
  let mk17 : OK K →+* Q17 := Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : OK K)})
  have h17_zero : mk17 ((17 : ℕ) : OK K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hr17_17 : redMod17 K m 17 = 0 := by
    have : (17 : LocF K m) = algebraMap (OK K)[X] _ (C ((17 : ℕ) : OK K)) := by
      have hC : (C ((17 : ℕ) : OK K) : (OK K)[X]) = 17 := by rw [Nat.cast_ofNat, map_ofNat]
      rw [hC, map_ofNat]
    rw [this, redMod17_algebraMap, coeff_C_zero]; exact h17_zero
  let u3 : Q17ˣ := Units.map (redMod17 K m).toMonoidHom (gUnit K m)
  let u2 : Q17ˣ := Units.map (redMod17 K m).toMonoidHom (f0Unit K m)
  have hu3 : (u3 : Q17) = 3 := by
    change redMod17 K m (algebraMap (OK K)[X] _ (mapOK K (gPoly m))) = 3
    rw [redMod17_algebraMap]; simp [mapOK, coeff_map, coeff_zero_gPoly, map_ofNat]
  have hu2 : (u2 : Q17) = 2 := by
    change redMod17 K m (algebraMap (OK K)[X] _ (mapOK K (f0Poly m))) = 2
    rw [redMod17_algebraMap]; simp [mapOK, coeff_map, coeff_zero_f0Poly, map_ofNat]
  have hf_one : ∀ i : Fin (m + 1), redMod17 K m ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m) = 1 := fun i => by
    have hfi : Units.map (redMod17 K m).toMonoidHom (fUnit K i) = 1 := Units.ext (by
      change redMod17 K m (algebraMap (OK K)[X] _ (mapOK K (fPoly i))) = 1
      rw [redMod17_algebraMap]; simp [mapOK, coeff_map, coeff_zero_fPoly])
    rw [ringHom_map_unit_zpow, hfi, one_zpow, Units.val_one]
  have hrel : mk17 c * ((u3 ^ k : Q17ˣ) : Q17) * ((u2 ^ l : Q17ˣ) : Q17) = 3 := by
    obtain ⟨w, hw⟩ := h17
    have h1 := congrArg (redMod17 K m) hw
    rw [map_sub, map_mul, hr17_17, zero_mul, sub_eq_zero, map_ofNat] at h1
    unfold Uloc at h1
    rw [map_mul, map_mul, map_mul, redMod17_algebraMap, coeff_C_zero, map_prod,
      Finset.prod_eq_one (fun i _ => hf_one i), mul_one,
      ringHom_map_unit_zpow, ringHom_map_unit_zpow] at h1
    exact h1
  constructor
  · intro hk0
    subst hk0
    rw [zpow_zero, Units.val_one, mul_one] at hrel
    let lp : ℕ := l.toNat
    let ln : ℕ := (-l).toNat
    have hl_eq : l + (ln : ℤ) = (lp : ℤ) := by dsimp only [lp, ln]; omega
    have hmul := congrArg (fun x => x * ((u2 ^ (ln : ℤ) : Q17ˣ) : Q17)) hrel
    rw [mul_assoc, ← Units.val_mul, ← zpow_add, hl_eq, zpow_natCast, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu2] at hmul
    have hdvd17 : ((17 : ℕ) : OK K) ∣ c * (2 : OK K) ^ lp - 3 * (2 : OK K) ^ ln := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      change mk17 (c * (2 : OK K) ^ lp - 3 * (2 : OK K) ^ ln) = 0
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, hmul, sub_self]
    have hN_eq := intCast_norm_eq_of_dvd K hdvd17
    rw [map_mul, map_mul, map_pow, map_pow] at hN_eq
    have hN2 : Algebra.norm ℤ (2 : OK K) = 2 ^ Module.finrank ℚ K := by
      rw [← map_ofNat (algebraMap ℤ (OK K)) 2, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    have hN3 : Algebra.norm ℤ (3 : OK K) = 3 ^ Module.finrank ℚ K := by
      rw [← map_ofNat (algebraMap ℤ (OK K)) 3, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    rw [hN2, hN3] at hN_eq
    push_cast at hN_eq
    have hNc_pow8 : (Algebra.norm ℤ c : ZMod 17) ^ 8 = 1 := by
      have hNdvd : Algebra.norm ℤ c ∣ 2 ^ (2 * Module.finrank ℚ K) := by
        have h4 : (4 : OK K) = algebraMap ℤ (OK K) (2 ^ 2) := by norm_num
        rw [h4] at hc_dvd
        have hnd := map_dvd (Algebra.norm ℤ) hc_dvd
        rw [Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, ← pow_mul] at hnd
        exact hnd
      have habs : (Algebra.norm ℤ c).natAbs ∣ 2 ^ (2 * Module.finrank ℚ K) := by
        simpa using Int.natAbs_dvd_natAbs.mpr hNdvd
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp habs
      have hsign : Algebra.norm ℤ c = (2 ^ r : ℤ) ∨ Algebra.norm ℤ c = -(2 ^ r : ℤ) := by
        rcases Int.natAbs_eq (Algebra.norm ℤ c) with h | h
        · left; exact h.trans (by exact_mod_cast hr)
        · right; have : Algebra.norm ℤ c = -((Algebra.norm ℤ c).natAbs : ℤ) := by omega
          exact this.trans (by rw [hr]; push_cast; rfl)
      have h2_8 : (2 : ZMod 17) ^ 8 = 1 := by decide
      rcases hsign with h | h
      · rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, h2_8, one_pow]
      · rw [h]; push_cast
        rw [neg_pow, show (-1 : ZMod 17) ^ 8 = 1 by decide, one_mul, ← pow_mul, mul_comm, pow_mul, h2_8, one_pow]
    have h2_8 : (2 : ZMod 17) ^ 8 = 1 := by decide
    have h3_8 : (3 : ZMod 17) ^ 8 = -1 := by decide
    have h2p : ∀ a : ℕ, (2 : ZMod 17) ^ (Module.finrank ℚ K * (a * 8)) = 1 := fun a => by
      rw [show Module.finrank ℚ K * (a * 8) = 8 * (Module.finrank ℚ K * a) by ring, pow_mul, h2_8, one_pow]
    have hpow8 := congrArg (· ^ 8) hN_eq
    rw [mul_pow, mul_pow, hNc_pow8, one_mul,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      h2p lp, h2p ln, mul_comm (Module.finrank ℚ K) 8, pow_mul, h3_8, hodd.neg_one_pow, mul_one] at hpow8
    exact absurd hpow8 (by decide)
  · rintro ⟨hk, hcl⟩
    subst hk
    have hcl_mk : mk17 c * ((u2 ^ l : Q17ˣ) : Q17) = 2 := by
      let lp : ℕ := l.toNat
      let ln : ℕ := (-l).toNat
      have hl_eq : l + (ln : ℤ) = (lp : ℤ) := by dsimp only [lp, ln]; omega
      have hOK_eq : c * (2 : OK K) ^ lp = 2 * (2 : OK K) ^ ln := by
        apply Subtype.ext
        change (c : K) * (2 : K) ^ lp = 2 * (2 : K) ^ ln
        have hmul := congrArg (fun x : K => x * (2 : K) ^ (ln : ℤ)) hcl
        rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : K) ≠ 0), hl_eq, zpow_natCast, zpow_natCast] at hmul
        exact hmul
      have hmk := congrArg mk17 hOK_eq
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat] at hmk
      have hmul2 := congrArg (fun x : Q17 => x * ((u2 ^ (-(ln : ℤ)) : Q17ˣ) : Q17)) hmk
      have hpow_p : (2 : Q17) ^ lp = ((u2 ^ (lp : ℤ) : Q17ˣ) : Q17) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hu2]
      have hpow_n : (2 : Q17) ^ ln = ((u2 ^ (ln : ℤ) : Q17ˣ) : Q17) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hu2]
      rw [hpow_p, hpow_n, mul_assoc, mul_assoc, ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one,
        show (lp : ℤ) + -(ln : ℤ) = l by omega] at hmul2
      exact hmul2
    have hmul3 := congrArg (fun x : Q17 => x * (u3 : Q17)) hrel
    rw [show mk17 c * ((u3 ^ (-1 : ℤ) : Q17ˣ) : Q17) * ((u2 ^ l : Q17ˣ) : Q17) * (u3 : Q17) =
      (mk17 c * ((u2 ^ l : Q17ˣ) : Q17)) * (((u3 ^ (-1 : ℤ) : Q17ˣ) : Q17) * (u3 : Q17)) by ring,
      hcl_mk, zpow_neg_one, Units.inv_mul, mul_one, hu3] at hmul3
    have hdvd7 : ((17 : ℕ) : OK K) ∣ (7 : OK K) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      change mk17 (7 : OK K) = 0
      have h7 : (7 : OK K) = 3 * 3 - 2 := by norm_num
      rw [h7, map_sub, map_mul, map_ofNat, map_ofNat, ← hmul3, sub_self]
    have hdvd7_int : (17 : ℤ) ∣ 7 := int_dvd_of_OK_dvd K (by decide) (by simpa using hdvd7)
    omega

lemma not_root_quad57 (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) (u : K) : 4 * u ^ 2 - 5 * u - 2 ≠ 0 := by
  intro h0
  let s : K := 8 * u - 5
  have hs : s ^ 2 = 57 := by dsimp only [s]; linear_combination 16 * h0
  let P57 : ℚ[X] := X ^ 2 - C 57
  have hP57_deg : P57.natDegree = 2 := by
    dsimp only [P57]; rw [natDegree_X_pow_sub_C]
  have hP57_monic : P57.Monic := by
    dsimp only [P57]; exact monic_X_pow_sub_C 57 (by decide)
  have hP57_irr : Irreducible P57 := by
    refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro A B hab
    have hAne : A ≠ 0 := fun h => hP57_monic.ne_zero (by rw [hab, h, zero_mul])
    have hBne : B ≠ 0 := fun h => hP57_monic.ne_zero (by rw [hab, h, mul_zero])
    have hsum : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hAne hBne, ← hab, hP57_deg]
    by_cases hA0 : A.natDegree = 0
    · exact Or.inl (isUnit_iff.mpr ⟨A.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => hAne (by rw [eq_C_of_natDegree_eq_zero hA0, hc, map_zero])), (eq_C_of_natDegree_eq_zero hA0).symm⟩)
    · by_cases hB0 : B.natDegree = 0
      · exact Or.inr (isUnit_iff.mpr ⟨B.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => hBne (by rw [eq_C_of_natDegree_eq_zero hB0, hc, map_zero])), (eq_C_of_natDegree_eq_zero hB0).symm⟩)
      · exfalso
        have hA1 : A.natDegree = 1 := by omega
        let q : ℚ := -A.coeff 0 / A.coeff 1
        have hA1_ne : A.coeff 1 ≠ 0 := by rw [← hA1, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hAne
        have hAq : eval q A = 0 := by
          rw [eq_X_add_C_of_degree_le_one (p := A) (degree_le_natDegree.trans (by rw [hA1]; exact le_rfl)),
            eval_add, eval_mul, eval_C, eval_X, eval_C]
          dsimp only [q]; field_simp [hA1_ne]; ring
        have hq2 : q ^ 2 = 57 := by
          have h1 := congrArg (eval q) hab
          rw [eval_mul, hAq, zero_mul] at h1
          dsimp only [P57] at h1
          simp only [eval_sub, eval_pow, eval_X, eval_C] at h1
          linarith
        have hq_int : IsIntegral ℤ q :=
          ⟨X ^ 2 - C 57, monic_X_pow_sub_C 57 (by decide), by simp [hq2]⟩
        obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hq_int
        have hz2 : z ^ 2 = 57 := by
          have hz' : (z : ℚ) = q := by simpa using hz
          have : ((z ^ 2 : ℤ) : ℚ) = ((57 : ℤ) : ℚ) := by push_cast; rw [hz', hq2]
          exact_mod_cast this
        rcases le_or_gt z 7 with h1 | h2
        · rcases le_or_gt z (-8) with h3 | h4
          · nlinarith
          · have : z ^ 2 ≤ 49 := by nlinarith
            omega
        · nlinarith
  have : Fact (Irreducible P57) := ⟨hP57_irr⟩
  let E := AdjoinRoot P57
  let _ : Field E := AdjoinRoot.instField
  have hroot : Polynomial.aeval s P57 = 0 := by
    dsimp only [P57]; simp only [map_sub, map_pow, aeval_X, map_ofNat, hs, sub_self]
  let φ : E →ₐ[ℚ] K := AdjoinRoot.liftAlgHom P57 (Algebra.ofId ℚ K) s hroot
  let _ : Algebra E K := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have hfin_QE : Module.finrank ℚ E = 2 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hP57_irr.ne_zero), Fintype.card_fin, hP57_deg]
  have hmul := Module.finrank_mul_finrank ℚ E K
  rw [hfin_QE] at hmul
  obtain ⟨t, ht⟩ := hodd
  omega

/-! ### Section 10: Quintic curve predicate, forward construction, reverse extraction, and extra properties -/

def solK (K : Type) [Field K] (e : ℕ) (x y : RatFunc K) : Prop :=
  let U : Polynomial (RatFunc K) := Polynomial.X
  Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * y) * U)
    ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * (e : RatFunc K)) * (U - 1)) -
      Polynomial.C (7 + 17 * x) * U) = 0

lemma sol_of_root (K : Type) [Field K] [CharZero K] (e : ℕ) (x y r : RatFunc K)
    (hx : r * (7 + 17 * x) = (r - 1) ^ 2 * (r - 2) * (1 + 17 * (e : RatFunc K) * (r - 1)))
    (hy : r * (14 + 17 * y) = (r - 1) ^ 3 * (r - 2) ^ 2) : solK K e x y := by
  unfold solK
  rw [resultant_eq_zero_iff]
  refine ⟨Or.inl ?_, ?_⟩
  · intro hf
    have := congrArg (eval 0) hf
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero, eval_ofNat] at this
    norm_num at this
  · rintro ⟨a, b, hab⟩
    have := congrArg (eval r) hab
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at this
    have h1 : (r - 1) ^ 3 * (r - 2) ^ 2 - (14 + 17 * y) * r = 0 := by linear_combination -hy
    have h2 : (r - 1) ^ 2 * (r - 2) * (1 + 17 * (e : RatFunc K) * (r - 1)) - (7 + 17 * x) * r = 0 := by
      linear_combination -hx
    rw [h1, h2, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this

lemma sol_res (K : Type) [Field K] [CharZero K] {m : ℕ} (e : ℕ) (x y : LocF K m)
    (h : solK K e (locMap K m x) (locMap K m y)) :
    let U : Polynomial (LocF K m) := Polynomial.X
    Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * y) * U)
      ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * (e : LocF K m)) * (U - 1)) -
        Polynomial.C (7 + 17 * x) * U) = 0 := by
  intro U
  unfold solK at h
  let fB : (LocF K m)[X] := (U - 1) ^ 3 * (U - 2) ^ 2 - C (14 + 17 * y) * U
  let gB : (LocF K m)[X] :=
    (U - 1) ^ 2 * (U - 2) * (1 + C (17 * (e : LocF K m)) * (U - 1)) - C (7 + 17 * x) * U
  have hf : ((X - 1) ^ 3 * (X - 2) ^ 2 - C (14 + 17 * locMap K m y) * X : (RatFunc K)[X]) =
      fB.map (locMap K m) := by
    simp [fB, U, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (locMap K m)]
  have hg : ((X - 1) ^ 2 * (X - 2) * (1 + C (17 * (e : RatFunc K)) * (X - 1)) -
      C (7 + 17 * locMap K m x) * X : (RatFunc K)[X]) = gB.map (locMap K m) := by
    simp [gB, U, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (locMap K m)]
  simp only [] at h
  rw [hf, hg, natDegree_map_eq_of_injective (locMap_injective K m),
    natDegree_map_eq_of_injective (locMap_injective K m), resultant_map_map] at h
  exact (locMap_injective K m) (h.trans (map_zero _).symm)

def xP {R : Type} [CommRing R] (w e : R) : R :=
  83521 * e * w ^ 4 + 34391 * e * w ^ 3 + 5202 * e * w ^ 2 + 340 * e * w + 8 * e +
    289 * w ^ 3 + 85 * w ^ 2 + w - 1

def yP {R : Type} [CommRing R] (w : R) : R :=
  83521 * w ^ 5 + 39304 * w ^ 4 + 7225 * w ^ 3 + 646 * w ^ 2 + 14 * w - 2

lemma mapOK_C_ofNat (K : Type) [Field K] (n : ℕ) :
    mapOK K (C (n : ℤ)) = (n : (OK K)[X]) := by
  unfold mapOK; rw [coe_mapRingHom, Polynomial.map_C, map_natCast, map_natCast]

lemma Uloc_one_mod17 (K : Type) [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    ∃ w : LocF K m, Uloc K 1 1 0 n = 3 + 17 * w := by
  let I17 : Ideal (LocF K m) := Ideal.span {(17 : LocF K m)}
  let mk : LocF K m →+* LocF K m ⧸ I17 := Ideal.Quotient.mk I17
  have h17_0 : mk 17 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hTP_0 : ∀ k : ℕ, 0 < k → mk (algebraMap (OK K)[X] (LocF K m) (mapOK K (TPoly ^ k))) = 0 := fun k hk => by
    have hT : TPoly ^ k = C ((17 : ℕ) : ℤ) * (C (qInt ^ (k - 1)) * X ^ k) := by
      rw [TPoly_pow, ← mul_assoc, ← map_mul, show ((17 : ℕ) : ℤ) = qInt from rfl, ← pow_succ', Nat.sub_add_cancel hk]
    rw [hT, map_mul, map_mul, map_mul, mapOK_C_ofNat, map_natCast, Nat.cast_ofNat, h17_0, zero_mul]
  have hg_3 : mk (gUnit K m : LocF K m) = 3 := by
    change mk (algebraMap (OK K)[X] (LocF K m) (mapOK K (gPoly m))) = 3
    rw [gPoly_expand, show C (3 : ℤ) = C ((3 : ℕ) : ℤ) from rfl,
      map_add, map_add, map_add, map_add, map_add, map_add,
      map_mul, map_mul, map_mul,
      hTP_0 (dDeg m) (dDeg_pos m), hTP_0 (2 * dDeg m) (by have := dDeg_pos m; omega),
      mul_zero, add_zero, add_zero, mapOK_C_ofNat, map_natCast, map_natCast, Nat.cast_ofNat]
  have hf_1 : ∀ i : Fin (m + 1), mk (fUnit K i : LocF K m) = 1 := fun i => by
    change mk (algebraMap (OK K)[X] (LocF K m) (mapOK K (fPoly i))) = 1
    unfold fPoly
    have hpos2 : 0 < degF i - 9 * dDeg m := by have := nine_mul_dDeg_lt_degF i; omega
    simp only [map_add, map_mul, map_one, hTP_0 (sExp i) (sExp_pos i), hTP_0 (degF i - 9 * dDeg m) hpos2,
      mul_zero, add_zero]
  have hU_3 : mk (Uloc K 1 1 0 n) = 3 := by
    unfold Uloc
    rw [map_one, map_one, one_mul, zpow_one, zpow_zero, Units.val_one, mul_one,
      map_mul, hg_3, map_prod]
    have hfp : ∀ i : Fin (m + 1), mk ((fUnit K i ^ n i : (LocF K m)ˣ) : LocF K m) = 1 := fun i => by
      have hfi : Units.map mk.toMonoidHom (fUnit K i) = 1 := Units.ext (hf_1 i)
      rw [ringHom_map_unit_zpow, hfi, one_zpow, Units.val_one]
    rw [Finset.prod_eq_one (fun i _ => hfp i), mul_one]
  have hmem : Uloc K 1 1 0 n - 3 ∈ I17 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mk (Uloc K 1 1 0 n - 3) = 0
    rw [map_sub, hU_3, map_ofNat, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨w, by linear_combination hw⟩

lemma exists_range_sol (K : Type) [Field K] [CharZero K] (m e : ℕ) :
    ∃ x ∈ (locAlgHom K m).range, ∃ y ∈ (locAlgHom K m).range, solK K e x y := by
  let B := LocF K m
  let n0 : Fin (m + 1) → ℤ := fun _ => 0
  obtain ⟨w, hw⟩ := Uloc_one_mod17 K n0
  have hg_eq : (gUnit K m : B) = Uloc K 1 1 0 n0 := by
    unfold Uloc; simp [n0]
  rw [← hg_eq] at hw
  let xb : B := xP w (e : B) * (((gUnit K m)⁻¹ : Bˣ) : B)
  let yb : B := yP w * (((gUnit K m)⁻¹ : Bˣ) : B)
  have hgu : (gUnit K m : B) * (((gUnit K m)⁻¹ : Bˣ) : B) = 1 := Units.mul_inv (gUnit K m)
  have hx_eq : (gUnit K m : B) * (7 + 17 * xb) =
      ((gUnit K m : B) - 1) ^ 2 * ((gUnit K m : B) - 2) * (1 + 17 * (e : B) * ((gUnit K m : B) - 1)) := by
    have key : 7 * (gUnit K m : B) + 17 * xP w (e : B) =
        ((gUnit K m : B) - 1) ^ 2 * ((gUnit K m : B) - 2) * (1 + 17 * (e : B) * ((gUnit K m : B) - 1)) := by
      rw [hw, xP]; ring
    dsimp only [xb]; linear_combination (17 * xP w (e : B)) * hgu + key
  have hy_eq : (gUnit K m : B) * (14 + 17 * yb) =
      ((gUnit K m : B) - 1) ^ 3 * ((gUnit K m : B) - 2) ^ 2 := by
    have key : 14 * (gUnit K m : B) + 17 * yP w =
        ((gUnit K m : B) - 1) ^ 3 * ((gUnit K m : B) - 2) ^ 2 := by
      rw [hw, yP]; ring
    dsimp only [yb]; linear_combination (17 * yP w) * hgu + key
  refine ⟨locMap K m xb, ⟨xb, rfl⟩, locMap K m yb, ⟨yb, rfl⟩, ?_⟩
  apply sol_of_root K e _ _ (locMap K m (gUnit K m : B))
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast] using congrArg (locMap K m) hx_eq
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using congrArg (locMap K m) hy_eq

lemma forward_construct (K : Type) [Field K] [CharZero K] {m e : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hH : ∀ q ∈ H, q.totalDegree ≤ 2)
    (n : Fin (m + 1) → ℤ) (hn0 : n 0 = (e : ℤ)) (hnH : ∀ q ∈ H, MvPolynomial.eval n q = 0) :
    ∃ x ∈ A_loc K H, ∃ y ∈ A_loc K H, solK K e (locMap K m x) (locMap K m y) := by
  let B := LocF K m
  let Uu : Bˣ := gUnit K m * ∏ i : Fin (m + 1), fUnit K i ^ n i
  have hUu_val : (Uu : B) = Uloc K 1 1 0 n := by
    unfold Uloc; rw [map_one, map_one, one_mul, zpow_one, zpow_zero, Units.val_one, mul_one]
    dsimp only [Uu]; rw [Units.val_mul]; congr 1
    exact map_prod (Units.coeHom B) (fun i => fUnit K i ^ n i) Finset.univ
  obtain ⟨w, hw⟩ := Uloc_one_mod17 K n
  rw [← hUu_val] at hw
  let xb : B := xP w (e : B) * ((Uu⁻¹ : Bˣ) : B)
  let yb : B := yP w * ((Uu⁻¹ : Bˣ) : B)
  have hUu_mul : (Uu : B) * ((Uu⁻¹ : Bˣ) : B) = 1 := Units.mul_inv Uu
  have hx_eq : (Uu : B) * (7 + 17 * xb) =
      ((Uu : B) - 1) ^ 2 * ((Uu : B) - 2) * (1 + 17 * (e : B) * ((Uu : B) - 1)) := by
    have key : 7 * (Uu : B) + 17 * xP w (e : B) =
        ((Uu : B) - 1) ^ 2 * ((Uu : B) - 2) * (1 + 17 * (e : B) * ((Uu : B) - 1)) := by
      rw [hw, xP]; ring
    dsimp only [xb]; linear_combination (17 * xP w (e : B)) * hUu_mul + key
  have hy_eq : (Uu : B) * (14 + 17 * yb) = ((Uu : B) - 1) ^ 3 * ((Uu : B) - 2) ^ 2 := by
    have key : 14 * (Uu : B) + 17 * yP w = ((Uu : B) - 1) ^ 3 * ((Uu : B) - 2) ^ 2 := by
      rw [hw, yP]; ring
    dsimp only [yb]; linear_combination (17 * yP w) * hUu_mul + key
  -- Jet1 and Jet2 of Uu
  obtain ⟨z₂, hz₂⟩ := jet1_Uloc K (1 : OK K) 1 0 n
  have h1_c : (((1 : OK K) : K) * (2 : K) ^ (0 : ℤ)) = 1 := by simp
  rw [h1_c, map_one, one_mul, L1PolyK_one, ← hUu_val] at hz₂
  have hj2 := jet2_Uloc K (1 : OK K) 1 0 n
  have h2_c : (((1 : OK K) : K) * (2 : K) ^ (1 : ℤ) * (2 : K) ^ (0 : ℤ)) = 2 := by simp
  rw [h2_c, ← hUu_val] at hj2
  let t₁ := mkJet1 K m (tau1_T K m)
  let t₂ := mkJet2 K m (tau2_T K m)
  have ht₁3 : t₁ ^ 3 = 0 := mkJet1_tau1_pow_three K m
  have ht₂3 : t₂ ^ 3 = 0 := mkJet2_tau2_pow_three K m
  have ht₂4 : t₂ ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ht₂3, zero_mul]
  -- yb ∈ A_loc K H
  have hy_mem : yb ∈ A_loc K H := by
    have h17_1 : mkJet1 K m (C (17 : K)⁻¹) * (17 : Jet1 K m) = 1 := by
      rw [show (17 : Jet1 K m) = mkJet1 K m (C 17) from by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul]; norm_num
    have h17_2 : mkJet2 K m (C (17 : K)⁻¹) * (17 : Jet2 K m) = 1 := by
      rw [show (17 : Jet2 K m) = mkJet2 K m (C 17) from by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul]; norm_num
    have hy1 : jetMap1 K m yb = mkJet1 K m (C (-14 * (17 : K)⁻¹) + 0 * tau1_T K m ^ 2) := by
      have h1 := congrArg (jetMap1 K m) hy_eq
      have hcube : (jetMap1 K m (Uu : B) - 1) ^ 3 = 0 := by
        rw [hz₂, map_add, map_one, map_mul]
        let a := mkJet1 K m (L1Poly K n)
        change (1 + a * t₁ + z₂ * t₁ ^ 2 - 1) ^ 3 = 0
        linear_combination (a ^ 3 + 3 * a ^ 2 * z₂ * t₁ + 3 * a * z₂ ^ 2 * t₁ ^ 2 + z₂ ^ 3 * t₁ ^ 3) * ht₁3
      rw [map_mul, map_mul, map_pow, map_sub, map_one, hcube, zero_mul] at h1
      have h14 : (14 : Jet1 K m) + 17 * jetMap1 K m yb = 0 := by
        have hmul := congrArg (fun z => jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * z) h1
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, mul_zero,
          map_add, map_mul, map_ofNat, map_ofNat] at hmul
        exact hmul
      have h17y : (17 : Jet1 K m) * jetMap1 K m yb = -mkJet1 K m (C 14) := by
        rw [show mkJet1 K m (C (14 : K)) = 14 from by rw [map_ofNat, map_ofNat]]; linear_combination h14
      rw [zero_mul, add_zero]
      calc jetMap1 K m yb = (mkJet1 K m (C (17 : K)⁻¹) * 17) * jetMap1 K m yb := by rw [h17_1, one_mul]
        _ = mkJet1 K m (C (17 : K)⁻¹) * (17 * jetMap1 K m yb) := by rw [mul_assoc]
        _ = mkJet1 K m (C (17 : K)⁻¹) * -mkJet1 K m (C 14) := by rw [h17y]
        _ = mkJet1 K m (C (-14 * (17 : K)⁻¹)) := by rw [← map_neg, ← map_mul, ← map_neg, ← map_mul]; congr 2; ring
    have hy2 : jetMap2 K m yb = mkJet2 K m (C (-14 * (17 : K)⁻¹) + 0 * tau2_T K m ^ 2) := by
      have h1 := congrArg (jetMap2 K m) hy_eq
      have hsq : (jetMap2 K m (Uu : B) - 2) ^ 2 = 0 := by
        rw [hj2, map_add, map_mul, map_pow]
        have h2c : mkJet2 K m (C (2 : K)) = 2 := by rw [map_ofNat, map_ofNat]
        rw [h2c]
        let b := mkJet2 K m (C 2 * L2Poly K 1 n)
        change (2 + b * t₂ ^ 2 - 2) ^ 2 = 0
        linear_combination b ^ 2 * ht₂4
      simp only [map_mul, map_pow, map_sub, map_one, map_ofNat] at h1
      rw [hsq, mul_zero] at h1
      have h14 : (14 : Jet2 K m) + 17 * jetMap2 K m yb = 0 := by
        have hmul := congrArg (fun z => jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * z) h1
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, mul_zero,
          map_add, map_mul, map_ofNat, map_ofNat] at hmul
        exact hmul
      have h17y : (17 : Jet2 K m) * jetMap2 K m yb = -mkJet2 K m (C 14) := by
        rw [show mkJet2 K m (C (14 : K)) = 14 from by rw [map_ofNat, map_ofNat]]; linear_combination h14
      rw [zero_mul, add_zero]
      calc jetMap2 K m yb = (mkJet2 K m (C (17 : K)⁻¹) * 17) * jetMap2 K m yb := by rw [h17_2, one_mul]
        _ = mkJet2 K m (C (17 : K)⁻¹) * (17 * jetMap2 K m yb) := by rw [mul_assoc]
        _ = mkJet2 K m (C (17 : K)⁻¹) * -mkJet2 K m (C 14) := by rw [h17y]
        _ = mkJet2 K m (C (-14 * (17 : K)⁻¹)) := by rw [← map_neg, ← map_mul, ← map_neg, ← map_mul]; congr 2; ring
    exact ⟨-14 * (17 : K)⁻¹, 0, 0, by have := dDeg_pos m; simp; omega, by simp [dDeg_pos m],
      fun _ _ => by simp, by simp, hy1, hy2⟩
  -- xb ∈ A_loc K H
  have hx_mem : xb ∈ A_loc K H := by
    let v₁ : K[X] := C (-(17 : K)⁻¹) * L1Poly K n ^ 2
    let v₂ : K[X] := C ((1 + 17 * (e : K)) * (17 : K)⁻¹) * L2Poly K 1 n
    have hv1_deg : v₁.natDegree < 2 * dDeg m := by
      have h1 : (C (-(17 : K)⁻¹) * L1Poly K n ^ 2).natDegree < dDeg m :=
        (natDegree_C_mul_le (-(17 : K)⁻¹) (L1Poly K n ^ 2)).trans_lt (natDegree_L1Poly_sq_lt K n)
      change (C (-(17 : K)⁻¹) * L1Poly K n ^ 2).natDegree < 2 * dDeg m
      omega
    have hv2_deg : v₂.natDegree < dDeg m :=
      (natDegree_C_mul_le _ _).trans_lt (natDegree_L2Poly_lt K 1 n)
    have hv1_phi : ∀ q ∈ H, phiQ K q v₁ = 0 := fun q hq => by
      dsimp only [v₁]
      rw [Polynomial.C_mul', map_smul, phiQ_L1Poly_sq K q (hH q hq) n, hnH q hq]; simp
    have hpin : 17 * v₁.coeff 1 = 12 * v₂.coeff 0 + 6 * v₁.coeff 0 := by
      have ⟨hc0, hc1, _⟩ := L1Poly_sq_coeffs K n
      have h1_c1 : (L1Poly K n ^ 2).coeff 1 = -6 * (n 0 : K) := by
        simpa [sExp] using (hc1 0).1
      dsimp only [v₁, v₂]
      rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, hc0, h1_c1, coeff_zero_L2Poly, hn0]
      push_cast
      have h17ne : (17 : K) ≠ 0 := by norm_num
      field_simp [h17ne]; ring
    have h17_1 : mkJet1 K m (C (17 : K)⁻¹) * (17 : Jet1 K m) = 1 := by
      rw [show (17 : Jet1 K m) = mkJet1 K m (C 17) from by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul]; norm_num
    have h17_2 : mkJet2 K m (C (17 : K)⁻¹) * (17 : Jet2 K m) = 1 := by
      rw [show (17 : Jet2 K m) = mkJet2 K m (C 17) from by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul]; norm_num
    have hx1 : jetMap1 K m xb = mkJet1 K m (C (-7 * (17 : K)⁻¹) + v₁ * tau1_T K m ^ 2) := by
      have h1 := congrArg (jetMap1 K m) hx_eq
      rw [map_mul (jetMap1 K m) (Uu : B) (7 + 17 * xb)] at h1
      simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_natCast] at h1
      have h1' : jetMap1 K m (Uu : B) * (7 + 17 * jetMap1 K m xb) =
          (jetMap1 K m (Uu : B) - 1) ^ 2 * (jetMap1 K m (Uu : B) - 2) *
          (1 + 17 * (e : Jet1 K m) * (jetMap1 K m (Uu : B) - 1)) := by
        simpa only [map_add, map_mul, map_ofNat] using h1
      let a := mkJet1 K m (L1Poly K n)
      have hUu1 : jetMap1 K m (Uu : B) = 1 + a * t₁ + z₂ * t₁ ^ 2 := by
        rw [hz₂, map_add, map_one, map_mul]
      have hRHS1 : (jetMap1 K m (Uu : B) - 1) ^ 2 * (jetMap1 K m (Uu : B) - 2) *
          (1 + 17 * (e : Jet1 K m) * (jetMap1 K m (Uu : B) - 1)) = -(a ^ 2) * t₁ ^ 2 := by
        rw [hUu1]
        have hsq : (1 + a * t₁ + z₂ * t₁ ^ 2 - 1) ^ 2 = a ^ 2 * t₁ ^ 2 := by
          linear_combination (2 * a * z₂ + z₂ ^ 2 * t₁) * ht₁3
        rw [hsq]
        linear_combination (a ^ 2 * (a + z₂ * t₁) * (1 + 17 * (e : Jet1 K m) * (a * t₁ + z₂ * t₁ ^ 2)) +
          a ^ 2 * (-1) * 17 * (e : Jet1 K m) * (a + z₂ * t₁)) * ht₁3
      rw [hRHS1] at h1'
      have hUinv_t2 : jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * t₁ ^ 2 = t₁ ^ 2 := by
        have hU_t2 : jetMap1 K m (Uu : B) * t₁ ^ 2 = t₁ ^ 2 := by
          rw [hUu1]; linear_combination (a + z₂ * t₁) * ht₁3
        calc jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * t₁ ^ 2
            = jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * (jetMap1 K m (Uu : B) * t₁ ^ 2) := by rw [hU_t2]
          _ = (jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * jetMap1 K m (Uu : B)) * t₁ ^ 2 := by rw [mul_assoc]
          _ = t₁ ^ 2 := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
      have h7x : (7 : Jet1 K m) + 17 * jetMap1 K m xb = -(a ^ 2) * t₁ ^ 2 := by
        have hmul := congrArg (fun z => jetMap1 K m ((Uu⁻¹ : Bˣ) : B) * z) h1'
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
        rw [hmul]; linear_combination -(a ^ 2) * hUinv_t2
      have h17x : (17 : Jet1 K m) * jetMap1 K m xb = -(a ^ 2) * t₁ ^ 2 - mkJet1 K m (C 7) := by
        rw [show mkJet1 K m (C (7 : K)) = 7 from by rw [map_ofNat, map_ofNat]]; linear_combination h7x
      calc jetMap1 K m xb = (mkJet1 K m (C (17 : K)⁻¹) * 17) * jetMap1 K m xb := by rw [h17_1, one_mul]
        _ = mkJet1 K m (C (17 : K)⁻¹) * (17 * jetMap1 K m xb) := by rw [mul_assoc]
        _ = mkJet1 K m (C (17 : K)⁻¹) * (-(a ^ 2) * t₁ ^ 2 - mkJet1 K m (C 7)) := by rw [h17x]
        _ = mkJet1 K m (C (-7 * (17 : K)⁻¹) + v₁ * tau1_T K m ^ 2) := by
            dsimp only [v₁, a, t₁]
            simp only [map_add, map_mul, map_pow, map_neg]
            ring
    have hx2 : jetMap2 K m xb = mkJet2 K m (C (-7 * (17 : K)⁻¹) + v₂ * tau2_T K m ^ 2) := by
      have h1 := congrArg (jetMap2 K m) hx_eq
      rw [map_mul (jetMap2 K m) (Uu : B) (7 + 17 * xb)] at h1
      simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_natCast] at h1
      have h1' : jetMap2 K m (Uu : B) * (7 + 17 * jetMap2 K m xb) =
          (jetMap2 K m (Uu : B) - 1) ^ 2 * (jetMap2 K m (Uu : B) - 2) *
          (1 + 17 * (e : Jet2 K m) * (jetMap2 K m (Uu : B) - 1)) := by
        simpa only [map_add, map_mul, map_ofNat] using h1
      let b := mkJet2 K m (C 2 * L2Poly K 1 n)
      have hUu2 : jetMap2 K m (Uu : B) = 2 + b * t₂ ^ 2 := by
        rw [hj2, map_add, map_mul, map_pow]; simp only [b, t₂, map_ofNat]
      have hRHS2 : (jetMap2 K m (Uu : B) - 1) ^ 2 * (jetMap2 K m (Uu : B) - 2) *
          (1 + 17 * (e : Jet2 K m) * (jetMap2 K m (Uu : B) - 1)) =
          (1 + 17 * (e : Jet2 K m)) * b * t₂ ^ 2 := by
        rw [hUu2]
        linear_combination ((2 * b + b ^ 2 * t₂ ^ 2) * b * (1 + 17 * (e : Jet2 K m) * (1 + b * t₂ ^ 2)) +
          b * 17 * (e : Jet2 K m) * b) * ht₂4
      rw [hRHS2] at h1'
      have hUinv_t2 : jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * t₂ ^ 2 = mkJet2 K m (C (2 : K)⁻¹) * t₂ ^ 2 := by
        have hU_t2 : jetMap2 K m (Uu : B) * t₂ ^ 2 = mkJet2 K m (C 2) * t₂ ^ 2 := by
          rw [hUu2, show mkJet2 K m (C (2 : K)) = 2 from by rw [map_ofNat, map_ofNat]]; linear_combination b * ht₂4
        have h2inv : mkJet2 K m (C (2 : K)⁻¹) * mkJet2 K m (C 2) = 1 := by rw [← map_mul, ← map_mul]; norm_num
        calc jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * t₂ ^ 2
            = (mkJet2 K m (C (2 : K)⁻¹) * mkJet2 K m (C 2)) * (jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * t₂ ^ 2) := by rw [h2inv, one_mul]
          _ = mkJet2 K m (C (2 : K)⁻¹) * (jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * (mkJet2 K m (C 2) * t₂ ^ 2)) := by ring
          _ = mkJet2 K m (C (2 : K)⁻¹) * (jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * (jetMap2 K m (Uu : B) * t₂ ^ 2)) := by rw [← hU_t2]
          _ = mkJet2 K m (C (2 : K)⁻¹) * ((jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * jetMap2 K m (Uu : B)) * t₂ ^ 2) := by ring
          _ = mkJet2 K m (C (2 : K)⁻¹) * t₂ ^ 2 := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
      have h7x : (7 : Jet2 K m) + 17 * jetMap2 K m xb =
          (1 + 17 * (e : Jet2 K m)) * mkJet2 K m (L2Poly K 1 n) * t₂ ^ 2 := by
        have hmul := congrArg (fun z => jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * z) h1'
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
        rw [hmul]
        have h2b : mkJet2 K m (C (2 : K)⁻¹) * b = mkJet2 K m (L2Poly K 1 n) := by
          dsimp only [b]; rw [← map_mul, ← mul_assoc, ← map_mul]; norm_num
        calc jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * ((1 + 17 * (e : Jet2 K m)) * b * t₂ ^ 2)
            = (1 + 17 * (e : Jet2 K m)) * b * (jetMap2 K m ((Uu⁻¹ : Bˣ) : B) * t₂ ^ 2) := by ring
          _ = (1 + 17 * (e : Jet2 K m)) * (mkJet2 K m (C (2 : K)⁻¹) * b) * t₂ ^ 2 := by rw [hUinv_t2]; ring
          _ = (1 + 17 * (e : Jet2 K m)) * mkJet2 K m (L2Poly K 1 n) * t₂ ^ 2 := by rw [h2b]
      have h17x : (17 : Jet2 K m) * jetMap2 K m xb =
          (1 + 17 * (e : Jet2 K m)) * mkJet2 K m (L2Poly K 1 n) * t₂ ^ 2 - mkJet2 K m (C 7) := by
        rw [show mkJet2 K m (C (7 : K)) = 7 from by rw [map_ofNat, map_ofNat]]; linear_combination h7x
      calc jetMap2 K m xb = (mkJet2 K m (C (17 : K)⁻¹) * 17) * jetMap2 K m xb := by rw [h17_2, one_mul]
        _ = mkJet2 K m (C (17 : K)⁻¹) * (17 * jetMap2 K m xb) := by rw [mul_assoc]
        _ = mkJet2 K m (C (17 : K)⁻¹) * ((1 + 17 * (e : Jet2 K m)) * mkJet2 K m (L2Poly K 1 n) * t₂ ^ 2 - mkJet2 K m (C 7)) := by rw [h17x]
        _ = mkJet2 K m (C (-7 * (17 : K)⁻¹) + v₂ * tau2_T K m ^ 2) := by
            dsimp only [v₂, t₂]
            simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast]
            ring
    exact ⟨-7 * (17 : K)⁻¹, v₁, v₂, hv1_deg, hv2_deg, hv1_phi, hpin, hx1, hx2⟩
  refine ⟨xb, hx_mem, yb, hy_mem, ?_⟩
  apply sol_of_root K e _ _ (locMap K m (Uu : B))
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast] using congrArg (locMap K m) hx_eq
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using congrArg (locMap K m) hy_eq

lemma quintic_taylor {R : Type*} [CommRing R] (u p : R) :
    (u + p - 1) ^ 3 * (u + p - 2) ^ 2 =
      (u - 1) ^ 3 * (u - 2) ^ 2 +
      p * ((u - 1) ^ 2 * (u - 2) * (5 * u - 8)) +
      p ^ 2 * ((u - 1) * (10 * u ^ 2 - 32 * u + 25)) +
      p ^ 3 * (10 * u ^ 2 - 28 * u + 19) +
      p ^ 4 * (5 * u - 7) + p ^ 5 := by ring

lemma pin_k_and_u1 (K : Type) [Field K] [NumberField K] {m : ℕ}
    (hodd : Odd (Module.finrank ℚ K)) {c : OK K} {k l : ℤ} {n : Fin (m + 1) → ℤ}
    (hc_dvd : c ∣ (4 : OK K)) (h17 : (17 : LocF K m) ∣ Uloc K c k l n - 3)
    {y : LocF K m} {γY : K} {wY₁ wY₂ : K[X]}
    (hy1 : jetMap1 K m y = mkJet1 K m (C γY + wY₁ * tau1_T K m ^ 2))
    (hy2 : jetMap2 K m y = mkJet2 K m (C γY + wY₂ * tau2_T K m ^ 2))
    (hyeq : Uloc K c k l n * (14 + 17 * y) = (Uloc K c k l n - 1) ^ 3 * (Uloc K c k l n - 2) ^ 2) :
    k = 1 ∧ (c : K) * (2 : K) ^ l = 1 := by
  obtain ⟨hk_ne, hnot_neg1⟩ := ok_mod17_constraints K hodd hc_dvd h17
  have hc_ne : (c : K) ≠ 0 := by
    intro h0
    have hcz : c = 0 := Subtype.ext h0
    rw [hcz] at hc_dvd
    have h40 : (4 : OK K) = 0 := zero_dvd_iff.mp hc_dvd
    have h4K := congrArg (algebraMap (OK K) K) h40
    simp only [map_ofNat, map_zero] at h4K
    norm_num at h4K
  let u₁ : K := (c : K) * (2 : K) ^ l
  have hu1_ne : u₁ ≠ 0 := mul_ne_zero hc_ne (zpow_ne_zero l (by norm_num))
  let Y₀ : K := 14 + 17 * γY
  -- Branch 1: mod tau1^2
  obtain ⟨z₂, hz₂⟩ := jet1_Uloc K c k l n
  let t₁ := mkJet1 K m (tau1_T K m)
  have ht₁3 : t₁ ^ 3 = 0 := mkJet1_tau1_pow_three K m
  have hY1 : jetMap1 K m (14 + 17 * y) = mkJet1 K m (C Y₀) + mkJet1 K m (C 17 * wY₁) * t₁ ^ 2 := by
    rw [map_add, map_mul, map_ofNat, map_ofNat, hy1, map_add, map_mul, map_pow]
    dsimp only [Y₀, t₁]
    simp only [map_add, map_mul, map_ofNat]; ring
  let a₁ := mkJet1 K m (C u₁ * L1PolyK K k n)
  let cU := mkJet1 K m (C u₁); let cY := mkJet1 K m (C Y₀); let cW := mkJet1 K m (C 17 * wY₁)
  have hrel1 : (cU + (a₁ * t₁ + z₂ * t₁ ^ 2)) * (cY + cW * t₁ ^ 2) =
      (cU + (a₁ * t₁ + z₂ * t₁ ^ 2) - 1) ^ 3 * (cU + (a₁ * t₁ + z₂ * t₁ ^ 2) - 2) ^ 2 := by
    have h := congrArg (jetMap1 K m) hyeq
    rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_sub, map_one, map_ofNat, hz₂, hY1] at h
    have hU1 : mkJet1 K m (C ((c : K) * (2 : K) ^ l) + C ((c : K) * (2 : K) ^ l) * L1PolyK K k n * tau1_T K m) +
        z₂ * mkJet1 K m (tau1_T K m) ^ 2 = cU + (a₁ * t₁ + z₂ * t₁ ^ 2) := by
      dsimp only [cU, a₁, t₁, u₁]; simp only [map_add, map_mul]; ring
    rwa [hU1] at h
  have h01 : ∃ R : Jet1 K m,
      (cU * cY - (cU - 1) ^ 3 * (cU - 2) ^ 2) +
      (a₁ * (cY - (cU - 1) ^ 2 * (cU - 2) * (5 * cU - 8))) * t₁ + R * t₁ ^ 2 = 0 := by
    let P := a₁ * t₁ + z₂ * t₁ ^ 2
    have hP3 : P ^ 3 = 0 := by
      dsimp only [P]; linear_combination (a₁ ^ 3 + 3 * a₁ ^ 2 * z₂ * t₁ + 3 * a₁ * z₂ ^ 2 * t₁ ^ 2 + z₂ ^ 3 * t₁ ^ 3) * ht₁3
    have hP4 : P ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hP3, zero_mul]
    have hP5 : P ^ 5 = 0 := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, hP4, zero_mul]
    have hP2 : P ^ 2 = a₁ ^ 2 * t₁ ^ 2 := by dsimp only [P]; linear_combination (2 * a₁ * z₂ + z₂ ^ 2 * t₁) * ht₁3
    have hPW : P * (cW * t₁ ^ 2) = 0 := by dsimp only [P]; linear_combination (a₁ * cW + z₂ * cW * t₁) * ht₁3
    have hRHS := quintic_taylor cU P
    rw [hP3, hP4, hP5, zero_mul, zero_mul, add_zero, add_zero, add_zero, hP2] at hRHS
    change (cU + P) * (cY + cW * t₁ ^ 2) = (cU + P - 1) ^ 3 * (cU + P - 2) ^ 2 at hrel1
    rw [hRHS] at hrel1
    refine ⟨cU * cW + z₂ * cY - (z₂ * (cU - 1) ^ 2 * (cU - 2) * (5 * cU - 8) +
        a₁ ^ 2 * (cU - 1) * (10 * cU ^ 2 - 32 * cU + 25)), ?_⟩
    have hLHS : (cU + P) * (cY + cW * t₁ ^ 2) = cU * cY + a₁ * cY * t₁ + (cU * cW + z₂ * cY) * t₁ ^ 2 := by
      calc (cU + P) * (cY + cW * t₁ ^ 2) = cU * cY + P * cY + cU * (cW * t₁ ^ 2) + P * (cW * t₁ ^ 2) := by ring
        _ = cU * cY + (a₁ * t₁ + z₂ * t₁ ^ 2) * cY + cU * (cW * t₁ ^ 2) + 0 := by rw [hPW]
        _ = _ := by ring
    rw [hLHS] at hrel1
    dsimp only [P] at hrel1
    linear_combination hrel1
  obtain ⟨R, hR⟩ := h01
  obtain ⟨r₂, hr₂_deg, hr₂⟩ := jet1_mul_tau1_sq K m R
  have hpoly1 : mkJet1 K m (C (u₁ * Y₀ - (u₁ - 1) ^ 3 * (u₁ - 2) ^ 2) +
      (C (u₁ * (Y₀ - (u₁ - 1) ^ 2 * (u₁ - 2) * (5 * u₁ - 8))) * L1PolyK K k n) * tau1_T K m +
      r₂ * tau1_T K m ^ 2) = 0 := by
    rw [map_add, map_add, ← hr₂]
    have h0' : mkJet1 K m (C (u₁ * Y₀ - (u₁ - 1) ^ 3 * (u₁ - 2) ^ 2)) = cU * cY - (cU - 1) ^ 3 * (cU - 2) ^ 2 := by
      simp only [cU, cY, map_sub, map_mul, map_pow, map_one, map_ofNat]
    have h1' : mkJet1 K m ((C (u₁ * (Y₀ - (u₁ - 1) ^ 2 * (u₁ - 2) * (5 * u₁ - 8))) * L1PolyK K k n) * tau1_T K m) =
        a₁ * (cY - (cU - 1) ^ 2 * (cU - 2) * (5 * cU - 8)) * t₁ := by
      dsimp only [a₁, cU, cY, t₁]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
    rw [h0', h1']; exact hR
  have huniq1 := jet1_unique K m
    (by rw [natDegree_C]; have := dDeg_pos m; omega)
    ((natDegree_C_mul_le _ _).trans_lt ((natDegree_L1PolyK_lt K k n).trans (by have := dDeg_pos m; omega)))
    hr₂_deg hpoly1
  have hY0_eq : u₁ * Y₀ = (u₁ - 1) ^ 3 * (u₁ - 2) ^ 2 := by
    have hc := congrArg (fun P : K[X] => P.coeff 0) huniq1.1
    simp only [coeff_C_zero, coeff_zero, sub_eq_zero] at hc; exact hc
  have hlin1_eq : u₁ * (Y₀ - (u₁ - 1) ^ 2 * (u₁ - 2) * (5 * u₁ - 8)) * (k : K) = 0 := by
    have hc := congrArg (fun P : K[X] => P.coeff 0) huniq1.2.1
    rw [coeff_C_mul, coeff_zero_L1PolyK, coeff_zero] at hc; exact hc
  have hY0_sub : Y₀ = (u₁ - 1) ^ 2 * (u₁ - 2) * (5 * u₁ - 8) := by
    have h1 := (mul_eq_zero.mp hlin1_eq).resolve_right (Int.cast_ne_zero.mpr hk_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hu1_ne)
  have hfac_u1 : (u₁ - 1) ^ 2 * (u₁ - 2) * (4 * u₁ ^ 2 - 5 * u₁ - 2) = 0 := by
    linear_combination hY0_eq - u₁ * hY0_sub
  have hu1_cases : u₁ = 1 ∨ u₁ = 2 := by
    have h1 := (mul_eq_zero.mp hfac_u1).resolve_right (not_root_quad57 K hodd u₁)
    rcases mul_eq_zero.mp h1 with h2 | h3
    · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · right; exact sub_eq_zero.mp h3
  have hY0_zero : Y₀ = 0 := by
    rcases hu1_cases with h | h <;> rw [hY0_sub, h] <;> ring
  -- Branch 2: mod tau2
  have hj2 := jet2_Uloc K c k l n
  let u₂ : K := u₁ * (2 : K) ^ k
  have hu2_eq : (c : K) * (2 : K) ^ k * (2 : K) ^ l = u₂ := by dsimp only [u₂, u₁]; ring
  rw [hu2_eq] at hj2
  have hrel2 : ∃ S : Jet2 K m, mkJet2 K m (C (u₂ * Y₀ - (u₂ - 1) ^ 3 * (u₂ - 2) ^ 2)) +
      S * mkJet2 K m (tau2_T K m) ^ 2 = 0 := by
    have h := congrArg (jetMap2 K m) hyeq
    have hY2 : jetMap2 K m (14 + 17 * y) = mkJet2 K m (C Y₀) + mkJet2 K m (C 17 * wY₂) * mkJet2 K m (tau2_T K m) ^ 2 := by
      rw [map_add, map_mul, map_ofNat, map_ofNat, hy2, map_add, map_mul, map_pow]
      dsimp only [Y₀]; simp only [map_add, map_mul, map_ofNat]; ring
    rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_sub, map_one, map_ofNat, hj2, hY2] at h
    let t₂ := mkJet2 K m (tau2_T K m)
    have ht₂4 : t₂ ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, mkJet2_tau2_pow_three, zero_mul]
    let dU := mkJet2 K m (C u₂); let dY := mkJet2 K m (C Y₀)
    let dL := mkJet2 K m (C u₂ * L2Poly K k n); let dW := mkJet2 K m (C 17 * wY₂)
    let P := dL * t₂ ^ 2
    have hP2 : P ^ 2 = 0 := by dsimp only [P]; rw [mul_pow, ← pow_mul]; linear_combination dL ^ 2 * ht₂4
    have hP3 : P ^ 3 = 0 := by rw [pow_succ, hP2, zero_mul]
    have hP4 : P ^ 4 = 0 := by rw [pow_succ, hP3, zero_mul]
    have hP5 : P ^ 5 = 0 := by rw [pow_succ, hP4, zero_mul]
    have hRHS := quintic_taylor dU P
    rw [hP2, hP3, hP4, hP5, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, add_zero] at hRHS
    have h' : (dU + P) * (dY + dW * t₂ ^ 2) = (dU + P - 1) ^ 3 * (dU + P - 2) ^ 2 := by
      simpa only [dU, dY, dL, dW, P, t₂, map_add, map_mul, map_pow] using h
    rw [hRHS] at h'
    have hLHS : (dU + P) * (dY + dW * t₂ ^ 2) = dU * dY + (dL * dY + dU * dW) * t₂ ^ 2 := by
      dsimp only [P]; linear_combination (dL * dW) * ht₂4
    rw [hLHS] at h'
    refine ⟨dL * dY + dU * dW - dL * ((dU - 1) ^ 2 * (dU - 2) * (5 * dU - 8)), ?_⟩
    have h0' : mkJet2 K m (C (u₂ * Y₀ - (u₂ - 1) ^ 3 * (u₂ - 2) ^ 2)) = dU * dY - (dU - 1) ^ 3 * (dU - 2) ^ 2 := by
      simp only [dU, dY, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [h0']; dsimp only [P, t₂] at h' ⊢; linear_combination h'
  obtain ⟨S, hS⟩ := hrel2
  obtain ⟨r₂, hr₂_deg, hr₂⟩ := jet2_mul_tau2_sq K m S
  have hpoly2 : mkJet2 K m (C (u₂ * Y₀ - (u₂ - 1) ^ 3 * (u₂ - 2) ^ 2) +
      0 * tau2_T K m + r₂ * tau2_T K m ^ 2) = 0 := by
    rw [zero_mul, add_zero, map_add, ← hr₂]; exact hS
  have hconst2 := (jet2_unique K m (by rw [natDegree_C]; exact dDeg_pos m)
    (by simp [dDeg_pos m]) hr₂_deg hpoly2).1
  have hu2_poly : (u₂ - 1) ^ 3 * (u₂ - 2) ^ 2 = 0 := by
    have hc := congrArg (fun P : K[X] => P.coeff 0) hconst2
    simp only [coeff_C_zero, coeff_zero, hY0_zero, mul_zero, zero_sub, neg_eq_zero] at hc
    exact hc
  have hu2_cases : u₂ = 1 ∨ u₂ = 2 := by
    rcases mul_eq_zero.mp hu2_poly with h1 | h2
    · left; exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
    · right; exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
  have h2pow_inj : ∀ a b : ℤ, (2 : K) ^ a = (2 : K) ^ b → a = b := fun a b hab => by
    have hq : (2 : ℚ) ^ a = (2 : ℚ) ^ b :=
      (FaithfulSMul.algebraMap_injective ℚ K) (by simpa using hab)
    let M : ℕ := max a.natAbs b.natAbs
    have hnat : ((2 ^ (a + M).toNat : ℕ) : ℚ) = ((2 ^ (b + M).toNat : ℕ) : ℚ) := by
      have hm := congrArg (· * (2 : ℚ) ^ (M : ℤ)) hq
      have hL : (2 : ℚ) ^ a * (2 : ℚ) ^ (M : ℤ) = ((2 ^ (a + M).toNat : ℕ) : ℚ) := by
        rw [← zpow_add₀ (by norm_num), ← Int.toNat_of_nonneg (by dsimp [M]; omega : 0 ≤ a + M), zpow_natCast]; push_cast; rfl
      have hR : (2 : ℚ) ^ b * (2 : ℚ) ^ (M : ℤ) = ((2 ^ (b + M).toNat : ℕ) : ℚ) := by
        rw [← zpow_add₀ (by norm_num), ← Int.toNat_of_nonneg (by dsimp [M]; omega : 0 ≤ b + M), zpow_natCast]; push_cast; rfl
      rw [← hL, ← hR]; exact hm
    have hna : (a + M).toNat = (b + M).toNat :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective hnat)
    have h1 := Int.toNat_of_nonneg (by dsimp [M]; omega : 0 ≤ a + M)
    have h2 := Int.toNat_of_nonneg (by dsimp [M]; omega : 0 ≤ b + M)
    omega
  rcases hu1_cases with hu1 | hu1
  · rcases hu2_cases with hu2 | hu2
    · exfalso; apply hk_ne
      have : (2 : K) ^ k = (2 : K) ^ (0 : ℤ) := by dsimp only [u₂] at hu2; rw [hu1, one_mul] at hu2; simpa using hu2
      exact h2pow_inj k 0 this
    · have hk1 : k = 1 := h2pow_inj k 1 (by dsimp only [u₂] at hu2; rw [hu1, one_mul] at hu2; simpa using hu2)
      exact ⟨hk1, hu1⟩
  · rcases hu2_cases with hu2 | hu2
    · exfalso
      have hk_neg1 : k = -1 := by
        dsimp only [u₂] at hu2; rw [hu1] at hu2
        have h1 : (2 : K) ^ (1 + k) = (2 : K) ^ (0 : ℤ) := by
          rw [zpow_add₀ (by norm_num), zpow_one, zpow_zero]; exact hu2
        have := h2pow_inj (1 + k) 0 h1; omega
      exact hnot_neg1 ⟨hk_neg1, hu1⟩
    · exfalso; apply hk_ne
      have : (2 : K) ^ k = (2 : K) ^ (0 : ℤ) := by
        dsimp only [u₂] at hu2; rw [hu1] at hu2
        have : (2 : K) ^ k = 1 := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by simpa using hu2)
        simpa using this
      exact h2pow_inj k 0 this

lemma extract_v1_v2 (K : Type) [Field K] [CharZero K] {m e : ℕ}
    {c : OK K} {l : ℤ} {n : Fin (m + 1) → ℤ} (hu1 : (c : K) * (2 : K) ^ l = 1)
    {x : LocF K m} {γX : K} {v₁ v₂ : K[X]}
    (hv₁_deg : v₁.natDegree < 2 * dDeg m) (hv₂_deg : v₂.natDegree < dDeg m)
    (hx1 : jetMap1 K m x = mkJet1 K m (C γX + v₁ * tau1_T K m ^ 2))
    (hx2 : jetMap2 K m x = mkJet2 K m (C γX + v₂ * tau2_T K m ^ 2))
    (hxeq : Uloc K c 1 l n * (7 + 17 * x) =
      (Uloc K c 1 l n - 1) ^ 2 * (Uloc K c 1 l n - 2) * (1 + 17 * (e : LocF K m) * (Uloc K c 1 l n - 1))) :
    v₁ = C (-(17 : K)⁻¹) * L1Poly K n ^ 2 ∧
    C (34 : K) * v₂ - C (2 * (1 + 17 * (e : K))) * L2Poly K 1 n = 0 := by
  obtain ⟨z₂, hz₂⟩ := jet1_Uloc K c 1 l n
  rw [hu1, map_one, one_mul, L1PolyK_one] at hz₂
  have hj2 := jet2_Uloc K c 1 l n
  have hu2 : (c : K) * (2 : K) ^ (1 : ℤ) * (2 : K) ^ l = 2 := by
    calc (c : K) * (2 : K) ^ (1 : ℤ) * (2 : K) ^ l = ((c : K) * (2 : K) ^ l) * 2 := by rw [zpow_one]; ring
      _ = 2 := by rw [hu1, one_mul]
  rw [hu2] at hj2
  let t₁ := mkJet1 K m (tau1_T K m)
  let t₂ := mkJet2 K m (tau2_T K m)
  have ht₁3 : t₁ ^ 3 = 0 := mkJet1_tau1_pow_three K m
  have ht₂3 : t₂ ^ 3 = 0 := mkJet2_tau2_pow_three K m
  have ht₂4 : t₂ ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ht₂3, zero_mul]
  let X₀ : K := 7 + 17 * γX
  have hX1 : jetMap1 K m (7 + 17 * x) = mkJet1 K m (C X₀) + mkJet1 K m (C 17 * v₁) * t₁ ^ 2 := by
    rw [map_add, map_mul, map_ofNat, map_ofNat, hx1, map_add, map_mul, map_pow]
    dsimp only [X₀, t₁]; simp only [map_add, map_mul, map_ofNat]; ring
  have hxeq1 : mkJet1 K m (C X₀ + (C X₀ * L1Poly K n) * tau1_T K m + (C 17 * v₁ + L1Poly K n ^ 2) * tau1_T K m ^ 2) +
      (mkJet1 K m (C X₀) * z₂) * t₁ ^ 2 = 0 := by
    have h := congrArg (jetMap1 K m) hxeq
    rw [map_mul (jetMap1 K m) (Uloc K c 1 l n) (7 + 17 * x), hX1] at h
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_natCast, hz₂] at h
    let a := mkJet1 K m (L1Poly K n)
    have hUu1 : mkJet1 K m (1 + L1Poly K n * tau1_T K m) + z₂ * t₁ ^ 2 = 1 + a * t₁ + z₂ * t₁ ^ 2 := by
      rw [map_add, map_one, map_mul]
    change (mkJet1 K m (1 + L1Poly K n * tau1_T K m) + z₂ * t₁ ^ 2) *
        (mkJet1 K m (C X₀) + mkJet1 K m (C 17 * v₁) * t₁ ^ 2) =
      (mkJet1 K m (1 + L1Poly K n * tau1_T K m) + z₂ * t₁ ^ 2 - 1) ^ 2 *
        (mkJet1 K m (1 + L1Poly K n * tau1_T K m) + z₂ * t₁ ^ 2 - 2) *
        (1 + 17 * (e : Jet1 K m) * (mkJet1 K m (1 + L1Poly K n * tau1_T K m) + z₂ * t₁ ^ 2 - 1)) at h
    rw [hUu1] at h
    have hRHS1 : (1 + a * t₁ + z₂ * t₁ ^ 2 - 1) ^ 2 * (1 + a * t₁ + z₂ * t₁ ^ 2 - 2) *
        (1 + 17 * (e : Jet1 K m) * (1 + a * t₁ + z₂ * t₁ ^ 2 - 1)) = -(a ^ 2) * t₁ ^ 2 := by
      have hsq : (1 + a * t₁ + z₂ * t₁ ^ 2 - 1) ^ 2 = a ^ 2 * t₁ ^ 2 := by
        linear_combination (2 * a * z₂ + z₂ ^ 2 * t₁) * ht₁3
      rw [hsq]
      linear_combination (a ^ 2 * (a + z₂ * t₁) * (1 + 17 * (e : Jet1 K m) * (a * t₁ + z₂ * t₁ ^ 2)) +
        a ^ 2 * (-1) * 17 * (e : Jet1 K m) * (a + z₂ * t₁)) * ht₁3
    rw [hRHS1] at h
    have hLHS1 : (1 + a * t₁ + z₂ * t₁ ^ 2) * (mkJet1 K m (C X₀) + mkJet1 K m (C 17 * v₁) * t₁ ^ 2) =
        mkJet1 K m (C X₀) + mkJet1 K m (C X₀) * a * t₁ +
          (mkJet1 K m (C 17 * v₁) + mkJet1 K m (C X₀) * z₂) * t₁ ^ 2 := by
      linear_combination (a * mkJet1 K m (C 17 * v₁) + z₂ * mkJet1 K m (C 17 * v₁) * t₁) * ht₁3
    rw [hLHS1] at h
    simp only [map_add, map_mul, map_pow]
    change mkJet1 K m (C X₀) + mkJet1 K m (C X₀) * a * t₁ + (mkJet1 K m (C 17 * v₁) + a ^ 2) * t₁ ^ 2 +
      mkJet1 K m (C X₀) * z₂ * t₁ ^ 2 = 0
    linear_combination h
  obtain ⟨rz, hrz_deg, hrz⟩ := jet1_mul_tau1_sq K m (mkJet1 K m (C X₀) * z₂)
  have hX0_zero : X₀ = 0 := by
    have hpoly : mkJet1 K m (C X₀ + (C X₀ * L1Poly K n) * tau1_T K m +
        (C 17 * v₁ + L1Poly K n ^ 2 + rz) * tau1_T K m ^ 2) = 0 := by
      have h1 : mkJet1 K m (C X₀ + (C X₀ * L1Poly K n) * tau1_T K m +
          (C 17 * v₁ + L1Poly K n ^ 2 + rz) * tau1_T K m ^ 2) =
          mkJet1 K m (C X₀ + C X₀ * L1Poly K n * tau1_T K m + (C 17 * v₁ + L1Poly K n ^ 2) * tau1_T K m ^ 2) +
            mkJet1 K m (rz * tau1_T K m ^ 2) := by
        rw [add_mul, ← add_assoc, map_add]
      rw [h1, ← hrz]; exact hxeq1
    have hdeg2 : (C 17 * v₁ + L1Poly K n ^ 2 + rz).natDegree < 2 * dDeg m :=
      (natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hv₁_deg)
          ((natDegree_L1Poly_sq_lt K n).trans (by have := dDeg_pos m; omega)))) hrz_deg)
    have h0 := (jet1_unique K m (by rw [natDegree_C]; have := dDeg_pos m; omega)
      ((natDegree_C_mul_le _ _).trans_lt ((natDegree_L1Poly_lt K n).trans (by have := dDeg_pos m; omega)))
      hdeg2 hpoly).1
    have hc := congrArg (fun P : K[X] => P.coeff 0) h0
    simpa only [coeff_C_zero, coeff_zero] using hc
  simp only [hX0_zero, map_zero, zero_mul, zero_add, add_zero] at hxeq1
  have hv1_eq : C (17 : K) * v₁ + L1Poly K n ^ 2 = 0 := by
    have hpoly : mkJet1 K m (0 + 0 * tau1_T K m + (C (17 : K) * v₁ + L1Poly K n ^ 2) * tau1_T K m ^ 2) = 0 := by
      simpa only [zero_mul, zero_add] using hxeq1
    have hdeg2 : (C (17 : K) * v₁ + L1Poly K n ^ 2).natDegree < 2 * dDeg m :=
      (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hv₁_deg)
        ((natDegree_L1Poly_sq_lt K n).trans (by have := dDeg_pos m; omega)))
    exact (jet1_unique K m (by have := dDeg_pos m; simp; omega)
      (by have := dDeg_pos m; simp; omega) hdeg2 hpoly).2.2
  have hv1_val : v₁ = C (-(17 : K)⁻¹) * L1Poly K n ^ 2 := by
    have h1 : C (17 : K) * v₁ = -L1Poly K n ^ 2 := eq_neg_of_add_eq_zero_left hv1_eq
    have hmul := congrArg (fun P : K[X] => C (17 : K)⁻¹ * P) h1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (17 : K) ≠ 0), map_one, one_mul] at hmul
    rw [hmul, map_neg, neg_mul, mul_neg]
  have hv2_eq : C (34 : K) * v₂ - C (2 * (1 + 17 * (e : K))) * L2Poly K 1 n = 0 := by
    have h := congrArg (jetMap2 K m) hxeq
    have hX2 : jetMap2 K m (7 + 17 * x) = mkJet2 K m (C 17 * v₂) * t₂ ^ 2 := by
      rw [map_add, map_mul, map_ofNat, map_ofNat, hx2, map_add, map_mul, map_pow]
      have hX0' : (7 : Jet2 K m) + 17 * mkJet2 K m (C γX) = 0 := by
        have : (7 : Jet2 K m) + 17 * mkJet2 K m (C γX) = mkJet2 K m (C X₀) := by
          dsimp only [X₀]; simp only [map_add, map_mul, map_ofNat]
        rw [this, hX0_zero, map_zero, map_zero]
      dsimp only [t₂]
      calc (7 : Jet2 K m) + 17 * (mkJet2 K m (C γX) + mkJet2 K m v₂ * t₂ ^ 2)
          = (7 + 17 * mkJet2 K m (C γX)) + (17 * mkJet2 K m v₂) * t₂ ^ 2 := by ring
        _ = mkJet2 K m (C 17 * v₂) * t₂ ^ 2 := by
            rw [hX0', zero_add, map_mul, show mkJet2 K m (C (17 : K)) = 17 from by rw [map_ofNat, map_ofNat]]
    rw [map_mul (jetMap2 K m) (Uloc K c 1 l n) (7 + 17 * x), hX2] at h
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_natCast, hj2] at h
    let b := mkJet2 K m (C 2 * L2Poly K 1 n)
    have hUu2 : mkJet2 K m (C 2 + C 2 * L2Poly K 1 n * tau2_T K m ^ 2) = 2 + b * t₂ ^ 2 := by
      rw [map_add, map_mul, map_pow]; simp only [b, t₂, map_ofNat]
    change (mkJet2 K m (C 2 + C 2 * L2Poly K 1 n * tau2_T K m ^ 2)) * (mkJet2 K m (C 17 * v₂) * t₂ ^ 2) =
      (mkJet2 K m (C 2 + C 2 * L2Poly K 1 n * tau2_T K m ^ 2) - 1) ^ 2 *
        (mkJet2 K m (C 2 + C 2 * L2Poly K 1 n * tau2_T K m ^ 2) - 2) *
        (1 + 17 * (e : Jet2 K m) * (mkJet2 K m (C 2 + C 2 * L2Poly K 1 n * tau2_T K m ^ 2) - 1)) at h
    rw [hUu2] at h
    have hRHS2 : (2 + b * t₂ ^ 2 - 1) ^ 2 * (2 + b * t₂ ^ 2 - 2) *
        (1 + 17 * (e : Jet2 K m) * (2 + b * t₂ ^ 2 - 1)) = (1 + 17 * (e : Jet2 K m)) * b * t₂ ^ 2 := by
      linear_combination ((2 * b + b ^ 2 * t₂ ^ 2) * b * (1 + 17 * (e : Jet2 K m) * (1 + b * t₂ ^ 2)) +
        b * 17 * (e : Jet2 K m) * b) * ht₂4
    have hLHS2 : (2 + b * t₂ ^ 2) * (mkJet2 K m (C 17 * v₂) * t₂ ^ 2) =
        mkJet2 K m (C 34 * v₂) * t₂ ^ 2 := by
      have h34 : 2 * mkJet2 K m (C 17 * v₂) = mkJet2 K m (C 34 * v₂) := by
        rw [show (2 : Jet2 K m) = mkJet2 K m (C 2) from by rw [map_ofNat, map_ofNat], ← map_mul, ← mul_assoc, ← map_mul]; norm_num
      rw [← h34]; linear_combination (b * mkJet2 K m (C 17 * v₂)) * ht₂4
    rw [hLHS2, hRHS2] at h
    have hpoly : mkJet2 K m (0 + 0 * tau2_T K m +
        (C (34 : K) * v₂ - C (2 * (1 + 17 * (e : K))) * L2Poly K 1 n) * tau2_T K m ^ 2) = 0 := by
      rw [zero_mul, zero_add, zero_add, map_mul, map_pow, map_sub, sub_mul, sub_eq_zero, h]
      dsimp only [b, t₂]
      have hc : (1 + 17 * (e : Jet2 K m)) * mkJet2 K m (C 2 * L2Poly K 1 n) =
          mkJet2 K m (C (2 * (1 + 17 * (e : K))) * L2Poly K 1 n) := by
        have h1 : (1 + 17 * (e : Jet2 K m)) = mkJet2 K m (C (1 + 17 * (e : K))) := by
          rw [map_add, map_mul, map_one, map_ofNat, map_natCast, map_add, map_mul, map_one, map_ofNat, map_natCast]
        rw [h1, ← map_mul, ← mul_assoc, ← map_mul]; congr 3; ring
      rw [hc]
    have hdeg2 : (C (34 : K) * v₂ - C (2 * (1 + 17 * (e : K))) * L2Poly K 1 n).natDegree < dDeg m :=
      (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hv₂_deg)
        ((natDegree_C_mul_le _ _).trans_lt (natDegree_L2Poly_lt K 1 n)))
    exact (jet2_unique K m (by simp [dDeg_pos m]) (by simp [dDeg_pos m]) hdeg2 hpoly).2.2
  exact ⟨hv1_val, hv2_eq⟩

lemma reverse_extract (K : Type) [Field K] [NumberField K] {m e : ℕ}
    (hodd : Odd (Module.finrank ℚ K))
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hH : ∀ q ∈ H, q.totalDegree ≤ 2)
    (x y : LocF K m) (hx : x ∈ A_loc K H) (hy : y ∈ A_loc K H)
    (hsol : solK K e (locMap K m x) (locMap K m y)) :
    ∃ (c : OK K) (l : ℤ) (n : Fin (m + 1) → ℤ),
      (c : K) * (2 : K) ^ l = 1 ∧
      n 0 = (e : ℤ) ∧
      (∀ q ∈ H, MvPolynomial.eval n q = 0) ∧
      Uloc K c 1 l n * (14 + 17 * y) = (Uloc K c 1 l n - 1) ^ 3 * (Uloc K c 1 l n - 2) ^ 2 ∧
      Uloc K c 1 l n * (7 + 17 * x) =
        (Uloc K c 1 l n - 1) ^ 2 * (Uloc K c 1 l n - 2) * (1 + 17 * (e : LocF K m) * (Uloc K c 1 l n - 1)) := by
  let B := LocF K m
  have : IsDomain B := locAway_isDomain K m
  have : CharZero B := locAway_charZero K m
  have : IsIntegrallyClosed B := locAway_isIntegrallyClosed K m
  have hres := sol_res K e x y hsol
  obtain ⟨u, ⟨hfu, hgu, hu4, hu17⟩, _⟩ :=
    Conjectures.CenterManuscripts.QuinticNormalParameter B (locAway_not_isUnit_17 K m) e x y hres
  have hyeq : u * (14 + 17 * y) = (u - 1) ^ 3 * (u - 2) ^ 2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at hfu
    linear_combination -hfu
  have hxeq : u * (7 + 17 * x) = (u - 1) ^ 2 * (u - 2) * (1 + 17 * (e : B) * (u - 1)) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_ofNat] at hgu
    linear_combination -hgu
  obtain ⟨c, k, l, n, hc_dvd, hloc_u⟩ := factor_unit_of_dvd_four K hodd m u hu4
  have hu_eq : u = Uloc K c k l n := eq_Uloc_of_locMap K hloc_u
  subst hu_eq
  obtain ⟨γX, v₁, v₂, hv₁_deg, hv₂_deg, hv₁_phi, hpin, hx1, hx2⟩ := hx
  obtain ⟨γY, wY₁, wY₂, _, _, _, _, hy1, hy2⟩ := hy
  obtain ⟨rfl, hu1⟩ := pin_k_and_u1 K hodd hc_dvd hu17 hy1 hy2 hyeq
  obtain ⟨hv1_val, hv2_eq⟩ := extract_v1_v2 K hu1 hv₁_deg hv₂_deg hx1 hx2 hxeq
  have hn0 : n 0 = (e : ℤ) := by
    have h17_mul : (17 : K) * (17 : K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    have h2_mul : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    have hv2_c0 : 34 * v₂.coeff 0 = 1 + 17 * (e : K) := by
      have hc := congrArg (fun P : K[X] => P.coeff 0) hv2_eq
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero_L2Poly, coeff_zero, sub_eq_zero] at hc
      have h2inv : 2 * (1 + 17 * (e : K)) * ((1 : ℤ) * (2 : K)⁻¹) = 1 + 17 * (e : K) := by
        rw [Int.cast_one, one_mul]; linear_combination (1 + 17 * (e : K)) * h2_mul
      rw [h2inv] at hc; exact hc
    have ⟨hc0, hc1, _⟩ := L1Poly_sq_coeffs K n
    have h1_c1 : (L1Poly K n ^ 2).coeff 1 = -6 * (n 0 : K) := by simpa [sExp] using (hc1 0).1
    have hv1_c0 : 17 * v₁.coeff 0 = -1 := by
      rw [hv1_val, coeff_C_mul, hc0]; linear_combination -h17_mul
    have hv1_c1 : 17 * v₁.coeff 1 = 6 * (n 0 : K) := by
      rw [hv1_val, coeff_C_mul, h1_c1]; linear_combination 6 * (n 0 : K) * h17_mul
    have hK_eq : (n 0 : K) = (e : K) := by
      have h1 : 34 * (17 * v₁.coeff 1) = 12 * (34 * v₂.coeff 0) + 12 * (17 * v₁.coeff 0) := by
        linear_combination 34 * hpin
      rw [hv1_c1, hv2_c0, hv1_c0] at h1
      have h204 : (204 : K) * ((n 0 : K) - (e : K)) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h204).resolve_left (by norm_num))
    exact Int.cast_injective (by simpa using hK_eq : ((n 0 : ℤ) : K) = ((e : ℤ) : K))
  have hnH : ∀ q ∈ H, MvPolynomial.eval n q = 0 := fun q hq => by
    have h0 := hv₁_phi q hq
    rw [hv1_val, Polynomial.C_mul', map_smul, smul_eq_mul, phiQ_L1Poly_sq K q (hH q hq) n] at h0
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  exact ⟨c, l, n, hu1, hn0, hnH, hyeq, hxeq⟩

lemma not_sol_of_int (K : Type) [Field K] [NumberField K] {m : ℕ}
    (hodd : Odd (Module.finrank ℚ K))
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hH : ∀ q ∈ H, q.totalDegree ≤ 2)
    (e : ℕ) (x y : RatFunc K)
    (hx : ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = x)
    (hy : ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = y) :
    ¬ solK K e x y := by
  intro hsol
  obtain ⟨kx, hkx, rfl⟩ := hx
  obtain ⟨ky, hky, rfl⟩ := hy
  let ox : OK K := ⟨kx, hkx⟩
  let oy : OK K := ⟨ky, hky⟩
  let xb : LocF K m := algebraMap (OK K)[X] (LocF K m) (C ox)
  let yb : LocF K m := algebraMap (OK K)[X] (LocF K m) (C oy)
  have hloc_C : ∀ a : OK K, locMap K m (algebraMap (OK K)[X] (LocF K m) (C a)) =
      algebraMap K (RatFunc K) (a : K) := fun a => by
    rw [locMap_algebraMap]; unfold embedOK
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C]
    exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) (a : K)).symm
  have hxb_loc : locMap K m xb = algebraMap K (RatFunc K) kx := hloc_C ox
  have hyb_loc : locMap K m yb = algebraMap K (RatFunc K) ky := hloc_C oy
  have hxb_mem : xb ∈ A_loc K H := A_loc_of_jetJ_eq_C K H (γ := kx) (by dsimp [xb]; rw [jetMapJ_algebraMap, toT_C]; rfl)
  have hyb_mem : yb ∈ A_loc K H := A_loc_of_jetJ_eq_C K H (γ := ky) (by dsimp [yb]; rw [jetMapJ_algebraMap, toT_C]; rfl)
  obtain ⟨c, l, n, hu1, _, _, hyeq, _⟩ :=
    reverse_extract K hodd H hH xb yb hxb_mem hyb_mem (by rwa [hxb_loc, hyb_loc])
  let U : RatFunc K := locMap K m (Uloc K c 1 l n)
  have hU_eq : (U - 1) ^ 3 * (U - 2) ^ 2 = algebraMap K (RatFunc K) (14 + 17 * ky) * U := by
    have h1 := congrArg (locMap K m) hyeq
    rw [map_mul, map_add, map_mul, map_ofNat, map_ofNat, map_mul, map_pow, map_pow,
      map_sub, map_sub, map_one, map_ofNat, hyb_loc] at h1
    have h14 : (14 + 17 * algebraMap K (RatFunc K) ky : RatFunc K) =
        algebraMap K (RatFunc K) (14 + 17 * ky) := by simp only [map_add, map_mul, map_ofNat]
    rw [h14] at h1
    change U * algebraMap K (RatFunc K) (14 + 17 * ky) = (U - 1) ^ 3 * (U - 2) ^ 2 at h1
    linear_combination -h1
  -- U is integral over K[X], hence U ∈ algebraMap K[X] (RatFunc K)
  let P : (K[X])[X] := (X - 1) ^ 3 * (X - 2) ^ 2 - C (C (14 + 17 * ky)) * X
  have hP_monic : P.Monic := by
    have hm1 : (X - 1 : (K[X])[X]).Monic := by
      rw [show (1 : (K[X])[X]) = C 1 from rfl]; exact monic_X_sub_C (1 : K[X])
    have hm2 : (X - 2 : (K[X])[X]).Monic := by
      rw [show (2 : (K[X])[X]) = C 2 from (map_ofNat C 2).symm]; exact monic_X_sub_C (2 : K[X])
    have hd1 : (X - 1 : (K[X])[X]).natDegree = 1 := by
      rw [show (1 : (K[X])[X]) = C 1 from rfl]; exact natDegree_X_sub_C (1 : K[X])
    have hd2 : (X - 2 : (K[X])[X]).natDegree = 1 := by
      rw [show (2 : (K[X])[X]) = C 2 from (map_ofNat C 2).symm]; exact natDegree_X_sub_C (2 : K[X])
    have h1 : ((X - 1 : (K[X])[X]) ^ 3 * (X - 2) ^ 2).Monic := (hm1.pow 3).mul (hm2.pow 2)
    have hdeg1 : ((X - 1 : (K[X])[X]) ^ 3 * (X - 2) ^ 2).natDegree = 5 := by
      rw [natDegree_mul (hm1.pow 3).ne_zero (hm2.pow 2).ne_zero, natDegree_pow, natDegree_pow, hd1, hd2]
    have hlt : (-(C (C (14 + 17 * ky)) * X) : (K[X])[X]).degree < ((X - 1 : (K[X])[X]) ^ 3 * (X - 2) ^ 2).degree := by
      rw [degree_eq_natDegree h1.ne_zero, hdeg1]
      refine degree_le_natDegree.trans_lt ?_
      have hle : (-(C (C (14 + 17 * ky)) * X) : (K[X])[X]).natDegree ≤ 1 := by
        rw [natDegree_neg]
        exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hle (by decide))
    dsimp only [P]; rw [sub_eq_add_neg]
    exact h1.add_of_left hlt
  have hP_eval : Polynomial.eval₂ (algebraMap K[X] (RatFunc K)) U P = 0 := by
    dsimp only [P]
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eval₂_ofNat,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    linear_combination hU_eq
  have hU_int : IsIntegral K[X] U := ⟨P, hP_monic, hP_eval⟩
  obtain ⟨R, hR⟩ := (IsIntegrallyClosed.isIntegral_iff (R := K[X]) (K := RatFunc K)).mp hU_int
  have hR_eq : (R - 1) ^ 3 * (R - 2) ^ 2 = C (14 + 17 * ky) * R := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_pow, map_pow, map_sub, map_sub, map_one, map_ofNat, map_mul,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hR]
    exact hU_eq
  have hR_deg0 : R.natDegree = 0 := by
    by_contra hpos
    have hR_pos : 0 < R.natDegree := Nat.pos_of_ne_zero hpos
    have hd1 : (R - 1).natDegree = R.natDegree := by
      rw [sub_eq_add_neg, show -(1 : K[X]) = C (-1) by simp, natDegree_add_C]
    have hd2 : (R - 2).natDegree = R.natDegree := by
      rw [sub_eq_add_neg, show -(2 : K[X]) = C (-2) by rw [map_neg, map_ofNat], natDegree_add_C]
    have h1ne : (R - 1) ^ 3 ≠ 0 := pow_ne_zero 3 (fun h0 => by rw [h0, natDegree_zero] at hd1; omega)
    have h2ne : (R - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 => by rw [h0, natDegree_zero] at hd2; omega)
    have hL : ((R - 1) ^ 3 * (R - 2) ^ 2).natDegree = 5 * R.natDegree := by
      rw [natDegree_mul h1ne h2ne, natDegree_pow, natDegree_pow, hd1, hd2]; ring
    have hRle : (C (14 + 17 * ky) * R).natDegree ≤ R.natDegree := natDegree_C_mul_le _ _
    rw [← hR_eq, hL] at hRle
    omega
  let c₀ : K := R.coeff 0
  have hU_c0 : U = algebraMap K (RatFunc K) c₀ := by
    rw [← hR, eq_C_of_natDegree_eq_zero hR_deg0, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  have hU_ne : U ≠ 0 := by
    dsimp only [U]; rw [locMap_Uloc]
    have hc_ne : (c : K) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu1; norm_num at hu1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (fun h => hc_ne ((algebraMap K (RatFunc K)).injective (h.trans (map_zero _).symm)))
      (zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m 0)))
      (zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m 1)))
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m i.succ.succ))
  have hc0_ne : c₀ ≠ 0 := fun h0 => hU_ne (by rw [hU_c0, h0, map_zero])
  have hc_ne : (c : K) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu1; norm_num at hu1
  let e₁ : Fin (m + 3) → ℤ := Fin.cons 1 (Fin.cons l n)
  let e₂ : Fin (m + 3) → ℤ := fun _ => 0
  have hbase : algebraMap K (RatFunc K) (c : K) * ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₁ j =
      algebraMap K (RatFunc K) c₀ * ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₂ j := by
    have hprod1 : ∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₁ j =
        embedIntK K (gPoly m) ^ (1 : ℤ) * (embedIntK K (f0Poly m) ^ l *
          ∏ i : Fin (m + 1), embedIntK K (fPoly i) ^ n i) := by
      let F : Fin (m + 3) → RatFunc K := fun j => embedIntK K (basePoly m j) ^ e₁ j
      rw [Fin.prod_univ_succ F, Fin.prod_univ_succ (fun x : Fin (m + 2) => F x.succ)]
      rfl
    rw [hprod1, show (∏ j : Fin (m + 3), embedIntK K (basePoly m j) ^ e₂ j) = 1 from
      Finset.prod_eq_one (fun j _ => by simp [e₂]), mul_one, ← mul_assoc, ← mul_assoc,
      ← locMap_Uloc K c 1 l n]
    exact hU_c0
  have he := (basePoly_zpow_unique K hodd m hc_ne hc0_ne hbase).2
  have h0 := congrFun he 0
  simp only [e₁, e₂, Fin.cons_zero] at h0
  omega

lemma rat_of_A_sub_sol (K : Type) [Field K] [NumberField K] {m : ℕ}
    (hodd : Odd (Module.finrank ℚ K))
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hH : ∀ q ∈ H, q.totalDegree ≤ 2)
    (e : ℕ) (x y : RatFunc K) (hx : x ∈ A_sub K H) (hy : y ∈ A_sub K H)
    (hsol : solK K e x y) :
    IsRatPoly K x ∧ IsRatPoly K y := by
  obtain ⟨xb, hxb_mem, hxb_eq⟩ := hx
  obtain ⟨yb, hyb_mem, hyb_eq⟩ := hy
  change locMap K m xb = x at hxb_eq
  change locMap K m yb = y at hyb_eq
  subst hxb_eq hyb_eq
  obtain ⟨c, l, n, hu1, _, _, hyeq, hxeq⟩ := reverse_extract K hodd H hH xb yb hxb_mem hyb_mem hsol
  let U : RatFunc K := locMap K m (Uloc K c 1 l n)
  have hU_ne : U ≠ 0 := by
    dsimp only [U]; rw [locMap_Uloc]
    have hc_ne : (c : K) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu1; norm_num at hu1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (fun h => hc_ne ((algebraMap K (RatFunc K)).injective (h.trans (map_zero _).symm)))
      (zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m 0)))
      (zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m 1)))
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (embedIntK_basePoly_ne_zero K hodd m i.succ.succ))
  have hc_rat : algebraMap K (RatFunc K) (c : K) = (2 : RatFunc K) ^ (-l) := by
    have h1 : (c : K) = (2 : K) ^ (-l) := by
      apply mul_right_cancel₀ (zpow_ne_zero l (by norm_num : (2 : K) ≠ 0))
      rw [hu1, ← zpow_add₀ (by norm_num : (2 : K) ≠ 0), neg_add_cancel, zpow_zero]
    rw [h1, map_zpow₀, map_ofNat]
  have hU_rat : IsRatPoly K U := by
    dsimp only [U]; rw [locMap_Uloc, hc_rat, zpow_one]
    have h2_rat : IsRatPoly K ((2 : RatFunc K) ^ (-l)) :=
      (IsRatPoly.of_int K 2).zpow (by norm_num) (-l)
    exact ((h2_rat.mul (IsRatPoly.of_embedIntK K (gPoly m))).mul
      ((IsRatPoly.of_embedIntK K (f0Poly m)).zpow (embedIntK_basePoly_ne_zero K hodd m 1) l)).mul
      (IsRatPoly.finset_prod Finset.univ _ fun i _ =>
        (IsRatPoly.of_embedIntK K (fPoly i)).zpow (embedIntK_basePoly_ne_zero K hodd m i.succ.succ) (n i))
  have h1_rat : IsRatPoly K (1 : RatFunc K) := by simpa using IsRatPoly.of_int K 1
  have h2_rat : IsRatPoly K (2 : RatFunc K) := by simpa using IsRatPoly.of_int K 2
  have h7_rat : IsRatPoly K (7 : RatFunc K) := by simpa using IsRatPoly.of_int K 7
  have h14_rat : IsRatPoly K (14 : RatFunc K) := by simpa using IsRatPoly.of_int K 14
  have h17_rat : IsRatPoly K (17 : RatFunc K) := by simpa using IsRatPoly.of_int K 17
  have he_rat : IsRatPoly K (e : RatFunc K) := by simpa using IsRatPoly.of_int K (e : ℤ)
  have h17_ne : (17 : RatFunc K) ≠ 0 := by norm_num
  have hx_rf : 7 + 17 * locMap K m xb =
      ((U - 1) ^ 2 * (U - 2) * (1 + 17 * (e : RatFunc K) * (U - 1))) / U := by
    have h1 := congrArg (locMap K m) hxeq
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast] at h1
    change U * (7 + 17 * locMap K m xb) = (U - 1) ^ 2 * (U - 2) * (1 + 17 * (e : RatFunc K) * (U - 1)) at h1
    rw [← h1, mul_div_cancel_left₀ _ hU_ne]
  have hy_rf : 14 + 17 * locMap K m yb = ((U - 1) ^ 3 * (U - 2) ^ 2) / U := by
    have h1 := congrArg (locMap K m) hyeq
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at h1
    change U * (14 + 17 * locMap K m yb) = (U - 1) ^ 3 * (U - 2) ^ 2 at h1
    rw [← h1, mul_div_cancel_left₀ _ hU_ne]
  have h7x_rat : IsRatPoly K (7 + 17 * locMap K m xb) := by
    rw [hx_rf]
    exact (((((hU_rat.sub h1_rat).pow 2).mul (hU_rat.sub h2_rat)).mul
      (h1_rat.add ((h17_rat.mul he_rat).mul (hU_rat.sub h1_rat)))).div hU_rat hU_ne)
  have h14y_rat : IsRatPoly K (14 + 17 * locMap K m yb) := by
    rw [hy_rf]
    exact (((hU_rat.sub h1_rat).pow 3).mul ((hU_rat.sub h2_rat).pow 2)).div hU_rat hU_ne
  have hx_eq : locMap K m xb = ((7 + 17 * locMap K m xb) - 7) / 17 := by field_simp [h17_ne]; ring
  have hy_eq : locMap K m yb = ((14 + 17 * locMap K m yb) - 14) / 17 := by field_simp [h17_ne]; ring
  exact ⟨by rw [hx_eq]; exact (h7x_rat.sub h7_rat).div h17_rat h17_ne,
         by rw [hy_eq]; exact (h14y_rat.sub h14_rat).div h17_rat h17_ne⟩

/-! ### Section 11: DPRM quadratic system for any RE predicate and final theorem -/

lemma exists_quad_system_of_rePred {W : ℕ → Prop} (hW : REPred W) :
    ∃ (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)),
      (∀ q ∈ H, q.totalDegree ≤ 2) ∧
      ∀ e : ℕ, W e ↔ ∃ n : Fin (m + 1) → ℤ, n 0 = (e : ℤ) ∧ ∀ q ∈ H, MvPolynomial.eval n q = 0 := by
  classical
  obtain ⟨m, Qs, hdeg, hQ⟩ := DprmCore.dprm_quad' 1 _ (DprmCore.rePred_fin1 hW)
  let g : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  have hz : ∀ z : Fin (m + 1) → ℤ, z ∘ g = Sum.elim (fun _ => z 0) (fun j => z j.succ) := by
    intro z; funext s; rcases s with _ | _ <;> rfl
  refine ⟨m, (Qs.map (MvPolynomial.rename g)).toFinset, ?_, ?_⟩
  · intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact (MvPolynomial.totalDegree_rename_le g q₀).trans (hdeg q₀ hq₀)
  · intro e
    have he : (fun i : Fin 1 => ((![e] i : ℕ) : ℤ)) = fun _ => (e : ℤ) := by
      funext i; rw [Fin.fin_one_eq_zero i]; rfl
    have hQe := hQ ![e]
    change W e ↔ _ at hQe
    rw [hQe, he]
    simp only [List.mem_toFinset, List.forall_mem_map, MvPolynomial.eval_rename, hz]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons (e : ℤ) t, by simp, ?_⟩
      simpa using ht
    · rintro ⟨z, hz0, hzq⟩
      refine ⟨fun j => z j.succ, ?_⟩
      rwa [← hz0]

end
end QFN

theorem Conjectures.CenterManuscripts.QuinticFieldNormalization : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K], let h := Module.finrank ℚ K; Odd h → let T := (RatFunc.X : RatFunc K); let inc := algebraMap K (RatFunc K); let int := fun a : RatFunc K => ∃ k : K, IsIntegral ℤ k ∧ inc k = a; let rat := fun a : RatFunc K => ∃ f g : Polynomial ℤ, g ≠ 0 ∧ a = Polynomial.aeval T f / Polynomial.aeval T g; let B := Algebra.adjoin ℤ (insert T (insert (Polynomial.aeval T F)⁻¹ {a | int a})); let sol := fun (e : ℕ) (x y : RatFunc K) => let U : Polynomial (RatFunc K) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc K))*(U-1))-Polynomial.C (7+17*x)*U) = 0; ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ k : K, inc k ∈ A ↔ IsIntegral ℤ k) ∧ IsFractionRing A (RatFunc K) ∧ A ≤ B ∧ (∀ z : RatFunc K, IsIntegral A z ↔ z ∈ B) ∧ (∀ e : ℕ, ∃ x ∈ B, ∃ y ∈ B, sol e x y) ∧ (∀ e : ℕ, ∀ x y, int x → int y → ¬ sol e x y) ∧ (∀ e : ℕ, ∀ x ∈ A, ∀ y ∈ A, sol e x y → rat x ∧ rat y) ∧ ∀ e : ℕ, (W e ↔ ∃ x ∈ A, ∃ y ∈ A, sol e x y)) := by
  classical
  rintro W ⟨hW_re, _⟩
  obtain ⟨m, H, hH_deg, hH_iff⟩ := QFN.exists_quad_system_of_rePred hW_re
  refine ⟨QFN.FPoly m, QFN.FPoly_ne_zero m, ?_⟩
  intro K _ _ h hodd T inc int rat B sol
  have hB_eq : B = (QFN.locAlgHom K m).range := QFN.B_eq_locMap_range K m
  refine ⟨QFN.A_sub K H,
    QFN.A_sub_fg K H,
    QFN.A_sub_inter_K K H,
    QFN.A_sub_isFractionRing K H,
    by rw [hB_eq]; rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩,
    fun z => by rw [hB_eq]; exact QFN.isIntegral_A_sub_iff_mem_range K H z,
    fun e => by rw [hB_eq]; exact QFN.exists_range_sol K m e,
    fun e x y hx hy => QFN.not_sol_of_int K hodd H hH_deg e x y hx hy,
    fun e x hx y hy hsol => QFN.rat_of_A_sub_sol K hodd H hH_deg e x y hx hy hsol,
    fun e => ?_⟩
  rw [hH_iff e]
  constructor
  · rintro ⟨n, hn0, hnH⟩
    obtain ⟨xb, hxb, yb, hyb, hsol⟩ := QFN.forward_construct K H hH_deg n hn0 hnH
    exact ⟨QFN.locMap K m xb, ⟨xb, hxb, rfl⟩, QFN.locMap K m yb, ⟨yb, hyb, rfl⟩, hsol⟩
  · rintro ⟨x, ⟨xb, hxb, rfl⟩, y, ⟨yb, hyb, rfl⟩, hsol⟩
    obtain ⟨_, _, n, _, hn0, hnH, _, _⟩ :=
      QFN.reverse_extract K hodd H hH_deg xb yb hxb hyb hsol
    exact ⟨n, hn0, hnH⟩
