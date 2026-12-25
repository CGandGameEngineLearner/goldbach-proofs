import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Units

/-! Second order jets along J: the ring K[X]/(J^3) and the image of units of Loc. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

def JK : K[X] := (JJ m).map (Int.castRingHom K)

def TK : K[X] := 219 * X

abbrev Q3 := K[X] ⧸ Ideal.span {JK K m ^ 3}

def pi3 : K[X] →+* Q3 K m := Ideal.Quotient.mk _

def jj : Q3 K m := pi3 K m (JK K m)

def cst (c : K) : Q3 K m := pi3 K m (C c)

variable {K m}

theorem JK_natDegree : (JK K m).natDegree = dd m := by
  rw [JK, natDegree_map_eq_of_injective (RingHom.injective_int _), JJ_natDegree]

theorem JK_ne : JK K m ≠ 0 := by
  intro h; have := @JK_natDegree K _ _ m; rw [h, natDegree_zero] at this
  exact absurd this (dd_pos m).ne

theorem pi3_eq_zero (p : K[X]) : pi3 K m p = 0 ↔ JK K m ^ 3 ∣ p := by
  rw [pi3, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem jj_cube : jj K m ^ 3 = 0 := by
  rw [jj, ← map_pow, pi3_eq_zero]

theorem jj_pow (n : ℕ) (hn : 3 ≤ n) : jj K m ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, jj_cube, zero_mul]

theorem small_eq_zero (p : K[X]) (hp : p.natDegree < dd m) (h : JK K m ∣ p) : p = 0 := by
  apply eq_zero_of_dvd_of_natDegree_lt h
  rwa [JK_natDegree]

/-- uniqueness of the J-adic expansion up to order two -/
theorem jet_unique (a : K) (b c : K[X]) (hb : b.natDegree < dd m)
    (h : pi3 K m (C a + JK K m * b + JK K m ^ 2 * c) = 0) : a = 0 ∧ b = 0 := by
  rw [pi3_eq_zero] at h
  have hJ : JK K m ≠ 0 := JK_ne
  have h1 : JK K m ∣ C a := by
    have : JK K m ∣ C a + JK K m * b + JK K m ^ 2 * c := (dvd_pow_self _ (by norm_num)).trans h
    have h2 : JK K m ∣ JK K m * b + JK K m ^ 2 * c :=
      dvd_add (dvd_mul_right _ _) ((dvd_pow_self _ (by norm_num)).mul_right _)
    rw [add_assoc] at this
    exact (dvd_add_left h2).mp this
  have ha : C a = 0 := small_eq_zero _ (by rw [natDegree_C]; exact dd_pos m) h1
  rw [ha, zero_add] at h
  refine ⟨C_eq_zero.mp ha, ?_⟩
  have h3 : JK K m ^ 2 ∣ JK K m * (b + JK K m * c) := by
    have := (pow_dvd_pow (JK K m) (show 2 ≤ 3 by norm_num)).trans h
    convert this using 1; ring
  rw [pow_two] at h3
  have h4 : JK K m ∣ b + JK K m * c := (mul_dvd_mul_iff_left hJ).mp h3
  exact small_eq_zero _ hb ((dvd_add_left (dvd_mul_right _ _)).mp h4)

theorem jet_unique2 (w : K[X]) (hw : w.natDegree < dd m) (h : jj K m ^ 2 * pi3 K m w = 0) :
    w = 0 := by
  have := (jet_unique (m := m) 0 0 w (by simp; exact dd_pos m) (by
    rw [map_add, map_add, map_mul, map_mul, map_pow, ← jj, h]; simp))
  have h2 : pi3 K m (JK K m ^ 2 * w) = 0 := by rw [map_mul, map_pow, ← jj, h]
  rw [pi3_eq_zero] at h2
  have hJ : JK K m ≠ 0 := JK_ne
  rw [pow_succ] at h2
  have h3 : JK K m ∣ w := (mul_dvd_mul_iff_left (pow_ne_zero 2 hJ)).mp h2
  exact small_eq_zero _ hw h3

theorem cst_injective (a b : K) (h : cst K m a = cst K m b) : a = b := by
  have h1 : pi3 K m (C (a - b) + JK K m * 0 + JK K m ^ 2 * 0) = 0 := by
    rw [C_sub, map_add, map_add, map_sub]; simp only [cst] at h; rw [h]; simp
  have := (jet_unique (a - b) 0 0 (by simp; exact dd_pos m) h1).1
  exact sub_eq_zero.mp this

/-- z = c (1 + j P + j^2 R) for some R -/
def IsJet (z : Q3 K m) (c : K) (P : Q3 K m) : Prop :=
  ∃ R : Q3 K m, z = cst K m c * (1 + jj K m * P + jj K m ^ 2 * R)

theorem cst_mul (a b : K) : cst K m (a * b) = cst K m a * cst K m b := by
  simp [cst]

theorem cst_one : cst K m 1 = 1 := by simp [cst]

theorem jet_mul {z z' : Q3 K m} {c c' : K} {P P' : Q3 K m} (h : IsJet z c P) (h' : IsJet z' c' P') :
    IsJet (z * z') (c * c') (P + P') := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨R', rfl⟩ := h'
  refine ⟨R + R' + P * P' + jj K m * (P * R' + R * P') + jj K m ^ 2 * (R * R'), ?_⟩
  rw [cst_mul]; ring

theorem jet_one : IsJet (1 : Q3 K m) 1 0 := ⟨0, by rw [cst_one]; ring⟩

theorem jet_inv (v : (Q3 K m)ˣ) {c : K} (hc : c ≠ 0) {P : Q3 K m} (h : IsJet (v : Q3 K m) c P) :
    IsJet ((v⁻¹ : (Q3 K m)ˣ) : Q3 K m) c⁻¹ (-P) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨P ^ 2 - R, ?_⟩
  have hw : (v : Q3 K m) * (cst K m c⁻¹ * (1 + jj K m * -P + jj K m ^ 2 * (P ^ 2 - R))) = 1 := by
    rw [hR]
    have hcc : cst K m c * cst K m c⁻¹ = 1 := by rw [← cst_mul, mul_inv_cancel₀ hc, cst_one]
    have e : cst K m c * (1 + jj K m * P + jj K m ^ 2 * R) *
        (cst K m c⁻¹ * (1 + jj K m * -P + jj K m ^ 2 * (P ^ 2 - R))) =
        (cst K m c * cst K m c⁻¹) * (1 + jj K m ^ 3 * (P ^ 3 - 2 * P * R) +
          jj K m ^ 4 * (R * (P ^ 2 - R))) := by ring
    rw [e, hcc, jj_cube, jj_pow 4 (by norm_num)]; ring
  calc ((v⁻¹ : (Q3 K m)ˣ) : Q3 K m) = ((v⁻¹ : (Q3 K m)ˣ) : Q3 K m) * ((v : Q3 K m) *
        (cst K m c⁻¹ * (1 + jj K m * -P + jj K m ^ 2 * (P ^ 2 - R)))) := by rw [hw, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem jet_zpow (v : (Q3 K m)ˣ) {c : K} (hc : c ≠ 0) {P : Q3 K m} (h : IsJet (v : Q3 K m) c P)
    (k : ℤ) : IsJet ((v ^ k : (Q3 K m)ˣ) : Q3 K m) (c ^ k) ((k : Q3 K m) * P) := by
  induction k using Int.induction_on with
  | zero => simpa using (jet_one (K := K) (m := m))
  | succ n ih =>
    have := jet_mul ih h
    rw [zpow_add_one, Units.val_mul, zpow_add_one₀ hc]
    convert this using 2; push_cast; ring
  | pred n ih =>
    have := jet_mul ih (jet_inv v hc h)
    rw [zpow_sub_one, Units.val_mul, zpow_sub_one₀ hc]
    convert this using 2; push_cast; ring

theorem jet_prod {ι : Type*} (s : Finset ι) (z : ι → Q3 K m) (c : ι → K) (P : ι → Q3 K m)
    (h : ∀ i ∈ s, IsJet (z i) (c i) (P i)) :
    IsJet (∏ i ∈ s, z i) (∏ i ∈ s, c i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (jet_one (K := K) (m := m))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact jet_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem jet_cst_mul {z : Q3 K m} {c : K} {P : Q3 K m} (a : K) (h : IsJet z c P) :
    IsJet (cst K m a * z) (a * c) P := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨R, by rw [cst_mul]; ring⟩

/-! The map from Loc. -/

variable (K m)

theorem pi3_C4 : pi3 K m (C 4) = 4 := by
  first
  | exact (map_ofNat ((pi3 K m).comp C) 4)
  | simp [pi3]
  | rfl

theorem pi3_two : pi3 K m 2 = 2 := by
  first
  | exact map_ofNat (pi3 K m) 2
  | simp [pi3]
  | rfl

theorem pi3_gO : pi3 K m (toKX K (gO K m)) = cst K m 2 + jj K m := by
  rw [gO, toKX_intPoly, gg_eq, Polynomial.map_add, Polynomial.map_C, map_add]
  simp [cst, jj, JK]

theorem ff_K (i : ℕ) : (ff m i).map (Int.castRingHom K) =
    (eps i : K[X]) * (1 + 2 * TK K ^ (3 ^ i) * JK K m) +
      JK K m ^ 3 * ((1 + TK K ^ dd m) ^ ee i + 2 * (cc i : K[X])) := by
  simp [ff, JK, TT, TK]

theorem pi3_fO (i : Fin (m + 1)) : pi3 K m (toKX K (fO K m i)) =
    cst K m (eps i.val) * (1 + jj K m * (2 * pi3 K m (TK K ^ (3 ^ i.val)))) := by
  rw [fO, toKX_intPoly, ff_K, map_add, map_mul, map_mul (pi3 K m) (JK K m ^ 3),
    (pi3_eq_zero _).mpr (dvd_refl _)]
  simp [cst, jj]
  rw [pi3_two]; ring

theorem cst_ne (c : K) (hc : c ≠ 0) : IsUnit (cst K m c) := by
  have h1 : cst K m c * cst K m c⁻¹ = 1 := by rw [← cst_mul, mul_inv_cancel₀ hc, cst_one]
  exact ⟨⟨_, _, h1, by rw [mul_comm, h1]⟩, rfl⟩

theorem unit_of_jet {z : Q3 K m} {c : K} {P : Q3 K m} (hc : c ≠ 0) (h : IsJet z c P) : IsUnit z := by
  obtain ⟨R, rfl⟩ := h
  apply (cst_ne K m c hc).mul
  have : IsNilpotent (jj K m * P + jj K m ^ 2 * R) :=
    ⟨3, by rw [show (jj K m * P + jj K m ^ 2 * R) ^ 3 = jj K m ^ 3 * (P + jj K m * R) ^ 3 by ring,
      jj_cube, zero_mul]⟩
  rw [add_assoc]; exact this.isUnit_one_add

theorem jet_gO : IsJet (pi3 K m (toKX K (gO K m))) 2 (cst K m (1 / 2)) := by
  refine ⟨0, ?_⟩
  rw [pi3_gO]
  have h : cst K m 2 * cst K m (1 / 2) = 1 := by rw [← cst_mul]; norm_num [cst_one]
  linear_combination (-(jj K m)) * h

theorem jet_fO (i : Fin (m + 1)) : IsJet (pi3 K m (toKX K (fO K m i))) (eps i.val)
    (2 * pi3 K m (TK K ^ (3 ^ i.val))) :=
  ⟨0, by rw [pi3_fO]; ring⟩

theorem eps_ne (i : ℕ) : (eps i : K) ≠ 0 := by
  have h : eps i ≠ 0 := by
    intro h; have := eps_odd i; rw [h] at this; exact absurd this (by decide)
  exact_mod_cast h

theorem FO_unit : IsUnit ((pi3 K m).comp (toKX K) (FO K m)) := by
  rw [RingHom.comp_apply, FO_eq, map_mul, map_mul, map_prod, map_prod]
  apply IsUnit.mul (unit_of_jet K m (by norm_num) (jet_gO K m))
  exact IsUnit.prod_univ_iff.mpr (fun i => unit_of_jet K m (eps_ne K i.val) (jet_fO K m i))

/-- the jet map psi : Loc -> K[X]/(J^3) -/
def psi : Loc K m →+* Q3 K m := IsLocalization.Away.lift (FO K m) (FO_unit K m)

theorem psi_alg (p : (𝓞 K)[X]) : psi K m (algebraMap _ _ p) = pi3 K m (toKX K p) := by
  rw [psi, IsLocalization.Away.lift, IsLocalization.lift_eq]; rfl

theorem psi_units (x : (Loc K m)ˣ) (k : ℤ) :
    psi K m ((x ^ k : (Loc K m)ˣ) : Loc K m) =
      ((Units.map (psi K m : Loc K m →* Q3 K m) x ^ k : (Q3 K m)ˣ) : Q3 K m) := by
  rw [← map_zpow, Units.coe_map]; rfl

/-- the polynomial L = k + 4 sum n_i T^(3^i) -/
def LL (k : ℤ) (n : Fin (m + 1) → ℤ) : K[X] := C (k : K) + ∑ i, C (4 * n i : K) * TK K ^ (3 ^ i.val)

/-- the leading constant u0 = 2^k prod eps_i^(n_i) -/
def u0 (k : ℤ) (n : Fin (m + 1) → ℤ) : K := (2 : K) ^ k * ∏ i, (eps i.val : K) ^ n i

theorem jet_UU (k : ℤ) (n : Fin (m + 1) → ℤ) :
    IsJet (psi K m (UU K m k n : Loc K m)) (u0 K m k n) (pi3 K m (C (1 / 2) * LL K m k n)) := by
  rw [UU, Units.val_mul, map_mul, Units.coe_prod, map_prod]
  have hP : pi3 K m (C (1 / 2) * LL K m k n) = (k : Q3 K m) * cst K m (1 / 2) +
      ∑ i, (n i : Q3 K m) * (2 * pi3 K m (TK K ^ (3 ^ i.val))) := by
    simp only [LL, mul_add, Finset.mul_sum, map_add, map_sum, map_mul, cst]
    congr 1
    · simp [mul_comm]
    · apply Finset.sum_congr rfl; intro i _
      have h2 : pi3 K m (C (1 / 2)) * 4 = 2 := by
        rw [← pi3_C4, ← map_mul, ← C_mul]; norm_num
        first
        | exact (map_ofNat ((pi3 K m).comp C) 2)
        | simp [pi3]
      simp only [map_intCast, map_ofNat]
      linear_combination ((n i : Q3 K m) * pi3 K m (TK K ^ (3 ^ i.val))) * h2
  rw [hP, u0]
  apply jet_mul
  · rw [psi_units]
    apply jet_zpow _ (by norm_num)
    rw [Units.coe_map, MonoidHom.coe_ofClass, gU_val, psi_alg]
    exact jet_gO K m
  · apply jet_prod
    intro i _
    rw [psi_units]
    apply jet_zpow _ (eps_ne K i.val)
    rw [Units.coe_map, MonoidHom.coe_ofClass, fU_val, psi_alg]
    exact jet_fO K m i

end
end COF
