import Mathlib
import Conjectures.CenterManuscripts.QuarticNormObstruction

open Polynomial NumberField
open scoped BigOperators

namespace QFP

noncomputable section

def sExp (i : ℕ) : ℕ := 4 ^ i

def rBase (m : ℕ) : ℕ := 2 * m + 3

def degD (p m : ℕ) : ℕ := p ^ (rBase m)

def fDeg (p m : ℕ) (i : Fin (m + 1)) : ℕ := p ^ (rBase m + 3 + i.val)

def fShift (p m : ℕ) (i : Fin (m + 1)) : ℕ := fDeg p m i - 4 * degD p m

lemma degD_pos {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : 0 < degD p m :=
  Nat.pow_pos hp.pos

lemma three_mul_pow_lt_degD {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    3 * 4 ^ m < degD p m := by
  unfold degD rBase
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 2 ^ (2 * m + 3) ≤ p ^ (2 * m + 3) := Nat.pow_le_pow_left hp2 _
  have h2 : 2 ^ (2 * m + 3) = 8 * 4 ^ m := by
    rw [pow_add, pow_mul]; norm_num; ring
  have h3 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  omega

lemma three_mul_sExp_lt_degD {p : ℕ} (hp : Nat.Prime p) {m : ℕ} (i : Fin (m + 1)) :
    3 * sExp i.val < degD p m := by
  have h1 : sExp i.val ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)
  have h2 := three_mul_pow_lt_degD hp m
  omega

lemma sExp_le_pow {m : ℕ} (i : Fin (m + 1)) : sExp i.val ≤ 4 ^ m :=
  Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp i.isLt)

lemma sExp_pos (i : ℕ) : 0 < sExp i :=
  Nat.pow_pos (by decide)

lemma four_mul_degD_lt_fDeg {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    4 * degD p m < fDeg p m i := by
  unfold degD fDeg
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 8 * p ^ rBase m ≤ p ^ (rBase m + 3 + i.val) := by
    calc 8 * p ^ rBase m = 2 ^ 3 * p ^ rBase m := by norm_num
      _ ≤ p ^ 3 * p ^ rBase m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp2 3)
      _ = p ^ (rBase m + 3) := by rw [pow_add, mul_comm]
      _ ≤ p ^ (rBase m + 3 + i.val) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpos : 0 < p ^ rBase m := Nat.pow_pos hp.pos
  omega

lemma fShift_pos {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    0 < fShift p m i := by
  unfold fShift
  have := four_mul_degD_lt_fDeg hp m i
  omega

lemma four_mul_degD_add_fShift {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    4 * degD p m + fShift p m i = fDeg p m i := by
  unfold fShift
  have := four_mul_degD_lt_fDeg hp m i
  omega

lemma degD_lt_fDeg {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    degD p m < fDeg p m i := by
  have h1 := four_mul_degD_lt_fDeg hp m i
  have h2 := degD_pos hp m
  omega

lemma fDeg_injective {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    Function.Injective (fDeg p m) := by
  intro i j hij
  unfold fDeg at hij
  have he := Nat.pow_right_injective hp.one_lt hij
  exact Fin.ext (by omega)

lemma sExp_inj {a b : ℕ} (h : sExp a = sExp b) : a = b :=
  Nat.pow_right_injective (by decide : 1 < 4) h

lemma sExp_ne_add_ordered {a b c : ℕ} (hbc : b ≤ c) : sExp a ≠ sExp b + sExp c := by
  unfold sExp
  intro h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have h1 : 4 ^ b ∣ 4 ^ a := ⟨1 + 4 ^ d, by rw [h, pow_add]; ring⟩
  have hba : b ≤ a := by
    by_contra hlt
    have h2 : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_ge hlt)
    have h3 : 4 ^ b ≤ 4 ^ a := Nat.le_of_dvd (Nat.pow_pos (by decide)) h1
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
  have eq1 : 4 ^ k = 1 + 4 ^ d := by
    have hmul : 4 ^ b * 4 ^ k = 4 ^ b * (1 + 4 ^ d) := by rw [← pow_add, h, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
  cases k with
  | zero =>
    have hd : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by decide)
    rw [pow_zero] at eq1; omega
  | succ k' =>
    have h4 : 4 ∣ 4 ^ (k' + 1) := by rw [pow_succ]; exact dvd_mul_left 4 _
    rw [eq1] at h4
    cases d with
    | zero => simp at h4
    | succ d' =>
      have h4' : 4 ∣ 4 ^ (d' + 1) := by rw [pow_succ]; exact dvd_mul_left 4 _
      have h1d : 4 ∣ 1 := (Nat.dvd_add_left h4').mp h4
      omega

lemma sExp_ne_add (a b c : ℕ) : sExp a ≠ sExp b + sExp c := by
  rcases le_total b c with h | h
  · exact sExp_ne_add_ordered h
  · intro heq; exact sExp_ne_add_ordered h (heq.trans (Nat.add_comm _ _))

lemma sExp_add_inj_ordered {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : sExp a + sExp b = sExp c + sExp d) : a = c ∧ b = d := by
  unfold sExp at h
  have hlt_absurd : ∀ {x y z w : ℕ}, x ≤ y → z ≤ w → x < z →
      4 ^ x + 4 ^ y ≠ 4 ^ z + 4 ^ w := by
    intro x y z w hxy hzw hxz heq
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hxz)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hzw
    have eq1 : 1 + 4 ^ u = 4 ^ (v + 1) + 4 ^ (v + 1 + t) := by
      have hmul : 4 ^ x * (1 + 4 ^ u) = 4 ^ x * (4 ^ (v + 1) + 4 ^ (v + 1 + t)) := by
        have : 4 ^ x * 1 + 4 ^ x * 4 ^ u = 4 ^ x * 4 ^ (v + 1) + 4 ^ x * 4 ^ (v + 1 + t) := by
          rw [mul_one, ← pow_add, ← pow_add, ← pow_add]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq
        linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
    have hr1 : 4 ∣ 4 ^ (v + 1) := by rw [pow_succ]; exact dvd_mul_left 4 _
    have hr2 : 4 ∣ 4 ^ (v + 1 + t) := by
      rw [show v + 1 + t = (v + t) + 1 by omega, pow_succ]; exact dvd_mul_left 4 _
    have h4 : 4 ∣ 1 + 4 ^ u := eq1 ▸ dvd_add hr1 hr2
    cases u with
    | zero => simp at h4
    | succ u' =>
      have hu : 4 ∣ 4 ^ (u' + 1) := by rw [pow_succ]; exact dvd_mul_left 4 _
      have h1 : 4 ∣ 1 := (Nat.dvd_add_left hu).mp h4
      omega
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_absurd hab hcd hlt h
    · exact hlt_absurd hcd hab hgt h.symm
  subst hac
  exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 4) (Nat.add_left_cancel h)⟩

lemma sExp_add_inj {a b c d : ℕ} (h : sExp a + sExp b = sExp c + sExp d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (sExp_add_inj_ordered hab hcd h)
  · have := sExp_add_inj_ordered hab hdc (by omega); exact Or.inr ⟨this.1, this.2⟩
  · have := sExp_add_inj_ordered hba hcd (by omega); exact Or.inr ⟨this.2, this.1⟩
  · have := sExp_add_inj_ordered hba hdc (by omega); exact Or.inl ⟨this.2, this.1⟩

lemma coeff_mul_zero_eq {R : Type} [CommSemiring R] (p q : R[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_zero_eq_eval_zero]

lemma sum_coeff_eq {R ι : Type} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

lemma natTrailingDegree_zero_of_coeff_zero_ne {R : Type} [Semiring R]
    {p : R[X]} (h : p.coeff 0 ≠ 0) : p.natTrailingDegree = 0 :=
  Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero h)

lemma deg_C_mul_le {R : Type} [Semiring R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · calc (C c * p).degree ≤ (C c).degree + p.degree := degree_mul_le _ _
      _ = 0 + p.degree := by rw [degree_C hc]
      _ = p.degree := zero_add _

lemma isUnit_finset_prod {R ι : Type} [CommMonoid R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def dInt (b : ℕ) : ℤ := (73 : ℤ) ^ b

lemma dInt_pos (b : ℕ) : (0 : ℤ) < dInt b := by
  unfold dInt; positivity

lemma dInt_ne_zero (b : ℕ) : dInt b ≠ 0 := (dInt_pos b).ne'

lemma dInt_cast_ne_zero {K : Type} [Field K] [CharZero K] (b : ℕ) :
    (dInt b : K) ≠ 0 :=
  Int.cast_ne_zero.mpr (dInt_ne_zero b)

def TZ (b : ℕ) : ℤ[X] := C (dInt b) * X
def gZ (p b m : ℕ) : ℤ[X] := 5 + (TZ b) ^ (degD p m)
def JZ (p b m : ℕ) : ℤ[X] := 3 + (TZ b) ^ (degD p m)
def fZ (p b m : ℕ) (i : Fin (m + 1)) : ℤ[X] :=
  1 + 2 * (TZ b) ^ (sExp i.val) * JZ p b m + 2 * (JZ p b m) ^ 4 * (TZ b) ^ (fShift p m i)
def FZ (p b m : ℕ) : ℤ[X] := gZ p b m * ∏ i : Fin (m + 1), fZ p b m i

def gTZ (p m : ℕ) : ℤ[X] := 5 + X ^ (degD p m)
def JTZ (p m : ℕ) : ℤ[X] := 3 + X ^ (degD p m)
def fTZ (p m : ℕ) (i : Fin (m + 1)) : ℤ[X] :=
  1 + 2 * X ^ (sExp i.val) * JTZ p m + 2 * (JTZ p m) ^ 4 * X ^ (fShift p m i)

def gTK (K : Type) [Field K] (p m : ℕ) : K[X] := (gTZ p m).map (Int.castRingHom K)
def JTK (K : Type) [Field K] (p m : ℕ) : K[X] := (JTZ p m).map (Int.castRingHom K)
def fTK (K : Type) [Field K] (p m : ℕ) (i : Fin (m + 1)) : K[X] :=
  (fTZ p m i).map (Int.castRingHom K)
def FTK (K : Type) [Field K] (p m : ℕ) : K[X] :=
  gTK K p m * ∏ i : Fin (m + 1), fTK K p m i

def scaleToT (K : Type) [Field K] (b : ℕ) : K[X] →ₐ[K] K[X] :=
  Polynomial.aeval (C (dInt b : K)⁻¹ * X)

def scaleFromT (K : Type) [Field K] (b : ℕ) : K[X] →ₐ[K] K[X] :=
  Polynomial.aeval (C (dInt b : K) * X)

lemma scaleToT_comp_fromT {K : Type} [Field K] [CharZero K] (b : ℕ) (q : K[X]) :
    scaleToT K b (scaleFromT K b q) = q := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => simp [map_add, h1, h2]
  | monomial n a =>
    simp only [scaleFromT, scaleToT, aeval_monomial, algebraMap_eq, map_mul, map_pow,
      aeval_C, aeval_X]
    rw [mul_pow, mul_pow, ← mul_assoc (C (dInt b : K) ^ n), ← mul_pow, ← C_mul,
      mul_inv_cancel₀ (dInt_cast_ne_zero b), C_1, one_pow, one_mul, C_mul_X_pow_eq_monomial]

lemma scaleFromT_comp_toT {K : Type} [Field K] [CharZero K] (b : ℕ) (q : K[X]) :
    scaleFromT K b (scaleToT K b q) = q := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => simp [map_add, h1, h2]
  | monomial n a =>
    simp only [scaleFromT, scaleToT, aeval_monomial, algebraMap_eq, map_mul, map_pow,
      aeval_C, aeval_X]
    rw [mul_pow, mul_pow, ← mul_assoc (C (dInt b : K)⁻¹ ^ n), ← mul_pow, ← C_mul,
      inv_mul_cancel₀ (dInt_cast_ne_zero b), C_1, one_pow, one_mul, C_mul_X_pow_eq_monomial]

def scaleEquiv (K : Type) [Field K] [CharZero K] (b : ℕ) : K[X] ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom (scaleToT K b) (scaleFromT K b)
    (AlgHom.ext (scaleToT_comp_fromT b))
    (AlgHom.ext (scaleFromT_comp_toT b))

lemma scaleToT_TZ {K : Type} [Field K] [CharZero K] (b : ℕ) :
    scaleToT K b ((TZ b).map (Int.castRingHom K)) = X := by
  simp only [TZ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    map_mul, scaleToT, aeval_C, aeval_X, algebraMap_eq, Int.coe_castRingHom]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (dInt_cast_ne_zero b), C_1, one_mul]

lemma scaleToT_gZ {K : Type} [Field K] [CharZero K] (p b m : ℕ) :
    scaleToT K b ((gZ p b m).map (Int.castRingHom K)) = gTK K p m := by
  simp [gZ, gTK, gTZ, scaleToT_TZ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_ofNat,
    map_add, map_pow, map_ofNat]

lemma scaleToT_JZ {K : Type} [Field K] [CharZero K] (p b m : ℕ) :
    scaleToT K b ((JZ p b m).map (Int.castRingHom K)) = JTK K p m := by
  simp [JZ, JTK, JTZ, scaleToT_TZ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_ofNat,
    map_add, map_pow, map_ofNat]

lemma scaleToT_fZ {K : Type} [Field K] [CharZero K] (p b m : ℕ) (i : Fin (m + 1)) :
    scaleToT K b ((fZ p b m i).map (Int.castRingHom K)) = fTK K p m i := by
  simp [fZ, fTK, fTZ, JTK, scaleToT_TZ, scaleToT_JZ, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_one, Polynomial.map_ofNat, map_add, map_mul, map_pow,
    map_one, map_ofNat]

lemma scaleToT_FZ {K : Type} [Field K] [CharZero K] (p b m : ℕ) :
    scaleToT K b ((FZ p b m).map (Int.castRingHom K)) = FTK K p m := by
  simp [FZ, FTK, scaleToT_gZ, scaleToT_fZ, Polynomial.map_mul, Polynomial.map_prod,
    map_mul, map_prod]

lemma JTK_eq (K : Type) [Field K] (p m : ℕ) : JTK K p m = 3 + X ^ (degD p m) := by
  simp [JTK, JTZ, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]

lemma gTK_eq (K : Type) [Field K] (p m : ℕ) : gTK K p m = 5 + X ^ (degD p m) := by
  simp [gTK, gTZ, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]

lemma JTK_monic {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (JTK K p m).Monic := by
  rw [JTK_eq, add_comm]
  apply (monic_X_pow (degD p m)).add_of_left
  rw [degree_X_pow, ← map_ofNat (C : K →+* K[X]) 3]
  exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))

lemma JTK_natDegree {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (JTK K p m).natDegree = degD p m := by
  rw [JTK_eq, add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [← map_ofNat (C : K →+* K[X]) 3, natDegree_C, natDegree_X_pow]; exact degD_pos hp m

lemma JTK_degree {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (JTK K p m).degree = (degD p m : WithBot ℕ) := by
  rw [degree_eq_natDegree (JTK_monic hp m).ne_zero, JTK_natDegree hp m]

lemma JTZ_monic {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : (JTZ p m).Monic := by
  unfold JTZ
  rw [add_comm]
  apply (monic_X_pow (degD p m)).add_of_left
  rw [degree_X_pow, ← map_ofNat (C : ℤ →+* ℤ[X]) 3]
  exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))

lemma JTZ_natDegree {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : (JTZ p m).natDegree = degD p m := by
  unfold JTZ
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3, natDegree_C, natDegree_X_pow]; exact degD_pos hp m

lemma gTZ_monic {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : (gTZ p m).Monic := by
  unfold gTZ
  rw [add_comm]
  apply (monic_X_pow (degD p m)).add_of_left
  rw [degree_X_pow, ← map_ofNat (C : ℤ →+* ℤ[X]) 5]
  exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))

lemma gTZ_natDegree {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : (gTZ p m).natDegree = degD p m := by
  unfold gTZ
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [← map_ofNat (C : ℤ →+* ℤ[X]) 5, natDegree_C, natDegree_X_pow]; exact degD_pos hp m

lemma gTZ_irreducible {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : Irreducible (gTZ p m) := by
  have h5 : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime :=
    Ideal.span_singleton_prime (by decide) |>.mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
  apply Polynomial.irreducible_of_eisenstein_criterion h5
  · rw [(gTZ_monic hp m).leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_eq_natDegree (gTZ_monic hp m).ne_zero, gTZ_natDegree hp m] at hn
    have hlt : n < degD p m := WithBot.coe_lt_coe.mp hn
    rw [gTZ, ← map_ofNat (C : ℤ →+* ℤ[X]) 5, coeff_add, coeff_C, coeff_X_pow,
      Ideal.mem_span_singleton]
    split_ifs <;> first | omega | simp
  · rw [degree_eq_natDegree (gTZ_monic hp m).ne_zero, gTZ_natDegree hp m]
    exact Nat.cast_pos.mpr (degD_pos hp m)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h0 : (gTZ p m).coeff 0 = 5 := by
      rw [gTZ, ← map_ofNat (C : ℤ →+* ℤ[X]) 5, coeff_add, coeff_C_zero, coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => ((degD_pos hp m).ne h).elim), add_zero]
    rw [h0]; decide
  · exact (gTZ_monic hp m).isPrimitive

lemma gTQ_irreducible {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : Irreducible (gTK ℚ p m) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (gTZ_monic hp m).isPrimitive).mp
    (gTZ_irreducible hp m)

lemma fTZ_deg_and_lc {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    (fTZ p m i).natDegree = fDeg p m i ∧
    (fTZ p m i).leadingCoeff = 2 ∧
    (fTZ p m i).coeff 0 = 1 := by
  set d := degD p m
  set P1 : ℤ[X] := 1 + 2 * X ^ (sExp i.val) * JTZ p m
  set P2 : ℤ[X] := 2 * (JTZ p m) ^ 4 * X ^ (fShift p m i)
  have hJ4m : ((JTZ p m) ^ 4).Monic := (JTZ_monic hp m).pow 4
  have hJ4d : ((JTZ p m) ^ 4).natDegree = 4 * d := by
    rw [(JTZ_monic hp m).natDegree_pow, JTZ_natDegree hp m]
  have hP2_eq : P2 = C 2 * ((JTZ p m) ^ 4 * X ^ (fShift p m i)) := by
    dsimp [P2]; rw [← map_ofNat (C : ℤ →+* ℤ[X]) 2]; ring
  have hmon : ((JTZ p m) ^ 4 * X ^ (fShift p m i)).Monic := hJ4m.mul (monic_X_pow _)
  have hP2_deg : P2.natDegree = fDeg p m i := by
    rw [hP2_eq, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0),
      natDegree_mul hJ4m.ne_zero (monic_X_pow _).ne_zero, hJ4d, natDegree_X_pow]
    exact four_mul_degD_add_fShift hp m i
  have hP2_lc : P2.leadingCoeff = 2 := by
    rw [hP2_eq, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hP2_ne : P2 ≠ 0 := by intro h0; rw [h0, leadingCoeff_zero] at hP2_lc; omega
  have hP1_deg : P1.natDegree < fDeg p m i := by
    have h2 : (2 * X ^ (sExp i.val) * JTZ p m).natDegree ≤ sExp i.val + d := by
      have h2a : (2 * X ^ (sExp i.val) : ℤ[X]).natDegree ≤ sExp i.val := by
        rw [← map_ofNat (C : ℤ →+* ℤ[X]) 2]
        exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow])
      have h2b : (2 * X ^ (sExp i.val) * JTZ p m).natDegree ≤
          (2 * X ^ (sExp i.val) : ℤ[X]).natDegree + (JTZ p m).natDegree := natDegree_mul_le
      rw [JTZ_natDegree hp m] at h2b
      omega
    have hle : P1.natDegree ≤ sExp i.val + d := by
      dsimp [P1]; exact le_trans (natDegree_add_le _ _) (by simp [h2])
    have hs : 3 * sExp i.val < d := three_mul_sExp_lt_degD hp i
    have hf : 4 * d < fDeg p m i := four_mul_degD_lt_fDeg hp m i
    omega
  have hf_eq : fTZ p m i = P1 + P2 := rfl
  have hdeg : (fTZ p m i).natDegree = fDeg p m i := by
    rw [hf_eq, natDegree_add_eq_right_of_natDegree_lt (hP2_deg.symm ▸ hP1_deg), hP2_deg]
  have hlc : (fTZ p m i).leadingCoeff = 2 := by
    rw [hf_eq, leadingCoeff_add_of_degree_lt]
    · exact hP2_lc
    · rw [degree_eq_natDegree hP2_ne]
      exact lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (hP2_deg.symm ▸ hP1_deg))
  have hc0 : (fTZ p m i).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [fTZ, (sExp_pos i.val).ne', (fShift_pos hp m i).ne']
  exact ⟨hdeg, hlc, hc0⟩

lemma fTZ_even_coeff {p : ℕ} (m : ℕ) (i : Fin (m + 1)) {k : ℕ} (hk : 0 < k) :
    (2 : ℤ) ∣ (fTZ p m i).coeff k := by
  have heq : fTZ p m i =
      1 + C 2 * (X ^ (sExp i.val) * JTZ p m + (JTZ p m) ^ 4 * X ^ (fShift p m i)) := by
    unfold fTZ; rw [← map_ofNat (C : ℤ →+* ℤ[X]) 2]; ring
  rw [heq, coeff_add, coeff_one, ite_eq_right_iff.mpr (fun h => (hk.ne' h).elim),
    zero_add, coeff_C_mul]
  exact dvd_mul_right 2 _

lemma fTZ_reverse_irreducible {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    Irreducible (fTZ p m i).reverse := by
  obtain ⟨hdeg, hlc, hc0⟩ := fTZ_deg_and_lc hp m i
  have hnt : (fTZ p m i).natTrailingDegree = 0 :=
    natTrailingDegree_zero_of_coeff_zero_ne (by omega)
  have hrdeg : (fTZ p m i).reverse.natDegree = fDeg p m i := by
    rw [reverse_natDegree, hdeg, hnt, Nat.sub_zero]
  have hrlc : (fTZ p m i).reverse.leadingCoeff = 1 := by
    rw [leadingCoeff, hrdeg, coeff_reverse, hdeg, revAt_le le_rfl, Nat.sub_self, hc0]
  have hrmonic : (fTZ p m i).reverse.Monic := hrlc
  have h2 : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    Ideal.span_singleton_prime (by decide) |>.mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
  have hfpos : 0 < fDeg p m i := lt_trans (degD_pos hp m) (degD_lt_fDeg hp m i)
  apply Polynomial.irreducible_of_eisenstein_criterion h2
  · rw [hrlc, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_eq_natDegree hrmonic.ne_zero, hrdeg] at hn
    have hlt : n < fDeg p m i := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton, coeff_reverse, hdeg, revAt_le (Nat.le_of_lt hlt)]
    exact fTZ_even_coeff m i (by omega)
  · rw [degree_eq_natDegree hrmonic.ne_zero, hrdeg]
    exact Nat.cast_pos.mpr hfpos
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_reverse,
      revAt_le (Nat.zero_le _), Nat.sub_zero, ← leadingCoeff, hlc]
    decide
  · exact hrmonic.isPrimitive

lemma reverse_map_cast (q : ℤ[X]) :
    (q.reverse).map (Int.castRingHom ℚ) = (q.map (Int.castRingHom ℚ)).reverse := by
  ext n
  rw [coeff_map, coeff_reverse, coeff_reverse,
    natDegree_map_eq_of_injective Int.cast_injective, coeff_map]

lemma fTQ_irreducible {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (i : Fin (m + 1)) :
    Irreducible (fTK ℚ p m i) := by
  obtain ⟨hdeg, hlc, hc0⟩ := fTZ_deg_and_lc hp m i
  have hnt : (fTZ p m i).natTrailingDegree = 0 :=
    natTrailingDegree_zero_of_coeff_zero_ne (by omega)
  have hrmonic : (fTZ p m i).reverse.Monic := by
    rw [Monic, leadingCoeff, reverse_natDegree, hdeg, hnt, Nat.sub_zero, coeff_reverse, hdeg,
      revAt_le le_rfl, Nat.sub_self, hc0]
  have hrev_irr : Irreducible ((fTZ p m i).reverse.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hrmonic.isPrimitive).mp
      (fTZ_reverse_irreducible hp m i)
  rw [reverse_map_cast] at hrev_irr
  change Irreducible (fTK ℚ p m i).reverse at hrev_irr
  have hfc0 : (fTK ℚ p m i).coeff 0 = 1 := by simp [fTK, coeff_map, hc0]
  have hfdeg : (fTK ℚ p m i).natDegree = fDeg p m i := by
    rw [fTK, natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hfpos : 0 < fDeg p m i := lt_trans (degD_pos hp m) (degD_lt_fDeg hp m i)
  have hfu : ¬ IsUnit (fTK ℚ p m i) := by
    intro hu; have h0 := natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hfu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; rw [hab] at hfc0; simp at hfc0
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; rw [hab] at hfc0; simp at hfc0
  have hrev_mul : (fTK ℚ p m i).reverse = a.reverse * b.reverse := by
    rw [hab, Polynomial.reverse_mul]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr ha0) (leadingCoeff_ne_zero.mpr hb0)
  have hac0 : a.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun q : ℚ[X] => q.coeff 0) hab
    rw [hfc0, coeff_mul_zero_eq, h0, zero_mul] at this
    exact one_ne_zero this
  have hbc0 : b.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun q : ℚ[X] => q.coeff 0) hab
    rw [hfc0, coeff_mul_zero_eq, h0, mul_zero] at this
    exact one_ne_zero this
  rcases hrev_irr.isUnit_or_isUnit hrev_mul with hua | hub
  · left
    have hda : a.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hua
    rw [reverse_natDegree, natTrailingDegree_zero_of_coeff_zero_ne hac0, Nat.sub_zero] at hda
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, hda]; rfl)
  · right
    have hdb : b.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hub
    rw [reverse_natDegree, natTrailingDegree_zero_of_coeff_zero_ne hbc0, Nat.sub_zero] at hdb
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hdb]; rfl)

lemma irred_map_numberField {K : Type} [Field K] [NumberField K]
    {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e)
    (hnd : ¬ p ∣ Module.finrank ℚ K) {q : ℚ[X]}
    (hq : Irreducible q) (hqdeg : q.natDegree = p ^ e) :
    Irreducible (q.map (algebraMap ℚ K)) := by
  set Q : K[X] := q.map (algebraMap ℚ K)
  have hQdeg : Q.natDegree = p ^ e := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hqdeg]
  have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hQdeg; omega
  have hQ_nu : ¬ IsUnit Q := by intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  have hfac_deg : ∀ r : K[X], Irreducible r → r ∣ Q → r.natDegree = p ^ e := by
    intro r hr hrd
    have hr_ne : r ≠ 0 := hr.ne_zero
    have hr_pos : 0 < r.natDegree := by
      by_contra h0
      have hd0 : r.natDegree = 0 := by omega
      exact hr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hr_ne, hd0]; rfl))
    have hr_le : r.natDegree ≤ p ^ e := hQdeg ▸ natDegree_le_of_dvd hrd hQ_ne
    let L := AdjoinRoot r
    have _ : Fact (Irreducible r) := ⟨hr⟩
    let _ : Field L := inferInstance
    have hfinKL : Module.finrank K L = r.natDegree := by
      rw [(AdjoinRoot.powerBasis hr_ne).finrank, AdjoinRoot.powerBasis_dim]
    have hfinK : Module.Finite ℚ K := inferInstance
    have hfinKL_fin : Module.Finite K L := (AdjoinRoot.powerBasis hr_ne).finite
    have hfinQL : Module.finrank ℚ L = Module.finrank ℚ K * r.natDegree := by
      rw [← hfinKL, Module.finrank_mul_finrank ℚ K L]
    set α : L := AdjoinRoot.root r
    have haeval_q : aeval α q = 0 := by
      have h1 : aeval α Q = 0 := by
        obtain ⟨t, ht⟩ := hrd
        rw [ht, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have h2 : aeval α Q = aeval α q := by
        dsimp [Q]
        rw [aeval_map_algebraMap]
      exact h2 ▸ h1
    let E := AdjoinRoot q
    have _ : Fact (Irreducible q) := ⟨hq⟩
    let _ : Field E := inferInstance
    have hfinQE : Module.finrank ℚ E = p ^ e := by
      rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hqdeg]
    let φ : E →+* L := AdjoinRoot.lift (algebraMap ℚ L) α (by
      rwa [← aeval_def])
    let _ : Algebra E L := φ.toAlgebra
    have _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap ℚ L x = φ (AdjoinRoot.of q x)
      rw [AdjoinRoot.lift_of])
    have _ : Module.Finite ℚ L := Module.Finite.trans K L
    have _ : Module.Finite E L := Module.Finite.of_restrictScalars_finite ℚ E L
    have hfinQL2 : Module.finrank ℚ L = p ^ e * Module.finrank E L := by
      rw [← hfinQE, Module.finrank_mul_finrank ℚ E L]
    have hdvd : p ^ e ∣ Module.finrank ℚ K * r.natDegree := ⟨Module.finrank E L, by omega⟩
    have hcop : Nat.Coprime (p ^ e) (Module.finrank ℚ K) :=
      (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
    have hdvd_r : p ^ e ∣ r.natDegree := hcop.dvd_of_dvd_mul_left hdvd
    have hge : p ^ e ≤ r.natDegree := Nat.le_of_dvd hr_pos hdvd_r
    omega
  refine ⟨hQ_nu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hQ_ne hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hQ_ne hab
  by_cases hua : IsUnit a
  · exact Or.inl hua
  · right
    obtain ⟨r, hr, hra⟩ := WfDvdMonoid.exists_irreducible_factor hua ha0
    have hrQ : r ∣ Q := hra.trans ⟨b, hab⟩
    have hrdeg := hfac_deg r hr hrQ
    have hadeq : a.natDegree = p ^ e := le_antisymm
      (hQdeg ▸ natDegree_le_of_dvd ⟨b, hab⟩ hQ_ne)
      (hrdeg ▸ natDegree_le_of_dvd hra ha0)
    have hsum : Q.natDegree = a.natDegree + b.natDegree := by
      rw [hab, natDegree_mul ha0 hb0]
    have hbdeg : b.natDegree = 0 := by omega
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hbdeg]; rfl)

lemma map_intCast_eq_map_rat {K : Type} [Field K] [CharZero K] (q : ℤ[X]) :
    q.map (Int.castRingHom K) = (q.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) := by
  rw [Polynomial.map_map]
  congr 1
  ext
  simp

lemma gTK_irreducible {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : Nat.Prime p)
    (hnd : ¬ p ∣ Module.finrank ℚ K) (m : ℕ) : Irreducible (gTK K p m) := by
  rw [gTK, map_intCast_eq_map_rat]
  apply irred_map_numberField (e := rBase m) hp (by unfold rBase; omega) hnd (gTQ_irreducible hp m)
  rw [gTK, natDegree_map_eq_of_injective Int.cast_injective, gTZ_natDegree hp m]
  rfl

lemma fTK_irreducible {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : Nat.Prime p)
    (hnd : ¬ p ∣ Module.finrank ℚ K) (m : ℕ) (i : Fin (m + 1)) : Irreducible (fTK K p m i) := by
  rw [fTK, map_intCast_eq_map_rat]
  apply irred_map_numberField (e := rBase m + 3 + i.val) hp (by unfold rBase; omega) hnd
    (fTQ_irreducible hp m i)
  rw [fTK, natDegree_map_eq_of_injective Int.cast_injective, (fTZ_deg_and_lc hp m i).1]
  rfl

lemma gZ_mapK_irreducible {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : Nat.Prime p)
    (hnd : ¬ p ∣ Module.finrank ℚ K) (b m : ℕ) :
    Irreducible ((gZ p b m).map (Int.castRingHom K)) := by
  have h := gTK_irreducible (K := K) hp hnd m
  rw [← scaleToT_gZ (K := K) p b m] at h
  exact (MulEquiv.irreducible_iff (scaleEquiv K b).toMulEquiv).mp h

lemma fZ_mapK_irreducible {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : Nat.Prime p)
    (hnd : ¬ p ∣ Module.finrank ℚ K) (b m : ℕ) (i : Fin (m + 1)) :
    Irreducible ((fZ p b m i).map (Int.castRingHom K)) := by
  have h := fTK_irreducible (K := K) hp hnd m i
  rw [← scaleToT_fZ (K := K) p b m i] at h
  exact (MulEquiv.irreducible_iff (scaleEquiv K b).toMulEquiv).mp h

lemma scaleToT_eq_comp {K : Type} [Field K] (b : ℕ) (q : K[X]) :
    scaleToT K b q = q.comp (C (dInt b : K)⁻¹ * X) := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [map_add, add_comp, h1, h2]
  | monomial n a =>
    rw [scaleToT, aeval_monomial, algebraMap_eq, ← C_mul_X_pow_eq_monomial,
      mul_comp, C_comp, pow_comp, X_comp]

lemma scaleToT_natDegree {K : Type} [Field K] [CharZero K] (b : ℕ) (q : K[X]) :
    (scaleToT K b q).natDegree = q.natDegree := by
  rw [scaleToT_eq_comp, natDegree_comp,
    natDegree_C_mul (inv_ne_zero (dInt_cast_ne_zero b)), natDegree_X, mul_one]

lemma fZ_mapK_natDegree {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : Nat.Prime p)
    (b m : ℕ) (i : Fin (m + 1)) :
    ((fZ p b m i).map (Int.castRingHom K)).natDegree = fDeg p m i := by
  rw [← scaleToT_natDegree b, scaleToT_fZ, fTK,
    natDegree_map_eq_of_injective Int.cast_injective, (fTZ_deg_and_lc hp m i).1]

lemma content_eq_one_of_isUnit {q : ℤ[X]} (hu : IsUnit q.content) : q.content = 1 := by
  have hnorm : normalize q.content = q.content := normalize_content
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · exact h1
  · rw [hm1] at hnorm
    have h1 : normalize (-1 : ℤ) = 1 := by
      rw [Int.normalize_of_nonpos (by decide)]; rfl
    omega

lemma gZ_isPrimitive {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) : (gZ p b m).IsPrimitive := by
  rw [isPrimitive_iff_content_eq_one]
  have h0 : (gZ p b m).coeff 0 = 5 := by
    rw [coeff_zero_eq_eval_zero]; simp [gZ, TZ, (degD_pos hp m).ne']
  have hd : (gZ p b m).coeff (degD p m) = (dInt b) ^ (degD p m) := by
    rw [gZ, TZ, mul_pow, ← map_ofNat (C : ℤ →+* ℤ[X]) 5, ← C_pow, coeff_add, coeff_C,
      ite_eq_right_iff.mpr (fun h => ((degD_pos hp m).ne' h).elim),
      zero_add, coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
  have hd1 : (gZ p b m).content ∣ 5 := h0 ▸ Polynomial.content_dvd_coeff (p := gZ p b m) 0
  have hd2 : (gZ p b m).content ∣ (dInt b) ^ (degD p m) :=
    hd ▸ Polynomial.content_dvd_coeff (p := gZ p b m) (degD p m)
  have hcop5 : IsCoprime (5 : ℤ) (dInt b) :=
    (show IsCoprime (5 : ℤ) 73 from ⟨-29, 2, by norm_num⟩).pow_right
  exact content_eq_one_of_isUnit (hcop5.pow_right.isUnit_of_dvd' hd1 hd2)

lemma fZ_isPrimitive {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (i : Fin (m + 1)) :
    (fZ p b m i).IsPrimitive := by
  rw [isPrimitive_iff_content_eq_one]
  have hc0 : (fZ p b m i).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [fZ, TZ, (sExp_pos i.val).ne', (fShift_pos hp m i).ne']
  have hd1 : (fZ p b m i).content ∣ 1 := hc0 ▸ Polynomial.content_dvd_coeff (p := fZ p b m i) 0
  exact content_eq_one_of_isUnit (isUnit_of_dvd_one hd1)

lemma FZ_isPrimitive {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) : (FZ p b m).IsPrimitive := by
  unfold FZ
  apply (gZ_isPrimitive hp b m).mul
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp [isPrimitive_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (fZ_isPrimitive hp b m a).mul ih

lemma isPrimitive_pow {q : ℤ[X]} (hq : q.IsPrimitive) : ∀ n : ℕ, (q ^ n).IsPrimitive
  | 0 => by simp [isPrimitive_one]
  | n + 1 => by rw [pow_succ]; exact (isPrimitive_pow hq n).mul hq

lemma finset_gcd_int_linear (s : Finset ℕ) (f : ℕ → ℤ) :
    ∃ c : ℕ → ℤ, ∑ j ∈ s, c j * f j = s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    set g : ℤ := s.gcd f
    have hab : (Int.gcd (f a) g : ℤ) = f a * Int.gcdA (f a) g + g * Int.gcdB (f a) g :=
      Int.gcd_eq_gcd_ab (f a) g
    have hgcd_eq : (insert a s).gcd f = (Int.gcd (f a) g : ℤ) := by
      rw [Finset.gcd_insert]
      rfl
    refine ⟨fun j => if j = a then Int.gcdA (f a) g else Int.gcdB (f a) g * c j, ?_⟩
    rw [Finset.sum_insert ha]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hrest : (∑ j ∈ s, (if j = a then Int.gcdA (f a) g else Int.gcdB (f a) g * c j) * f j) =
        Int.gcdB (f a) g * ∑ j ∈ s, c j * f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [ite_eq_right_iff.mpr (fun h => (hja h).elim)]; ring
    rw [hrest, hc, hgcd_eq, hab]
    ring

lemma int_poly_primitive_bezout (q : ℤ[X]) (hq : q.IsPrimitive) :
    ∃ c : ℕ → ℤ, ∑ j ∈ Finset.range (q.natDegree + 1), c j * q.coeff j = 1 := by
  obtain ⟨c, hc⟩ := finset_gcd_int_linear (Finset.range (q.natDegree + 1)) q.coeff
  refine ⟨c, ?_⟩
  rw [hc, ← Polynomial.content_eq_gcd_range_of_lt q (q.natDegree + 1) (Nat.lt_succ_self _),
    hq.content_eq_one]

lemma FZ_eval_zero {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) : eval 0 (FZ p b m) = 5 := by
  have hg : eval 0 (gZ p b m) = 5 := by simp [gZ, TZ, (degD_pos hp m).ne']
  have hf : ∀ i : Fin (m + 1), eval 0 (fZ p b m i) = 1 := fun i => by
    simp [fZ, TZ, (sExp_pos i.val).ne', (fShift_pos hp m i).ne']
  simp [FZ, eval_mul, eval_prod, hg, hf]

lemma FZ_ne_zero {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) : FZ p b m ≠ 0 := by
  intro h
  have := FZ_eval_zero hp b m
  rw [h, eval_zero] at this
  omega

def monDeg {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : ℕ :=
  e.sum (fun i k => k * sExp i.val)

def monScale (K : Type) [Field K] {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : K :=
  if e.sum (fun _ k => k) = 0 then 1
  else if e.sum (fun _ k => k) = 1 then 8
  else if ∃ i, e i = 2 then 16
  else 32

def lamPoly {K : Type} [Field K] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (a : K[X]) : K :=
  ∑ e ∈ P.support, (P.coeff e : K) * (a.coeff (monDeg e) / monScale K e)

lemma lamPoly_zero {K : Type} [Field K] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) :
    lamPoly (K := K) P 0 = 0 := by
  simp [lamPoly]

lemma lamPoly_add {K : Type} [Field K] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (a b : K[X]) :
    lamPoly P (a + b) = lamPoly P a + lamPoly P b := by
  simp only [lamPoly, coeff_add, add_div, mul_add, Finset.sum_add_distrib]

lemma lamPoly_neg {K : Type} [Field K] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (a : K[X]) :
    lamPoly P (-a) = -lamPoly P a := by
  simp only [lamPoly, coeff_neg, neg_div, mul_neg, Finset.sum_neg_distrib]

lemma lamPoly_C_mul {K : Type} [Field K] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (c : K) (a : K[X]) :
    lamPoly P (C c * a) = c * lamPoly P a := by
  simp only [lamPoly, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma finsupp_deg_le_two_cases {m : ℕ} (e : Fin (m + 1) →₀ ℕ)
    (he : e.sum (fun _ k => k) ≤ 2) :
    e = 0 ∨
    (∃ i, e = Finsupp.single i 1) ∨
    (∃ i, e = Finsupp.single i 2) ∨
    (∃ i j, i ≠ j ∧ e = Finsupp.single i 1 + Finsupp.single j 1) := by
  have hsum : ∑ i : Fin (m + 1), e i ≤ 2 := by
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
  by_cases h0 : ∑ i : Fin (m + 1), e i = 0
  · left
    ext i
    have hi : e i = 0 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    simp [hi]
  · have hpos : ∃ i, 0 < e i := by
      by_contra hall
      push Not at hall
      apply h0
      exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    obtain ⟨i, hi⟩ := hpos
    have hle : e i ≤ 2 :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
    have hrest : ∑ j ∈ Finset.univ.erase i, e j = (∑ j : Fin (m + 1), e j) - e i := by
      have := Finset.add_sum_erase Finset.univ (fun j => e j) (Finset.mem_univ i)
      omega
    by_cases hi2 : e i = 2
    · right; right; left
      refine ⟨i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi2]
      · have hj0 : e j = 0 := by
          have hs0 : ∑ k ∈ Finset.univ.erase i, e k = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp hs0) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        rw [hj0, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hji h.symm).elim)]
    · have hi1 : e i = 1 := by omega
      by_cases hr0 : ∑ j ∈ Finset.univ.erase i, e j = 0
      · right; left
        refine ⟨i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hi1]
        · have hj0 : e j = 0 := (Finset.sum_eq_zero_iff.mp hr0) j
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rw [hj0, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hji h.symm).elim)]
      · have hr1 : ∑ j ∈ Finset.univ.erase i, e j = 1 := by omega
        have hjpos : ∃ j ∈ Finset.univ.erase i, 0 < e j := by
          by_contra hall
          push Not at hall
          apply hr0
          exact Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j hj)
        obtain ⟨j, hjmem, hj⟩ := hjpos
        have hij : i ≠ j := (Finset.mem_erase.mp hjmem).1.symm
        have hjle : e j ≤ 1 := by
          have := Finset.single_le_sum (f := fun k => e k) (fun _ _ => Nat.zero_le _) hjmem
          omega
        have hj1 : e j = 1 := by omega
        right; right; right
        refine ⟨i, j, hij, ?_⟩
        ext k
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hki : k = i
        · subst hki; simp [hi1, hij.symm]
        · by_cases hkj : k = j
          · subst hkj; simp [hj1, hij]
          · have hk0 : e k = 0 := by
              have hrem : ∑ t ∈ (Finset.univ.erase i).erase j, e t = 0 := by
                have := Finset.add_sum_erase (Finset.univ.erase i) (fun t => e t) hjmem
                omega
              exact (Finset.sum_eq_zero_iff.mp hrem) k
                (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
            rw [hk0, ite_eq_right_iff.mpr (fun h => (hki h.symm).elim),
              ite_eq_right_iff.mpr (fun h => (hkj h.symm).elim), add_zero]

lemma L_sq_coeffs {K : Type} [Field K] {m : ℕ} (n : Fin (m + 1) → ℤ) :
    let L : K[X] := 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
    (L ^ 2).coeff 0 = 1 ∧
    (∀ i : Fin (m + 1), (L ^ 2).coeff (sExp i.val) = 8 * (n i : K)) ∧
    (∀ i : Fin (m + 1), (L ^ 2).coeff (2 * sExp i.val) = 16 * (n i : K) ^ 2) ∧
    (∀ i j : Fin (m + 1), i ≠ j →
      (L ^ 2).coeff (sExp i.val + sExp j.val) = 32 * (n i : K) * (n j : K)) := by
  intro L
  set S : K[X] := ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
  have hL2 : L ^ 2 = 1 + C 2 * S + S * S := by
    dsimp [L, S]; rw [map_ofNat (C : K →+* K[X]) 2]; ring
  have hS_coeff : ∀ k : ℕ, S.coeff k =
      ∑ i : Fin (m + 1), if sExp i.val = k then 4 * (n i : K) else 0 := by
    intro k
    rw [show S = ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val) from rfl, sum_coeff_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : sExp i.val = k
    · subst h; simp
    · have h' : k ≠ sExp i.val := Ne.symm h
      simp [h, h']
  have hS2_coeff : ∀ k : ℕ, (S * S).coeff k =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if sExp i.val + sExp j.val = k then 16 * (n i : K) * (n j : K) else 0 := by
    intro k
    have hmul : S * S = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        C (16 * (n i : K) * (n j : K)) * X ^ (sExp i.val + sExp j.val) := by
      dsimp [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_assoc (C (4 * (n i : K))), mul_left_comm (X ^ (sExp i.val)),
        ← mul_assoc (C (4 * (n i : K))), ← C_mul]
      congr 2; ring
    rw [hmul, sum_coeff_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_coeff_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : sExp i.val + sExp j.val = k
    · subst h; simp
    · have h' : k ≠ sExp i.val + sExp j.val := Ne.symm h
      simp [h, h']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL2, coeff_add, coeff_add, coeff_one, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
      coeff_C_mul, hS_coeff, hS2_coeff]
    have h1 : ∀ i : Fin (m + 1), sExp i.val ≠ 0 := fun i => (sExp_pos i.val).ne'
    simp [h1]
  · intro i
    rw [hL2, coeff_add, coeff_add, coeff_one,
      ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne' h).elim), zero_add,
      coeff_C_mul, hS_coeff, hS2_coeff]
    have hsum1 : (∑ j : Fin (m + 1), if sExp j.val = sExp i.val then 4 * (n j : K) else 0) =
        4 * (n i : K) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact ite_eq_right_iff.mpr fun h => (hji (Fin.ext (sExp_inj h))).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hsum2 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if sExp a.val + sExp b.val = sExp i.val then 16 * (n a : K) * (n b : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      exact ite_eq_right_iff.mpr fun h => (sExp_ne_add i.val a.val b.val h.symm).elim
    rw [hsum1, hsum2]; ring
  · intro i
    have h2pos : 2 * sExp i.val ≠ 0 := by have := sExp_pos i.val; omega
    have h2eq : 2 * sExp i.val = sExp i.val + sExp i.val := by omega
    rw [hL2, coeff_add, coeff_add, coeff_one,
      ite_eq_right_iff.mpr (fun h => (h2pos h).elim), zero_add, coeff_C_mul, hS_coeff, hS2_coeff]
    have hsum1 : (∑ j : Fin (m + 1), if sExp j.val = 2 * sExp i.val then 4 * (n j : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      exact ite_eq_right_iff.mpr fun h => (sExp_ne_add j.val i.val i.val (h.trans h2eq)).elim
    have hsum2 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if sExp a.val + sExp b.val = 2 * sExp i.val then 16 * (n a : K) * (n b : K) else 0) =
        16 * (n i : K) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left_iff.mpr (fun h => (h h2eq.symm).elim)]; ring
        · intro b _ hbi
          exact ite_eq_right_iff.mpr fun h => (hbi (Fin.ext (sExp_inj (by omega)))).elim
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [h2eq] at h
        rcases sExp_add_inj h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact (hai (Fin.ext ha)).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum1, hsum2]; ring
  · intro i j hij
    have hpos : sExp i.val + sExp j.val ≠ 0 := by have := sExp_pos i.val; omega
    rw [hL2, coeff_add, coeff_add, coeff_one,
      ite_eq_right_iff.mpr (fun h => (hpos h).elim), zero_add, coeff_C_mul, hS_coeff, hS2_coeff]
    have hsum1 : (∑ k : Fin (m + 1),
        if sExp k.val = sExp i.val + sExp j.val then 4 * (n k : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      exact ite_eq_right_iff.mpr fun h => (sExp_ne_add k.val i.val j.val h).elim
    have hsum2 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if sExp a.val + sExp b.val = sExp i.val + sExp j.val then
          16 * (n a : K) * (n b : K) else 0) = 32 * (n i : K) * (n j : K) := by
      have hterm : ∀ a : Fin (m + 1),
          (∑ b : Fin (m + 1), if sExp a.val + sExp b.val = sExp i.val + sExp j.val then
            16 * (n a : K) * (n b : K) else 0) =
          (if a = i then 16 * (n i : K) * (n j : K) else 0) +
          (if a = j then 16 * (n j : K) * (n i : K) else 0) := by
        intro a
        by_cases hai : a = i
        · subst hai
          rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim),
            ite_eq_right_iff.mpr (fun h => (hij h).elim), add_zero, Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            exact ite_eq_right_iff.mpr fun h => (hbj (Fin.ext (sExp_inj (by omega)))).elim
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · by_cases haj : a = j
          · subst haj
            rw [ite_eq_right_iff.mpr (fun h => (hij h.symm).elim),
              ite_eq_left_iff.mpr (fun h => (h rfl).elim), zero_add, Finset.sum_eq_single i]
            · rw [ite_eq_left_iff.mpr (fun h => (h (Nat.add_comm _ _)).elim)]
            · intro b _ hbi
              exact ite_eq_right_iff.mpr fun h => (hbi (Fin.ext (sExp_inj (by omega)))).elim
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · rw [ite_eq_right_iff.mpr (fun h => (hai h).elim),
              ite_eq_right_iff.mpr (fun h => (haj h).elim), add_zero]
            refine Finset.sum_eq_zero fun b _ => ?_
            refine ite_eq_right_iff.mpr fun h => ?_
            rcases sExp_add_inj h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hai (Fin.ext h1)).elim
            · exact (haj (Fin.ext h1)).elim
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
      ring
    rw [hsum1, hsum2]; ring

lemma lamPoly_L_sq {K : Type} [Field K] [CharZero K] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) ℤ) (hP : P.totalDegree ≤ 2) (n : Fin (m + 1) → ℤ) :
    let L : K[X] := 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
    lamPoly P (L ^ 2) = (MvPolynomial.eval n P : K) := by
  intro L
  obtain ⟨hc0, hcs, hc2s, hcss⟩ := L_sq_coeffs (K := K) n
  rw [MvPolynomial.eval_eq', Int.cast_sum, lamPoly]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e.sum (fun _ k => k) ≤ 2 :=
    le_trans (MvPolynomial.le_totalDegree he) hP
  rw [Int.cast_mul, Int.cast_prod]
  congr 1
  rcases finsupp_deg_le_two_cases e hdeg with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have hmd : monDeg (0 : Fin (m + 1) →₀ ℕ) = 0 := by simp [monDeg]
    have hms : monScale K (0 : Fin (m + 1) →₀ ℕ) = 1 := by simp [monScale]
    rw [hmd, hms, hc0]
    simp
  · have hmd : monDeg (Finsupp.single i 1) = sExp i.val := by simp [monDeg]
    have hms : monScale K (Finsupp.single i 1) = 8 := by simp [monScale]
    rw [hmd, hms, hcs i]
    have hprod : (∏ x : Fin (m + 1), ((n x ^ (Finsupp.single i 1) x : ℤ) : K)) = (n i : K) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro x _ hxi
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hxi h.symm).elim)]
        simp
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hprod]
    field_simp
  · have hsum2 : (Finsupp.single i 2 : Fin (m + 1) →₀ ℕ).sum (fun _ k => k) = 2 := by simp
    have hex2 : ∃ k : Fin (m + 1), (Finsupp.single i 2 : Fin (m + 1) →₀ ℕ) k = 2 := ⟨i, by simp⟩
    have hmd : monDeg (Finsupp.single i 2) = 2 * sExp i.val := by simp [monDeg]
    have hms : monScale K (Finsupp.single i 2) = 16 := by simp [monScale, hsum2, hex2]
    rw [hmd, hms, hc2s i]
    have hprod : (∏ x : Fin (m + 1), ((n x ^ (Finsupp.single i 2) x : ℤ) : K)) = (n i : K) ^ 2 := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro x _ hxi
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hxi h.symm).elim)]
        simp
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hprod]
    field_simp
  · have hsum2 : (Finsupp.single i 1 + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ).sum (fun _ k => k) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    have hne2 : ¬ ∃ k : Fin (m + 1), (Finsupp.single i 1 + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) k = 2 := by
      rintro ⟨k, hk⟩
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hk
      by_cases hki : i = k
      · subst hki; simp [hij.symm] at hk
      · by_cases hkj : j = k
        · subst hkj; simp [hij] at hk
        · simp [hki, hkj] at hk
    have hmd : monDeg (Finsupp.single i 1 + Finsupp.single j 1) = sExp i.val + sExp j.val := by
      rw [monDeg, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
      simp
    have hms : monScale K (Finsupp.single i 1 + Finsupp.single j 1) = 32 := by
      unfold monScale
      rw [hsum2, ite_eq_right_iff.mpr (fun h => by omega),
        ite_eq_right_iff.mpr (fun h => by omega),
        ite_eq_right_iff.mpr (fun h => (hne2 h).elim)]
    rw [hmd, hms, hcss i j hij]
    have hprod : (∏ x : Fin (m + 1),
        ((n x ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) x) : ℤ) : K)) =
        (n i : K) * (n j : K) := by
      rw [Finset.prod_eq_mul i j hij]
      · simp [Finsupp.add_apply, hij, hij.symm]
      · intro x _ ⟨hxi, hxj⟩
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h => (hxi h.symm).elim),
          ite_eq_right_iff.mpr (fun h => (hxj h.symm).elim)]
        simp
      · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hprod]
    field_simp

lemma dvd_prod_primes {K ι : Type} [Field K] (S : Finset ι) (q : ι → K[X])
    (hq : ∀ i ∈ S, Prime (q i)) (e : ℕ) :
    ∀ p : K[X], p ∣ ∏ i ∈ S, (q i) ^ e →
      ∃ (c : K) (r : ι → ℕ), c ≠ 0 ∧ p = C c * ∏ i ∈ S, (q i) ^ (r i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p hp
    rw [Finset.prod_empty] at hp
    have hu : IsUnit p := isUnit_of_dvd_one hp
    obtain ⟨c, hc0, rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact ⟨c, fun _ => 0, hc0.ne_zero, by simp⟩
  | insert a s ha ih =>
    intro p hp
    rw [Finset.prod_insert ha] at hp
    have hqa : Prime (q a) := hq a (Finset.mem_insert_self a s)
    set g1 := gcd p ((q a) ^ e)
    have hg1_p : g1 ∣ p := gcd_dvd_left p ((q a) ^ e)
    have hg1_q : g1 ∣ (q a) ^ e := gcd_dvd_right p ((q a) ^ e)
    obtain ⟨ra, hle, hass⟩ := (dvd_prime_pow hqa e).mp hg1_q
    obtain ⟨u, hu⟩ := hass.symm
    obtain ⟨c1, hc1, hu_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hg1_eq : g1 = C c1 * (q a) ^ ra := by
      rw [← hu, ← hu_eq, mul_comm]
    obtain ⟨p', hp'⟩ := hg1_p
    have hp'_dvd : p' ∣ ∏ i ∈ s, (q i) ^ e := by
      have hdiv : (q a) ^ ra * p' ∣ (q a) ^ ra * ((q a) ^ (e - ra) * ∏ i ∈ s, (q i) ^ e) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
        have h1 : (q a) ^ ra ∣ g1 := ⟨C c1, by rw [hg1_eq, mul_comm]⟩
        exact (mul_dvd_mul_right h1 p').trans (hp' ▸ hp)
      have hdiv2 : p' ∣ (q a) ^ (e - ra) * ∏ i ∈ s, (q i) ^ e :=
        (mul_dvd_mul_iff_left (pow_ne_zero ra hqa.ne_zero)).mp hdiv
      by_cases hra : ra = e
      · rw [hra, Nat.sub_self, pow_zero, one_mul] at hdiv2
        exact hdiv2
      · have hcop : IsCoprime p' ((q a) ^ (e - ra)) := by
          apply IsCoprime.pow_right
          apply (hqa.coprime_iff_not_dvd.mpr ?_).symm
          intro hd
          have hle' : ra + 1 ≤ e := by omega
          have h1 : (q a) ^ (ra + 1) ∣ p := by
            rw [hp', hg1_eq, pow_succ]
            obtain ⟨t, rfl⟩ := hd
            refine ⟨C c1 * t, ?_⟩; ring
          have h2 : (q a) ^ (ra + 1) ∣ (q a) ^ e := pow_dvd_pow (q a) hle'
          have h3 : (q a) ^ (ra + 1) ∣ g1 := dvd_gcd h1 h2
          rw [hg1_eq, pow_succ] at h3
          have h4 : q a ∣ C c1 := by
            obtain ⟨t, ht⟩ := h3
            have h5 : (q a) ^ ra * C c1 = (q a) ^ ra * (q a * t) := by
              rw [mul_comm ((q a) ^ ra) (C c1), ht]; ring
            exact ⟨t, mul_left_cancel₀ (pow_ne_zero ra hqa.ne_zero) h5⟩
          exact hqa.not_isUnit (isUnit_of_dvd_unit h4 (isUnit_C.mpr hc1))
        exact hcop.dvd_of_dvd_mul_left hdiv2
    obtain ⟨c2, r2, hc2, hp'_eq⟩ := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi)) p' hp'_dvd
    refine ⟨c1 * c2, Function.update r2 a ra, mul_ne_zero hc1.ne_zero hc2, ?_⟩
    rw [hp', hg1_eq, hp'_eq, Finset.prod_insert ha, Function.update_self]
    have hprod : ∏ i ∈ s, (q i) ^ (Function.update r2 a ra i) = ∏ i ∈ s, (q i) ^ (r2 i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (fun (h : i = a) => ha (h ▸ hi))]
    rw [hprod, map_mul]
    ring

lemma int_dvd_of_OK_dvd {K : Type} [Field K] [NumberField K] {a b : ℤ}
    (h : (a : 𝓞 K) ∣ (b : 𝓞 K)) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨w, hw⟩ := h
    simp only [Int.cast_zero, zero_mul] at hw
    have hb : b = 0 := Int.cast_injective (α := 𝓞 K) (hw.trans (Int.cast_zero.symm))
    simp [hb]
  · obtain ⟨w, hw⟩ := h
    have hwK : (b : K) = (a : K) * (w : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hw
      simpa using this
    have hwq : (w : K) = algebraMap ℚ K ((b : ℚ) / (a : ℚ)) := by
      have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha
      apply mul_left_cancel₀ haK
      rw [← hwK, map_div₀, map_intCast, map_intCast, mul_div_cancel₀ _ haK]
    have hint : IsIntegral ℤ ((b : ℚ) / (a : ℚ)) := by
      have hintK : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) / (a : ℚ))) :=
        hwq ▸ RingOfIntegers.isIntegral_coe w
      exact isIntegral_algebraMap_iff.mp hintK
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨q, ?_⟩
    have hq' : (b : ℚ) = (a : ℚ) * (q : ℚ) := by
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
      have h1 : (q : ℚ) = (b : ℚ) / (a : ℚ) := hq
      rw [h1, mul_div_cancel₀ _ haQ]
    exact_mod_cast hq'

lemma norm_sub_dvd_of_dvd {K : Type} [Field K] [NumberField K] {d : ℕ}
    {x y : 𝓞 K} (h : (d : 𝓞 K) ∣ x - y) :
    (d : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y := by
  classical
  obtain ⟨w, hw⟩ := h
  let b := RingOfIntegers.basis K
  let f : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  have hM : f.mapMatrix (Algebra.leftMulMatrix b x) = f.mapMatrix (Algebra.leftMulMatrix b y) := by
    have hxy : x = y + (d : 𝓞 K) * w := by linear_combination hw
    rw [hxy, map_add, map_mul, map_natCast]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.natCast_apply, map_add, map_mul]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp [f]
  have hdet : f (Algebra.norm ℤ x) = f (Algebra.norm ℤ y) := by
    rw [Algebra.norm_eq_matrix_det b x, Algebra.norm_eq_matrix_det b y,
      RingHom.map_det, RingHom.map_det, hM]
  have hsub : ((Algebra.norm ℤ x - Algebra.norm ℤ y : ℤ) : ZMod d) = 0 := by
    rw [Int.cast_sub]; exact sub_eq_zero.mpr hdet
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub

lemma OK_no_dvd16_mod_five {K : Type} [Field K] [NumberField K]
    {b : ℕ} (hb : 0 < b)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    {u : 𝓞 K} (hu16 : u ∣ 16) (hu5 : (dInt b : 𝓞 K) ∣ u - 5) : False := by
  set h := Module.finrank ℚ K
  have hh : 0 < h := Module.finrank_pos
  have hrank : Module.finrank ℤ (𝓞 K) = h := RingOfIntegers.rank K
  have hN16 : Algebra.norm ℤ u ∣ (16 : ℤ) ^ h := by
    obtain ⟨v, hv⟩ := hu16
    have h1 := congrArg (Algebra.norm ℤ) hv
    rw [map_mul, show (16 : 𝓞 K) = algebraMap ℤ (𝓞 K) 16 by simp,
      Algebra.norm_algebraMap, hrank] at h1
    exact ⟨Algebra.norm ℤ v, h1⟩
  have hNabs : (Algebra.norm ℤ u).natAbs ∣ 2 ^ (4 * h) := by
    have h16 : (16 : ℤ) ^ h = (2 : ℤ) ^ (4 * h) := by
      rw [pow_mul]; norm_num
    rw [h16] at hN16
    have h2 := Int.dvd_natAbs.mpr hN16
    have h3 : ((2 : ℕ) ^ (4 * h) : ℤ) = (2 : ℤ) ^ (4 * h) := by norm_cast
    rw [← h3] at h2
    exact Int.ofNat_dvd.mp (by simpa using h2)
  obtain ⟨a, ha, ha_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hNabs
  have hN5 : ((73 : ℕ) ^ b : ℤ) ∣ Algebra.norm ℤ u - (5 : ℤ) ^ h := by
    have hd : (dInt b : 𝓞 K) = (((73 : ℕ) ^ b : ℕ) : 𝓞 K) := by
      unfold dInt; push_cast; rfl
    rw [hd] at hu5
    have hmod := norm_sub_dvd_of_dvd hu5
    have hnorm5 : Algebra.norm ℤ (5 : 𝓞 K) = (5 : ℤ) ^ h := by
      rw [show (5 : 𝓞 K) = algebraMap ℤ (𝓞 K) 5 by simp, Algebra.norm_algebraMap, hrank]
    rw [hnorm5] at hmod
    exact hmod
  obtain ⟨hne1, hne2⟩ := Conjectures.CenterManuscripts.QuarticNormObstruction b h hb hh hcase a ha
  rcases Int.natAbs_eq (Algebra.norm ℤ u) with hpos | hneg
  · rw [ha_eq] at hpos
    rw [hpos] at hN5
    apply hne1
    have hsub : ((73 : ℕ) ^ b : ℤ) ∣ ((5 ^ h : ℕ) : ℤ) - ((2 ^ a : ℕ) : ℤ) := by
      obtain ⟨t, ht⟩ := hN5
      refine ⟨-t, ?_⟩
      push_cast at ht ⊢
      linarith
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
      obtain ⟨t, ht⟩ := hsub
      refine ⟨-t, ?_⟩
      push_cast at ht ⊢
      linarith))
  · rw [ha_eq] at hneg
    rw [hneg] at hN5
    apply hne2
    have hsum : ((73 : ℕ) ^ b : ℤ) ∣ ((5 ^ h + 2 ^ a : ℕ) : ℤ) := by
      obtain ⟨t, ht⟩ := hN5
      refine ⟨-t, ?_⟩
      push_cast at ht ⊢
      linarith
    exact Nat.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mp hsum)

end

end QFP

