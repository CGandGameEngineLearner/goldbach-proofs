module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def natDegreeIdentity (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem rangeIdentity_13 (D : ℕ) (q : k[X]) (x y : A) :
    natDegreeIdentity D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [natDegreeIdentity, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem formEqSym (D : ℕ) (p q : k[X]) (x y : A) : natDegreeIdentity D (p + q) x y = natDegreeIdentity D p x y + natDegreeIdentity D q x y := by
  simp [natDegreeIdentity]

theorem subIdentity_80 (D : ℕ) (p q : k[X]) (x y : A) : natDegreeIdentity D (p - q) x y = natDegreeIdentity D p x y - natDegreeIdentity D q x y := by
  simp [natDegreeIdentity]

theorem mulEqAlgebraMap (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    natDegreeIdentity D (C c * q) x y = algebraMap k A c * natDegreeIdentity D q x y := by
  simp [natDegreeIdentity]

theorem fromBlocksIdentity_3 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    natDegreeIdentity D (∑ i ∈ s, q i) x y = ∑ i ∈ s, natDegreeIdentity D (q i) x y := by
  simp [natDegreeIdentity, homogenize_finsetSum]

theorem valueEqZero_91 (D : ℕ) (x y : A) : natDegreeIdentity D (1 : k[X]) x y = y ^ D := by
  simp [natDegreeIdentity]

theorem mulIdentity_68 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    natDegreeIdentity (D + E) (p * q) x y = natDegreeIdentity D p x y * natDegreeIdentity E q x y := by
  simp [natDegreeIdentity, homogenize_mul p q hp hq]

theorem natDegreeLeN_4 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem keyMvPolynomial_2 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    natDegreeIdentity n (L ^ n) x y = natDegreeIdentity 1 L x y ^ n := by
  induction n with
  | zero => simp [valueEqZero_91]
  | succ n ih => rw [pow_succ, mulIdentity_68 (natDegreeLeN_4 hL n) hL, ih, pow_succ]

theorem addEqAlgebraMap (a b : k) (x y : A) :
    natDegreeIdentity 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [natDegreeIdentity]

theorem mulEqPow_13 (D : ℕ) (q : k[X]) (c x y : A) : natDegreeIdentity D q (c * x) (c * y) = c ^ D * natDegreeIdentity D q x y := by
  rw [rangeIdentity_13, rangeIdentity_13, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem qIdentity_4 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : natDegreeIdentity D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem evalIdentity_272 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : natDegreeIdentity D q v 1 = q.eval v := by
  rw [natDegreeIdentity, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem coeffIdentity_141 (D : ℕ) (q : k[X]) : natDegreeIdentity D q (1 : k) 0 = q.coeff D := by
  rw [rangeIdentity_13, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem natDegreeBound_4 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (natDegreeIdentity D q L L').natDegree ≤ D := by
  rw [rangeIdentity_13]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := natDegreeLeN_4 hL i
  have h₂ := natDegreeLeN_4 hL' (D - i)
  omega

theorem rangeIdentitySumCongrEq (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    natDegreeIdentity D (natDegreeIdentity D q L L') x y = natDegreeIdentity D q (natDegreeIdentity 1 L x y) (natDegreeIdentity 1 L' x y) := by
  rw [rangeIdentity_13 D q L L', fromBlocksIdentity_3, rangeIdentity_13 D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, mulEqAlgebraMap,
    mulIdentity_68 (natDegreeLeN_4 hL i) (natDegreeLeN_4 hL' j), keyMvPolynomial_2 hL, keyMvPolynomial_2 hL',
    mul_assoc]

def pxImpl (s : OnePoint k) : k := s.elim 1 id
def pyImpl (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := natDegreeIdentity D q (pxImpl s) (pyImpl s)
def natDegreeNeEval (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegreeBound_3 (f g : k[X]) : f.natDegree ≤ maxNatDegree f g := le_max_left _ _

theorem natDegreeBound_2 (f g : k[X]) : g.natDegree ≤ maxNatDegree f g := le_max_right _ _

theorem onePointEqCoeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := coeffIdentity_141 D q

theorem evalIdentity_13 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := evalIdentity_272 hq v

theorem natDegreeLeOne (s : OnePoint k) : (natDegreeNeEval s).natDegree ≤ 1 := by
  cases s <;> simp [natDegreeNeEval]

theorem valueNeZero_37 (s : OnePoint k) : natDegreeNeEval s ≠ 0 := by
  cases s <;> simp [natDegreeNeEval, X_sub_C_ne_zero]

theorem valueEqZero_292 (s : OnePoint k) : val 1 (natDegreeNeEval s) s = 0 := by
  cases s with
  | infty => simp [onePointEqCoeff, natDegreeNeEval, coeff_one]
  | coe v => rw [evalIdentity_13 (natDegreeLeOne _)]; simp [natDegreeNeEval]

theorem lEqMul {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * natDegreeNeEval s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, addEqAlgebraMap, pxImpl, pyImpl, natDegreeNeEval] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, addEqAlgebraMap, pxImpl, pyImpl, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, natDegreeNeEval, sub_eq_add_neg, mul_add]⟩

theorem isCoprimeInProof_4 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (natDegreeNeEval s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [evalIdentity_13 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem elimVAddIdentity_2 (l : OnePoint k) (f g : k[X]) : elimVAdd l f g = natDegreeIdentity 1 (natDegreeNeEval l) g f := by
  cases l <;> simp [elimVAdd, natDegreeNeEval, natDegreeIdentity]

theorem matrixIdentityIdentity_3 (f g : k[X]) (s : OnePoint k) :
    onePoint_4 f g s = matrixIdentity_3 (val (maxNatDegree f g) f s) (val (maxNatDegree f g) g s) := by
  cases s with
  | infty => simp [onePoint_4, onePointEqCoeff]
  | coe v => rw [evalIdentity_13 (natDegreeBound_3 f g), evalIdentity_13 (natDegreeBound_2 f g)]; rfl

theorem vAddIffNatDegree {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ vAdd b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = natDegreeNeEval b ^ m * r := by
  cases b with
  | infty =>
    simp only [vAdd, natDegreeNeEval, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [vAdd, natDegreeNeEval, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem vAddIdentity_12 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    vAdd b D (C c * q) = vAdd b D q := by
  cases b with
  | infty => simp [vAdd, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [vAdd, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem inftyPushNe {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegree f g) f s ≠ 0 ∨ val (maxNatDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [onePointEqCoeff, onePointEqCoeff]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have hNeInProof := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [maxNatDegree]
    omega
  | coe v =>
    rw [evalIdentity_13 (natDegreeBound_3 f g), evalIdentity_13 (natDegreeBound_2 f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem dIdentity_4 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : maxNatDegree f g = D := by
  rw [onePointEqCoeff, onePointEqCoeff] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem aevalAevalIdentity_2 {c : k} (hc : c ≠ 0) (x y : k) : matrixIdentity_3 (c * x) (c * y) = matrixIdentity_3 x y := by
  by_cases hx : x = 0 <;> simp [matrixIdentity_3, hc, hx, mul_div_mul_left _ _ hc]

theorem cNeMatrixIdentity {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * pxImpl (matrixIdentity_3 x y) ∧ x = c * pyImpl (matrixIdentity_3 x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [matrixIdentity_3, hx, pxImpl], by simp [matrixIdentity_3, hx, pyImpl]⟩
  · exact ⟨x, hx, by simp [matrixIdentity_3, hx, pxImpl, mul_div_cancel₀], by simp [matrixIdentity_3, hx, pyImpl]⟩

end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
