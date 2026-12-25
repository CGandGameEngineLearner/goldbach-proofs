module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

def detLog (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def natDegreeNeEval (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def elimOnePoint (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def AevalNormCondition (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ detLog b D q

theorem detLogEqReflect (D : ℕ) (q : k[X]) : detLog OnePoint.infty D q = reflect D q := rfl
theorem detLogEqAdd (c : k) (D : ℕ) (q : k[X]) : detLog (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem onePointEqOne : natDegreeNeEval (OnePoint.infty : OnePoint k) = 1 := rfl
theorem onePointEqSub (c : k) : natDegreeNeEval (c : OnePoint k) = X - C c := rfl

theorem detLogEqZero (b : OnePoint k) (D : ℕ) : detLog b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [detLogEqReflect]
  | coe c => simp [detLogEqAdd]

theorem detLogIdentity (b : OnePoint k) (D : ℕ) (p q : k[X]) : detLog b D (p - q) = detLog b D p - detLog b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [detLogEqReflect, reflect_sub]
  | coe c => simp only [detLogEqAdd, sub_comp]

theorem detLogIdentity_4 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : detLog b D (C a * q) = C a * detLog b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [detLogEqReflect, reflect_C_mul]
  | coe c => simp only [detLogEqAdd, mul_comp, C_comp]

theorem locInProof_23 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    detLog b (D + E) (p * q) = detLog b D p * detLog b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [detLogEqAdd, mul_comp]

theorem detLogEqOne_2 (b : OnePoint k) : detLog b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [detLogEqReflect]
  | coe c => simp [detLogEqAdd]

theorem detLogIdentity_3 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    detLog b m (p ^ m) = detLog b 1 p ^ m := by
  induction m with
  | zero => simp [detLogEqOne_2]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, locInProof_23 b hm hp, ih, pow_succ]

theorem monicInProof_12 (b : OnePoint k) : (natDegreeNeEval b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem natDegreeLeOne_3 (b : OnePoint k) : (natDegreeNeEval b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [onePointEqOne]
  | coe c => simp [onePointEqSub]

theorem natDegreeLeM_2 (b : OnePoint k) (m : ℕ) : (natDegreeNeEval b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := natDegreeLeOne_3 b; nlinarith)

theorem detLogEqX (b : OnePoint k) : detLog b 1 (natDegreeNeEval b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [detLogEqReflect, onePointEqOne]
  | coe c => simp [detLogEqAdd, onePointEqSub]

theorem natDegreeLeE (b : OnePoint k) (e : ℕ) : (elimOnePoint b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [elimOnePoint]
  | coe c => simp [elimOnePoint]

theorem detLogEqOne (b : OnePoint k) (e : ℕ) : detLog b e (elimOnePoint b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [detLogEqReflect, elimOnePoint, reflect_monomial]
  | coe c => simp [detLogEqAdd, elimOnePoint]

theorem isCoprimeDetLog {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (detLog b' 1 (natDegreeNeEval b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [detLogEqAdd, onePointEqOne]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [detLogEqReflect, onePointEqSub]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [detLogEqAdd, onePointEqSub] using hc

theorem onePoint_18 (b : OnePoint k) (D : ℕ) (q : k[X]) : AevalNormCondition b D 0 q := by simp [AevalNormCondition]

theorem placeAeval (b : OnePoint k) (D m : ℕ) : AevalNormCondition b D m (0 : k[X]) := by simp [AevalNormCondition, detLogEqZero]

theorem AevalNormCondition.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : AevalNormCondition b D m q) (hm : m' ≤ m) : AevalNormCondition b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem AevalNormCondition.intermediateFieldGt {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b D m q) :
    AevalNormCondition b D m (p - q) := by
  rw [AevalNormCondition, detLogIdentity]
  exact dvd_sub hp hq

theorem AevalNormCondition.polynomialNatAbs {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : AevalNormCondition b D m q) : AevalNormCondition b D m (C a * q) := by
  rw [AevalNormCondition, detLogIdentity_4]
  exact Dvd.dvd.mul_left hq _

theorem AevalNormCondition.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b E m' q) : AevalNormCondition b (D + E) (m + m') (p * q) := by
  rw [AevalNormCondition, locInProof_23 b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem onePoint_25 (b : OnePoint k) (m : ℕ) : AevalNormCondition b m m (natDegreeNeEval b ^ m) := by
  rw [AevalNormCondition, detLogIdentity_3 b (natDegreeLeOne_3 b), detLogEqX]

theorem vAddIff {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    AevalNormCondition b D m q ↔ m ≤ vAdd b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem aevalIff_9 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    AevalNormCondition b D m q ↔ q = 0 ∨ m ≤ vAdd b D q := by
  by_cases h0 : q = 0
  · simp [h0, placeAeval]
  · simp [h0, vAddIff h0 hq]

theorem vAddIdentity_2 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : vAdd b (D + E) (p * q) = vAdd b D p + vAdd b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem AevalNormCondition.existsCoeffHp {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b D m q)
    (hp' : ¬ AevalNormCondition b D (m + 1) p) : ∃ a : k, AevalNormCondition b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, epImpl⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [AevalNormCondition, epImpl, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [AevalNormCondition, detLogIdentity, detLogIdentity_4, epImpl, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem AevalNormCondition.dEqNatDegree {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : AevalNormCondition b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = natDegreeNeEval b ^ m * r := by
  rw [vAddIff h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [onePointEqOne]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem AevalNormCondition.locDvdOfDvdMulLeft {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : AevalNormCondition b' (m + e) m' (natDegreeNeEval b ^ m * r)) : AevalNormCondition b' e m' r := by
  rw [AevalNormCondition, locInProof_23 b' (natDegreeLeM_2 b m) hr, detLogIdentity_3 b' (natDegreeLeOne_3 b)] at h
  exact (isCoprimeDetLog hb).pow.dvd_of_dvd_mul_left h

def onePoint_17 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, natDegreeNeEval (b v) ^ m v

theorem valueNeZero_86 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : onePoint_17 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monicInProof_12 (b v)).ne_zero

theorem natDegreeLeSum_2 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (onePoint_17 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => natDegreeLeM_2 (b v) (m v))

theorem mulEqElimSplit (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    onePoint_17 (fun v => 2 * n v) N b = elimSplit n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [onePointEqOne]
  | coe c => simp [onePointEqSub]

theorem sumMembership_21 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hvImpl : v ∈ N) :
    AevalNormCondition (b v) (∑ w ∈ N, m w) (m v) (onePoint_17 m N b) := by
  classical
  rw [onePoint_17, ← Finset.mul_prod_erase N _ hvImpl, ← Finset.add_sum_erase N _ hvImpl]
  exact AevalNormCondition.mul (m' := 0) (natDegreeLeM_2 _ _) (natDegreeLeSum_2 m (N.erase v) b) (onePoint_25 _ _)
    (onePoint_18 _ _ _)

theorem dEqNatDegree_2 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, AevalNormCondition (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = onePoint_17 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [onePoint_17]⟩
  | insert v N hvImpl ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).dEqNatDegree h0 hq
    have hNeInProof : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      hvImpl (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).locDvdOfDvdMulLeft (hNeInProof w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert hvImpl, add_assoc], hr', ?_⟩
    rw [onePoint_17, onePoint_17, Finset.prod_insert hvImpl, mul_assoc]

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
