module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {k : Type} [Field k]

@[simp] theorem elimVAddEqF (f g : k[X]) : elimVAdd OnePoint.infty f g = f := rfl
@[simp] theorem elimVAddEqMul (v : k) (f g : k[X]) : elimVAdd (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem vAddEqNatDegree (D : ℕ) (q : k[X]) : vAdd OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem vAddEqMultiplicity (v : k) (D : ℕ) (q : k[X]) : vAdd (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegreeBound_3 (f g : k[X]) : f.natDegree ≤ maxNatDegree f g := le_max_left _ _
theorem natDegreeBound_2 (f g : k[X]) : g.natDegree ≤ maxNatDegree f g := le_max_right _ _

theorem natDegreeBound_5 (l : OnePoint k) (f g : k[X]) : (elimVAdd l f g).natDegree ≤ maxNatDegree f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegreeBound_3 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natDegreeBound_2 f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegreeBound_3 f g)

theorem vAddLeD {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, vAdd v D q ≤ ∑ v ∈ insert OnePoint.infty S, vAdd v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ hvImpl => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero hvImpl)
  have h₂ : ∑ v ∈ S, vAdd v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, vAddEqNatDegree] at h₁
  have := card_roots' q
  omega

theorem vAddLeD_2 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : vAdd v D q ≤ D := by
  simpa using vAddLeD hq hD {v}

theorem rootMultiplicityIdentity {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem vAddIdentity_3 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    vAdd v (n * D) (q ^ n) = n * vAdd v D q := by
  induction v using OnePoint.rec with
  | infty => rw [vAddEqNatDegree, vAddEqNatDegree, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMultiplicityIdentity hq v n

theorem powEqMul_12 (f g : k[X]) (n : ℕ) : maxNatDegree (f ^ n) (g ^ n) = n * maxNatDegree f g := by
  rw [maxNatDegree, maxNatDegree, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem valueEqZero_142 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : elimVAdd l f g = 0) :
    maxNatDegree f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [maxNatDegree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [maxNatDegree]
    omega

theorem lIdentity_5 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : elimVAdd l f g = 0)
    (hl' : elimVAdd l' f g = 0) : l = l' := by
  have hNeInProof : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ hNeInProof
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ hNeInProof
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => hNeInProof ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem stepBoundEqMin (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : elimVAdd l f g ≠ 0) :
    stepBoundInProof_2 a b l f g = min (a : ℤ) (2 * vAdd b (maxNatDegree f g) (elimVAdd l f g) - a) := ite_eq_right hl

theorem stepBoundLeA (a : ℕ) (b l : OnePoint k) (f g : k[X]) : stepBoundInProof_2 a b l f g ≤ a := by
  unfold stepBoundInProof_2
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem cardBound_52 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : maxNatDegree f g = 0) : matrixIdentityOnePoint (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, stepBoundInProof_2 a v v f g ≤ (if elimVAdd v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with hvImpl
    · linarith [stepBoundLeA a v v f g]
    · have := vAddLeD_2 hvImpl (natDegreeBound_5 v f g) v
      rw [stepBoundEqMin a v v hvImpl]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => elimVAdd v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v hvImpl w hw =>
      lIdentity_5 h (Finset.mem_filter.1 hvImpl).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hcardImpl : ((N.filter fun v => elimVAdd v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, id, hD]
  nlinarith

theorem minIdentity_2 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    matrixIdentityOnePoint (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * vAdd v (maxNatDegree f g) (elimVAdd v f g) - a) - 2 * maxNatDegree f g := by
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => stepBoundEqMin a v v fun e => hD (valueEqZero_142 h e)

theorem vAddBound {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) (v : OnePoint k) :
    vAdd v (maxNatDegree f g) (elimVAdd v f g) ≤ maxNatDegree f g :=
  vAddLeD_2 (fun e => hD (valueEqZero_142 h e)) (natDegreeBound_5 v f g) v

theorem cardBound_92 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    matrixIdentityOnePoint (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * maxNatDegree f g - a) - 2 * maxNatDegree f g := by
  rw [minIdentity_2 a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := vAddBound h hD v
  omega

theorem valueNonpos_7 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 := by
  by_cases hD : maxNatDegree f g = 0
  · simpa [h2] using cardBound_52 a N h hD
  · have := cardBound_92 a N h hD
    rw [h2] at this
    omega

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
