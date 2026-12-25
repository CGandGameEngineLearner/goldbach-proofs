module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory

section SubmoduleUnivCondition
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem mulEqA_6 {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem mulIdentity_804 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → matrixIdentityOnePoint a N f g = 2 * G ∨ matrixIdentityOnePoint a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sumIdentity_46 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := mulBoundInProof_33 (Set.injOn_id _) hG h h' hd hfg
  rw [mulEqA_6 ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem valueNonneg_152 (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) : 0 ≤ matrixIdentityOnePoint a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := isMaxOrderIndexSetBound a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem isMaxOrderIndexSet (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < matrixIdentityOnePoint a N f g) : IsMaxOrderIndexSet a N f g := by
  obtain ⟨G, hG⟩ := mulIdentity_804 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem mulIdentityInlLe (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (h' : IsCoprime f' g') :
    onePoint_4 f g = onePoint_4 f' g' ∨ matrixIdentityOnePoint a N f' g' ≤ -matrixIdentityOnePoint a N f g := by
  obtain ⟨G, hG⟩ := mulIdentity_804 ha N
  have h0 := valueNonneg_152 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < matrixIdentityOnePoint a N f' g'
  · exact Or.inl (mulCommIsUnitIffEq h.1 h' (mulIdentity_183 ha h.1 h' (by omega) hp))
  · right
    omega

theorem resolveRightEq (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (h' : IsCoprime f' g')
    (hp : 0 < matrixIdentityOnePoint a N f' g') : onePoint_4 f g = onePoint_4 f' g' := by
  have h0 := valueNonneg_152 ha h
  exact (mulIdentityInlLe ha h h').resolve_right (by omega)

def sSupIsCoprime (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ matrixIdentityOnePoint a N f g = x}

theorem isGreatestCsSupEqEq (h : IsMaxOrderIndexSet a N f g) : sSupIsCoprime a N = matrixIdentityOnePoint a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem haAbsLe {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |sSupIsCoprime a N - sSupIsCoprime a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := isMaxOrderIndexSetBound a ha N
  obtain ⟨f', g', h', -⟩ := isMaxOrderIndexSetBound a' ha' N
  have h1 := abs_le.1 (subSubSubCancelRightSumSubDistrib a a' N f g)
  have h2 := abs_le.1 (subSubSubCancelRightSumSubDistrib a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [isGreatestCsSupEqEq h, isGreatestCsSupEqEq h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sumBound_36 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    matrixIdentityOnePoint a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold stepBoundInProof_2
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold matrixIdentityOnePoint stepBoundOnePoint
  omega
end SubmoduleUnivCondition

section Expand
variable {k : Type} [Field k]

theorem expandEqMul_2 (q : ℕ) (f g : k[X]) : maxNatDegree (expand k q f) (expand k q g) = q * maxNatDegree f g := by
  simp only [maxNatDegree, natDegree_expand, mul_comm _ q, mul_max]

theorem expandIdentity_4 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimVAdd l (expand k q f) (expand k q g) = expand k q (elimVAdd l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [elimVAdd]

theorem rootMultiplicityIdentity_2 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem vAddIdentity_22 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    vAdd b (p * D) (expand _ p q) = p * vAdd b D q := by
  induction b using OnePoint.rec with
  | infty => simp [vAdd, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, rootMultiplicityIdentity_2 v q (Fact.out : p.Prime).ne_zero]

theorem stepBoundIdentity_4 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    stepBoundInProof_2 (p * a) b l (expand _ p f) (expand _ p g) = p * stepBoundInProof_2 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold stepBoundInProof_2
  rw [expandIdentity_4, expandEqMul_2, vAddIdentity_22]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem expandEqMul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    matrixIdentityOnePoint (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * matrixIdentityOnePoint a N f g := by
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, stepBoundIdentity_4, expandEqMul_2, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem expandIdentity_2 (f g : (ZMod p)[X]) : onePoint_4 (expand _ p f) (expand _ p g) = onePoint_4 f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePoint_4, expandEqMul_2, coeff_expand_mul' hp]
  | coe v => simp [onePoint_4, expand_eval, ZMod.pow_card]

theorem expandGt {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : NatDegreeElimVAddCondition n N b l D x y) :
    NatDegreeElimVAddCondition (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v hvImpl => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [expandIdentity_4, vAddIdentity_22]
    rcases h v hvImpl with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem mulEqExpand {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    elimSplit (fun v => p * n v) N b = expand _ p (elimSplit n N b) := by
  rw [ZMod.expand_card, elimSplit, elimSplit, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem isMaxOrderIndexSetGtExpand {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsMaxOrderIndexSet a N f g) : IsMaxOrderIndexSet (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (valueNonneg_152 ha h).lt_or_eq with h0 | h0
  · refine isMaxOrderIndexSet (fun v => (ha v).mul_left p) hfg ?_
    rw [expandEqMul]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [expandEqMul, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sumIdentity_46 (fun v => a v / 2) N id id (Set.injOn_id _)
  have hG0Impl : G = 0 := by
    have key := mulBoundInProof_33 (Set.injOn_id _) hG hs hs' hd h.1
    rw [mulEqA_6 ha] at key
    unfold matrixIdentityOnePoint at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst hG0Impl
  have he := expandGt hs
  have heImpl := expandGt hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he heImpl
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      elimSplit (fun v => p * (a v / 2)) N id := by
    rw [mulEqExpand, ← hd, map_sub, map_mul, map_mul]
  have key := mulBoundInProof_33 (G := 0) (Set.injOn_id _) (Nat.zero_le _) he heImpl hd' h'
  have ha2Impl : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [ha2Impl] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory
