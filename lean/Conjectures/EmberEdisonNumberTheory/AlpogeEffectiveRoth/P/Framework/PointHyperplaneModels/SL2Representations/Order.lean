module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointInfty

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

structure mvPowerSeries_2 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  derivationRatFunc_2 : x.natDegree ≤ D
  valueEqZero_14 : y.natDegree ≤ D
  valuationBound_4 : ∀ v ∈ N, AevalNormCondition (b v) D (m v) (elimVAdd (l v) x y)

def elimInProof_115 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem mulIdentity_346 (l : OnePoint k) (c x y : k[X]) : elimVAdd l (c * x) (c * y) = c * elimVAdd l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem subIdentity_78 (l : OnePoint k) (x y x' y' : k[X]) :
    elimVAdd l (x - x') (y - y') = elimVAdd l x y - elimVAdd l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem natDegreeLeD_5 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimVAdd l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem elimLeD (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimInProof_115 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem intermediateFieldIdentity_4 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = elimInProof_115 l x y * elimVAdd l x' y' - elimVAdd l x y * elimInProof_115 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem mulIff_14 {n : ι → ℕ} : NatDegreeElimVAddCondition n N b l D x y ↔ mvPowerSeries_2 (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v hvImpl => (aevalIff_9 (natDegreeLeD_5 _ h.1 h.2.1)).2 (h.2.2 v hvImpl)⟩,
    fun h => ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun v hvImpl => (aevalIff_9 (natDegreeLeD_5 _ h.derivationRatFunc_2 h.valueEqZero_14)).1 (h.valuationBound_4 v hvImpl)⟩⟩

theorem mvPowerSeries_2.matrixIdentity_10 (h : mvPowerSeries_2 m N b l D x y) (v : ι) : (elimVAdd (l v) x y).natDegree ≤ D := natDegreeLeD_5 _ h.derivationRatFunc_2 h.valueEqZero_14

theorem mvPowerSeries_2.mul {m' : ι → ℕ} (h : mvPowerSeries_2 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, AevalNormCondition (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    mvPowerSeries_2 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.derivationRatFunc_2), natDegree_mul_le.trans (add_le_add hc h.valueEqZero_14), fun v hvImpl => by
    rw [mulIdentity_346]
    exact (AevalNormCondition.mul hc (h.matrixIdentity_10 v) (he v hvImpl) (h.valuationBound_4 v hvImpl)).mono (hm v hvImpl)⟩

theorem mvPowerSeries_2.polynomialNatAbs (h : mvPowerSeries_2 m N b l D x y) (a : k) : mvPowerSeries_2 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.derivationRatFunc_2, (natDegree_C_mul_le _ _).trans h.valueEqZero_14, fun v hvImpl => by
    rw [mulIdentity_346]
    exact (h.valuationBound_4 v hvImpl).polynomialNatAbs a⟩

theorem mvPowerSeries_2.intermediateFieldGt (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D x' y') : mvPowerSeries_2 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.derivationRatFunc_2 h'.derivationRatFunc_2), (natDegree_sub_le _ _).trans (max_le h.valueEqZero_14 h'.valueEqZero_14),
    fun v hvImpl => by
      rw [subIdentity_78]
      exact (h.valuationBound_4 v hvImpl).intermediateFieldGt (h'.valuationBound_4 v hvImpl)⟩

theorem mvPowerSeries_2.addEqNatDegree (hb : Set.InjOn b N) (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = onePoint_17 m N b * r := by
  refine dEqNatDegree_2 m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.derivationRatFunc_2 h'.valueEqZero_14)) (natDegree_mul_le.trans (add_le_add h.valueEqZero_14 h'.derivationRatFunc_2))))
    fun v hvImpl => ?_
  rw [intermediateFieldIdentity_4 (l v)]
  refine AevalNormCondition.intermediateFieldGt ?_ ?_
  · simpa using AevalNormCondition.mul (elimLeD (l v) h.derivationRatFunc_2 h.valueEqZero_14) (h'.matrixIdentity_10 v) (onePoint_18 _ _ _) (h'.valuationBound_4 v hvImpl)
  · exact AevalNormCondition.mul (m' := 0) (h.matrixIdentity_10 v) (elimLeD (l v) h'.derivationRatFunc_2 h'.valueEqZero_14) (h.valuationBound_4 v hvImpl) (onePoint_18 _ _ _)

theorem mvPowerSeries_2.infinitePlaceLeLogHeight (hb : Set.InjOn b N) (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.addEqNatDegree hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem mvPowerSeries_2.totalDegreeInProof (h : mvPowerSeries_2 m N b l D x y) (hvImpl : AevalNormCondition (b v) D (m v + 1) (elimVAdd (l v) x y)) :
    mvPowerSeries_2 (m + Pi.single v 1) N b l D x y :=
  ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using hvImpl
    · simpa [e] using h.valuationBound_4 w hw⟩

theorem mvPowerSeries_2.coeffEqConstantCoeff_4 (h : mvPowerSeries_2 m N b l D x y) (v : ι) :
    mvPowerSeries_2 (m + Pi.single v 1) N b l (1 + D) (natDegreeNeEval (b v) * x) (natDegreeNeEval (b v) * y) := by
  refine h.mul (natDegreeLeOne_3 (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using onePoint_25 (b w) 1
  · simpa [e] using onePoint_18 _ _ _

theorem mvPowerSeries_2.polynomialIdentity_2 (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hvImpl : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ mvPowerSeries_2 (m + Pi.single v 1) N b l E z w ∧
      mvPowerSeries_2 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : natDegreeNeEval (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (monicInProof_12 _).ne_zero hd
  by_cases hx : AevalNormCondition (b v) D (m v + 1) (elimVAdd (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.totalDegreeInProof hx, h'.coeffEqConstantCoeff_4 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : mvPowerSeries_2 m N b l (e + D) (elimOnePoint (b v) e * x) (elimOnePoint (b v) e * y) :=
      h.mul (natDegreeLeE _ _) (e := 0) (fun w _ => onePoint_18 _ _ _) fun w _ => by simp
    have hu' : ¬ AevalNormCondition (b v) (e + D) (m v + 1) (elimVAdd (l v) (elimOnePoint (b v) e * x) (elimOnePoint (b v) e * y)) := by
      rwa [mulIdentity_346, AevalNormCondition, locInProof_23 _ (natDegreeLeE _ _) (h.matrixIdentity_10 v), detLogEqOne, one_mul]
    obtain ⟨a, ha⟩ := (hu.valuationBound_4 v hvImpl).existsCoeffHp (h'.valuationBound_4 v hvImpl) hu'
    rw [← mulIdentity_346, ← subIdentity_78] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.coeffEqConstantCoeff_4 v, (h'.intermediateFieldGt (hu.polynomialNatAbs a)).totalDegreeInProof ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem mvPowerSeries_2.order (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ mvPowerSeries_2 m N b l E z w ∧ mvPowerSeries_2 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem algebraMapEqMatrixDependent (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ mvPowerSeries_2 m N b l D x y ∧ mvPowerSeries_2 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v hvImpl => ?_⟩, ⟨by simp, by simp, fun v hvImpl => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v hvImpl]
      exact onePoint_18 _ _ _
  | succ s ih =>
    obtain ⟨v, hvImpl, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', hvImpl] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', valuationLtOne⟩ := h.polynomialIdentity_2 h' hD hd hvImpl
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' valuationLtOne
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem submoduleEqLinearMap (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ mvPowerSeries_2 m N b l D x y ∧ mvPowerSeries_2 m N b l D' x' y' ∧
      x * y' - y * x' = onePoint_17 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := algebraMapEqMatrixDependent m N b l
  obtain ⟨e, r, he, hr, hdetImpl⟩ := h.addEqNatDegree hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [hdetImpl, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.polynomialNatAbs _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = onePoint_17 m N b * C (c * c⁻¹) := by rw [hdetImpl, C_mul]; ring
    _ = onePoint_17 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
