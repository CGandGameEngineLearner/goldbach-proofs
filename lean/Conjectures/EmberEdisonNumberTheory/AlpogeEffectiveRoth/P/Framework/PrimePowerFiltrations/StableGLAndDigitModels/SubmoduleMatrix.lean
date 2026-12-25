module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open RadialMetricAction ResidueGeometry BinaryForms

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

omit [IsCompleteCAT0 X] in
theorem uEqW {u w : X} (h : radius u ^ 2 ≤ radius w ^ 2) (h' : radius w ^ 2 ≤ conePairing u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [integrableOnEqIoi u w]) (sq_nonneg _)))

theorem xEqY_26 {x y : X} {r : ℝ} (hx : radius x ^ 2 ≤ r) (hy : radius y ^ 2 ≤ r) (h : r ≤ radius (IsCompleteCAT0.mid x y) ^ 2) :
    x = y := by
  have cn := IsCompleteCAT0.distBound_20 x y 0
  simp only [dist_comm (0 : X)] at cn
  change radius _ ^ 2 ≤ (radius x ^ 2 + radius y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem midLeR {x y : X} {r : ℝ} (hx : radius x ^ 2 ≤ r) (hy : radius y ^ 2 ≤ r) :
    radius (IsCompleteCAT0.mid x y) ^ 2 ≤ r := by
  have cn := IsCompleteCAT0.distBound_20 x y 0
  simp only [dist_comm (0 : X)] at cn
  change radius _ ^ 2 ≤ (radius x ^ 2 + radius y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem rLeMatrix_3 {z x y : X} {r : ℝ} (hx : r ≤ conePairing z x) (hy : r ≤ conePairing z y) : r ≤ conePairing z (IsCompleteCAT0.mid x y) := by
  rw [midIdentity, matrixIdentity_2]
  push_cast
  linarith [matrixBound z x y]

theorem powLeMatrix_6 {t u y : X} {δ : ℝ} (h : radius t ^ 2 ≤ conePairing t u) (isOpenMemTarget : dist t y ≤ δ) :
    radius y ^ 2 - 3 * radius u * δ - δ ^ 2 ≤ conePairing u y := by
  have t0 := valueNonneg t
  have u0 := valueNonneg u
  have δ0 : 0 ≤ δ := dist_nonneg.trans isOpenMemTarget
  have short : radius t ≤ radius u := by
    have := h.trans ((le_abs_self _).trans (matrixLeMul t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have triImpl : radius y ≤ radius t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl isOpenMemTarget)
  have sq := pow_le_pow_left₀ (valueNonneg y) triImpl 2
  have evalBoundInProof := (matrixLeDist u t y).trans (mul_le_mul_of_nonneg_left isOpenMemTarget u0)
  rw [matrixIdentity u t] at evalBoundInProof
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [IsCompleteCAT0 X] in
theorem powLeMatrix_9 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * radius w' ^ 2 ≤ conePairing u w') :
    radius w ^ 2 ≤ conePairing u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' isOpenMemTarget le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) isOpenMemTarget zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuousGtMatrix.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem updateInsertSubsetIffLe {z : OnePoint K → M.F} (topInProof : L2Filtration.IsOpposite (z a) (z c)) (s : OnePoint K) :
    radius (frobeniusLimit p {a, b, c} z s) ≤ radius (z b) := by
  have zero : frobeniusLimit p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [offRangeConditionEq p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), injInjectiveEq p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, topInProof]
    intro v hvImpl hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using hvImpl
    exact Function.update_self ..
  have evalBoundInProof := distBound_8 p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at evalBoundInProof
  exact evalBoundInProof

theorem cardBound_34 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : L2Filtration.IsOpposite V V') (topInProof : L2Filtration.IsOpposite (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), L2Filtration.PairingsCancelOnSteps V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : radius (submoduleInProof_34 p {a, b, c} z') ≤ radius (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : frobeniusLimit p {a, b, c} z' a = frobeniusLimit p {a, b, c} z a ⊞₂ V := by
    have := sumIdentity_6 p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;> simp [*]
  have up := hV.matrixNonpos (frobeniusLimit p {a, b, c} z a)
  have pos := matrixBound_6 p {a, b, c} z a V'
  have isNonarchimedeanFactorial := (hV.sEqStep _).1 (hk a (by simp))
  have cardFactorial := (hV.sEqStep _).1 (hk b (by simp))
  have toSubringInProof := (hV.sEqStep _).1 (hk c (by simp))
  have topIdentity := topInProof.matrixNonpos V
  have short := pow_le_pow_left₀ (valueNonneg _) (updateInsertSubsetIffLe p hab hac hbc topInProof a) 2
  rw [sum] at pos
  rw [matrixIdentity V, matrixIdentity V] at topIdentity
  refine (sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 ?_
  rw [submoduleIdentity_7 p _ _ a, keep, powEqMatrix, powEqMatrix, matrixIdentity V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem powLeMatrix_7 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ conePairing (r v) (frobeniusLimit p N z s)) : radius (submoduleInProof_34 p N z) ^ 2 ≤ conePairing (submoduleInProof_34 p N z) (submoduleInProof_34 p N z') := by
  have H := submoduleInProof_52 p N z
  refine H.eq.ge.trans (le_trans ?_ ((submoduleInProof_52 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v hvImpl => ?_) _
  have sumMemSubmodule_2 : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (r v)) (submoduleInProof_34 p N z) :=
    ge_of_tendsto' (submonoidEnd.tendstoGtMatrix _ _) fun s => by rw [submonoidEnd.zIdentity_3, submoduleIdentity_2]; exact pos v hvImpl s
  rw [e v hvImpl]
  linarith [submonoidEnd.addBound_8 (submoduleInProof_34 p N z) v (z v) (r v)]
end MvPolynomialPolynomialConstBallData

section CoprimeCardCondition
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem subfieldDistinct : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem subfieldEqA : onePointZMod_8 a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := ite_eq_left rfl
theorem subfieldEqB : onePointZMod_8 a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  rw [onePointZMod_8, ite_eq_right subfieldDistinct.symm, ite_eq_left rfl]
theorem onePointEqC : onePointZMod_8 a b c OnePoint.infty = c := by
  rw [onePointZMod_8, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem unfoldOnePoint {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (PrimeFieldClosure p)) : P (onePointZMod_8 a b c v) := by
  unfold onePointZMod_8
  split_ifs <;> assumption
theorem unfoldEqInProof_2 (a' b' c' : M.F) (v : OnePoint (PrimeFieldClosure p)) :
    onePointZMod_8 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = onePointZMod_8 a b c v ⊞₂ onePointZMod_8 a' b' c' v := by
  unfold onePointZMod_8
  split_ifs <;> rfl

variable {V V' : M.F} (hV : L2Filtration.IsOpposite V V') (isNonarchimedeanFactorial : L2Filtration.PairingsCancelOnSteps V V' a) (cardFactorial : L2Filtration.PairingsCancelOnSteps V V' b) (toSubringInProof : L2Filtration.PairingsCancelOnSteps V V' c)
include hV isNonarchimedeanFactorial cardFactorial toSubringInProof
theorem cardBoundSubfieldDistinctLe (topInProof : L2Filtration.IsOpposite a c) : radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 a b (c ⊞₂ V))) ≤ radius (V ⊞₂ b) := by
  classical
  have := cardBound_34 p subfieldDistinct (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := onePointZMod_8 a b c)
    (z' := onePointZMod_8 a b (c ⊞₂ V)) hV (by rwa [subfieldEqA, onePointEqC]) (fun v _ => unfoldOnePoint isNonarchimedeanFactorial cardFactorial toSubringInProof v)
    (by rw [subfieldEqA, subfieldEqA]) (by rw [subfieldEqB, subfieldEqB]) (by rw [onePointEqC, onePointEqC])
  rw [subfieldEqB] at this
  convert this
  ext v
  simp [onePointZMod_3]
theorem cardBoundSubfieldDistinctLe_2 (topInProof : L2Filtration.IsOpposite b c) : radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 a b (c ⊞₂ V))) ≤ radius (V ⊞₂ a) := by
  classical
  have := cardBound_34 p subfieldDistinct.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := onePointZMod_8 a b c)
    (z' := onePointZMod_8 a b (c ⊞₂ V)) hV (by rwa [subfieldEqB, onePointEqC]) (fun v _ => unfoldOnePoint isNonarchimedeanFactorial cardFactorial toSubringInProof v)
    (by rw [subfieldEqB, subfieldEqB]) (by rw [subfieldEqA, subfieldEqA]) (by rw [onePointEqC, onePointEqC])
  rw [subfieldEqA] at this
  convert this
  ext v
  simp [onePointZMod_3, or_left_comm]
end CoprimeCardCondition

theorem submoduleMatrix_32 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} {Z : MixedSampleSpace → Γ} {N : Finset (OnePoint (PrimeFieldClosure p))}
    {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, IsFixedByStabilizer Z (z v)) (s) : IsFixedByStabilizer Z (frobeniusLimit p N z s) := fun g hg =>
  (appRangeCondition p _ _ _ (W.act.hom g) (W.rank_act g Unit)).symm.trans (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => hz v hvImpl g hg)

end ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
