module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.InftyOnePoint

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def intermediateFieldGt (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  natDegreeIdentity D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem natDegreeLeD_10 (D : ℕ) (q : k[X]) : (intermediateFieldGt γ D q).natDegree ≤ D :=
  natDegreeBound_4 D q natDegree_linear_le natDegree_linear_le

theorem algebraMapIdentity_282 (D : ℕ) (q : k[X]) (x y : A) : natDegreeIdentity D (intermediateFieldGt γ D q) x y =
    natDegreeIdentity D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [intermediateFieldGt, rangeIdentitySumCongrEq D q natDegree_linear_le natDegree_linear_le, addEqAlgebraMap, addEqAlgebraMap]

theorem mulIdentity_514 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : intermediateFieldGt γ' D (intermediateFieldGt γ D q) = intermediateFieldGt (γ * γ') D q := by
  rw [intermediateFieldGt, algebraMapIdentity_282, intermediateFieldGt]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem qIdentity_18 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt 1 D q = q := by
  simpa [intermediateFieldGt] using qIdentity_4 hq

theorem subMemNonunits {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt γ⁻¹ D (intermediateFieldGt γ D q) = q := by
  rw [mulIdentity_514, mul_inv_cancel, qIdentity_18 hq]

theorem valueEqZero_440 (D : ℕ) : intermediateFieldGt γ D 0 = 0 := by
  simp [intermediateFieldGt, natDegreeIdentity]

theorem iffNatDegreeLinearLe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← subMemNonunits γ hq, h, valueEqZero_440], fun h => h ▸ valueEqZero_440 γ D⟩

theorem addEqMul_28 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    intermediateFieldGt γ (D + E) (p * q) = intermediateFieldGt γ D p * intermediateFieldGt γ E q := mulIdentity_68 hp hq _ _

theorem powIdentity_207 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : intermediateFieldGt γ n (L ^ n) = intermediateFieldGt γ 1 L ^ n := keyMvPolynomial_2 hL n _ _

theorem subIdentity_78 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimVAdd l (intermediateFieldGt γ D f) (intermediateFieldGt γ D g) = intermediateFieldGt γ D (elimVAdd l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [elimVAdd, OnePoint.elim_some, intermediateFieldGt, subIdentity_80, mulEqAlgebraMap, algebraMap_eq]

theorem addDistinct_6 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem natDegreeLinearLeNe (s : OnePoint k) : pxImpl s ≠ 0 ∨ pyImpl s ≠ 0 := by
  cases s <;> simp [pxImpl, pyImpl]

variable [DecidableEq k]

theorem matrixIdentityIdentity_21 (s : OnePoint k) :
    γ • s = matrixIdentity_3 (γ 1 0 * pxImpl s + γ 1 1 * pyImpl s) (γ 0 0 * pxImpl s + γ 0 1 * pyImpl s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [matrixIdentity_3, pxImpl, pyImpl]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [matrixIdentity_3, pxImpl, pyImpl]

theorem matrixIdentityIdentity_24 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • matrixIdentity_3 x y = matrixIdentity_3 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := cNeMatrixIdentity h
  rw [matrixIdentityIdentity_21, ← aevalAevalIdentity_2 hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem cNePow_4 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (intermediateFieldGt γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := cNeMatrixIdentity (addDistinct_6 γ (natDegreeLinearLeNe s)).symm
  rw [← matrixIdentityIdentity_21] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, algebraMapIdentity_282, val, ← mulEqPow_13, ← hx, ← hy]
  rfl

theorem cNeMul_3 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ intermediateFieldGt γ 1 (natDegreeNeEval (γ • b)) = C c * natDegreeNeEval b := by
  obtain ⟨c, -, hc⟩ := cNePow_4 γ b
  obtain ⟨e, he⟩ := lEqMul (natDegreeLeD_10 γ 1 (natDegreeNeEval (γ • b))) (by rw [hc, valueEqZero_292, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, iffNatDegreeLinearLe γ (natDegreeLeOne _)] at he
  exact valueNeZero_37 _ he

theorem vAddBound_6 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    vAdd (γ • b) D q ≤ vAdd b D (intermediateFieldGt γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (vAddIffNatDegree hq h₀).mp (le_refl (vAdd (γ • b) D q))
  obtain ⟨c, -, hc⟩ := cNeMul_3 γ b
  generalize vAdd (γ • b) D q = m at hD hqr
  rw [vAddIffNatDegree (natDegreeLeD_10 γ D q) ((iffNatDegreeLinearLe γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * intermediateFieldGt γ E r, hD, (natDegree_C_mul_le _ _).trans (natDegreeLeD_10 γ E r), ?_⟩
  rw [hqr, hD, addEqMul_28 γ (natDegreeLeN_4 (natDegreeLeOne _) m) hr, powIdentity_207 γ (natDegreeLeOne _), hc,
    C_pow]
  ring

theorem vAddIdentity_27 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    vAdd b D (intermediateFieldGt γ D q) = vAdd (γ • b) D q := by
  refine le_antisymm ?_ (vAddBound_6 γ b hq h₀)
  have h := vAddBound_6 γ⁻¹ (γ • b) (natDegreeLeD_10 γ D q) ((iffNatDegreeLinearLe γ hq).not.mpr h₀)
  rwa [inv_smul_smul, subMemNonunits γ hq] at h

theorem impMulNeZeroNe {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegree f g) (intermediateFieldGt γ (maxNatDegree f g) f) s ≠ 0 ∨ val (maxNatDegree f g) (intermediateFieldGt γ (maxNatDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hvalImpl⟩ := cNePow_4 γ s
  rw [hvalImpl, hvalImpl]
  exact (inftyPushNe h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem dIdentityEq {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegree (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) = maxNatDegree f g :=
  dIdentity_4 (natDegreeLeD_10 _ _ _) (natDegreeLeD_10 _ _ _) (impMulNeZeroNe γ h _)

theorem isCoprimeInProof_2 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, hlinImpl⟩ := cNeMul_3 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hlinImpl
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := maxNatDegree u v + maxNatDegree f g
  have normIdentity_2 : intermediateFieldGt γ (maxNatDegree u v) u * intermediateFieldGt γ (maxNatDegree f g) f + intermediateFieldGt γ (maxNatDegree u v) v * intermediateFieldGt γ (maxNatDegree f g) g =
      (C c * natDegreeNeEval s) ^ n := by
    rw [← addEqMul_28 γ (natDegreeBound_3 u v) (natDegreeBound_3 f g),
      ← addEqMul_28 γ (natDegreeBound_2 u v) (natDegreeBound_2 f g), ← hlinImpl,
      ← powIdentity_207 γ (natDegreeLeOne _), intermediateFieldGt, intermediateFieldGt, ← formEqSym, huv]
    simp [intermediateFieldGt, natDegreeNeEval, n]
  have isRelPrimeBind : ∀ q : k[X], val (maxNatDegree f g) (intermediateFieldGt γ (maxNatDegree f g) q) s ≠ 0 →
      IsCoprime ((C c * natDegreeNeEval s) ^ n) (intermediateFieldGt γ (maxNatDegree f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (isCoprimeInProof_4 (natDegreeLeD_10 _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * natDegreeNeEval s) ^ n := normIdentity_2 ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases impMulNeZeroNe γ h s with hs | hs
  · exact (isRelPrimeBind f hs).isUnit_of_dvd' hz hf
  · exact (isRelPrimeBind g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem natDegreeBound_5 (l : OnePoint k) (f g : k[X]) : (elimVAdd l f g).natDegree ≤ maxNatDegree f g := by
  cases l with
  | infty => exact natDegreeBound_3 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegreeBound_2 f g) ((natDegree_C_mul_le _ _).trans (natDegreeBound_3 f g)))

theorem stepBoundIdentity_3 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    stepBoundInProof_2 a b l (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) = stepBoundInProof_2 a (γ • b) l f g := by
  rw [stepBoundInProof_2, stepBoundInProof_2, dIdentityEq γ h, subIdentity_78]
  by_cases h₀ : elimVAdd l f g = 0
  · simp [valueEqZero_440, h₀]
  · simp [iffNatDegreeLinearLe γ (natDegreeBound_5 l f g), h₀, vAddIdentity_27 γ b (natDegreeBound_5 l f g) h₀]

theorem powNeZeroEq {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    onePoint_4 (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) s = onePoint_4 f g (γ • s) := by
  obtain ⟨c, hc, hvalImpl⟩ := cNePow_4 γ s
  rw [matrixIdentityIdentity_3, matrixIdentityIdentity_3, dIdentityEq γ h, hvalImpl, hvalImpl, aevalAevalIdentity_2 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem aevalAevalEqAlgebraMap (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, formEqSym, mulEqAlgebraMap, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem natDegreeBound_14 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ maxNatDegree f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natDegreeBound_2 f g))
    ((natDegree_C_mul_le _ _).trans (natDegreeBound_3 f g))

omit [DecidableEq k] in
theorem addIdentity_241 {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = maxNatDegree f g := by
  refine dIdentity_4 (natDegreeBound_14 _ _ f g) (natDegreeBound_14 _ _ f g) ?_
  rw [aevalAevalEqAlgebraMap, aevalAevalEqAlgebraMap]
  exact (addDistinct_6 γ (inftyPushNe h _).symm).symm

omit [DecidableEq k] in
theorem isCoprimeInProof_3 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have heImpl : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * heImpl⟩

theorem cNeAdd (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    elimVAdd (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * elimVAdd l f g := by
  obtain ⟨c, hc, hlinImpl⟩ := cNeMul_3 γ l
  refine ⟨c, hc, ?_⟩
  have h := algebraMapIdentity_282 γ 1 (natDegreeNeEval (γ • l)) g f
  rw [hlinImpl, mulEqAlgebraMap, algebraMap_eq] at h
  rw [elimVAddIdentity_2, elimVAddIdentity_2, h]

theorem stepBoundIdentity (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    stepBoundInProof_2 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = stepBoundInProof_2 a b l f g := by
  obtain ⟨c, hc, hl⟩ := cNeAdd γ l f g
  by_cases h₀ : elimVAdd l f g = 0 <;> simp [stepBoundInProof_2, addIdentity_241 γ h, hl, vAddIdentity_12 b _ hc, hc, h₀]

theorem addIdentity_192 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    onePoint_4 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • onePoint_4 f g s := by
  rw [matrixIdentityIdentity_3, matrixIdentityIdentity_3, addIdentity_241 γ h, aevalAevalEqAlgebraMap, aevalAevalEqAlgebraMap, matrixIdentityIdentity_24 γ (inftyPushNe h s)]

end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
