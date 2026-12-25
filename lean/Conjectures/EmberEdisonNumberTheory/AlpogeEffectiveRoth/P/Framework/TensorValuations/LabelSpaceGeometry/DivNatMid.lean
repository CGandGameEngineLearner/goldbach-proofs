module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory

noncomputable def mvPolynomialEqAeval (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem divNatLe (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |mvPolynomialEqAeval i x y j| ≤ 2 := by
  simp only [mvPolynomialEqAeval]
  split_ifs <;> assumption

theorem finCasesInProof_2 (i : Fin 2) (x x' y : ℝ) :
    |mvPolynomialEqAeval i x y 0 - mvPolynomialEqAeval i x' y 0| + |mvPolynomialEqAeval i x y 1 - mvPolynomialEqAeval i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [mvPolynomialEqAeval]

theorem distEqPow (i : Fin 2) (x y x' y' : ℝ) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [mvPolynomialEqAeval, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem subLeDist_33 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') := by
  rw [distEqPow]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem distLeAdd_17 (i : Fin 2) (x y x' y' : ℝ) : dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + |y - y'| := by
  rw [distEqPow, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem distLePow_57 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [distEqPow, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def divNatInProof (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem divLeOfLeMulZeroLeTwoLe {n : ℕ} (hn : n ≤ g) : |divNatInProof g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [divNatInProof, abs_le]
  constructor <;> linarith

theorem midBound_2 (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem midIdentity_4 (g n : ℕ) : mid g n - divNatInProof g n = 1 / g := by
  rw [mid, divNatInProof]; ring

theorem midIdentity_5 (g n : ℕ) : mid g n - divNatInProof g (n + 1) = -(1 / g) := by
  rw [mid, divNatInProof]; push_cast; ring

theorem mulEqSub_9 (hh : 0 < h) (a : ℕ) : divNatInProof (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [divNatInProof]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem midMemIcc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def toExtInProof_2 (i : Fin 2) (x r : Fin g) : LamDenseIsDenseLamData g := fun j => if j = i then x else r

@[simp] theorem toExtEqX (i : Fin 2) (x r : Fin g) : toExtInProof_2 i x r i = x := ite_eq_left rfl

@[simp] theorem toExtEqR (i : Fin 2) (x r : Fin g) : toExtInProof_2 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem toExtIdentity {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : oneLeValuation (toExtInProof_2 i x r) = toExtInProof_2 i x.divNat r.divNat := by
  funext j
  simp only [oneLeValuation, toExtInProof_2]
  split_ifs <;> rfl

theorem sumEqToExt (i : Fin 2) (f : LamDenseIsDenseLamData g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (toExtInProof_2 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => toExtInProof_2 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem midIdentity_6 (s : LamDenseIsDenseLamData g) (i : Fin 2) : withLpToLp_3 s = mvPolynomialEqAeval i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem midIdentity_13 (e : MeasureProdCondition g) : withLpToLp_2 e = mvPolynomialEqAeval e.1 (divNatInProof g e.2.1) (mid g e.2.2) := rfl

theorem midIdentity_3 (s : LamDenseIsDenseLamData g) (i : Fin 2) (b : Bool) :
    withLpToLp_2 (succCastSucc s (i, b)) = mvPolynomialEqAeval i (divNatInProof g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem addBoundLe (s : LamDenseIsDenseLamData g) (j : Fin 2) : |withLpToLp_3 s j| ≤ 2 := midBound_2 (s j)

theorem isLeAddBoundLe (e : MeasureProdCondition g) (j : Fin 2) : |withLpToLp_2 e j| ≤ 2 :=
  divNatLe _ (divLeOfLeMulZeroLeTwoLe (Nat.lt_succ_iff.1 e.2.1.2)) (midBound_2 _) j

theorem targetEqWithLp (α : LamDenseIsDenseLamData (2 * m)) (i : Fin 2) (b : Bool) : withLpToLp (target α (i, b)) =
    mvPolynomialEqAeval i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLpToLp, target, mvPolynomialEqAeval] <;> field_simp <;> ring

theorem subIdentity_118 (e : mvPolynomialMatrix (2 * m)) :
    withLpToLp (elimCenterInvariant e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLpToLp, elimCenterInvariant, mvPolynomialEqAeval] <;> field_simp <;> ring

theorem midIdentity_10 (e : mvPolynomialMatrix g) : withLpToLp_2 (lastInProof e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [midIdentity_13]
  cases b
  · simp [lastInProof, divNatInProof]
  · simp only [lastInProof, divNatInProof, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem distBound_137 (e : mvPolynomialMatrix (2 * m * h)) : dist (withLpToLp_2 (lastInProof e)) (withLpToLp (elimCenterInvariant (existsTop e))) ≤ 1 / m := by
  have hvImpl := midMemIcc e.2.2
  have hExistsTopEqDivNat : withLpToLp (elimCenterInvariant (existsTop e)) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    subIdentity_118 _
  rw [midIdentity_10, hExistsTopEqDivNat]
  refine (distLeAdd_17 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg hvImpl.1]
  exact hvImpl.2

theorem distTarget (s : LamDenseIsDenseLamData (2 * m * h)) (l : weierstrassCurveSubmodule) :
    |dist (withLpToLp_3 s) (withLpToLp (target (oneLeValuation s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := midMemIcc (s i)
  have hvImpl := midMemIcc (s i.rev)
  rw [midIdentity_6 s i, targetEqWithLp]
  simp only [oneLeValuation]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := subLeDist_33 i x y (a + σ) β
  have h2 := distLeAdd_17 i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg hvImpl.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, hvImpl.1, hvImpl.2]

theorem powLeDist_7 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (a * h)) (mid (2 * m * h) r)) (withLpToLp (target (toExtInProof_2 i a r.divNat) (i, b))) -
        dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (withLpToLp (target (toExtInProof_2 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have hvImpl := midMemIcc r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hm2Impl : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [targetEqWithLp, mulEqSub_9 hh, mulEqSub_9 hh, toExtEqX, toExtEqR, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hvImpl.1 hvImpl.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := distLePow_57 i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := subLeDist_33 i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := subLeDist_33 i (x - 1) y (x - 1 +    1) β
    have h₂ := distLePow_57 i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory
