import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W1PlaceAndPnt

/-!
p619 W4 Part 3 (`W1`-only ready, zero `★`, zero custom grammar):
Verbatim port of:
1. `OAI.NumberTheory.RankCircuits.Glaze.Guard`
2. `OAI.NumberTheory.RankCircuits.Glaze.Trim`
3. `OAI.NumberTheory.RankCircuits.Marker.Panels` (`Igneous.Payload`, `panels`)
4. `OAI.NumberTheory.RankCircuits.Rectangle.TensorLift` (`Square.TensorLift`)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

/-! ## 1. `RankCircuits.Glaze.Guard` and `Glaze.Trim` (verbatim) -/

namespace Glaze

open Real Classical

variable {K I J L : Type*} [NormedRing K] {u v : ℝ}

/-- Nonzero-entry weight. -/
def weight (a : K) : ℝ := if a = 0 then 0 else max 1 ‖a‖

@[simp] lemma weight_zero : weight (0 : K) = 0 := by simp [weight]

lemma weight_nn (a : K) : 0 ≤ weight a := by
  unfold weight; split; exact le_rfl; exact zero_le_one.trans (le_max_left ..)

lemma norm_weight (a : K) : ‖a‖ ≤ weight a := by
  by_cases h : a = 0 <;> simp [weight, h]

lemma weight_ne {a : K} (h : a ≠ 0) : 1 ≤ weight a := by simp [weight, h]

lemma weight_add (a b : K) : weight (a + b) ≤ weight a + weight b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases h : a + b = 0
  · rw [h, weight_zero]
    exact add_nonneg (weight_nn _) (weight_nn _)
  rw [weight, ite_eq_right h]
  exact max_le (le_add_of_le_of_nonneg (weight_ne ha) (weight_nn _))
    ((norm_add_le ..).trans (add_le_add (norm_weight _) (norm_weight _)))

lemma weight_sum (s : Finset I) (f : I → K) :
    weight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weight (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weight_add ..).trans (add_le_add le_rfl ih)

lemma weight_mul (a b : K) : weight (a * b) ≤ weight a * weight b := by
  by_cases h : a * b = 0
  · rw [h, weight_zero]
    exact mul_nonneg (weight_nn _) (weight_nn _)
  rw [weight, ite_eq_right h]
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  exact max_le (one_le_mul_of_one_le_of_one_le (weight_ne ha) (weight_ne hb))
    ((norm_mul_le ..).trans (mul_le_mul (norm_weight _) (norm_weight _) (norm_nonneg _) (weight_nn _)))

/-- Log bound for nonzero entry count and norm. -/
def Guard (u : ℝ) (A : Matrix I J K) : Prop :=
  ∀ i, ∑' j, weight (A i j) ≤ exp u

namespace Guard
variable {A B : Matrix I J K}

lemma iff [Fintype J] :
    Guard u A ↔ ∀ i, ∑ j, weight (A i j) ≤ exp u := by simp [Guard, tsum_fintype]

lemma mono (h : Guard u A) (e : u ≤ v) : Guard v A :=
  fun i => (h i).trans (exp_le_exp.mpr e)

lemma zero : Guard u (0 : Matrix I J K) := by simp [Guard, (exp_pos u).le]

lemma neg (h : Guard u A) : Guard u (-A) := by simpa [Guard, weight] using h

lemma add [Finite J] (h : Guard u A) (g : Guard v B) : Guard (max u v + 1) (A + B) := by
  cases nonempty_fintype J
  refine iff.mpr fun i => (Finset.sum_le_sum fun j _ => weight_add (A i j) (B i j)).trans ?_
  rw [Finset.sum_add_distrib]
  apply (add_le_add (iff.mp (h.mono (le_max_left u v)) i)
    (iff.mp (g.mono (le_max_right u v)) i)).trans
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

lemma sub [Finite J] (h : Guard u A) (g : Guard v B) : Guard (max u v + 1) (A - B) := by
  simpa [sub_eq_add_neg] using h.add g.neg

lemma mul [Fintype J] [Finite L] {C : Matrix J L K}
    (h : Guard u A) (g : Guard v C) : Guard (u + v) (A * C) := by
  cases nonempty_fintype L
  apply iff.mpr; intro i
  simp only [Matrix.mul_apply]
  refine (Finset.sum_le_sum fun l _ => weight_sum _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => weight_mul _ _).trans ?_
  simp only [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (iff.mp g j) (weight_nn _)).trans ?_
  rw [← Finset.sum_mul, exp_add]
  exact mul_le_mul_of_nonneg_right (iff.mp h i) (exp_pos _).le

lemma row [Fintype J] (h : Guard u A) (i) : ∑ j, ‖A i j‖ ≤ exp u :=
  (Finset.sum_le_sum fun _ _ => norm_weight _).trans (iff.mp h i)

lemma entry [Finite J] (h : Guard u A) (i j) : ‖A i j‖ ≤ exp u := by
  cases nonempty_fintype J
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (row h i)

lemma dense [Finite J] (h : ∀ i j, ‖A i j‖ ≤ exp u) (hu : 0 ≤ u)
    (hj : (Nat.card J : ℝ) ≤ exp v) : Guard (u + v) A := by
  cases nonempty_fintype J
  have b i j : weight (A i j) ≤ exp u := by
    unfold weight; split; exact (exp_pos _).le; exact max_le (one_le_exp_iff.mpr hu) (h i j)
  rw [Nat.card_eq_fintype_card] at hj
  refine iff.mpr fun i => (Finset.sum_le_sum fun j _ => b i j).trans ?_
  simpa [exp_add, mul_comm] using mul_le_mul_of_nonneg_right hj (exp_pos u).le

lemma mask [Finite J] (h : Guard u A) (p : ∀ i j, B i j = 0 ∨ B i j = A i j) : Guard u B := by
  cases nonempty_fintype J
  apply iff.mpr; intro i
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  rcases p i j with e | e
  · rw [e, weight_zero]; exact weight_nn _
  rw [e]

lemma diagonal [DecidableEq I] [Finite I] (a : I → K) (hu : 0 ≤ u)
    (ha : ∀ i, ‖a i‖ ≤ exp u) : Guard u (Matrix.diagonal a) := by
  cases nonempty_fintype I
  apply iff.mpr; intro i
  rw [Finset.sum_eq_single i _ (by simp)]
  · rw [Matrix.diagonal_apply_eq, weight]
    split
    · exact (exp_pos _).le
    exact max_le (one_le_exp_iff.mpr hu) (ha _)
  · intro j _ h
    rw [Matrix.diagonal_apply_ne _ h.symm, weight_zero]

lemma one [NormOneClass K] [DecidableEq I] [Finite I] : Guard 0 (1 : Matrix I I K) :=
  diagonal _ le_rfl (by simp)

lemma pow [NormOneClass K] [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (h : Guard u A) (n : ℕ) : Guard (n * u) (A ^ n) := by
  induction n with
  | zero => simpa using (one (I := I) (K := K))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul ih h

lemma support [Fintype J] [DecidableEq K] (h : Guard u A) (i) :
    ((Finset.univ.filter fun j => A i j ≠ 0).card : ℝ) ≤ exp u := by
  rw [Finset.card_filter]
  push_cast
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  split
  · exact weight_ne ‹_›
  exact weight_nn _

lemma viaRows [Finite J] [Finite L] {C : Matrix I L K}
    (f : I → J ↪ L)
    (off : ∀ i l, l ∉ Set.range (f i) → C i l = 0)
    (each : ∀ i, ∑' j, weight (C i (f i j)) ≤ exp u) : Guard u C := by
  cases nonempty_fintype J
  cases nonempty_fintype L
  refine iff.mpr fun i => ?_
  have hj := each i
  rw [tsum_fintype] at hj
  refine le_of_eq_of_le (Fintype.sum_of_injective (f i) (f i).injective _ (fun l => weight (C i l)) ?_ (fun _ => rfl)).symm hj
  intro l hl
  rw [off i l hl, weight_zero]

end Guard

section TrimSec
variable {A B : Matrix I I ℝ}

def pushZ (M : Matrix I J ℤ) : Matrix I J ℝ := M.map (Int.castRingHom ℝ)

def trim (d : ℕ) (A : Matrix I I ℝ) : Matrix I I ℤ :=
  A.map (fun x => round (d * x))

lemma trim_int (d : ℕ) (M : Matrix I I ℤ) : trim d (pushZ M) = d • M := by
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul]
  change round ((d : ℝ) * (M i j : ℝ)) = _
  rw [← Int.cast_natCast (R := ℝ), ← Int.cast_mul, round_intCast]

lemma trim_zero {d : ℕ} (h : ∀ i j, d * ‖A i j‖ < 1 / (2 : ℝ)) : trim d A = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  apply round_eq_iff.mpr
  have g : |(d : ℝ) * A i j| < 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]; exact h i j
  constructor <;> push_cast <;> linarith [abs_lt.mp g]

namespace Guard
variable [Finite I]

lemma err (h : Guard u A) (d : ℕ) : Guard u (d • A - pushZ (trim d A)) := by
  cases nonempty_fintype I
  apply iff.mpr; intro i
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  simp only [pushZ, trim, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  rw [nsmul_eq_mul]
  by_cases hz : A i j = 0
  · simp [hz]
  refine le_trans ?_ (weight_ne hz)
  rw [weight]
  split
  · exact zero_le_one
  exact max_le le_rfl ((abs_sub_round _).trans (by norm_num))

variable {d : ℕ}

lemma scaled (h : Guard u A) (p : 1 ≤ (d : ℝ)) : Guard (log d + u) (d • A) := by
  cases nonempty_fintype I
  rw [← one_mul A, ← Matrix.smul_mul]
  refine mul ?_ h
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  exact diagonal _ (log_nonneg p) (by simp [exp_log (by linarith : 0 < (d : ℝ))])

lemma snap (h : Guard u A) (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + 1) (pushZ (trim d A)) := by
  simpa [max_eq_left (by linarith [log_nonneg p] : u ≤ log d + u)] using
    (h.scaled p).sub (h.err d)

lemma err_add (h : Guard u A) (g : Guard v B) (d : ℕ) :
    Guard (max u v + 1 + 1) (pushZ (trim d (A + B) - trim d A - trim d B)) := by
  have a := ((h.err d).add (g.err d)).sub ((h.add g).err d)
  rw [smul_add, max_self] at a
  convert a using 1
  ext; simp only [pushZ, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, map_sub]; abel

lemma err_mul [Fintype I] (h : Guard u A) (g : Guard v B) {d : ℕ} (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + v + 3) (pushZ (trim d A * trim d B - d • trim d (A * B))) := by
  have k₁ := (h.err d).mul (g.snap p)
  have k₂ := (h.scaled p).mul (g.err d)
  have k₃ := ((h.mul g).err d).scaled p
  have k := k₃.sub (k₁.add k₂)
  convert k.mono (show _ ≤ log d + u + v + 3 by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (le_sub_iff_add_le.mp (max_le (by linarith) (by linarith)))) using 1
  change (Int.castRingHom ℝ).mapMatrix _ = _
  rw [map_sub, map_mul, map_nsmul, smul_sub, sub_mul, mul_sub, Matrix.smul_mul _ A (d • _),
    Matrix.mul_smul]
  simp only [pushZ, RingHom.mapMatrix_apply]
  abel

end Guard

lemma pushZ_mulVec [Fintype J] (M : Matrix I J ℤ) (x : J → ℤ) :
    (pushZ M).mulVec (fun j => (x j : ℝ)) = fun i => (M.mulVec x i : ℝ) := by
  ext; simp [pushZ, Matrix.mulVec, dotProduct]

lemma Guard.box [Fintype J] {M : Matrix I J ℤ} (h : Guard u (pushZ M))
    (x : J → ℤ) (b : ∀ j, |(x j : ℝ)| ≤ exp v) (i : I) :
    |(M.mulVec x i : ℝ)| ≤ exp (v + u) := by
  rw [← congrFun (pushZ_mulVec ..) i, exp_add, mul_comm]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row i) (exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _)

end TrimSec
end Glaze

/-! ## 2. `RankCircuits.Marker.Panels` (`Igneous.Payload`, verbatim) -/

namespace Igneous

open Matrix

variable {R I K : Type*} [Ring R] [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- Integral changes transforming the marker block and fixing bits. -/
structure Payload (I K : Type*) [Fintype I] [DecidableEq I] where
  bend : GL I ℤ
  delta : Matrix I K ℤ

section PanelsSec
variable (a : GL I R) (b : Matrix I K R) (c : GL K R)

def panels : GL (I ⊕ K) R where
  val := fromBlocks a.val b 0 c.val
  inv := fromBlocks (a⁻¹).val (-((a⁻¹).val * b * (c⁻¹).val)) 0 (c⁻¹).val
  val_inv := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
      zero_add, neg_zero, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      neg_add_cancel]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  inv_val := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul,
      zero_add, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, add_neg_cancel]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem panels_val :
    (panels a b c).val = fromBlocks a.val b 0 c.val := rfl

theorem panels_mul (a' : GL I R) (b' : Matrix I K R) (c' : GL K R) :
    panels a b c * panels a' b' c' =
      panels (a * a') (a.val * b' + b * c'.val) (c * c') := by
  apply Units.ext
  simp [panels_val, fromBlocks_multiply]

theorem panels_inv :
    (panels a b c)⁻¹ = panels a⁻¹ (-((a⁻¹).val * b * (c⁻¹).val)) c⁻¹ := Units.ext rfl

@[simp] theorem panels_one : (panels 1 0 1 : GL (I ⊕ K) R) = 1 :=
  Units.ext fromBlocks_one

end PanelsSec

namespace Payload

variable (s t : Payload I K)

/-- Matrix on whole column block. -/
def mat : GL (I ⊕ K) ℤ := panels s.bend s.delta 1

omit [Fintype K] [DecidableEq K] in
theorem ext {s t : Payload I K} (ha : s.bend = t.bend) (hd : s.delta = t.delta) :
    s = t := by cases s; cases t; congr

instance : One (Payload I K) := ⟨⟨1, 0⟩⟩
instance : Mul (Payload I K) :=
  ⟨fun s t => ⟨s.bend * t.bend, s.bend.val * t.delta + s.delta⟩⟩
instance : Inv (Payload I K) :=
  ⟨fun s => ⟨s.bend⁻¹, -((s.bend⁻¹).val * s.delta)⟩⟩

theorem mat_val : s.mat.val = fromBlocks s.bend.val s.delta 0 1 := rfl

@[simp] theorem mat_one : (1 : Payload I K).mat = 1 := panels_one

theorem mat_mul : (s * t).mat = s.mat * t.mat := by
  simp [mat, panels_mul]
  rfl

@[simp] theorem mat_inv : (s⁻¹).mat = s.mat⁻¹ := by
  rw [mat, mat, panels_inv, inv_one, Units.val_one, Matrix.mul_one]
  rfl

theorem mat_injective : Function.Injective (mat (I := I) (K := K)) := by
  intro s t h
  have H (x y : I ⊕ K) : s.mat.val x y = t.mat.val x y := by rw [h]
  exact ext (Units.ext (Matrix.ext fun i j => H (.inl i) (.inl j)))
    (Matrix.ext fun i k => H (.inl i) (.inr k))

instance : Group (Payload I K) where
  mul_assoc _ _ _ := mat_injective (by simp only [mat_mul, mul_assoc])
  mul_one _ := mat_injective (by simp [mat_mul])
  one_mul _ := mat_injective (by simp [mat_mul])
  inv_mul_cancel _ := mat_injective (by simp [mat_mul])

end Payload
end Igneous

/-! ## 3. `RankCircuits.Rectangle.TensorLift` (verbatim) -/

section TensorLiftSec
open Conjectures.Bsd.ShaInitialV2.W1

variable {K : Type*} [Field K] [NumberField K]

/-- Generated by constant p-integral values and inverse twists. -/
def TensorLift (p : Nat.Primes) (f : Gal(K/ℚ) → K) : Prop :=
  ∀ S : Subring (Gal(K/ℚ) → K),
    (∀ a : K, (∀ v : FinEmb K p, ‖v a‖ ≤ 1) →
      (fun _ => a) ∈ S ∧ (fun σ => σ.symm a) ∈ S) →
    f ∈ S

theorem TensorLift.mul {p : Nat.Primes} {f g : Gal(K/ℚ) → K}
    (hf : TensorLift p f) (hg : TensorLift p g) :
    TensorLift p (f * g) :=
  fun S k => S.mul_mem (hf S k) (hg S k)

theorem TensorLift.one (p : Nat.Primes) : TensorLift p (1 : Gal(K/ℚ) → K) :=
  fun S _ => S.one_mem

theorem TensorLift.prod {p : Nat.Primes} {I : Type*} {s : Finset I}
    {f : I → Gal(K/ℚ) → K} (h : ∀ i ∈ s, TensorLift p (f i)) :
    TensorLift p (∏ i ∈ s, f i) :=
  fun S k => S.prod_mem (fun i hi => h i hi S k)

end TensorLiftSec

end Conjectures.Bsd.ShaInitialV2.W4
