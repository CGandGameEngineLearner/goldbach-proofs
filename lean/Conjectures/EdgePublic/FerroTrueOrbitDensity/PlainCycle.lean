import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourFinish

noncomputable section
namespace FTOD.Axis

open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Contraction in the order appearing in the trace of a product with a
permutation matrix. -/
def contract (σ : Equiv.Perm A) (M : A → FSM.Mat Bool) : ℝ :=
  ∑ b : A → Bool, ∏ i, M i (b (σ i)) (b i)

def meldSlots {R : Type} [Mul R] [One R] (i j : A) (M : A → R) (x : A) :=
  if x = i then M j * M i else if x = j then 1 else M x

lemma contract_id (M : A → FSM.Mat Bool) :
    contract 1 M = ∏ i, Matrix.trace (M i) := by
  unfold contract Matrix.trace
  simp only [Matrix.diag_apply]
  exact (Fintype.prod_sum (fun i b => M i b b)).symm

omit [Fintype A] in
lemma meld_left {R : Type} [Mul R] [One R] (i j : A) (M : A → R) :
    meldSlots i j M i = M j * M i := by simp [meldSlots]

omit [Fintype A] in
lemma meld_right {R : Type} [Mul R] [One R] {i j : A} (hij : i ≠ j) (M : A → R) :
    meldSlots i j M j = 1 := by simp [meldSlots,Ne.symm hij]

omit [Fintype A] in
lemma meld_other {R : Type} [Mul R] [One R] {i j k : A} (hi : k ≠ i) (hj : k ≠ j)
    (M : A → R) : meldSlots i j M k = M k := by simp [meldSlots,hi,hj]

lemma skip_support (σ : Equiv.Perm A) {i j : A} (he : σ i = j) (hij : i ≠ j) :
    (σ * Equiv.swap i j).support ⊂ σ.support := by
  have hj : σ j ≠ j := fun h => hij (σ.injective (he.trans h.symm))
  refine ssubset_iff_exists_subset_erase.mpr ⟨j,Equiv.Perm.mem_support.mpr hj,?_⟩
  intro k hk
  have hn := Equiv.Perm.mem_support.mp hk
  rw [Equiv.Perm.mul_apply] at hn
  have hkj : k ≠ j := by
    rintro rfl
    exact hn ((congrArg σ (Equiv.swap_apply_right i _)).trans he)
  refine mem_erase.mpr ⟨hkj,Equiv.Perm.mem_support.mpr ?_⟩
  by_cases hki : k = i
  · rw [hki,he]
    exact Ne.symm hij
  rwa [Equiv.swap_apply_of_ne_of_ne hki hkj] at hn

private lemma peel_two (f : A → ℝ) {i j : A} (hij : i ≠ j) :
    (∏ k, f k) = f j * f i * ∏ k ∈ (univ.erase j).erase i, f k := by
  rw [← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij,mem_univ i⟩), mul_assoc]

/-- Fixing a point of the permutation and assigning it the identity leaves
two equal copies of the sum with that point eliminated. -/
lemma contract_meld (σ : Equiv.Perm A) {i j : A} (he : σ i = j) (hij : i ≠ j)
    (M : A → FSM.Mat Bool) :
    contract (σ * Equiv.swap i j) (meldSlots i j M) = 2 * contract σ M := by
  let f := fun b : A → Bool => ∏ k, M k (b (σ k)) (b k)
  let e := Function.Involutive.toPerm (spinFlip j) (spinFlip_twice j)
  have hm : (∑ b, f (spinFlip j b)) = contract σ M := Equiv.sum_comp e f
  rw [two_mul]
  conv_rhs =>
    rhs
    rw [← hm]
  change _ = (∑ b, f b) + ∑ b, f (spinFlip j b)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  let S := (univ.erase j).erase i
  have hrest :
      (∏ k ∈ S, meldSlots i j M k (b ((σ * Equiv.swap i j) k)) (b k)) =
        ∏ k ∈ S, M k (b (σ k)) (b k) := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨hi,hk'⟩ := mem_erase.mp hk
    have hj := (mem_erase.mp hk').1
    rw [meld_other hi hj, Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hflip :
      (∏ k ∈ S, M k (spinFlip j b (σ k)) (spinFlip j b k)) =
        ∏ k ∈ S, M k (b (σ k)) (b k) := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨hi,hk'⟩ := mem_erase.mp hk
    have hj := (mem_erase.mp hk').1
    have hn : σ k ≠ j := fun h => hi (σ.injective (h.trans he.symm))
    rw [spinFlip_other hn,spinFlip_other hj]
  have hj : σ j ≠ j := fun h => hij (σ.injective (he.trans h.symm))
  unfold f
  rw [peel_two _ hij, hrest]
  conv_rhs =>
    lhs
    rw [peel_two _ hij]
  conv_rhs =>
    rhs
    rw [peel_two _ hij, hflip]
  rw [meld_left, meld_right hij, Equiv.Perm.mul_apply, Equiv.swap_apply_right, he,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Matrix.one_apply, ite_eq_left rfl, one_mul,
    Matrix.mul_apply, Fintype.sum_bool, spinFlip_self, spinFlip_other hj, spinFlip_other hij,
    ← add_mul]
  cases b j <;> simp only [Bool.not_true,Bool.not_false] <;> ring

end FTOD.Axis
