import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox
/- SPDX-License-Identifier: Apache-2.0 -/
/- Remaining divisor height algebra, adapted to the actual accepted
Conjectures.Bsd.SeedPlace carrier and existing CompleteApprox Aux proofs.
Original openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
Place/Basic 8a5323228106bbca0f6c8056d2fe8a975793ba90 lines 194-200,
Place/Divisor d8092fcec5ebc61300885cad0454c039253cb43a
selected height and cost lemmas. The accepted normalized ht definition
is used unchanged. No old Place or Divisor carrier is introduced. -/

noncomputable section
namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
open Conjectures.Bsd.SeedPlace NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K]
variable {f g : Place K → ℝ}

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)

namespace Divisor

@[simp] lemma cost_neg (a : Divisor K) {x : K} : Cost a (-x) ↔ Cost a x := by
  simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : Cost a x) (hle : a ≤ b) :
    Cost b x := fun v => (h v).trans (exp_le_exp.mpr (hle v))

@[simp] lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree

@[simp] lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (fun a : Divisor K => a.deg) :=
  fun a b h => psum_mono a.cofinite b.cofinite h

@[simp] lemma prin_one : prin (1:K) = 0 := by
  apply Divisor.ext
  intro v
  simp [prin_apply]

@[simp] lemma prin_neg (x : K) : prin (-x) = prin x := by
  apply Divisor.ext
  intro v
  simp [prin_apply]

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : Cost a x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp (v.abs.pos hx)).symm

lemma cost_prin (x : K) : Cost (prin x) x := by
  classical
  exact if hx : x = 0 then by simp [hx] else (cost_iff hx).mpr le_rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v
  cases v <;> simp [h]

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, Cost a (x i)) :
    Cost (a + arch (log s.card)) (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · simp
  rintro (σ|v)
  · rw [add_apply, arch_arch, Place.arch_abs, map_sum, exp_add, exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · rw [add_apply, arch_fin, add_zero, Place.fin_abs, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (Place.fin_abs v _).ge.trans (hx i hi (.fin v))

def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right

lemma cost_bill (x : K) : Cost (bill x) x :=
  (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : Cost a x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · simpa [hx] using ha
  exact (cost_iff hx).mp h

@[simp] lemma bill_zero : bill (0:K) = 0 := by simp [bill]
@[simp] lemma bill_one : bill (1:K) = 0 := by simp [bill]
@[simp] lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill]

lemma bill_mul_le (x y : K) : bill (x*y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (v.abs x) := by
  simp [bill, prin_apply, posLog, max_comm]

lemma ht_eq (x : K) : ht x = (bill x).deg := by
  simp only [ht, ← bill_apply, deg_def]

lemma Cost.ht_le {a : Divisor K} {x : K} (h : Cost a x) (ha : 0 ≤ a) :
    ht x ≤ a.deg := by
  rw [ht_eq]
  exact deg_mono (h.bill_le ha)

lemma bill_natCast (n : ℕ) : bill (n:K) = arch (log n) := by
  apply Divisor.ext
  intro v
  cases v with
  | arch σ => simp [bill, prin_apply, log_nat_nonneg]
  | fin v =>
    rw [bill_apply, Place.fin_abs, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using finEmb_norm_le_one v.2 n)

end Divisor
open Divisor

lemma ht_nonneg (x : K) : 0 ≤ ht x :=
  psum_nonneg fun _ => posLog_nonneg

@[simp] lemma ht_zero : ht (0:K) = 0 := by simp [ht_eq]
@[simp] lemma ht_one : ht (1:K) = 0 := by simp [ht_eq]
@[simp] lemma ht_neg (x : K) : ht (-x) = ht x := by simp [ht_eq]

lemma ht_mul_le (x y : K) : ht (x*y) ≤ ht x + ht y := by
  simpa [ht_eq] using deg_mono (bill_mul_le x y)

theorem ht_natCast (n : ℕ) : ht (n:K) = log n := by simp [ht_eq,bill_natCast]

end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
