import Conjectures.TriangleLogSaving.Ra01.Fiber
import Conjectures.Goldbach.Bregman1973MincPermanentUpperBound

/-! Use the established Bregman permanent bound on every center set.
Only the number of edges from the centers to their complement will
enter the resulting exponential estimate. -/

namespace RAOne

open Finset Equiv Ra05Graph
open scoped Classical

variable {k s m n : ℕ} (G : Fin n → Fin n → Bool)
  (u : Ports k s ≃ Fin m) {C : Finset (Fin n)}

def width (A : Fin m → Fin m → Bool) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if A i j then 1 else 0

def outDeg (C : Finset (Fin n)) (i : Fin n) : ℕ := dW G (univ \ C) i
def crossCount (C : Finset (Fin n)) : ℕ := ∑ i ∈ C, outDeg G C i

lemma outDeg_eq (c : Fin n) (f : Fin m ≃ Outside C) :
    outDeg G C c = ∑ j, if G c (f j) then (1:ℕ) else 0 := by
  rw [outDeg, dW, card_filter]
  rw [sum_subtype (univ \ C) (p := fun i => i ∉ C) (by simp)]
  symm
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

lemma outDeg_le (i : Fin n) (f : Fin m ≃ Outside C) : outDeg G C i ≤ m := by
  rw [outDeg_eq G i f]
  exact (sum_le_sum (g := fun _ => (1:ℕ)) (by intro j _; split <;> simp)).trans_eq (by simp)

noncomputable def rootFac (d : ℕ) : ℝ := (d.factorial : ℝ) ^ (1 / (d : ℝ))

lemma rootFac_nonneg (d : ℕ) : 0 ≤ rootFac d := by
  unfold rootFac
  positivity

lemma rootFac_pow {d : ℕ} (hd : 0 < d) : rootFac d ^ d = d.factorial := by
  have h : (d:ℝ) ≠ 0 := by positivity
  rw [rootFac, ← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ h, Real.rpow_one]

lemma bregman (A : Fin m → Fin m → Bool) (hm : 1 ≤ m) :
    ((solutions A).card : ℝ) ≤ ∏ i, rootFac (width A i) := by
  by_cases h : ∀ i, 1 ≤ width A i
  · let B : Fin m → Fin m → ℕ := fun i j => if A i j then 1 else 0
    have hB : ∀ i j, B i j = 0 ∨ B i j = 1 := by
      intro i j
      unfold B
      split <;> simp
    have h' := Conjectures.Goldbach.Bregman1973MincPermanentUpperBound m hm B hB h
    rw [solutions_eq]
    have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
      Subsingleton.elim _ _
    rw [heq] at h'
    simpa only [weights, Matrix.of_apply, B, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      rootFac, width] using h'
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : solutions A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      have hσi := (mem_filter.mp hσ).2 i
      have he : 1 ≤ width A i := by
        unfold width
        have hle := single_le_sum (s := univ) (f := fun j => if A i j then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ (σ i))
        simpa only [hσi, ite_true] using hle
      omega
    rw [hz, card_empty, Nat.cast_zero]
    exact prod_nonneg fun _ _ => rootFac_nonneg _

lemma prod_centers {M : Type} [CommMonoid M] (c : Fin k ≃ ↥C) (g : Fin n → M) :
    (∏ i, g (c i)) = ∏ i ∈ C, g i := by
  rw [prod_subtype C (p := fun i => i ∈ C) (fun _ => Iff.rfl)]
  exact Fintype.prod_equiv c _ _ (fun _ => rfl)

lemma prod_widths (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C) :
    (∏ i, rootFac (width (entries G u c f) i)) =
      (∏ i ∈ C, rootFac (outDeg G C i) ^ 2) * rootFac m ^ s := by
  rw [← Fintype.prod_equiv u (fun i => rootFac (width (entries G u c f) (u i)))
    (fun i => rootFac (width (entries G u c f) i)) (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have h : ∀ a : Fin k, (∑ j, if G (c a) (f j) then (1:ℕ) else 0) = outDeg G C (c a) :=
    fun a => (outDeg_eq G _ f).symm
  simp only [width, entries, symm_apply_apply, h, ite_true, sum_const, prod_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← mul_assoc, ← sq, ← prod_pow, prod_centers c (fun x => rootFac (outDeg G C x) ^ 2)]

lemma exponential_bound (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (hm : 1 ≤ m) (hc : C.card = k)
    {a r y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hy : rootFac m ≤ y)
    (h : ∀ d : ℕ, d ≤ m → rootFac d ^ 2 ≤ a * r ^ d) :
    ((solutions (entries G u c f)).card : ℝ) ≤ a ^ k * y ^ s * r ^ crossCount G C := by
  refine (bregman _ hm).trans ?_
  rw [prod_widths]
  have h1 : (∏ i ∈ C, rootFac (outDeg G C i) ^ 2) ≤
      ∏ i ∈ C, a * r ^ outDeg G C i := by
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => h _ (outDeg_le G i f)
  rw [prod_mul_distrib, prod_const, hc, prod_pow_eq_pow_sum] at h1
  rw [mul_right_comm (a ^ k) (y ^ s)]
  exact mul_le_mul h1 (pow_le_pow_left₀ (rootFac_nonneg m) hy s)
    (pow_nonneg (rootFac_nonneg m) s) (mul_nonneg (pow_nonneg ha k) (pow_nonneg hr _))

end RAOne
