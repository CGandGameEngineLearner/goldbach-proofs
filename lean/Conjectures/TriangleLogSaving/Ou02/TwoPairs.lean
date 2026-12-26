import Conjectures.TriangleLogSaving.Ou02.Weights
import Conjectures.TriangleLogSaving.Ou02.Weight

namespace OU02
open Finset PairErasure

/- Two projective coordinates already distinguish the candidate repairs
   from every other leaf in the exclusion tree. Both rows are primitively
   scaled determinants of the kernel coordinates from OU01. -/
def fstPos (k : ℕ) := if k = 0 then 75 else 27
def sndPos (k : ℕ) := if k = 0 then 180 else 28
private def factor (k : ℕ) : ℤ := if k = 0 then -108983925600 else 181639876000

set_option maxRecDepth 8192 in
private lemma table : ∀ k ∈ range 2, fstPos k ∈ fam ∧ sndPos k ∈ fam ∧
    fstPos k ≠ sndPos k ∧ ∀ x ∈ D,
    coef x (fstPos k) * z 171 (sndPos k) - coef x (sndPos k) * z 171 (fstPos k) =
      factor k * weight k x := by
  decide +kernel

theorem obstruct_aux {C : Finset ℕ} (hs : C ⊆ D)
    (h : ∀ i ∈ fam, ∀ j ∈ fam, i ≠ j →
      value C i * z 171 j ≠ value C j * z 171 i)
    (k : ℕ) (hk : k < 2) : ∑ x ∈ C, weight k x ≠ 0 := by
  obtain ⟨hi,hj,hn,det⟩ := table k (mem_range.mpr hk)
  intro hz
  apply h _ hi _ hj hn
  have he := sum_congr (s₁ := C) rfl (fun x hx => det x (hs hx))
  rw [sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,hz,mul_zero] at he
  rw [value,value,total_zero hi,total_zero hj]
  linear_combination -2 * he

end OU02
