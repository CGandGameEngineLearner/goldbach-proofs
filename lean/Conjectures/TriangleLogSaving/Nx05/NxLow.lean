import Conjectures.TriangleLogSaving.Nx05.NxLimit
import Conjectures.TriangleLogSaving.Nx05.NxGrid
namespace NXF
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma subR {i : ℕ} (h : i ∈ I) : R i ⊆ D := by
  intro x hx
  exact mem_range.mpr (subtest ⟨i,mem_range.mp h⟩ x hx)
variable {c : ℝ} {w v : ℕ → ℝ} {i j : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma neqD (h : i ∈ flip w v) : diff w v i ≠ 0 := sub_ne_zero.mpr (mem_filter.mp h).2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma low2 (b : box c w) (b' : box c v) (a : same w v)
    (h : i ∈ flip w v) (k : j ∈ flip w v) (pr : test i j)
    (hu : (U i:ℝ)*diff w v i + (U j:ℝ)*diff w v j = 0)
    (hv : (V i:ℝ)*diff w v i + (V j:ℝ)*diff w v j = 0) : 160 < c := by
  have hn := neqD h
  have e := edge (subR (mem_filter.mp h).1) (subR (mem_filter.mp k).1) b b' a h k
  unfold test at pr
  by_cases y : i < 28
  · rw [ite_eq_left y] at pr
    have nz : (U i:ℝ)*V j - (U j:ℝ)*V i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast pr.1)
    apply False.elim
    apply mul_ne_zero nz hn
    linear_combination (V j : ℝ) * hu - (U j : ℝ) * hv
  rw [ite_eq_right y] at pr
  by_contra! bad
  have u := card_union_add_card_inter (R i) (R j)
  have ctl := mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg (α:=ℝ) (R i ∩ R j).card)
  rcases pr with z|⟨z,q⟩
  · have hlt : ((R i ∪ R j).card:ℝ) + 160*(R i ∩ R j).card < 171 := by
      exact_mod_cast (by omega : (R i ∪ R j).card + 160*(R i ∩ R j).card < 171)
    linarith only [e.1,ctl,hlt]
  have eq : ((R i ∪ R j).card:ℝ) + 160*(R i ∩ R j).card = 171 := by
      exact_mod_cast (by omega : (R i ∪ R j).card + 160*(R i ∩ R j).card = 171)
  have z' : diff w v i + diff w v j = 0 := e.2.1 (by linarith only [eq,ctl])
  have nz : (V i:ℝ) - V j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q)
  apply mul_ne_zero nz hn
  linear_combination hv - (V j : ℝ) * z'
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma sizes : ∀ i : Fin 175, (R i.val).card ≤ 26 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma rareForced (b : box c w) (b' : box c v) (a : same w v)
    (h : i ∈ flip w v) (k : j ∈ flip w v) (pr : test i j)
    (bad : c ≤ 125/4) : rare i j := by
  have e := edge (subR (mem_filter.mp h).1) (subR (mem_filter.mp k).1) b b' a h k
  have u := card_union_add_card_inter (R i) (R j)
  have ctl := mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg (α:=ℝ) (R i ∩ R j).card)
  have v : 684 ≤ (4:ℝ)*(R i ∪ R j).card + 125*(R i ∩ R j).card := by linarith only [e.1,ctl]
  have v' : 684 ≤ 4*(R i ∪ R j).card + 125*(R i ∩ R j).card := by exact_mod_cast v
  unfold test at pr
  by_cases y : i < 28
  · rw [ite_eq_left y] at pr
    exact (pr.2.resolve_left (by omega)).resolve_right e.2.2
  rw [ite_eq_right y] at pr
  have xi : (R i).card ≤ 26 := sizes ⟨i,mem_range.mp (mem_filter.mp h).1⟩
  have xj : (R j).card ≤ 26 := sizes ⟨j,mem_range.mp (mem_filter.mp k).1⟩
  omega
end NXF
