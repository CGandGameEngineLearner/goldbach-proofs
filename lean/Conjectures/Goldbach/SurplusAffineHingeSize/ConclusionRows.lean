import Conjectures.Goldbach.SurplusAffineHingeSize.ConclusionDefs

/-! Transfer each nonzero contribution to the reflected row n = (N-x)/g. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SASH.Endgame

private def source (N g : ℕ) (c : ℝ) :=
  (X N).filter (fun x => g ∣ N-x ∧ (P+B N c) x ≠ 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma large_cube {x N : ℕ} (hlo : (N:ℝ)^(1/3:ℝ) < lo N)
    (hx : lo N ≤ (x:ℝ)) : N < x^3 := by
  have h := pow_lt_pow_left₀ (hlo.trans_le hx) (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*((3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at h
  exact_mod_cast h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma rough_support {x N : ℕ} {c : ℝ}
    (hlo : (N:ℝ)^(1/3:ℝ) < lo N) (hx : x ∈ X N) (h : (P+B N c) x ≠ 0) :
    ∀ p ∈ x.primeFactors, N < p^3 ∧ p.Prime := by
  intro p hp
  refine ⟨?_,(Nat.mem_primeFactors.mp hp).1⟩
  by_cases hpx : x.Prime
  · have he : p = x := by simpa [hpx.primeFactors] using hp
    rw [he]
    exact large_cube hlo (mem_filter.mp hx).2.2.1
  · rw [Pi.add_apply,P,ite_eq_right hpx,zero_add] at h
    unfold B at h
    split_ifs at h with hm
    · exact hm.2.1 p hp
    · exact (h rfl).elim

set_option maxHeartbeats 2500000 in
private lemma source_data {x N g : ℕ} {c : ℝ} (hx : x ∈ source N g c) :
    x ∈ X N ∧ x < N ∧ g ∣ N-x ∧ g*((N-x)/g) = N-x ∧ N - g*((N-x)/g) = x := by
  obtain ⟨hx,hd,_⟩ := mem_filter.mp hx
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have he := Nat.mul_div_cancel' hd
  exact ⟨hx,by omega,hd,he,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma source_row {x N g : ℕ} {c : ℝ} (hg : 1 ≤ g)
    (hlo : (N:ℝ)^(1/3:ℝ) < lo N) (hx : x ∈ source N g c) :
    (N-x)/g ∈ rows N g := by
  obtain ⟨hx',hxN,hd,he,hxg⟩ := source_data hx
  have hx2 := (mem_Icc.mp (mem_filter.mp hx').1).1
  have hg' := Nat.le_of_dvd (Nat.sub_pos_of_lt hxN) hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hg' hg,
    Nat.div_le_div_right (Nat.sub_le _ _)⟩,by omega,?_,?_⟩
  · rw [← Nat.cast_mul,he]
    exact (mem_filter.mp hx').2.2.2
  · rw [hxg]
    exact rough_support hlo hx' (mem_filter.mp hx).2.2

set_option maxHeartbeats 2500000 in
private lemma source_inj (N g : ℕ) (c : ℝ) :
    Set.InjOn (fun x => (N-x)/g) ↑(source N g c) := by
  intro x hx y hy he
  have hx' := (source_data hx).2.2.2.2
  have hy' := (source_data hy).2.2.2.2
  change (N-x)/g = (N-y)/g at he
  exact hx'.symm.trans ((congrArg (fun n => N-g*n) he).trans hy')

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma transfer (hb : Bridge) {N g : ℕ} {V : ℝ} (hn : 2 ≤ N) (hg : 1 ≤ g)
    (hlo : (N:ℝ)^(1/3:ℝ) < lo N) (hv : 0 < V) (c : ℝ) :
    (∑ x ∈ X N, (P+B N c) x * |hinge N V g (N-x)|) ≤
      2 * ∑ n ∈ rows N g, |cut (lx N) n.primeFactors (height N g V)| := by
  let f := fun x : ℕ => (N-x)/g
  let G := fun n : ℕ => |cut (lx N) n.primeFactors (height N g V)|
  have hsub : (source N g c).image f ⊆ rows N g := by
    intro n h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact source_row hg hlo hx
  have hs : ∑ x ∈ source N g c, G (f x) ≤ ∑ n ∈ rows N g, G n := by
    rw [← sum_image (source_inj N g c)]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  have he : (∑ x ∈ X N, (P+B N c) x * |hinge N V g (N-x)|) =
      ∑ x ∈ source N g c, (P+B N c) x * |hinge N V g (N-x)| := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn'
    by_cases hd : g ∣ N-x
    · have h0 : (P+B N c) x = 0 := by
        by_contra hh
        exact hn' (mem_filter.mpr ⟨hx,hd,hh⟩)
      rw [h0,zero_mul]
    · rw [hinge,ite_eq_right hd,abs_zero,mul_zero]
  rw [he]
  apply sum_le_sum
  intro x hx
  have hx' := source_row hg hlo hx
  have hd := (source_data hx).2.2.1
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have hp : (P+B N c) x ≤ 2 := by
    rw [Pi.add_apply,P,B]
    split_ifs <;> norm_num
  rw [hinge,ite_eq_left hd,hb N _ _ hn (mem_Icc.mp (mem_filter.mp hx').1).1 (div_pos hv hg0)]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

end SASH.Endgame
