import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Expand

namespace X3
open XFour Finset
noncomputable section

def seed : Finset ℕ := {0,174,155,161,64}

set_option maxRecDepth 8192 in
private lemma parent_count :
    ∀ x ∈ D, ((pts x).filter (fun i => i < 28)).card = 3 := by decide +kernel

private lemma parent_count' (x : ℕ) (hx : x ∈ D) :
    ((range 28).filter fun i => x ∈ r i).card = 3 := by
  have h : ((range 28).filter fun i => x ∈ r i) =
      (pts x).filter (fun i => i < 28) := by
    rw [← ptsOK x hx]
    ext i
    simp only [I, mem_filter, mem_range]
    exact ⟨fun h => ⟨⟨lt_trans h.1 (by decide), h.2⟩, h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [h, parent_count x hx]

theorem parents (d : ℕ → ℝ) :
    (∑ i ∈ range 28, sc d (r i)) = 22 * ∑ x ∈ D, d x := by
  unfold sc
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  have ht (i : ℕ) : (if x ∈ r i then -d x else d x) =
      d x - 2 * (if x ∈ r i then d x else 0) := by split <;> ring
  simp_rw [ht]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    card_range, parent_count' x hx]
  norm_num
  ring

private def rawCoef (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ x ∈ D, (a x / (denominator : ℝ)) * (adj x i : ℝ)

private lemma raw_sum (a d : ℕ → ℝ) :
    (∑ i ∈ I, rawCoef a i * sc d (r i)) = ∑ x ∈ D, a x * d x := by
  simp only [rawCoef, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  rw [← mul_sum, expand_sum adj ptsOK mat d x hi, ite_eq_left hx]
  norm_num [denominator]
  ring

private lemma vanish (j : ℕ) (hj : j ∈ I) (hD : j ∉ D) (c : ℝ) (d : ℕ → ℝ) :
    ∑ i ∈ I, c * (adj j i : ℝ) * sc d (r i) = 0 := by
  simp only [mul_assoc, ← mul_sum]
  rw [expand_sum adj ptsOK mat d j hj, ite_eq_right hD, mul_zero]

set_option maxRecDepth 4096 in
private lemma anchor_values :
    adj 171 155 = -1 ∧ adj 172 155 = 0 ∧ adj 173 155 = 0 ∧ adj 174 155 = 0 ∧
    adj 171 161 = 0 ∧ adj 172 161 = -22 ∧ adj 173 161 = 0 ∧ adj 174 161 = 0 ∧
    adj 171 174 = 0 ∧ adj 172 174 = 0 ∧ adj 173 174 = 0 ∧ adj 174 174 = -4136 ∧
    adj 171 64 = 0 ∧ adj 172 64 = 0 ∧ adj 173 64 = 11 ∧ adj 174 64 = 1980 := by
  decide +kernel

private lemma normalized (b : ℕ → ℝ) :
    ∃ g : ℕ → ℝ, (g 174 = 0 ∧ g 155 = 0 ∧ g 161 = 0 ∧ g 64 = 0) ∧
      ∀ d : ℕ → ℝ, (∑ i ∈ I, g i * sc d (r i)) = ∑ i ∈ I, b i * sc d (r i) := by
  let u := -b 155
  let v := -b 161 / 22
  let z := -b 174 / 4136
  let w := (b 64 - 1980 * z) / 11
  let g := fun i => b i - u * (adj 171 i : ℝ) - v * (adj 172 i : ℝ) -
      w * (adj 173 i : ℝ) - z * (adj 174 i : ℝ)
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨a,b',c,e,f,h,i,j,k,l,m,n,o,p,q,s⟩ := anchor_values
    dsimp only [g]
    rw [a,b',c,e,f,h,i,j,k,l,m,n,o,p,q,s]
    norm_num [u,v,w,z]
    ring
  · intro d
    simp only [g, sub_mul, sum_sub_distrib]
    rw [vanish 171 (by decide) (by decide) u d, vanish 172 (by decide) (by decide) v d,
      vanish 173 (by decide) (by decide) w d, vanish 174 (by decide) (by decide) z d]
    simp only [sub_zero]

private lemma parent_sum (c : ℝ) (d : ℕ → ℝ) :
    (∑ i ∈ I, (if i < 28 then c else 0) * sc d (r i)) =
      (22 * c) * ∑ x ∈ D, d x := by
  have hf : (I.filter fun i => i < 28) = range 28 := by
    ext i
    simp only [I, mem_filter, mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, hf, ← mul_sum, parents]
  ring

theorem repr (a : ℕ → ℝ) : ∃ (t : ℝ) (f : ℕ → ℝ),
    (∀ i ∈ seed, f i = 0) ∧ ∀ d : ℕ → ℝ, (∑ x ∈ D, a x * d x) =
      t * (∑ x ∈ D, d x) + ∑ i ∈ I, f i * sc d (r i) := by
  obtain ⟨g,⟨ht,hx,hy,hz⟩,hg⟩ := normalized (rawCoef a)
  refine ⟨22*g 0, fun i => g i - (if i < 28 then g 0 else 0), ?_, ?_⟩
  · intro i hi
    simp only [seed, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> norm_num [ht,hx,hy,hz]
  · intro d
    simp only [sub_mul, sum_sub_distrib]
    rw [hg d, raw_sum, parent_sum]
    ring

end
end X3
