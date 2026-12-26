import Conjectures.TriangleLogSaving.Ov01.Realize

namespace OV01
open PairErasure Finset

private theorem check_cases {a : ℕ} (ha : a ∈ checks) : a = 171 ∨ a ∈ extra := by
  rw [checks,mem_Ico] at ha
  rw [extra,mem_Ico]
  omega

private theorem realize_int (y : ℕ → ℤ) (h : ∀ a ∈ checks, ∑ i ∈ I, z a i * y i = 0) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, lin d i ≠ 0 ↔ y i ≠ 0 := by
  obtain ⟨d,hd⟩ := realize (fun i => (y i : ℝ)) (by
    intro a ha
    exact_mod_cast h a ha)
  refine ⟨d,fun i hi => ?_⟩
  rw [hd i hi]
  exact_mod_cast (Iff.rfl : y i ≠ 0 ↔ y i ≠ 0)

set_option maxRecDepth 8192 in
private theorem first_nz : ∀ i ∈ fam, z 171 i ≠ 0 := by decide +kernel

theorem dir2 {i j : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hij : i < j) :
    ∃ d : ℕ → ℝ, ∀ u ∈ I, lin d u ≠ 0 ↔ u = i ∨ u = j := by
  let y := fun u => (if u = i then z 171 j else 0) + (if u = j then -z 171 i else 0)
  have hy : ∀ a ∈ checks, ∑ u ∈ I, z a u * y u = 0 := by
    intro a ha
    simp only [y,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',fam_sub hi,fam_sub hj,
      ite_true]
    rcases check_cases ha with rfl|he
    · ring
    rw [zeros a he i hi,zeros a he j hj]
    ring
  obtain ⟨d,hd⟩ := realize_int y hy
  refine ⟨d,fun u hu => (hd u hu).trans ?_⟩
  by_cases ui : u = i
  · simp [y,ui,hij.ne,first_nz _ hj]
  by_cases uj : u = j
  · simp [y,uj,hij.ne',first_nz _ hi]
  simp [y,ui,uj]

private theorem three_coeff {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i < j) (hjk : j < k) (x y w : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : ∀ a ∈ checks, z a i * x + z a j * y + z a k * w = 0) :
    ∃ d : ℕ → ℝ, ∀ u ∈ I, lin d u ≠ 0 ↔ u = i ∨ u = j ∨ u = k := by
  let v := fun u => (if u = i then x else 0) + (if u = j then y else 0) +
    (if u = k then w else 0)
  have hv : ∀ a ∈ checks, ∑ u ∈ I, z a u * v u = 0 := by
    intro a ha
    simp only [v,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',hi,hj,hk,ite_true]
    exact hz a ha
  obtain ⟨d,hd⟩ := realize_int v hv
  refine ⟨d,fun u hu => (hd u hu).trans ?_⟩
  have hik := hij.trans hjk
  by_cases ui : u = i
  · simp [v,ui,hij.ne,hik.ne,hx]
  by_cases uj : u = j
  · simp [v,uj,hij.ne',hjk.ne,hy]
  by_cases uk : u = k
  · simp [v,uk,hjk.ne',hik.ne',hw]
  simp [v,ui,uj,uk]

theorem dir3 {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hij : i < j)
    (hjk : j < k) (he : ∀ a ∈ extra, z a i = z a j)
    (ht : k ∈ fam ∨ ∀ a ∈ extra, z a j = z a k)
    (hn : z 171 i ≠ z 171 j ∧ z 171 i ≠ z 171 k ∧ z 171 j ≠ z 171 k ∧ z 171 k ≠ 0) :
    ∃ d : ℕ → ℝ, ∀ u ∈ I, lin d u ≠ 0 ↔ u = i ∨ u = j ∨ u = k := by
  obtain ⟨hij',hik',hjk',h0⟩ := hn
  rcases ht with hf|ht
  · refine three_coeff hi hj hk hij hjk (z 171 k) (-z 171 k) (z 171 j - z 171 i)
      h0 (neg_ne_zero.mpr h0) (sub_ne_zero.mpr hij'.symm) ?_
    intro a ha
    rcases check_cases ha with rfl|ha'
    · ring
    rw [he a ha',zeros a ha' _ hf]
    ring
  · refine three_coeff hi hj hk hij hjk (z 171 j - z 171 k)
      (z 171 k - z 171 i) (z 171 i - z 171 j)
      (sub_ne_zero.mpr hjk') (sub_ne_zero.mpr hik'.symm) (sub_ne_zero.mpr hij') ?_
    intro a ha
    rcases check_cases ha with rfl|ha'
    · ring
    rw [he a ha',ht a ha']
    ring

end OV01
