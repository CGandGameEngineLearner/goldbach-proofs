import Conjectures.TriangleLogSaving.Gh08.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

def row (x k : ℕ) := (pool x).filter fun w =>
  x ≤ k+w ∧ k+w < 2*x ∧ k+w ≤ 4*k ∧ 2*k < k+w

def axis (x H : ℕ) := (pool x).filter fun (v : ℕ) =>
  1/4 < (v:ℝ)/((x:ℝ)/H) ∧ (v:ℝ)/((x:ℝ)/H) ≤ 1

def tent (z : ℝ) := min (3*z) (2-z) - max z (1-z)

def ideal (x k : ℕ) := (pool x).filter fun (w : ℕ) =>
  max ((k:ℝ)/x) (1-(k:ℝ)/x) < (w:ℝ)/x ∧
  (w:ℝ)/x ≤ min (3*((k:ℝ)/x)) (2-(k:ℝ)/x)

theorem axis_eq {x H : ℕ} (hx : 0 < x) (hH : 0 < H) (v : ℕ) :
    (v:ℝ)/((x:ℝ)/H) = ((H*v:ℕ):ℝ)/x := by
  push_cast
  field_simp

theorem bounds {x H v : ℕ} (hx : 0 < x) (hH : 0 < H) (hv : v ∈ axis x H) :
    x < 4*(H*v) ∧ H*v ≤ x := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hv
  rw [axis_eq hx hH] at ha hb
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  rw [lt_div_iff₀ hp] at ha
  rw [div_le_iff₀ hp] at hb
  constructor
  · exact_mod_cast (by linarith : (x:ℝ) < 4*(↑(H*v):ℝ))
  · exact_mod_cast (by linarith : (↑(H*v):ℝ) ≤ x)

theorem ideal_err (x k : ℕ) (hx : 0 < x) :
    |((row x k).card:ℝ) - (ideal x k).card| ≤ 1 := by
  have hg (w : ℕ) : w ∈ ideal x k ↔
      w ∈ pool x ∧ k < w ∧ x < k+w ∧ w ≤ 3*k ∧ k+w ≤ 2*x := by
    have hp : (0:ℝ) < x := by exact_mod_cast hx
    simp only [ideal, mem_filter, max_lt_iff, le_min_iff]
    apply and_congr_right
    intro _
    rw [div_lt_div_iff_of_pos_right hp]
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩
      constructor
      · exact_mod_cast a
      have hb : (x:ℝ) < k+w := by field_simp at b; linarith
      have hd : (k:ℝ)+w ≤ 2*x := by field_simp at d; linarith
      have hc : (w:ℝ) ≤ 3*k := by field_simp at c; linarith
      exact ⟨by exact_mod_cast hb,by exact_mod_cast hc,by exact_mod_cast hd⟩
    · rintro ⟨a,b,c,d⟩
      have hb : (x:ℝ) < k+w := by exact_mod_cast b
      have hc : (w:ℝ) ≤ 3*k := by exact_mod_cast c
      have hd : (k:ℝ)+w ≤ 2*x := by exact_mod_cast d
      exact ⟨⟨by exact_mod_cast a, by field_simp;linarith⟩,by field_simp;linarith,
        by field_simp;linarith⟩
  have h1 : row x k ⊆ insert (x-k) (ideal x k) := by
    intro w hw
    rw [mem_insert,hg]
    simp only [row,mem_filter] at hw
    by_cases hw' : w = x-k
    · exact .inl hw'
    exact .inr ⟨hw.1,by omega,by omega,by omega,by omega⟩
  have h2 : ideal x k ⊆ insert (2*x-k) (row x k) := by
    intro w hw
    rw [hg] at hw
    simp only [row,mem_insert,mem_filter]
    by_cases hw' : w = 2*x-k
    · exact .inl hw'
    exact .inr ⟨hw.1,by omega,by omega,by omega,by omega⟩
  have hh := (card_le_card h1).trans (card_insert_le _ _)
  have hi := (card_le_card h2).trans (card_insert_le _ _)
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

end AreaH
