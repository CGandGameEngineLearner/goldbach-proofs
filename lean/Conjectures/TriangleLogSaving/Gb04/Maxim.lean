import Conjectures.TriangleLogSaving.Gb04.Contacts

-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReedK

open scoped Topology

-- The two simultaneous contacts force rigidity at the maximum.
private theorem bound (m a b c u v : ℝ) (hm : 1000 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b + c + 2*u ≤ 1) (k : a + c + 2*v ≤ 1) :
    let r := (a+b+c)*(m+24)+u*(3*m+24)+v*(3*m+24)
    r ≤ (6*m+48)/2 ∧
    (r = (6*m+48)/2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 1/2 ∧ v = 1/2) := by
  intro r
  have hu : 0 ≤ 1/2-u := by linarith
  have hv : 0 ≤ 1/2-v := by linarith
  have hg : a+b+c ≤ 2*(1/2-u)+2*(1/2-v) := by linarith
  have hq : r + (1/2-u) + (1/2-v) ≤ (6*m+48)/2 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ m+24 by linarith),
      mul_nonneg (show 0 ≤ 3*m+24-2*(m+24)-1 by linarith) hu,
      mul_nonneg (show 0 ≤ 3*m+24-2*(m+24)-1 by linarith) hv]
  exact ⟨by linarith,fun h' => by refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith⟩

theorem maxim (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (g : Fin 5 → ℕ → ℝ)
   (law : ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔
      ∃ b : Fin 5 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * g i x))
   (hn : ∀ i, ∀ x ∈ E, 0 ≤ g i x)
   (h3 : ∃ x ∈ E, g 1 x = 1 ∧ g 2 x = 1 ∧ g 3 x = 2)
   (h4 : ∃ x ∈ E, g 0 x = 1 ∧ g 2 x = 1 ∧ g 4 x = 2)
   (B : Finset ℕ) (m : ℝ) (hm : 1000 ≤ m)
   (hw : ∀ i : Fin 5, (∑ x ∈ E ∩ B, g i x) = ![m+24,m+24,m+24,3*m+24,3*m+24] i)
   (u : ℕ → ℝ)
   (hv : (∀ x ∈ E, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * u x = 0)) :
   (∑ x ∈ E ∩ B, u x) ≤ (6*m+48)/2 ∧
   ((∑ x ∈ E ∩ B, u x) = (6*m+48)/2 → ∀ x ∈ E, u x = (g 3 x+g 4 x)/2) := by
  obtain ⟨b,hb,he⟩ := (law u (fun x hx => (hv.1 x hx).1)).mp hv.2
  have cap (x : ℕ) (hx : x ∈ E) : (∑ i, b i * g i x) ≤ 1 :=
    (he x hx).symm.trans_le (hv.1 x hx).2
  obtain ⟨x,hx,hx1,hx2,hx3⟩ := h3
  obtain ⟨y,hy,hy0,hy2,hy4⟩ := h4
  have c1 := cap x hx
  have c2 := cap y hy
  rw [Fin.sum_univ_five,hx1,hx2,hx3] at c1
  rw [Fin.sum_univ_five,hy0,hy2,hy4] at c2
  have a := bound m (b 0) (b 1) (b 2) (b 3) (b 4) hm (hb 0) (hb 1) (hb 2)
    (by linarith only [c1,mul_nonneg (hb 0) (hn 0 x hx),mul_nonneg (hb 4) (hn 4 x hx)])
    (by linarith only [c2,mul_nonneg (hb 1) (hn 1 y hy),mul_nonneg (hb 3) (hn 3 y hy)])
  have total : (∑ x ∈ E ∩ B, u x) =
      (b 0+b 1+b 2)*(m+24)+b 3*(3*m+24)+b 4*(3*m+24) := by
    calc
      _ = ∑ x ∈ E ∩ B, ∑ i, b i * g i x := sum_congr rfl fun z hz => he z (mem_inter.mp hz).1
      _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum, hw, Fin.sum_univ_five]
        norm_num
        ring
  rw [total]
  refine ⟨a.1,fun h z hz => ?_⟩
  obtain ⟨e0,e1,e2,e3,e4⟩ := a.2 h
  rw [he z hz,Fin.sum_univ_five,e0,e1,e2,e3,e4]
  ring

end ReedK
