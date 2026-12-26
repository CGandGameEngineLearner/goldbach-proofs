import Conjectures.TriangleLogSaving.Ov04.Fiber
import Conjectures.TriangleLogSaving.Ov04.Three

namespace OV04
open PairErasure Finset OV01
open scoped Classical

def FlipPair (X Y : ℕ → ℝ) (i j : ℕ) :=
  ∀ q ∈ I, lin X q ≠ lin Y q ↔ q = i ∨ q = j

private theorem same_between {w X Y : ℕ → ℝ} (sx : Same w X) (sy : Same w Y) :
    Same X Y := fun U hu => (sx U hu).symm.trans (sy U hu)

private theorem inside {w X Y : ℕ → ℝ} (px : Pos X) (py : Pos Y)
    (sx : Same w X) (sy : Same w Y) : dif X Y ⊆ variableSet w := by
  intro q hq
  obtain ⟨hq,d⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq,?_⟩
  by_cases xw : lin X q = lin w q
  · exact ⟨Y,py,sy,fun yw => d (xw.trans yw.symm)⟩
  exact ⟨X,px,sx,xw⟩

private theorem sign_change {x y z : ℝ} (h : x^2 = y^2) (g : x^2 = z^2) :
    y ≠ z ↔ (x ≠ y ∧ ¬ (x ≠ z)) ∨ (¬ (x ≠ y) ∧ x ≠ z) := by
  by_cases a : x = y
  · subst y
    simp
  by_cases b : x = z
  · subst z
    simp [a,Ne.symm a]
  have e : y = z := neg_inj.mp
    (((sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left a).symm.trans
      ((sq_eq_sq_iff_eq_or_eq_neg.mp g).resolve_left b))
  simp [e,b]

private theorem symm_dif {X Y Z : ℕ → ℝ} (s : Same X Y) (g : Same X Z) :
    ∀ q, q ∈ dif Y Z ↔ (q ∈ dif X Y ∧ q ∉ dif X Z) ∨ (q ∉ dif X Y ∧ q ∈ dif X Z) := by
  intro q
  by_cases hq : q ∈ I
  · simp only [dif,mem_filter,hq,true_and]
    have hm : row q ∈ M := mem_image_of_mem _ hq
    exact sign_change (s _ hm) (g _ hm)
  simp only [dif,mem_filter,hq,false_and,not_false_eq_true,true_and,or_self]

private theorem of_pair {X Y : ℕ → ℝ} {i j : ℕ} (h : dif X Y = {i,j}) :
    FlipPair X Y i j := by
  intro q hq
  have e : q ∈ dif X Y ↔ q = i ∨ q = j := by rw [h,mem_insert,mem_singleton]
  rw [dif,mem_filter,and_iff_right hq] at e
  exact e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem shape {w X Y Z : ℕ → ℝ} (pw : Pos w) (boundJ : (variableSet w).card ≤ 3)
    (px : Pos X) (py : Pos Y) (pz : Pos Z)
    (sx : Same w X) (sy : Same w Y) (sz : Same w Z)
    (xy : ¬ Equal X Y) (xz : ¬ Equal X Z) (yz : ¬ Equal Y Z) :
    ∃ i j k : ℕ, i ∈ fam ∧ j ∈ fam ∧ k ∈ fam ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      edge i k = true ∧ edge j k = true ∧ FlipPair X Y i j ∧ FlipPair X Z i k ∧
      FlipPair Y Z j k ∧ variableSet w = {i,j,k} := by
  have a := same_between sx sy
  have b := same_between sx sz
  have c := same_between sy sz
  have ca := two_or_three px py a xy
  have cb := two_or_three px pz b xz
  have cc := two_or_three py pz c yz
  obtain ⟨i,j,k,ij,ik,jk,ea,eb,ec,ej⟩ :=
    triangle boundJ (inside px py sx sy) (inside px pz sx sz) (inside py pz sy sz)
      (by omega) (by omega) (by omega) (symm_dif a b)
  have fa := pair_fam px py a xy (by rw [ea,card_pair ij])
  have fb := pair_fam px pz b xz (by rw [eb,card_pair ik])
  rw [ea,insert_subset_iff,singleton_subset_iff] at fa
  rw [eb,insert_subset_iff,singleton_subset_iff] at fb
  have meet := clique pw
  rw [ej] at meet
  exact ⟨i,j,k,fa.1,fa.2,fb.2,ij,ik,jk,
    meet i (by simp) k (by simp) ik,meet j (by simp) k (by simp) jk,
    of_pair ea,of_pair eb,of_pair ec,ej⟩

end OV04
