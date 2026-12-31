
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SpinCover

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Spin
open Matrix ClassicalGroups

def mat (g : SO₄) : M := g.val.val

theorem preserve (g : SO₄) (i j : Fin 4) :
    mat g 0 i * mat g 3 j - mat g 1 i * mat g 2 j -
      mat g 2 i * mat g 1 j + mat g 3 i * mat g 0 j = orth i j :=
  (pairing (mat g) i j).symm.trans (congrFun (congrFun g.property.1 i) j)

theorem null (g : SO₄) (i : Fin 4) :
    mat g 0 i * mat g 3 i = mat g 1 i * mat g 2 i := by
  have h := preserve g i i
  rw [show orth i i = 0 by fin_cases i <;> rfl] at h
  linear_combination h / 2

def Fixed (g : SO₄) (j : Fin 4) := ∀ i, mat g i j = (1 : M) i j

theorem reduce (g h : SO₄) (j : Fin 4) (e : ∀ i, mat g i j = mat h i j) :
    Fixed (h⁻¹*g) j := by
  intro i
  change (mat h⁻¹ * mat g) i j = _
  have a : mat h⁻¹ * mat h = 1 := h.val.inv_val
  rw [← a]
  simp only [Matrix.mul_apply,e]

theorem lift_back (g : SO₄) (x : S × S) (h : (cover x)⁻¹ * g ∈ cover.range) :
    g ∈ cover.range := by
  simpa using cover.range.mul_mem (show cover x ∈ cover.range from ⟨x,rfl⟩) h

theorem nonzero (g : SO₄) :
    mat g 0 0 ≠ 0 ∨ mat g 1 0 ≠ 0 ∨ mat g 2 0 ≠ 0 ∨ mat g 3 0 ≠ 0 := by
  by_contra! h
  have e := preserve g 0 3
  simp [h.1,h.2.1,h.2.2.1,h.2.2.2,orth] at e

theorem factor {a b c d : ℂ} (e : a*d = b*c) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    ∃ x y u v : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ (u ≠ 0 ∨ v ≠ 0) ∧
      x*u = a ∧ x*v = b ∧ y*u = c ∧ y*v = d := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp at h
      exact ⟨0,1,c,d,Or.inr one_ne_zero,h,zero_mul _,zero_mul _,one_mul _,one_mul _⟩
    · rw [zero_mul,eq_comm] at e
      have hc := (mul_eq_zero.mp e).resolve_left hb
      subst c
      exact ⟨b,d,0,1,Or.inl hb,Or.inr one_ne_zero,mul_zero _,mul_one _,mul_zero _,mul_one _⟩
  · refine ⟨a,c,1,b/a,Or.inl ha,Or.inl one_ne_zero,mul_one _,mul_div_cancel₀ _ ha,
      mul_one _,?_⟩
    rw [← mul_div_assoc,div_eq_iff ha,mul_comm c,← e,mul_comm]

theorem firstColumn {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g : S, g.val 0 0 = x ∧ g.val 1 0 = y := by
  rcases h with h|h
  · exact ⟨⟨!![x,0;y,x⁻¹],by simp [det_fin_two,h]⟩,rfl,rfl⟩
  · exact ⟨⟨!![x,-y⁻¹;y,0],by simp [det_fin_two,h]⟩,rfl,rfl⟩

theorem firstStep (g : SO₄) : ∃ x, Fixed ((cover x)⁻¹*g) 0 := by
  obtain ⟨a,b,c,d,ha,hc,p,q,r,s⟩ := factor (null g 0) (nonzero g)
  obtain ⟨A,e,f⟩ := firstColumn ha
  obtain ⟨B,u,v⟩ := firstColumn hc
  refine ⟨(A,B),reduce _ _ _ ?_⟩
  intro i
  change mat g i 0 = (prod (A,B)).val i 0
  rw [entry]
  fin_cases i <;> simp [row,col,e,f,u,v,p,q,r,s]

def upper (t : ℂ) : S := ⟨!![1,t;0,1],by simp [det_fin_two]⟩

theorem row_last (g : SO₄) (h : Fixed g 0) (j : Fin 4) :
    mat g 3 j = orth 0 j := by
  have e := preserve g 0 j
  simpa [h 0,h 1,h 2,h 3] using e

theorem row_first (g : SO₄) (h : Fixed g 3) (j : Fin 4) :
    mat g 0 j = orth 3 j := by
  have e := preserve g 3 j
  simpa [h 0,h 1,h 2,h 3] using e

theorem secondStep (g : SO₄) (h : Fixed g 0) :
    ∃ x, Fixed ((cover x)⁻¹*g) 0 ∧ Fixed ((cover x)⁻¹*g) 3 := by
  have d : mat g 3 3 = 1 := row_last g h 3
  have e := null g 3
  rw [d,mul_one] at e
  let x := (upper (mat g 1 3),upper (mat g 2 3))
  refine ⟨x,reduce _ _ _ ?_,reduce _ _ _ ?_⟩
  · intro i
    rw [h i]
    change _ = (prod x).val i 0
    rw [entry]
    fin_cases i <;> simp [row,col,x,upper]
    rfl
  · intro i
    change _ = (prod x).val i 3
    rw [entry]
    fin_cases i <;> simp [row,col,x,upper,d,e]

end Spin

end LanglandsGroups.EndoscopyLGroup
