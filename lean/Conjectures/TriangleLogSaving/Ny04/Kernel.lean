import Conjectures.TriangleLogSaving.Ny04.Report
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace XFour
open Finset

lemma deficient (a b c d e : Fin 4 → ℝ) :
    ∃ u v s t w : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ w ≠ 0) ∧
      ∀ r, a r * u + b r * v + c r * s + d r * t + e r * w = 0 := by
  let F : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := {
    toFun := fun x r => a r * x 0 + b r * x 1 + c r * x 2 + d r * x 3 + e r * x 4
    map_add' := by intros; funext r; simp only [Pi.add_apply]; ring
    map_smul' := by intros; funext r; simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul]; ring }
  have no : ¬ Function.Injective F := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi,Fintype.card_fin] at le
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at no
  push Not at no
  obtain ⟨x,hx,hn⟩ := no
  refine ⟨x 0,x 1,x 2,x 3,x 4,?_,fun r => congrFun hx r⟩
  by_contra! h
  apply hn
  funext i
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

noncomputable def row4 (x : ℕ) (a : Fin 4) : ℝ :=
  if a.val = 0 then (if ∀ z ∈ range 5, adj (171+z) x = 0 then 0 else 1)
  else (adj (175 + a.val) x : ℝ)

lemma relation_of {p q i j k : ℕ}
    (h : (∃ l, oneColor l {p,q,i,j,k}) ∨ (∃ u v s t w, relation p q i j k u v s t w)) :
    ∃ u v s t w : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ w ≠ 0) ∧
      ∀ a ∈ range 8, (adj (171+a) p : ℝ) * u + (adj (171+a) q : ℝ) * v +
        (adj (171+a) i : ℝ) * s + (adj (171+a) j : ℝ) * t +
        (adj (171+a) k : ℝ) * w = 0 := by
  rcases h with ⟨l,h⟩ | ⟨u,v,s,t,w,h1,h2⟩
  · obtain ⟨u,v,s,t,w,hn,hf⟩ := deficient (row4 p) (row4 q) (row4 i) (row4 j) (row4 k)
    refine ⟨u,v,s,t,w,hn,?_⟩
    intro a ha
    by_cases h5 : a < 5
    · have rt (x : ℕ) (hx : x ∈ ({p,q,i,j,k} : Finset ℕ)) :
          (adj (171+a) x : ℝ) = (adj (171+a) l : ℝ) * row4 x 0 := by
        simp only [row4, Fin.val_zero, ite_true]
        split
        · rename_i hz
          rw [hz a (mem_range.mpr h5),Int.cast_zero,mul_zero]
        · rename_i hnz
          rw [(Or.resolve_left (h x hx) hnz) a (mem_range.mpr h5),mul_one]
      rw [rt p (by simp),rt q (by simp),rt i (by simp),rt j (by simp),rt k (by simp)]
      linear_combination (adj (171+a) l : ℝ) * hf 0
    · have h8 := mem_range.mp ha
      let b : Fin 4 := ⟨a-4,by omega⟩
      have bp : b.val ≠ 0 := by dsimp [b]; omega
      have be : 175 + b.val = 171 + a := by dsimp [b]; omega
      simpa only [row4, ite_eq_right bp, be] using hf b
  · refine ⟨u,v,s,t,w,Or.inl (Int.cast_ne_zero.mpr h1),?_⟩
    intro a ha
    exact_mod_cast h2 a ha

end XFour
