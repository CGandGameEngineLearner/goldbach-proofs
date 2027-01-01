import Mathlib

namespace TSModel

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev GLtop (R : Type) [Field R] := ↥(⊤ : Subgroup (Mat R)ˣ)

variable {R : Type} [Field R]

def shear (x : R) : GLtop R :=
  ⟨⟨!![1,x;0,1], !![1,-x;0,1],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]⟩,
    Subgroup.mem_top _⟩

def swap : GLtop R :=
  ⟨⟨!![0,1;1,0], !![0,1;1,0],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]⟩,
    Subgroup.mem_top _⟩

set_option maxHeartbeats 400000 in
theorem normalGL (N : Subgroup (GLtop R)) (hn : N.Normal)
    (h : ∀ g ∈ N, (g.val.val-1)^2 = 0) : N = ⊥ := by
  have tr (g : GLtop R) (hg : g ∈ N) : g.val.val.trace = (1 : Mat R).trace := by
    apply sub_eq_zero.mp
    rw [← Matrix.trace_sub]
    exact (Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent (g.val.val - 1) from
      ⟨2,h g hg⟩)).eq_zero
  have lower (g : GLtop R) (hg : g ∈ N) : g.val.val 1 0 = 0 := by
    have he := (tr _ (N.mul_mem hg hg)).trans
      (tr _ (N.mul_mem hg (hn.conj_mem g hg (shear 1)))).symm
    let A := g.val.val
    change (A*A).trace = (A * (!![(1:R),1;0,1] * A * !![(1:R),-1;0,1])).trace at he
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at he
    simp at he
    change A 1 0 = 0
    apply sq_eq_zero_iff.mp
    linear_combination he
  apply bot_unique
  intro g hg
  have h₁ := lower g hg
  have h₂ := lower _ (hn.conj_mem g hg swap)
  let A := g.val.val
  change (!![(0:R),1;1,0] * A * !![(0:R),1;1,0]) 1 0 = 0 at h₂
  simp only [Matrix.mul_apply,Fin.sum_univ_two,A] at h₂
  simp at h₂
  have hd (i : Fin 2) : g.val.val i i = 1 := by
    have he := congrArg (fun M : Mat R => M i i) (h g hg)
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    fin_cases i <;>
      simpa [pow_two,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,h₁,h₂] using he
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Units.ext
  change g.val.val = (1 : Mat R)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,hd,Matrix.one_apply]

end TSModel
