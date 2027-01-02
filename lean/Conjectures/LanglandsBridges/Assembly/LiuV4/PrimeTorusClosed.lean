import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeTorusMatrix
namespace LiuGlobalTransfer.Prime.Torus
open ICv Parabolic.Hull MvPolynomial
set_option maxHeartbeats 5000000
variable {r : ℕ} {B : Type} [Field B]

theorem range_of_entries (x : U (r+1) B) (one : x.val 0 0 = 1)
    (zero : ∀ i j, i ≠ j → x.val i j = 0) : x ∈ embed.range := by
  have ne (i : Fin (r+1)) : x.val i i ≠ 0 := by
    intro h
    have row (j) : x.val i j = 0 := by
      by_cases hj : i = j
      · rwa [← hj]
      exact zero i j hj
    have q := congrFun (congrFun x.val_inv i) i
    simp [Matrix.mul_apply,row] at q
  let t : Fin r → Bˣ := fun i => Units.mk0 _ (ne i.succ)
  refine ⟨t,Units.ext ?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    change Matrix.diagonal (diag t) i i = _
    rw [Matrix.diagonal_apply_eq]
    cases i using Fin.cases <;> simp [diag,t,one]
  · rw [off t i j h,zero i j h]

theorem closedRange : Closed (embed.range : Subgroup (U (r+1) B)) := by
  intro x hx
  apply range_of_entries
  · have h := hx (X (true,0,0) - 1) (by
      rintro _ ⟨t,rfl⟩
      rw [map_sub,eval_X,map_one]
      exact sub_eq_zero.mpr (first t))
    rw [map_sub,eval_X,map_one] at h
    exact sub_eq_zero.mp h
  · intro i j ne
    have h := hx (X (true,i,j)) (by
      rintro _ ⟨t,rfl⟩
      rw [eval_X]
      exact off t i j ne)
    rw [eval_X] at h
    exact h

theorem noUnipotent (N : Subgroup (embed.range : Subgroup (U (r+1) B)))
    (unip : ∀ g ∈ N, (g.val.val-1)^(r+1) = 0) : N = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨t,ht⟩ := g.property
  have z := unip g hg
  rw [← ht] at z
  change (Matrix.diagonal (diag t) - 1)^(r+1) = 0 at z
  have sub : Matrix.diagonal (diag t) - 1 = Matrix.diagonal (fun i => diag t i - 1) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [sub,Matrix.diagonal_pow] at z
  have one : diag t = fun _ => 1 := by
    funext i
    have h := congrFun (congrFun z i) i
    rw [Matrix.diagonal_apply_eq,Matrix.zero_apply] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  change g = 1
  apply Subtype.ext
  rw [← ht]
  exact Units.ext (by change Matrix.diagonal (diag t) = 1; rw [one,Matrix.diagonal_one])
#print axioms closedRange
#print axioms noUnipotent
end LiuGlobalTransfer.Prime.Torus
