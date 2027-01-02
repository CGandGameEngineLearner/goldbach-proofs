import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeTorusClosed
namespace LiuGlobalTransfer.Prime.Torus
open ICv Parabolic.Hull
set_option maxHeartbeats 5000000
variable {r : ℕ} {B : Type} [Field B]

noncomputable def line (k : Fin r) (t : Bˣ) : U (r+1) B :=
  embed (fun j => if j = k then t else 1)

theorem axis (k : Fin r) : Path (line (B:=B) k) := by
  constructor
  · unfold line
    simp
    exact map_one embed
  · rintro ⟨b,i,j⟩
    by_cases eq : i = j
    · subst j
      by_cases h : i = k.succ
      · subst i
        cases b
        · refine ⟨1,1,fun t => ?_⟩
          change t.val ^ 1 * Matrix.diagonal (diag ((fun j => if j = k then t else 1)⁻¹)) k.succ k.succ = _
          simp [diag]
        · refine ⟨0,Polynomial.X,fun t => ?_⟩
          change t.val ^ 0 * Matrix.diagonal (diag (fun j => if j = k then t else 1)) k.succ k.succ = _
          simp [diag]
      · refine ⟨0,1,fun t => ?_⟩
        have ne (z : Bˣ) : diag (fun j => if j = k then z else 1) i = 1 := by
          cases i using Fin.cases with
          | zero => simp [diag]
          | succ l =>
            have lk : l ≠ k := fun e => h (congrArg Fin.succ e)
            simp [diag,lk]
        cases b
        · change t.val ^ 0 * Matrix.diagonal (diag ((fun j => if j = k then t else 1)⁻¹)) i i = _
          have e : (fun j => if j = k then t else 1)⁻¹ = (fun j => if j = k then t⁻¹ else 1) := by
            funext j
            by_cases hj : j = k <;> simp [hj]
          rw [e,Matrix.diagonal_apply_eq,ne]
          simp
        · change t.val ^ 0 * Matrix.diagonal (diag (fun j => if j = k then t else 1)) i i = _
          rw [Matrix.diagonal_apply_eq,ne]
          simp
    · refine ⟨0,0,fun t => ?_⟩
      have z : coord (line k t) (b,i,j) = 0 := by
        cases b <;> exact Matrix.diagonal_apply_ne _ eq
      rw [z,mul_zero,Polynomial.eval₂_zero]

theorem generatedRange :
    generated (Set.range (line (B:=B) (r:=r))) = embed.range := by
  apply le_antisymm
  · intro x hx
    change x ∈ Submonoid.closure _ at hx
    induction hx using Submonoid.closure_induction_left with
    | one => exact embed.range.one_mem
    | mul_left a ha b _ ih =>
      apply embed.range.mul_mem _ ih
      obtain ⟨_,⟨k,rfl⟩,⟨t,ht⟩|⟨t,ht⟩⟩ := ha
      · exact ⟨_,ht⟩
      · exact (embed.range.inv_mem_iff).mp ⟨_,ht⟩
  · rintro _ ⟨t,rfl⟩
    let f := fun k j : Fin r => if j = k then t k else 1
    have e : ∏ k, f k = t := by
      funext j
      simp [Finset.prod_apply,f]
    let D := generated (Set.range (line (B:=B) (r:=r)))
    have h (s : Finset (Fin r)) : embed (∏ k ∈ s, f k) ∈ D := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty,map_one]; exact D.one_mem
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk,map_mul]
        exact D.mul_mem (pointMem (Set.mem_range_self k) ⟨t k,rfl⟩) ih
    simpa only [e] using h Finset.univ

theorem closedGenerated :
    close (generated (Set.range (line (B:=B) (r:=r)))) = embed.range := by
  rw [generatedRange]
  exact le_antisymm (close_le le_rfl closedRange) fun _ hx => incl hx
#print axioms axis
#print axioms closedGenerated
end LiuGlobalTransfer.Prime.Torus
