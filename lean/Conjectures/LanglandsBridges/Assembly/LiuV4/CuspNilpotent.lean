import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspAdeleRadical
namespace LiuGlobalTransfer.Parabolic
open scoped commutatorElement
set_option maxHeartbeats 6000000
variable {I R A : Type} [Fintype I] [DecidableEq I] [CommRing R] [Group A]
def Band (e : I → ℤ) (d : ℤ) (x : Matrix I I R) := ∀ i j, e i - e j < d → x i j = 0

theorem bandMul {e : I → ℤ} {d f : ℤ} {x y : Matrix I I R}
    (hx : Band e d x) (hy : Band e f y) : Band e (d+f) (x*y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases q : e i - e k < d
  · rw [hx i k q,zero_mul]
  rw [hy k j (by omega),mul_zero]

theorem bandComm (ρ : A →* Matrix I I R) (e : I → ℤ)
    (hr : ∀ a, Radical e (ρ a)) (a b : A) (d : ℤ)
    (ha : Band e d (ρ a - 1)) : Band e (d+1) (ρ ⁅a,b⁆ - 1) := by
  have hb : Band e 1 (ρ b - 1) := by
    intro i j h
    rw [Matrix.sub_apply,hr b i j (by omega),sub_self]
  have hc : Band e 0 (ρ (a⁻¹*b⁻¹)) := by
    intro i j h
    have ne : i ≠ j := by rintro rfl; omega
    rw [hr _ i j (by omega),Matrix.one_apply_ne ne]
  have hd : Band e (d+1) ((ρ a-1)*(ρ b-1)-(ρ b-1)*(ρ a-1)) := by
    intro i j h
    rw [Matrix.sub_apply,bandMul ha hb i j h,bandMul hb ha i j (by omega),sub_self]
  have eq : ρ ⁅a,b⁆ - 1 = ((ρ a-1)*(ρ b-1)-(ρ b-1)*(ρ a-1))*ρ (a⁻¹*b⁻¹) := by
    have t : (ρ a-1)*(ρ b-1)-(ρ b-1)*(ρ a-1) = ρ (a*b)-ρ (b*a) := by
      rw [map_mul,map_mul]
      noncomm_ring
    rw [t,sub_mul,← map_mul,← map_mul,show b*a*(a⁻¹*b⁻¹)=1 by group,map_one,
      commutatorElement_def,mul_assoc (a*b)]
  rw [eq]
  simpa using bandMul hd hc

theorem nilpotentPlaces {P : Type} {L : P → Type} [∀ v, CommRing (L v)]
    (w : ∀ v, A →* Matrix I I (L v))
    (hi : ∀ x y, (∀ v, w v x = w v y) → x = y) (e : I → ℤ)
    (hr : ∀ a v, Radical e (w v a)) : Group.IsNilpotent A := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun ij : I × I => e ij.1 - e ij.2)).bddAbove
  have bound (i j : I) : e i - e j ≤ m := hm ⟨(i,j),rfl⟩
  have step (n : ℕ) (a : A) (h : ∀ v, Band e (m+1-n) (w v a - 1)) :
      a ∈ Subgroup.upperCentralSeries A n := by
    induction n generalizing a with
    | zero =>
      have t : a = 1 := by
        apply hi
        intro v
        rw [map_one,← sub_eq_zero]
        exact Matrix.ext fun i j => h v i j (by have := bound i j; omega)
      rw [t]
      exact Subgroup.one_mem _
    | succ n ih =>
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro b
      apply ih
      intro v
      convert bandComm (w v) e (fun x => hr x v) a b _ (h v) using 1
      omega
  refine ⟨m.toNat,top_unique ?_⟩
  intro a _
  apply step
  intro v i j h
  rw [Matrix.sub_apply,hr a v i j (by omega),sub_self]
#print axioms nilpotentPlaces
end LiuGlobalTransfer.Parabolic
