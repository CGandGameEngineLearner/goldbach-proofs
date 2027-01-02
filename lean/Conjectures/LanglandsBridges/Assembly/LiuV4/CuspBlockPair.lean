import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspIntrinsicInput
namespace LiuGlobalTransfer.Parabolic
open ICv
set_option maxHeartbeats 5000000
variable {I B : Type} [Fintype I] [DecidableEq I] [Field B]
theorem blockPair (p : ℕ) [Fact p.Prime] [CharP B p]
    (H : Subgroup (G I B)) (a : G I B) (e : I → ℤ) :
    ∃ Q N : Subgroup (G I B), Q ≤ H ∧ N ≤ H ∧
      ∀ x ∈ H, (x ∈ Q ↔ Upper e (a.inv*x.val*a.val)) ∧
        (x ∈ N ↔ Radical e (a.inv*x.val*a.val)) := by
  classical
  let : Algebra (ZMod p) B := ZMod.algebra _ _
  let ρ : G I B →* M I B := (Units.coeHom _).comp (MulAut.conj a⁻¹).toMonoidHom
  have hi : Function.Injective ρ := fun _ _ h => (MulAut.conj a⁻¹).injective (Units.ext h)
  have eq (x : G I B) : ρ x = a.inv*x.val*a.val := by
    change (a⁻¹*x*(a⁻¹)⁻¹).val = _
    rw [inv_inv]
    rfl
  let b := fun i => -e i
  let L : Subgroup (G I B) := {
    carrier := {x | Matrix.BlockTriangular (ρ x) b}
    one_mem' := by
      change Matrix.BlockTriangular (ρ 1) b
      rw [map_one]; exact Matrix.blockTriangular_one
    mul_mem' := by
      intro x y hx hy
      change Matrix.BlockTriangular (ρ (x*y)) b
      rw [map_mul]; exact Matrix.BlockTriangular.mul hx hy
    inv_mem' := by
      intro x hx
      change Matrix.BlockTriangular (ρ x) b at hx
      change Matrix.BlockTriangular (ρ x⁻¹) b
      let : Invertible (ρ x) := ⟨ρ x⁻¹, by rw [← map_mul,inv_mul_cancel,map_one],
        by rw [← map_mul,mul_inv_cancel,map_one]⟩
      have h : (ρ x)⁻¹ = ρ x⁻¹ := Matrix.inv_eq_left_inv (by rw [← map_mul,inv_mul_cancel,map_one])
      rw [← h]
      exact Matrix.blockTriangular_inv_of_blockTriangular hx }
  let R := averageGroup (commonAverage ρ e hi p)
    (by rw [map_one]; exact fun _ _ _ => rfl)
  refine ⟨H ⊓ L,H ⊓ R,inf_le_left,inf_le_left,?_⟩
  intro x hx
  rw [← eq]
  constructor
  · rw [Subgroup.mem_inf,and_iff_right hx]
    change Matrix.BlockTriangular (ρ x) b ↔ _
    exact ⟨fun h i j he => h (neg_lt_neg he),fun h i j he => h i j (neg_lt_neg_iff.mp he)⟩
  · rw [Subgroup.mem_inf,and_iff_right hx]
    rfl
#print axioms blockPair
end LiuGlobalTransfer.Parabolic
