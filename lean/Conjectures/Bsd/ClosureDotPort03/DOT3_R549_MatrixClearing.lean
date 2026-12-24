import Conjectures.Goldbach.BsdClosureExportTowerV2
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower
open scoped Quaternion
theorem rat_scale_R544 (q : ℚ) : q.den • (q : Quaternion ℝ) = (q.num : Quaternion ℝ) := by
  simpa only [nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
    using congrArg (fun r : ℚ => (r : Quaternion ℝ)) (Rat.den_mul_eq_num q)
theorem scalar_clear_R544 (a : Color) {x : Quaternion ℝ} (hx : x ∈ Color.coeff a) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ Color.intCoeff True a := by
  cases a with
  | E =>
    obtain ⟨q,rfl⟩ := mem_qRat.mp hx
    refine ⟨q.den,Nat.pos_of_ne_zero q.den_ne_zero,?_⟩
    rw [Color.intCoeff_E,rat_scale_R544]
    exact intCast_mem _ _
  | M =>
    obtain ⟨p,q,rfl⟩ := mem_qRatI.mp hx
    have hp : p.den • (p : Quaternion ℝ) ∈ qIntI := by
      rw [rat_scale_R544]
      exact intCast_mem _ _
    have hq : q.den • (q : Quaternion ℝ) ∈ qIntI := by
      rw [rat_scale_R544]
      exact intCast_mem _ _
    have hP : (p.den*q.den) • (p : Quaternion ℝ) ∈ qIntI := by
      rw [mul_comm,mul_smul]
      exact nsmul_mem hp _
    have hQ : (p.den*q.den) • (q : Quaternion ℝ) ∈ qIntI := by
      rw [mul_smul]
      exact nsmul_mem hq _
    refine ⟨p.den*q.den,Nat.mul_pos (Nat.pos_of_ne_zero p.den_ne_zero) (Nat.pos_of_ne_zero q.den_ne_zero),?_⟩
    have ee : (p.den*q.den) • ((p : Quaternion ℝ) + (q : Quaternion ℝ) * qi) =
        (p.den*q.den) • (p : Quaternion ℝ) + ((p.den*q.den) • (q : Quaternion ℝ)) * qi := by
      simp only [nsmul_eq_mul,mul_add,mul_assoc]
    rw [Color.intCoeff_true_M,ee]
    exact add_mem hP (mul_mem hQ qi_mem_qIntI)
theorem common_clear_R543 {ι : Type} (s : Finset ι) (x : ι → Quaternion ℝ) (K : ι → QSubring)
    (h : ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ n • x i ∈ K i) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, n • x i ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Nat.one_pos,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm,hmi⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨n,hn,hns⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨m*n,Nat.mul_pos hm hn,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [mul_comm,mul_smul]
      exact nsmul_mem hmi _
    · rw [mul_smul]
      exact nsmul_mem (hns j hj) _
theorem matrix_clear_R543 {ι κ : Type} {P : QMat ι κ} {c : ι → Color} {d : κ → Color}
    (h : P.Graded Color.coeff c d)
    (scalar : ∀ i j, ∃ n : ℕ, 0 < n ∧ n • P i j ∈ Color.intCoeff True (c i)) :
    ∃ n : ℕ, 0 < n ∧ (n • P).Integral True c d := by
  classical
  obtain ⟨s,t,hst⟩ := P.isFinite
  obtain ⟨n,hn,he⟩ := common_clear_R543 (s ×ˢ t) (fun ij => P ij.1 ij.2)
    (fun ij => Color.intCoeff True (c ij.1)) (fun ij _ => scalar ij.1 ij.2)
  refine ⟨n,hn,(h.nsmul n).color,fun i j => ?_⟩
  rw [QMat.nsmul_apply]
  by_cases hz : P i j = 0
  · simp [hz]
  · exact he (i,j) (Finset.mem_product.mpr (hst hz))
theorem matrix_integral_clears_R549 {ι κ : Type} {P : QMat ι κ} {c : ι → Color} {d : κ → Color}
    (h : P.Graded Color.coeff c d) : ∃ n : ℕ, 0 < n ∧ (n • P).Integral True c d :=
  matrix_clear_R543 h (fun i j => scalar_clear_R544 (c i) (h.mem i j))
end Dot3Private
