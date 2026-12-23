import Conjectures.Bsd.LfunctionRational.Part12
import Mathlib.RingTheory.RootsOfUnity.Complex

-- Uses accepted rank-circuit period, grid, and Hamel interfaces.
-- Source: openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma adequate_grid_roots {E : Base} {k : ℕ} {S : Subfield ℂ} (A : Adequate E k S)
    {ξ : ℂ} (hξ : ξ ^ ((fullLevel E k)^2*2) = 1) : ξ ∈ S := by
  let n := fullLevel E k
  have hn : 0 < n := by
    dsimp [n,fullLevel]
    exact mul_pos (by decide) (pow_pos (pow_pos E.ell.property.pos _) _)
  letI : NeZero n := ⟨hn.ne'⟩
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let z := Z.frac n (Z.mk 1 0)
  let w := Z.frac n (Z.mk 0 1)
  have hzmul : n • z = Z.mk 1 0 := Z.nsmul_frac n _
  have hwmul : n • w = Z.mk 0 1 := Z.nsmul_frac n _
  have hz : pr z ∈ grid n := by
    rw [mem_grid,← map_nsmul,hzmul]
    simpa using (period 1 0)
  have hw : pr w ∈ grid n := by
    rw [mem_grid,← map_nsmul,hwmul]
    simpa using (period 0 1)
  have hz' : pr z ∈ E.level n := by
    change n • pr z ∈ E.seed
    rw [mem_grid.mp hz]
    exact zero_mem _
  have hw' : pr w ∈ E.level n := by
    change n • pr w ∈ E.seed
    rw [mem_grid.mp hw]
    exact zero_mem _
  have zu : Z.u z = 1/(n:ℝ) := by
    have h := congrArg Z.u hzmul
    simp only [map_nsmul,nsmul_eq_mul,Z.u_mk] at h
    apply (eq_div_iff hnR).mpr
    rw [mul_comm]
    exact h
  have zv : Z.v z = 0 := by
    have h := congrArg Z.v hzmul
    simp only [map_nsmul,nsmul_eq_mul,Z.v_mk] at h
    exact (mul_eq_zero.mp h).resolve_left hnR
  have wu : Z.u w = 0 := by
    have h := congrArg Z.u hwmul
    simp only [map_nsmul,nsmul_eq_mul,Z.u_mk] at h
    exact (mul_eq_zero.mp h).resolve_left hnR
  have wv : Z.v w = 1/(n:ℝ) := by
    have h := congrArg Z.v hwmul
    simp only [map_nsmul,nsmul_eq_mul,Z.v_mk] at h
    apply (eq_div_iff hnR).mpr
    rw [mul_comm]
    exact h
  have harea : Z.area z w = (1/(n:ℝ))^2 := by
    simp [Z.area,zu,zv,wu,wv,pow_two]
  have harg : (((1/(n:ℝ))^2:ℝ):ℂ)*((Real.pi:ℂ)*Complex.I) =
      2*(Real.pi:ℂ)*Complex.I / ((n^2*2:ℕ):ℂ) := by
    push_cast
    field_simp [hnC] <;> ring
  have hphase : phase z w = Complex.exp (2*(Real.pi:ℂ)*Complex.I / ((n^2*2:ℕ):ℂ)) := by
    rw [phase_def,bar_grid hn.ne' hz,bar_grid hn.ne' hw,harea]
    change Complex.exp ((((1/(n:ℝ))^2:ℝ):ℂ)*((Real.pi:ℂ)*Complex.I)) = _
    rw [harg]
  have hN : n^2*2 ≠ 0 := (Nat.mul_pos (pow_pos hn _) (by decide)).ne'
  have hprim : IsPrimitiveRoot (phase z w) (n^2*2) := by
    rw [hphase]
    exact Complex.isPrimitiveRoot_exp _ hN
  have hm : phase z w ∈ S := A.phase z w hz' hw'
  letI : NeZero (n^2*2) := ⟨hN⟩
  change ξ ^ (n^2*2) = 1 at hξ
  obtain ⟨i,_,hi⟩ := hprim.eq_pow_of_pow_eq_one hξ
  rw [← hi]
  exact S.pow_mem hm i

end OAI.NumberTheory.RankCircuits.EC
