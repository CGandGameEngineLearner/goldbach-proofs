
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Regression

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open Local LanglandsGroups.EndoscopyLGroup.Tree MatrixOrbital RankOne
variable {F : Type} [Field F] {E : UnramifiedQuad F} {q : ℕ}

/-- Two independent computations for each regular integral norm-one
element. Measures are normalized so that the vertex stabilizer and
elliptic torus both have volume one. -/
theorem matching (D : Digits E q) (z : RegularElement E)
    (R : IntegralModel z) (hq : 1 < q) (m : ℕ) :
    let O := orbitalSum D z 1 m
    let O' := orbitalSum D z (RegularElement.other E) m
    O + O' = (if m = 0 then 1 + ((q:ℤ)+1) * ∑ i ∈ Finset.range z.k, (q:ℤ)^i
      else ((q:ℤ)+1)*(q:ℤ)^(z.k+m-1)) ∧
    ((-1:ℂ)^z.k / (q:ℂ)^z.k) * ((O:ℂ) - O') = horospherical q m (-1) := by
  dsimp only
  constructor
  · rw [stable_count D z R]
    cases m with
    | zero => simp [stable_unit]
    | succ m => simp [stable_shell,← Nat.add_assoc]
  · rw [← factor,MatrixOrbital.transfer D z R hq,satake_from_counts q m hq]
    rfl

/-- Compact endoscopic orbital evaluation, with linearity for arbitrary
finite support on the characteristic functions of the double cosets. -/
theorem full_spherical (D : Digits E q) (z : RegularElement E)
    (R : IntegralModel z) (hq : 1 < q) (S : Finset ℕ) (f : ℕ → ℂ) :
    delta q z.k * (∑ m ∈ S, f m * ((orbitalSum D z 1 m : ℂ) -
      orbitalSum D z (RegularElement.other E) m)) =
    RankOne.transfer (∑ m ∈ S, f m • basis q m) := by
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_left_comm,MatrixOrbital.transfer D z R hq,map_smul,smul_eq_mul]

end LanglandsGroups.EndoscopyLGroup
