import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCubic

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open WeierstrassCurve.Affine

variable (W : WeierstrassCurve ℝ)

def Right (r : ℝ) : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => r ≤ x

section
variable [W.IsShortNF]

lemma equation {x y : ℝ} :
    W.toAffine.Equation x y ↔ y^2 = F W.a₄ W.a₆ x := by
  simp [equation_iff,toAffine,F,a₁_of_isShortNF,a₂_of_isShortNF,a₃_of_isShortNF]

lemma nY (x y : ℝ) : W.toAffine.negY x y = -y := by
  simp [negY,toAffine,a₁_of_isShortNF,a₃_of_isShortNF]

lemma twice {x y : ℝ} (h : W.toAffine.Nonsingular x y) (hy : y ≠ W.toAffine.negY x y) :
    ∃ u v : ℝ, ∃ h' : W.toAffine.Nonsingular u v,
      2 • Point.some x y h = Point.some u v h' ∧ u = N W.a₄ W.a₆ x / (4*F W.a₄ W.a₆ x) := by
  rw [two_smul,Point.add_self_of_Y_ne hy]
  refine ⟨_,_,_,rfl,?_⟩
  rw [addX_self_of_Y_ne h.1 hy]
  unfold toAffine
  rw [b₂_of_isShortNF,b₄_of_isShortNF,b₆_of_isShortNF,b₈_of_isShortNF]
  unfold N F
  congr 1 <;> ring

lemma into_right {r : ℝ} (hr : F W.a₄ W.a₆ r = 0) (P : W.toAffine.Point) :
    Right W r (2 • P) := by
  cases P with
  | zero => trivial
  | some x y h =>
    by_cases hy : y = W.toAffine.negY x y
    · rw [two_smul,Point.add_self_of_Y_eq hy];trivial
    obtain ⟨u,v,h',e,hx⟩ := twice W h hy
    rw [e,Right,hx]
    have hp : 0 < F W.a₄ W.a₆ x := by
      rw [← (equation W).mp h.1]
      rw [nY] at hy
      exact sq_pos_of_ne_zero (by intro hz;rw [hz,neg_zero] at hy;exact hy rfl)
    rw [le_div_iff₀ (by positivity),← sub_nonneg,identity hr]
    exact sq_nonneg _

variable [W.IsElliptic]

lemma half {r : ℝ} (hr : F W.a₄ W.a₆ r = 0) (hp : 0 < 3*r^2+W.a₄)
    (h : ∀ x, r < x → 0 < F W.a₄ W.a₆ x)
    (P : W.toAffine.Point) (hP : Right W r P) :
    ∃ Q, Right W r Q ∧ 2 • Q = P := by
  cases P with
  | zero => exact ⟨0,trivial,by rw [two_smul,zero_add];rfl⟩
  | some x y he =>
    change r ≤ x at hP
    obtain ⟨u,hu,hu'⟩ := over_right hr hp h hP
    let v := Real.sqrt (F W.a₄ W.a₆ u)
    have hv : 0 < v := Real.sqrt_pos.mpr (h u hu)
    have ns : W.toAffine.Nonsingular u v :=
      equation_iff_nonsingular.mp ((equation W).mpr (Real.sq_sqrt (h u hu).le))
    have hn : v ≠ W.toAffine.negY u v := by rw [nY];linarith
    obtain ⟨a,b,hn',e,ea⟩ := twice W ns hn
    rw [hu'] at ea;subst a
    have hs := ((equation W).mp hn'.1).trans ((equation W).mp he.1).symm
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hb|hb
    · subst b;exact ⟨Point.some u v ns,hu.le,e⟩
    refine ⟨-Point.some u v ns,by rw [Point.neg_some,Right];exact hu.le,?_⟩
    rw [two_smul] at e
    rw [two_smul,← neg_add,e,Point.neg_some,Point.some.injEq,nY,hb,neg_neg]
    exact ⟨rfl,rfl⟩

lemma short_div (P : W.toAffine.Point) (n : ℕ) :
    ∃ Q, (2^n : ℕ) • Q = 2 • P := by
  obtain ⟨r,hr,h,hp⟩ := right_root W.a₄ W.a₆
  have hp' : 0 < 3*r^2+W.a₄ := by
    have ns : W.toAffine.Nonsingular r 0 :=
      equation_iff_nonsingular.mp ((equation W).mpr (by rw [hr];norm_num))
    have hh := (nonsingular_iff r 0).mp ns
    simp [toAffine,a₁_of_isShortNF,a₂_of_isShortNF,a₃_of_isShortNF] at hh
    exact lt_of_le_of_ne hp hh.2
  suffices ∃ Q, Right W r Q ∧ (2^n : ℕ) • Q = 2 • P from
    ⟨this.choose,this.choose_spec.2⟩
  induction n with
  | zero => exact ⟨_,into_right W hr P,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨Q,hQ,e⟩ := ih
    obtain ⟨R,hR,f⟩ := half W hr hp' h Q hQ
    exact ⟨R,hR,by rw [pow_succ,mul_smul,f,e]⟩
end

lemma real_div [W.IsElliptic] (P : W.toAffine.Point) (n : ℕ) :
    ∃ Q, (2^n : ℕ) • Q = 2 • P := by
  let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3:ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨C,hC⟩ := W.exists_variableChange_isShortNF
  let e := Point.equivVariableChange W C
  obtain ⟨Q,hQ⟩ := short_div (C • W) (e.symm P) n
  exact ⟨e Q,by rw [← map_nsmul,hQ,map_nsmul,e.apply_symm_apply]⟩

end RealSel
end
