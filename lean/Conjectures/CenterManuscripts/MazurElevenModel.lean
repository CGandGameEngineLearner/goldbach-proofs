import Mathlib

/- A scalar recurrence for the abscissas of successive multiples.
   Differencing at n = 2 eliminates the constant term of the addition law. -/
namespace OrbitStep
open WeierstrassCurve Affine Affine.Point
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F}

def x (P : E.Point) := P.xRep 0
omit [DecidableEq F] in
lemma affine (P : E.Point) (h : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact (h rfl).elim
  | some a b h => rfl

def den (x : F) (E : Affine F) := 4*x^3 + E.b₂*x^2 + 2*E.b₄*x + E.b₆
def num (x : F) (E : Affine F) := x^4 - E.b₄*x^2 - 2*E.b₆*x - E.b₈

lemma difference {P Q : E.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : P + Q ≠ 0) (hs : P - Q ≠ 0) :
    (x (P+Q)-x Q) * (x (P-Q)-x Q) * (x P-x Q)^2 =
      num (x Q) E - den (x Q) E * x P := by
  classical
  obtain ⟨t,_,eq⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  cases P with
  | zero => exact (hp rfl).elim
  | some a b H =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d J =>
      rw [addSubMap_sym2x_some_some H J] at eq
      have h0 := congrFun eq 0
      have h1 := congrFun eq 1
      have h2 := congrFun eq 2
      simp [sym2x,affine _ ha,affine _ hs] at h0 h1 h2
      unfold x num den
      simp only [xRep_some,Matrix.cons_val_zero]
      rw [← h2]
      linear_combination h0 - c*h1 + c^2*h2

def ab (P : E.Point) (n : ℕ) := x (n • P)
def gap (P : E.Point) (n : ℕ) := ab P n - x P
variable {P : E.Point} {N : ℕ}
lemma away (ho : addOrderOf P = N) (n : ℕ) (lo : 2 ≤ n) (hi : n+1 < N) :
    gap P n ≠ 0 := by
  have hn : n • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h1 : P ≠ 0 := by rintro rfl; simp at ho;omega
  intro eq
  have same : (n • P).xRep = P.xRep := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp eq
    exact (affine _ hn).trans (affine _ h1).symm
  rcases xRep_eq_xRep_iff.mp same with h|h
  · have bad : n = 1 := nsmul_injOn_Iio_addOrderOf (x:=P)
      (show n < addOrderOf P by omega) (show 1 < addOrderOf P by omega)
      (h.trans (one_nsmul P).symm)
    omega
  apply nsmul_ne_zero_of_lt_addOrderOf (x:=P) (n := n+1) (by omega) (by omega)
  rw [succ_nsmul,h,neg_add_cancel]


lemma relation (ho : addOrderOf P = N) (n : ℕ) (lo : 2 ≤ n) (hi : n+1 < N) :
    gap P (n+1) * gap P (n-1) * gap P n ^ 2 =
      num (x P) E - den (x P) E * ab P n := by
  have nz (k : ℕ) (low : 1 ≤ k) (high : k < N) : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have sum : n • P + P = (n+1) • P := (succ_nsmul _ _).symm
  have dif : n • P - P = (n-1) • P := by
    rw [sub_eq_iff_eq_add,← succ_nsmul,Nat.sub_add_cancel (by omega)]
  have id := difference (P := n • P) (Q := P)
    (nz _ (by omega) (by omega)) (by simpa using nz 1 (by omega) (by omega))
    (by rw [sum];exact nz _ (by omega) hi)
    (by rw [dif];exact nz _ (by omega) (by omega))
  rw [sum,dif] at id
  exact id

def orbit (P : E.Point) (n : ℕ) := gap P n / gap P 2

/-- The normalized recurrence, its reflection symmetry and the two
    forbidden values at interior indices. -/
structure Chain (N : ℕ) (a : ℕ → F) (c : F) : Prop where
  start : a 2 = 1
  ne : ∀ n, 2 ≤ n → n+1 < N → a n ≠ 0
  flip : ∀ i j : ℕ, i+j = N → a i = a j
  step : ∀ n, 2 ≤ n → n+1 < N →
    a (n+1) * a (n-1) * a n ^ 2 = c * (1 - a n)

lemma chain (ho : addOrderOf P = N) (big : 4 ≤ N) :
    Chain N (orbit P) (den (x P) E / gap P 2 ^ 3) := by
  have two := away ho 2 le_rfl (by omega)
  refine ⟨div_self two,fun n l h => div_ne_zero (away ho n l h) two,?_,?_⟩
  · intro i j h
    have e : i • P = -(j • P) := by
      rw [eq_neg_iff_add_eq_zero,← add_smul,h,← ho,addOrderOf_nsmul_eq_zero]
    simp only [orbit,gap,ab,x,e,xRep_neg]
  intro n l h
  have d := relation ho 2 le_rfl (by omega)
  have one : gap P (2-1) = 0 := by change gap P 1 = 0;simp [gap,ab]
  rw [one,mul_zero,zero_mul] at d
  have e : gap P (n+1) * gap P (n-1) * gap P n^2 =
      den (x P) E * (gap P 2 - gap P n) := by
    rw [relation ho n l h]
    unfold gap
    linear_combination -d
  unfold orbit
  field_simp
  linear_combination e

omit [DecidableEq F] in
lemma Chain.other {a : ℕ → F} {c : F} (h : Chain N a c) (n : ℕ)
    (lo : 3 ≤ n) (hi : n+2 < N) : a n ≠ 1 := by
  intro bad
  have u := h.step n (by omega) (by omega)
  have p := h.ne (n+1) (by omega) (by omega)
  have q := h.ne (n-1) (by omega) (by omega)
  simp [bad,p,q] at u

omit [DecidableEq F]
variable {a : ℕ → F} {c : F}

/-- On the chart r = a₃ and s = a₄, the first three ratios determine
    both the coefficient and the next two terms. -/
lemma Chain.chart (h : Chain N a c) (size : 8 ≤ N) :
    c = a 4 * a 3 ^ 2 / (1 - a 3) ∧
    a 5 = a 3 * (1 - a 4) / ((1 - a 3) * a 4) ∧
    a 6 = a 4 * (a 4 - a 3) / (1 - a 4) ^ 2 := by
  have r := h.ne 3 (by decide) (by omega)
  have s := h.ne 4 (by decide) (by omega)
  have t := h.ne 5 (by decide) (by omega)
  have u := sub_ne_zero.mpr (h.other 3 le_rfl (by omega)).symm
  have v := sub_ne_zero.mpr (h.other 4 (by decide) (by omega)).symm
  have hc : c = a 4 * a 3 ^ 2 / (1 - a 3) := by
    apply (eq_div_iff u).mpr
    simpa only [show 3+1 = 4 by decide,show 3-1 = 2 by decide,h.start,mul_one]
      using (h.step 3 (by decide) (by omega)).symm
  have ht : a 5 = a 3 * (1 - a 4) / ((1 - a 3) * a 4) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 s)
    apply mul_right_cancel₀ r
    rw [mul_right_comm,h.step 4 (by decide) (by omega),hc]
    field_simp
  refine ⟨hc,ht,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 t)
  apply mul_right_cancel₀ s
  rw [mul_right_comm,h.step 5 (by decide) (by omega),hc,ht]
  field_simp
  ring

end
end OrbitStep

namespace OrbitStep

/-- The fifth and sixth ratios coincide. The resulting plane equation
    is quadratic in r, with a square factor in its discriminant. -/
lemma Chain.eleven {a : ℕ → ℚ} {c : ℚ} (h : Chain 11 a c) :
    ∃ x y : ℚ, y^2 + y = x^3 - x^2 ∧ x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨_,t,u⟩ := h.chart (by decide)
  have eq := h.flip 6 5 (by decide)
  rw [u,t] at eq
  let r := a 3
  let s := a 4
  have hs : s ≠ 0 := h.ne 4 (by decide) (by decide)
  have v : 1 - s ≠ 0 := sub_ne_zero.mpr (h.other 4 (by decide) (by decide)).symm
  have w : 1 - r ≠ 0 := sub_ne_zero.mpr (h.other 3 (by decide) (by decide)).symm
  change s * (s - r) / (1 - s)^2 = r * (1 - s) / ((1 - r) * s) at eq
  field_simp at eq
  have plane : s^2*r^2 - (1-3*s+4*s^2)*r + s^3 = 0 := by
    linear_combination eq
  refine ⟨1-s, ((2*s^2*r - (1-3*s+4*s^2))/(1-s)-1)/2,?_,v,by exact fun f => hs (by linarith)⟩
  field_simp
  linear_combination 4*s^2 * plane

end OrbitStep

theorem Conjectures.CenterManuscripts.MazurElevenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 11 → ∃ x y : ℚ, y^2 + y = x^3 - x^2 ∧ x ≠ 0 ∧ x ≠ 1) := by
  intro E _ P ho
  exact (OrbitStep.chain ho (by decide)).eleven
