import Mathlib

namespace Shear
noncomputable section
open MvPolynomial Finset
def poly (l : List (ℤ × ℕ × ℕ)) := (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

lemma trunc_aux (l : List (ℤ × ℕ × ℕ)) :
    poly (l.filter (fun t => t.2.1 + t.2.2 ≤ 3)) =
      ∑ i ∈ range 4, homogeneousComponent i (poly l) := by
  induction l with
  | nil => simp [poly]
  | cons t l ih =>
    have hom : IsHomogeneous (C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 : MvPolynomial (Fin 2) ℤ)
        (t.2.1+t.2.2) :=
      (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
    unfold poly at *
    simp only [List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib,
      homogeneousComponent_of_mem hom, Finset.sum_ite_eq', mem_range, ← ih]
    by_cases ht : t.2.1+t.2.2 ≤ 3
    · simp [ht,show t.2.1+t.2.2 < 4 by omega]
    · simp [ht,show ¬t.2.1+t.2.2 < 4 by omega]

lemma trunc (l : List (ℤ × ℕ × ℕ)) (hd : (poly l).totalDegree = 3) :
    poly (l.filter (fun t => t.2.1 + t.2.2 ≤ 3)) = poly l := by
  have h := sum_homogeneousComponent (poly l)
  rw [hd] at h
  exact (trunc_aux l).trans h
end
end Shear

namespace Shear
noncomputable section
open MvPolynomial
def move (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) :=
  let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y
  poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map
    (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

lemma move_aux {F : Type*} [Field F] (l : List (ℤ × ℕ × ℕ)) (m : ℤ) (x y : F)
    (h : 1 - (m:F)*x - (m:F)^2*y ≠ 0) :
    let d := 1 - (m:F)*x - (m:F)^2*y
    let q := (1 - C m * X 0 - C (m^2) * X 1 : MvPolynomial (Fin 2) ℤ)
    let r := l.filter (fun t => t.2.1 + t.2.2 ≤ 3)
    aeval ![x,y] (r.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 *
      q^(3-(t.2.1+t.2.2)))).sum = d^3 * aeval ![x/d,y/d] (poly r) := by
  induction l with
  | nil => simp [poly]
  | cons t l ih =>
    dsimp only [poly] at ih ⊢
    by_cases ht : t.2.1+t.2.2 ≤ 3
    · simp only [List.filter_cons, decide_eq_true ht, ite_true, List.map_cons,
        List.sum_cons, map_add, mul_add, ih]
      apply congrArg (· + _)
      simp [aeval_X]
      rw [pow_sub₀ _ h ht, pow_add, mul_inv, div_pow, div_pow]
      simp only [div_eq_mul_inv]
      ring
    · simpa [ht] using ih

lemma eval_move {F : Type*} [Field F] {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hd : (poly l).totalDegree = 3) (hm : move l w m) (x y : F)
    (h : 1 - (m:F)*x - (m:F)^2*y ≠ 0) :
    (MvPolynomial.aeval ![x,y] (poly w) = 0 ↔
      MvPolynomial.aeval ![x/(1 - (m:F)*x - (m:F)^2*y), y/(1 - (m:F)*x - (m:F)^2*y)] (poly l) = 0) := by
  have e := move_aux l m x y h
  dsimp only [move] at hm
  dsimp only at e
  rw [← hm,trunc l hd] at e
  rw [e,mul_eq_zero,or_iff_right (pow_ne_zero 3 h)]
end
end Shear



namespace Shear
noncomputable section
open MvPolynomial
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def slice (a b : K) : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.C a + Polynomial.C b * Polynomial.X, Polynomial.X]

lemma slice_eval (P : MvPolynomial (Fin 2) K) (a b : K) (y : F) :
    Polynomial.aeval y (slice a b P) =
      aeval ![algebraMap K F a + algebraMap K F b * y,y] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    fin_cases i <;> simp [slice]

lemma line_dvd (P : MvPolynomial (Fin 2) K) (a b : K) :
    X 0 - (C a + C b * X 1) ∣ P - Polynomial.aeval (X 1) (slice a b P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [slice,algebraMap_eq]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    have hu := dvd_mul_of_dvd_left hp (X i)
    fin_cases i
    · simp [slice,algebraMap_eq] at hu ⊢
      convert dvd_add hu (dvd_mul_left (X 0 - (C a + C b * X 1)) (Polynomial.aeval (X 1) (slice a b p))) using 1
      unfold slice
      ring
    · simpa [slice,sub_mul] using hu

lemma no_line (P : MvPolynomial (Fin 2) K) (hi : Irreducible P) (hd : P.totalDegree = 3)
    (a b : K) : slice a b P ≠ 0 := by
  intro h
  have hh := line_dvd P a b
  rw [h,map_zero,sub_zero] at hh
  obtain ⟨q,hq⟩ := hh
  have hn : ¬ IsUnit (X 0 - (C a + C b * X 1) : MvPolynomial (Fin 2) K) := by
    intro hu
    have hz := hu.map (eval ![a,(0:K)])
    simp at hz
  have hq0 := (isUnit_iff_totalDegree_of_isReduced.mp ((hi.isUnit_or_isUnit hq).resolve_left hn)).2
  have h₁ : (C b * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have h₂ : (C a + C b * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) h₁)
  have h₃ : (X 0 - (C a + C b * X 1) : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) h₂)
  rw [hq] at hd
  have h₄ := totalDegree_mul (X 0 - (C a + C b * X 1)) q
  omega

lemma no_line_point (P : MvPolynomial (Fin 2) K) (hi : Irreducible P)
    (hd : P.totalDegree = 3) (x y : F) (hz : aeval ![x,y] P = 0)
    (ht : ¬(IsAlgebraic K x ∧ IsAlgebraic K y)) (a b : K) :
    x ≠ algebraMap K F a + algebraMap K F b * y := by
  intro h
  rw [h,← slice_eval] at hz
  have hy : IsAlgebraic K y := ⟨_,no_line P hi hd a b,hz⟩
  exact ht ⟨h.symm ▸ (isAlgebraic_algebraMap a).add ((isAlgebraic_algebraMap b).mul hy),hy⟩
end
end Shear

namespace Shear
noncomputable section
open MvPolynomial
abbrev Base := AlgebraicClosure ℚ
variable {F : Type*} [Field F] [Algebra Base F]
lemma away {l : List (ℤ × ℕ × ℕ)}
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Base) (poly l)))
    (hd : (poly l).totalDegree = 3)
    {x y : F} (hz : aeval ![x,y] (poly l) = 0)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y))
    (a b : Base) (hb : a = 0 → b = 0) :
    1 - algebraMap Base F a*x - algebraMap Base F b*y ≠ 0 := by
  have hd' : (MvPolynomial.map (Int.castRingHom Base) (poly l)).totalDegree = 3 := by
    unfold totalDegree at *
    rw [support_map_of_injective _ (Int.cast_injective (α:=Base))]
    exact hd
  have hz' : aeval ![x,y] (MvPolynomial.map (Int.castRingHom Base) (poly l)) = 0 := by
    change eval₂ (algebraMap Base F) ![x,y] _ = 0
    rw [eval₂_map, show (algebraMap Base F).comp (Int.castRingHom Base) = algebraMap ℤ F from Subsingleton.elim _ _]
    exact hz
  by_cases ha : a = 0
  · simp [ha,hb ha]
  intro he
  apply no_line_point _ hi hd' x y hz' ht (1/a) (-b/a)
  have hh : algebraMap Base F a ≠ 0 := (map_ne_zero_iff _ (algebraMap Base F).injective).mpr ha
  rw [map_div₀,map_one,map_div₀,map_neg]
  field_simp
  linear_combination -he

lemma recover {x y u v : F} (hu : IsAlgebraic Base u) (hv : IsAlgebraic Base v)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y)) (h : 1 - u*x - v*y ≠ 0) :
    ¬(IsAlgebraic Base (x/(1-u*x-v*y)) ∧ IsAlgebraic Base (y/(1-u*x-v*y))) := by
  rintro ⟨hx,hy⟩
  have hd := ((isAlgebraic_one (R:=Base) (A:=F)).add (hu.mul hx)).add (hv.mul hy)
  rw [show 1 + u * (x / (1-u*x-v*y)) + v * (y / (1-u*x-v*y)) = (1-u*x-v*y)⁻¹ by field_simp;ring,
    IsAlgebraic.inv_iff] at hd
  exact ht ⟨by simpa [h] using hx.mul hd,by simpa [h] using hy.mul hd⟩

lemma forward {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Base) (poly l)))
    (hd : (poly l).totalDegree = 3) (hm : move l w m)
    {x y : F} (hz : aeval ![x,y] (poly l) = 0)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y)) :
    ∃ a b : F, aeval ![a,b] (poly w) = 0 ∧ ¬(IsAlgebraic Base a ∧ IsAlgebraic Base b) := by
  have he := away hi hd hz ht (-(m:Base)) (-(m:Base)^2) (by simp)
  simp only [map_neg,map_pow,map_intCast] at he
  let d := 1 - (-(m:F))*x - (-(m:F)^2)*y
  have hd0 : d ≠ 0 := he
  have ha : 1 - (m:F)*(x/d) - (m:F)^2*(y/d) = d⁻¹ := by
    field_simp
    unfold d
    ring
  refine ⟨x/d,y/d,?_,recover (isAlgebraic_intCast m).neg ((isAlgebraic_intCast m).pow 2).neg ht he⟩
  rw [eval_move hd hm _ _ (by rw [ha]; exact inv_ne_zero hd0),ha,div_inv_eq_mul,div_inv_eq_mul,
    div_mul_cancel₀ _ hd0,div_mul_cancel₀ _ hd0]
  exact hz

lemma backward {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hd : (poly l).totalDegree = 3) (hm : move l w m)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Base) (poly w)))
    (hd' : (poly w).totalDegree = 3)
    {x y : F} (hz : aeval ![x,y] (poly w) = 0)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y)) :
    ∃ a b : F, aeval ![a,b] (poly l) = 0 ∧ ¬(IsAlgebraic Base a ∧ IsAlgebraic Base b) := by
  have he := away hi hd' hz ht (m:Base) ((m:Base)^2) (by simp)
  simp only [map_pow,map_intCast] at he
  exact ⟨_,_,(eval_move hd hm x y he).mp hz,recover (isAlgebraic_intCast m)
    ((isAlgebraic_intCast m).pow 2) ht he⟩
lemma push_point [alg : Algebra ℤ F] {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Base) (poly l)))
    (hd : (poly l).totalDegree = 3) (hm : move l w m)
    {x y : F} (hz : aeval ![x,y] (poly l) = 0)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y)) :
    ∃ a b : F, aeval ![a,b] (poly w) = 0 ∧ ¬(IsAlgebraic Base a ∧ IsAlgebraic Base b) := by
  have h : alg = Ring.toIntAlgebra F := Subsingleton.elim _ _
  subst alg
  exact forward hi hd hm hz ht

lemma pull_point [alg : Algebra ℤ F] {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hd : (poly l).totalDegree = 3) (hm : move l w m)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Base) (poly w)))
    (hd' : (poly w).totalDegree = 3)
    {x y : F} (hz : aeval ![x,y] (poly w) = 0)
    (ht : ¬(IsAlgebraic Base x ∧ IsAlgebraic Base y)) :
    ∃ a b : F, aeval ![a,b] (poly l) = 0 ∧ ¬(IsAlgebraic Base a ∧ IsAlgebraic Base b) := by
  have h : alg = Ring.toIntAlgebra F := Subsingleton.elim _ _
  subst alg
  exact backward hd hm hi hd' hz ht
end
end Shear




theorem Conjectures.CenterManuscripts.CubicShearGenus : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let move := fun (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) => let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∀ (l w : List (ℤ × ℕ × ℕ)) (m : ℤ), absq l → (poly l).totalDegree = 3 → move l w m → absq w → (poly w).totalDegree = 3 → one l → one w) := by
  intro poly Z absq high K par one bad move l w m hi hd hm hw hd' hl
  refine ⟨hw,?_,?_⟩
  · intro hw'
    apply hl.2.1
    refine ⟨hi,?_⟩
    intro E inst x y hz
    by_contra ht
    obtain ⟨a,b,hab,hnt⟩ := Shear.push_point (x:=x) (y:=y) hi hd hm hz ht
    exact hnt (hw'.2 E a b hab)
  · rintro ⟨x,y,hz,ht⟩
    exact hl.2.2 (Shear.pull_point (x:=x) (y:=y) hd hm hw hd' hz ht)
