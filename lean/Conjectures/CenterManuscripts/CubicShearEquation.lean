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

lemma poly_rep (p : MvPolynomial (Fin 2) ℤ) :
    ∃ w : List (ℤ × ℕ × ℕ), poly w = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨[(a, s 0, s 1)], ?_⟩
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [poly, mul_assoc]
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u ++ v, by simp [poly]⟩

lemma move_degree_aux (l : List (ℤ × ℕ × ℕ)) (q : MvPolynomial (Fin 2) ℤ)
    (hq : q.totalDegree ≤ 1) :
    (((l.filter (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 ≤ 3)).map
      (fun t : ℤ × ℕ × ℕ => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 * q^(3-(t.2.1+t.2.2)))).sum).totalDegree ≤ 3 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases ht : t.2.1+t.2.2 ≤ 3
    · simp only [List.filter_cons, decide_eq_true ht, ite_true, List.map_cons, List.sum_cons]
      refine (totalDegree_add _ _).trans (max_le ?_ ih)
      refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_mul _ _) le_rfl))
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq))) ?_)
      simp only [totalDegree_C, totalDegree_X_pow, Nat.mul_one]
      omega
    · simpa [ht] using ih

lemma move_degree_le {l w : List (ℤ × ℕ × ℕ)} {m : ℤ} (hm : move l w m) :
    (poly w).totalDegree ≤ 3 := by
  dsimp only [move] at hm
  rw [hm]
  apply move_degree_aux
  refine (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_)))
    ((totalDegree_mul _ _).trans ?_)) <;>
    simp only [totalDegree_one, totalDegree_C, totalDegree_X] <;> omega

lemma exists_move (l : List (ℤ × ℕ × ℕ)) (m : ℤ) :
    ∃ w, move l w m ∧ (poly w).totalDegree ≤ 3 := by
  suffices h : ∃ w, move l w m by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, hw, move_degree_le hw⟩
  exact poly_rep _
end
end Shear


namespace Shear
open MvPolynomial

/-- An irreducible cubic cannot arise from two smaller reverse transforms and
a power of a linear denominator. -/
lemma degree_alternative {K : Type*} [Field K] {P D U V : MvPolynomial (Fin 2) K} {a b : ℕ}
    (hi : Irreducible P) (hd : P.totalDegree = 3) (hdD : D.totalDegree ≤ 1)
    (hU : U.totalDegree ≤ a) (hV : V.totalDegree ≤ b)
    (he : P = D^(3-(a+b)) * (U*V)) : 3 ≤ a ∨ 3 ≤ b := by
  rw [he] at hi hd
  have h := totalDegree_mul (D^(3-(a+b))) (U*V)
  rcases irreducible_mul_iff.mp hi with ⟨hp, hu⟩ | ⟨hp, hu⟩
  · have h1 : 3 - (a+b) = 1 := by
      by_contra hn
      exact not_irreducible_pow hn hp
    rw [hd, (isUnit_iff_totalDegree_of_isReduced.mp hu).2, h1, pow_one] at h
    omega
  · rw [hd, (isUnit_iff_totalDegree_of_isReduced.mp hu).2] at h
    have huv := totalDegree_mul U V
    rcases hp.isUnit_or_isUnit rfl with h0 | h0
    · rw [(isUnit_iff_totalDegree_of_isReduced.mp h0).2] at huv
      omega
    · rw [(isUnit_iff_totalDegree_of_isReduced.mp h0).2] at huv
      omega
end Shear

namespace Shear
noncomputable section
open MvPolynomial Finset
variable {K : Type*} [Field K]
def liftP (D P : MvPolynomial (Fin 2) K) :=
  ∑ i ∈ range (P.totalDegree+1), homogeneousComponent i P * D^(P.totalDegree-i)

lemma lift_degree (D P : MvPolynomial (Fin 2) K) (hd : D.totalDegree ≤ 1) :
    (liftP D P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_finsetSum_le fun i hi => (totalDegree_mul _ _).trans ?_
  have h := (homogeneousComponent_isHomogeneous i P).totalDegree_le
  have h' := (totalDegree_pow D (P.totalDegree-i)).trans (Nat.mul_le_mul_left _ hd)
  have := mem_range.mp hi
  omega

lemma lift_eval (D P : MvPolynomial (Fin 2) K) (v : Fin 2 → K) (h : eval v D ≠ 0) :
    eval v (liftP D P) = eval v D ^ P.totalDegree * eval ((eval v D)⁻¹ • v) P := by
  conv => rhs; arg 2; arg 2; rw [← sum_homogeneousComponent P]
  rw [liftP,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,map_pow,(homogeneousComponent_isHomogeneous i P).eval_smul,
    pow_sub₀ _ h (Nat.le_of_lt_succ (mem_range.mp hi)),inv_pow]
  ring

abbrev K0 := AlgebraicClosure ℚ
abbrev PolyK := MvPolynomial (Fin 2) K0
def castP := MvPolynomial.map (σ:=Fin 2) (Int.castRingHom K0)
def denom (m : ℤ) : PolyK := 1 + C (m:K0)*X 0 + C ((m:K0)^2)*X 1

lemma denom_deg (m : ℤ) : (denom m).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
    (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])))) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])))

lemma cast_eval (v : Fin 2 → K0) (p : MvPolynomial (Fin 2) ℤ) :
    eval v (castP p) = aeval v p := by
  rw [castP,← eval₂_eq_eval_map,aeval_def]
  rfl

lemma cast_deg (p : MvPolynomial (Fin 2) ℤ) : (castP p).totalDegree = p.totalDegree := by
  unfold castP totalDegree
  rw [support_map_of_injective _ (Int.cast_injective (α:=K0))]

lemma undo {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
    (hd : (poly l).totalDegree = 3) (hm : move l w m) (v : Fin 2 → K0)
    (h : eval v (denom m) ≠ 0) :
    eval v (castP (poly l)) = eval v (denom m)^3 *
      eval ((eval v (denom m))⁻¹ • v) (castP (poly w)) := by
  let d := eval v (denom m)
  have hd0 : d ≠ 0 := h
  have he : 1 - (m:K0)*(v 0/d) - (m:K0)^2*(v 1/d) = d⁻¹ := by
    field_simp
    simp [d,denom]
    <;> ring
  have hu := move_aux l m (v 0/d) (v 1/d) (by rw [he];exact inv_ne_zero hd0)
  dsimp only [move] at hm
  dsimp only at hu
  rw [← hm,trunc l hd,he,div_inv_eq_mul,div_inv_eq_mul,div_mul_cancel₀ _ hd0,div_mul_cancel₀ _ hd0] at hu
  have hv : d⁻¹ • v = ![v 0 / d, v 1 / d] := by
    funext i
    fin_cases i <;> simp [div_eq_mul_inv,mul_comm]
  have hv' : ![v 0,v 1] = v := by funext i; fin_cases i <;> simp
  rw [cast_eval,cast_eval,hv]
  erw [hu,hv']
  change _ = d^3 * (d⁻¹^3 * _)
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hd0,one_pow,one_mul]
  congr 1
  <;> try rfl
end
end Shear

namespace Shear
noncomputable section
open MvPolynomial
variable {l w : List (ℤ × ℕ × ℕ)} {m : ℤ}
lemma denom_ne (m : ℤ) : denom m ≠ 0 := by
  intro h
  have hh := congrArg (eval (fun _ => (0:K0))) h
  simp [denom] at hh

lemma dense_eval {P Q : PolyK} (m : ℤ) (h : ∀ v : Fin 2 → K0, eval v (denom m) ≠ 0 →
    eval v P = eval v Q) : P = Q := by
  apply mul_left_cancel₀ (denom_ne m)
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_mul]
  by_cases he : eval v (denom m) = 0
  · rw [he,zero_mul,zero_mul]
  · rw [h v he]

lemma factor_degree (hi : Irreducible (castP (poly l))) (hd : (poly l).totalDegree = 3)
    (hm : move l w m) {U V : PolyK} (he : castP (poly w) = U*V)
    (hle : U.totalDegree + V.totalDegree ≤ 3) :
    3 ≤ U.totalDegree ∨ 3 ≤ V.totalDegree := by
  refine degree_alternative hi ((cast_deg _).trans hd) (denom_deg m)
    (lift_degree _ U (denom_deg m)) (lift_degree _ V (denom_deg m)) ?_
  apply dense_eval m
  intro v hv
  rw [undo hd hm v hv,he,map_mul,map_mul,map_pow,map_mul,lift_eval _ _ _ hv,lift_eval _ _ _ hv,
      pow_sub₀ _ hv hle,pow_add]
  have hn := pow_ne_zero U.totalDegree hv
  have hn' := pow_ne_zero V.totalDegree hv
  field_simp

lemma zero_degree_unit {P : PolyK} (hp : P ≠ 0) (hd : P.totalDegree = 0) :
    IsUnit P := by
  apply isUnit_iff_totalDegree_of_isReduced.mpr
  refine ⟨isUnit_iff_ne_zero.mpr ?_,hd⟩
  intro hz
  apply hp
  exact (totalDegree_eq_zero_iff_eq_C.mp hd).trans (by rw [hz,map_zero])

lemma moved_irred (hi : Irreducible (castP (poly l))) (hd : (poly l).totalDegree = 3)
    (hm : move l w m) (hle : (poly w).totalDegree ≤ 3) :
    Irreducible (castP (poly w)) ∧ (poly w).totalDegree = 3 := by
  have hb : (castP (poly w)).totalDegree ≤ 3 := (cast_deg _).trans_le hle
  have hw : (castP (poly w)).totalDegree = 3 := by
    have ht := factor_degree hi hd hm (mul_one (castP (poly w))).symm
      (by rw [totalDegree_one,add_zero];exact hb)
    rw [totalDegree_one] at ht
    omega
  refine ⟨⟨fun h => ?_,?_⟩,(cast_deg _).symm.trans hw⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  · intro U V he
    have hn : U * V ≠ 0 := by
      intro hz
      rw [he,hz,totalDegree_zero] at hw
      omega
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
    rw [he,totalDegree_mul_of_isDomain hu hv] at hw
    rcases factor_degree hi hd hm he hw.le with h|h
    · exact Or.inr (zero_degree_unit hv (by omega))
    · exact Or.inl (zero_degree_unit hu (by omega))
end
end Shear



theorem Conjectures.CenterManuscripts.CubicShearEquation : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let move := fun (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) => let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∀ l, absq l → (poly l).totalDegree = 3 → ∀ m : ℤ, ∃ w, move l w m ∧ absq w ∧ (poly w).totalDegree = 3) := by
  intro poly Z absq high K par one bad move l hi hd m
  obtain ⟨w,hm,hw⟩ := Shear.exists_move l m
  exact ⟨w,hm,Shear.moved_irred (l:=l) hi hd hm hw⟩

