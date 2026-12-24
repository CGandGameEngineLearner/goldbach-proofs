import Mathlib

namespace Equation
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



theorem result : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let move := fun (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) => let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∀ l, absq l → (poly l).totalDegree = 3 → ∀ m : ℤ, ∃ w, move l w m ∧ absq w ∧ (poly w).totalDegree = 3) := by
  intro poly Z absq high K par one bad move l hi hd m
  obtain ⟨w,hm,hw⟩ := Shear.exists_move l m
  exact ⟨w,hm,Shear.moved_irred (l:=l) hi hd hm hw⟩
end Equation

namespace Genus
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




theorem result : (by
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
end Genus

namespace Singular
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
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def slice (a b : K) : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.C a + Polynomial.C b * Polynomial.X, Polynomial.X]

lemma slice_eval (P : MvPolynomial (Fin 2) K) (a b : K) (y : F) :
    Polynomial.aeval y (slice a b P) =
      aeval ![algebraMap K F a + algebraMap K F b * y,y] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [slice,algebraMap_eq]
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
    · simp [slice] at hu ⊢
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
abbrev Pℤ := MvPolynomial (Fin 2) ℤ
variable {F : Type*} [Field F]
def val (P : Pℤ) (x y : F) := aeval ![x,y] P
def rem3 (P : Pℤ) (a b s t : F) :=
  let A := val P a b
  let B := val (pderiv 0 P) a b + s * val (pderiv 1 P) a b
  2*val P (a+t) (b+s*t) - (2*(A+B*t) +
    t^2*((1+t)*(val P (a+1) (b+s)-A-B)+(1-t)*(val P (a-1) (b-s)-A+B)))

lemma rem3_add (P Q : Pℤ) (a b s t : F) :
    rem3 (P+Q) a b s t = rem3 P a b s t + rem3 Q a b s t := by
  simp only [rem3,val,map_add]
  ring

set_option maxHeartbeats 2200000 in
lemma rem3_term (c : ℤ) (i j : ℕ) (hd : i+j ≤ 3) (a b s t : F) :
    rem3 (C c * X 0 ^ i * X 1 ^ j) a b s t = 0 := by
  have eq : (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
    (i=1 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=1 ∧ j=2) ∨
    (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) ∨ (i=3 ∧ j=0) := by omega
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [rem3,val,pderiv_mul,pderiv_pow,pderiv_X] <;> ring

lemma rem3_list (l : List (ℤ × ℕ × ℕ)) (a b s t : F) :
    rem3 (poly (l.filter fun e => e.2.1+e.2.2 ≤ 3)) a b s t = 0 := by
  induction l with
  | nil => simp [poly,rem3,val]
  | cons e l ih =>
    by_cases he : e.2.1+e.2.2 ≤ 3
    · unfold poly at *
      simp only [List.filter_cons, decide_eq_true he, ite_true,List.map_cons,List.sum_cons,
        rem3_add,ih,rem3_term e.1 _ _ he,add_zero]
    · simpa [he] using ih
end
end Shear
namespace Shear
noncomputable section
open MvPolynomial IntermediateField
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma no_line_y (P : MvPolynomial (Fin 2) K) (hi : Irreducible P)
    (hd : P.totalDegree = 3) (x y : F) (hz : aeval ![x,y] P = 0)
    (ht : ¬(IsAlgebraic K x ∧ IsAlgebraic K y)) (a b : K) :
    y ≠ algebraMap K F a + algebraMap K F b * x := by
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hz' : aeval ![y,x] (renameEquiv K τ P) = 0 := by
    change aeval ![y,x] (rename τ P) = 0
    rw [aeval_rename,show ![y,x] ∘ (τ : Fin 2 → Fin 2) = ![x,y] by funext i;fin_cases i <;> simp [τ]]
    exact hz
  exact no_line_point _ ((MulEquiv.irreducible_iff (renameEquiv K τ)).mpr hi)
    ((totalDegree_renameEquiv τ P).trans hd) _ _ hz' (fun ha => ht ha.symm) a b

lemma tr_slope [IsAlgClosed K] (P : MvPolynomial (Fin 2) K) (hi : Irreducible P)
    (hd : P.totalDegree = 3) (x y : F) (hz : aeval ![x,y] P = 0)
    (ht : ¬(IsAlgebraic K x ∧ IsAlgebraic K y)) (a b : K) (s : F)
    (hs : algebraMap K F b + s*(x-algebraMap K F a) = y) :
    Transcendental K s := by
  intro halg
  let _ : Algebra.IsAlgebraic K K⟮s⟯ := isAlgebraic_adjoin_simple halg.isIntegral
  have hh := mem_adjoin_simple_self K s
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (K⟮s⟯),mem_bot] at hh
  obtain ⟨c,hc⟩ := hh
  apply no_line_y P hi hd x y hz ht (b-c*a) c
  rw [map_sub,map_mul,hc,← hs]
  ring

lemma tr_regular (P : MvPolynomial (Fin 2) K) (hi : Irreducible P)
    (hd : P.totalDegree = 3) (a b : K) (s : F) (hs : Transcendental K s) :
    aeval ![algebraMap K F a + 1, algebraMap K F b + s] P ≠ 0 := by
  intro hz
  have ht : ¬(IsAlgebraic K (algebraMap K F a + 1) ∧ IsAlgebraic K (algebraMap K F b + s)) := by
    intro he
    exact hs (by simpa using he.2.sub (isAlgebraic_algebraMap b))
  apply no_line_point P hi hd _ _ hz ht (a+1) 0
  simp
end
end Shear
namespace Shear
noncomputable section
open MvPolynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
lemma map_val {E : Type*} [Field E] (f : E →+* F) (P : Pℤ) (a b : E) :
    f (val P a b) = val P (f a) (f b) := by
  unfold val
  rw [map_aeval,show f.comp (algebraMap ℤ E) = algebraMap ℤ F from Subsingleton.elim _ _,
    show (fun i => f (![a,b] i)) = ![f a,f b] by funext i;fin_cases i <;> rfl]
  rfl

lemma val_mem (P : Pℤ) (L : IntermediateField K F) (x y : F) (hx : x ∈ L) (hy : y ∈ L) :
    val P x y ∈ L := by
  have he := map_val L.val.toRingHom P ⟨x,hx⟩ ⟨y,hy⟩
  change ((val P (⟨x,hx⟩ : L) ⟨y,hy⟩ : L) : F) = val P x y at he
  rw [← he]
  exact Subtype.property _

lemma map_back (P : Pℤ) (x y s : F) (hs : Transcendental K s)
    (hx : x ∈ K⟮s⟯) (hy : y ∈ K⟮s⟯) (hz : val P x y = 0)
    (ht : ¬(IsAlgebraic K x ∧ IsAlgebraic K y)) :
    ∃ X Y : RatFunc K, val P X Y = 0 ∧ ¬(IsAlgebraic K X ∧ IsAlgebraic K Y) := by
  let e := RatFunc.algEquivOfTranscendental s hs
  let f := (K⟮s⟯).val.comp e.toAlgHom
  obtain ⟨u,hu⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨v,hv⟩ := e.surjective ⟨y,hy⟩
  have hu' : f u = x := congrArg Subtype.val hu
  have hv' : f v = y := congrArg Subtype.val hv
  refine ⟨u,v,f.injective ?_,fun h => ht ?_⟩
  · rw [map_zero]
    change f.toRingHom (val P u v) = 0
    rw [map_val]
    change val P (f u) (f v) = 0
    rw [hu',hv',hz]
  · rw [← hu',← hv']
    exact ⟨h.1.algHom f,h.2.algHom f⟩

lemma solve_t [CharZero F] (L : IntermediateField K F) (u v t : F)
    (hu : u ∈ L) (hv : v ∈ L) (hu₀ : u ≠ 0)
    (h : (1+t)*u+(1-t)*v = 0) : t ∈ L := by
  have hne : v-u ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at h
    exact hu₀ (by linear_combination h / 2)
  have he : t = (u+v)/(v-u) := by
    rw [eq_div_iff hne]
    linear_combination -h
  rw [he]
  exact L.div_mem (L.add_mem hu hv) (L.sub_mem hv hu)

lemma val_base (P : Pℤ) (x y : F) :
    aeval ![x,y] (MvPolynomial.map (Int.castRingHom K) P) = val P x y := by
  change eval₂ (algebraMap K F) ![x,y] _ = _
  rw [eval₂_map, show (algebraMap K F).comp (Int.castRingHom K) = algebraMap ℤ F from Subsingleton.elim _ _]
  rfl

lemma val_eq [alg : Algebra ℤ F] (P : Pℤ) (x y : F) :
    aeval ![x,y] P = val P x y := by
  have he : alg = Ring.toIntAlgebra F := Subsingleton.elim _ _
  subst alg
  rfl

set_option maxHeartbeats 2200000 in
lemma rational [CharZero F] [CharZero K] [IsAlgClosed K]
    (l : List (ℤ × ℕ × ℕ)) (hi : Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l)))
    (hd : (poly l).totalDegree = 3)
    (x y : F) (hz : val (poly l) x y = 0) (ht : ¬(IsAlgebraic K x ∧ IsAlgebraic K y))
    (a b : K) (ha : val (poly l) (algebraMap K F a) (algebraMap K F b) = 0)
    (hb : ∀ i, val (pderiv i (poly l)) (algebraMap K F a) (algebraMap K F b) = 0) :
    ∃ X Y : RatFunc K, val (poly l) X Y = 0 ∧ ¬(IsAlgebraic K X ∧ IsAlgebraic K Y) := by
  let A := algebraMap K F a
  let B := algebraMap K F b
  let P := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hd' : P.totalDegree = 3 := by
    unfold P totalDegree
    rw [support_map_of_injective _ (Int.cast_injective (α:=K))]
    exact hd
  have hz' : aeval ![x,y] P = 0 := (val_base (K:=K) _ _ _).trans hz
  let t := x-A
  have ht₀ : t ≠ 0 := sub_ne_zero.mpr (by simpa [A] using no_line_point _ hi hd' x y hz' ht a 0)
  let s := (y-B)/t
  have h₁ : A+t = x := by unfold t; ring
  have h₂ : B+s*t = y := by unfold s; rw [div_mul_cancel₀ _ ht₀]; ring
  have hs := tr_slope _ hi hd' x y hz' ht a b s h₂
  have hu₀ := tr_regular _ hi hd' a b s hs
  rw [val_base] at hu₀
  have hr := rem3_list l A B s t
  rw [trunc l hd] at hr
  dsimp only [rem3] at hr
  rw [h₁,h₂,hz,ha,hb,hb] at hr
  simp only [mul_zero,zero_add,zero_mul,sub_zero,zero_sub,add_zero,neg_eq_zero] at hr
  have he := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 ht₀)
  let L := K⟮s⟯
  have hA : A ∈ L := L.algebraMap_mem a
  have hB : B ∈ L := L.algebraMap_mem b
  have hS : s ∈ L := mem_adjoin_simple_self K s
  have hT := solve_t L _ _ t (val_mem _ L _ _ (L.add_mem hA L.one_mem) (L.add_mem hB hS))
    (val_mem _ L _ _ (L.sub_mem hA L.one_mem) (L.sub_mem hB hS)) hu₀ he
  apply map_back _ x y s hs _ _ hz ht
  · rw [← h₁]
    exact L.add_mem hA hT
  · rw [← h₂]
    exact L.add_mem hB (L.mul_mem hS hT)

end
end Shear


theorem result : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∀ l, one l → (poly l).totalDegree = 3 → ∀ u, ¬ bad l u) := by
  intro poly Z absq high K par one bad l ho hd u hu
  obtain ⟨hi,hn,hp⟩ := ho
  obtain ⟨hu₀,hu₁⟩ := hu
  apply hn
  refine ⟨hi,?_⟩
  intro E inst x y hz
  by_contra ht
  apply hp
  let F := E.toAffine.FunctionField
  let f := algebraMap K F
  let g := algebraMap ℚ K
  have push (P : Shear.Pℤ) (h : Shear.val P u.1 u.2 = 0) :
      Shear.val P (f (g u.1)) (f (g u.2)) = 0 := by
    rw [← Shear.map_val,← Shear.map_val,h,map_zero,map_zero]
  let _ : CharZero F := charZero_of_injective_algebraMap f.injective
  rw [Shear.val_eq] at hz
  obtain ⟨a,b,h,ht'⟩ := Shear.rational l hi hd x y hz ht (g u.1) (g u.2)
    (push _ hu₀) (fun i => push _ (hu₁ i))
  exact ⟨a,b,(Shear.val_eq _ _ _).trans h,ht'⟩
end Singular

namespace Charts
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
abbrev Terms := List (ℤ × ℕ × ℕ)
def Z (l : Terms) := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}
def Xd (v : Option ℚ) : ℚ := if v.isSome then 1 else 0
def Yd (v : Option ℚ) : ℚ := v.getD 1
def D (l : Terms) := {v : Option ℚ | ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * Xd v^t.2.1 * Yd v^t.2.2)).sum = 0}
def move (l w : Terms) (m : ℤ) := let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum
def b (m : ℤ) (x y : ℚ) := (m:ℚ)*x+(m:ℚ)^2*y
def h (m : ℤ) (p : ℚ × ℚ) := 1 - (m:ℚ)*p.1 - (m:ℚ)^2*p.2
def hom (l : Terms) (x y z : ℚ) : ℚ :=
  ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t =>
    (t.1:ℚ) * x^t.2.1 * y^t.2.2 * z^(3-(t.2.1+t.2.2)))).sum

lemma scaled (l : Terms) (x y z d : ℚ) :
    hom l (d*x) (d*y) (d*z) = d^3*hom l x y z := by
  induction l with
  | nil => simp [hom]
  | cons t l ih =>
    by_cases hd : t.2.1 + t.2.2 ≤ 3
    · simp [hom, hd] at ih ⊢
      rw [ih, mul_add]
      congr 1
      rw [mul_pow,mul_pow,mul_pow]
      have hh : d^t.2.1 * d^t.2.2 * d^(3-(t.2.1+t.2.2)) = d^3 := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hd]
      linear_combination (t.1:ℚ) * x^t.2.1 * y^t.2.2 * z^(3-(t.2.1+t.2.2)) * hh
    · simpa [hom,hd] using ih

lemma infinity (l : Terms) (v : Option ℚ) :
    hom l (Xd v) (Yd v) 0 = ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * Xd v^t.2.1 * Yd v^t.2.2)).sum := by
  induction l with
  | nil => simp [hom]
  | cons t l ih =>
    rcases lt_trichotomy (t.2.1+t.2.2) 3 with ht|ht|ht
    · have he : 3 - (t.2.1+t.2.2) ≠ 0 := by omega
      simpa [hom,ht.le,ht.ne,zero_pow he] using ih
    · simp [hom,ht] at ih ⊢
      exact ih
    · simpa [hom,not_le.mpr ht,ht.ne'] using ih

lemma finite_eval (l : Terms) (q : ℚ × ℚ)
    (tr : poly (l.filter (fun t => t.2.1 + t.2.2 ≤ 3)) = poly l) :
    MvPolynomial.aeval ![q.1,q.2] (poly l) = hom l q.1 q.2 1 := by
  rw [← tr]
  simp [poly,hom,map_list_sum,List.map_map,Function.comp_def]

lemma move_eval {l w : Terms} {m : ℤ} (hw : move l w m) (p : ℚ × ℚ) :
    MvPolynomial.aeval ![p.1,p.2] (poly w) = hom l p.1 p.2 (h m p) := by
  unfold move at hw
  rw [hw]
  simp [h,hom,map_list_sum,List.map_map,Function.comp_def]

lemma scale_eq {l w : Terms} {m : ℤ} (hw : move l w m) (p : ℚ × ℚ) (d : ℚ) (hd : d ≠ 0) :
    p ∈ Z w ↔ hom l (d*p.1) (d*p.2) (d*h m p) = 0 := by
  change MvPolynomial.aeval ![p.1,p.2] (poly w) = 0 ↔ _
  rw [move_eval hw,scaled,mul_eq_zero,or_iff_right (pow_ne_zero 3 hd)]
end
end Shear
namespace Shear
noncomputable section
def project (m : ℤ) (x y z : ℚ) : ℚ × ℚ :=
  (x/(z+b m x y), y/(z+b m x y))
def point {l : Terms} (m : ℤ) : (↥(Z l) ⊕ ↥(D l)) → ℚ × ℚ
  | .inl q => project m q.val.1 q.val.2 1
  | .inr v => project m (Xd v.val) (Yd v.val) 0

lemma norm_xyz {m : ℤ} {x y z : ℚ} (hs : z+b m x y ≠ 0)
    {p : ℚ × ℚ} (hp : p = project m x y z) :
    (z+b m x y)*p.1 = x ∧ (z+b m x y)*p.2 = y ∧ (z+b m x y)*h m p = z := by
  subst p
  simp only [project,h]
  refine ⟨by field_simp,by field_simp,?_⟩
  field_simp
  unfold b
  ring

lemma inv_norm {m : ℤ} {p : ℚ × ℚ} {d : ℚ} (hd : d ≠ 0) :
    project m (d*p.1) (d*p.2) (d*h m p) = p := by
  have a : d*h m p + b m (d*p.1) (d*p.2) = d := by unfold b h;ring
  rw [project,a]
  ext <;> field_simp

lemma inf_rel {m : ℤ} {v : Option ℚ} {p : ℚ × ℚ} (hs : 0+b m (Xd v) (Yd v) ≠ 0)
    (hp : p = project m (Xd v) (Yd v) 0) :
    h m p = 0 ∧ (if p.1 = 0 then none else some (p.2/p.1)) = v := by
  obtain ⟨hx,hy,hz⟩ := norm_xyz hs hp
  refine ⟨(mul_eq_zero.mp hz).resolve_left hs,?_⟩
  cases v with
  | none =>
    change _ = (0:ℚ) at hx
    rw [ite_eq_left ((mul_eq_zero.mp hx).resolve_left hs)]
  | some v =>
    change _ = (1:ℚ) at hx
    change _ = v at hy
    have hp₀ : p.1 ≠ 0 := by intro a;rw [a,mul_zero] at hx;norm_num at hx
    rw [ite_eq_right hp₀,Option.some.injEq,div_eq_iff hp₀,← hy]
    linear_combination -p.2 * hx

def safe (l : Terms) (m : ℤ) :=
  (∀ q ∈ Z l, 1 + (m:ℚ)*q.1 + (m:ℚ)^2*q.2 ≠ 0) ∧
  (∀ v ∈ D l, b m (Xd v) (Yd v) ≠ 0)
lemma f_safe {l : Terms} {m : ℤ} (hs : safe l m) (q : ↥(Z l)) :
    1+b m q.val.1 q.val.2 ≠ 0 := by
  rw [b,← add_assoc]
  exact hs.1 q.val q.property
lemma i_safe {l : Terms} {m : ℤ} (hs : safe l m) (v : ↥(D l)) :
    0+b m (Xd v.val) (Yd v.val) ≠ 0 := by
  rw [zero_add]
  exact hs.2 v.val v.property

lemma fin_rel {m : ℤ} {q p : ℚ × ℚ} (hs : 1+b m q.1 q.2 ≠ 0)
    (hp : p = project m q.1 q.2 1) :
    h m p ≠ 0 ∧ (p.1/h m p,p.2/h m p) = q := by
  obtain ⟨hx,hy,hz⟩ := norm_xyz hs hp
  have hn : h m p ≠ 0 := by intro a;rw [a,mul_zero] at hz;norm_num at hz
  refine ⟨hn,Prod.ext ?_ ?_⟩ <;> dsimp only
  · rw [div_eq_iff hn,← hx]
    linear_combination -p.1 * hz
  · rw [div_eq_iff hn,← hy]
    linear_combination -p.2 * hz

lemma point_injective {l : Terms} {m : ℤ} (hs : safe l m) :
    Function.Injective (point (l:=l) m) := by
  intro u w huv
  cases u with
  | inl q =>
    have a := fin_rel (f_safe hs q) (p:=point m (.inl q)) rfl
    cases w with
    | inl r =>
      have c := fin_rel (f_safe hs r) huv
      exact congrArg Sum.inl (Subtype.ext (a.2.symm.trans c.2))
    | inr v => exact (a.1 (inf_rel (i_safe hs v) huv).1).elim
  | inr v =>
    have a := inf_rel (i_safe hs v) (p:=point m (.inr v)) rfl
    cases w with
    | inl q => exact ((fin_rel (f_safe hs q) huv).1 a.1).elim
    | inr r =>
      have c := inf_rel (i_safe hs r) huv
      exact congrArg Sum.inr (Subtype.ext (a.2.symm.trans c.2))


lemma point_mem {l w : Terms} {m : ℤ} (hd : (poly l).totalDegree = 3)
    (hw : move l w m) (hs : safe l m) (u : ↥(Z l) ⊕ ↥(D l)) :
    point m u ∈ Z w := by
  cases u with
  | inl q =>
    obtain ⟨hx,hy,hz⟩ := norm_xyz (f_safe hs q) (p:=point m (.inl q)) rfl
    rw [scale_eq hw _ _ (f_safe hs q),hx,hy,hz,← finite_eval l q.val (trunc l hd)]
    exact q.property
  | inr v =>
    obtain ⟨hx,hy,hz⟩ := norm_xyz (i_safe hs v) (p:=point m (.inr v)) rfl
    rw [scale_eq hw _ _ (i_safe hs v),hx,hy,hz,infinity]
    exact v.property

lemma point_range {l w : Terms} {m : ℤ} (hd : (poly l).totalDegree = 3)
    (hw : move l w m) (p : ℚ × ℚ) (hp : p ∈ Z w) :
    ∃ u : ↥(Z l) ⊕ ↥(D l), point m u = p := by
  by_cases hz : h m p = 0
  · obtain ⟨d,v,hd₀,hx,hy⟩ : ∃ d : ℚ, ∃ v : Option ℚ, d ≠ 0 ∧ d*p.1 = Xd v ∧ d*p.2 = Yd v := by
      by_cases hp₁ : p.1 = 0
      · have hp₂ : p.2 ≠ 0 := by
          intro he
          simp [h,hp₁,he] at hz
        exact ⟨p.2⁻¹,none,inv_ne_zero hp₂,by simp [hp₁,Xd],inv_mul_cancel₀ hp₂⟩
      · exact ⟨p.1⁻¹,some (p.1⁻¹*p.2),inv_ne_zero hp₁,inv_mul_cancel₀ hp₁,rfl⟩
    have ht := (scale_eq hw p d hd₀).mp hp
    rw [hx,hy,hz,mul_zero,infinity] at ht
    refine ⟨.inr ⟨v,ht⟩,?_⟩
    have hu := inv_norm (m:=m) (p:=p) hd₀
    rw [hx,hy,hz,mul_zero] at hu
    exact hu
  · let q := ((h m p)⁻¹*p.1, (h m p)⁻¹*p.2)
    have ht := (scale_eq hw p _ (inv_ne_zero hz)).mp hp
    rw [inv_mul_cancel₀ hz, ← finite_eval l q (trunc l hd)] at ht
    refine ⟨.inl ⟨q,ht⟩,?_⟩
    have hu := inv_norm (m:=m) (p:=p) (inv_ne_zero hz)
    rw [inv_mul_cancel₀ hz] at hu
    exact hu

lemma equiv_charts {l w : Terms} {m : ℤ} (hd : (poly l).totalDegree = 3)
    (hw : move l w m) (hs : safe l m) : Nonempty (↥(Z w) ≃ (↥(Z l) ⊕ ↥(D l))) := by
  let f : (↥(Z l) ⊕ ↥(D l)) → ↥(Z w) := fun u => ⟨point m u,point_mem hd hw hs u⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e => point_injective hs (congrArg Subtype.val e)
    · intro p
      obtain ⟨u,hu⟩ := point_range hd hw p.val p.property
      exact ⟨u,Subtype.ext hu⟩
  exact ⟨(Equiv.ofBijective f hf).symm⟩

end
end Shear



theorem result : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; let move := fun (l w : List (ℤ × ℕ × ℕ)) (m : ℤ) => let X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ); let Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ); let h := 1 - MvPolynomial.C m * X - MvPolynomial.C (m^2) * Y; poly w = ((l.filter (fun t => t.2.1 + t.2.2 ≤ 3)).map (fun t => MvPolynomial.C t.1 * X^t.2.1 * Y^t.2.2 * h^(3-(t.2.1+t.2.2)) : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let safe := fun l (m : ℤ) => (∀ u ∈ Z l, 1 + (m : ℚ)*u.1 + (m : ℚ)^2*u.2 ≠ 0) ∧ (∀ t ∈ D l, (m : ℚ)*(if t.isSome then 1 else 0) + (m : ℚ)^2*t.getD 1 ≠ 0); ∀ (l w : List (ℤ × ℕ × ℕ)) (m : ℤ), (poly l).totalDegree = 3 → move l w m → safe l m → Nonempty (Z w ≃ (↥(Z l) ⊕ ↥(D l)))) := by
  intro poly Z absq high K par one bad C D move safe l w m hd hw hs
  exact Shear.equiv_charts (l:=l) (w:=w) (m:=m) hd hw hs
end Charts

open Polynomial in
lemma choose_safe (Z : Set (ℚ × ℚ)) (D : Set (Option ℚ)) (hz : Z.Finite) (hd : D.Finite) :
    ∃ m : ℤ, (∀ u ∈ Z, 1 + (m : ℚ)*u.1 + (m : ℚ)^2*u.2 ≠ 0) ∧
      (∀ t ∈ D, (m : ℚ)*(if t.isSome then 1 else 0) + (m : ℚ)^2*t.getD 1 ≠ 0) := by
  let P (u : ℚ × ℚ) : ℚ[X] := 1 + X*C u.1 + X^2*C u.2
  let Q (t : Option ℚ) : ℚ[X] := X*C (if t.isSome then 1 else 0) + X^2*C (t.getD 1)
  have hn (u : ℚ × ℚ) : P u ≠ 0 := by
    intro he
    have h := congrArg (eval (0:ℚ)) he
    simp [P] at h
  have ht (t : Option ℚ) : Q t ≠ 0 := by
    intro he
    have h := congrArg (eval (1:ℚ)) he
    have h' := congrArg (eval (-1:ℚ)) he
    cases t with
    | none => norm_num [Q] at h
    | some v =>
      norm_num [Q] at h h'
      linarith
  have hz' : (⋃ u ∈ Z, {x : ℚ | IsRoot (P u) x}).Finite :=
    hz.biUnion fun u _ => finite_setOfPred_isRoot (hn u)
  have hd' : (⋃ t ∈ D, {x : ℚ | IsRoot (Q t) x}).Finite :=
    hd.biUnion fun t _ => finite_setOfPred_isRoot (ht t)
  have hi : Function.Injective (fun m : ℤ => (m : ℚ)) := Int.cast_injective
  obtain ⟨m,hm⟩ := ((hz'.union hd').preimage hi.injOn).exists_notMem
  refine ⟨m,?_,?_⟩
  · intro u hu he
    apply hm
    exact Or.inl (Set.mem_biUnion hu (show IsRoot (P u) (m:ℚ) by simpa only [IsRoot,P,eval_add,eval_mul,eval_one,eval_X,eval_C,eval_pow] using he))
  · intro t ht' he
    apply hm
    exact Or.inr (Set.mem_biUnion ht' (show IsRoot (Q t) (m:ℚ) by simpa only [IsRoot,Q,eval_add,eval_mul,eval_X,eval_C,eval_pow] using he))

set_option maxHeartbeats 1600000 in
theorem Conjectures.CenterManuscripts.CubicFullAffineChart : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; ∀ l, C l → (Z l).Finite → (D l).Finite → ∃ w, C w ∧ Nonempty (Z w ≃ (↥(Z l) ⊕ ↥(D l)))) := by
  intro poly Z absq high K par one bad C D l hl hz hd
  obtain ⟨m,hm⟩ := choose_safe (Z l) (D l) hz hd
  obtain ⟨w,hw,hi,he⟩ := Equation.result l hl.1.1 hl.2.1 m
  have ho := Genus.result l w m hl.1.1 hl.2.1 hw hi he hl.1
  exact ⟨w, ⟨ho, he, Singular.result w ho he⟩, Charts.result l w m hl.2.1 hw hm⟩
