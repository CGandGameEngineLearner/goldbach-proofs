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


theorem Conjectures.CenterManuscripts.CubicSingularParametrization : (by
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

