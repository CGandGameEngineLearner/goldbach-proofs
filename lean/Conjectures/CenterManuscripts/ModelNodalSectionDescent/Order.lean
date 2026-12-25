import Mathlib
import Conjectures.CenterManuscripts.ModelGenericSingularLifts.SingularPlaces
import Conjectures.Erdos.MerelAllDimensions.M014
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Differential

open MvPolynomial IntermediateField Curve WithZero FunctionField
open ChartRanks Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section
namespace NodalCollision

variable {L M : Type} [Field L] [Field M] [Algebra L M] {P : Place L M}
    {x y t : M} {a b : L}

lemma fibreSub (hx : P ∈ fibre L x a) (hy : P ∈ fibre L y b) :
    P ∈ fibre L (x-y) (a-b) := by
  rw [mem_fibre,map_sub (algebraMap L M),sub_sub_sub_comm]
  exact (P.1.map_sub _ _).trans_lt (max_lt hx hy)

lemma fibreSum {ι : Type} (s : Finset ι) {f : ι → M} {g : ι → L}
    (hf : ∀ i, P ∈ fibre L (f i) (g i)) :
    P ∈ fibre L (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mem_fibre]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,mem_fibre,map_add,add_sub_add_comm]
    exact (P.1.map_add _ _).trans_lt (max_lt (hf i) ih)

lemma fibreQuot {A B : L} (hy : P ∈ fibre L y b) (hb : b ≠ 0)
    (hx' : P ∈ fibre L ((x - algebraMap L M a) / t) A)
    (hy' : P ∈ fibre L ((y - algebraMap L M b) / t) B) :
    P ∈ fibre L ((x / y - algebraMap L M (a / b)) / t) ((A * b - a * B) / b^2) := by
  have hb' : algebraMap L M b ≠ 0 := (map_ne_zero_iff _ (algebraMap L M).injective).mpr hb
  have hyne := P.ne_zero_of_valuation_eq (fibre.valuation_eq_one hy hb)
  have H : P ∈ fibre L (algebraMap L M b) b := by simp [mem_fibre]
  have q := fibreSub (mul_mem_fibre hx' H)
    (mul_mem_fibre (show P ∈ fibre L (algebraMap L M a) a by simp [mem_fibre]) hy')
  have eq : (x/y - algebraMap L M (a/b)) / t =
       ((x - algebraMap L M a) / t * algebraMap L M b -
        algebraMap L M a * ((y - algebraMap L M b) / t)) / (y * algebraMap L M b) := by
    rw [map_div₀,div_sub_div _ _ hyne hb']
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [eq,sq,div_eq_mul_inv _ (y * algebraMap L M b), div_eq_mul_inv _ (b*b)]
  exact mul_mem_fibre q (inv_mem_fibre (mul_mem_fibre hy H) (mul_ne_zero hb hb))

lemma sumSlope {n : ℕ} (X : Fin n → M) (V S c : Fin n → L)
    (h : ∀ i, P ∈ fibre L ((X i - algebraMap L M (V i)) / t) (S i))
    (ht : P.ord t = 1) (hne : ∑ i, c i * S i ≠ 0) :
    P.ord (∑ i, algebraMap L M (c i) * X i - algebraMap L M (∑ i, c i * V i)) = 1 := by
  let R := ∑ i, algebraMap L M (c i) * X i - algebraMap L M (∑ i, c i * V i)
  have hr : P ∈ fibre L (R / t) (∑ i, c i * S i) := by
    simp only [R,map_sum,map_mul, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_div,mul_div_assoc]
    exact fibreSum _ fun i => mul_mem_fibre (by simp [mem_fibre]) (h i)
  have tn : t ≠ 0 := P.1.ne_zero_of_ord_eq_one ht
  have eq : P.1 R = P.1 t := by
    have hq := fibre.valuation_eq_one hr hne
    rw [map_div₀,div_eq_one_iff_eq (P.1.ne_zero_iff.mpr tn)] at hq
    exact hq
  exact (P.1.ord_congr eq).trans ht


lemma fibreEval (hx : P ∈ fibre L x a) (hy : P ∈ fibre L y b)
    (p : MvPolynomial (Fin 2) L) :
    P ∈ fibre L (aeval ![x,y] p) (aeval ![a,b] p) :=
  P.aeval_mem_fibre (Fin.forall_fin_two.mpr ⟨hx,hy⟩) p

lemma findParameter {U V : M}
    (h : U * x + V * y = 0)
    (hu : (P.1 U = 1 ∧ P.ord y = 1) ∨ (P.1 V = 1 ∧ P.ord x = 1)) :
    ∃ t : M, P.ord t = 1 ∧ x = V * t ∧ y = -(U * t) := by
  rcases hu with ⟨hU,ho⟩ | ⟨hV,ho⟩
  · have hn := P.ne_zero_of_valuation_eq hU
    refine ⟨-y/U,?_,?_,?_⟩
    · have he : P.1 (-y/U) = P.1 y := by rw [map_div₀,Valuation.map_neg,hU,div_one]
      exact (P.1.ord_congr he).trans ho
    · rw [← mul_div_assoc,eq_div_iff hn]
      linear_combination h
    · field_simp
  · have hn := P.ne_zero_of_valuation_eq hV
    refine ⟨x/V,?_,by field_simp,?_⟩
    · have he : P.1 (x/V) = P.1 x := by rw [map_div₀,hV,div_one]
      exact (P.1.ord_congr he).trans ho
    · rw [← mul_div_assoc,← neg_div,eq_div_iff hn]
      linear_combination h

lemma slopeParameter (G : MvPolynomial (Fin 2) L)
    (hx : P ∈ fibre L x a) (hy : P ∈ fibre L y b)
    (hg : aeval ![x,y] G = 0) (hq : aeval ![a,b] G = 0)
    (hs : (aeval ![a,b] (pderiv 0 G) ≠ 0 ∧ P.ord (y - algebraMap L M b) = 1) ∨
      (aeval ![a,b] (pderiv 1 G) ≠ 0 ∧ P.ord (x - algebraMap L M a) = 1))
    (htay : ∀ p : MvPolynomial (Fin 2) L, ∃ A B : MvPolynomial (Fin 2) L,
      p - C (aeval ![a,b] p) = A * (X 0 - C a) + B * (X 1 - C b) ∧
      aeval ![a,b] A = aeval ![a,b] (pderiv 0 p) ∧
      aeval ![a,b] B = aeval ![a,b] (pderiv 1 p)) :
    ∃ t : M, P.ord t = 1 ∧ ∀ p : MvPolynomial (Fin 2) L,
      P ∈ fibre L ((aeval ![x,y] p - algebraMap L M (aeval ![a,b] p)) / t)
        (aeval ![a,b] (pderiv 1 G) * aeval ![a,b] (pderiv 0 p) -
          aeval ![a,b] (pderiv 0 G) * aeval ![a,b] (pderiv 1 p)) := by
  have T (p : MvPolynomial (Fin 2) L) : ∃ U V : M,
      aeval ![x,y] p - algebraMap L M (aeval ![a,b] p) =
        U * (x - algebraMap L M a) + V * (y - algebraMap L M b) ∧
      P ∈ fibre L U (aeval ![a,b] (pderiv 0 p)) ∧
      P ∈ fibre L V (aeval ![a,b] (pderiv 1 p)) := by
    obtain ⟨A,B,he,hA,hB⟩ := htay p
    refine ⟨aeval ![x,y] A, aeval ![x,y] B,?_, hA ▸ fibreEval hx hy A, hB ▸ fibreEval hx hy B⟩
    simpa only [map_sub,map_add,map_mul,aeval_X,aeval_C,Matrix.cons_val_zero,
      Matrix.cons_val_one] using congrArg (aeval ![x,y]) he
  obtain ⟨U,V,he,hU,hV⟩ := T G
  rw [hg,hq,map_zero,sub_zero] at he
  obtain ⟨t,ht,et,ft⟩ := findParameter he.symm
    (hs.imp (And.imp_left (fibre.valuation_eq_one hU)) (And.imp_left (fibre.valuation_eq_one hV)))
  refine ⟨t,ht,fun p => ?_⟩
  obtain ⟨A,B,ep,hA,hB⟩ := T p
  have eq : (aeval ![x,y] p - algebraMap L M (aeval ![a,b] p)) / t = V * A - U * B := by
    rw [ep,et,ft,div_eq_iff (P.1.ne_zero_of_ord_eq_one ht)]
    ring
  rw [eq]
  exact fibreSub (mul_mem_fibre hV hA) (mul_mem_fibre hU hB)


local instance primeL (cd : CurveData) :
    (Ideal.span {fE cd.L cd.l}).IsPrime := planeCoord_isPrime cd.fL_irred
local instance primeF (cd : CurveData) :
    (Ideal.span {fE cd.F cd.l}).IsPrime := planeCoord_isPrime cd.fF_irred

-- The scalar extension and the coordinate exchange below use
-- sariabell, ModelGenericSingularLifts, eb74bfe74.
lemma first_eq (cd : CurveData) :
    cd.genYL = ∑ i, algebraMap cd.L (PF cd) (scalar cd (Fin.castAdd cd.n i)) *
      cd.sig cd.L cd.fL_irred i := by
  dsimp only [CurveData.genYL,CurveData.genY]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, cd.planeFuncMapEq_sig cd.fF_irred cd.fL_irred i]
  congr 1
  exact (planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)).commutes _

variable {cd : CurveData} {u : Y cd} {Q : Place cd.L (PF cd)}

lemma velocityOrder (hx : Q ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy : Q ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2) (hv : velY u ≠ 0)
    (t : PF cd) (ht : Q.ord t = 1) (he : ∀ a : AList, Q ∈ fibre cd.L
      ((cd.evalC cd.L cd.fL_irred a - algebraMap cd.L (PF cd) (val cd a u.val)) / t)
      (tan u a)) :
    Q.ord (cd.genYL - algebraMap cd.L (PF cd) (xy cd 0 u)) = 1 := by
  have hD : Q ∈ fibre cd.L (cd.evalC cd.L cd.fL_irred cd.D) (val cd cd.D u.val) := by
    rw [← extK]
    exact fibreEval hx hy (fE cd.L cd.D)
  rw [first_eq]
  exact sumSlope (cd.sig cd.L cd.fL_irred) (fun i => sectionVal cd i u)
    (fun i => (tan u (cd.r i) * val cd cd.D u.val - val cd (cd.r i) u.val * tan u cd.D) /
      val cd cd.D u.val ^ 2)
    (fun i => scalar cd (Fin.castAdd cd.n i))
    (fun i => fibreQuot hD u.property.2 (he (cd.r i)) (he cd.D)) ht hv

lemma exchange {G : MvPolynomial (Fin 2) L}
    (hx : P ∈ fibre L x a) (hy : P ∈ fibre L y b)
    (hg : aeval ![x,y] G = 0) (hq : aeval ![a,b] G = 0)
    (hs : aeval ![a,b] (pderiv 0 G) ≠ 0 ∨ aeval ![a,b] (pderiv 1 G) ≠ 0)
    (hd : ∀ (p : MvPolynomial (Fin 2) L) (r s : M) (c d : L),
      P ∈ fibre L r c → P ∈ fibre L s d → aeval ![r,s] p = 0 → aeval ![c,d] p = 0 →
      aeval ![c,d] (pderiv 1 p) ≠ 0 → ({r,s} : Set M) = {x,y} →
      P.ord (r - algebraMap L M c) = 1) :
    (aeval ![a,b] (pderiv 0 G) ≠ 0 ∧ P.ord (y - algebraMap L M b) = 1) ∨
    (aeval ![a,b] (pderiv 1 G) ≠ 0 ∧ P.ord (x - algebraMap L M a) = 1) := by
  rcases hs with h0 | h1
  · let sw := MvPolynomial.rename (Equiv.swap 0 1) G
    have ex : ![y,x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x,y] := by ext i; fin_cases i <;> rfl
    have ea : ![b,a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a,b] := by ext i; fin_cases i <;> rfl
    have hp : pderiv 1 sw = MvPolynomial.rename (Equiv.swap 0 1) (pderiv 0 G) := by
      simpa [sw] using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 G
    refine Or.inl ⟨h0, hd sw y x b a hy hx ?_ ?_ ?_ (Set.pair_comm ..)⟩
    · rwa [show sw = MvPolynomial.rename (Equiv.swap 0 1) G from rfl, aeval_rename,ex]
    · rwa [show sw = MvPolynomial.rename (Equiv.swap 0 1) G from rfl, aeval_rename,ea]
    · rwa [hp,aeval_rename,ea]
  · exact Or.inr ⟨h1, hd G x y a b hx hy hg hq h1 rfl⟩


open Conjectures.CenterManuscripts.ModelGenericSingularLifts

lemma order_one (hx : Q ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) u.val.1)
    (hy : Q ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) u.val.2)
    (hu : Smooth u) (hv : velY u ≠ 0) :
    Q.ord (cd.genYL - algebraMap cd.L (PF cd) (xy cd 0 u)) = 1 := by
  let : IsFunctionField cd.L (PF cd) := planeFunc_isFunctionField cd cd.fL_irred
  have hg : aeval ![cd.coordX cd.L cd.fL_irred,cd.coordY cd.L cd.fL_irred]
      (fE cd.L cd.l) = 0 := (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
  have hq : aeval ![u.val.1,u.val.2] (fE cd.L cd.l) = 0 :=
    (extK cd cd.l u.val).trans u.property.1
  have hs : grad u cd.l 0 ≠ 0 ∨ grad u cd.l 1 ≠ 0 := by
    obtain ⟨i,hi⟩ := hu
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have ho := exchange hx hy hg hq hs (fun p r s c d hr ht hp he hd e =>
    (smooth_dy_localAt_eq hp (by rw [e]; exact planeFunc_adjoin_eq_top cd cd.fL_irred)
      he hd hr ht).2)
  obtain ⟨t,ht,h⟩ := slopeParameter (fE cd.L cd.l) hx hy hg hq ho
    (fun p => bivariate_taylor p u.val.1 u.val.2)
  apply velocityOrder hx hy hv t ht
  intro a
  rw [← extK]
  exact h (fE cd.L a)

end NodalCollision
