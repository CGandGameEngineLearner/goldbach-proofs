import Mathlib
import Conjectures.CenterManuscripts.QuarticGenericBranches
import Conjectures.CenterManuscripts.QuarticLaurentNormalization

/-! A polynomial orbit fixes every unit of the normalization. At a double
point of a fibre its two lifts impose different linear equations, trapping the
entire orbit. This rules out every nonconstant orbit of the parameter. -/

open Polynomial

namespace FixedUnit
variable {A F : Type} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

omit [IsDomain A] [IsFractionRing A F] in
lemma regular (σ : A →+* Polynomial F) (j : F →+* RatFunc F)
    (e : ∀ a, j (algebraMap A F a) = algebraMap (Polynomial F) (RatFunc F) (σ a))
    {u : F} (h : IsIntegral A u) :
    ∃ p : Polynomial F, algebraMap (Polynomial F) (RatFunc F) p = j u := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  obtain ⟨p,hp,h⟩ := h
  refine ⟨p.map σ,hp.map σ,?_⟩
  have eq : j.comp (algebraMap A F) = (algebraMap (Polynomial F) (RatFunc F)).comp σ :=
    RingHom.ext e
  rw [eval₂_map,← eq,← hom_eval₂,h,map_zero]

theorem fix (σ : A →+* Polynomial F) (e0 : ∀ a, (σ a).eval 0 = algebraMap A F a) :
    ∃ j : F →+* RatFunc F,
      (∀ a, j (algebraMap A F a) = algebraMap (Polynomial F) (RatFunc F) (σ a)) ∧
      ∀ u : F, u ≠ 0 → IsIntegral A u → IsIntegral A u⁻¹ → j u = RatFunc.C u := by
  let i := algebraMap (Polynomial F) (RatFunc F)
  have inj : Function.Injective σ := fun a b h => IsFractionRing.injective A F
    (by rw [← e0,← e0,h])
  have ii : Function.Injective i := RatFunc.algebraMap_injective _
  have h : Function.Injective (i.comp σ) := ii.comp inj
  let j : F →+* RatFunc F := IsFractionRing.lift h
  have e (a) : j (algebraMap A F a) = i (σ a) := IsFractionRing.lift_algebraMap h a
  refine ⟨j,e,?_⟩
  intro u nu hu hv
  obtain ⟨p,hp⟩ := regular σ j e hu
  obtain ⟨q,hq⟩ := regular σ j e hv
  have pu : IsUnit p := by
    refine isUnit_iff_exists_inv.mpr ⟨q,ii ?_⟩
    change i p = _ at hp
    change i q = _ at hq
    rw [map_mul,hp,hq,← map_mul,mul_inv_cancel₀ nu,map_one,map_one]
  obtain ⟨c,_,rfl⟩ := Polynomial.isUnit_iff.mp pu
  obtain ⟨a,b,bd,ab⟩ := IsFractionRing.div_surjective A u
  have bn := mem_nonZeroDivisors_iff_ne_zero.mp bd
  have n : algebraMap A F b ≠ 0 :=
    fun l => bn (IsFractionRing.injective A F (l.trans (map_zero _).symm))
  have v := (div_eq_iff n).mp ab
  have p0 : σ a = C c * σ b := by
    apply ii
    rw [map_mul,← e,← e,v,map_mul]
    exact congrArg (· * j (algebraMap A F b)) hp.symm
  have k := congrArg (eval 0) p0
  rw [eval_mul,eval_C,e0,e0] at k
  rw [← hp,RatFunc.algebraMap_C,mul_right_cancel₀ n (k.symm.trans v)]

end FixedUnit

namespace ParametricFibre
open MvPolynomial
variable {K F L I : Type} [Field K] [Field F] [Algebra K F] [Field L]

lemma specialize (inc : MvPolynomial (Option I) K →+* F) (inj : Function.Injective inc)
    (cc : ∀ k, inc (MvPolynomial.C k) = algebraMap K F k)
    (B : Subalgebra K F)
    (hb : B = Algebra.adjoin K (insert (inc (MvPolynomial.X none))
      (insert (inc (MvPolynomial.X none))⁻¹ (Set.range fun j => inc (MvPolynomial.X (some j))))))
    (u : B) (hu : u.val = inc (MvPolynomial.X none))
    (z : I → B) (hz : ∀ i, (z i).val = inc (MvPolynomial.X (some i)))
    (ρ : K →+* L) (s : L) (ns : s ≠ 0) (v : I → L) :
    ∃ ψ : B →+* L, ψ u=s ∧ (∀ i, ψ (z i)=v i) ∧
      (∀ c, ψ (algebraMap K B c) = ρ c) := by
  let X₀ := (MvPolynomial.X none : MvPolynomial (Option I) K)
  have im (p) : inc p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [cc];exact B.algebraMap_mem _
    | add f g a b => rw [map_add];exact B.add_mem a b
    | mul_X f j a =>
      rw [map_mul]
      apply B.mul_mem a
      cases j with
      | none => rw [← hu];exact u.property
      | some j => rw [← hz];exact (z j).property
  let f := inc.codRestrict B.toSubring im
  let _ := f.toAlgebra
  have i : (inc X₀)⁻¹ ∈ B := by rw [hb];exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have nx : inc X₀ ≠ 0 := fun h => prime_X.ne_zero (inj (h.trans (map_zero _).symm))
  have unit : IsUnit (algebraMap (MvPolynomial (Option I) K) B X₀) :=
    isUnit_iff_exists_inv.mpr ⟨⟨_,i⟩,Subtype.ext (mul_inv_cancel₀ nx)⟩
  let _ : IsLocalization.Away X₀ B := IsLocalization.Away.mk X₀ unit (by
    intro b
    obtain ⟨n,r,hr⟩ := InverseChart.denominators B inc inj cc hb b.val b.property
    exact ⟨n,r,Subtype.ext (by rw [Subalgebra.coe_mul,Subalgebra.coe_pow];exact hr)⟩)
    (fun a b e => ⟨0,by rw [inj (show inc a = inc b from congrArg Subtype.val e)]⟩)
  let q := MvPolynomial.eval₂Hom ρ (fun i : Option I => i.elim s v)
  have hq : IsUnit (q X₀) := by simpa [q,X₀] using ns
  let ψ : B →+* L := IsLocalization.Away.lift X₀ hq
  have e (p) (b : B) (h : b.val = inc p) : ψ b = q p :=
    (congrArg ψ (show b = algebraMap _ B p from Subtype.ext h)).trans
      (IsLocalization.Away.lift_eq X₀ hq p)
  exact ⟨ψ,by rw [e _ u hu];simp [q],fun i => by rw [e _ _ (hz i)];simp [q],
    fun c => by rw [e (MvPolynomial.C c) _ (cc c).symm];simp [q]⟩

lemma agree (A B : Subalgebra K F) (le : A ≤ B) (S : Set F)
    (ha : A = Algebra.adjoin K S) (P : A →+* L) (Q : B →+* L)
    (const : ∀ k, Q (algebraMap K B k) = P (algebraMap K A k))
    (base : ∀ a : A, a.val ∈ S → Q (Subalgebra.inclusion le a) = P a) :
    ∀ a : A, Q (Subalgebra.inclusion le a) = P a := by
  let R := Q.comp (Subalgebra.inclusion le).toRingHom
  rintro ⟨a,h⟩
  have r : ∀ (x : F) (hx : x ∈ Algebra.adjoin K S), ∀ hy : x ∈ A, R ⟨x,hy⟩ = P ⟨x,hy⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact fun hy => base ⟨x,hy⟩ hx
    | algebraMap k => exact fun _ => const k
    | add x y h k e f =>
      rw [← ha] at h k
      intro _
      change R (⟨x,h⟩ + ⟨y,k⟩) = P (⟨x,h⟩ + ⟨y,k⟩)
      rw [map_add,map_add,e,f]
    | mul x y h k e f =>
      rw [← ha] at h k
      intro _
      change R (⟨x,h⟩ * ⟨y,k⟩) = P (⟨x,h⟩ * ⟨y,k⟩)
      rw [map_mul,map_mul,e,f]
  exact r a (by rwa [← ha]) h

end ParametricFibre

namespace ParametricFibre

variable {K L A : Type} [Field K] [CommRing A] [Algebra K A] [Field L]

noncomputable def atTime (σ : A →ₐ[K] Polynomial A) (i : A →+* L) (r : L) : A →+* L :=
  (eval₂RingHom i r).comp σ.toRingHom

lemma time_val (σ : A →ₐ[K] Polynomial A) (i : A →+* L) (r : L) (a : A) :
    atTime σ i r a = eval r ((σ a).map i) := (eval_map _ _).symm

lemma time_base (σ : A →ₐ[K] Polynomial A) (i : A →+* L) (r : L) (k : K) :
    atTime σ i r (algebraMap K A k) = i (algebraMap K A k) := by
  rw [time_val,σ.commutes,Polynomial.algebraMap_apply,map_C,eval_C]

lemma time_zero {σ : A →ₐ[K] Polynomial A} (i : A →+* L) (a : A)
    (h₀ : ∀ a, eval 0 (σ a) = a) : atTime σ i 0 a = i a := by
  rw [time_val]
  simp [h₀]

lemma shift [Infinite K] {σ : A →ₐ[K] Polynomial A}
    (h : ∀ (s t : K) (a : A), eval (algebraMap K A (s+t)) (σ a) =
      eval (algebraMap K A s) (σ (eval (algebraMap K A t) (σ a))))
    (i : A →+* L) (r : L) (k : K) (a : A) :
    atTime σ i r (eval (algebraMap K A k) (σ a)) =
      atTime σ i (r+i (algebraMap K A k)) a := by
  let j := i.comp (algebraMap K A)
  let b := eval (algebraMap K A k) (σ a)
  have eq : ((σ b).map i) = ((σ a).map i).comp (X+C (j k)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective j.injective).mono
    rintro _ ⟨s,rfl⟩
    change eval (j s) ((σ b).map i) = _
    rw [eval_comp,eval_add,eval_X,eval_C,← map_add]
    unfold j
    rw [RingHom.comp_apply,RingHom.comp_apply,eval_map_apply,eval_map_apply,h]
  rw [time_val,time_val,eq,eval_comp,eval_add,eval_X,eval_C]
  rfl

lemma fixed_of_miss [IsAlgClosed L] (σ : A →ₐ[K] Polynomial A)
    (i : A →+* L) (a : A) (v : L) (h : ∀ r, atTime σ i r a ≠ v) :
    ∀ r, atTime σ i r a = atTime σ i 0 a := by
  let p := (σ a).map i
  have d : (p-C v).degree = 0 := by
    by_contra ne
    obtain ⟨r,e⟩ := IsAlgClosed.exists_root (p-C v) ne
    rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at e
    exact h r ((time_val _ _ _ _).trans e)
  have l := natDegree_eq_of_degree_eq_some d
  rw [natDegree_sub_C] at l
  intro r
  rw [time_val,time_val]
  change eval r p = eval 0 p
  rw [eq_C_of_natDegree_eq_zero l,eval_C,eval_C]

/-- A value that traps a translated orbit forces the orbit to be constant. -/
lemma trapped [Infinite K] [IsAlgClosed L] (σ : A →ₐ[K] Polynomial A)
    (i : A →+* L) (a : A) (v : L)
    (h : ∀ r, atTime σ i r a = v → ∀ k : K, atTime σ i (r+i (algebraMap K A k)) a = v) :
    ∀ r, atTime σ i r a = atTime σ i 0 a := by
  by_cases w : ∃ r, atTime σ i r a = v
  · obtain ⟨s,hs⟩ := w
    let f (k : K) := s+i (algebraMap K A k)
    have hf : Function.Injective f := fun _ _ e => (i.comp (algebraMap K A)).injective
      (add_left_cancel e)
    have eq : (σ a).map i = C v := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective hf).mono
      rintro _ ⟨k,rfl⟩
      change eval (f k) _ = eval (f k) _
      rw [eval_C,← time_val]
      exact h s hs k
    intro r;rw [time_val,time_val,eq,eval_C,eval_C]
  exact fixed_of_miss σ i a v (not_exists.mp w)

lemma end_fixed {σ : A →ₐ[K] Polynomial A} (i : A →+* L) (hi : Function.Injective i)
    (h₀ : ∀ a, eval 0 (σ a) = a) [Infinite L] (a : A)
    (h : ∀ r, atTime σ i r a = atTime σ i 0 a) : σ a=C a := by
  apply Polynomial.map_injective i hi
  apply Polynomial.funext
  intro r
  rw [← time_val,h,time_zero _ _ h₀,map_C,eval_C]

end ParametricFibre

namespace ParametricFibre

variable {K F A L : Type} [Field K] [Field F] [Field L] [CommRing A] [Algebra K A]
    [IsDomain A] [Algebra A F] [IsFractionRing A F]

lemma equations {σ : A →ₐ[K] Polynomial A} (h₀ : ∀ a, eval 0 (σ a) = a)
    (x y c : A) (u : F) (nu : u ≠ 0) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F x*u=(u-2)^2*(1+algebraMap A F c*(u-2)))
    (hy : algebraMap A F y*u=(u-2)^4) (l : F →+* L) (r : L) :
    let g := atTime σ (l.comp (algebraMap A F)) r
    g x*l u=(l u-2)^2*(1+g c*(l u-2)) ∧ g y*l u=(l u-2)^4 := by
  let i := algebraMap A F
  let b := algebraMap (Polynomial F) (RatFunc F)
  let f := (mapRingHom i).comp σ.toRingHom
  have h (a) : (f a).eval 0 = i a := by simp [f,h₀]
  obtain ⟨j,e,d⟩ := FixedUnit.fix f h
  have hu := d u nu mu mi
  have x' : f x * C u=(C u-2)^2*(1+f c*(C u-2)) := by
    apply RatFunc.algebraMap_injective F
    have k := congrArg j hx
    simp only [map_mul,map_pow,map_one,map_sub,map_ofNat,map_add,e,hu] at k
    simpa only [map_mul,map_pow,map_one,map_sub,map_ofNat,map_add,RatFunc.algebraMap_C] using k
  have y' : f y*C u = (C u-2)^4 := by
    apply RatFunc.algebraMap_injective F
    have k := congrArg j hy
    simp only [map_mul,map_pow,map_sub,map_ofNat,e,hu] at k
    simpa only [map_mul,map_pow,map_sub,map_ofNat,RatFunc.algebraMap_C] using k
  intro g
  let m := eval₂RingHom l r
  have mf (a : A) : m (f a) = g a := eval₂_map i l r
  have mc : m (C u) = l u := eval₂_C _ _
  constructor
  · simpa only [map_mul,map_pow,map_one,map_sub,map_ofNat,map_add,mf,mc] using congrArg m x'
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,mf,mc] using congrArg m y'

omit [IsDomain A] in
lemma fixed_square_sum [CharZero L] [IsAlgClosed L] {r : ℕ} (hr : r=1 ∨ r=2)
    (σ : A →ₐ[K] Polynomial A) (i : A →+* L) (Z : Fin r → A)
    (e : ∀ v, ∑ j, (atTime σ i v (Z j))^2 = ∑ j, (atTime σ i 0 (Z j))^2)
    (nz : ∑ j, (atTime σ i 0 (Z j))^2 ≠ 0) :
    ∀ j v, atTime σ i v (Z j) = atTime σ i 0 (Z j) := by
  rcases hr with rfl|rfl
  · simp only [Fin.sum_univ_one] at e nz
    intro j
    rw [Subsingleton.elim j 0]
    apply fixed_of_miss σ i _ 0
    intro v h
    exact nz ((e v).symm.trans (by simp [h]))
  simp only [Fin.sum_univ_two] at e nz
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1:L) (show 0 < 2 by decide)
  have f (b : L) (hb : b^2= -1) (v : L) :
      atTime σ i v (Z 0)+b*atTime σ i v (Z 1) = atTime σ i 0 (Z 0)+b*atTime σ i 0 (Z 1) := by
    let p := (σ (Z 0)).map i + C b*(σ (Z 1)).map i
    have ep (s : L) : eval s p = atTime σ i s (Z 0) + b*atTime σ i s (Z 1) := by
      rw [time_val,time_val];simp [p]
    have d : p.degree = 0 := by
      by_contra ne
      obtain ⟨s,hs⟩ := IsAlgClosed.exists_root p ne
      rw [IsRoot.def,ep,add_eq_zero_iff_eq_neg] at hs
      apply nz
      rw [← e s,hs,neg_sq,mul_pow,hb];ring
    rw [← ep,← ep,eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some d),eval_C,eval_C]
  intro j v
  have h := f a ha v
  have g := f (-a) (by rw [neg_sq,ha]) v
  fin_cases j
  · dsimp;linear_combination (h+g)/2
  · have na : a ≠ 0 := by intro j;simp [j] at ha
    apply mul_left_cancel₀ na
    dsimp;linear_combination (h-g)/2

end ParametricFibre


namespace ParametricFibre
variable {K F L I : Type} [Field K] [Field F] [Algebra K F] [Field L] [Fintype I]

def param {R : Type} [CommRing R] (i e : ℕ) (w : R) :=
  73*(5*((i+((e+w)^2+e))^2+i)+3)

lemma push (i e : ℕ) {A B : Subalgebra K F} (le : A ≤ B)
    (x y : A) (z : I → A) (u : B)
    (ha : A = Algebra.adjoin K (insert x.val (insert y.val (Set.range fun i => (z i).val))))
    (c : A) (hc : c = param i e (∑ j, (z j)^2))
    (hx : x.val*u.val=(u.val-2)^2*(1+c.val*(u.val-2)))
    (hy : y.val*u.val=(u.val-2)^4)
    (P : A →+* L) (Q : B →+* L) (s : L) (hs : s ≠ 0)
    (qu : Q u=s)
    (qz : ∀ i, Q (Subalgebra.inclusion le (z i)) = P (z i))
    (qc : ∀ k, Q (algebraMap K B k) = P (algebraMap K A k))
    (px : P x*s=(s-2)^2*(1+P c*(s-2)))
    (py : P y*s=(s-2)^4)
    (a b : A) (hab : a.val*u.val=(u.val-2)^2*(1+b.val*(u.val-2))) :
    P a*s=(s-2)^2*(1+P b*(s-2)) := by
  have t : ((2:B):F) = 2 := map_ofNat (algebraMap B F) 2
  let j := Subalgebra.inclusion le
  have eqc : Q (j c) = P c := by
    rw [hc]
    simp only [param,map_add,map_mul,map_pow,map_ofNat,map_natCast,map_sum,j,qz]
  have eqx : Q (j x) = P x := by
    have eq : j x*u=(u-2)^2*(1+j c*(u-2)) := Subtype.ext (by simpa [j,t] using hx)
    apply mul_right_cancel₀ hs
    rw [px,← qu,← map_mul,eq,map_mul,map_add,map_one,map_mul,map_pow,map_sub,map_ofNat,eqc]
  have eqy : Q (j y) = P y := by
    have eq : j y*u=(u-2)^4 := Subtype.ext (by simpa [j,t] using hy)
    apply mul_right_cancel₀ hs
    rw [py,← qu,← map_mul,eq,map_pow,map_sub,map_ofNat]
  have all : ∀ a, Q (j a)=P a := by
    apply agree A B le _ ha P Q qc
    intro w hw
    rcases hw with h|h|⟨i,h⟩
    · rw [show w = x from Subtype.ext h];exact eqx
    · rw [show w = y from Subtype.ext h];exact eqy
    · rw [show w = z i from Subtype.ext h.symm];exact qz i
  have eq : j a*u=(u-2)^2*(1+j b*(u-2)) := Subtype.ext (by simpa [j,t] using hab)
  rw [← all a,← all b,← qu,← map_mul,eq,map_mul,map_add,map_one,map_mul,map_pow,map_sub,map_ofNat]

lemma at_const {A : Subalgebra K F} (σ : A →ₐ[K] Polynomial A) (k : K) (a : A) :
    atTime σ (algebraMap A F) (algebraMap K F k) a =
      (eval (algebraMap K A k) (σ a)).val := by
  rw [time_val,IsScalarTower.algebraMap_apply K A F,eval_map_apply];rfl

lemma branch [CharZero K] [Algebra K L] [IsAlgClosed L] (t : L) (ht : Transcendental K t)
    (n : t+2 ≠ 0) :
    ∃ s d : L, s+2 ≠ 0 ∧ s^4*(t+2)=t^4*(s+2) ∧
    ∀ c x, x*(t+2)=t^2*(1+c*t) → (x*(s+2)=s^2*(1+c*s) ↔ c=d) := by
  obtain ⟨f,card,p⟩ := Conjectures.CenterManuscripts.QuarticGenericBranches K L t ht
  have ne : ∃ s : L, s^4*(t+2)=t^4*(s+2) ∧ s ≠ t := by
    by_contra! h
    have w : {s : L | s^4*(t+2)=t^4*(s+2)} ⊆ {t} := fun _ hs => h _ hs
    have v := Set.ncard_le_ncard w
    rw [card,Set.ncard_singleton] at v
    omega
  obtain ⟨s,hs,e⟩ := ne
  obtain ⟨_,m,g⟩ := p s hs e
  refine ⟨s,-1/t-1/s,m,hs,?_⟩
  intro c x hx
  rw [← g c,← hx,← mul_right_inj' n]
  constructor <;> intro v <;> linear_combination -v

end ParametricFibre

namespace ParametricFibre
variable {K F L I : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    [Field L] [IsAlgClosed L] [Algebra K L] [Fintype I]

lemma force {A B : Subalgebra K F} (le : A ≤ B)
    (frac : IsFractionRing A F)
    (x y : A) (z : I → A) (u : B)
    (ha : A = Algebra.adjoin K (insert x.val (insert y.val (Set.range fun i => (z i).val))))
    (i e : ℕ) (c : A) (hc : c = param i e (∑ j, (z j)^2))
    (hx : x.val*u.val=(u.val-2)^2*(1+c.val*(u.val-2)))
    (hy : y.val*u.val=(u.val-2)^4)
    (hu : u.val ≠ 0) (mu : IsIntegral A u.val) (mi : IsIntegral A u.val⁻¹)
    (inc : MvPolynomial (Option I) K →+* F) (inj : Function.Injective inc)
    (cc : ∀ k, inc (MvPolynomial.C k) = algebraMap K F k)
    (hb : B = Algebra.adjoin K (insert (inc (MvPolynomial.X none))
      (insert (inc (MvPolynomial.X none))⁻¹ (Set.range fun j => inc (MvPolynomial.X (some j))))))
    (uu : u.val = inc (MvPolynomial.X none))
    (zz : ∀ j, (z j).val = inc (MvPolynomial.X (some j)))
    (σ : A →ₐ[K] Polynomial A) (h₀ : ∀ a, eval 0 (σ a) = a)
    (h : ∀ (s t : K) (a : A), eval (algebraMap K A (s+t)) (σ a) =
      eval (algebraMap K A s) (σ (eval (algebraMap K A t) (σ a))))
    (l : F →+* L) (ht : Transcendental K (l u.val-2)) :
    σ x=C x ∧ σ y=C y ∧ σ c=C c := by
  let α := l.comp (algebraMap A F)
  have ai : Function.Injective α := l.injective.comp (IsFractionRing.injective A F)
  let g := atTime σ α
  let t := l u.val - 2
  have eq : t+2=l u.val := sub_add_cancel _ _
  have nu : t+2 ≠ 0 := by rw [eq];exact fun e => hu (l.injective (e.trans (map_zero _).symm))
  have E (r : L) : g r x*(t+2) = t^2*(1+g r c*t) ∧ g r y*(t+2)=t^4 := by
    rw [eq]
    exact equations h₀ x y c u.val hu mu mi hx hy l r
  obtain ⟨s,d,ns,hs,collision⟩ := branch t ht nu
  have fix : ∀ r, g r c = g 0 c := by
    apply trapped σ α c d
    intro r hit k
    let P := g r
    have px : P x*(s+2) = s^2*(1+P c*s) := (collision _ _ (E r).1).mpr hit
    have py : P y*(s+2) = s^4 := by
      apply mul_right_cancel₀ nu
      linear_combination (s+2)*(E r).2 - hs
    let j := Subalgebra.inclusion le
    obtain ⟨Q,qu,qz,qc⟩ := specialize inc inj cc B hb u uu (fun i => j (z i)) zz
      (P.comp (algebraMap K A)) (s+2) ns (fun i => P (z i))
    let a := eval (algebraMap K A k) (σ x)
    let b := eval (algebraMap K A k) (σ c)
    have ab : a.val*u.val=(u.val-2)^2*(1+b.val*(u.val-2)) := by
      have l' := (equations h₀ x y c u.val hu mu mi hx hy (RingHom.id F) (algebraMap K F k)).1
      change atTime σ (algebraMap A F) (algebraMap K F k) x * u.val =
        (u.val-2)^2*(1+atTime σ (algebraMap A F) (algebraMap K F k) c * (u.val-2)) at l'
      rw [at_const,at_const] at l'
      exact l'
    have w := push i e le x y z u ha c hc hx hy P Q (s+2) ns qu qz qc (by simpa using px) (by simpa using py) a b ab
    unfold P g a b at w
    rw [shift h,shift h,add_sub_cancel_right] at w
    exact (collision _ _ (E _).1).mp w
  refine ⟨end_fixed α ai h₀ x ?_,end_fixed α ai h₀ y ?_,end_fixed α ai h₀ c fix⟩
  · intro r
    apply mul_right_cancel₀ nu
    change g r x * _ = g 0 x * _
    rw [(E r).1,(E 0).1,fix]
  intro r
  exact mul_right_cancel₀ nu ((E r).2.trans (E 0).2.symm)

end ParametricFibre

namespace ParametricFibre
variable {K L A : Type} [Field K] [CommRing A] [Algebra K A] [Field L] [IsAlgClosed L] [CharZero L]

omit [IsAlgClosed L] in
lemma separate (i e : ℕ) : param i e (0:L) ≠ param i e 1 := by
  have s : StrictMono (fun n : ℕ => n^2) := fun _ _ h => Nat.pow_lt_pow_left h (by decide)
  have v : 73*(5*((i+((e+0)^2+e))^2+i)+3) < 73*(5*((i+((e+1)^2+e))^2+i)+3) := by
    have a := s (show e+0 < e+1 by omega)
    dsimp only at a
    have b := s (show i+((e+0)^2+e) < i+((e+1)^2+e) by omega)
    dsimp only at b
    omega
  unfold param
  exact_mod_cast v.ne

lemma data_eval {K F : Type} [Field K] [Field F] [Algebra K F] {A : Subalgebra K F}
    {r : ℕ} (i e : ℕ) (Z : Fin r → A) :
    (param i e (∑ j, (Z j)^2)).val = param i e (∑ j, (Z j).val^2) ∧
    (∑ j, (Z j)^2).val = ∑ j, (Z j).val^2 := by
  let φ := algebraMap A F
  have v : ∀ a : A, a.val = φ a := fun _ => rfl
  simp only [v,param,map_add,map_mul,map_pow,map_ofNat,map_natCast,map_sum,and_self]

lemma fixed_coords {r : ℕ} (hr : r=1 ∨ r=2)
    (σ : A →ₐ[K] Polynomial A) (h₀ : ∀ a, eval 0 (σ a) = a)
    (l : A →+* L) (hl : Function.Injective l) (i e : ℕ) (Z : Fin r → A)
    (nz : ∑ j, (Z j)^2 ≠ 0)
    (hc : σ (param i e (∑ j, (Z j)^2))=C (param i e (∑ j, (Z j)^2))) :
    ∀ j, σ (Z j)=C (Z j) := by
  let W := ∑ j, (Z j)^2
  let g := atTime σ l
  have c (v) : param i e (g v W) = l (param i e W) := by
    have k : g v (param i e W) = l (param i e W) := by
      rw [show g v _ = _ from time_val σ l v (param i e W),show σ (param i e W) = _ from hc,
        map_C,eval_C]
    simpa only [param,map_mul,map_add,map_pow,map_ofNat,map_natCast] using k
  have d : ∀ v, g v W = g 0 W := by
    by_cases a : ∃ v, g v W = 0
    · obtain ⟨w,hw⟩ := a
      apply fixed_of_miss σ l W 1
      intro v hv
      have b := (c w).trans (c v).symm
      change g v W = 1 at hv
      rw [hw,hv] at b
      exact separate i e b
    exact fixed_of_miss σ l W 0 (not_exists.mp a)
  have N : ∑ j, (g 0 (Z j))^2 ≠ 0 := by
    rw [show (∑ j, (g 0 (Z j))^2) = g 0 W by simp [W],time_zero _ _ h₀]
    exact fun e => nz (hl (e.trans (map_zero _).symm))
  intro j
  apply end_fixed l hl h₀
  exact fixed_square_sum hr σ l Z (fun v => by simpa only [W,map_sum,map_pow] using d v) N j

lemma fixed_span {F : Type} [Field F] [Algebra K F] (A : Subalgebra K F)
    (S : Set F) (h : A = Algebra.adjoin K S) (σ : A →ₐ[K] Polynomial A)
    (base : ∀ a : A, a.val ∈ S → σ a = C a) : ∀ a, σ a=C a := by
  rintro ⟨a,ha⟩
  have r : ∀ (x : F) (hx : x ∈ Algebra.adjoin K S), ∀ hy : x ∈ A, σ ⟨x,hy⟩ = C (⟨x,hy⟩:A) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact fun hy => base ⟨x,hy⟩ hx
    | algebraMap k => exact fun _ => σ.commutes k
    | add x y b k e f =>
      rw [← h] at b k
      intro _
      change σ (⟨x,b⟩ + ⟨y,k⟩) = C ((⟨x,b⟩:A) + ⟨y,k⟩)
      rw [map_add,map_add,e,f]
    | mul x y b k e f =>
      rw [← h] at b k
      intro _
      change σ (⟨x,b⟩ * ⟨y,k⟩) = C ((⟨x,b⟩:A) * ⟨y,k⟩)
      rw [map_mul,map_mul,e,f]
  exact r a (by rwa [← h]) ha

end ParametricFibre

open ParametricFibre

theorem Conjectures.CenterManuscripts.QuarticAdditiveRigidity : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (i e r : ℕ), r = 1 ∨ r = 2 → let inc := algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)); let u := inc (MvPolynomial.X none); let z := fun j : Fin r => inc (MvPolynomial.X (some j)); let t := u-2; let w := ∑ j, (z j)^2; let c := 73*(5*((i+((e+w)^2+e))^2+i)+3); let x := t^2*(1+c*t)/u; let y := t^4/u; let A := Algebra.adjoin K (insert x (insert y (Set.range z))); ∀ σ : A →ₐ[K] Polynomial A, (∀ a, Polynomial.eval 0 (σ a) = a) → (∀ (s t : K) (a : A), Polynomial.eval (algebraMap K A (s+t)) (σ a) = Polynomial.eval (algebraMap K A s) (σ (Polynomial.eval (algebraMap K A t) (σ a)))) → ∀ a, σ a = Polynomial.C a) := by
  classical
  intro K _ _ _ i e r hr inc u z t w c x y A σ h₀ h
  let R := MvPolynomial (Option (Fin r)) K
  let F := FractionRing R
  let L := AlgebraicClosure F
  let l := algebraMap F L
  let B := Algebra.adjoin K (insert u (insert u⁻¹ (Set.range z)))
  have norm := Conjectures.CenterManuscripts.QuarticLaurentNormalization K i e r hr
  have le : A ≤ B := norm.1
  have frac : IsFractionRing A F := norm.2.1
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have hu : u ≠ 0 := fun h => MvPolynomial.prime_X.ne_zero (inj (h.trans (map_zero inc).symm))
  have bu : u ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have bi : u⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let U : B := ⟨u,bu⟩
  let X' : A := ⟨x,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let Y' : A := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let Z : Fin r → A := fun j => ⟨z j,Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))⟩
  let C' := param i e (∑ j, (Z j)^2)
  have cc : C'.val = c := by
    exact (data_eval i e Z).1
  have hx : X'.val*U.val=(U.val-2)^2*(1+C'.val*(U.val-2)) := by
    rw [cc];exact div_mul_cancel₀ _ hu
  have hy : Y'.val*U.val=(U.val-2)^4 := div_mul_cancel₀ _ hu
  have sc (k : K) : inc (MvPolynomial.C k)=algebraMap K F k :=
    (IsScalarTower.algebraMap_apply K R F k).symm
  have tra : Transcendental K (l u) := by
    apply (transcendental_algebraMap_iff l.injective).mpr
    exact (transcendental_algebraMap_iff inj).mpr (MvPolynomial.transcendental_X K none)
  have ht : Transcendental K (l u-2) := by
    intro d
    have a : IsAlgebraic K (2:L) := by simpa only [one_add_one_eq_two] using (isAlgebraic_one (R:=K) (A:=L)).add isAlgebraic_one
    exact tra (by simpa using d.add a)
  obtain ⟨fx,fy,fc⟩ := force le frac X' Y' Z U rfl i e C' rfl hx hy hu
    ((norm.2.2 u).mpr bu) ((norm.2.2 u⁻¹).mpr bi) inc inj sc rfl rfl (fun _ => rfl) σ h₀ h l ht
  have nz : (∑ j, (Z j)^2) ≠ 0 := by
    intro eq
    let W : R := ∑ j : Fin r, MvPolynomial.X (some j)^2
    have z : W = 0 := by
      apply inj
      rw [map_zero]
      have v := (data_eval i e Z).2
      rw [eq,Subalgebra.coe_zero] at v
      unfold W
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ => map_pow inc _ _).trans v.symm
    have v := congrArg (MvPolynomial.eval (fun _ => (1:K))) z
    have rn : r ≠ 0 := by omega
    simp [W,rn] at v
  have fz := fixed_coords hr σ h₀ (l.comp (algebraMap A F))
    (l.injective.comp (IsFractionRing.injective A F)) i e Z nz fc
  apply fixed_span A _ rfl σ
  intro a ha
  rcases ha with g|g|⟨j,g⟩
  · rw [show a = X' from Subtype.ext g];exact fx
  · rw [show a = Y' from Subtype.ext g];exact fy
  · rw [show a = Z j from Subtype.ext g.symm];exact fz j
