import Mathlib
import Conjectures.CenterManuscripts.ModelOrderedPairOrbit
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Differential

open MvPolynomial ChartRanks Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section
namespace NodalCollision

lemma chain {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L)
    (x y : L) (a : MvPolynomial (Fin 2) ℤ) :
    d (aeval ![x,y] a) =
      d x * aeval ![x,y] (pderiv 0 (MvPolynomial.map (Int.castRingHom L) a)) +
      d y * aeval ![x,y] (pderiv 1 (MvPolynomial.map (Int.castRingHom L) a)) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, MvPolynomial.map_C, pderiv_C, map_zero, mul_zero, add_zero]
    exact d.map_intCast c
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X p i hp =>
    have he : aeval ![x,y] (MvPolynomial.map (Int.castRingHom L) p) = aeval ![x,y] p := by
      rw [aeval_eq_eval,eval_map,aeval_def]
      congr 1
    rw [map_mul,aeval_X,Derivation.leibniz,hp]
    simp only [map_mul,map_X,pderiv_mul,map_add,aeval_X,he]
    fin_cases i <;> simp <;> ring

lemma solve {L : Type} [Field L] {x y a b : L}
    (h : x * a + y * b = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ t, x = t * b ∧ y = -(t * a) := by
  rcases hne with ha | hb
  · refine ⟨-y/a,?_,?_⟩
    · field_simp
      linear_combination h
    · field_simp
  · refine ⟨x/b,by field_simp,?_⟩
    field_simp
    linear_combination h

variable {cd : CurveData} {u v w : Y cd}

lemma separate (hn : u ≠ v) : ∃ i, sectionVal cd i u ≠ sectionVal cd i v := by
  by_contra! h
  apply hn
  apply Subtype.ext
  have hx : sectionVal cd cd.ix = fun t : Y cd => t.val.1 :=
    (section_eq cd (p:=X 0) (by rw [generic,aeval_X];exact cd.sig_ix ..)).trans
      (aeval_X _ _)
  have hy : sectionVal cd cd.iy = fun t : Y cd => t.val.2 :=
    (section_eq cd (p:=X 1) (by rw [generic,aeval_X];exact cd.sig_iy ..)).trans
      (aeval_X _ _)
  exact Prod.ext (by simpa only [hx] using h cd.ix) (by simpa only [hy] using h cd.iy)

lemma tangent (d : Derivation ℚ cd.L cd.L) (hu : Smooth u) :
    ∃ t : cd.L, ∀ j : Fin cd.n → Fin cd.m, d (line cd j u) =
      (∑ i, d (scalar cd (j i)) * sectionVal cd i u) + t * velocity u j := by
  have ha (a : AList) : d (val cd a u.val) =
      d u.val.1 * grad u a 0 + d u.val.2 * grad u a 1 :=
    by
      unfold grad fE val
      convert chain d u.val.1 u.val.2 (mpoly a) using 2; congr 3 <;> exact Subsingleton.elim _ _
  have hl := (ha cd.l).symm.trans ((congrArg d u.property.1).trans (map_zero _))
  have hn : grad u cd.l 0 ≠ 0 ∨ grad u cd.l 1 ≠ 0 := by
    obtain ⟨i,hi⟩ := hu
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨t,hx,hy⟩ := solve hl hn
  have hb (a) : d (val cd a u.val) = t * tan u a := by
    rw [ha,hx,hy,tan]
    ring
  refine ⟨t, fun j => ?_⟩
  rw [line, map_sum, velocity, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, sectionVal, Derivation.leibniz_div, hb, hb]
  simp only [smul_eq_mul, div_eq_mul_inv, inv_pow]
  ring


lemma motion (cd : CurveData) (k : Fin cd.n) (e f : cd.L) :
    ∃ d : Derivation ℚ cd.L cd.L, ∀ u : Y cd, Smooth u → ∃ t,
      d (xy cd 0 u) = e * sectionVal cd k u + t * velY u ∧
      d (xy cd 1 u) = f * sectionVal cd k u + t * velZ u := by
  let z : Fin cd.m → cd.L := Fin.addCases (m := cd.n) (n := cd.n)
    (fun i => if i = k then e else 0) (fun i => if i = k then f else 0)
  obtain ⟨d,hd⟩ := vary cd z
  refine ⟨d, fun u hu => ?_⟩
  obtain ⟨t,ht⟩ := tangent d hu
  refine ⟨t,?_,?_⟩
  · have hy := ht (Fin.castAdd cd.n)
    simp [hd,z,ite_mul] at hy
    exact hy
  · have hz := ht (Fin.natAdd cd.n)
    simp only [hd,z, Fin.addCases_right, ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hz
    exact hz

lemma independent {L : Type} [Field L] {x y z w A B : L} (h : A ≠ B)
    (ht : ∀ e f : L, ∃ a b : L, e * A + a * x = e * B + b * z ∧
      f * A + a * y = f * B + b * w) : x*w-y*z ≠ 0 := by
  obtain ⟨a,b,h₁,h₂⟩ := ht 1 0
  obtain ⟨c,d,h₃,h₄⟩ := ht 0 1
  apply mt _ (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr h))
  intro he
  linear_combination (A-B)*h₄ - (c*y-d*w)*h₁ + (a*y-b*w)*h₃ + (b*c-a*d)*he

theorem transverse (hn : u ≠ v) (hy : xy cd 0 u = xy cd 0 v)
    (hz : xy cd 1 u = xy cd 1 v) (hu : Smooth u) (hv : Smooth v) :
    velY u * velZ v - velZ u * velY v ≠ 0 := by
  obtain ⟨k,hk⟩ := separate hn
  apply independent hk
  intro e f
  obtain ⟨d,hd⟩ := motion cd k e f
  obtain ⟨a,ha,hb⟩ := hd u hu
  obtain ⟨b,hc,he⟩ := hd v hv
  exact ⟨a,b,ha.symm.trans ((congrArg d hy).trans hc),hb.symm.trans ((congrArg d hz).trans he)⟩

theorem only_two (hn : u ≠ v) (hy : xy cd 0 u = xy cd 0 v)
    (hz : xy cd 1 u = xy cd 1 v) (hu : Smooth u) (hv : Smooth v)
    (hyw : xy cd 0 u = xy cd 0 w) (hzw : xy cd 1 u = xy cd 1 w) (hw : Smooth w) :
    w = u ∨ w = v := by
  by_contra! ne
  obtain ⟨k,hk⟩ := separate ne.1.symm
  obtain ⟨d,hd⟩ := motion cd k (velY v) (velZ v)
  obtain ⟨a,h₁,h₂⟩ := hd u hu
  obtain ⟨b,h₃,h₄⟩ := hd v hv
  obtain ⟨c,h₅,h₆⟩ := hd w hw
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * (velY u * velZ v - velZ u * velY v) = 0 from ?_)).resolve_right
      (transverse hn hy hz hu hv)
    linear_combination velZ v * (h₁.symm.trans ((congrArg d hy).trans h₃)) -
      velY v * (h₂.symm.trans ((congrArg d hz).trans h₄))
  subst a
  apply mul_ne_zero (sub_ne_zero.mpr hk)
    (transverse ne.2.symm (hy.symm.trans hyw) (hz.symm.trans hzw) hv hw)
  linear_combination velZ w * (h₁.symm.trans ((congrArg d hyw).trans h₅)) -
    velY w * (h₂.symm.trans ((congrArg d hzw).trans h₆))


open Algebra TensorProduct CM013

lemma swapRow {K T L : Type} [Field K] [CommRing T] [IsDomain T] [Algebra K T]
    [Field L] [Algebra K L] {n : ℕ} (p : T →ₐ[K] L)
    (c : Fin (n+n) → L) (d t : Fin n → T)
    (hn : ∃ j, p (d j) ≠ 0) (h : ∀ b, ∑ i, c (row b i) * p (d i) = 0)
    (ht : trdeg K T ≤ 2) (hi : AlgebraicIndependent K c)
    (hz : ∑ i, c (row false i) * p (t i) = 0) :
    ∑ i, c (row true i) * p (t i) = 0 := by
  obtain ⟨j,hj⟩ := hn
  let q := ∑ i, num d j false i * C (t i)
  have evalQ (a : Fin (n+n) → L) (ha : ∀ b, ∑ i, a (row b i) * p (d i) = 0) :
      CM013.chart p a j q = (∑ i, a (row false i) * p (t i)) * p (d j) := by
    rw [show q = ∑ i, num d j false i * C (t i) from rfl, map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, CM013.solve p a d j ha]
    rw [CM013.chart,aevalTower_C]
    ring
  have hq : q = 0 := (chartInj p c d j hj h ht hi).1 (by
    rw [evalQ c h, hz, zero_mul, map_zero])
  let a : Fin (n+n) → L := Fin.addCases (m := n) (n := n)
    (fun i => c (row true i)) (fun i => c (row true i))
  have es (b i) : a (row b i) = c (row true i) := by
    cases b
    · exact Fin.addCases_left (motive := fun _ => L) (left := fun i => c (row true i))
        (right := fun i => c (row true i)) (m := n) (n := n) i
    · exact Fin.addCases_right (motive := fun _ => L) (left := fun i => c (row true i))
        (right := fun i => c (row true i)) (m := n) (n := n) i
  have ha := evalQ a (fun b => by simp only [es]; exact h true)
  rw [hq,map_zero] at ha
  simp only [es] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right hj

-- The coordinate algebra construction follows CM013.curve and CM013.surface
-- in ModelOrderedPairOrbit by @zhengzangw, Apache-2.0.
lemma swapTangent {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    {n : ℕ} (P D : Plane K) (r t : Fin n → Plane K)
    (hir : Irreducible P) (p q : Plane K →ₐ[K] L) (ep : p P = 0) (eq : q P = 0)
    (c : Fin (n+n) → L) (hi : AlgebraicIndependent K c)
    (hp : Conditions p q D r c) (hz : ∑ i, c (row false i) * p (t i) = 0) :
    ∑ i, c (row true i) * p (t i) = 0 := by
  let I : Ideal (Plane K) := Ideal.span {P}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hir.prime
  let B := Plane K ⧸ I
  let m := Ideal.Quotient.mkₐ K I
  have : IsDomain (B ⊗[K] B) := product (dense I)
  have ht := dimension m (Ideal.Quotient.mk_surjective (I := I)) (by
    intro h
    apply hir.ne_zero
    apply h
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P)))
  let lift (a : Plane K →ₐ[K] L) (ha : a P = 0) : B →ₐ[K] L :=
    Ideal.Quotient.liftₐ I a (by
      intro x hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul,ha,zero_mul])
  let e := CM013.ev (lift p ep) (lift q eq)
  let d : Fin n → B ⊗[K] B := fun i => m (r i) ⊗ₜ[K] m D - m D ⊗ₜ[K] m (r i)
  let s : Fin n → B ⊗[K] B := fun i => m (t i) ⊗ₜ[K] 1
  have he (i) : e (d i) = Cross p q D r i := by
    simp only [e,d,CM013.ev,map_sub,Algebra.TensorProduct.lift_tmul]
    rfl
  have hs (i) : e (s i) = p (t i) := by
    simp only [e,s,CM013.ev,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  have hh := swapRow e c d s (by simpa only [he] using hp.1)
    (by simpa only [he] using hp.2) ht hi (by simpa only [hs] using hz)
  simpa only [hs] using hh


set_option synthInstance.maxSize 2048 in
theorem velY_ne (hn : u ≠ v) (hy : xy cd 0 u = xy cd 0 v)
    (hz : xy cd 1 u = xy cd 1 v) (hu : Smooth u) (hv : Smooth v) :
    velY u ≠ 0 := by
  let : Algebra KQ cd.L := (IsAlgClosed.lift : KQ →ₐ[ℚ] cd.L).toRingHom.toAlgebra
  let p := fun x : Y cd => CM013.pt KQ x.val
  let P := fE KQ cd.l
  let D := fE KQ cd.D
  let r := fun i => fE KQ (cd.r i)
  have evP (x : Y cd) (a : AList) : p x (fE KQ a) = val cd a x.val := by
    rw [← extK, ← fE_map (E₁ := KQ) (E₂ := cd.L), aeval_map_algebraMap]
    rfl
  have evG (i : Fin 2) (a : AList) : p u (pderiv i (fE KQ a)) = grad u a i := by
    rw [grad, ← fE_map (E₁ := KQ) (E₂ := cd.L), pderiv_map, aeval_map_algebraMap]
    rfl
  have ep (x : Y cd) : p x P = 0 := (evP x cd.l).trans x.property.1
  have ed (x : Y cd) : val cd cd.D x.val ≠ 0 := x.property.2
  have he (i) : Cross (p u) (p v) D r i =
      (sectionVal cd i u - sectionVal cd i v) * (val cd cd.D u.val * val cd cd.D v.val) := by
    simp only [Cross,D,r,evP,sectionVal]
    have h₁ := ed u
    have h₂ := ed v
    field_simp
  have hp : Conditions (p u) (p v) D r (scalar cd) := by
    constructor
    · obtain ⟨i,hi⟩ := separate hn
      refine ⟨i,?_⟩
      rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr hi) (mul_ne_zero (ed u) (ed v))
    · intro b
      simp only [he, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      apply mul_eq_zero_of_left
      apply mul_eq_zero_of_left
      apply sub_eq_zero.mpr
      cases b
      · exact hy
      · exact hz
  let T (a : Plane KQ) := pderiv 1 P * pderiv 0 a - pderiv 0 P * pderiv 1 a
  let t (i : Fin cd.n) := T (r i) * D - r i * T D
  have e (a : AList) : p u (T (fE KQ a)) = tan u a := by
    simp only [T,P,map_sub,map_mul,evG,tan]
  have vt (b : Bool) : velocity u (row b) =
      (∑ i, scalar cd (row b i) * p u (t i)) / val cd cd.D u.val ^ 2 := by
    simp only [velocity, t, D, r, map_sub, map_mul, evP, e, ← mul_div_assoc, Finset.sum_div]
  have hi : AlgebraicIndependent KQ (scalar cd) :=
    CM013.generic (K := KQ) (F := cd.F) (L := cd.L) (m := cd.m)
  intro h
  have h₁ : ∑ i, scalar cd (row false i) * p u (t i) = 0 := by
    apply (div_eq_zero_iff.mp ((vt false).symm.trans h)).resolve_right (pow_ne_zero _ (ed u))
  have h₂ : velZ u = 0 := (vt true).trans (by
    rw [swapTangent P D r t cd.hl_absq _ _ (ep u) (ep v) _ hi hp h₁,zero_div])
  apply transverse hn hy hz hu hv
  rw [h,h₂,zero_mul,zero_mul,sub_zero]

end NodalCollision
