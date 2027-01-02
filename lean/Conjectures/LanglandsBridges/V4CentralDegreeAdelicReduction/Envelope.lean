import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.RadicalBounds
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4InnerSeparableEnvelopeBases.lean 70de62773d03ff981e64eb04799c47ef8253c2831396fa74f29ceb612b2d53b7
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open LocalGeo100
open Filter Topology TMA ResearchSupport.Defs.Ramanujan
namespace EnvB
noncomputable section
open MvPolynomial
section Smooth
variable {K A Z : Type} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
  [Algebra K A] [Algebra.FiniteType K A]

theorem openSmooth (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f) := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
  have : Algebra.EssFiniteType A (Localization.AtPrime (⊥ : Ideal A)) :=
    .of_isLocalization _ (⊥ : Ideal A).primeCompl
  have : Algebra.EssFiniteType K (Localization.AtPrime (⊥ : Ideal A)) := .comp K A _
  have : Algebra.IsSmoothAt K (⊥ : Ideal A) := Algebra.FormallySmooth.of_perfectField
  exact Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal A)

theorem homogeneous (sep : ∀ f : A, f ≠ 0 → ∃ φ : A →ₐ[K] K, φ f ≠ 0)
    (tr : ∀ φ ψ : A →ₐ[K] K, ∃ e : A ≃ₐ[K] A, ∀ f, ψ (e f) = φ f) :
    Algebra.FormallySmooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, hs⟩ := openSmooth K A
  obtain ⟨φ, hφ⟩ := sep f hf
  rw [←Algebra.smoothLocus_eq_univ_iff]
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let a : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  obtain ⟨e, he⟩ := tr φ (a.comp (Ideal.Quotient.mkₐ K m))
  have eq := IsLocalization.algEquivOfAlgEquiv (Localization.Away f)
    (Localization.Away (e f)) e (Submonoid.map_powers e f)
  have : Algebra.FormallySmooth K (Localization.Away (e f)) :=
    .of_equiv eq
  apply (Algebra.basicOpen_subset_smoothLocus_iff (R := K) (f := e f)).mpr this
  change e f ∉ p.asIdeal
  intro h
  apply hφ
  rw [← he,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr (le h),map_zero]
end Smooth
section Poly
variable {K Z : Type} [Field K]
abbrev R (Z K : Type) [Field K] := MvPolynomial Z K
def Retr (J : Ideal (R Z K)) (P : Z → R Z K) : Prop :=
  (∀ i, P i - X i ∈ J) ∧ ∀ f ∈ J, aeval P f ∈ J * J

lemma asub (u : Z → R Z K) {D : Type} [CommRing D] [Algebra K D]
    (e : R Z K →ₐ[K] D) (f : R Z K) :
    e (aeval u f) = aeval (fun i => e (u i)) f := by
  have h : e.comp (aeval u) = aeval (fun i => e (u i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  exact DFunLike.congr_fun h f

theorem retract (J : Ideal (R Z K)) [Algebra.FormallySmooth K (R Z K ⧸ J)] :
    ∃ P, Retr J P := by
  let q := Ideal.Quotient.mkₐ K J
  let r := Ideal.Quotient.mkₐ K (J * J)
  let w := Ideal.Quotient.factorₐ K (show J * J ≤ J from Ideal.mul_le_left)
  have hw : Function.Surjective w := Ideal.Quotient.factor_surjective (show J * J ≤ J from Ideal.mul_le_left)
  have hnil : IsNilpotent (RingHom.ker w.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker w.toRingHom)).trans (le_bot_iff.mp (Ideal.mul_le.mpr ?_))
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J a = 0 at hx
    change Ideal.Quotient.mk J b = 0 at hy
    rw [Ideal.mem_bot,←map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  let v := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K (R Z K ⧸ J)) w hw hnil
  choose P hp using fun i : Z => Ideal.Quotient.mk_surjective (v (q (X i)))
  have heq : r.comp (aeval P) = v.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact hp i
  refine ⟨P,fun i => Ideal.Quotient.eq.mp ?_,fun f hf => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · change w (Ideal.Quotient.mk (J*J) (P i)) = q _
    rw [hp]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K _) w hw hnil _
  · change (r.comp (aeval P)) f = 0
    rw [heq,AlgHom.comp_apply,show q f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]

abbrev vanI (Y : Set (Z → K)) := vanishingIdeal K Y

lemma memV {Y : Set (Z → K)} {f : R Z K} : f ∈ vanI Y ↔ ∀ x ∈ Y, aeval x f = 0 :=
  mem_vanishingIdeal_iff

def evQ {Y : Set (Z → K)} (x : Z → K) (h : x ∈ Y) : (R Z K ⧸ vanI Y) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) fun _ hf => memV.mp hf x h

theorem sepQ (Y : Set (Z → K)) (f : R Z K ⧸ vanI Y) (hf : f ≠ 0) :
    ∃ φ : (R Z K ⧸ vanI Y) →ₐ[K] K, φ f ≠ 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective f
  by_contra! he
  exact hf (Ideal.Quotient.eq_zero_iff_mem.mpr (memV.mpr (fun x hx => he (evQ x hx))))
lemma zeroQ {Y : Set (Z → K)} (φ : (R Z K ⧸ vanI Y) →ₐ[K] K) :
    ∃ x : Z → K, (∀ f ∈ vanI Y, aeval x f = 0) ∧
      ∀ f : R Z K, φ (Ideal.Quotient.mk (vanI Y) f) = aeval x f := by
  let u := φ.comp (Ideal.Quotient.mkₐ K (vanI Y))
  let x := fun i => u (X i)
  have hx : u = aeval x := MvPolynomial.algHom_ext fun i => (aeval_X x i).symm
  refine ⟨x,fun f hf => ?_,fun f => DFunLike.congr_fun hx f⟩
  rw [← hx]
  change φ (Ideal.Quotient.mk (vanI Y) f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]

def opQ {Y : Set (Z → K)} (P : Z → R Z K) (hP : ∀ x ∈ Y, (fun i => aeval x (P i)) ∈ Y) :
    (R Z K ⧸ vanI Y) →ₐ[K] (R Z K ⧸ vanI Y) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (vanI Y)).comp (aeval P)) (by
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply memV.mpr
    intro x hx
    change aeval x (aeval P f) = 0
    rw [asub]
    exact memV.mp hf _ (hP x hx))

lemma opQcomp {Y : Set (Z → K)} (P Q : Z → R Z K)
    (hP : ∀ x ∈ Y, (fun i => aeval x (P i)) ∈ Y)
    (hQ : ∀ x ∈ Y, (fun i => aeval x (Q i)) ∈ Y)
    (h : ∀ x ∈ Y, ∀ i, aeval (fun j => aeval x (P j)) (Q i) = x i) :
    (opQ P hP).comp (opQ Q hQ) = AlgHom.id K _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk (vanI Y) (aeval P (aeval Q (X i))) = Ideal.Quotient.mk _ _
  apply Ideal.Quotient.eq.mpr
  apply memV.mpr
  intro x hx
  rw [map_sub,aeval_X,asub,aeval_X,h x hx,sub_self]

set_option maxHeartbeats 1500000 in
theorem affineRet [IsAlgClosed K] [Finite Z] (Y : Set (Z → K)) [(vanI Y).IsPrime]
    (closed : ∀ x : Z → K, (∀ f ∈ vanI Y, aeval x f = 0) → x ∈ Y)
    (trans : ∀ x ∈ Y, ∀ y ∈ Y, ∃ P Q : Z → R Z K,
      (∀ t ∈ Y, (fun i => aeval t (P i)) ∈ Y) ∧
      (∀ t ∈ Y, (fun i => aeval t (Q i)) ∈ Y) ∧
      (∀ t ∈ Y, ∀ i, aeval (fun j => aeval t (P j)) (Q i) = t i) ∧
      (∀ t ∈ Y, ∀ i, aeval (fun j => aeval t (Q j)) (P i) = t i) ∧
      (∀ i, aeval y (P i) = x i)) :
    ∃ P, Retr (vanI Y) P := by
  have : Algebra.FormallySmooth K (R Z K ⧸ vanI Y) := by
    apply homogeneous (sepQ Y)
    intro φ ψ
    obtain ⟨x,hx,ex⟩ := zeroQ φ
    obtain ⟨y,hy,ey⟩ := zeroQ ψ
    obtain ⟨P,Q,hP,hQ,e₁,e₂,e⟩ := trans x (closed x hx) y (closed y hy)
    refine ⟨AlgEquiv.ofAlgHom _ _ (opQcomp P Q hP hQ e₁) (opQcomp Q P hQ hP e₂),?_⟩
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    change ψ (Ideal.Quotient.mk (vanI Y) (aeval P f)) = _
    rw [ey,ex,asub,show (fun i => aeval y (P i)) = x from funext e]
  exact retract _
end Poly
abbrev Z := ICv.Z
section Var
variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Field D] [Algebra K D]
def pts (H : Subgroup (U I K)) : Set (Z I → K) := ICv.coord '' (H : Set (U I K))
def mat {A : Type} (z : Z I → A) (b : Bool) : M I A := Matrix.of fun i j => z (b,i,j)
lemma matT (x : U I K) : mat (ICv.coord x) true = x.val := rfl
lemma matF (x : U I K) : mat (ICv.coord x) false = x.inv := rfl

variable {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)}

lemma memI {f : R (Z I) K} :
    f ∈ vanI (pts H) ↔ ∀ x ∈ H, aeval (ICv.coord x) f = 0 :=
  memV.trans Set.forall_mem_image

lemma isPoint (hg : ∀ x, x ∈ H ↔ ICv.good S x) (z : Z I → D)
    (h : ∀ f ∈ vanI (pts H), aeval z f = 0) :
    ∃ x : U I D, ICv.good S x ∧ ICv.coord x = z := by
  let T : Z I → R (Z I) K := X
  have hm (b : Bool) : mat z b * mat z (!b) = 1 := by
    have ev (D : Type) [Field D] [Algebra K D] (w : Z I → D) (i j : I) :
        aeval w ((mat T b * mat T (!b) - 1) i j) =
          (mat w b * mat w (!b) - 1) i j := by
      simp [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,mat,T,apply_ite, map_sum] <;> grind
    ext i j
    have he := h ((mat T b * mat T (!b) - 1) i j) (memI.mpr (by
      intro x hx
      rw [ev]
      cases b
      · rw [matF,show (!false) = true from rfl,matT,x.inv_val,sub_self,Matrix.zero_apply]
      · rw [matT,show (!true) = false from rfl,matF,x.val_inv,sub_self,Matrix.zero_apply]))
    rw [ev, Matrix.sub_apply, sub_eq_zero] at he
    exact he
  let x : U I D := ⟨mat z true,mat z false,hm true,hm false⟩
  have he : ICv.coord x = z := by
    funext ⟨b,i,j⟩
    cases b <;> rfl
  refine ⟨x,?_,he⟩
  intro f hf
  have hw := h (MvPolynomial.map (algebraMap ℤ K) f) (memI.mpr (by
    intro y hy
    rw [aeval_map_algebraMap]
    exact (hg y).mp hy f hf))
  rw [aeval_map_algebraMap, ← he] at hw
  exact hw

def transP (a : U I K) : Z I → R (Z I) K := fun z =>
  if z.1 then (a.val.map (C : K →+* R (Z I) K) * mat (X : Z I → R (Z I) K) true) z.2.1 z.2.2
  else (mat (X : Z I → R (Z I) K) false * a.inv.map (C : K →+* R (Z I) K)) z.2.1 z.2.2

lemma transE (a x : U I K) :
    (fun i => aeval (ICv.coord x) (transP a i)) = ICv.coord (a*x) := by
  funext ⟨b,i,j⟩
  cases b <;> simp [transP,mat,ICv.coord,Matrix.mul_apply,map_sum]

lemma pp (a : U I K) (ha : a ∈ H) (t : Z I → K) (ht : t ∈ pts H) :
    (fun i => aeval t (transP a i)) ∈ pts H := by
  obtain ⟨x,hx,rfl⟩ := ht
  rw [transE]
  exact ⟨_,H.mul_mem ha hx,rfl⟩

lemma tp (a b : U I K) (hab : b * a = 1) (t : Z I → K) (ht : t ∈ pts H) (i : Z I) :
    aeval (fun j => aeval t (transP a j)) (transP b i) = t i := by
  obtain ⟨x,_,rfl⟩ := ht
  rw [transE]
  exact congrFun ((transE b (a*x)).trans (by rw [← mul_assoc,hab,one_mul])) i

lemma retG [IsAlgClosed K] [(vanI (pts H)).IsPrime] (hg : ∀ x, x ∈ H ↔ ICv.good S x) :
    ∃ P, Retr (vanI (pts H)) P := by
  apply affineRet
  · intro z hz
    obtain ⟨x,hx,e⟩ := isPoint hg z hz
    exact ⟨_,(hg _).mpr hx,e⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  let a := x*y⁻¹
  have ha := H.mul_mem hx (H.inv_mem hy)
  refine ⟨transP a,transP a⁻¹,pp _ ha,pp _ (H.inv_mem ha),tp _ _ (inv_mul_cancel a),
    tp _ _ (mul_inv_cancel a),?_⟩
  intro i
  exact congrFun ((transE a y).trans (by simp [a])) i
end Var
section Affine
variable {K T W : Type} [Field K] {J : Ideal (R T K)} {P : T → R T K}

lemma corr (dP : ∀ i, P i - X i ∈ J) (f : R T K) :
    aeval P f - f ∈ J := by
  let r := Ideal.Quotient.mkₐ K J
  have e : r.comp (aeval P) = r := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (dP i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun e f)

def deltaQ (J : Ideal (R T K)) (P : T → R T K) (f : R T K) :=
    Ideal.Quotient.mk (J*J) (aeval P f - f)

lemma deltaMul (dP : ∀ i, P i - X i ∈ J) (f h : R T K) :
    deltaQ J P (f*h) = deltaQ J P f * Ideal.Quotient.mk (J*J) h +
      Ideal.Quotient.mk (J*J) f * deltaQ J P h := by
  unfold deltaQ
  rw [←map_mul,←map_mul,←map_add,Ideal.Quotient.eq,map_mul]
  convert Ideal.mul_mem_mul (corr dP f) (corr dP h) using 1
  ring

variable [Fintype W]
def avgP (c : W → K) (P : W → T → R T K) (i : T) :=
  ∑ j, C (c j) * P j i

lemma avgRet (c : W → K) (P : W → T → R T K) (hc : ∑ j, c j = 1)
    (hp : ∀ j, Retr J (P j)) : Retr J (avgP c P) := by
  let q := Ideal.Quotient.mk (J*J)
  have av (i : T) : avgP c P i - X i = ∑ j, C (c j) * (P j i - X i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,hc,map_one,one_mul,avgP]
  have da (i : T) : avgP c P i - X i ∈ J := by
    rw [av]
    exact J.sum_mem fun j _ => J.mul_mem_left _ ((hp j).1 i)
  have dx (i : T) : deltaQ J (avgP c P) (X i) =
      ∑ j, q (C (c j)) * deltaQ J (P j) (X i) := by
    simp only [deltaQ,aeval_X,av,map_sum,map_mul,q]
  have act (f : R T K) : deltaQ J (avgP c P) f =
      ∑ j, q (C (c j)) * deltaQ J (P j) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [deltaQ,aeval_C]
    | add f h hf hh =>
      have le (P : T → R T K) : deltaQ J P (f+h) = deltaQ J P f + deltaQ J P h := by
        unfold deltaQ
        rw [map_add, add_sub_add_comm, map_add]
      simp only [le, hf, hh,mul_add,Finset.sum_add_distrib]
    | mul_X f i hf =>
      rw [deltaMul da,hf,dx,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [deltaMul (hp j).1]
      ring
  refine ⟨da,fun f hf => ?_⟩
  have hz (j : W) : q (aeval (P j) f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((hp j).2 f hf)
  have e := act f
  change q (aeval (avgP c P) f - f) = ∑ j, q (C (c j)) * q (aeval (P j) f - f) at e
  simp only [map_sub,hz,zero_sub,mul_neg,Finset.sum_neg_distrib,←Finset.sum_mul,←map_sum,
    hc,map_one,one_mul] at e
  rw [sub_eq_add_neg,add_eq_right] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e
def pt (g : K ≃+* K) (r : Equiv.Perm T) (x : T → K) : T → K := fun i => g (x (r.symm i))
def actR (g : K ≃+* K) (r : Equiv.Perm T) : R T K →+* R T K :=
  (rename (R := K) r).toRingHom.comp (MvPolynomial.map g.toRingHom)
def actP (g : K ≃+* K) (r : Equiv.Perm T) (P : T → R T K) (i : T) :=
  actR g r (P (r.symm i))

variable (g : K ≃+* K) (r : Equiv.Perm T)
lemma actX (i : T) : actR g r (X i) = X (r i) := by simp [actR]
lemma actC (c : K) : actR g r (C c) = C (g c) := by simp [actR]
lemma revR (f : R T K) : actR g r (actR g.symm r.symm f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [actC,actC,RingEquiv.apply_symm_apply]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | mul_X _ _ h => rw [map_mul,map_mul,h,actX,actX,Equiv.apply_symm_apply]

lemma actEval (x : T → K) (f : R T K) :
    aeval (pt g r x) (actR g r f) = g (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [actC]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ _ h => rw [map_mul,map_mul,h,actX,aeval_X,map_mul,map_mul,aeval_X]
                   simp [pt]

lemma actSub (P : T → R T K) (f : R T K) :
    aeval (actP g r P) (actR g r f) = actR g r (aeval P f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [actC,aeval_C]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ _ h => rw [map_mul,map_mul,h,actX,aeval_X,map_mul,map_mul,aeval_X]
                   simp [actP]

variable {Y : Set (T → K)}
lemma actI (h : ∀ x ∈ Y, pt g.symm r.symm x ∈ Y) (f : R T K) (hf : f ∈ vanI Y) :
    actR g r f ∈ vanI Y := by
  apply memV.mpr
  intro x hx
  have he := actEval g r (pt g.symm r.symm x) f
  rw [memV.mp hf _ (h x hx),map_zero,
    show pt g r (pt g.symm r.symm x) = x by ext; simp [pt]] at he
  exact he

lemma actRet (h : ∀ x ∈ Y, pt g r x ∈ Y) (h' : ∀ x ∈ Y, pt g.symm r.symm x ∈ Y)
    (hp : Retr (vanI Y) P) : Retr (vanI Y) (actP g r P) := by
  constructor
  · intro i
    have e := actI g r h' _ (hp.1 (r.symm i))
    rw [map_sub,actX,Equiv.apply_symm_apply] at e
    exact e
  intro f hf
  have ht := hp.2 _ (actI g.symm r.symm h f hf)
  have hr := actSub g r P (actR g.symm r.symm f)
  rw [revR] at hr
  rw [hr]
  have le : Ideal.map (actR g r) (vanI Y) ≤ vanI Y :=
    Ideal.map_le_iff_le_comap.mpr fun {f} hf => actI g r h' f hf
  have hi := Ideal.mem_map_of_mem (actR g r) ht
  rw [Ideal.map_mul] at hi
  exact mul_le_mul' le le hi
end Affine
section Descent
variable {F I T : Type} [Field F] [Fintype I] [DecidableEq I]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I (B F))}
  {σ : G F →* Equiv.Perm I}
abbrev sc := RadA.scF

def stable (H : Subgroup (U I (B F))) (σ : G F →* Equiv.Perm I) :=
  ∀ g : G F, ∀ x ∈ H, ∃ y ∈ H, ∀ i j, y.val (σ g i) (σ g j) = x.val i j

def rot (σ : G F →* Equiv.Perm I) : G F →* Equiv.Perm (Z I) where
  toFun g := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (σ g) (σ g))
  map_one' := by ext ⟨b,i,j⟩ <;> simp
  map_mul' := by intros;ext ⟨b,i,j⟩ <;> simp

lemma rotapp (σ : G F →* Equiv.Perm I) (g : G F) (b : Bool) (i j : I) :
    rot σ g (b,i,j) = (b,σ g i,σ g j) := rfl

lemma ptRing (hg : ∀ x, x ∈ H ↔ ICv.good S x) (g : B F ≃+* B F)
    (x : Z I → B F) (hx : x ∈ pts H) : pt g 1 x ∈ pts H := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨_, (hg _).mpr (ICv.go g.toRingHom ((hg u).mp hu)),?_⟩
  funext ⟨b,i,j⟩
  cases b <;> rfl

lemma ptRot (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hs : stable H σ)
    (g : G F) (x : Z I → B F) (hx : x ∈ pts H) :
    pt g.toRingEquiv (rot σ g) x ∈ pts H := by
  obtain ⟨u,hu,he⟩ := ptRing hg g.toRingEquiv x hx
  obtain ⟨y,hy,ey⟩ := hs g u hu
  have eq : (Matrix.reindexAlgEquiv (B F) (B F) (σ g)) u.val = y.val := by
    ext i j
    change u.val ((σ g).symm i) ((σ g).symm j) = y.val i j
    rw [← ey,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have ei : (Matrix.reindexAlgEquiv (B F) (B F) (σ g)) u.inv = y.inv := by
    refine left_inv_eq_right_inv ?_ y.val_inv
    rw [←eq,←map_mul,u.inv_val,map_one]
  refine ⟨y,hy,?_⟩
  funext z
  obtain ⟨⟨b,i,j⟩,rfl⟩ := (rot σ g).surjective z
  have e := congrFun he (b,i,j)
  rw [pt,Equiv.symm_apply_apply]
  cases b
  · change y.inv (σ g i) (σ g j) = _
    rw [←ei]
    change u.inv ((σ g).symm (σ g i)) ((σ g).symm (σ g j)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact e
  · exact (ey i j).trans e

lemma frobRet (p : ℕ) [Fact p.Prime] [CharP F p] (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    {P} (hp : Retr (vanI (pts H)) P) :
    ∃ Q, Retr (vanI (pts H)) Q ∧ ∀ i m, (Q i).coeff m ∈ sc F := by
  have he : ∀ᶠ n in atTop, ∀ i, ∀ m ∈ (P i).support,
      iterateFrobenius (B F) p n ((P i).coeff m) ∈ sc F :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun m _ =>
      RadA.sepHigh p _
  obtain ⟨n,hn⟩ := he.exists
  let g := iterateFrobeniusEquiv (B F) p n
  refine ⟨_,actRet g 1 (ptRing hg g) (ptRing hg g.symm) hp,?_⟩
  intro i m
  change (rename id (MvPolynomial.map g.toRingHom (P i))).coeff m ∈ sc F
  rw [rename_id_apply,coeff_map]
  by_cases h : m ∈ (P i).support
  · exact hn i m h
  rw [mem_support_iff,not_not] at h
  rw [h,map_zero]
  exact zero_mem _
lemma contain (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (U : Set (B F)) (hU : U.Finite) (hs : U ⊆ sc F) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧
      U ⊆ L ∧ L.fixingSubgroup ≤ σ.ker := by
  obtain ⟨M,hM,hm,hσ⟩ := RadA.finitePart p ho
  let L := IntermediateField.adjoin F U
  letI := hU.to_subtype
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hl : L ≤ sc F := IntermediateField.adjoin_le_iff.mpr hs
  have hm' : M ≤ sc F := fun x hx => mem_separableClosure_iff.mpr (hm ⟨x,hx⟩)
  refine ⟨M ⊔ L,IntermediateField.finiteDimensional_sup _ _,
    (le_separableClosure_iff F _ _).mp (sup_le hm' hl),
    fun x hx => (show L ≤ M ⊔ L from le_sup_right) (IntermediateField.subset_adjoin F U hx),?_⟩
  intro g hg
  exact hσ ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x ((show M ≤ M ⊔ L from le_sup_left) hx))

lemma agree {L : IntermediateField F (B F)} (hl : L.fixingSubgroup ≤ σ.ker)
    {g h : G F} (e : ∀ z : L, g z.val = h z.val) : σ g = σ h := by
  rw [←inv_mul_eq_one, ←map_inv,←map_mul]
  apply hl
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  rw [AlgEquiv.mul_apply, ←e ⟨x,hx⟩]
  exact AlgEquiv.symm_apply_apply g _

def fixed (r : G F →* Equiv.Perm T) (x : T → B F) :=
  (∀ i, x i ∈ sc F) ∧ ∀ g : G F, ∀ i, x (r g i) = g (x i)

lemma ptFixed {r : G F →* Equiv.Perm T} {x : T → B F}
    (hx : fixed r x) (g : G F) : pt g.toRingEquiv (r g) x = x := by
  funext i
  exact (hx.2 g ((r g).symm i)).symm.trans (congrArg x (Equiv.apply_symm_apply _ _))

lemma actEv {r : G F →* Equiv.Perm T} {x : T → B F}
    (hx : fixed r x) (g : G F) (P : T → R T (B F)) (i : T) :
    aeval x (actP g.toRingEquiv (r g) P i) = g (aeval x (P ((r g).symm i))) := by
  have h := actEval g.toRingEquiv (r g) x (P ((r g).symm i))
  rw [ptFixed hx] at h
  exact h

lemma sepEv (x : T → B F) (hx : ∀ i, x i ∈ sc F)
    (f : R T (B F)) (hf : ∀ m, f.coeff m ∈ sc F) :
    aeval x f ∈ sc F := by
  rw [aeval_eq_eval,eval_eq]
  exact sum_mem fun d _ => mul_mem (hf d) (prod_mem fun i _ => pow_mem (hx i) _)

lemma gSep (g : G F) (z : B F) (h : z ∈ sc F) : g z ∈ sc F :=
  mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp h).map g.toAlgHom g.injective)

lemma fixedSum {W : Type} [Fintype W] {r : G F →* Equiv.Perm T}
    (v : W → T → B F) (hs : ∀ a i, v a i ∈ sc F)
    (he : ∀ g : G F, ∃ e : Equiv.Perm W, ∀ a i, v (e a) (r g i) = g (v a i)) :
    fixed r (fun i => ∑ a, v a i) := by
  refine ⟨fun i => sum_mem fun a _ => hs a i,?_⟩
  intro g i
  obtain ⟨e,h⟩ := he g
  dsimp only
  rw [map_sum,← Equiv.sum_comp e (fun a => v a (r g i))]
  exact Finset.sum_congr rfl fun a _ => h a i
lemma samePoly {L : IntermediateField F (B F)} (hl : L.fixingSubgroup ≤ σ.ker)
    {g h : G F} (e : ∀ z : L, g z.val = h z.val)
    (P : Z I → R (Z I) (B F)) (hc : ∀ i m, (P i).coeff m ∈ L) (i : Z I) :
    actP g.toRingEquiv (rot σ g) P i = actP h.toRingEquiv (rot σ h) P i := by
  have er : rot σ g = rot σ h := by
    ext ⟨b,j,k⟩ <;> rw [rotapp,rotapp,agree hl e]
  have em (j : Z I) : MvPolynomial.map g.toRingEquiv.toRingHom (P j) =
      MvPolynomial.map h.toRingEquiv.toRingHom (P j) := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_map, coeff_map]
    exact e ⟨_,hc j m⟩
  unfold actP actR
  rw [er,RingHom.comp_apply,RingHom.comp_apply,em]

def stepP {K : Type} [Field K] (P : T → R T K) (t : T → K) := fun i => aeval t (P i)
set_option maxHeartbeats 1650000 in
theorem descendedRet (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) [(vanI (pts H)).IsPrime] :
    ∃ P, Retr (vanI (pts H)) P ∧ ∀ x, fixed (rot σ) x → fixed (rot σ) (stepP P x) := by
  classical
  obtain ⟨P₀,h₀⟩ := retG hg
  obtain ⟨P,hp,hc⟩ := frobRet p hg h₀
  let U := ⋃ i, (P i).coeff '' (↑(P i).support : Set _)
  have hu : U.Finite := Set.finite_iUnion fun i => (P i).support.finite_toSet.image _
  have sub : U ⊆ sc F := Set.iUnion_subset fun i => Set.image_subset_iff.mpr fun m _ => hc i m
  obtain ⟨L,hL,hsep,hU,hl⟩ := contain p ho U hu sub
  have hcl (i : Z I) (m) : (P i).coeff m ∈ L := by
    by_cases h : (P i).coeff m = 0
    · rw [h]; exact zero_mem _
    exact hU (Set.mem_iUnion.mpr ⟨i, m, mem_support_iff.mpr h, rfl⟩)
  let W := L →ₐ[F] B F
  letI : Fintype W := inferInstanceAs (Fintype (L →ₐ[F] B F))
  choose l h using RadA.lifts L
  obtain ⟨t,ht⟩ := Algebra.trace_surjective F L 1
  let c : W → B F := fun a => a t
  have ht' : ∑ a, c a = 1 := by
    have e := trace_eq_sum_embeddings (K:=F) (B F) (x:=t)
    rw [ht, map_one] at e
    exact e.symm
  let Q := fun a : W => actP (l a).toRingEquiv (rot σ (l a)) P
  have hq (a : W) : Retr (vanI (pts H)) (Q a) := by
    refine actRet _ _ (ptRot hg hs (l a)) ?_ hp
    have e := ptRot hg hs (l a)⁻¹
    rw [map_inv] at e
    exact e
  refine ⟨_,avgRet c Q ht' hq,?_⟩
  intro x hx
  let v := fun (a : W) i => a t * aeval x (Q a i)
  have ex : stepP (avgP c Q) x = fun i => ∑ a, v a i := by
    funext i
    simp only [stepP,avgP,map_sum,map_mul,aeval_C,c,v]
    rfl
  rw [ex]
  apply fixedSum
  · intro a i
    unfold v Q
    rw [actEv hx, ← h a t]
    exact mul_mem (gSep _ _ ((le_separableClosure F (B F) L) t.property))
      (gSep _ _ (sepEv _ hx.1 _ (hc _)))
  intro g
  let e := (AlgEquiv.refl : (↥L) ≃ₐ[F] (↥L)).arrowCongr g
  refine ⟨e,?_⟩
  intro a i
  have er (z : L) : l (e a) z.val = (g * l a) z.val := by
    rw [AlgEquiv.mul_apply,h,h]
    rfl
  change g (a t) * aeval x (Q (e a) (rot σ g i)) = g (a t * aeval x (Q a i))
  unfold Q
  rw [samePoly hl er _ hcl,actEv hx,actEv hx,map_mul g,AlgEquiv.mul_apply,
    map_mul (rot σ)]
  have hr : ((rot σ g) * (rot σ (l a))).symm (rot σ g i) = (rot σ (l a)).symm i := by
    apply (rot σ g * rot σ (l a)).injective
    rw [Equiv.apply_symm_apply]
    rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  rw [hr]
lemma orbitIncl {V : Type} [AddCommGroup V] [Module (B F) V] (Q : Submodule (B F) V)
    (L : IntermediateField F (B F)) [FiniteDimensional F L]
    [Fintype (L →ₐ[F] B F)] (x : (L →ₐ[F] B F) → V)
    (h : ∀ t : L, ∑ a, a t • x a ∈ Q) (a : L →ₐ[F] B F) : x a ∈ Q := by
  by_contra h0
  obtain ⟨f,hf,hq⟩ := Submodule.exists_le_ker_of_notMem h0
  have he : ∑ b : L →ₐ[F] B F, f (x b) • b.toLinearMap = 0 := by
    ext z
    have hh : f (∑ b : L →ₐ[F] B F, b z • x b) = 0 := hq (h z)
    rw [map_sum] at hh
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul,
      LinearMap.zero_apply]
    exact (Finset.sum_congr rfl (fun b _ => by rw [mul_comm]; exact (f.map_smul (b z) (x b)).symm)).trans hh
  exact hf (Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap F L (B F))
    (fun b => f (x b)) he a)

lemma fixedSpan (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) :
    Submodule.span (B F) {x | fixed (rot σ) x} = ⊤ := by
  classical
  obtain ⟨L,hL,hsl,hl⟩ := RadA.finitePart p ho
  let W := L →ₐ[F] B F
  letI : Fintype W := Fintype.ofFinite _
  choose l h using RadA.lifts L
  let r := rot σ
  have er {g k : G F} (e : ∀ z : L, g z.val = k z.val) : r g = r k := by
    ext ⟨b,i,j⟩ <;> simp only [r,rotapp,agree hl e]
  have one (i : Z I) : Pi.single i 1 ∈ Submodule.span (B F) {x | fixed r x} := by
    let y : W → Z I → B F := fun a : W => Pi.single (r (l a) i) (1 : B F)
    have hy (a : W) (z : L) : a z ∈ sc F := by
      rw [← h]
      exact gSep _ _ (mem_separableClosure_iff.mpr (hsl z))
    have eq : r (l L.val) = 1 := (er (k:=1) (h L.val)).trans (map_one _)
    have ey : y L.val = Pi.single i (1 : B F) := by simp [y,eq]
    rw [←ey]
    apply orbitIncl _ L y
    intro t
    apply Submodule.subset_span
    change fixed r _
    rw [show (∑ a : W, a t • y a) = fun j => ∑ a : W, (a t • y a) j by
      funext j;rw [Finset.sum_apply]]
    apply fixedSum
    · intro a j
      simp only [y,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      split <;> simp [hy,zero_mem]
    intro g
    let e := (AlgEquiv.refl : (↥L) ≃ₐ[F] (↥L)).arrowCongr g
    refine ⟨e,fun a j => ?_⟩
    have re : r (l (e a)) = r g * r (l a) := by
      rw [←map_mul]
      apply er
      intro z
      rw [AlgEquiv.mul_apply,h,h]
      rfl
    have he : e a t = g (a t) := rfl
    simp [y,re,Equiv.Perm.mul_apply,Pi.single_apply,he,apply_ite g]
  apply top_unique
  intro z _
  have hsum : ∑ i, z i • Pi.single i (1 : B F) = z := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (one i)
def space (r : G F →* Equiv.Perm T) : Submodule F (T → B F) := by
  have plus : ∀ x y, fixed r x → fixed r y → fixed r (x+y) := by
    intro x y hx hy
    change fixed r x at hx
    change fixed r y at hy
    exact ⟨fun i => add_mem (hx.1 i) (hy.1 i),fun g i => by
      rw [Pi.add_apply,Pi.add_apply,hx.2,hy.2,map_add]⟩
  have times : ∀ (c : F) x, fixed r x → fixed r (c • x) := by
    intro c x hx
    change fixed r x at hx
    refine ⟨fun i => ?_,fun g i => ?_⟩
    · rw [Pi.smul_apply,Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (hx.1 i)
    · rw [Pi.smul_apply,Pi.smul_apply,hx.2,map_smul]

  exact Submodule.ofLinearComb {x | fixed r x}
    ⟨0, fun _ => zero_mem _, fun _ _ => (map_zero _).symm⟩
    (fun a ha b hb u v => plus _ _ (times u a ha) (times v b hb))

end Descent

end
end EnvB
