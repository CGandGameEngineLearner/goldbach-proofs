import Mathlib
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic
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

section Jets
variable {F K T : Type} [Field K] [Field F] [Algebra F K]

def line (x y : T → K) (i : T) :=
  Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X
def arc (x y : T → K) (f : R T K) := aeval (line x y) f

lemma arcEv (x y : T → K) (f : R T K) (a : K) :
    (arc x y f).eval a = aeval (x + a • y) f := by
  let e := Polynomial.aeval (R:=K) a
  have he : e.comp (aeval (line x y)) = aeval (x + a • y) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    unfold e line
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  exact DFunLike.congr_fun he f

lemma polyF [Infinite F] (u : Polynomial K) (h : ∀ a : F, u.eval (algebraMap F K a) = 0) :
    u = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact (Set.infinite_range_of_injective (algebraMap F K).injective).mono
    (by rintro _ ⟨a,rfl⟩; exact h a)

lemma denseF [Infinite F] (V : Submodule F (T → K))
    (hs : Submodule.span K (V : Set (T → K)) = ⊤)
    (f : R T K) (hf : ∀ x ∈ V, aeval x f = 0) : f = 0 := by
  let P := fun y : T → K => ∀ z ∈ V, aeval (y+z) f = 0
  have hh (x : T → K) (hx : x ∈ Submodule.span K (V : Set (T → K))) :
      ∀ y, P y → ∀ b : K, P (y + b • x) := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      intro y hy b z hz
      have h0 : arc (y+z) x f = 0 := by
        apply polyF (F:=F)
        intro a
        rw [arcEv,algebraMap_smul K a x,add_assoc]
        exact hy _ (V.add_mem hz (V.smul_mem _ h))
      rw [add_right_comm,←arcEv,h0,Polynomial.eval_zero]
    | zero => intro y hy b; rw [smul_zero,add_zero];exact hy
    | add x z _ _ hx hz =>
      intro y hy b
      rw [smul_add,←add_assoc]
      exact hz _ (hx _ hy _) _
    | smul c x _ h => intro y hy b; rw [smul_smul]; exact h _ hy _
  have : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  apply MvPolynomial.funext
  intro x
  have ht := hh x (by rw [hs];trivial) 0 (by intro t h; rw [zero_add]; exact hf t h) 1 0 V.zero_mem
  rw [one_smul,zero_add,add_zero,aeval_eq_eval] at ht
  exact ht.trans (map_zero _).symm
def ga (x : T → K) (i : T) : Polynomial (R T K) :=
  Polynomial.C (C (x i)) + Polynomial.C (X i - C (x i)) * Polynomial.X
def mx (x : T → K) : Ideal (R T K) := RingHom.ker (aeval (R:=K) x)

lemma genArc (x y : T → K) (f : R T K) :
    (aeval (ga x) f).map (aeval y).toRingHom = arc x (y-x) f := by
  let e := Polynomial.mapAlgHom (aeval (R:=K) y)
  have he : e.comp (aeval (ga x)) = aeval (line x (y-x)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    change Polynomial.map (aeval (R:=K) y).toRingHom _ = _
    unfold ga line
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,
      map_sub,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,aeval_X]
    rfl
  exact DFunLike.congr_fun he f

lemma genOne (x : T → K) (f : R T K) :
    (aeval (ga x) f).eval 1 = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,Polynomial.algebraMap_apply,Polynomial.eval_C]
    rfl
  | add _ _ h k => rw [map_add,Polynomial.eval_add,h,k]
  | mul_X _ i h =>
    rw [map_mul,Polynomial.eval_mul,h,aeval_X,ga,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,mul_one,add_sub_cancel]

lemma genCoeff (x : T → K) (f : R T K) (k : ℕ) :
    (aeval (ga x) f).coeff k ∈ (mx x) ^ k := by
  induction f using MvPolynomial.induction_on generalizing k with
  | C a =>
    rw [aeval_C,Polynomial.algebraMap_apply]
    cases k
    · rw [pow_zero,Ideal.one_eq_top];trivial
    · rw [Polynomial.coeff_C_succ];exact zero_mem _
  | add f h hf hh =>
    rw [map_add,Polynomial.coeff_add]
    exact add_mem (hf k) (hh k)
  | mul_X f i hf =>
    rw [map_mul,aeval_X,ga,mul_add,Polynomial.coeff_add,Polynomial.coeff_mul_C]
    refine add_mem (Ideal.mul_mem_right _ _ (hf k)) ?_
    rw [←mul_assoc]
    cases k with
    | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
    | succ k =>
      rw [Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,pow_succ]
      refine Ideal.mul_mem_mul (hf k) ?_
      change (aeval (R:=K) x) (X i - C (x i)) = 0
      rw [map_sub,aeval_X,aeval_C]
      exact sub_self _

lemma highJet [Infinite F] (V : Submodule F (T → K))
    (hs : Submodule.span K (V : Set (T → K)) = ⊤) (x : T → K) (hx : x ∈ V)
    (f : R T K) (n : ℕ) (hf : ∀ y ∈ V, ∀ i < n, (arc x y f).coeff i = 0) :
    f ∈ (mx x)^n := by
  rw [←genOne x f,Polynomial.eval_eq_sum_range]
  apply Ideal.sum_mem
  intro k _
  rw [one_pow,mul_one]
  rcases lt_or_ge k n with h|h
  · have e : (aeval (ga x) f).coeff k = 0 := by
      apply denseF V hs
      intro y hy
      have e := congrArg (fun u : Polynomial K => u.coeff k) (genArc x y f)
      rw [Polynomial.coeff_map] at e
      exact e.trans (hf _ (V.sub_mem hy hx) _ h)
    rw [e];exact zero_mem _
  · exact Ideal.pow_le_pow_right h (genCoeff x f k)
def itP (P : T → R T K) : ℕ → T → R T K
  | 0 => X
  | n+1 => fun i => aeval (itP P n) (P i)

lemma itEv (P : T → R T K) (x : T → K) (n : ℕ) :
    (fun i => aeval x (itP P n i)) = (stepP P)^[n] x := by
  induction n with
  | zero => ext i;rw [itP,aeval_X];rfl
  | succ n ih =>
    funext i
    rw [itP,asub,ih,Function.iterate_succ_apply']
    rfl

lemma itFix {Y : Set (T → K)} {P : T → R T K} (hp : Retr (vanI Y) P)
    (x : T → K) (hx : x ∈ Y) : stepP P x = x := by
  funext i
  have e := memV.mp (hp.1 i) x hx
  rw [map_sub,aeval_X,sub_eq_zero] at e
  exact e

lemma krull [Finite T] {Y : Set (T → K)} [(vanI Y).IsPrime] (x : T → K) (hx : x ∈ Y)
    (f : R T K) (h : ∀ n : ℕ, ∃ g ∈ (mx x)^n, f-g ∈ vanI Y) :
    f ∈ vanI Y := by
  let q := Ideal.Quotient.mk (vanI Y)
  let m := RingHom.ker (evQ x hx)
  have hm : Ideal.map q (mx x) ≤ m := Ideal.map_le_iff_le_comap.mpr fun {_} h => h
  have he : q f ∈ ⨅ n : ℕ, m^n := by
    rw [Ideal.mem_iInf]
    intro n
    obtain ⟨g,hg,e⟩ := h n
    rw [show q f = q g from Ideal.Quotient.eq.mpr e]
    have hi := Ideal.mem_map_of_mem q hg
    rw [Ideal.map_pow] at hi
    exact pow_le_pow_left' hm n hi
  rw [Ideal.iInf_pow_eq_bot_of_isDomain m (RingHom.ker_ne_top _)] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

lemma jetVan [Finite T] [Infinite F] {Y : Set (T → K)} [(vanI Y).IsPrime]
    (V : Submodule F (T → K)) (hs : Submodule.span K (V : Set (T → K)) = ⊤)
    (x : T → K) (hx : x ∈ V) (hy : x ∈ Y) {P : T → R T K} (hp : Retr (vanI Y) P)
    (f : R T K)
    (h : ∀ n : ℕ, ∀ y ∈ V, ∀ i < n, (arc x y (aeval (itP P (2*n)) f)).coeff i = 0) :
    f ∈ vanI Y := by
  apply krull x hy
  intro n
  refine ⟨_,highJet V hs x hx _ n (h n),memV.mpr ?_⟩
  intro t ht
  rw [map_sub,asub,itEv,Function.iterate_fixed (itFix hp t ht),sub_self]

lemma coeffSub [Infinite F] [Fintype T] (V : Submodule F (T → K))
    (q : T → Polynomial K)
    (h : ∀ t : F, (fun i => (q i).eval (algebraMap F K t)) ∈ V) (k : ℕ) :
    (fun i => (q i).coeff k) ∈ V := by
  classical
  by_contra hh
  obtain ⟨l,hl,h₀⟩ := Submodule.exists_le_ker_of_notMem hh
  let c := fun m i => (q i).coeff m
  let s := insert k (Finset.univ.biUnion fun i => (q i).support)
  let Q := ∑ m ∈ s, Polynomial.C (l (c m)) * Polynomial.X ^ m
  have hz : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t _
    have e : (∑ m ∈ s, t^m • c m) = fun i => (q i).eval (algebraMap F K t) := by
      funext i
      rw [Finset.sum_apply,Polynomial.eval_eq_sum, Polynomial.sum_def]
      have hs : (q i).support ⊆ s := fun m hm => Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hm⟩)
      rw [Finset.sum_subset hs ?_]
      · apply Finset.sum_congr rfl
        intro m _
        rw [Pi.smul_apply,Algebra.smul_def,map_pow,mul_comm]
      · intro m _ hm
        rw [Polynomial.notMem_support_iff.mp hm,zero_mul]
    have e₀ : l (∑ m ∈ s, t^m • c m) = 0 := h₀ (e ▸ h t)
    change Q.eval t = 0
    unfold Q
    rw [Polynomial.eval_finsetSum,←e₀,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,map_smul,smul_eq_mul,mul_comm]
  apply hl
  have hq := congrArg (fun g : Polynomial F => g.coeff k) hz
  simpa [Q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,s,
    Finset.sum_ite_eq,Finset.sum_ite_eq'] using hq
end Jets
section Scale
variable {F : Type} [Field F]
lemma uniform (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val) :
    ∃ u : F, u ≠ 0 ∧ u ∈ v.val ∧ Tendsto (fun n : ℕ => emb V u ^ n) atTop (𝓝 0) := by
  letI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have hlt : v.val.valuation a.val < 1 := (v.val.valuation_lt_one_iff a).mp ha.not_isUnit
  have ha' : a.val ≠ 0 := fun h => ha.ne_zero (Subtype.ext h)
  refine ⟨a.val,ha',a.property,?_⟩
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff]
  intro γ _
  obtain ⟨r,s,hr,hs,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=E V)) γ
  let z := r/s
  have hp : 0 < Valued.v z := by rw [show z = _ from rfl,map_div₀]; exact div_pos hr hs
  have ez : Valued.v.restrict z = γ.val := (map_div₀ _ r s).trans he
  obtain ⟨b,hb,he⟩ := TMA.clear v V hv z⁻¹
  have le : Valued.v (emb V b.val) ≤ Valued.v z := by
    change Valued.v (emb V b.val * z⁻¹) ≤ 1 at he
    rwa [map_mul,map_inv₀,←div_eq_mul_inv,div_le_one₀ hp] at he
  obtain ⟨m,u,eu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb ha
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  change Valued.v.restrict (emb V a.val ^ n) < γ.val
  rw [←ez,Valuation.restrict_lt_iff,←map_pow]
  apply lt_of_lt_of_le _ le
  rw [TMA.cmp v V hv ,eu]
  change _ < v.val.valuation ((u.val).val * a.val^m)
  rw [
    map_mul,map_pow,map_pow,(v.val.valuation_eq_one_iff _).mp u.isUnit,one_mul]
  refine lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hlt.le hn) ?_
  rw [pow_succ]
  exact (mul_lt_mul_of_pos_left hlt (by simp [pos_iff_ne_zero,ha'])).trans_eq (mul_one _)
end Scale
section Small
variable {K T : Type} [Field K] {W : ValuationSubring K} {a b x y d : K}

def small (W : ValuationSubring K) (a x : K) := ∃ y ∈ W, x = a*y

lemma small.zero (W : ValuationSubring K) (a : K) : small W a 0 :=
  ⟨0,zero_mem _,(mul_zero a).symm⟩
lemma small.self (W : ValuationSubring K) (a : K) : small W a a :=
  ⟨1,one_mem _,(mul_one a).symm⟩
lemma small.mem (h : small W a x) (ha : a ∈ W) : x ∈ W := by
  obtain ⟨_,hy,rfl⟩ := h
  exact mul_mem ha hy
lemma small.add (h : small W a x) (k : small W a y) : small W a (x+y) := by
  obtain ⟨_,hx,rfl⟩ := h
  obtain ⟨_,hy,rfl⟩ := k
  exact ⟨_,add_mem hx hy,(mul_add ..).symm⟩
lemma small.sub (h : small W a x) (k : small W a y) : small W a (x-y) := by
  obtain ⟨_,hx,rfl⟩ := h
  obtain ⟨_,hy,rfl⟩ := k
  exact ⟨_,sub_mem hx hy,(mul_sub ..).symm⟩
lemma small.mul (h : small W a x) (k : small W b y) : small W (a*b) (x*y) := by
  obtain ⟨_,hx,rfl⟩ := h
  obtain ⟨_,hy,rfl⟩ := k
  exact ⟨_,mul_mem hx hy,mul_mul_mul_comm ..⟩
lemma small.scale (h : small W a x) (k : y ∈ W) : small W a (y*x) := by
  obtain ⟨_,hx,rfl⟩ := h
  exact ⟨_,mul_mem k hx,mul_left_comm ..⟩
lemma small.drop (h : small W (b*a) x) (k : b ∈ W) : small W a x := by
  obtain ⟨_,hx,rfl⟩ := h
  exact ⟨_,mul_mem k hx,by ring⟩
lemma small.dropR (h : small W (a*b) x) (k : b ∈ W) : small W a x := by
  rw [mul_comm] at h
  exact h.drop k
lemma small.cancel (h : small W (d*a) (d*x)) (hd : d ≠ 0) : small W a x := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨_,hb,mul_left_cancel₀ hd (he.trans (mul_assoc ..))⟩
lemma small.pow (h : small W a x) (n : ℕ) : small W (a^n) (x^n) := by
  obtain ⟨_,hx,rfl⟩ := h
  exact ⟨_,pow_mem hx n,mul_pow ..⟩
lemma small.powDrop {m n : ℕ} (h : small W (a^n) x) (ha : a ∈ W) (he : m ≤ n) :
    small W (a^m) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add] at h
  exact h.dropR (pow_mem ha _)

lemma small.hom {L : Type} [Field L] (h : small W a x)
    {O : ValuationSubring L} (e : K →+* L) (he : ∀ y ∈ W, e y ∈ O) : small O (e a) (e x) := by
  obtain ⟨_,hx,rfl⟩ := h
  exact ⟨_,he _ hx,map_mul ..⟩

lemma boundedEv (W : ValuationSubring K) (f : R T K) :
    ∃ d : K, d ≠ 0 ∧ d ∈ W ∧ ∀ z : T → K, (∀ i, z i ∈ W) → d * aeval z f ∈ W := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rcases W.mem_or_inv_mem a with h|h
    · exact ⟨1,one_ne_zero,one_mem _,fun z _ => by rw [one_mul,aeval_C];exact h⟩
    by_cases ha : a = 0
    · subst a;exact ⟨1,one_ne_zero,one_mem _,fun z _ => by simp [zero_mem]⟩
    exact ⟨_,inv_ne_zero ha,h,fun z _ => by rw [aeval_C];change a⁻¹*a ∈ W;rw [inv_mul_cancel₀ ha];exact one_mem _⟩
  | add f g hf hg =>
    obtain ⟨a,ha,ra,ea⟩ := hf
    obtain ⟨b,hb,rb,eb⟩ := hg
    refine ⟨a*b,mul_ne_zero ha hb,mul_mem ra rb,fun z hz => ?_⟩
    rw [map_add,mul_add,mul_comm a b,mul_assoc,mul_comm b a,mul_assoc]
    exact add_mem (mul_mem rb (ea z hz)) (mul_mem ra (eb z hz))
  | mul_X f i hf =>
    obtain ⟨a,ha,ra,ea⟩ := hf
    exact ⟨a,ha,ra,fun z hz => by rw [map_mul,aeval_X,←mul_assoc];exact mul_mem (ea _ hz) (hz i)⟩

def scaled (W : ValuationSubring K) (S : Set (R T K)) (k : ℕ) (d : K) (f : R T K) :=
  ∀ z : T → K, (∀ i, z i ∈ W) → ∀ t : K,
    (∀ g ∈ S, small W t (aeval z g)) → small W (t^k) (d * aeval z f)
open scoped Pointwise
lemma boundIdeal (W : ValuationSubring K) (S : Set (R T K)) (k : ℕ) (f : R T K)
    (hf : f ∈ (Ideal.span S)^k) :
    ∃ d : K, d ≠ 0 ∧ d ∈ W ∧ scaled W S k d f := by
  have ee : (Ideal.span S)^k = Ideal.span (S^k) := by
    clear hf
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Ideal.span_mul_span,pow_succ]
  rw [ee] at hf
  clear ee
  induction hf using Submodule.span_induction with
  | mem f h =>
    refine ⟨1,one_ne_zero,one_mem _,fun z hz t ht => ?_⟩
    rw [one_mul]
    clear hz
    induction k generalizing f with
    | zero =>
      rw [pow_zero] at h
      change f = 1 at h
      rw [h,map_one,pow_zero]
      exact small.self _ _
    | succ k ih =>
      rw [pow_succ] at h
      obtain ⟨u,hu,v,hv,rfl⟩ := h
      rw [map_mul,pow_succ]
      exact (ih _ hu).mul (ht _ hv)
  | zero => exact ⟨1, one_ne_zero,one_mem _, fun z _ t _ => by rw [map_zero,mul_zero];exact small.zero _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha,ra,ea⟩ := hf
    obtain ⟨b,hb,rb,eb⟩ := hg
    refine ⟨a*b,mul_ne_zero ha hb,mul_mem ra rb,fun z hz t ht => ?_⟩
    rw [map_add,mul_add,mul_comm a b,mul_assoc,mul_comm b a,mul_assoc]
    exact ((ea z hz t ht).scale rb).add ((eb z hz t ht).scale ra)
  | smul c f _ hf =>
    obtain ⟨a,ha,ra,ea⟩ := hf
    obtain ⟨b,hb,rb,eb⟩ := boundedEv W c
    refine ⟨b*a,mul_ne_zero hb ha,mul_mem rb ra,fun z hz t ht => ?_⟩
    rw [smul_eq_mul,map_mul,mul_mul_mul_comm]
    exact (ea z hz t ht).scale (eb _ hz)
lemma boundedSet (W : ValuationSubring K) (S : Set (R T K)) (k : ℕ) (A : Set (R T K))
    (ha : A.Finite) (hf : ∀ f ∈ A, f ∈ (Ideal.span S)^k) :
    ∃ d : K, d ≠ 0 ∧ d ∈ W ∧ ∀ f ∈ A, scaled W S k d f := by
  classical
  induction A,ha using Set.Finite.induction_on with
  | empty => exact ⟨1,one_ne_zero,one_mem _, by simp⟩
  | @insert f A _ _ ih =>
    obtain ⟨a,ha,ra,ea⟩ := boundIdeal W S k f (hf _ (Set.mem_insert _ _))
    obtain ⟨b,hb,rb,eb⟩ := ih (fun g hg => hf _ (Set.mem_insert_of_mem _ hg))
    refine ⟨b*a,mul_ne_zero hb ha,mul_mem rb ra,?_⟩
    rintro g (rfl|hg) z hz t ht
    · rw [mul_assoc]; exact (ea z hz t ht).scale rb
    · rw [mul_comm b a,mul_assoc]; exact (eb _ hg z hz t ht).scale ra

variable {S : Finset (R T K)} {P : T → R T K}
def resid (W : ValuationSubring K) (S : Finset (R T K)) (t : K) (z : T → K) :=
  ∀ f ∈ S, small W t (aeval z f)

theorem stepBound [Finite T] (W : ValuationSubring K) (hr : Retr (Ideal.span (S : Set (R T K))) P) :
    ∃ d : K, d ≠ 0 ∧ d ∈ W ∧ ∀ z : T → K, (∀ i, z i ∈ W) → ∀ t ∈ W,
    resid W S (d*t) z → (∀ i, small W t (stepP P z i - z i)) ∧ resid W S (d*(t*t)) (stepP P z) := by
  obtain ⟨a,ha,ra,ea⟩ := boundedSet W (S : Set (R T K)) 1 (Set.range (fun i => P i - X i))
    (Set.finite_range _) (by
      rintro _ ⟨i,rfl⟩
      rw [pow_one]
      exact hr.1 i)
  obtain ⟨b,hb,rb,eb⟩ := boundedSet W (S : Set (R T K)) 2 (aeval (R:=K) P '' (S : Set (R T K)))
    (S.finite_toSet.image _) (by
      rintro _ ⟨f,hf,rfl⟩
      exact (pow_two (Ideal.span (S : Set (R T K)))).symm ▸ hr.2 f (Ideal.subset_span hf))
  refine ⟨a*b,mul_ne_zero ha hb,mul_mem ra rb,fun z hz t ht hs => ⟨?_,?_⟩⟩
  · intro i
    have h := ea _ (Set.mem_range_self i) z hz _ hs
    rw [pow_one,map_sub,aeval_X,mul_assoc] at h
    exact (h.cancel ha).drop rb
  intro f hf
  have h := eb _ (Set.mem_image_of_mem _ hf) z hz _ hs
  rw [asub,pow_two,show (a*b*t)*(a*b*t) = a*(b*(a*b*(t*t))) by ring] at h
  exact (h.drop ra).cancel hb

def traj (P : T → R T K) (z : T → K) (n : ℕ) := (stepP P)^[n] z
lemma trajE (P : T → R T K) (z : T → K) (n : ℕ) :
    traj P z (n+1) = stepP P (traj P z n) := Function.iterate_succ_apply' _ _ _

theorem trajectory [Finite T] (W : ValuationSubring K) (hr : Retr (Ideal.span (S : Set (R T K))) P) :
    ∃ d : K, d ≠ 0 ∧ ∀ z : T → K, (∀ i, z i ∈ W) → ∀ s ∈ W, resid W S (d*s) z →
      (∀ n, resid W S (s^(n+1)) (traj P z n)) ∧
      (∀ (m n : ℕ), m ≤ n → ∀ i, small W (s^(m+1)) (traj P z n i - traj P z m i)) := by
  obtain ⟨d,hd,rd,e⟩ := stepBound W hr
  refine ⟨d,hd,fun z hz s hs h₀ => ?_⟩
  have stage (n : ℕ) : (∀ i, traj P z n i ∈ W) ∧ resid W S (d*s^(n+1)) (traj P z n) := by
    induction n with
    | zero => rw [pow_one];exact ⟨hz,h₀⟩
    | succ n ih =>
      rw [trajE]
      obtain ⟨h,k⟩ := e _ ih.1 _ (pow_mem hs _) ih.2
      constructor
      · intro i
        have hh := add_mem ((h i).mem (pow_mem hs _)) (ih.1 i)
        rwa [sub_add_cancel] at hh
      intro f hf
      have hh := k f hf
      rw [←pow_add, show n + 1 + (n + 1) = n + (n+1+1) by omega,pow_add s n,
        mul_left_comm] at hh
      exact hh.drop (pow_mem hs _)
  refine ⟨fun n f hf => ((stage n).2 f hf).drop rd,?_⟩
  intro m n hn i
  induction n,hn using Nat.le_induction with
  | base => rw [sub_self];exact small.zero _ _
  | succ n hn ih =>
    rw [trajE, ←sub_add_sub_cancel _ (traj P z n i)]
    exact (((e _ (stage n).1 _ (pow_mem hs _) (stage n).2).1 i).powDrop hs (by omega)).add ih
end Small
section Conv
variable {K L Γ T : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [Valued L Γ] [Algebra K L]
abbrev ov (L : Type) [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    [Valued L Γ] : ValuationSubring L := Valued.v.valuationSubring
lemma small_le {a x : L} (h : small (ov L) a x) :
    Valued.v.restrict x ≤ Valued.v.restrict a := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [Valuation.restrict_le_iff,map_mul]
  exact (mul_le_mul_of_nonneg_left (show Valued.v y ≤ 1 from hy) zero_le).trans_eq (mul_one _)

lemma tendSmall {u v : ℕ → L} (hu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, small (ov L) (u n) (v n)) : Tendsto v atTop (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at hu ⊢
  intro γ _
  filter_upwards [hu γ trivial, he] with n hn h
  exact lt_of_le_of_lt (small_le h) hn

lemma nearLimit [CompleteSpace L] {s : L} (hs : Tendsto (fun n : ℕ => s^(n+1)) atTop (𝓝 0))
    (z : ℕ → L) (h : ∀ m n, m ≤ n → small (ov L) (s^(m+1)) (z n - z m)) :
    ∃ w, Tendsto z atTop (𝓝 w) ∧
      ∀ m, small (ov L) (s^(m+1)) (w - z m) := by
  have hc : CauchySeq z := by
    rw [cauchySeq_iff_tendsto,(Valued.hasBasis_uniformity _ _).tendsto_right_iff]
    rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at hs
    intro γ _
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hs γ trivial)
    filter_upwards [eventually_ge_atTop (m,m)] with n hn
    have hv := (h m n.2 hn.2).sub (h m n.1 hn.1)
    rw [sub_sub_sub_cancel_right] at hv
    exact lt_of_le_of_lt (small_le hv) (hm _ le_rfl)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w,hw,fun m => ?_⟩
  by_cases he : s^(m+1) = 0
  · have hz : z =ᶠ[atTop] fun _ => z m := by
      filter_upwards [eventually_ge_atTop m] with n hn
      obtain ⟨t,_,ht⟩ := h m n hn
      rwa [he,zero_mul,sub_eq_zero] at ht
    have : w = z m := tendsto_nhds_unique hw (tendsto_const_nhds.congr' hz.symm)
    rw [this,sub_self];exact small.zero _ _
  refine ⟨(w-z m)/(s^(m+1)),?_,(mul_div_cancel₀ _ he).symm⟩
  apply (Valued.isClosed_valuationSubring L).mem_of_tendsto
    ((hw.sub_const (z m)).div_const (s^(m+1)))
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨t,ht,et⟩ := h m n hn
  change (z n-z m)/s^(m+1) ∈ ov L
  rwa [et,mul_div_cancel_left₀ _ he]

lemma evContinuous (f : R T K) : Continuous fun z : T → L => aeval z f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp only [map_mul,aeval_X]; exact h.mul (continuous_apply _)

lemma evMap (x : T → K) (f : R T K) :
    aeval (fun i => algebraMap K L (x i)) f = algebraMap K L (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C];rfl
  | add _ _ h k => rw [map_add,h,k,map_add,map_add]
  | mul_X _ i h => rw [map_mul,h,aeval_X,map_mul,map_mul,aeval_X]
variable (L)
def wRing : ValuationSubring K := (ov L).comap (algebraMap K L)
lemma evSmall {s x : K} (h : small (wRing (K:=K) L) s x) :
    small (ov L) (algebraMap K L s) (algebraMap K L x) :=
  h.hom _ (fun _ hx => hx)
variable {L}

lemma smallEventually {u : ℕ → K} (ht : Tendsto (fun n => algebraMap K L (u n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, u n ∈ wRing L :=
  ht.eventually ((Valued.isOpen_valuationSubring L).eventually_mem (zero_mem _))

lemma init [Finite T] (S : Finset (R T K)) {x : T → K} (hx : ∀ i, x i ∈ wRing L)
    (hf : ∀ f ∈ S, aeval x f = 0) (y : T → K) {d : K} (hd : d ≠ 0)
    {u : ℕ → K} (ht : Tendsto (fun n => algebraMap K L (u n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (∀ i, (x + (u n)^2 • y) i ∈ wRing L) ∧
      resid (wRing L) S (d*u n) (x + (u n)^2 • y) := by
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    have h : Tendsto (fun n => algebraMap K L ((u n)^2 * y i)) atTop (𝓝 0) := by
      simp only [map_mul,map_pow]
      simpa using (ht.pow 2).mul_const (algebraMap K L (y i))
    filter_upwards [smallEventually h] with n hn
    exact add_mem (hx i) hn
  apply (eventually_all_finset S).mpr
  intro f h
  have h0 : Polynomial.X ∣ arc x y f := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,arcEv,zero_smul,add_zero,hf _ h]
  obtain ⟨q,hq⟩ := h0
  have hq' : Tendsto (fun n => algebraMap K L (q.eval ((u n)^2))) atTop
      (𝓝 (q.eval₂ (algebraMap K L) 0)) := by
    simp only [← Polynomial.eval₂_at_apply,map_pow]
    apply (q.continuous_eval₂ _).continuousAt.tendsto.comp
    simpa using ht.pow 2
  have hl : Tendsto (fun n => algebraMap K L (u n * q.eval ((u n)^2) / d)) atTop (𝓝 0) := by
    simp only [map_div₀,map_mul]
    simpa using (ht.mul hq').div_const (algebraMap K L d)
  filter_upwards [smallEventually hl] with n hn
  refine ⟨_,hn,?_⟩
  rw [←arcEv,hq,Polynomial.eval_mul,Polynomial.eval_X]
  field_simp

def incT (K L : Type) [Field K] [Field L] [Algebra K L] (x : T → K) :=
  fun i => algebraMap K L (x i)

lemma solve [Finite T] [CompleteSpace L] {x : T → K} {Y : Set (T → K)} (hy : x ∈ Y)
    (hx : ∀ i, x i ∈ wRing L) {P : T → R T K} (hp : Retr (vanI Y) P) (y : T → K)
    {u : ℕ → K} (ht : Tendsto (fun n => algebraMap K L (u n)) atTop (𝓝 0))
    (hpow : ∀ᶠ n in atTop, Tendsto (fun m : ℕ => (algebraMap K L (u n))^(m+1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ w : T → L, (∀ f ∈ vanI Y, aeval w f = 0) ∧
      let z := fun m => incT K L (traj P (x + (u n)^2 • y) m)
      Tendsto z atTop (𝓝 w) ∧ ∀ m i, small (ov L) ((algebraMap K L (u n))^(m+1)) (w i - z m i) := by
  classical
  obtain ⟨S,hs⟩ := IsNoetherian.noetherian (vanI Y)
  change Ideal.span (S : Set (R T K)) = vanI Y at hs
  have hS (f) (hf : f ∈ S) : f ∈ vanI Y := hs ▸ Ideal.subset_span hf
  have hp' : Retr (Ideal.span (S : Set (R T K))) P := hs.symm ▸ hp
  obtain ⟨d,hd,step⟩ := trajectory (wRing L) hp'
  filter_upwards [smallEventually ht,hpow,init S hx (fun f h => memV.mp (hS f h) _ hy) y hd ht]
    with n hu hpw hi
  let r := traj P (x + u n ^ 2 • y)
  let z := fun m => incT K L (r m)
  obtain ⟨h₁,h₂⟩ := step _ hi.1 _ hu hi.2
  have est (i : T) (m k : ℕ) (h : m ≤ k) :
      small (ov L) (algebraMap K L (u n) ^ (m+1)) (z k i - z m i) := by
    have e := evSmall L (h₂ m k h i)
    rw [map_pow,map_sub] at e
    exact e
  choose w hw hb using fun i : T => nearLimit hpw (fun m => z m i) (est i)
  have hw' : Tendsto z atTop (𝓝 w) := tendsto_pi_nhds.mpr hw
  refine ⟨w,?_,hw',fun m i => hb i m⟩
  have hk : vanI Y ≤ RingHom.ker (aeval (R:=K) w) := by
    rw [←hs,Ideal.span_le]
    intro f hf
    apply RingHom.mem_ker.mpr
    apply tendsto_nhds_unique (((evContinuous f).tendsto _).comp hw')
    apply tendSmall hpw
    filter_upwards with m
    have e := evSmall L (h₁ m f hf)
    rw [map_pow] at e
    change small _ _ (aeval (fun i => algebraMap K L (r m i)) f)
    rw [evMap]
    exact e
  exact fun f hf => hk hf
end Conv
section Read
variable {K L Γ T : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [Valued L Γ] [Algebra K L]
lemma readC (W : Set (T → L)) (hc : IsClosed W) {u : ℕ → L}
    (h₀ : ∀ n, u n ≠ 0) (ht : Tendsto u atTop (𝓝 0))
    (hs : ∀ n, ∀ x ∈ W, ∀ y ∈ W, ((u n)^2)⁻¹ • (x-y) ∈ W)
    (q : T → Polynomial K) (m : ℕ)
    (ha : ∀ᶠ n in atTop, ∃ w ∈ W, ∀ i, small (ov L) ((u n)^(m+1))
      (w i - (q i).eval₂ (algebraMap K L) ((u n)^2)))
    (k : ℕ) (hk : 2*k ≤ m) : (fun i => algebraMap K L ((q i).coeff k)) ∈ W := by
  classical
  induction k generalizing m q
  all_goals
    have hzero : (fun i => algebraMap K L ((q i).coeff 0)) ∈ W := by
      obtain ⟨j,hj⟩ := eventually_atTop.mp ha
      have he (n : ℕ) : ∃ w ∈ W, ∀ i, small (ov L) ((u n)^(m+1))
          (w i - (q i).eval₂ (algebraMap K L) ((u n)^2)) ∨ n < j := by
        by_cases hn : j ≤ n
        · obtain ⟨w,hw,h⟩ := hj _ hn
          exact ⟨w,hw,fun i => Or.inl (h i)⟩
        · obtain ⟨w,hw,_⟩ := hj j le_rfl
          exact ⟨w,hw,fun _ => Or.inr (not_le.mp hn)⟩
      choose w hw hh using he
      refine hc.mem_of_tendsto (b:=atTop) (f:=w) ?_ (Eventually.of_forall hw)
      apply tendsto_pi_nhds.mpr
      intro i
      have ht' : Tendsto (fun n => (q i).eval₂ (algebraMap K L) ((u n)^2))
          atTop (𝓝 (algebraMap K L ((q i).coeff 0))) := by
        rw [←Polynomial.eval₂_at_zero]
        apply ((q i).continuous_eval₂ _).continuousAt.tendsto.comp
        simpa using ht.pow 2
      have hpow : Tendsto (fun n => (u n)^(m+1)) atTop (𝓝 0) := by
        simpa using ht.pow (m+1)
      have hev := tendSmall (v:= fun n => w n i - (q i).eval₂ (algebraMap K L) ((u n)^2))
        hpow ((eventually_ge_atTop j).mono (fun n hn => (hh n i).resolve_right (not_lt.mpr hn)))
      simpa using hev.add ht'
  · exact hzero
  rename_i k ih
  let v := fun i => algebraMap K L ((q i).coeff 0)
  have e (i : T) : (q i).divX.coeff k = (q i).coeff (k+1) := Polynomial.coeff_divX
  simp_rw [←e]
  apply ih (fun i => (q i).divX) (m-2) _ (by omega)
  filter_upwards [ha] with n h
  obtain ⟨w,hw,he⟩ := h
  refine ⟨_, hs n w hw v hzero, fun i => ?_⟩
  have a := he i
  have ee : (q i).eval₂ (algebraMap K L) (u n ^ 2) =
      u n ^ 2 * (q i).divX.eval₂ (algebraMap K L) (u n ^ 2) + v i := by
    conv_lhs => rw [←Polynomial.X_mul_divX_add (q i)]
    rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C]
  rw [ee,show m+1=2+(m-2+1) by omega,pow_add] at a
  apply small.cancel (d:=(u n)^2) (hd:=pow_ne_zero _ (h₀ n))
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,mul_inv_cancel_left₀ (pow_ne_zero _ (h₀ n)),
    sub_right_comm,←sub_add_eq_sub_sub]
  exact a
end Read
section Dens
variable {K F L Γ T : Type} [Field K] [Field F] [Algebra F K] [Field L]
  [LinearOrderedCommGroupWithZero Γ] [Valued L Γ] [Algebra K L] [Fintype T] [DecidableEq T]
lemma decompLin (l : (T → K) →ₗ[K] K) (x : T → K) :
    ∑ i, l (Pi.single i 1) * x i = l x := by
  have e : (∑ i, x i • Pi.single i (1 : K)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  conv_rhs => rw [←e,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])

def linPol (l : (T → K) →ₗ[K] K) : R T K :=
  ∑ i, C (l (Pi.single i 1)) * X i
lemma linPolEval (l : (T → K) →ₗ[K] K) (x : T → K) :
    aeval x (linPol l) = l x := by
  simp only [linPol,map_sum,map_mul,aeval_X,aeval_C]
  exact decompLin l x

lemma linPolCoeff (l : (T → K) →ₗ[K] K) (P : T → R T K) (x y : T → K) (m : ℕ) :
    (arc x y (aeval P (linPol l))).coeff m =
      l (fun i => (arc x y (P i)).coeff m) := by
  unfold arc
  rw [asub]
  simp only [linPol,map_sum,map_mul,aeval_X,aeval_C,Polynomial.algebraMap_apply,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  exact decompLin l _

lemma arcIt (x y : T → K) (t : K) (P : T → R T K) (m : ℕ) :
    (fun i => (arc x y (itP P m i)).eval t) = traj P (x + t • y) m := by
  simp only [arcEv]
  exact itEv _ _ _

lemma trajMem (V : Submodule F (T → K)) (P : T → R T K) (hP : ∀ x ∈ V, stepP P x ∈ V)
    {x y} (hx : x ∈ V) (hy : y ∈ V) (t : F) (n : ℕ) :
    traj P (x + algebraMap F K t • y) n ∈ V := by
  induction n with
  | zero => rw [algebraMap_smul];exact V.add_mem hx (V.smul_mem _ hy)
  | succ n ih => rw [trajE]; exact hP _ ih

set_option maxHeartbeats 1200000 in
lemma spans [Infinite F] [CompleteSpace L] {Y : Set (T → K)} [(vanI Y).IsPrime]
    (V : Submodule F (T → K)) (hV : Submodule.span K (V : Set (T → K)) = ⊤)
    (x : T → K) (hx : x ∈ V) (hy : x ∈ Y) (hr : ∀ i, x i ∈ wRing L)
    {P : T → R T K} (hp : Retr (vanI Y) P) (pv : ∀ z ∈ V, stepP P z ∈ V)
    (u : F) (hu : u ≠ 0) (ht : Tendsto
      (fun n : ℕ => algebraMap K L (algebraMap F K u)^n) atTop (𝓝 0))
    (W : Set (T → L)) (hc : IsClosed W)
    (hs : ∀ b : F, ∀ z ∈ W, ∀ y ∈ W, algebraMap K L (algebraMap F K b) • (z-y) ∈ W)
    (hsat : ∀ w : T → L, (∀ f ∈ vanI Y, aeval w f = 0) →
      w ∈ closure (incT K L '' (V : Set (T → K))) → w ∈ W) :
    Y ⊆ Submodule.span K {z | z ∈ V ∧ incT K L z ∈ W} := by
  intro a ha
  by_contra hn
  obtain ⟨l,hl,hkill⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hl
  rw [←linPolEval]
  suffices linPol l ∈ vanI Y from memV.mp this a ha
  apply jetVan V hV x hx hy hp
  intro n y hv k hk
  let m := 2*n
  let q := fun i => arc x y (itP P m i)
  rw [linPolCoeff]
  apply hkill
  apply Submodule.subset_span
  change (fun i => (q i).coeff k) ∈ V ∧ (fun i => algebraMap K L ((q i).coeff k)) ∈ W
  constructor
  · apply coeffSub V q
    intro b
    unfold q
    rw [arcIt]
    exact trajMem V P pv hx hv _ _
  let s := fun j : ℕ => algebraMap F K (u^j)
  let t := fun j => algebraMap K L (s j)
  have nt (j) : t j ≠ 0 := by simp [t,s,hu]
  have ht' : Tendsto t atTop (𝓝 0) := by simpa only [t,s,map_pow] using ht
  have hpw : ∀ᶠ j in atTop, Tendsto (fun i : ℕ => t j ^ (i+1)) atTop (𝓝 0) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have he : Tendsto (fun i : ℕ => j*(i+1)) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun i => by
        change i ≤ j * (i+1)
        exact le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_left _ hj)) tendsto_id
    simpa only [t,s,map_pow, Function.comp_def,pow_mul] using ht.comp he
  have substab (j) : ∀ z ∈ W, ∀ y ∈ W, ((t j)^2)⁻¹ • (z-y) ∈ W := by
    have e := hs (((u^j) ^ 2)⁻¹)
    rw [map_inv₀,map_inv₀,map_pow,map_pow] at e
    exact e
  apply readC W hc nt ht' substab q m _ k (by unfold m;omega)
  filter_upwards [solve hy hr hp y (u:=s) ht' hpw] with j hj
  obtain ⟨w,hw,hz,hclose⟩ := hj
  refine ⟨w,hsat w hw ?_,fun i => ?_⟩
  · apply mem_closure_of_tendsto hz
    filter_upwards with b
    exact ⟨_,by
      rw [show (s j)^2 = algebraMap F K ((u^j)^2) from (map_pow ..).symm]
      exact trajMem V P pv hx hv _ _,rfl⟩
  · change small _ _ (_ - (q i).eval₂ (algebraMap K L) ((algebraMap K L (s j))^2))
    rw [←map_pow (algebraMap K L) (s j) 2,Polynomial.eval₂_at_apply]
    have e : (q i).eval (s j ^ 2) = traj P (x + s j ^ 2 • y) m i :=
      congrFun (arcIt x y (s j ^ 2) P m) i
    rw [e]
    exact hclose m i
end Dens
section Linear
variable {F I J K L : Type} [Field F] [Field K] [Field L] [Fintype I] [DecidableEq I] [Fintype J]
  {d : G F → U I (B F)} {σ : G F →* Equiv.Perm I}
  {b : J → M I (B F)}
abbrev splitD (F I : Type) [Field F] [Fintype I] [DecidableEq I] : G F → U I (B F) :=
  fun _ => 1

lemma fixed_mat {x : Z I → B F} (hx : x ∈ space (rot σ)) :
    fixM (splitD F I) σ (mat x true) := by
  change fixed (rot σ) x at hx
  exact (RadA.fix_eq _).mpr ⟨fun i j => mem_separableClosure_iff.mp (hx.1 (true,i,j)),
    fun g i j => hx.2 g (true,i,j)⟩

lemma idFix (σ : G F →* Equiv.Perm I) :
    ICv.coord (1 : U I (B F)) ∈ space (rot σ) := by
  change fixed (rot σ) _
  constructor
  · rintro ⟨b,i,j⟩
    cases b <;> exact mem_separableClosure_iff.mpr (RadA.sone i j)
  · rintro g ⟨b,i,j⟩
    cases b <;> exact RadA.equivM.one σ g i j

lemma idInt (W : ValuationSubring K) (i : Z I) : ICv.coord (1 : U I K) i ∈ W := by
  obtain ⟨b,i,j⟩ := i
  cases b <;> change (1 : M I K) i j ∈ W <;> rw [Matrix.one_apply] <;> split <;> simp [zero_mem,one_mem]

lemma fsum (hb : ∀ i, fixM d σ (b i)) (u : J → F) :
    fixM d σ (lin b (algebraMap F (B F) ∘ u)) := by
  constructor
  · intro i j
    rw [←mem_separableClosure_iff,lin,Matrix.sum_apply]
    exact sum_mem fun t _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (mem_separableClosure_iff.mpr ((hb t).1 i j))
  intro g
  rw [lin,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tw_smul,(hb i).2 g,Function.comp_apply,g.commutes]

lemma ratLin (hi : LinearIndependent (B F) b) (hb : ∀ i, fixM d σ (b i))
    {c : J → B F} (hx : fixM d σ (lin b c)) (i : J) :
    ∃ a : F, algebraMap F (B F) a = c i := by
  apply rational (sepcoeff hi (fun j => (hb j).1) hx.1 i)
  intro g
  have e : lin b (g ∘ c) = lin b c := by
    conv_rhs => rw [← hx.2 g]
    rw [lin,lin,map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [tw_smul,(hb j).2 g];rfl)
  exact Fintype.linearIndependent_iffₛ.mp hi _ _ e i

lemma ratSpan {Y : Set (M I (B F))} (hY : ∀ y ∈ Y, fixM d σ y)
    {x : M I (B F)} (hx : fixM d σ x) (hs : x ∈ Submodule.span (B F) Y) :
    ∃ (J : Type) (_ : Fintype J) (v : J → M I (B F)) (u : J → F),
      (∀ i, v i ∈ Y) ∧ lin v (algebraMap F (B F) ∘ u) = x := by
  classical
  obtain ⟨A,ha,hsp,hi⟩ := exists_linearIndependent (B F) Y
  letI := hi.finite
  letI : Fintype A := Fintype.ofFinite _
  let v : A → M I (B F) := Subtype.val
  rw [← hsp,← show Set.range v = A from Subtype.range_val] at hs
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
  change lin v c = x at hc
  choose u hu using ratLin (b:=v) hi (fun i => hY _ (ha i.property)) (hc.symm ▸ hx : fixM d σ (lin v c))
  exact ⟨A,inferInstance,v,u,fun i => ha i.property,by
    rw [show (algebraMap F (B F) ∘ u) = c by funext i;exact hu i,hc]⟩

lemma mapScale (e : K →+* L) (x : M I K) (c : K) : e.mapMatrix (c • x) = (e c) • (e.mapMatrix x) := by
  ext i j
  exact map_mul e c (x i j)

variable [TopologicalSpace L] [IsTopologicalRing L] {e : B F →+* L}
def Loc (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (e : B F →+* L) :=
  closure (source d σ e)

lemma locSub {x y : M I L} (hx : x ∈ Loc d σ e) (hy : y ∈ Loc d σ e) : x-y ∈ Loc d σ e := by
  have h : (x,y) ∈ closure (source d σ e ×ˢ source d σ e) := by
    rw [closure_prod_eq]; exact ⟨hx,hy⟩
  refine map_mem_closure (f:=fun p : M I L × M I L => p.1-p.2) (continuous_fst.sub continuous_snd) h ?_
  rintro ⟨_,_⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  exact ⟨a-b,fsub _ _ ha hb,(map_sub _ _ _).symm⟩

lemma locSmul {x : M I L} (hx : x ∈ Loc d σ e) (a : F) :
    e (algebraMap F (B F) a) • x ∈ Loc d σ e := by
  refine map_mem_closure (f:=fun t => e (algebraMap F (B F) a) • t)
    (continuous_id.const_smul (e (algebraMap F (B F) a))) hx ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨algebraMap F (B F) a • y,⟨?_,?_⟩,(mapScale _ _ _).symm⟩
  · intro i j
    exact mem_separableClosure_iff.mp (mul_mem (IntermediateField.algebraMap_mem _ _)
      (mem_separableClosure_iff.mpr (hy.1 i j)))
  · intro g
    rw [tw_smul,g.commutes,hy.2]

lemma locLin (v : J → M I L) (hv : ∀ i, v i ∈ Loc d σ e) (u : J → F) :
    lin v (fun i => e (algebraMap F (B F) (u i))) ∈ Loc d σ e := by
  have ez : (0 : M I L) ∈ Loc d σ e := by
    have h : (1 : M I L) ∈ Loc d σ e := subset_closure ⟨_,fone d σ,(map_one _).symm⟩
    simpa using locSub h h
  apply Finset.sum_induction _ (fun x => x ∈ Loc d σ e) _ ez
  · exact fun i _ => locSmul (hv i) _
  · intro a b ha hb
    simpa using locSub ha (locSub ez hb)

def cj (a : U I K) (x : M I K) := a.inv * x * a.val

lemma cj_lin (a : U I K) (b : J → M I K) (c : J → K) : cj a (lin b c) = lin (cj a ∘ b) c := by
  simp only [cj,lin,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Function.comp_apply]

lemma cj_sm (a : U I K) (x : M I K) (c : K) : cj a (c • x) = c • cj a x := by
  rw [cj,cj,Matrix.mul_smul,Matrix.smul_mul]

lemma cj_sub (a : U I K) (x y : M I K) : cj a (x-y) = cj a x - cj a y := by
  rw [cj,cj,cj,mul_sub,sub_mul]

lemma cjCont (a : U I L) : Continuous (cj a) :=
  (continuous_const.mul continuous_id).mul continuous_const
end Linear
section Necessity
variable {I F L : Type} [Fintype I] [DecidableEq I] [Field F] [Field L]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I (B F))}
  {σ : G F →* Equiv.Perm I} {d : G F → U I (B F)}
def alg (H : Subgroup (U I (B F))) := Submodule.span (B F) (Set.range fun x : H => x.val.val)
lemma gmem (x : H) : x.val.val ∈ alg H := Submodule.subset_span (Set.mem_range_self x)

variable [TopologicalSpace L] [IsTopologicalRing L] (e : B F →+* L) (a : U I L)
def goodSpan (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) :=
  {x : M I (B F) | fixM (splitD F I) σ x ∧ cj a (e.mapMatrix x) ∈ Loc d σ e}

lemma projSpan {Y : Set (Z I → B F)} (Y' : Set (M I (B F)))
    (ht : ∀ z ∈ Y, mat z true ∈ Y') (x : Z I → B F)
    (hx : x ∈ Submodule.span (B F) Y) : mat x true ∈ Submodule.span (B F) Y' := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (ht _ hx)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul c _ _ h => exact Submodule.smul_mem _ c h

lemma projectGood (h : pts H ⊆ Submodule.span (B F) {z |
    z ∈ space (rot σ) ∧ cj a (mat (fun i => e (z i)) true) ∈ Loc d σ e}) :
    alg H ≤ Submodule.span (B F) (goodSpan e a d σ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  refine projSpan (goodSpan e a d σ) ?_ (ICv.coord x.val) (h ⟨_,x.property,rfl⟩)
  exact fun _ hz => ⟨fixed_mat hz.1,hz.2⟩

lemma passGood (h : alg H ≤ Submodule.span (B F) (goodSpan e a d σ)) (x : M I (B F))
    (hx : x ∈ alg H) (he : fixM (splitD F I) σ x) : cj a (e.mapMatrix x) ∈ Loc d σ e := by
  classical
  obtain ⟨J,ft,b,u,hb,hc⟩ := ratSpan (Y:=goodSpan e a d σ) (fun _ h => h.1) he (h hx)
  rw [← hc,lin_mp,cj_lin]
  exact locLin _ (fun i => (hb i).2) u

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
omit [TopologicalSpace L] [IsTopologicalRing L] in
lemma matApply (e : B F →+* L) (z : Z I → B F) :
    mat (fun i => e (z i)) true = e.mapMatrix (mat z true) := rfl

def cmpSet (e : B F →+* L) (a : U I L) (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) :=
  {z : Z I → L | cj a (mat z true) ∈ Loc d σ e}

lemma cClosed : IsClosed (cmpSet e a d σ) :=
  isClosed_closure.preimage ((cjCont a).comp (continuous_matrix (fun i j => continuous_apply (true,i,j))))

lemma cStab (b : F) (z : Z I → L) (hz : z ∈ cmpSet e a d σ) (y : Z I → L)
    (hy : y ∈ cmpSet e a d σ) : e (algebraMap F (B F) b) • (z-y) ∈ cmpSet e a d σ := by
  change cj a (e (algebraMap F (B F) b) • (mat z true - mat y true)) ∈ Loc d σ e
  rw [cj_sm,cj_sub]
  exact locSmul (locSub hz hy) b

lemma inSplit {w : Z I → L} (h : w ∈ closure ((fun x i => e (x i)) '' (space (rot σ) : Set (Z I → B F)))) :
    mat w true ∈ Loc (splitD F I) σ e := by
  have hcont : Continuous fun z : Z I → L => mat z true := continuous_matrix fun i j => continuous_apply (true,i,j)
  apply map_mem_closure hcont h
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,fixed_mat hz,rfl⟩
end Necessity
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I (B F))}
  {σ : G F →* Equiv.Perm I} {d : G F → U I (B F)}
set_option maxHeartbeats 2200000 in
theorem necessity [Infinite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) [(vanI (pts H)).IsPrime]
    (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
    (a : U I (E V))
    (h : ∀ z : U I (E V), ICv.good S z → z.val ∈ Loc (splitD F I) σ (coeV V) →
      cj a z.val ∈ Loc d σ (coeV V))
    (x : M I (B F)) (hx : x ∈ alg H) (he : fixM (splitD F I) σ x) :
    cj a ((coeV V).mapMatrix x) ∈ Loc d σ (coeV V) := by
  classical
  letI : Algebra (B F) (E V) := (coeV V).toAlgebra
  obtain ⟨u,hu,_,ht⟩ := uniform v V hv
  obtain ⟨P,hP,hp⟩ := descendedRet p ho hg hs
  refine passGood (coeV V) a (projectGood _ _ ?_) x hx he
  have yy : ICv.coord (1 : U I (B F)) ∈ pts H := ⟨1,H.one_mem,rfl⟩
  refine spans (space (rot σ)) (fixedSpan p ho) _ (idFix σ) yy (idInt (wRing (E V)))
    hP hp u hu ht (cmpSet (coeV V) a d σ) (cClosed _ _) (cStab _ _) ?_
  intro w hw he'
  obtain ⟨z,hz,rfl⟩ := isPoint hg w hw
  exact h z hz (inSplit _ he')

lemma primeI (h : ∀ f g : R (Z I) (B F),
    (∀ x ∈ H, eval (ICv.coord x) (f*g) = 0) → (∀ x ∈ H, eval (ICv.coord x) f = 0) ∨
      (∀ x ∈ H, eval (ICv.coord x) g = 0)) : (vanI (pts H)).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro htop
    have e : (1 : R (Z I) (B F)) ∈ vanI (pts H) := by rw [htop];trivial
    have hn := memI.mp e 1 H.one_mem
    rw [map_one] at hn
    exact one_ne_zero hn
  · intro f g hfg
    simp only [memI,aeval_eq_eval] at hfg ⊢
    exact h f g hfg
section Act
abbrev sep (F : Type) [Field F] (z : M I (B F)) := RadA.sep F z
def tw (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (g : G F) := twist g (σ g) (d g)
lemma muEq (g : G F) (x : M I (B F)) :
    tw d σ g x = (d g).val * tw (splitD F I) σ g x * (d g).inv := by
  simp only [tw,twist_eq,splitD,Units.val_one,show (1 : U I (B F)).inv = 1 from rfl,one_mul,mul_one]

lemma spEq (σ : G F →* Equiv.Perm I) (g : G F) (x : M I (B F)) :
    tw (splitD F I) σ g x =
      Matrix.of (fun i j => g (x ((σ g).symm i) ((σ g).symm j))) := by
  rw [tw,twist_eq]
  change 1 * _ * 1 = _
  rw [one_mul,mul_one]
  rfl

lemma twisted (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hs : stable H σ)
    (hd : ∀ g, d g ∈ H) (g : G F) (x : U I (B F)) (hx : x ∈ H) :
    ∃ y : H, y.val.val = tw d σ g x.val := by
  obtain ⟨y,hy,e⟩ := hs g _ ((hg _).mpr (ICv.go g.toRingEquiv.toRingHom ((hg x).mp hx)))
  have ey : y.val = tw (splitD F I) σ g x.val := by
    rw [spEq]
    ext i j
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [Matrix.of_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact e i j
  refine ⟨⟨d g * y * (d g)⁻¹,H.mul_mem (H.mul_mem (hd g) hy) (H.inv_mem (hd g))⟩,?_⟩
  rw [muEq,←ey]
  rfl

def Multi (H : Subgroup (U I (B F))) (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) :=
  ∀ g h, ∀ x ∈ H, tw d σ (g*h) x.val = tw d σ g (tw d σ h x.val)
def SAct (H : Subgroup (U I (B F))) (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) :=
  ∀ g, ∀ x ∈ H, sep F x.val → sep F (tw d σ g x.val)

lemma splitM (H : Subgroup (U I (B F))) (σ : G F →* Equiv.Perm I) :
    Multi H (splitD F I) σ := by
  intro g h x _
  rw [spEq,spEq,spEq,map_mul]
  rfl

lemma splitS (H : Subgroup (U I (B F))) (σ : G F →* Equiv.Perm I) :
    SAct H (splitD F I) σ := by
  intro g x _ hx i j
  rw [spEq]
  exact (hx _ _).map g.toAlgHom g.injective

lemma multiA (h : Multi H d σ) (g k : G F) (x : M I (B F)) (hx : x ∈ alg H) :
    tw d σ (g*k) x = tw d σ g (tw d σ k x) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a,rfl⟩ := hx; exact h _ _ _ a.property
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul c x _ he =>
    unfold tw at he ⊢
    rw [tw_smul,tw_smul,tw_smul,he,AlgEquiv.mul_apply]

lemma idAct (h : Multi H d σ) (x : M I (B F)) (hx : x ∈ alg H) : tw d σ 1 x = x := by
  have e := multiA h 1 1 x hx
  rw [one_mul] at e
  have eq (y : M I (B F)) : tw d σ 1 y = (d 1).val * y * (d 1).inv := by
    rw [muEq,spEq,map_one]
    rfl
  have can : Function.Injective (tw d σ 1) := by
    intro y z h
    rw [eq,eq] at h
    have u (a : U I (B F)) (b : M I (B F)) : a.inv*(a.val*b*a.inv)*a.val=b := by
      rw [←mul_assoc,←mul_assoc,a.inv_val,one_mul,mul_assoc,a.inv_val,mul_one]
    exact (u (d 1) y).symm.trans ((congrArg (fun b => (d 1).inv*b*(d 1).val) h).trans (u (d 1) z))
  exact (can e).symm

lemma inA (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hs : stable H σ)
    (hd : ∀ g, d g ∈ H) (g : G F) (x : M I (B F)) (hx : x ∈ alg H) :
    tw d σ g x ∈ alg H := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,hb⟩ := twisted hg hs hd g _ a.property
    rw [←hb]; exact gmem b
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add];exact add_mem ha hb
  | smul c x _ he => rw [tw,tw_smul]; exact Submodule.smul_mem _ _ he
lemma cutField (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hl : IsLocallyConstant d) (U : Set (B F))
    (hU : U.Finite) (hs : U ⊆ sc F) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧ U ⊆ L ∧
      ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1 := by
  obtain ⟨M,hM,hm⟩ := (krullTopology_mem_nhds_one_iff F (B F) {g | d g = d 1}).mp
    (hl.eventually_eq 1)
  let T := M ⊓ sc F
  let a : T →ₐ[F] M := IntermediateField.inclusion inf_le_left
  have : FiniteDimensional F T := FiniteDimensional.of_injective a.toLinearMap a.injective
  have : Algebra.IsSeparable F T := (le_separableClosure_iff _ _ _).mp inf_le_right
  obtain ⟨N,hN,hn,hc,hk⟩ := contain p ho U hU hs
  refine ⟨N ⊔ T,IntermediateField.finiteDimensional_sup _ _,IntermediateField.isSeparable_sup _ _ _ _,
    fun z hz => (show N ≤ N ⊔ T from le_sup_left) (hc hz),?_⟩
  intro g hg
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg
  refine ⟨hk ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz =>
    h _ ((show N ≤ N ⊔ T from le_sup_left) hz)),hm ?_⟩
  apply (IntermediateField.mem_fixingSubgroup_iff M g).mpr
  intro x hx
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem (sc F) p x
  apply iterateFrobenius_inj (B F) p n
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow]
  exact h _ ((show T ≤ N ⊔ T from le_sup_right) ⟨pow_mem hx _,hz ▸ z.property⟩)

lemma onFix (h : Multi H d σ) {x : M I (B F)} (hx : x ∈ alg H) {g : G F}
    (hs : σ g = 1) (hd : d g = d 1) (he : ∀ i j, g (x i j) = x i j) :
    tw d σ g x = x := by
  have e : tw d σ g x = tw d σ 1 x := by
    rw [tw,tw,twist_eq,twist_eq,hs,hd,map_one]
    simp only [he]
    rfl
  exact e.trans (idAct h x hx)

lemma orbitEq (h : Multi H d σ) {x : M I (B F)} (hx : x ∈ alg H)
    {L : IntermediateField F (B F)} (hf : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1)
    (hl : ∀ i j, x i j ∈ L) {g k : G F} (e : ∀ z : L, g z.val = k z.val) :
    tw d σ g x = tw d σ k x := by
  have he : k⁻¹*g ∈ L.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro y hy
    rw [AlgEquiv.mul_apply, e ⟨y,hy⟩]
    exact AlgEquiv.symm_apply_apply k _
  have eh := onFix h hx (hf _ he).1 (hf _ he).2 (fun i j =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp he _ (hl i j))
  have et := multiA h k (k⁻¹*g) x hx
  rw [mul_inv_cancel_left,eh] at et
  exact et

def fixedSet (H : Subgroup (U I (B F))) (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) :=
  {x | x ∈ alg H ∧ fixM d σ x}
lemma fieldOfMatrix (x : M I (B F)) (hx : sep F x) :
    ∃ S : Set (B F), S.Finite ∧ S ⊆ sc F ∧ ∀ i j, x i j ∈ S := by
  refine ⟨Set.range (fun a : I × I => x a.1 a.2),Set.finite_range _,?_,
    fun i j => ⟨(i,j),rfl⟩⟩
  rintro _ ⟨a,rfl⟩
  exact mem_separableClosure_iff.mpr (hx _ _)

set_option maxHeartbeats 1350000 in
lemma descent (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) (hl : IsLocallyConstant d) (hd : ∀ g, d g ∈ H) (ha : SAct H d σ)
    (hm : Multi H d σ) (x : U I (B F)) (hx : x ∈ H) (he : sep F x.val) :
    x.val ∈ Submodule.span (B F) (fixedSet H d σ) := by
  classical
  obtain ⟨U,hU,hsu,hxU⟩ := fieldOfMatrix _ he
  obtain ⟨L,hL,hsep,hc,hf⟩ := cutField p ho hl U hU hsu
  let W := L →ₐ[F] B F
  letI : Fintype W := Fintype.ofFinite _
  choose l h using RadA.lifts L
  let y : W → M I (B F) := fun a => tw d σ (l a) x.val
  have hx' : x.val ∈ alg H := gmem (⟨x,hx⟩ : H)
  have eq {g k : G F} := orbitEq (g:=g) (k:=k) hm hx' hf (fun i j => hc (hxU i j))
  have ey : y L.val = x.val := (eq (k:=1) (h L.val)).trans (idAct hm _ hx')
  suffices y L.val ∈ Submodule.span (B F) (fixedSet H d σ) by rwa [ey] at this
  apply orbitIncl _ L y
  intro z
  apply Submodule.subset_span
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (inA hg hs hd _ _ hx'),?_,?_⟩
  · intro i j
    rw [Matrix.sum_apply,←mem_separableClosure_iff]
    apply sum_mem
    intro a _
    rw [Matrix.smul_apply,smul_eq_mul,←h a z]
    exact mul_mem (gSep _ _ (le_separableClosure F (B F) L z.property))
      (mem_separableClosure_iff.mpr (ha _ x hx he i j))
  intro g
  let e := (AlgEquiv.refl : (↥L) ≃ₐ[F] (↥L)).arrowCongr g
  rw [map_sum,← Equiv.sum_comp e (fun a => a z • y a)]
  apply Finset.sum_congr rfl
  intro a _
  have er : y (e a) = tw d σ g (y a) := by
    unfold y
    rw [←multiA hm _ _ _ hx']
    apply eq
    intro t
    rw [AlgEquiv.mul_apply,h,h]
    rfl
  rw [tw_smul,er]
  rfl
def dimA (H : Subgroup (U I (B F))) := Module.finrank (B F) (alg H)
lemma dimBounds [Nonempty I] (H : Subgroup (U I (B F))) :
    0 < dimA H ∧ dimA H ≤ Fintype.card I * Fintype.card I := by
  have hn : Nontrivial (alg H) :=
    ⟨⟨⟨1,gmem (1 : H)⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  refine ⟨Module.finrank_pos,?_⟩
  have h := (alg H).finrank_le
  rw [Module.finrank_matrix,Module.finrank_self,mul_one] at h
  exact h

structure Frame (H : Subgroup (U I (B F))) (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I)
    {J : Type} (b : J → M I (B F)) : Prop where
  ind : LinearIndependent (B F) b
  span : Submodule.span (B F) (Set.range b) = alg H
  fix : ∀ i, fixM d σ (b i)

set_option maxHeartbeats 1800000 in
lemma getFrame (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) (hl : IsLocallyConstant d) (hd : ∀ g, d g ∈ H) (ha : SAct H d σ)
    (hm : Multi H d σ) : ∃ b : Fin (dimA H) → M I (B F), Frame H d σ b := by
  classical
  let A := fixedSet H d σ
  have le : Submodule.span (B F) A ≤ alg H := Submodule.span_le.mpr fun _ h => h.1
  obtain ⟨J,hJ,hsp,hi⟩ := exists_linearIndependent (B F) (Set.range (fun x : H => x.val.val))
  letI := hi.finite
  letI : Fintype J := Fintype.ofFinite _
  let c : J → M I (B F) := Subtype.val
  have hc : Submodule.span (B F) (Set.range c) = alg H := by
    rw [show Set.range c = J from Subtype.range_val];exact hsp
  have hsep : ∀ᶠ n in atTop, ∀ t : J, ∀ i j, iterateFrobenius (B F) p n (c t i j) ∈ sc F :=
    eventually_all.mpr fun t => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      RadA.sepHigh p _
  obtain ⟨n,hn⟩ := hsep.exists
  let v := (iterateFrobenius (B F) p n).mapMatrix ∘ c
  have hlv : Submodule.span (B F) (Set.range v) ≤ Submodule.span (B F) A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := hJ t.property
    have hq := (hg _).mpr (ICv.go (iterateFrobenius (B F) p n) ((hg _).mp x.property))
    have eq : v t = (ICv.mp (iterateFrobenius (B F) p n) x.val).val :=
      congrArg (iterateFrobenius (B F) p n).mapMatrix hx.symm
    change v t ∈ _
    rw [eq]
    apply descent p ho hg hs hl hd ha hm _ hq
    rw [←eq]
    exact fun i j => mem_separableClosure_iff.mp (hn t i j)
  have he : Submodule.span (B F) A = alg H := by
    apply Submodule.eq_of_le_of_finrank_le le
    have he' : LinearIndependent (B F) v := RadA.frob_ind p n c hi
    have hu := Submodule.finrank_mono hlv
    rw [finrank_span_eq_card he',←finrank_span_eq_card (b:=c) hi,hc] at hu
    exact hu
  obtain ⟨K,hK,hk,hb⟩ := exists_linearIndependent (B F) A
  letI := hb.finite
  letI : Fintype K := Fintype.ofFinite _
  let w : K → M I (B F) := Subtype.val
  have hw : Submodule.span (B F) (Set.range w) = alg H := by
    rw [show Set.range w = K from Subtype.range_val,hk,he]
  have eq : Fintype.card K = dimA H := by rw [←finrank_span_eq_card (b:=w) hb,hw];rfl
  let r := (Fintype.equivFinOfCardEq eq).symm
  exact ⟨w ∘ r,hb.comp r r.injective, (by rw [r.surjective.range_comp,hw]),
    fun i => (hK (r i).property).2⟩

variable {J : Type} [Fintype J] {b : J → M I (B F)}
lemma Frame.mem (h : Frame H d σ b) (i : J) : b i ∈ alg H := by
  rw [← h.span];exact Submodule.subset_span (Set.mem_range_self _)

lemma Frame.combine (h : Frame H d σ b) (x : M I (B F)) (hx : x ∈ alg H) :
    ∃ c, lin b c = x := by
  rw [←h.span] at hx
  exact (Submodule.mem_span_range_iff_exists_fun _).mp hx

lemma Frame.fixed (h : Frame H d σ b) (x : M I (B F)) (hx : x ∈ alg H) :
    fixM d σ x ↔ ∃ u : J → F, x = lin b (algebraMap F (B F) ∘ u) := by
  constructor
  · obtain ⟨c,rfl⟩ := h.combine x hx
    intro h'
    choose u hu using ratLin h.ind h.fix h'
    exact ⟨u,by rw [show algebraMap F (B F) ∘ u = c by funext i; exact hu i]⟩
  rintro ⟨u,rfl⟩
  exact fsum h.fix u

lemma Frame.sepTw (h : Frame H d σ b) (g : G F) (x : M I (B F)) (hx : x ∈ alg H)
    (hs : sep F x) : sep F (tw d σ g x) := by
  obtain ⟨c,rfl⟩ := h.combine x hx
  have hc := sepcoeff h.ind (fun i => (h.fix i).1) hs
  intro i j
  rw [←mem_separableClosure_iff,lin,map_sum,Matrix.sum_apply]
  apply sum_mem
  intro t _
  rw [tw,tw_smul,(h.fix t).2 g,Matrix.smul_apply,smul_eq_mul]
  exact mul_mem (gSep _ _ (mem_separableClosure_iff.mpr (hc t)))
    (mem_separableClosure_iff.mpr ((h.fix t).1 i j))
end Act
section Side
variable {J K L : Type} [Field K] [Field L] [Fintype J] [DecidableEq J] {b : J → M I (B F)}
def bi (l b : J → M I K) := ∀ i j, proj (l i) (b j) = if i=j then 1 else 0

lemma Frame.dual (hb : Frame H d σ b) :
    ∃ l : J → M I (B F), bi l b ∧ ∀ y, fixM d σ y → ∀ i, ∃ a : F,
      algebraMap F (B F) a = proj (l i) y := by
  classical
  let A := {y | fixM d σ y}
  have sub : Set.range b ⊆ A := by rintro _ ⟨j,rfl⟩;exact hb.fix _
  obtain ⟨T,hT,hbT,ht,hi⟩ := exists_linearIndepOn_id_extension hb.ind.linearIndepOn_id sub
  let c : T → M I (B F) := Subtype.val
  change LinearIndependent (B F) c at hi
  letI := hi.finite
  letI : Fintype T := Fintype.ofFinite _
  let k : J → T := fun i => ⟨b i,hbT (Set.mem_range_self i)⟩
  have hk : Function.Injective k := fun _ _ h => hb.ind.injective (congrArg Subtype.val h)
  let u := Fintype.linearCombination (B F) c
  have hu : Function.Injective u := linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨r,he⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let l : J → M I (B F) := fun i => Matrix.of fun s t => r (Matrix.single s t 1) (k i)
  have ee (i) (z) : proj (l i) z = r z (k i) := projs r z (k i)
  refine ⟨l,?_,?_⟩
  · intro i j
    have eq : u (Pi.single (k j) 1) = b j := by
      simp only [u,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,zero_smul,one_smul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rfl
    have er : r (b j) = Pi.single (k j) 1 := eq ▸ LinearMap.congr_fun he (Pi.single (k j) 1)
    rw [ee,er,Pi.single_apply];simp [hk.eq_iff]
  intro y hy i
  have ht' := ht (show y ∈ A from hy)
  rw [←show Set.range c = T from Subtype.range_val] at ht'
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ht'
  have hz' : u z = y := hz
  have hr : r y = z := hz' ▸ LinearMap.congr_fun he z
  rw [ee,hr]
  exact ratLin hi (fun j => hT j.property) (by rw [show lin c z = y from hz];exact hy) (k i)

lemma bi.map {l b : J → M I K} (h : bi l b) (e : K →+* L) :
    bi (e.mapMatrix ∘ l) (e.mapMatrix ∘ b) := by
  intro i j
  rw [Function.comp_apply,Function.comp_apply,←proj_mp,h i j,apply_ite e,map_one,map_zero]

lemma bi.read {l b : J → M I K} (h : bi l b) (u : J → K) (i : J) :
    proj (l i) (lin b u) = u i := by
  change RadA.pl _ (lin b u) = _
  simp only [lin,map_sum,map_smul,RadA.pl_eq,h i,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma bi.ind {l b : J → M I K} (h : bi l b) : LinearIndependent K b := by
  apply Fintype.linearIndependent_iffₛ.mpr
  intro c v e i
  rw [←h.read c i,←h.read v i,show lin b c = lin b v from e]

lemma Frame.reconstruct (hb : Frame H d σ b) {l} (h : bi l b) (x : H) :
    lin b (fun i => proj (l i) x.val.val) = x.val.val := by
  obtain ⟨c,hc⟩ := hb.combine _ (gmem x)
  rw [←hc,show (fun i => proj (l i) (lin b c)) = c by funext i;exact h.read c i]
lemma pointK {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] [IsAlgClosed K]
    [Algebra.FiniteType K A] : Nonempty (A →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let t : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
  exact ⟨t.comp (Ideal.Quotient.mkₐ K m)⟩

lemma pointEv {A : Type} [CommRing A] [Algebra K A] [Algebra K L]
    (e : A →ₐ[K] L) (a : ICv.G I A) (f : R (Z I) K) :
    e (aeval (ICv.coord a) f) = aeval (ICv.coord (ICv.mp e.toRingHom a)) f := by
  rw [←AlgHom.comp_apply,MvPolynomial.comp_aeval]
  congr 2
  funext ⟨b,i,j⟩
  cases b <;> rfl

set_option maxHeartbeats 1200000 in
lemma vanE [Algebra (B F) L] (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (x : U I L) (hx : ICv.good S x) (f : R (Z I) (B F)) (hf : f ∈ vanI (pts H)) :
    aeval (ICv.coord x) f = 0 := by
  classical
  by_contra he
  let t := aeval (ICv.coord x) f
  let D := insert t⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin (B F) D
  have : Algebra.FiniteType (B F) A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let i := A.val.toRingHom
  obtain ⟨a,ha⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_range_self z)))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : ICv.good S a := fun p hp => inj (by rw [ICv.evmap,show ICv.mp i a = x from ha,hx p hp,map_zero])
  obtain ⟨φ⟩ := pointK (K:=B F) (A:=A)
  have h₀ : φ (aeval (ICv.coord a) f) = 0 := by
    rw [pointEv]
    exact memI.mp hf _ ((hg _).mpr (ICv.go _ aa))
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have m : aeval (ICv.coord a) f * u = 1 := by
    apply inj
    rw [map_mul,map_one]
    change A.val (aeval (ICv.coord a) f) * t⁻¹ = 1
    rw [pointEv,ha]
    exact mul_inv_cancel₀ he
  have e := congrArg φ m
  rw [map_mul,h₀,zero_mul,map_one] at e
  exact zero_ne_one e

def recon (b l : J → M I K) (i j : I) : R (Z I) K :=
  (∑ t, (∑ u, ∑ v, X (true,u,v) * C (l t u v)) * C (b t i j)) - X (true,i,j)

lemma evalRecon [Algebra K L] (b l : J → M I K) (i j : I) (x : U I L) :
    aeval (ICv.coord x) (recon b l i j) =
    lin ((algebraMap K L).mapMatrix ∘ b)
      (fun t => proj ((algebraMap K L).mapMatrix (l t)) x.val) i j - x.val i j := by
  simp only [recon,map_sub,map_sum,map_mul,aeval_C,aeval_X,lin,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,proj]
  rfl

lemma Frame.over (hb : Frame H d σ b) {l} (h : bi l b)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (e : B F →+* L) (x : U I L) (hx : ICv.good S x) :
    ∃! u, x.val = lin (e.mapMatrix ∘ b) u := by
  letI := e.toAlgebra
  refine ⟨fun t => proj (e.mapMatrix (l t)) x.val,?_,?_⟩
  · dsimp only
    symm
    ext i j
    have hf : recon b l i j ∈ vanI (pts H) := by
      apply memI.mpr
      intro y hy
      rw [evalRecon]
      change lin b (fun t => proj (l t) y.val) i j - y.val i j = 0
      rw [hb.reconstruct h ⟨y,hy⟩,sub_self]
    have hz := vanE hg x hx _ hf
    rw [evalRecon,sub_eq_zero] at hz
    exact hz
  · intro u hu
    funext i
    rw [hu]
    exact ((h.map e).read u i).symm
variable [TopologicalSpace L] [T2Space L] [IsTopologicalRing L] [IsTopologicalDivisionRing L]
def ground (e : B F →+* L) := (e.comp (algebraMap F (B F))).fieldRange.topologicalClosure

lemma Frame.localLin (hb : Frame H d σ b) (e : B F →+* L) (u : J → L) :
    lin (e.mapMatrix ∘ b) u ∈ Loc d σ e ↔ ∀ i, u i ∈ ground e := by
  classical
  obtain ⟨l,h,he⟩ := hb.dual
  constructor
  · intro hx i
    rw [←(h.map e).read u i]
    change _ ∈ closure (Set.range (e.comp (algebraMap F (B F))))
    apply map_mem_closure (pc _) hx
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := he _ hx i
    exact ⟨a,by rw [RingHom.comp_apply,ha,proj_mp];rfl⟩
  intro hu
  let S : Set L := Set.range (e.comp (algebraMap F (B F)))
  have hs : u ∈ closure (Set.univ.pi (fun _ : J => S)) := by
    rw [closure_pi_set];exact fun i _ => hu i
  have hc : Continuous (lin (e.mapMatrix ∘ b)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  apply map_mem_closure hc hs
  intro v hv
  choose c hc using fun i => hv i (Set.mem_univ _)
  refine ⟨_,fsum hb.fix c,?_⟩
  rw [lin_mp]
  exact congrArg _ (show v = e ∘ algebraMap F (B F) ∘ c by funext i;exact (hc i).symm)

lemma Frame.intLin (hb : Frame H d σ b)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val) :
    ∀ᶠ v in cofinite, ∀ u : J → E (V v), reg (O (V v)) (lin ((coeV (V v)).mapMatrix ∘ b) u) ↔
      ∀ i, u i ∈ O (V v) := by
  obtain ⟨l,h,_⟩ := hb.dual
  have hb' := eventually_all.mpr (fun i : J => eReg k V hv (b i))
  have hl := eventually_all.mpr (fun i : J => eReg k V hv (l i))
  filter_upwards [hb',hl] with v hb' hl
  intro u
  constructor
  · intro hr i
    rw [←(h.map (coeV (V v))).read u i]
    exact rproj (hl _) hr
  intro hu j k
  rw [lin,Matrix.sum_apply]
  exact sum_mem fun t _ => mul_mem (hu t) (hb' t j k)

omit [TopologicalSpace L] [T2Space L] [IsTopologicalRing L] [IsTopologicalDivisionRing L] in
lemma Frame.li (hb : Frame H d σ b) (e : B F →+* L) :
    LinearIndependent L (e.mapMatrix ∘ b) := by
  obtain ⟨_,h,_⟩ := hb.dual
  exact (h.map _).ind

omit [TopologicalSpace L] [T2Space L] [IsTopologicalRing L] [IsTopologicalDivisionRing L] in
lemma Frame.unique (hb : Frame H d σ b) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (e : B F →+* L) (x : U I L) (hx : ICv.good S x) :
    ∃! u, x.val = lin (e.mapMatrix ∘ b) u := by
  obtain ⟨_,h,_⟩ := hb.dual
  exact hb.over h hg e x hx
end Side
section Change
variable {J K L : Type} [Field K] [Field L] [Fintype J] [DecidableEq J]

lemma changeLin (q : M J K) (b c : J → M I K) (a : U I K)
    (he : ∀ i, cj a (b i) = lin c (fun j => q j i)) (u : J → K) :
    cj a (lin b u) = lin c (q.mulVec u) := by
  rw [cj_lin]
  simp only [lin,Function.comp_apply,he,Matrix.mulVec,dotProduct,Finset.smul_sum,Finset.sum_smul,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma cjInj (a : U I K) : Function.Injective (cj a) := by
  intro x y e
  have h (z : M I K) : a.val * cj a z * a.inv = z := by
    rw [cj,←mul_assoc,←mul_assoc,a.val_inv,one_mul,mul_assoc,a.val_inv,mul_one]
  exact (h x).symm.trans ((congrArg (fun t => a.val*t*a.inv) e).trans (h y))

lemma unitChange (q : M J K) (b c : J → M I K) (a : U I K)
    (he : ∀ i, cj a (b i) = lin c (fun j => q j i)) (hi : LinearIndependent K b) :
    IsUnit q := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v e
  have eq : lin b u = lin b v := (cjInj a) (by rw [changeLin q b c a he,changeLin q b c a he,e])
  exact funext (Fintype.linearIndependent_iffₛ.mp hi _ _ eq)

lemma subMul (A : Subfield K) {q : M J K} (hq : ∀ i j, q i j ∈ A)
    {u : J → K} (hu : ∀ i, u i ∈ A) (i : J) : q.mulVec u i ∈ A :=
  sum_mem fun j _ => mul_mem (hq i j) (hu j)
lemma subInv (A : Subfield K) (q : U J K) (hq : ∀ i j, q.val i j ∈ A) :
    ∀ i j, q.inv i j ∈ A := by
  let z : M J A := Matrix.of fun i j => ⟨q.val i j,hq i j⟩
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp q.isUnit).ne_zero
  have hh : q.inv = A.subtype.mapMatrix z⁻¹ :=
    (Matrix.inv_eq_right_inv q.val_inv).symm.trans (minv A.subtype z hd).2
  rw [hh]
  exact fun i j => (z⁻¹ i j).property

lemma bothWays (A : Subfield K) (q : U J K) (hq : ∀ i j, q.val i j ∈ A) (u : J → K) :
    (∀ i, q.val.mulVec u i ∈ A) ↔ ∀ i, u i ∈ A := by
  refine ⟨fun h => ?_,fun h => subMul A hq h⟩
  have e := subMul A (subInv A q hq) h
  rwa [Matrix.mulVec_mulVec,q.inv_val,Matrix.one_mulVec] at e

variable {b c : J → M I (B F)}

lemma Frame.transform (hb : Frame H (splitD F I) σ b) (hc : Frame H d σ c)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (e : B F →+* L) (a : U I L) (ha : ICv.good S a) :
    ∃ q : U J L, ∀ i, cj a (e.mapMatrix (b i)) =
      lin (e.mapMatrix ∘ c) (fun j => q.val j i) := by
  classical
  let C := e.mapMatrix ∘ c
  let Z := Submodule.span L (Set.range C)
  letI := e.toAlgebra
  obtain ⟨D,hd⟩ := ICv.groupE e S H hg
  have hx (x : M I (B F)) (h : x ∈ alg H) : cj a (e.mapMatrix x) ∈ Z := by
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,rfl⟩ := h
      have h₀ := (hd _).mpr ha
      have hh := (hd _).mpr (ICv.go e ((hg _).mp x.property))
      obtain ⟨u,hu,_⟩ := hc.unique hg e _ ((hd _).mp (D.mul_mem (D.mul_mem (D.inv_mem h₀) hh) h₀))
      exact (Submodule.mem_span_range_iff_exists_fun L).mpr ⟨u,hu.symm⟩
    | zero => rw [map_zero,cj,mul_zero,zero_mul];exact Z.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add,cj,mul_add,add_mul]
      exact Z.add_mem hx hy
    | smul t x _ hx => rw [mapScale,cj_sm];exact Z.smul_mem _ hx
  choose r hr using fun i => (Submodule.mem_span_range_iff_exists_fun L (v:=C)).mp (hx _ (hb.mem i))
  let q : M J L := Matrix.of fun i j => r j i
  have he (i : J) : cj a ((e.mapMatrix ∘ b) i) = lin C (fun j => q j i) := (hr i).symm
  obtain ⟨Q,hQ⟩ := unitChange q _ C a he (hb.li e)
  exact ⟨Q,by rw [show Q.val = q from hQ];exact he⟩
def qs {L : Type} [Field L] [TopologicalSpace L] (S : Set (MvPolynomial (Z I) ℤ))
    (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (e : B F →+* L) (a : U I L) :=
  ICv.good S a ∧ ∀ x : U I L, ICv.good S x →
    (cj a x.val ∈ Loc d σ e ↔ x.val ∈ Loc (splitD F I) σ e)

set_option maxHeartbeats 1600000 in
lemma Frame.change [Infinite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) [(vanI (pts H)).IsPrime]
    (hb : Frame H (splitD F I) σ b) (hc : Frame H d σ c)
    (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
    (a : U I (E V)) (ha : ICv.good S a) :
    ∃! q : U J (E V),
      (∀ i, cj a ((coeV V).mapMatrix (b i)) =
        lin ((coeV V).mapMatrix ∘ c) (fun j => q.val j i)) ∧
      (qs S d σ (coeV V) a ↔ ∀ i j, q.val i j ∈ ground (coeV V)) ∧
      ∀ u, cj a (lin ((coeV V).mapMatrix ∘ b) u) ∈ Loc d σ (coeV V) ↔
        ∀ i, q.val.mulVec u i ∈ ground (coeV V) := by
  classical
  let e := coeV V
  obtain ⟨q,hq⟩ := hb.transform hc hg e a ha
  have eq (u : J → E V) : cj a (lin (e.mapMatrix ∘ b) u) ∈ Loc d σ e ↔
      ∀ i, q.val.mulVec u i ∈ ground e := by
    rw [changeLin q.val (e.mapMatrix ∘ b) _ a hq,hc.localLin]
  refine ⟨q,⟨hq,⟨?_,?_⟩,eq⟩,?_⟩
  · intro h i j
    have h' := necessity p ho hg hs v V hv a (fun z hz => (h.2 z hz).mpr) _ (hb.mem j) (hb.fix j)
    rw [hq j] at h'
    exact (hc.localLin e _).mp h' i
  · intro h
    refine ⟨ha,fun x hx => ?_⟩
    obtain ⟨u,hu,_⟩ := hb.unique hg e x hx
    rw [hu,eq,hb.localLin,bothWays _ q h]
  · intro y h
    apply Units.ext
    ext i j
    have he : lin (e.mapMatrix ∘ c) (fun k => y.val k j) =
        lin (e.mapMatrix ∘ c) (fun k => q.val k j) := (h.1 j).symm.trans (hq j)
    exact Fintype.linearIndependent_iffₛ.mp (hc.li e) _ _ he i
end Change
section Final
variable {J : Type} [Fintype J] {b c : J → M I (B F)}

lemma finiteEntries {A : Type} [Finite A] (b : A → M I (B F)) (h : ∀ i, sep F (b i)) :
    ∃ S : Set (B F), S.Finite ∧ S ⊆ sc F ∧ ∀ i j k, b i j k ∈ S := by
  refine ⟨Set.range (fun z : A × I × I => b z.1 z.2.1 z.2.2),Set.finite_range _,?_,
    fun i j k => ⟨(i,j,k),rfl⟩⟩
  rintro _ ⟨a,rfl⟩
  exact mem_separableClosure_iff.mpr (h _ _ _)

lemma cent (hm : Multi H d σ) (x : M I (B F)) (hx : x ∈ alg H) :
    (d 1).val*x = x*(d 1).val := by
  have e := idAct hm _ hx
  rw [muEq,spEq,map_one] at e
  change (d 1).val * x * (d 1).inv = x at e
  have he := congrArg (fun m => m * (d 1).val) e
  simpa only [mul_assoc,Units.inv_val,mul_one] using he

lemma finiteTw (hl : IsLocallyConstant d) (hb : Frame H (splitD F I) σ b) (hc : Frame H d σ c) :
    ∃ S : Set (B F), S.Finite ∧ S ⊆ sc F ∧ ∀ g i j k, tw d σ g (b i) j k ∈ S := by
  classical
  let T := Set.range d
  have : CompactSpace (G F) := PL.aut_compact F (B F)
  letI := hl.range_finite.to_subtype
  choose u hu using fun z : T => z.property
  let y := fun t : T × J => tw d σ (u t.1) (b t.2)
  have hy (t : T × J) : sep F (y t) := hc.sepTw _ _ (hb.mem t.2) (hb.fix t.2).1
  obtain ⟨S,hs,he,hm⟩ := finiteEntries y hy
  refine ⟨S,hs,he,?_⟩
  intro g i j k
  let z : T := ⟨d g,Set.mem_range_self g⟩
  have eq (a : G F) : tw d σ a (b i) = (d a).val * b i * (d a).inv := by
    rw [muEq,show tw (splitD F I) σ a (b i) = b i from (hb.fix i).2 _]
  have e : y (z,i) = tw d σ g (b i) := by
    change tw d σ (u z) (b i) = _
    rw [eq,eq g,hu z]
  rw [←e]
  exact hm _ _ _

set_option maxHeartbeats 1100000 in
lemma fieldAll (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) (hl : IsLocallyConstant d)
    (hm : Multi H d σ) (hb : Frame H (splitD F I) σ b) (hc : Frame H d σ c) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧ IsGalois F L ∧
      (∀ i j k, b i j k ∈ L) ∧ (∀ i j k, c i j k ∈ L) ∧
      (∀ g : G F, (∀ y ∈ L, g y = y) → σ g = 1 ∧
        ∀ x ∈ alg H, (d g).val * x = x * (d g).val) ∧
      (∀ g i j k, tw d σ g (b i) j k ∈ L) := by
  obtain ⟨X,hX,sX,fX⟩ := finiteEntries b fun i => (hb.fix i).1
  obtain ⟨Y,hY,sY,fY⟩ := finiteEntries c fun i => (hc.fix i).1
  obtain ⟨Z,hZ,sZ,fZ⟩ := finiteTw hl hb hc
  obtain ⟨N,hN,hn,hu,he⟩ := cutField p ho hl (X ∪ Y ∪ Z)
    ((hX.union hY).union hZ) (Set.union_subset (Set.union_subset sX sY) sZ)
  let L := IntermediateField.normalClosure F (↥N) (B F)
  have le : N ≤ L := IntermediateField.le_normalClosure N
  have e : X ∪ Y ∪ Z ⊆ L := fun x hx => le (hu hx)
  have hgal : IsGalois F L := ⟨⟩
  refine ⟨L,inferInstance,hgal,fun i j k => e (Or.inl (Or.inl (fX i j k))),
    fun i j k => e (Or.inl (Or.inr (fY i j k))),?_,fun g i j k => e (Or.inr (fZ g i j k))⟩
  intro g h
  obtain ⟨hσ,hd⟩ := he g ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy => h _ (le hy))
  rw [hd]
  exact ⟨hσ,cent hm⟩
lemma finiteReg (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (d : G F → U I (B F)) (hl : IsLocallyConstant d) :
    ∀ᶠ v in cofinite, ∀ g : G F, ∀ i j, coeV (V v) ((d g).val i j) ∈ O (V v) ∧
        coeV (V v) ((d g).inv i j) ∈ O (V v) := by
  have : CompactSpace (G F) := PL.aut_compact F (B F)
  letI := hl.range_finite.to_subtype
  have h₁ := eventually_all.mpr fun z : Set.range d => eReg k V hv z.val.val
  have h₂ := eventually_all.mpr fun z : Set.range d => eReg k V hv z.val.inv
  filter_upwards [h₁,h₂] with v hp hq
  exact fun g i j => ⟨hp ⟨_,Set.mem_range_self g⟩ i j,hq ⟨_,Set.mem_range_self g⟩ i j⟩

lemma finInertia (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (L : IntermediateField F (B F)) [FiniteDimensional F L] (σ : G F →* Equiv.Perm I)
    (he : ∀ g : G F, (∀ y ∈ L, g y = y) → σ g = 1) :
    ∀ᶠ v in cofinite, ∀ g ∈ (V v).inertiaSubgroup F,
        σ g.val = 1 ∧ ∀ y ∈ L, g.val y = y := by
  have h := (Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions k F).2.2.2 V hv
    L.fixingSubgroup L.fixingSubgroup_isOpen
  filter_upwards [eventually_cofinite.mpr h] with v h'
  intro g hg
  have eg := (IntermediateField.mem_fixingSubgroup_iff L g.val).mp
    (h' (Subgroup.mem_map_of_mem _ hg))
  exact ⟨he _ eg,eg⟩
end Final

end
end EnvB
open EnvB

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases : (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime]
      (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ))
      (G:Subgroup (M B)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let van := fun f : MvPolynomial Z B =>
      ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
    let A := Submodule.span B (Set.range fun x : G => x.val.val)
    let d₀ := fun _ : Γ => (1 : G)
    let emb := fun (v : P) (b : M B) => Matrix.of fun i j => inc v (b i j)
    let base := fun v : P => closure (Set.range fun x : F => inc v (algebraMap F B x))
    let qs := fun v (a : (M (E v))ˣ) => eqs a ∧ ∀ x : (M (E v))ˣ, eqs x →
      (a.inv*x.val*a.val ∈ loc d v ↔ x.val ∈ loc d₀ v)
    0 < n → (∀ g, g ∈ G ↔ eqs g) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    IsLocallyConstant d →
    (∀ g x, x ∈ G → sep x.val → sep (tw (d g) g x.val)) →
    (∀ g h, ∀ x ∈ G, tw (d (g*h)) (g*h) x.val = tw (d g) g (tw (d h) h x.val)) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    (∀ g x, x ∈ A → tw (d g) g x ∈ A ∧ (sep x → sep (tw (d g) g x))) ∧
    (∀ g h x, x ∈ A → tw (d (g*h)) (g*h) x = tw (d g) g (tw (d h) h x)) ∧
    ∃ (m : ℕ) (L : IntermediateField F B) (b c : Fin m → M B),
      let atV := fun (v : P) (z : Fin m → M B) => fun i => emb v (z i)
      let comb := fun (v : P) (z : Fin m → M B) (u : Fin m → E v) =>
        ∑ i, u i • atV v z i
      let side := fun (e : Γ → G) (z : Fin m → M B) =>
        LinearIndependent B z ∧ Submodule.span B (Set.range z) = A ∧
        (∀ i, desc e (z i) ∧ ∀ j k, z i j k ∈ L) ∧
        (∀ x ∈ A, desc e x ↔ ∃ u : (Fin m → F), x = ∑ i, algebraMap F B (u i) • z i) ∧
        (∀ v : P, LinearIndependent (E v) (atV v z) ∧
          (∀ u, comb v z u ∈ loc e v ↔ ∀ i, u i ∈ base v) ∧
          (∀ x : (M (E v))ˣ, eqs x → ∃! u, x.val = comb v z u)) ∧
        (∀ᶠ v in Filter.cofinite, ∀ u : (Fin m → E v),
          (∀ j k, comb v z u j k ∈ O v) ↔ ∀ i, u i ∈ O v)
      0 < m ∧ m ≤ n*n ∧ FiniteDimensional F L ∧ IsGalois F L ∧
      side d₀ b ∧ side d c ∧
      (∀ g : Γ, (∀ y ∈ L, g y = y) →
        σ g = 1 ∧ ∀ x ∈ A, (d g).val.val * x = x * (d g).val.val) ∧
      (∀ g : Γ, ∀ i j k, tw (d g) g (b i) j k ∈ L) ∧
      (∀ᶠ v in Filter.cofinite, (∀ g ∈ (V v).inertiaSubgroup F,
        σ g.val = 1 ∧ ∀ y ∈ L, g.val y = y) ∧
        (∀ g : Γ, ∀ i j, inc v ((d g).val.val i j) ∈ O v ∧
          inc v ((d g).val.inv i j) ∈ O v)) ∧
      ∀ (v : P) (a : (M (E v))ˣ), eqs a →
        ∃! Q : (Matrix (Fin m) (Fin m) (E v))ˣ,
          (∀ i, a.inv * atV v b i * a.val = comb v c (fun j => Q.val j i)) ∧
          (qs v a ↔ ∀ i j, Q.val i j ∈ base v) ∧
          (∀ u, a.inv * comb v b u * a.val ∈ loc d v ↔
            ∀ i, Q.val.mulVec u i ∈ base v)) := by
  classical
  intro p n hp F _ _ _ I M Z coord B Γ P S G d V σ E O inc tw sep desc loc eqs van A d₀ emb base qs
    hn hg hprime ho hs hl hsep hact hv
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  change Place F → ValuationSubring (TMA.B F) at V
  let ρ : (Γ → G) → Γ → TMA.U I B := fun e g => (e g).val
  have eq (e : Γ → G) (g : Γ) (x : M B) : tw (e g) g x = EnvB.tw (ρ e) σ g x := by
    rw [EnvB.tw,TMA.twist_eq,←map_inv]
  have locDesc (e : Γ → G) (x : M B) : desc e x ↔ TMA.fixM (ρ e) σ x := by
    apply and_congr_right
    intro _
    apply forall_congr'
    intro g
    rw [eq]
    rfl
  have locEq (e : Γ → G) (v : P) : loc e v = Loc (ρ e) σ (coeV (V v)) := by
    apply congrArg closure
    ext a
    apply exists_congr
    intro y
    rw [locDesc]
    exact and_congr_right fun _ => Matrix.ext_iff
  have hg' : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have hs' : stable G σ := hs
  haveI : (vanI (pts G)).IsPrime := primeI hprime
  have hd : ∀ g, ρ d g ∈ G := fun g => (d g).property
  have hl' : IsLocallyConstant (ρ d) := hl.comp Subtype.val
  have hm : Multi G (ρ d) σ := by
    intro g h x hx
    rw [←eq,←eq,←eq]
    exact hact g h x hx
  have ha : SAct G (ρ d) σ := by
    intro g x hx h
    rw [←eq]
    exact hsep g x hx h
  obtain ⟨b,hb⟩ := getFrame p ho hg' hs' (d:=splitD F I) (IsLocallyConstant.const _)
    (fun _ => G.one_mem) (splitS G σ) (splitM G σ)
  obtain ⟨c,hc⟩ := getFrame p ho hg' hs' hl' hd ha hm
  obtain ⟨L,hL,hgal,hbL,hcL,hf,ht⟩ := fieldAll p ho hl' hm hb hc
  have hen := dimBounds G
  have hle : dimA G ≤ n*n := by simpa only [I,Fintype.card_fin] using hen.2
  refine ⟨?_,?_,dimA G,L,b,c,?_⟩
  · intro g x hx
    rw [eq]
    exact ⟨inA hg' hs' hd g x hx, hc.sepTw g x hx⟩
  · intro g h x hx
    rw [eq,eq,eq]
    exact multiA hm g h x hx
  intro atV comb side
  have sd (e : Γ → G) (z : Fin (dimA G) → M B) (h : Frame G (ρ e) σ z)
      (hz : ∀ i j k, z i j k ∈ L) : side e z := by
    refine ⟨h.ind,h.span,fun i => ⟨(locDesc _ _).mpr (h.fix i),hz i⟩,?_,?_,
      h.intLin (ZMod p) V hv⟩
    · intro x hx
      rw [locDesc]
      exact h.fixed x hx
    · intro v
      refine ⟨h.li (coeV (V v)),?_,fun x hx => h.unique hg' (coeV (V v)) x hx⟩
      intro u
      rw [locEq]
      exact h.localLin (coeV (V v)) u
  refine ⟨hen.1,hle,hL,hgal,sd d₀ b hb hbL,sd d c hc hcL,hf,?_,?_,?_⟩
  · intro g i j k
    rw [eq]
    exact ht g i j k
  · exact (finInertia (ZMod p) V hv L σ (fun g h => (hf g h).1)).and
      (finiteReg (ZMod p) V hv _ hl')
  intro v a ha
  have qeq : qs v a ↔ EnvB.qs S (ρ d) σ (coeV (V v)) a := by
    apply and_congr_right
    intro _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    rw [locEq,locEq]
    rfl
  simp only [qeq,locEq]
  exact Frame.change p ho hg' hs' hb hc v (V v) (hv v) a ha
