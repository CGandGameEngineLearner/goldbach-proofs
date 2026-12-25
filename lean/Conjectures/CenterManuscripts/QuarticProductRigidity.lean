import Mathlib
import Conjectures.CenterManuscripts.QuarticAdditiveRigidity
import Conjectures.CenterManuscripts.QuarticConstantUnits

/-! Mixing the points of a hypothetical product induces a retract at any
chosen point. We study this on a Laurent chart over the generic point. -/

noncomputable section
namespace Mix
open scoped TensorProduct

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C] [CommRing D] [Algebra K D]
    (e : A ≃ₐ[K] TensorProduct K B C)

def left : B →ₐ[K] A := e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
def right : C →ₐ[K] A := e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
def turn : A ≃ₐ[K] TensorProduct K C B := e.trans (Algebra.TensorProduct.comm K B C)

lemma determine (f g : A →ₐ[K] D) (h : ∀ b, f (left e b) = g (left e b))
    (k : ∀ c, f (right e c) = g (right e c)) : f=g := by
  have t : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext h
    · exact AlgHom.ext k
  exact AlgHom.ext (fun x => by simpa using DFunLike.congr_fun t (e x))

def merge (p q : A →ₐ[K] D) : A →ₐ[K] D :=
  (Algebra.TensorProduct.lift (p.comp (left e)) (q.comp (right e)) (fun _ _ => Commute.all _ _)).comp
    e.toAlgHom

lemma ml (p q : A →ₐ[K] D) (b : B) : merge e p q (left e b)=p (left e b) := by
  simp [merge,left,Algebra.TensorProduct.lift_tmul]

lemma mr (p q : A →ₐ[K] D) (c : C) : merge e p q (right e c)=q (right e c) := by
  simp [merge,right,Algebra.TensorProduct.lift_tmul]

def sectionAt (h : A →ₐ[K] K) : A →ₐ[K] A :=
  merge e (AlgHom.id K A) ((Algebra.ofId K A).comp h)

lemma left_turn (c : C) : left (turn e) c = right e c := by simp [left,turn,right]
lemma right_turn (b : B) : right (turn e) b = left e b := by simp [left,turn,right]

lemma section_left (h : A →ₐ[K] K) (b : B) :
    sectionAt e h (left e b)=left e b := ml _ _ _ _

lemma section_right (h : A →ₐ[K] K) (c : C) :
    sectionAt e h (right e c)=algebraMap K A (h (right e c)) := mr _ _ _ _

lemma sections (h : A →ₐ[K] K) (a : A) :
    sectionAt e h (sectionAt (turn e) h a)=algebraMap K A (h a) := by
  suffices t : (sectionAt e h).comp (sectionAt (turn e) h) = (Algebra.ofId K A).comp h from
    DFunLike.congr_fun t a
  apply determine e
  · intro b
    change sectionAt e h (sectionAt (turn e) h (left e b)) = algebraMap K A (h (left e b))
    rw [← right_turn,section_right,AlgHom.commutes]
  · intro c
    change sectionAt e h (sectionAt (turn e) h (right e c)) = algebraMap K A (h (right e c))
    rw [← left_turn,section_left,left_turn,section_right]

lemma anchor (h : A →ₐ[K] K) (a : A) : h (sectionAt e h a)=h a := by
  suffices t : h.comp (sectionAt e h) = h from DFunLike.congr_fun t a
  apply determine e
  · intro b;rw [AlgHom.comp_apply,section_left]
  · intro c;rw [AlgHom.comp_apply,section_right,h.commutes];rfl

lemma trivial_left (h : A →ₐ[K] K) (a : ∀ x, sectionAt e h x = algebraMap K A (h x)) :
    Function.Surjective (algebraMap K B) := by
  have ci : Function.Injective (algebraMap K C) := by
    intro u v eq
    have t := congrArg (h.comp (right e)) eq
    rw [AlgHom.commutes,AlgHom.commutes] at t
    exact t
  have li : Function.Injective (left e) :=
    e.symm.injective.comp (Algebra.TensorProduct.includeLeft_injective (R:=K) (S:=K) (A:=B) (B:=C) ci)
  intro b
  have t := a (left e b)
  rw [section_left] at t
  exact ⟨h (left e b),li (by rw [AlgHom.commutes];exact t.symm)⟩

end Mix


namespace LaurentMix
open Polynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F] {u : F}

lemma powers (hu : Transcendental K u) {d : ℤ} (h : IsAlgebraic K (u^d)) : d=0 := by
  cases d with
  | ofNat n =>
    by_cases he : n=0
    · simp [he]
    exact (hu (IsAlgebraic.of_pow (Nat.pos_of_ne_zero he) (by simpa using h))).elim
  | negSucc n =>
    exact (hu (IsAlgebraic.of_pow (Nat.succ_pos n) (by simpa using h.inv))).elim

lemma sixteen (K : Type) [Field K] [CharZero K] {d : ℤ} (h : (16:K)^d=1) : d=0 := by
  have aux (n : ℕ) (z : (16:K)^n = 1) : n=0 := by
    have v : (16:ℕ)^n=1 := by exact_mod_cast z
    exact Nat.pow_right_injective (by decide : 2 ≤ 16) (v.trans (pow_zero _).symm)
  cases d with
  | ofNat n => simp [aux n (by simpa using h)]
  | negSucc n => exact (Nat.succ_ne_zero n (aux _ (by simpa using h))).elim

lemma collision [CharZero K] (hu : Transcendental K u)
    (v : K) (nv : v ≠ 0) (a y : F) (d : ℤ) (base : a*u^d=u)
    (e : y*(a*(algebraMap K F v)^d) = (a*(algebraMap K F v)^d-2)^4)
    (g : y*(a*(algebraMap K F (16*v))^d) = (a*(algebraMap K F (16*v))^d-2)^4) :
    (d=0 ∧ a=u) ∨ (d=1 ∧ a=1) := by
  by_cases z : d=0
  · exact Or.inl ⟨z,by simpa [z] using base⟩
  let b := (16:K)^d
  have bn : b ≠ 1 := fun h => z (sixteen K h)
  let w := a*(algebraMap K F v)^d
  let P : Polynomial K := C b*(X-2)^4-(C b*X-2)^4
  have np : P ≠ 0 := by
    intro p
    have h := congrArg (eval 0) p
    norm_num [P,eval_ofNat] at h
    apply bn
    linear_combination h/16
  have rel : a*(algebraMap K F (16*v))^d = algebraMap K F b*w := by
    unfold b w
    rw [map_mul,mul_zpow,map_zpow₀];ring
  rw [rel] at g
  have al : IsAlgebraic K w := by
    refine ⟨P,np,?_⟩
    change aeval w P = 0
    simp only [P,map_sub,map_mul,map_pow,map_ofNat,aeval_C,aeval_X]
    change y*w=(w-2)^4 at e
    rw [← e,← g]
    ring
  have au : IsAlgebraic K a := by
    have j := al.mul (isAlgebraic_algebraMap (A:=F) (v^d) (R:=K)).inv
    unfold w at j
    rwa [map_zpow₀,mul_inv_cancel_right₀ (zpow_ne_zero _ (fun e =>
      nv ((algebraMap K F).injective (e.trans (map_zero _).symm))))] at j
  have du : 1-d=0 := powers hu (by
    rw [zpow_sub₀ hu.ne_zero,zpow_one,← (eq_div_iff (zpow_ne_zero d hu.ne_zero)).mpr base]
    exact au)
  have m : d=1 := by omega
  rw [m,zpow_one] at base
  exact Or.inr ⟨m,mul_right_cancel₀ hu.ne_zero (base.trans (one_mul _).symm)⟩

end LaurentMix


namespace LaurentMix
open MvPolynomial
variable {K F I : Type} [Field K] [Field F] [Algebra K F]

/-- The Laurent chart is universal also for non-field targets. -/
lemma chart_lift {D : Type} [CommRing D] [Algebra K D]
    (inc : MvPolynomial (Option I) K →+* F) (inj : Function.Injective inc)
    (cc : ∀ k, inc (C k) = algebraMap K F k)
    (B : Subalgebra K F)
    (hb : B = Algebra.adjoin K (insert (inc (X none))
      (insert (inc (X none))⁻¹ (Set.range fun j => inc (X (some j))))))
    (u : B) (hu : u.val = inc (X none))
    (z : I → B) (hz : ∀ i, (z i).val = inc (X (some i)))
    (s : D) (ns : IsUnit s) (v : I → D) :
    ∃ ψ : B →ₐ[K] D, ψ u=s ∧ ∀ i, ψ (z i)=v i := by
  let X₀ := (X none : MvPolynomial (Option I) K)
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
  let q := MvPolynomial.eval₂Hom (algebraMap K D) (fun i : Option I => i.elim s v)
  have hq : IsUnit (q X₀) := by simpa [q,X₀] using ns
  let ψ : B →+* D := IsLocalization.Away.lift X₀ hq
  have e (p) (b : B) (h : b.val = inc p) : ψ b = q p :=
    (congrArg ψ (show b = algebraMap _ B p from Subtype.ext h)).trans
      (IsLocalization.Away.lift_eq X₀ hq p)
  have j : ∀ c, ψ (algebraMap K B c) = algebraMap K D c :=
    fun c => by rw [e (C c) _ (cc c).symm];simp [q]
  let Ψ : B →ₐ[K] D := { ψ with commutes' := j }
  exact ⟨Ψ,show ψ u=s by rw [e _ u hu];simp [q],
    fun i => show ψ (z i)=_ by rw [e _ _ (hz i)];simp [q]⟩

lemma laurent_unit (inc : MvPolynomial (Option I) K →+* F) (inj : Function.Injective inc)
    (cc : ∀ k, inc (C k) = algebraMap K F k)
    (B : Subalgebra K F)
    (hb : B = Algebra.adjoin K (insert (inc (X none))
      (insert (inc (X none))⁻¹ (Set.range fun j => inc (X (some j))))))
    (u : B) (hu : u.val = inc (X none)) (v : B) (hv : IsUnit v) :
    ∃ a : K, ∃ d : ℤ, ∀ ψ : B →ₐ[K] K, ψ v = a * (ψ u)^d := by
  classical
  have im := InverseChart.denominators B inc inj cc hb
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨n,f,hf⟩ := im v v.property
  obtain ⟨m,g,hg⟩ := im w w.property
  have vw : v.val*w.val=1 := congrArg Subtype.val hw
  have eq : f*g=X none^(n+m) := by
    apply inj
    rw [map_mul,← hf,← hg,mul_mul_mul_comm,vw,one_mul,map_pow,pow_add]
  obtain ⟨r,_,h⟩ := (dvd_prime_pow prime_X (n+m)).mp
    (show f ∣ X none^(n+m) from ⟨_,eq.symm⟩)
  obtain ⟨b,hb'⟩ := h.symm
  let a := b.val.coeff 0
  have t : b.val = C a := by
    ext d
    by_cases hd : d = 0
    · simp [hd,a]
    rw [coeff_C,ite_eq_right (Ne.symm hd),
      isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp b.isUnit).2 d hd)]
  rw [t,mul_comm] at hb'
  rw [← hb',map_mul,map_pow,cc,← hu] at hf
  have e : v*u^n=algebraMap K B a*u^r := Subtype.ext (by
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    exact hf)
  have i : u.val⁻¹ ∈ B := by rw [hu,hb];exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have nu : u.val ≠ 0 := by
    rw [hu]
    exact fun h => prime_X.ne_zero (inj (h.trans (map_zero _).symm))
  have unit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨⟨_,i⟩,Subtype.ext (mul_inv_cancel₀ nu)⟩
  refine ⟨a,(r:ℤ)-n,fun ψ => ?_⟩
  have nz := (unit.map ψ).ne_zero
  rw [zpow_sub₀ nz,zpow_natCast,zpow_natCast,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero n nz)).mpr
  have l := congrArg ψ e
  rw [map_mul,map_pow,map_mul,map_pow,AlgHom.commutes] at l
  exact l

end LaurentMix

namespace LaurentMix
open MvPolynomial

lemma using_chart (F I : Type) [Field F] {P : Prop}
    (body : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra F D] [IsIntegrallyClosed D],
      ∀ (V : D) (W : I → D), IsUnit V →
        (∀ v : F, v ≠ 0 → ∀ w : I → F, ∃ ψ : D →ₐ[F] F, ψ V=v ∧ ∀ i, ψ (W i)=w i) →
        (∀ b : D, IsUnit b → ∃ a : F, ∃ d : ℤ, ∀ ψ : D →ₐ[F] F, ψ b=a*(ψ V)^d) → P) : P := by
  let R := MvPolynomial (Option I) F
  let G := FractionRing R
  let inc := algebraMap R G
  let v := inc (X none)
  let w := fun i : I => inc (X (some i))
  let D := Algebra.adjoin F (insert v (insert v⁻¹ (Set.range w)))
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have sc (a : F) : inc (C a) = algebraMap F G a :=
    (IsScalarTower.algebraMap_apply F R G a).symm
  have dv : v ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have di : v⁻¹ ∈ D := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have nv : v ≠ 0 := fun h => prime_X.ne_zero (inj (h.trans (map_zero _).symm))
  let V : D := ⟨v,dv⟩
  let W : I → D := fun j => ⟨w j,Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))⟩
  have im (p : R) : inc p ∈ D := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [sc];exact D.algebraMap_mem _
    | add f g a b => rw [map_add];exact D.add_mem a b
    | mul_X f j a =>
      rw [map_mul]
      apply D.mul_mem a
      cases j with
      | none => exact dv
      | some j => exact (W j).property
  let _ : IsIntegrallyClosed D :=
    InverseChart.closed inc inj D (X none) prime_X.ne_zero im di
      (InverseChart.denominators D inc inj sc rfl)
  exact body D V W (isUnit_iff_exists_inv.mpr ⟨⟨_,di⟩,Subtype.ext (mul_inv_cancel₀ nv)⟩)
    (fun s ns z => chart_lift inc inj sc D rfl V rfl W (fun _ => rfl) s (isUnit_iff_ne_zero.mpr ns) z)
    (laurent_unit inc inj sc D rfl V rfl)

variable {K F A D : Type} [Field K] [Field F] [CommRing A] [IsDomain A] [Algebra A F]
    [IsFractionRing A F] [CommRing D] [IsIntegrallyClosed D]

/-- A generically injective map extends over an integral unit in the function
field. Its image stays a unit in every normal target. -/
lemma lift_unit (G : Type) [Field G] [Algebra D G] [IsFractionRing D G]
    (φ : A →+* D) (inj : Function.Injective φ) (π : D →+* F)
    (hπ : ∀ a, π (φ a)=algebraMap A F a) (u : F)
    (nu : u ≠ 0) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (x y c : A)
    (hx : algebraMap A F x*u=(u-2)^2*(1+algebraMap A F c*(u-2)))
    (hy : algebraMap A F y*u=(u-2)^4) :
    ∃ b : D, IsUnit b ∧ π b = u ∧ φ x*b=(b-2)^2*(1+φ c*(b-2)) ∧ φ y*b=(b-2)^4 := by
  let a := algebraMap D G
  have ia : Function.Injective a := IsFractionRing.injective _ _
  have i : Function.Injective (a.comp φ) := ia.comp inj
  let j : F →+* G := IsFractionRing.lift i
  have eq : j.comp (algebraMap A F) = a.comp φ :=
    RingHom.ext (fun r => IsFractionRing.lift_algebraMap i r)
  have e (r) : j (algebraMap A F r) = a (φ r) := DFunLike.congr_fun eq r
  have ext (z : F) (h : IsIntegral A z) : ∃ d, a d=j z := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    obtain ⟨p,hp,h⟩ := h
    exact ⟨p.map φ,hp.map φ,by
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ (a.comp φ) _ _ = _
      rw [← eq,← Polynomial.hom_eval₂,h,map_zero]⟩
  obtain ⟨b,hb⟩ := ext u mu
  obtain ⟨p,hp⟩ := ext u⁻¹ mi
  refine ⟨b,isUnit_iff_exists_inv.mpr ⟨p,ia ?_⟩,?_,ia ?_,ia ?_⟩
  · rw [map_mul,hb,hp,← map_mul,mul_inv_cancel₀ nu,map_one,map_one]
  · obtain ⟨r,s,ns,v⟩ := IsFractionRing.div_surjective A u
    have n : algebraMap A F s ≠ 0 := fun h => mem_nonZeroDivisors_iff_ne_zero.mp ns
      (IsFractionRing.injective A F (h.trans (map_zero _).symm))
    have q := (div_eq_iff n).mp v
    have t : φ r = b*φ s := by
      apply ia
      rw [map_mul,hb,← e,← e,q,map_mul]
    have w := congrArg π t
    rw [map_mul,hπ,hπ,q] at w
    exact mul_right_cancel₀ n w.symm
  · simpa only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat,hb,← e] using congrArg j hx
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,hb,← e] using congrArg j hy

end LaurentMix

namespace LaurentMix
open ParametricFibre

structure Sheet (K A : Type) [Field K] [CommRing A] [Algebra K A] (r : ℕ) where
  x : A
  y : A
  c : A
  z : Fin r → A
  i : ℕ
  e : ℕ
  hc : c=param i e (∑ j, z j^2)
  gen : ∀ P : A → Prop, (∀ k, P (algebraMap K A k)) → P x → P y → (∀ j, P (z j)) →
    (∀ a b, P a → P b → P (a+b)) → (∀ a b, P a → P b → P (a*b)) → ∀ a, P a
  points : ∀ (D : Type) [CommRing D] [Algebra K D] (v : D), IsUnit v →
    ∀ w : Fin r → D, ∃ f : A →ₐ[K] D, (∀ j, f (z j)=w j) ∧
      f x*v=(v-2)^2*(1+f c*(v-2)) ∧ f y*v=(v-2)^4

namespace Sheet
variable {K A D : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ} (s : Sheet K A r)

lemma determine [CommRing D] [Algebra K D] (f g : A →ₐ[K] D)
    (x : f s.x=g s.x) (y : f s.y=g s.y) (z : ∀ j, f (s.z j)=g (s.z j)) : f=g := by
  apply AlgHom.ext
  exact s.gen (fun a => f a=g a) (fun k => by rw [f.commutes,g.commutes]) x y z
    (fun a b ha hb => by rw [map_add,map_add,ha,hb])
    (fun a b ha hb => by rw [map_mul,map_mul,ha,hb])

lemma coefficient [CommRing D] [Algebra K D] (f : A →ₐ[K] D) :
    f s.c=param s.i s.e (∑ j, (f (s.z j))^2) := by
  rw [s.hc]
  simp only [param,map_ofNat,map_add,map_mul,map_pow,map_natCast,map_sum]

lemma match_point [Field D] [Algebra K D] (f g : A →ₐ[K] D) (v : D) (nv : v ≠ 0)
    (z : ∀ j, f (s.z j)=g (s.z j))
    (fx : f s.x*v=(v-2)^2*(1+f s.c*(v-2))) (fy : f s.y*v=(v-2)^4)
    (gx : g s.x*v=(v-2)^2*(1+g s.c*(v-2))) (gy : g s.y*v=(v-2)^4) : f=g := by
  have eq : f s.c=g s.c := by rw [s.coefficient,s.coefficient];simp only [z]
  rw [eq] at fx
  exact s.determine f g (mul_right_cancel₀ nv (fx.trans gx.symm)) (mul_right_cancel₀ nv (fy.trans gy.symm)) z

/-- A fixed double point with nonzero sum of squares. -/
lemma node [CharZero K] [IsAlgClosed K] (hr : 0 < r) :
    ∃ h : A →ₐ[K] K, h s.c=7/10 ∧
      (∀ v : K, v= -1/7 ∨ v=16*(-1/7) →
        h s.x*v=(v-2)^2*(1+h s.c*(v-2)) ∧ h s.y*v=(v-2)^4) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (((7/10:K)/73-3)/5-s.i) (show 0<2 by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a-s.i-s.e) (show 0<2 by decide)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b-s.e) (show 0<2 by decide)
  let j : Fin r := ⟨0,hr⟩
  let w (k : Fin r) : K := if k=j then d else 0
  obtain ⟨h,z,x,y⟩ := s.points K (-1/7) (isUnit_iff_ne_zero.mpr (by norm_num)) w
  have hc : h s.c=7/10 := by
    rw [s.coefficient]
    have l : ∑ k, (h (s.z k))^2=b-s.e := by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [z,w,hk]) (by simp)]
      simpa [w,z] using hd
    rw [l]
    unfold param
    rw [add_sub_cancel,hb,sub_add_cancel,add_sub_cancel,ha];ring
  refine ⟨h,hc,?_⟩
  rintro v (rfl|rfl)
  · exact ⟨x,y⟩
  rw [hc] at x ⊢
  constructor
  · linear_combination 16*x
  · linear_combination 16*y

end Sheet

end LaurentMix


namespace LaurentMix.Sheet
open Mix
variable {K A F B C : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ} (s : Sheet K A r)
    [Field F] [Algebra K F]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

lemma specialize {D : Type} [CommRing D] [Algebra F D] [Algebra K D] [IsScalarTower K F D]
    (V : D) (W : Fin r → D)
    (ev : ∀ v : F, v ≠ 0 → ∀ w : Fin r → F, ∃ ψ : D →ₐ[F] F, ψ V=v ∧ ∀ i, ψ (W i)=w i)
    (q : A →ₐ[K] D) (z : ∀ i, q (s.z i)=W i)
    (x : q s.x*V=(V-2)^2*(1+q s.c*(V-2))) (y : q s.y*V=(V-2)^4)
    (g : A →ₐ[K] F) (v : F) (nv : v ≠ 0)
    (gx : g s.x*v=(v-2)^2*(1+g s.c*(v-2))) (gy : g s.y*v=(v-2)^4) :
    ∃ ψ : D →ₐ[F] F, ψ V=v ∧ ∀ a, ψ (q a)=g a := by
  obtain ⟨ψ,t,j⟩ := ev v nv (fun i => g (s.z i))
  refine ⟨ψ,t,?_⟩
  suffices eq : (ψ.restrictScalars K).comp q=g from DFunLike.congr_fun eq
  apply s.match_point _ _ v nv _ _ _ gx gy
  · intro i
    change ψ (q (s.z i))=g (s.z i)
    rw [z,j]
  · simpa only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat,t] using! congrArg ψ x
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,t] using! congrArg ψ y

variable [IsDomain A] [Algebra A F] [IsFractionRing A F] [IsScalarTower K A F]

/-- Evaluate the two-coordinate mixing operation at a generic point and
a moving point. The lifted unit is a monomial on the moving chart. -/
lemma moving (e : A ≃ₐ[K] TensorProduct K B C)
    (u : F) (nu : u ≠ 0) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4) :
    ∃ a : F, ∃ d : ℤ, a*u^d=u ∧
      ∀ (h : A →ₐ[K] K) (v : K), v ≠ 0 →
        h s.x*v=(v-2)^2*(1+h s.c*(v-2)) → h s.y*v=(v-2)^4 →
        let b := a*(algebraMap K F v)^d
        algebraMap A F (sectionAt e h s.x)*b=(b-2)^2*(1+algebraMap A F (sectionAt e h s.c)*(b-2)) ∧
        algebraMap A F (sectionAt e h s.y)*b=(b-2)^4 := by
  apply using_chart F (Fin r)
  intro D _ _ _ _ V W nv ev unit
  let _ : Algebra K D := ((algebraMap F D).comp (algebraMap K F)).toAlgebra
  let _ : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom K A F
  let p := (IsScalarTower.toAlgHom K F D).comp j
  obtain ⟨q,z,x,y⟩ := s.points D V nv W
  let m := merge e p q
  have sp := s.specialize V W ev q z x y
  obtain ⟨δ,dv,diag⟩ := sp j u nu hx hy
  have fix (ψ : D →ₐ[F] F) (w : A) : ψ (p w)=j w := ψ.commutes _
  have id : (δ.restrictScalars K).comp m=j := by
    apply Mix.determine e
    · intro b
      change δ (merge e p q (left e b))=_
      rw [ml,fix]
    · intro c
      change δ (merge e p q (right e c))=_
      rw [mr,diag]
  have sec (a : A) : δ (m a)=algebraMap A F a := DFunLike.congr_fun id a
  have im : Function.Injective m := fun a b ab => IsFractionRing.injective A F
    ((sec a).symm.trans ((congrArg δ ab).trans (sec b)))
  obtain ⟨b,hb,db,bx,by'⟩ := lift_unit (FractionRing D) m.toRingHom im δ.toRingHom sec
    u nu mu mi s.x s.y s.c hx hy
  change δ b=u at db
  change m s.x*b=(b-2)^2*(1+m s.c*(b-2)) at bx
  change m s.y*b=(b-2)^4 at by'
  obtain ⟨a,d,f⟩ := unit b hb
  refine ⟨a,d,by rw [← dv,← f,db,dv],?_⟩
  intro h v vn vx vy
  have nn : algebraMap K F v ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr vn
  obtain ⟨ψ,t,rh⟩ := sp ((Algebra.ofId K F).comp h) (algebraMap K F v) nn
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat] using! congrArg (algebraMap K F) vx)
    (by simpa only [map_mul,map_pow,map_sub,map_ofNat] using! congrArg (algebraMap K F) vy)
  have id' : (ψ.restrictScalars K).comp m=j.comp (sectionAt e h) := by
    apply Mix.determine e
    · intro l
      change ψ (merge e p q (left e l))=j (sectionAt e h (left e l))
      rw [ml,fix,section_left]
    · intro l
      change ψ (merge e p q (right e l))=j (sectionAt e h (right e l))
      rw [mr,rh,section_right,j.commutes];rfl
  have val (l : A) : ψ (m l)=algebraMap A F (sectionAt e h l) := DFunLike.congr_fun id' l
  constructor
  · simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat,val,f,t] using congrArg ψ bx
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,val,f,t] using congrArg ψ by'


open ParametricFibre
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
lemma root_const (x : A) (k : K) (e : x^2=algebraMap K A k) :
    ∃ a : K, x = algebraMap K A a := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq k (show 0<2 by decide)
  rw [← ha,map_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with g | g
  · exact ⟨a,g⟩
  · exact ⟨-a,by rw [map_neg,g]⟩

omit [CharZero K] in
lemma scalar_sum [CharZero A] (i e : ℕ) (x : A) (k : K)
    (eq : param i e x=algebraMap K A (param i e k)) :
    ∃ a : K, x=algebraMap K A a := by
  simp only [param,map_ofNat,map_mul,map_add,map_natCast,map_pow] at eq
  have h := add_right_cancel (mul_left_cancel₀ (show (5:A) ≠ 0 by norm_num)
    (add_right_cancel (mul_left_cancel₀ (show (73:A) ≠ 0 by norm_num) eq)))
  obtain ⟨b,hb⟩ := root_const ((i:A)+(((e:A)+x)^2+e)) (((i:K)+(((e:K)+k)^2+e))^2)
    (by simpa only [map_add,map_pow,map_natCast] using h)
  obtain ⟨a,ha⟩ := root_const ((e:A)+x) (b-i-e) (by rw [map_sub,map_sub,map_natCast,map_natCast];linear_combination hb)
  exact ⟨a-e,by rw [map_sub,map_natCast];linear_combination ha⟩

omit [IsAlgClosed K] in
lemma param_zero (i e : ℕ) : param i e (0:K) ≠ 7/10 := by
  intro h
  have eq := (eq_div_iff (by norm_num : (10:K) ≠ 0)).mp h
  unfold param at eq
  have n : 73*(5*((i+((e+0)^2+e))^2+i)+3)*10=7 := by exact_mod_cast eq
  omega

omit [CharZero K] in
/-- Over our domain a nonisotropic scalar fibre in one or two coordinates
has only constant points, as each linear factor is invertible. -/
lemma const_coords [CharZero A]
    (units : ∀ a : A, IsUnit a → ∃ b : K, a=algebraMap K A b)
    (hr : r=1 ∨ r=2) (h : A →ₐ[K] K) (q : Fin r → A)
    (p : K) (np : p ≠ 0) (l : ∑ j, q j^2=algebraMap K A p) :
    ∀ j, q j=algebraMap K A (h (q j)) := by
  let f := (Algebra.ofId K A).comp h
  have fix (a : A) (z : ∃ k : K, a=algebraMap K A k) : a=f a := by
    obtain ⟨k,rfl⟩ := z
    rw [f.commutes]
  rcases hr with rfl|rfl
  · rw [Fin.sum_univ_one] at l
    intro j
    rw [Subsingleton.elim j 0]
    exact fix _ (root_const _ p l)
  rw [Fin.sum_univ_two] at l
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (show 0<2 by decide)
  let a := algebraMap K A i
  have sq : a^2= -1 := by unfold a;rw [← map_pow,hi,map_neg,map_one]
  have na : a ≠ 0 := by intro h0; simp [h0] at sq
  have m : IsUnit ((q 0+a*q 1)*(q 0-a*q 1)) := by
    rw [← sq_sub_sq,mul_pow,sq,neg_one_mul,sub_neg_eq_add,l]
    exact (isUnit_iff_ne_zero.mpr np).map _
  have s₁ := fix _ (units _ (isUnit_of_mul_isUnit_left m))
  have s₂ := fix _ (units _ (isUnit_of_mul_isUnit_right m))
  rw [map_add,map_mul,show f a=a from f.commutes _] at s₁
  rw [map_sub,map_mul,show f a=a from f.commutes _] at s₂
  intro j
  change q j=f (q j)
  fin_cases j
  · change q 0=f (q 0)
    apply mul_left_cancel₀ (show (2:A) ≠ 0 by norm_num)
    linear_combination s₁+s₂
  · change q 1=f (q 1)
    apply mul_left_cancel₀ (mul_ne_zero (show (2:A) ≠ 0 by norm_num) na)
    linear_combination s₁-s₂

lemma constant [CharZero A] (hr : r=1 ∨ r=2)
    (units : ∀ a : A, IsUnit a → ∃ b : K, a=algebraMap K A b)
    (e : A ≃ₐ[K] TensorProduct K B C) (h : A →ₐ[K] K) (hc : h s.c=7/10)
    (sc : sectionAt e h s.c=algebraMap K A (h s.c)) :
    ∀ j, sectionAt e h (s.z j)=algebraMap K A (h (s.z j)) := by
  let q (j) := sectionAt e h (s.z j)
  rw [s.coefficient,s.coefficient] at sc
  obtain ⟨p,hp⟩ := scalar_sum _ _ _ _ sc
  have nt : p ≠ 0 := by
    intro z
    rw [hp,z,map_zero] at sc
    rw [s.coefficient] at hc
    rw [hc] at sc
    exact param_zero s.i s.e (K:=K) ((algebraMap K A).injective
      (by simpa only [param,map_ofNat,map_mul,map_add,map_zero,map_natCast,map_pow] using sc))
  intro j
  have m := const_coords units hr h q p nt hp j
  simpa only [q,anchor] using m

variable [CharZero A] [CharZero F]

lemma split (hr : r=1 ∨ r=2) (units : ∀ a : A, IsUnit a → ∃ b : K, a=algebraMap K A b)
    (u : F) (ht : Transcendental K u) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4)
    (h : A →ₐ[K] K) (hc : h s.c=7/10)
    (node : ∀ v : K, v= -1/7 ∨ v=16*(-1/7) →
        h s.x*v=(v-2)^2*(1+h s.c*(v-2)) ∧ h s.y*v=(v-2)^4)
    (e : A ≃ₐ[K] TensorProduct K B C) :
    sectionAt e h s.y=s.y ∨ Function.Surjective (algebraMap K B) := by
  obtain ⟨a,d,base,m⟩ := s.moving e u ht.ne_zero mu mi hx hy
  have n := node _ (Or.inl rfl)
  have k := node _ (Or.inr rfl)
  obtain ⟨x,y⟩ := m h _ (by norm_num) n.1 n.2
  obtain ⟨w,z⟩ := m h _ (by norm_num) k.1 k.2
  let j := IsScalarTower.toAlgHom K A F
  have inj : Function.Injective j := IsFractionRing.injective _ _
  rcases collision ht (-1/7) (by norm_num) a _ d base y z with ⟨hd,ha⟩|⟨hd,ha⟩
  · left
    rw [hd,zpow_zero,mul_one,ha] at y
    exact inj (mul_right_cancel₀ ht.ne_zero (y.trans hy.symm))
  right
  rw [hd,zpow_one,ha,one_mul] at x y w
  have eq : sectionAt e h s.c=algebraMap K A (h s.c) := by
    apply inj
    rw [j.commutes,hc]
    change algebraMap A F (sectionAt e h s.c)=_
    simp only [map_div₀,map_neg,map_one,map_ofNat,map_mul] at x w ⊢
    linear_combination 343/27000*(16*x-w)
  have cz := s.constant hr units e h hc eq
  have g : j.comp (sectionAt e h)=(Algebra.ofId K F).comp h := by
    refine s.match_point _ _ (algebraMap K F (-1/7)) (by norm_num) ?_ x y ?_ ?_
    · intro i
      rw [AlgHom.comp_apply,cz,j.commutes];rfl
    · simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat] using! congrArg (algebraMap K F) n.1
    · simpa only [map_mul,map_pow,map_sub,map_ofNat] using! congrArg (algebraMap K F) n.2
  apply trivial_left e h
  intro t
  apply inj
  rw [j.commutes]
  exact DFunLike.congr_fun g t

theorem indecomposable (hr : r=1 ∨ r=2) (units : ∀ a : A, IsUnit a → ∃ b : K, a=algebraMap K A b)
    (u : F) (ht : Transcendental K u) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4)
    (e : A ≃ₐ[K] TensorProduct K B C) :
    Function.Surjective (algebraMap K B) ∨ Function.Surjective (algebraMap K C) := by
  obtain ⟨h,hc,hn⟩ := s.node (by omega)
  rcases s.split hr units u ht mu mi hx hy h hc hn e with y|b
  · rcases s.split hr units u ht mu mi hx hy h hc hn (turn e) with z|c
    · have eq := sections e h s.y
      rw [z,y] at eq
      rw [eq,← IsScalarTower.algebraMap_apply] at hy
      exfalso
      apply ht
      let P : Polynomial K := (Polynomial.X-2)^4-Polynomial.C (h s.y)*Polynomial.X
      refine ⟨P,?_,?_⟩
      · intro zp
        have k := congrArg (Polynomial.eval 0) zp
        norm_num [P,Polynomial.eval_ofNat] at k
      · change Polynomial.aeval u P=0
        simp only [P,map_sub,map_pow,map_ofNat,Polynomial.aeval_X,map_mul,Polynomial.aeval_C,hy,sub_self]
    · exact Or.inr c
  · exact Or.inl b

end LaurentMix.Sheet

namespace LaurentMix
open ParametricFibre MvPolynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F] {r : ℕ}

lemma eval_param (A : Subalgebra K F) (i e : ℕ) (z : Fin r → A) :
    (param i e (∑ j, (z j)^2)).val=param i e (∑ j, (z j).val^2) := by
  change algebraMap A F (param i e (∑ j, (z j)^2))=_
  simp only [param,map_add,map_mul,map_pow,map_ofNat,map_natCast,map_sum]
  rfl

def realize (inc : MvPolynomial (Option (Fin r)) K →+* F) (inj : Function.Injective inc)
    (sc : ∀ k, inc (C k) = algebraMap K F k)
    {A B : Subalgebra K F} (le : A ≤ B)
    (hb : B = Algebra.adjoin K (insert (inc (X none))
      (insert (inc (X none))⁻¹ (Set.range fun j => inc (X (some j))))))
    (u : B) (hu : u.val = inc (X none))
    (x y c : A) (z : Fin r → A) (hz : ∀ j, (z j).val = inc (X (some j)))
    (i e : ℕ) (hc : c=param i e (∑ j, z j^2))
    (ha : A = Algebra.adjoin K (insert x.val (insert y.val (Set.range fun j => (z j).val))))
    (hx : x.val*u.val=(u.val-2)^2*(1+c.val*(u.val-2)))
    (hy : y.val*u.val=(u.val-2)^4) : Sheet K A r where
  x := x
  y := y
  c := c
  z := z
  i := i
  e := e
  hc := hc
  gen := by
    intro P k a b g add mul
    rintro ⟨w,hw⟩
    have l : ∀ (t : F) (_ : t ∈ Algebra.adjoin K
        (insert x.val (insert y.val (Set.range fun j => (z j).val)))), ∀ h : t ∈ A, P ⟨t,h⟩ := by
      intro t ht
      induction ht using Algebra.adjoin_induction with
      | mem t ht =>
        intro h
        rcases ht with m|m|⟨j,m⟩
        · rw [show (⟨t,h⟩:A)=x from Subtype.ext m];exact a
        · rw [show (⟨t,h⟩:A)=y from Subtype.ext m];exact b
        · rw [show (⟨t,h⟩:A)=z j from Subtype.ext m.symm];exact g j
      | algebraMap t => exact fun _ => k t
      | add t w v d m n =>
        rw [← ha] at v d
        exact fun _ => add _ _ (m v) (n d)
      | mul t w v d m n =>
        rw [← ha] at v d
        exact fun _ => mul _ _ (m v) (n d)
    exact l w (by rwa [← ha]) hw
  points := by
    intro D _ _ v nv w
    let f := Subalgebra.inclusion le
    obtain ⟨ψ,ev,ez⟩ := chart_lift inc inj sc B hb u hu (fun j => f (z j)) hz v nv w
    have eq : f x*u=(u-2)^2*(1+f c*(u-2)) := by
      apply (show Function.Injective (algebraMap B F) from Subtype.val_injective)
      simp only [map_mul,map_pow,map_one,map_add,map_ofNat,map_sub]
      exact hx
    have ep : f y*u=(u-2)^4 := by
      apply (show Function.Injective (algebraMap B F) from Subtype.val_injective)
      simp only [map_mul,map_pow,map_ofNat,map_sub]
      exact hy
    refine ⟨ψ.comp f,ez,?_,?_⟩
    · simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat,ev,AlgHom.comp_apply] using congrArg ψ eq
    · simpa only [map_mul,map_pow,map_sub,map_ofNat,ev,AlgHom.comp_apply] using congrArg ψ ep

end LaurentMix
end

open ParametricFibre LaurentMix

theorem Conjectures.CenterManuscripts.QuarticProductRigidity : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (i e r : ℕ), r = 1 ∨ r = 2 → let inc := algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)); let u := inc (MvPolynomial.X none); let z := fun j : Fin r => inc (MvPolynomial.X (some j)); let t := u-2; let w := ∑ j, (z j)^2; let c := 73*(5*((i+((e+w)^2+e))^2+i)+3); let x := t^2*(1+c*t)/u; let y := t^4/u; let A := Algebra.adjoin K (insert x (insert y (Set.range z))); ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C] [Algebra.FiniteType K B] [Algebra.FiniteType K C], Nonempty (A ≃ₐ[K] TensorProduct K B C) → Function.Surjective (algebraMap K B) ∨ Function.Surjective (algebraMap K C)) := by
  classical
  intro K _ _ _ i e r hr inc u z t w c x y A P Q _ _ _ _ _ _ dec
  let R := MvPolynomial (Option (Fin r)) K
  let F := FractionRing R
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
  have cc : C'.val = c := eval_param A i e Z
  have hx : X'.val*U.val=(U.val-2)^2*(1+C'.val*(U.val-2)) := by
    rw [cc];exact div_mul_cancel₀ _ hu
  have hy : Y'.val*U.val=(U.val-2)^4 := div_mul_cancel₀ _ hu
  have sc (k : K) : inc (MvPolynomial.C k)=algebraMap K F k :=
    (IsScalarTower.algebraMap_apply K R F k).symm
  have ht : Transcendental K u :=
    (transcendental_algebraMap_iff inj).mpr (MvPolynomial.transcendental_X K none)
  have units (a : A) (ha : IsUnit a) : ∃ b : K, a=algebraMap K A b := by
    obtain ⟨b,_,eq⟩ := Conjectures.CenterManuscripts.QuarticConstantUnits K i e r hr a ha
    exact ⟨b,Subtype.ext eq⟩
  let s := realize inc inj sc le rfl U rfl X' Y' C' Z (fun _ => rfl) i e rfl rfl hx hy
  exact s.indecomposable hr units u ht ((norm.2.2 u).mpr bu) ((norm.2.2 u⁻¹).mpr bi)
    hx hy dec.some
