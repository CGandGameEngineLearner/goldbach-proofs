-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoTangentA in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob d2423337db4a84f27eb6566ddf7a7e82ae286c37.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoBase
/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/

/- Matrix source: Semisimple.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
/- SPDX-License-Identifier: Apache-2.0
   Coordinate algebras for matrix groups. We use the definitions and
   smoothness theorem of PI.CQ.Tangent from PureInnerClassFiniteness,
   together with its specialization lemma for regular functions. -/
namespace ST
noncomputable section
open MvPolynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


abbrev GroupMatrices (n : ℕ) (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin n) R
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def vec (g : ST.GroupMatrices n R) (u : Slot n) : R :=
  if u.1 then g.val u.2.1 u.2.2 else (g⁻¹).val u.2.1 u.2.2

def extGL (R : Type) [CommRing R] [Algebra K R] (x : MatGroup n K) : ST.GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (algebraMap K R) x

theorem extVal (x : MatGroup n K) :
    (extGL R x).val = x.val.map (algebraMap K R) := rfl

theorem vec_map (f : R →+* S) (g : ST.GroupMatrices n R) (i : Slot n) :
    vec (Matrix.GeneralLinearGroup.map f g) i = f (vec g i) := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [vec, ← map_inv, Bool.false_eq_true, ↓reduceIte,
    Matrix.GeneralLinearGroup.map_apply]

theorem vec_mul (x y : ST.GroupMatrices n R) :
    vec (x*y) = mulPoint (vec x) (vec y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [vec,mulPoint,Bool.false_eq_true,↓reduceIte,mul_inv_rev,
    Units.val_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem map_extGL (f : R →ₐ[K] S) (x : MatGroup n K) :
    Matrix.GeneralLinearGroup.map f.toRingHom (extGL R x) = extGL S x := by
  apply Units.ext
  ext i j
  exact f.commutes _

def Point (H : Subgroup (MatGroup n K)) (g : ST.GroupMatrices n R) : Prop :=
  ∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
    aeval (vec g) p = 0

abbrev coords (H : Subgroup (MatGroup n K)) : H → Slot n → K := fun h => coord h.val

def gen (H : Subgroup (MatGroup n K)) (i : Slot n) : OH H := fn (coords H) (X i)

theorem gen_eval (i : Slot n) (h : H) : (gen H i).val h = coord h.val i := by
  unfold gen
  rw [at_fn,eval_X]

theorem pt_generic (p : MvPolynomial (Slot n) K) :
    aeval (gen H) p = fn (coords H) p := by
  have e : aeval (gen H) = fn (coords H) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X (gen H) i
  exact DFunLike.congr_fun e p

theorem fn_zero (p : MvPolynomial (Slot n) K) :
    fn (coords H) p = 0 ↔ ∀ h : H, eval (coord h.val) p = 0 := by
  constructor
  · intro hp h
    change eval (coords H h) p = 0
    rw [← at_fn, hp]
    rfl
  · intro hp
    apply Subtype.ext
    funext h
    exact (at_fn _ _ h).trans (hp h)

theorem point_iff {g : ST.GroupMatrices n R} : Point H g ↔
    ∃ f : OH H →ₐ[K] R, ∀ i, f (gen H i) = vec g i := by
  constructor
  · intro h
    have le : RingHom.ker (fn (coords H)).toRingHom ≤ RingHom.ker (aeval (R := K) (vec g)).toRingHom :=
      fun p hp => h p ((fn_zero p).mp hp)
    refine ⟨AlgHom.liftOfSurjective _ (onto_fn _) _ le,fun i => ?_⟩
    unfold gen
    rw [AlgHom.liftOfSurjective_apply,aeval_X]
  · rintro ⟨f,hf⟩ p hp
    rw [← funext hf,← comp_aeval_apply,pt_generic,(fn_zero p).mpr hp,map_zero]

theorem Point.const {x : MatGroup n K} (hx : x ∈ H) : Point H (extGL R x) := by
  apply point_iff.mpr
  refine ⟨(Algebra.ofId K R).comp (atPoint (OH H) ⟨x,hx⟩),fun i => ?_⟩
  change algebraMap K R ((gen H i).val ⟨x,hx⟩) = vec (Matrix.GeneralLinearGroup.map _ x) i
  rw [gen_eval,vec_map]
  rfl

theorem Point.one : Point H (1 : ST.GroupMatrices n R) := by
  simpa [extGL] using (Point.const (R := R) (H.one_mem))

theorem Point.map {x : ST.GroupMatrices n R} (hx : Point H x) (f : R →ₐ[K] S) :
    Point H (Matrix.GeneralLinearGroup.map f.toRingHom x) := by
  obtain ⟨g,hg⟩ := point_iff.mp hx
  refine point_iff.mpr ⟨f.comp g,fun i => ?_⟩
  rw [AlgHom.comp_apply,hg,vec_map]
  rfl

theorem Point.inv {x : ST.GroupMatrices n R} (hx : Point H x) : Point H x⁻¹ := by
  let j : Slot n → Slot n := fun i => (!i.1,i.2)
  have flip {T : Type} [CommRing T] (v : ST.GroupMatrices n T) : vec v⁻¹ = vec v ∘ j := by
    funext i
    rcases i with ⟨b,i,j'⟩
    cases b <;> simp [vec,j]
  intro p hp
  rw [flip,← aeval_rename]
  apply hx
  intro h
  rw [eval_rename]
  change eval (vec h.val ∘ j) p = 0
  rw [← flip]
  exact hp h⁻¹

theorem Point.mul {x y : ST.GroupMatrices n R} (hx : Point H x) (hy : Point H y) : Point H (x*y) := by
  obtain ⟨f,hf⟩ := point_iff.mp hx
  obtain ⟨g,hg⟩ := point_iff.mp hy
  intro p hp
  have h := pair_product f g (fun u : H => u.val) (fun v : H => v.val) (gen H) (gen H)
    (fun a i => (gen_eval i a).symm) (fun a i => (gen_eval i a).symm) p
  have eq := h.transfer 0 (fun a b => hp (a*b))
  have ex : f ∘ gen H = vec x := funext hf
  have ey : g ∘ gen H = vec y := funext hg
  rw [ex,ey,map_zero] at eq
  rw [vec_mul,eq]

theorem Point.ofField {x : MatGroup n K} (hx : Point H x) (hc : ZClosed H) : x ∈ H := by
  apply hc
  intro p hp
  change eval (vec x) p = 0
  rw [← MvPolynomial.aeval_eq_eval]
  exact hx p (fun a => hp _ a.property)

theorem domain (H : Subgroup (MatGroup n K)) (hi : ZIrreducible H) : IsDomain (OH H) := by
  rw [OH,funcs,aeval_range]
  exact PI.SS.domain_of_irred hi

theorem finiteCoord (H : Subgroup (MatGroup n K)) : Algebra.FiniteType K (OH H) :=
  funcs_finite (coords H)


end
end ST

namespace ST
noncomputable section
open scoped TensorProduct

abbrev JetProd {A : Type} [CommRing A] (m : Ideal A) :=
  ∀ i : ℕ, A ⧸ m^(i+1)

def embedJets (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (m : Ideal A) : A →ₐ[K] JetProd m :=
  AlgHom.pi fun i : ℕ => Ideal.Quotient.mkₐ K (m^(i+1))

theorem embedJets_apply (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (m : Ideal A) (x : A) (i : ℕ) :
    embedJets K m x i = Ideal.Quotient.mk (m^(i+1)) x := rfl

theorem embedJets_injective (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] (m : Ideal A) (hm : m ≠ ⊤) :
    Function.Injective (embedJets K m) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro a ha
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain m hm, Ideal.mem_iInf]
  intro i
  cases i with
  | zero => simp
  | succ i =>
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (show embedJets K m a = 0 from ha) i)

theorem jet_radical {A : Type} [CommRing A] (m : Ideal A) (j : JetProd m)
    (h : ∀ i, Ideal.Quotient.factor (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i)) (j i) = 0) :
    IsUnit (1 + j) := by
  refine Pi.isUnit_iff.mpr fun i => ?_
  change IsUnit (1 + j i)
  apply IsNilpotent.isUnit_one_add
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (j i)
  have hi := h i
  rw [← hx,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem] at hi
  refine ⟨i+1,?_⟩
  rw [← hx,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hi _

theorem primeAboveZero {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    (i : A →+* B) (hi : Function.Injective i) :
    ∃ p : Ideal B, p.IsPrime ∧ Function.Injective ((Ideal.Quotient.mk p).comp i) := by
  have h0 : (⊥ : Ideal A) ∈ minimalPrimes A := by
    change (⊥ : Ideal A) ∈ (⊥ : Ideal A).minimalPrimes
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  obtain ⟨p,hp,h⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hi ⊥ h0
  refine ⟨p,hp,?_⟩
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro a ha
  rw [← h,Ideal.mem_comap]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact ha

theorem joinDomains {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsDomain B] [IsDomain C] (i : A →+* B) (j : A →+* C)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (F : Type) (_ : Field F) (f : B →+* F) (g : C →+* F), ∀ a, f (i a) = g (j a) := by
  let : Algebra A B := i.toAlgebra
  let : Algebra A C := j.toAlgebra
  let : Nontrivial (B ⊗[A] C) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A B C hi hj
  obtain ⟨p,hp⟩ := Ideal.exists_maximal (B ⊗[A] C)
  let _ := Ideal.Quotient.field p
  let f : B →ₐ[A] (B ⊗[A] C) ⧸ p :=
    (Ideal.Quotient.mkₐ A p).comp Algebra.TensorProduct.includeLeft
  let g : C →ₐ[A] (B ⊗[A] C) ⧸ p :=
    (Ideal.Quotient.mkₐ A p).comp Algebra.TensorProduct.includeRight
  exact ⟨_,inferInstance,f.toRingHom,g.toRingHom,fun a => (f.commutes a).trans (g.commutes a).symm⟩

theorem mergeEmbeddings (K : Type) [Field K] {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] [IsDomain A]
    (i : A →ₐ[K] B) (j : A →ₐ[K] C) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (f : B →ₐ[K] F) (g : C →ₐ[K] F),
      ∀ a, f (i a) = g (j a) := by
  obtain ⟨p,hp,hpi⟩ := primeAboveZero i.toRingHom hi
  obtain ⟨q,hq,hqj⟩ := primeAboveZero j.toRingHom hj
  obtain ⟨F,hF,f,g,h⟩ := joinDomains _ _ hpi hqj
  let u := f.comp (Ideal.Quotient.mk p)
  let v := g.comp (Ideal.Quotient.mk q)
  have e (a : A) : u (i a) = v (j a) := h a
  let : Algebra K F := (u.comp (algebraMap K B)).toAlgebra
  let f' : B →ₐ[K] F := { u with commutes' := fun _ => rfl }
  have hcomm (x : K) : v (algebraMap K C x) = algebraMap K F x := by
      have he := e (algebraMap K A x)
      rw [i.commutes,j.commutes] at he
      exact he.symm
  let g' : C →ₐ[K] F := { v with commutes' := hcomm }
  exact ⟨F,hF,inferInstance,f',g',e⟩

theorem mergeJets (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] (m n : Ideal A) (hm : m ≠ ⊤) (hn : n ≠ ⊤) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
      (f : JetProd m →ₐ[K] F) (g : JetProd n →ₐ[K] F),
      ∀ a : A, f (embedJets K m a) = g (embedJets K n a) :=
  mergeEmbeddings K _ _ (embedJets_injective K m hm) (embedJets_injective K n hn)

end
end ST

namespace ST
noncomputable section
variable {A : Type} [CommRing A] (m : Ideal A) (i : ℕ)

def layer : Ideal (A ⧸ m^(i+2)) :=
  RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := m)
    (show i+1 ≤ i+2 by omega)))

def baseIdeal : Ideal (A ⧸ m^(i+2)) :=
  RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := m)
    (show i+2 ≠ 0 by omega)))

theorem layer_mk (x : A) :
    Ideal.Quotient.mk (m^(i+2)) x ∈ layer m i ↔ x ∈ m^(i+1) := by
  rw [layer, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem baseIdeal_mk (x : A) :
    Ideal.Quotient.mk (m^(i+2)) x ∈ baseIdeal m i ↔ x ∈ m := by
  rw [baseIdeal, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem layer_le : layer m i ≤ baseIdeal m i := by
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [baseIdeal_mk]
  exact Ideal.pow_le_self (Nat.succ_ne_zero i) ((layer_mk m i a).mp hx)

theorem layer_mul : layer m i * baseIdeal m i = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [layer_mk] at hx
  rw [baseIdeal_mk] at hy
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
  exact Ideal.mul_mem_mul hx hy

theorem layer_sq : layer m i ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  exact (Ideal.mul_mono le_rfl (layer_le m i)).trans (layer_mul m i).le

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


def univMat (H : Subgroup (MatGroup n K)) (e : Bool) : Mat n (OH H) :=
  Matrix.of fun i j => gen H (e,i,j)

theorem ev_univ (h : H) (e : Bool) :
    (atPoint (OH H) h).mapMatrix (univMat H e) =
      if e then h.val.val else (h.val⁻¹).val := by
  ext i j
  change (gen H (e,i,j)).val h = _
  rw [gen_eval]
  cases e <;> rfl

theorem univ_inv (H : Subgroup (MatGroup n K)) :
    univMat H true * univMat H false = 1 := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext h
  have hh := congrArg (fun a : Mat n K => a i j)
    (show (atPoint (OH H) h).mapMatrix (univMat H true * univMat H false) =
      (atPoint (OH H) h).mapMatrix (1 : Mat n (OH H)) by
        rw [map_mul,ev_univ,ev_univ,map_one]
        exact h.val.val_inv)
  exact hh

def uni (H : Subgroup (MatGroup n K)) : ST.GroupMatrices n (OH H) :=
  Units.mkOfMulEqOne (univMat H true) (univMat H false) (univ_inv H)

theorem gen_uni (H : Subgroup (MatGroup n K)) (i : Slot n) :
    gen H i = vec (uni H) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

theorem point_uni (H : Subgroup (MatGroup n K)) : Point H (uni H) :=
  point_iff.mpr ⟨AlgHom.id K _,gen_uni H⟩

theorem realize {x : ST.GroupMatrices n R} (hx : Point H x) :
    ∃ f : OH H →ₐ[K] R, Matrix.GeneralLinearGroup.map f.toRingHom (uni H) = x := by
  obtain ⟨f,hf⟩ := point_iff.mp hx
  refine ⟨f,Units.ext ?_⟩
  ext i j
  exact hf (true,i,j)

theorem map_twice {U : Type} [CommRing U] (f : R →+* S) (g : S →+* U)
    (x : ST.GroupMatrices n R) :
    Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f x) =
    Matrix.GeneralLinearGroup.map (g.comp f) x := by
  apply Units.ext
  ext i j
  rfl

theorem lift [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (f : R →ₐ[K] S) (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f))
    {x : ST.GroupMatrices n S} (hx : Point H x) :
    ∃ y : ST.GroupMatrices n R, Point H y ∧ Matrix.GeneralLinearGroup.map f.toRingHom y = x := by
  obtain ⟨g,rfl⟩ := realize hx
  let _ : Algebra.FormallySmooth K (OH H) := smooth_H H hi hc
  let h := Algebra.FormallySmooth.liftOfSurjective g f hf hker
  refine ⟨_,(point_uni H).map h,?_⟩
  rw [map_twice]
  have e : f.comp h = g := Algebra.FormallySmooth.comp_liftOfSurjective g f hf hker
  rw [← e]
  rfl

theorem prod_point {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    {x : ST.GroupMatrices n (∀ i, S i)} (h : ∀ i, Point H
      (Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) x)) : Point H x := by
  intro p hp
  funext i
  have hx := h i p hp
  have e : vec (Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) x) =
      fun b => (Pi.evalAlgHom K S i) (vec x b) :=
    funext (vec_map _ _)
  rw [e, ← MvPolynomial.comp_aeval_apply] at hx
  exact hx

def glProd {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)]
    (v : ∀ i, ST.GroupMatrices n (S i)) : ST.GroupMatrices n (∀ i, S i) :=
  Units.mkOfMulEqOne (Matrix.of fun a b i => (v i).val a b)
    (Matrix.of fun a b i => ((v i)⁻¹).val a b) (by
      ext a b i
      change (Pi.evalRingHom S i).mapMatrix
        ((Matrix.of fun a b i => (v i).val a b : Mat n (∀ i, S i)) *
          (Matrix.of fun a b i => ((v i)⁻¹).val a b : Mat n (∀ i, S i))) a b =
        (Pi.evalRingHom S i).mapMatrix (1 : Mat n (∀ i, S i)) a b
      rw [map_mul,map_one]
      exact congrArg (fun m : Mat n (S i) => m a b) (v i).val_inv)

theorem eval_prod {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)]
    (v : ∀ i, ST.GroupMatrices n (S i)) (i : ι) :
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom S i) (glProd v) = v i := by
  apply Units.ext
  ext a b
  rfl


end
end ST

namespace ST
open Polynomial
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def adDiff (x : Matrix.GeneralLinearGroup (Fin n) K) (R : Type) [CommRing R] [Algebra K R] :
    Module.End K (Matrix (Fin n) (Fin n) R) where
  toFun X := x.val.map (algebraMap K R) * X * (x⁻¹).val.map (algebraMap K R) - X
  map_add' X Y := by rw [mul_add,add_mul]; abel
  map_smul' a X := by
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem adDiff_apply (x : Matrix.GeneralLinearGroup (Fin n) K) (R : Type)
    [CommRing R] [Algebra K R] (X : Matrix (Fin n) (Fin n) R) :
    adDiff x R X = x.val.map (algebraMap K R) * X * (x⁻¹).val.map (algebraMap K R) - X :=
  rfl

theorem evalOnEigen {V : Type} [AddCommGroup V] [Module K V]
    (f g : Module.End K V) (hg : g * f = 1)
    (hx : (⨆ z : K, Module.End.eigenspace f z) = ⊤)
    (s : Finset K) (hs : ∀ z, f.HasEigenvalue z → z ∈ s)
    (A B : Module.End K V) (hab : ∀ z ∈ s, ∀ v : V, v ≠ 0 → f v = z • v →
      g v = z⁻¹ • v → A v = B v) : A = B := by
  have hk : (⊤ : Submodule K V) ≤ LinearMap.ker (A - B) := by
    rw [← hx]
    refine iSup_le fun z v hv => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    by_cases h0 : v = 0
    · simp [h0]
    have hz := hs z (Module.End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨hv,h0⟩)
    have he := Module.End.mem_eigenspace_iff.mp hv
    have eg : z • g v = v := by
      rw [← map_smul,← he,← mul_apply_eq_comp,hg,one_apply_eq_self]
    have hne : z ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using eg.symm)
    exact hab z hz v h0 he (by rw [← eg,inv_smul_smul₀ hne,eg])
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk))

theorem spectral_family {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f g : Module.End K V) (hg : g * f = 1)
    (hx : (⨆ z : K, Module.End.eigenspace f z) = ⊤) :
    ∃ (s : Finset K) (P : K → Module.End K V),
      ∑ z ∈ s, P z = 1 ∧ ∀ z ∈ s, f * P z = z • P z ∧ P z * g = z⁻¹ • P z := by
  classical
  let s := f.finite_hasEigenvalue.toFinset
  have hs : ∀ z, f.HasEigenvalue z → z ∈ s := fun z hz => (Set.Finite.mem_toFinset _).mpr hz
  let P : K → Module.End K V :=
    fun t => aeval f (Lagrange.interpolate s id (fun z => if z = t then 1 else 0))
  have hp (t z : K) (hz : z ∈ s) (v : V) (hv : f v = z • v) :
      P t v = if z = t then v else 0 := by
    have he : (Lagrange.interpolate s id (fun z => if z = t then 1 else 0)).eval z =
        (if z = t then 1 else 0) :=
      Lagrange.eval_interpolate_at_node _ (v:=id) (Set.injOn_id _) hz
    dsimp only [P]
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,he]
    split <;> simp
  refine ⟨s,P,evalOnEigen f g hg hx s hs _ _ ?_,?_⟩
  · intro z hz v _ hv _
    rw [LinearMap.sum_apply,one_apply_eq_self]
    simp [fun t => hp t z hz v hv,hz]
  intro t _
  constructor
  · refine evalOnEigen f g hg hx s hs _ _ ?_
    intro z hz v _ hv _
    rw [mul_apply_eq_comp,LinearMap.smul_apply,hp t z hz v hv]
    split
    · subst t; exact hv
    · simp
  · refine evalOnEigen f g hg hx s hs _ _ ?_
    intro z hz v _ hv eg
    rw [mul_apply_eq_comp,LinearMap.smul_apply,eg,map_smul,hp t z hz v hv]
    split
    · subst t; rfl
    · simp

theorem spectral_matrices (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ (s : Finset K) (P : K → Matrix (Fin n) (Fin n) K),
      ∑ z ∈ s, P z = 1 ∧ ∀ z ∈ s, x.val * P z = z • P z ∧
        P z * (x⁻¹).val = z⁻¹ • P z := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  have hg : e (x⁻¹).val * e x.val = 1 := by rw [←map_mul,show (x⁻¹).val * x.val = 1 from x.inv_val,map_one]
  obtain ⟨s,P,hP,h⟩ := spectral_family (e x.val) (e (x⁻¹).val) hg hx
  refine ⟨s,fun z => e.symm (P z),?_,fun z hz => ?_⟩
  · rw [← map_sum,hP,map_one]
  obtain ⟨h₁,h₂⟩ := h z hz
  constructor
  · exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply,h₁])
  · exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply,h₂])

theorem ad_eigen {R : Type} [CommRing R] [Algebra K R]
    (x : Matrix.GeneralLinearGroup (Fin n) K)
    {a b : K} {A B : Matrix (Fin n) (Fin n) R}
    (hA : x.val.map (algebraMap K R) * A = a • A)
    (hB : B * (x⁻¹).val.map (algebraMap K R) = b • B)
    (X : Matrix (Fin n) (Fin n) R) :
    adDiff x R (A * X * B) = (a*b - 1) • (A * X * B) := by
  rw [adDiff_apply,←mul_assoc,←mul_assoc,hA,mul_assoc _ B,hB,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,sub_smul,one_smul]

theorem ad_inverse (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ p : Polynomial K, ∀ (R : Type) [CommRing R] [Algebra K R]
      (X : Matrix (Fin n) (Fin n) R),
      adDiff x R ((aeval (adDiff x R) p) (adDiff x R X)) = adDiff x R X := by
  classical
  obtain ⟨s,P,hP,hs⟩ := spectral_matrices x hx
  let S := (s ×ˢ s).image (fun t => t.1 * t.2⁻¹ - 1)
  let p : Polynomial K := Lagrange.interpolate S id (fun z => z⁻¹)
  refine ⟨p,?_⟩
  intro R _ _ X
  let φ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) R :=
    (Algebra.ofId K R).mapMatrix
  let D := adDiff x R
  have hsp : (∑ a ∈ s, φ (P a)) = 1 := by rw [←map_sum,hP,map_one]
  have hX : X = ∑ a ∈ s, ∑ b ∈ s, φ (P a) * X * φ (P b) := by
    simp_rw [← Finset.mul_sum,hsp,mul_one]
    rw [← Finset.sum_mul,hsp,one_mul]
  rw [hX]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hA : φ x.val * φ (P a) = a • φ (P a) := by
    rw [←map_mul,(hs a ha).1,map_smul]
  have hB : φ (P b) * φ (x⁻¹).val = b⁻¹ • φ (P b) := by
    rw [←map_mul,(hs b hb).2,map_smul]
  let v := φ (P a) * X * φ (P b)
  let t := a*b⁻¹-1
  have he : D v = t • v := ad_eigen x hA hB X
  have ht : t ∈ S := Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have hp : p.eval t = t⁻¹ :=
    Lagrange.eval_interpolate_at_node _ (v:=id) (Set.injOn_id _) ht
  change D (aeval D p (D v)) = D v
  rw [he,map_smul,Module.End.aeval_apply_of_mem_apply_eq_smul he,hp]
  by_cases h : t = 0
  · simp [h]
  · rw [smul_inv_smul₀ h,he]

end
end ST

namespace ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {R : Type} [CommRing R] [Algebra K R]

def err (x : MatGroup n K) (c : ST.GroupMatrices n R) : ST.GroupMatrices n R :=
  extGL R x * c * (extGL R x)⁻¹ * c⁻¹

theorem small_product (I J : Ideal R) (h : I * J = ⊥)
    {A B : ST.Mat n R} (ha : ∀ i j, A i j ∈ I) (hb : ∀ i j, B i j ∈ J) :
    A * B = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := Ideal.mul_mem_mul (ha i k) (hb k j)
  rwa [h,Ideal.mem_bot] at this

theorem ad_mul_X (x : MatGroup n K) (v : ST.Mat n R) :
    adDiff x R v * (extGL R x).val = (extGL R x).val * v - v * (extGL R x).val := by
  let A := extGL R x
  change (A.val * v * A.inv - v) * A.val = A.val * v - v * A.val
  rw [sub_mul,mul_assoc _ A.inv A.val,A.inv_val,mul_one]

theorem ad_mul_right (x : MatGroup n K) (v : ST.Mat n R) :
    adDiff x R (v * (extGL R x).val) = adDiff x R v * (extGL R x).val := by
  rw [ad_mul_X]
  let A := extGL R x
  change A.val * (v * A.val) * A.inv - v * A.val = A.val * v - v * A.val
  rw [←mul_assoc,mul_assoc _ A.val A.inv,A.val_inv,mul_one]

theorem ad_c (x : MatGroup n K) (I J : Ideal R) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J) :
    adDiff x R c.val = ((err x c).val - 1) * (extGL R x).val := by
  have h := small_product J I hm he hc
  rw [mul_sub,sub_eq_zero] at h
  rw [←h,sub_mul,one_mul]
  let A := extGL R x
  change A.val * c.val * A.inv - c.val = A.val * c.val * A.inv * c.inv * c.val - c.val
  rw [mul_assoc _ c.inv c.val,c.inv_val,mul_one]

theorem err_image (x : MatGroup n K) (I J : Ideal R) (_hJI : J ≤ I) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J) :
    ∃ y, adDiff x R y = (err x c).val - 1 := by
  let A := extGL R x
  refine ⟨c.val * A.inv,?_⟩
  have hh := ad_mul_right x (c.val * A.inv)
  change adDiff x R (c.val * A.inv * A.val) = adDiff x R (c.val * A.inv) * A.val at hh
  rw [mul_assoc _ A.inv A.val,A.inv_val,mul_one,ad_c x I J hm c hc he] at hh
  have h := congrArg (fun V => V * A.inv) hh.symm
  change adDiff x R (c.val * A.inv) * A.val * A.inv =
    ((err x c).val - 1) * A.val * A.inv at h
  rwa [mul_assoc _ A.val A.inv,mul_assoc _ A.val A.inv,A.val_inv,mul_one,mul_one] at h

theorem adjust (x : MatGroup n K) (I J : Ideal R) (hJI : J ≤ I) (hm : J * I = ⊥)
    (c : ST.GroupMatrices n R) (hc : ∀ i j, (c.val - (extGL R x).val) i j ∈ I)
    (he : ∀ i j, ((err x c).val - 1) i j ∈ J)
    (u : ST.GroupMatrices n R) (hu : ∀ i j, (u.val - 1) i j ∈ J)
    (heq : adDiff x R (adDiff x R (u.val - 1)) = (err x c).val - 1) :
    Commute (u * c * u⁻¹) (extGL R x) := by
  let v := u.val - 1
  let A := extGL R x
  have huc : v * c.val = v * A.val := by
    have h := small_product J I hm hu hc
    rwa [mul_sub,sub_eq_zero] at h
  have hcu : c.val * v = A.val * v := by
    have h := small_product I J ((mul_comm ..).trans hm) hc hu
    rwa [sub_mul,sub_eq_zero] at h
  have hv : ∀ i j, v i j ∈ I := fun i j => hJI (hu i j)
  have hvv : v * v = 0 := small_product J I hm hu hv
  have hvw : v * c.val * v = 0 := by
    refine small_product J I hm ?_ hv
    intro i j
    rw [Matrix.mul_apply]
    exact J.sum_mem fun k _ => J.mul_mem_right _ (hu i k)
  have hmat : (u*c*u⁻¹).val = c.val - adDiff x R v * A.val := by
    have hw : (c.val - adDiff x R v * A.val) * u.val = u.val * c.val := by
      have hd : adDiff x R v * A.val = A.val * v - v * A.val := ad_mul_X x v
      have hu1 : u.val = 1 + v := by dsimp only [v]; abel
      rw [hd,←hcu,←huc,hu1,mul_add,add_mul,mul_one,one_mul,
        sub_mul c.val (c.val*v - v*c.val) v,sub_mul (c.val*v) (v*c.val) v,
        mul_assoc c.val v v,hvv,hvw,mul_zero]
      abel
    change u.val * c.val * u.inv = _
    rw [← hw,mul_assoc _ u.val u.inv,u.val_inv,mul_one]
  have hzero : adDiff x R (u*c*u⁻¹).val = 0 := by
    rw [hmat,map_sub,ad_mul_right x,heq]
    exact sub_eq_zero.mpr (ad_c x I J hm c hc he)
  have h := ad_mul_X x (u*c*u⁻¹).val
  rw [hzero,zero_mul,eq_comm,sub_eq_zero] at h
  exact Units.ext h.symm

end
end ST

namespace ST
open Polynomial

variable {K : Type} [Field K] {n : ℕ}

theorem inv_closed {V : Type} [AddCommGroup V] [Module K V]
    (D : Module.End K V) (P : V → Prop)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ t : K, ∀ v, P v → P (t • v))
    (hD : ∀ v, P v → P (D v)) (p : Polynomial K) (v : V) (hv : P v) :
    P (aeval D p v) := by
  refine p.induction_on ?_ ?_ ?_
  · intro a
    rw [aeval_C,Module.algebraMap_end_apply]
    exact hs _ _ hv
  · intro a b h1 h2
    rw [map_add,LinearMap.add_apply]
    exact ha _ _ h1 h2
  · intro m a he
    rw [mul_comm,pow_succ',mul_assoc,map_mul,mul_apply_eq_comp,mul_comm,aeval_X]
    exact hD _ he

set_option maxHeartbeats 1200000 in
theorem centralizer (x : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    {B : Type} [CommRing B] [Algebra K B] (c : Matrix.GeneralLinearGroup (Fin n) B)
    (hc : Commute c.val (x.val.map (algebraMap K B)))
    (M : Ideal B) (hm : ∀ i j, c.val i j - algebraMap K B (x.val i j) ∈ M)
    (hu : ∀ a ∈ M, IsUnit (1+a))
    {F : Type} [Field F] [Algebra K F] (f : B →ₐ[K] F)
    (z : Matrix (Fin n) (Fin n) F) (hz : Commute z (c.val.map f)) :
    Commute z (x.val.map (algebraMap K F)) := by
  classical
  let : Algebra B F := f.toRingHom.toAlgebra
  let φ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) F :=
    (Algebra.ofId K F).mapMatrix
  let A := φ x.val
  let U := φ (x⁻¹).val
  let C := c.val.map f
  have hAU : A * U = 1 := by
    dsimp only [A,U]
    rw [←map_mul,show x.val * (x⁻¹).val = 1 from x.val_inv,map_one]
  have hUA : U * A = 1 := by
    dsimp only [A,U]
    rw [←map_mul,show (x⁻¹).val * x.val = 1 from x.inv_val,map_one]
  have hA : Commute A C := by
    have he : f.mapMatrix (x.val.map (algebraMap K B)) = A := by
      ext i j
      exact f.commutes (x.val i j)
    rw [← he]
    exact hc.symm.map f.mapMatrix
  have hU : Commute U C := by
    change U*C = C*U
    calc U*C = U*C*(A*U) := by rw [hAU,mul_one]
         _ = C*U := by rw [←mul_assoc,mul_assoc U C A,←hA.eq,←mul_assoc U A C,hUA,one_mul]
  let D := adDiff x F
  let w := D z
  have stable (a : Matrix (Fin n) (Fin n) F) (ha : Commute a C) : Commute (D a) C :=
    ((hA.mul_left ha).mul_left hU).sub_left ha
  obtain ⟨p,hp⟩ := ad_inverse x hx
  let v := aeval D p w
  have hd : D v = w := hp F z
  have hv : Commute v C :=
    inv_closed D (fun a => Commute a C) (fun _ _ h1 h2 => h1.add_left h2)
      (fun t _ h => h.smul_left t) stable p w (stable z hz)
  let E : Submodule B F := Submodule.span B (Set.range (fun ij : Fin n × Fin n => w ij.1 ij.2))
  let inside (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) := ∀ i j, a i j ∈ J
  have hw : inside E w := fun i j => Submodule.subset_span ⟨(i,j),rfl⟩
  have left (J : Submodule B F) (u : K) (t : F) (ht : t ∈ J) :
      algebraMap K F u * t ∈ J := by
    rw [←f.commutes]
    exact J.smul_mem (algebraMap K B u) ht
  have lmul (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) (h : inside J a) :
      inside J (A * a) := by
    intro i j
    rw [Matrix.mul_apply]
    exact J.sum_mem fun k _ => left J (x.val i k) _ (h k j)
  have rmul (J : Submodule B F) (a : Matrix (Fin n) (Fin n) F) (h : inside J a) :
      inside J (a * U) := by
    intro i j
    rw [Matrix.mul_apply]
    refine J.sum_mem fun k _ => ?_
    rw [mul_comm]
    exact left J ((x⁻¹).val k j) _ (h i k)
  have hvE : inside E v := by
    refine inv_closed D (inside E) ?_ ?_ ?_ p w hw
    · intro a b h₁ h₂ i j
      exact E.add_mem (h₁ i j) (h₂ i j)
    · intro t a h i j
      change t • a i j ∈ E
      rw [Algebra.smul_def]
      exact left E t _ (h i j)
    · intro a h i j
      exact E.sub_mem (rmul E _ (lmul E _ h) i j) (h i j)
  have diff (i j : Fin n) (t : F) (ht : t ∈ E) : (A-C) i j * t ∈ M • E := by
    have he : (A-C) i j = f (algebraMap K B (x.val i j) - c.val i j) := by
      rw [map_sub,f.commutes]
      rfl
    rw [he]
    have hm' : algebraMap K B (x.val i j) - c.val i j ∈ M := by
      rw [←neg_sub]
      exact M.neg_mem (hm i j)
    exact Submodule.smul_mem_smul hm' ht
  have hwE : inside (M • E) w := by
    have comm : inside (M • E) ((A-C)*v - v*(A-C)) := by
      intro i j
      rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
      refine (M • E).sub_mem ((M • E).sum_mem fun k _ => diff i k _ (hvE k j))
        ((M • E).sum_mem fun k _ => ?_)
      rw [mul_comm]
      exact diff k j _ (hvE i k)
    have hw' : w = ((A-C)*v - v*(A-C))*U := by
      rw [sub_mul A C v,mul_sub v A C,hv.eq,sub_sub_sub_cancel_right,sub_mul,mul_assoc v A U,hAU,mul_one]
      exact hd.symm
    rw [hw']
    exact rmul (M • E) _ comm
  have he : E = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson M E
      (Submodule.fg_span (Set.finite_range _)) (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨ij,rfl⟩
      exact hwE _ _
    · intro a ha
      rw [Ring.mem_jacobson_iff]
      intro b
      rw [add_comm]
      exact hu _ (M.mul_mem_right b ha)
  have hw0 : w = 0 := by
    ext i j
    have := hw i j
    rw [he,Submodule.mem_bot] at this
    exact this
  have hj : A*z*U = z := sub_eq_zero.mp hw0
  have hfin := congrArg (fun t => t*A) hj
  change z*A = A*z
  simpa only [mul_assoc (A*z) U A,hUA,mul_one] using hfin.symm

end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {R : Type} [CommRing R] [Algebra K R]

theorem small_mul (J : Ideal R) (hJ : J^2 = ⊥) {u v : R}
    (hu : u ∈ J) (hv : v ∈ J) : u * v = 0 := by
  have h := Ideal.mul_mem_mul hu hv
  rwa [← pow_two,hJ,Ideal.mem_bot] at h

theorem interpolate (J : Ideal R) (hJ : J^2 = ⊥) {ι : Type} (a : R)
    {x y z : ι → R} (h : ∀ i, z i = x i + a * (y i - x i))
    (hd : ∀ i, y i - x i ∈ J) (p : MvPolynomial ι K) :
    aeval z p = aeval x p + a * (aeval y p - aeval x p) ∧ aeval y p - aeval x p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq =>
    simp only [map_add,hp.1,hq.1]
    refine ⟨by ring,?_⟩
    convert J.add_mem hp.2 hq.2 using 1
    ring
  | mul_X p i hp =>
    simp only [map_mul,aeval_X,h i,hp.1]
    refine ⟨?_,?_⟩
    · have hz := small_mul J hJ hp.2 (hd i)
      linear_combination (a^2-a)*hz
    · convert J.add_mem (J.mul_mem_left (y i) hp.2)
        (J.mul_mem_left (aeval x p) (hd i)) using 1
      ring

theorem scale_point (J : Ideal R) (hJ : J^2 = ⊥) {g : ST.GroupMatrices n R} (hg : Point H g)
    (hd : ∀ i j, (g.val - 1) i j ∈ J) (a : K) :
    ∃ h : ST.GroupMatrices n R, Point H h ∧ h.val - 1 = a • (g.val - 1) := by
  let D := g.val - 1
  have hDD : D * D = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => small_mul J hJ (hd i t) (hd t j)
  have hi : (g⁻¹).val = 1 - D := by
    apply Units.inv_eq_of_mul_eq_one_right
    have he : g.val = 1 + D := by dsimp [D]; abel
    rw [he, add_mul, one_mul, mul_sub, mul_one, hDD]
    abel
  let M := a • D
  have hM : M * M = 0 := by
    dsimp only [M]
    rw [smul_mul_assoc,mul_smul_comm,hDD,smul_zero,smul_zero]
  let v : ST.GroupMatrices n R :=
    ⟨1+M,1-M,by rw [add_mul,one_mul,mul_sub,mul_one,hM]; abel,
      by rw [sub_mul,one_mul,mul_add,mul_one,hM]; abel⟩
  refine ⟨v,?_,?_⟩
  · intro p hp
    have h0 := Point.one (H := H) (R := R) p hp
    have e : ∀ i, vec v i = vec (1 : ST.GroupMatrices n R) i +
        algebraMap K R a * (vec g i - vec (1 : ST.GroupMatrices n R) i) := by
      rintro ⟨b,i,j⟩
      cases b
      · change (1-M) i j = (1 : ST.Mat n R) i j +
          algebraMap K R a * ((g⁻¹).val i j - (1 : ST.Mat n R) i j)
        rw [hi,Matrix.sub_apply,Matrix.sub_apply]
        simp only [M,Matrix.smul_apply]
        rw [Algebra.smul_def]
        ring
      · change (1+M) i j = (1 : ST.Mat n R) i j +
          algebraMap K R a * (g.val i j - (1 : ST.Mat n R) i j)
        simp only [M,D,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply]
        rw [Algebra.smul_def]
    have he : ∀ i, vec g i - vec (1 : ST.GroupMatrices n R) i ∈ J := by
      rintro ⟨b,i,j⟩
      cases b
      · change (g⁻¹).val i j - (1 : ST.Mat n R) i j ∈ J
        rw [hi,Matrix.sub_apply]
        convert J.neg_mem (hd i j) using 1
        unfold D
        abel
      · exact hd i j
    rw [(interpolate J hJ _ e he p).1,hg p hp,h0]
    ring
  · change (1+M)-1=M
    abel

end
end ST

namespace ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Polynomial
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {R : Type} [CommRing R] [Algebra K R]

theorem jmul_zero (J : Ideal R) (hJ : J^2 = ⊥)
    {X Y : ST.Mat n R} (hX : ∀ i j, X i j ∈ J) (hY : ∀ i j, Y i j ∈ J) :
    X * Y = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun t _ => small_mul J hJ (hX i t) (hY t j)

def smallSpace (H : Subgroup (MatGroup n K)) (J : Ideal R) (hJ : J^2 = ⊥) :
    Submodule K (ST.Mat n R) := by
  let L : Set (ST.Mat n R) := {D | (∀ i j, D i j ∈ J) ∧ ∃ g : ST.GroupMatrices n R, Point H g ∧ g.val - 1 = D}
  have zeroL : L.Nonempty := ⟨0,by simp,1,Point.one,sub_self _⟩
  have addL : ∀ X Y : ST.Mat n R, X ∈ L → Y ∈ L → X + Y ∈ L := by
    rintro X Y ⟨hX,g,hg,rfl⟩ ⟨hY,u,hu,rfl⟩
    refine ⟨fun i j => J.add_mem (hX i j) (hY i j),g*u,hg.mul hu,?_⟩
    have e := jmul_zero J hJ hX hY
    rw [sub_mul,mul_sub,mul_one,one_mul] at e
    rw [Units.val_mul]
    exact sub_eq_zero.mp (by convert e using 1; abel)
  have smulL : ∀ (a : K) (X : ST.Mat n R), X ∈ L → a • X ∈ L := by
    rintro a X ⟨hX,g,hg,rfl⟩
    refine ⟨?_,scale_point J hJ hg hX a⟩
    intro i j
    rw [Matrix.smul_apply,Algebra.smul_def]
    exact J.mul_mem_left _ (hX i j)
  exact Submodule.ofLinearComb L zeroL fun X hX Y hY a b =>
    addL _ _ (smulL a X hX) (smulL b Y hY)

theorem conj_small (J : Ideal R) (x : ST.GroupMatrices n R) {Y : ST.Mat n R}
    (hY : ∀ i j, Y i j ∈ J) : ∀ i j, (x.val * Y * (x⁻¹).val) i j ∈ J := by
  intro i j
  rw [Matrix.mul_apply]
  refine J.sum_mem fun b _ => J.mul_mem_right _ ?_
  rw [Matrix.mul_apply]
  exact J.sum_mem fun c _ => J.mul_mem_left _ (hY c b)

theorem small_stable (x : MatGroup n K) (hx : x ∈ H) (J : Ideal R) (hJ : J^2 = ⊥) :
    smallSpace H J hJ ≤ (smallSpace H J hJ).comap (adDiff x R) := by
  let L := smallSpace H J hJ
  let w := extGL R x
  have hw : Point H w := Point.const hx
  intro X hX
  change adDiff x R X ∈ L
  change w.val * X * (w⁻¹).val - X ∈ L
  refine L.sub_mem ?_ hX
  obtain ⟨hd,g,hg,he⟩ := hX
  refine ⟨conj_small J w hd,w*g*w⁻¹,(hw.mul hg).mul hw.inv,?_⟩
  rw [← he,Units.val_mul,Units.val_mul,mul_sub,mul_one,sub_mul]
  rw [show w.val * (w⁻¹).val = 1 from w.val_inv]

theorem correction (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (J : Ideal R) (hJ : J^2 = ⊥) (g : ST.GroupMatrices n R) (hg : Point H g)
    (hd : ∀ i j, (g.val-1) i j ∈ J) (him : ∃ y, adDiff x R y = g.val - 1) :
    ∃ u : ST.GroupMatrices n R, Point H u ∧ (∀ i j, (u.val-1) i j ∈ J) ∧
      adDiff x R (adDiff x R (u.val - 1)) = g.val - 1 := by
  let D := adDiff x R
  obtain ⟨p,hp⟩ := ad_inverse x hs
  let P := aeval D p
  let L := smallSpace H J hJ
  have hL : L ≤ L.comap D := small_stable x hx J hJ
  have hD : LinearMap.range D ≤ (LinearMap.range D).comap D := fun v _ => ⟨v,rfl⟩
  have h0 : g.val - 1 ∈ L := ⟨hd,g,hg,rfl⟩
  have h₁ : P (g.val - 1) ∈ L := aeval_apply_smul_mem_of_le_comap h0 p D hL
  have h₂ : P (P (g.val - 1)) ∈ L := aeval_apply_smul_mem_of_le_comap h₁ p D hL
  have back (y : ST.Mat n R) (hy : y ∈ LinearMap.range D) : D (P y) = y := by
    obtain ⟨v,rfl⟩ := hy
    exact hp R v
  have hm : g.val - 1 ∈ LinearMap.range D := him
  have hm' : P (g.val - 1) ∈ LinearMap.range D := aeval_apply_smul_mem_of_le_comap hm p D hD
  obtain ⟨h₀,u,hu,he⟩ := h₂
  refine ⟨u,hu,he.symm ▸ h₀,?_⟩
  change D (D (u.val - 1)) = _
  rw [he,back _ hm',back _ hm]

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


theorem diff_ker_iff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x y : ST.GroupMatrices n A) :
    (∀ i j, (x.val - y.val) i j ∈ RingHom.ker f) ↔
      Matrix.GeneralLinearGroup.map f x = Matrix.GeneralLinearGroup.map f y := by
  simp only [Matrix.sub_apply, RingHom.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h
    apply Units.ext
    apply Matrix.ext
    exact h
  · intro h i j
    exact congrArg (fun z : ST.GroupMatrices n B => z.val i j) h

section step
variable {A : Type} [CommRing A] [Algebra K A]

def down (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+2) →ₐ[K] A ⧸ m^(i+1) :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := m) (show i+1 ≤ i+2 by omega))

def residue (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+1) →ₐ[K] A ⧸ m :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_self (Nat.succ_ne_zero i))

theorem project_comp (m : Ideal A) (i : ℕ) (y : ST.GroupMatrices n (A ⧸ m^(i+2))) :
    Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom y =
      Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
        (Matrix.GeneralLinearGroup.map (down K m i).toRingHom y) := by
  rw [map_twice]
  have h : (residue K m i).toRingHom.comp (down K m i).toRingHom =
      (residue K m (i+1)).toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [h]

set_option maxHeartbeats 1600000 in
theorem correct_jet (m : Ideal A) (i : ℕ) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (c : ST.GroupMatrices n (A ⧸ m^(i+2))) (hp : Point H c)
    (hb : Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
      (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) = extGL _ x)
    (hd : Commute (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) (extGL _ x)) :
    ∃ u : ST.GroupMatrices n (A ⧸ m^(i+2)), Point H u ∧ Commute (u*c*u⁻¹) (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom (u*c*u⁻¹) = extGL _ x := by
  let I := baseIdeal m i
  let J := layer m i
  have hc : ∀ a b, (c.val - (extGL (A ⧸ m^(i+2)) x).val) a b ∈ I := by
    apply (diff_ker_iff (residue K m (i+1)).toRingHom c _).mpr
    rw [map_extGL,project_comp,hb]
  have he : ∀ a b, ((err x c).val - 1) a b ∈ J := by
    apply (diff_ker_iff (down K m i).toRingHom (err x c) 1).mpr
    unfold err
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one,← hd.eq]
    group
  have hX : Point H (extGL (A ⧸ m^(i+2)) x) := Point.const hx
  have hh : Point H (err x c) := ((hX.mul hp).mul hX.inv).mul hp.inv
  have im := err_image x I J (layer_le m i) (layer_mul m i) c hc he
  obtain ⟨u,hu,huJ,heq⟩ := correction x hx hs J (layer_sq m i) _ hh he im
  have hu0 : Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 := by
    rw [← map_one (Matrix.GeneralLinearGroup.map (down K m i).toRingHom)]
    exact (diff_ker_iff _ _ _).mp huJ
  refine ⟨u,hu,adjust x I J (layer_le m i) (layer_mul m i) c hc he u huJ heq,?_⟩
  rw [project_comp]
  simp only [map_mul,map_inv,hu0,one_mul,inv_one,mul_one,hb]

set_option maxHeartbeats 2200000 in
theorem finiteJet [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (m : Ideal A) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : ST.GroupMatrices n A) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) y = extGL _ x) :
    ∀ i : ℕ, ∃ u : ST.GroupMatrices n (A ⧸ m^(i+1)), Point H u ∧
      ∀ c : ST.GroupMatrices n (A ⧸ m^(i+1)),
      c = u * Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * u⁻¹ →
      Commute c (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m i).toRingHom c = extGL _ x := by
  intro i
  induction i with
  | zero =>
    refine ⟨1,Point.one,?_⟩
    intro c e
    rw [one_mul,inv_one,mul_one] at e
    have h : ∀ j : ℕ, m^j = m →
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^j)) y = extGL _ x := by
      intro j hj
      rw [hj]
      exact h0
    rw [e,h 1 (pow_one _)]
    exact ⟨Commute.refl _,map_extGL _ _⟩
  | succ i ih =>
    obtain ⟨v,hv,hvc⟩ := ih
    have fs : Function.Surjective (down K m i) :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := m) (show i+1 ≤ i+2 by omega))
    obtain ⟨w,hw,hew⟩ :=
      ST.lift hi hc (down K m i) fs (show IsNilpotent (RingHom.ker (down K m i)) from
        ⟨2,layer_sq m i⟩) hv
    let Y := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+2))) y
    let z := w * Y * w⁻¹
    have hz : Point H z :=
      (hw.mul (hy.map (Ideal.Quotient.mkₐ K (m^(i+2))))).mul hw.inv
    have hdown : Matrix.GeneralLinearGroup.map (down K m i).toRingHom z =
        v * Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * v⁻¹ := by
      dsimp only [z,Y]
      rw [map_mul,map_mul,map_inv,hew,map_twice]
      rfl
    obtain ⟨hcom,hbase⟩ := hvc _ hdown
    obtain ⟨u,hu,hu₁,hu₂⟩ := correct_jet m i x hx hs z hz hbase hcom
    refine ⟨u*w,hu.mul hw,?_⟩
    rintro c rfl
    have eq : u*w*Y*(u*w)⁻¹ = u*z*u⁻¹ := by simp [z,mul_assoc]
    change Commute (u*w*Y*(u*w)⁻¹) _ ∧ Matrix.GeneralLinearGroup.map _ (u*w*Y*(u*w)⁻¹) = _
    rw [eq]
    exact ⟨hu₁,hu₂⟩

end step

end
end ST

/- SPDX-License-Identifier: Apache-2.0
   Specialization to the ground field, using the finite-type residue
   field argument in PureInnerClassFiniteness.ReductiveGroups. -/
namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}

theorem fieldPoint (K : Type) [Field K] [IsAlgClosed K] (A : Type)
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [Nontrivial A] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩

theorem extGL_self (x : MatGroup n K) : extGL K x = x := by
  apply Units.ext
  ext i j
  rfl

theorem descend [IsAlgClosed K] (hc : ZClosed H) (x y : MatGroup n K)
    {F : Type} [Field F] [Algebra K F] (g : ST.GroupMatrices n F) (hg : Point H g)
    (hz : Commute (g * extGL F x * g⁻¹) (extGL F y)) :
    ∃ h : H, Commute (h.val * x * h.val⁻¹) y := by
  obtain ⟨φ,hφ⟩ := point_iff.mp hg
  let S := φ.range
  have : Algebra.FiniteType K (OH H) := finiteCoord H
  have : Algebra.FiniteType K S := Algebra.FiniteType.of_surjective
    φ.rangeRestrict φ.rangeRestrict_surjective
  let e : S →ₐ[K] F := S.val
  let P : Mat n S := Matrix.of fun i j => φ.rangeRestrict (gen H (true,i,j))
  let Q : Mat n S := Matrix.of fun i j => φ.rangeRestrict (gen H (false,i,j))
  let E : Mat n S →+* Mat n F := e.toRingHom.mapMatrix
  have hE : Function.Injective E := Matrix.map_injective (f := (e : S → F)) Subtype.val_injective
  have hP : E P = g.val := by
    ext i j
    exact hφ (true,i,j)
  have hQ : E Q = (g⁻¹).val := by
    ext i j
    exact hφ (false,i,j)
  let z : ST.GroupMatrices n S := ⟨P,Q,by
    apply hE
    rw [map_mul,hP,hQ,map_one]
    exact g.val_inv,by
    apply hE
    rw [map_mul,hP,hQ,map_one]
    exact g.inv_val⟩
  have hzS : Point H z := by
    refine point_iff.mpr ⟨φ.rangeRestrict,?_⟩
    rintro ⟨b,i,j⟩
    cases b <;> rfl
  let T : ST.GroupMatrices n S →* ST.GroupMatrices n F := Matrix.GeneralLinearGroup.map e.toRingHom
  have he : T z = g := Units.ext hP
  have ti : Function.Injective T := by
    intro a b hab
    exact Units.ext (hE (congrArg Units.val hab))
  have co : Commute (z * extGL S x * z⁻¹) (extGL S y) := by
    apply ti
    have hx : T (extGL S x) = extGL F x := map_extGL e x
    have hy : T (extGL S y) = extGL F y := map_extGL e y
    simp only [map_mul,map_inv,he,hx,hy]
    exact hz.eq
  obtain ⟨ψ⟩ := fieldPoint K S
  refine ⟨⟨_,(hzS.map ψ).ofField hc⟩,?_⟩
  have h := co.map (Matrix.GeneralLinearGroup.map ψ.toRingHom)
  rw [map_mul,map_mul,map_inv,map_extGL,map_extGL,extGL_self,extGL_self] at h
  exact h

end
end ST

namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

def residueIdeal {A : Type} [CommRing A] (m : Ideal A) : Ideal (JetProd m) :=
  ⨅ i : ℕ, RingHom.ker ((Ideal.Quotient.factor
    (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i))).comp
      (Pi.evalRingHom (fun i : ℕ => A ⧸ m^(i+1)) i))

theorem mem_residueIdeal {A : Type} [CommRing A] (m : Ideal A) (j : JetProd m) :
    j ∈ residueIdeal m ↔ ∀ i, Ideal.Quotient.factor
      (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i)) (j i) = 0 := by
  rw [residueIdeal, Ideal.mem_iInf]
  rfl

theorem residue_unit {A : Type} [CommRing A] (m : Ideal A) :
    ∀ a ∈ residueIdeal m, IsUnit (1+a) :=
  fun a ha => jet_radical m a ((mem_residueIdeal m a).mp ha)

theorem pack {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
    {A : Type} [CommRing A] [Algebra K A] (m : Ideal A) (x : MatGroup n K) (y : ST.GroupMatrices n A)
    (h : ∀ i : ℕ, ∃ u : ST.GroupMatrices n (A ⧸ m^(i+1)), Point H u ∧
      ∀ c : ST.GroupMatrices n (A ⧸ m^(i+1)), c = u *
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y * u⁻¹ →
        Commute c (extGL _ x) ∧ Matrix.GeneralLinearGroup.map
          (Ideal.Quotient.factor (Ideal.pow_le_self (I:=m) (Nat.succ_ne_zero i))) c = extGL _ x) :
    ∃ u : ST.GroupMatrices n (JetProd m), Point H u ∧ ∀ c : ST.GroupMatrices n (JetProd m),
      c = u * Matrix.GeneralLinearGroup.map (embedJets K m).toRingHom y * u⁻¹ →
        Commute c (extGL _ x) ∧ ∀ i j, (c.val - (extGL (JetProd m) x).val) i j ∈ residueIdeal m := by
  choose v hv ht using h
  let S := fun i : ℕ => A ⧸ m^(i+1)
  let e := fun i : ℕ => Pi.evalRingHom S i
  let T := fun i : ℕ => Matrix.GeneralLinearGroup.map (n := Fin n) (e i)
  let f := fun i : ℕ => Ideal.Quotient.factor (Ideal.pow_le_self (I:=m) (Nat.succ_ne_zero i))
  have hx (i : ℕ) : T i (extGL (JetProd m) x) = extGL (S i) x :=
    map_extGL (Pi.evalAlgHom K S i) x
  have hx' (i : ℕ) : Matrix.GeneralLinearGroup.map (f i) (extGL (S i) x) =
      extGL (A ⧸ m) x := by
    apply Units.ext
    ext a b
    exact Ideal.Quotient.factor_mk (Ideal.pow_le_self (I := m) (Nat.succ_ne_zero i))
      (algebraMap K A (x.val a b))
  refine ⟨glProd v,prod_point (S := S) ?_,?_⟩
  · intro i
    rw [eval_prod]
    exact hv i
  intro c hc
  have comp (i : ℕ) :
      Commute (T i c) (extGL (S i) x) ∧
      Matrix.GeneralLinearGroup.map (f i) (T i c) = extGL (A ⧸ m) x := by
    apply ht i
    rw [hc,map_mul,map_mul,map_inv,show T i (glProd v) = v i from eval_prod v i]
    have hy : T i (Matrix.GeneralLinearGroup.map (embedJets K m).toRingHom y) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y := by
      rw [show T i = Matrix.GeneralLinearGroup.map (n := Fin n) (e i) from rfl,map_twice]
      apply Units.ext
      ext a b
      rfl
    rw [hy]
  constructor
  · apply Units.ext
    ext a b i
    have he : T i (c * extGL (JetProd m) x) = T i (extGL (JetProd m) x * c) := by
      rw [map_mul,map_mul,hx]
      exact (comp i).1.eq
    exact congrArg (fun u : ST.GroupMatrices n (S i) => u.val a b) he
  · intro a b
    rw [mem_residueIdeal]
    intro i
    have he : Matrix.GeneralLinearGroup.map (f i) (T i c) =
        Matrix.GeneralLinearGroup.map (f i) (T i (extGL (JetProd m) x)) := by
      rw [hx,hx',(comp i).2]
    change f i (c.val a b i - (extGL (JetProd m) x).val a b i) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun u : ST.GroupMatrices n (A ⧸ m) => u.val a b) he

end
end ST

/- SPDX-License-Identifier: Apache-2.0
   The coefficient argument uses PI.CQ.char_independent as in
   PureInnerClassFiniteness.Representations. -/
namespace ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Finset
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
  {H : Subgroup (MatGroup n K)}
theorem separate (s : Finset (Weight r)) :
    ∃ t : SplitPoints r K, Set.InjOn (fun a => (wtEval a t : K)) (s : Set (Weight r)) := by
  classical
  let d := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let l (a : Weight r) : MvPolynomial (Fin r) ℤ :=
    ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have ev (a b : Weight r) : MvPolynomial.eval b (l a) = pairing a b := by
    simp [l,pairing]
  have li : Function.Injective l := by
    intro a b he
    funext i
    have eq := congrArg (MvPolynomial.eval (Pi.single i (1:ℤ))) he
    rw [ev,ev] at eq
    simpa [pairing,Pi.single_apply] using eq
  obtain ⟨b,hb⟩ : ∃ b : Weight r, ∀ p ∈ d, pairing p.1 b ≠ pairing p.2 b := by
    by_contra! bad
    have hz : ∏ p ∈ d, (l p.1 - l p.2) = 0 := by
      apply MvPolynomial.funext
      intro b
      obtain ⟨p,hp,h⟩ := bad b
      rw [map_zero,map_prod]
      exact prod_eq_zero hp (by rw [map_sub,ev,ev,h,sub_self])
    exact (prod_ne_zero_iff.mpr (fun p hp =>
      sub_ne_zero.mpr (li.ne (mem_filter.mp hp).2))) hz
  let f := fun p : Weight r × Weight r => pairing p.1 b - pairing p.2 b
  have hn : (∏ p ∈ d, f p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (hb p hp)
  obtain ⟨z,hz⟩ : ∃ z : Kˣ, z ^ (∏ p ∈ d, f p) ≠ z ^ (0:ℤ) := by
    by_contra! h
    exact hn (PI.CQ.zpow_unique h)
  refine ⟨coEval b z,?_⟩
  intro a ha c hc eq
  have he : wtEval a (coEval b z) = wtEval c (coEval b z) := Units.ext eq
  rw [eval_pair,eval_pair] at he
  by_contra h
  have hp : (a,c) ∈ d := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,h⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem f hp
  apply hz
  rw [hm,zpow_mul,zpow_zero]
  have hw : z ^ f (a,c) = 1 := by
    dsimp only [f]
    rw [zpow_sub,he,mul_inv_cancel]
  rw [hw,one_zpow]

abbrev WeightMatrix (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K
abbrev ev (a : Weight r) (t : SplitPoints r K) : K := (wtEval a t : K)

theorem coeffs (s : Finset (Weight r)) (A B : Weight r → WeightMatrix n K)
    (h : ∀ t : SplitPoints r K,
      ∑ a ∈ s, ev a t • A a = ∑ a ∈ s, ev a t • B a) :
    ∀ a ∈ s, A a = B a := by
  intro a ha
  apply Matrix.ext
  intro i j
  let c := fun b => A b i j - B b i j
  have he : ∑ b ∈ s, c b • (fun t : SplitPoints r K => ev b t) = 0 := by
    funext t
    have hx := congrArg (fun M : WeightMatrix n K => M i j) (h t)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← sub_eq_zero,← Finset.sum_sub_distrib] at hx
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hx
    dsimp only [c]
    ring
  have hi : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  exact sub_eq_zero.mp (linearIndependent_iff'.mp hi s c he a ha)

theorem decompose (T : TorusChart r H) :
    ∃ s : Finset (Weight r), ∃ A : Weight r → WeightMatrix n K,
      (∑ a ∈ s, A a) = 1 ∧
      ∀ t : SplitPoints r K, ∀ a ∈ s, (T.t t).val * A a = ev a t • A a ∧
        A a * (T.t t).val = ev a t • A a := by
  classical
  choose S c h using T.regular
  let s := (univ : Finset (Fin n × Fin n)).biUnion (fun p => S p.1 p.2)
  let A := fun a : Weight r => Matrix.of fun i j =>
    if a ∈ S i j then c i j a else 0
  have ht (t : SplitPoints r K) : (T.t t).val = ∑ a ∈ s, ev a t • A a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    refine (h i j t).trans ?_
    have hsub : S i j ⊆ s := fun b hb =>
      mem_biUnion.mpr ⟨(i,j),mem_univ _,hb⟩
    symm
    refine (sum_subset hsub ?_).symm.trans ?_
    · intro b _ hb
      simp [A,hb]
    · refine sum_congr rfl fun b hb => ?_
      simp [A,hb,ev,mul_comm]
  refine ⟨s,A,?_,?_⟩
  · simpa [ev,wtEval] using (ht 1).symm
  intro t
  have aux (u : SplitPoints r K) :
      (T.t (t*u)).val = ∑ a ∈ s, ev a u • (ev a t • A a) := by
    rw [ht]
    refine sum_congr rfl fun a _ => ?_
    simp only [ev,wtEval,Pi.mul_apply,mul_zpow,prod_mul_distrib,Units.val_mul,smul_smul]
    rw [mul_comm]
  have l : ∀ a ∈ s, (T.t t).val * A a = ev a t • A a := by
    apply coeffs s (fun a => (T.t t).val * A a) (fun a => ev a t • A a)
    intro u
    rw [← aux,map_mul,Units.val_mul,ht u,Finset.mul_sum]
    simp only [mul_smul_comm]
  have r' : ∀ a ∈ s, A a * (T.t t).val = ev a t • A a := by
    apply coeffs s (fun a => A a * (T.t t).val) (fun a => ev a t • A a)
    intro u
    rw [← aux,mul_comm t u,map_mul,Units.val_mul,ht u,Finset.sum_mul]
    simp only [smul_mul_assoc]
  exact fun a ha => ⟨l a ha,r' a ha⟩

theorem reg_element (T : TorusChart r H) :
    ∃ t : SplitPoints r K, ∀ g ∈ H, g * T.t t = T.t t * g → g ∈ T.t.range := by
  classical
  obtain ⟨s,A,hA,hw⟩ := decompose T
  obtain ⟨t,ht⟩ := separate (K := K) s
  refine ⟨t,?_⟩
  intro g hg h
  have hg' : g.val * (T.t t).val = (T.t t).val * g.val := congrArg Units.val h
  have hz (a) (ha : a ∈ s) (b) (hb : b ∈ s) (ne : b ≠ a) :
      A b * (g.val * A a) = 0 := by
    have he : ev b t • (A b * (g.val * A a)) = ev a t • (A b * (g.val * A a)) := by
      calc
        _ = (A b * (T.t t).val) * (g.val * A a) := by
          rw [(hw t b hb).2,smul_mul_assoc]
        _ = A b * (g.val * ((T.t t).val * A a)) := by
          rw [mul_assoc,← mul_assoc (T.t t).val,← hg',mul_assoc g.val]
        _ = _ := by rw [(hw t a ha).1,mul_smul_comm,mul_smul_comm]
    have hne : ev b t ≠ ev a t := fun heq => ne (ht hb ha heq)
    have hz' : (ev b t - ev a t) • (A b * (g.val * A a)) = 0 := by
      rw [sub_smul,he,sub_self]
    exact (smul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hne)
  apply T.maximal g hg
  intro u
  apply Units.ext
  change g.val * (T.t u).val = (T.t u).val * g.val
  have hc (a) (ha : a ∈ s) : A a * (g.val * A a) = g.val * A a := by
    conv => rhs; rw [← one_mul (g.val * A a),← hA,sum_mul,sum_eq_single_of_mem a ha (hz a ha)]
  have he (a) (ha : a ∈ s) :
      (g.val * (T.t u).val) * A a = ((T.t u).val * g.val) * A a := by
    rw [mul_assoc,mul_assoc (T.t u).val,(hw u a ha).1,mul_smul_comm]
    symm
    calc
      _ = (T.t u).val * (A a * (g.val * A a)) := by rw [hc a ha]
      _ = _ := by rw [← mul_assoc,(hw u a ha).1,smul_mul_assoc,hc a ha]
  have hsum := Finset.sum_congr rfl he
  rwa [← Finset.mul_sum,← Finset.mul_sum,hA,mul_one,mul_one] at hsum

theorem torus_semisimple (T : TorusChart r H) (x : H)
    (h : ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩) :
    (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ := by
  classical
  obtain ⟨g,t,he⟩ := h
  obtain ⟨s,A,hA,hw⟩ := decompose T
  have he' : x.val * g.val⁻¹ = g.val⁻¹ * T.t t := by
    have h' : g.val * x.val * g.val⁻¹ = T.t t := congrArg Subtype.val he
    rw [← h',mul_assoc g.val,inv_mul_cancel_left]
  have hc : x.val.val * (g.val⁻¹).val = (g.val⁻¹).val * (T.t t).val := congrArg Units.val he'
  let Q := fun a => (g.val⁻¹).val * A a * g.val.val
  have hsum : ∑ a ∈ s, Q a = 1 := by
    dsimp only [Q]
    rw [← Finset.sum_mul,← Finset.mul_sum,hA,mul_one,← Units.val_mul,inv_mul_cancel,Units.val_one]
  have eigen (a) (ha : a ∈ s) : x.val.val * Q a = ev a t • Q a := by
    dsimp only [Q]
    rw [← mul_assoc,← mul_assoc,hc,mul_assoc _ (T.t t).val,(hw t a ha).1,
        mul_smul_comm,smul_mul_assoc]
  apply top_unique
  intro v _
  have hv : v = ∑ a ∈ s, (Q a).mulVec v := by
    rw [← Matrix.sum_mulVec,hsum,Matrix.one_mulVec]
  rw [hv]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.mem_iSup_of_mem (ev a t)
  rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,Matrix.mulVec_mulVec,
      eigen a ha,Matrix.smul_mulVec]

end
end ST

/- The two semisimple elements are tested at one generic point of H.
   Separate products of all finite thickenings give two descriptions of
   this point. After putting both descriptions in a common field, the
   conjugator relating them descends by specialization. -/
namespace ST
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.CQ.Tangent

variable {K : Type} [Field K] {n : ℕ} {H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


def mx (x : H) := RingHom.ker (atPoint (OH H) x).toRingHom

theorem mx_proper (x : H) : mx x ≠ ⊤ :=
  RingHom.ker_ne_top _

theorem mx_eval (x : H) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (mx x)) (uni H) =
      extGL (OH H ⧸ mx x) x.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Ideal.Quotient.mk (mx x) (gen H (true,i,j)) =
    Ideal.Quotient.mk (mx x) (algebraMap K (OH H) (x.val.val i j))
  rw [Ideal.Quotient.eq, mx,RingHom.mem_ker,map_sub,sub_eq_zero]
  change atPoint (OH H) x (gen H (true,i,j)) = atPoint (OH H) x
    (algebraMap K (OH H) (x.val.val i j))
  rw [AlgHom.commutes]
  exact gen_eval (true,i,j) x

def spec (x : H) (f : JetProd (mx x) →ₐ[K] R) : ST.GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (f.comp (embedJets K (mx x))).toRingHom (uni H)

theorem orbit [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x : H) (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤)
    {F : Type} [Field F] [Algebra K F] (f : JetProd (mx x) →ₐ[K] F) :
    ∃ v : ST.GroupMatrices n F, Point H v ∧
      Commute (v * spec x f * v⁻¹) (extGL F x.val) ∧
      ∀ z : ST.GroupMatrices n F, Commute z (v * spec x f * v⁻¹) → Commute z (extGL F x.val) := by
  have hj := finiteJet hi hc (mx x) x.val x.property hs (uni H) (point_uni H) (mx_eval x)
  obtain ⟨u,hu,he⟩ := pack (H := H) (mx x) x.val (uni H) hj
  let c := u * Matrix.GeneralLinearGroup.map (embedJets K (mx x)).toRingHom (uni H) * u⁻¹
  obtain ⟨h₁,h₂⟩ := he c rfl
  let v := Matrix.GeneralLinearGroup.map f.toRingHom u
  have hv : Matrix.GeneralLinearGroup.map f.toRingHom c = v * spec x f * v⁻¹ := by
    dsimp only [c,v,spec]
    rw [map_mul,map_mul,map_inv,map_twice]
    rfl
  refine ⟨v,hu.map f,?_,?_⟩
  · have hh := h₁.map (Matrix.GeneralLinearGroup.map f.toRingHom)
    rwa [map_extGL,hv] at hh
  · intro z hz
    rw [← hv] at hz
    apply Units.ext
    exact centralizer x.val hs c (congrArg Units.val h₁.eq) (residueIdeal (mx x)) h₂
      (residue_unit (mx x)) f z.val (congrArg Units.val hz.eq)

theorem conj_comm {G : Type} [Group G] (u v e x : G)
    (h : Commute (u * e * u⁻¹) x) :
    Commute (v * u⁻¹ * x * (v * u⁻¹)⁻¹) (v * e * v⁻¹) := by
  have r := h.symm.map (MulAut.conj (v * u⁻¹))
  change Commute (v * u⁻¹ * x * (v*u⁻¹)⁻¹) (v * u⁻¹ * (u * e * u⁻¹) * (v*u⁻¹)⁻¹) at r
  rwa [show v * u⁻¹ * (u * e * u⁻¹) * (v*u⁻¹)⁻¹ = v * e * v⁻¹ by group] at r

set_option maxHeartbeats 1800000 in
theorem commute_semisimple [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x y : H) (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤)
    (hy : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' y.val.val) z) = ⊤) :
    ∃ h : H, Commute (h.val * x.val * h.val⁻¹) y.val := by
  let _ := domain H hi
  let _ := finiteCoord H
  let _ : IsNoetherianRing (OH H) := Algebra.FiniteType.isNoetherianRing K (OH H)
  obtain ⟨F,_,_,f,g,he⟩ := mergeJets K (mx x) (mx y) (mx_proper x) (mx_proper y)
  obtain ⟨u,hu,hux,_⟩ := orbit hi hc x hx f
  obtain ⟨v,hv,_,hvy⟩ := orbit hi hc y hy g
  have eq : spec x f = spec y g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact he _
  have ha := conj_comm u v (spec x f) (extGL F x.val) hux
  rw [eq] at ha
  exact descend hc x.val y.val (v*u⁻¹) (hv.mul hu.inv) (hvy _ ha)


end
end ST
end


/- Matrix source: Curves.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
/- SPDX-License-Identifier: Apache-2.0
   Matrix tangent spaces and their base change to square-zero elements. -/
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open ST

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def jetI (K : Type) [Field K] : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
abbrev Jet (K : Type) [Field K] (d : ℕ) := (Polynomial K) ⧸ (jetI K)^d
def tau (K : Type) [Field K] (d : ℕ) : Jet K d :=
  Ideal.Quotient.mk ((jetI K)^d) Polynomial.X

theorem tau_pow (K : Type) [Field K] (d : ℕ) : tau K d ^ d = 0 := by
  rw [tau,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) d

theorem tau_mem (K : Type) [Field K] (i : ℕ) :
    tau K (i+2) ^ (i+1) ∈ layer (jetI K) i := by
  rw [tau,← map_pow,layer_mk]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _

def fromJet {R : Type} [CommRing R] [Algebra K R] (d : ℕ)
    (u : R) (hu : u ^ d = 0) : Jet K d →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval u) (by
    change (jetI K)^d ≤ RingHom.ker (Polynomial.aeval (R := K) u)
    rw [jetI,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,
       map_pow,Polynomial.aeval_X]
    exact hu)

theorem fromJet_tau {R : Type} [CommRing R] [Algebra K R] (d : ℕ)
    (u : R) (hu : u ^ d = 0) : fromJet (K := K) d u hu (tau K d) = u :=
  Polynomial.aeval_X u

def infinitesimal (K : Type) [Field K] (n : ℕ) :
    Mat n K →ₗ[K] Mat n (Jet K 2) where
  toFun X := tau K 2 • X.map (algebraMap K (Jet K 2))
  map_add' X Y := by rw [Matrix.map_add _ (map_add _),smul_add]
  map_smul' a X := by
    ext i j
    change tau K 2 * algebraMap K (Jet K 2) (a * X i j) =
      a • (tau K 2 * algebraMap K (Jet K 2) (X i j))
    rw [map_mul,mul_left_comm]
    exact (Algebra.smul_def a (tau K 2 * algebraMap K (Jet K 2) (X i j))).symm

def tangent (H : Subgroup (MatGroup n K)) : Submodule K (Mat n K) :=
  (smallSpace H (layer (jetI K) 0) (layer_sq _ _)).comap (infinitesimal K n)

theorem mem_tangent_iff (H : Subgroup (MatGroup n K)) (X : Mat n K) :
    X ∈ tangent H ↔ ∃ g : ST.GroupMatrices n (Jet K 2), Point H g ∧
      g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2)) := by
  constructor
  · rintro ⟨_,g,hg,h⟩
    exact ⟨g,hg,by change g.val = 1 + infinitesimal K n X; rw [← h]; abel⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨?_,g,hg,?_⟩
    · intro i j
      have hx : tau K 2 ∈ layer (jetI K) 0 := by simpa using tau_mem K 0
      exact (layer (jetI K) 0).mul_mem_right _ hx
    · rw [he, add_sub_cancel_left]
      rfl

theorem tangent_lift {X : Mat n K} (hX : X ∈ tangent H)
    {R : Type} [CommRing R] [Algebra K R] (j : R) (hj : j*j=0) :
    ∃ g : ST.GroupMatrices n R, Point H g ∧ g.val = 1 + j • X.map (algebraMap K R) := by
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H X).mp hX
  have h2 : j^2=0 := by rw [pow_two,hj]
  let f := fromJet (K := K) 2 j h2
  refine ⟨_,hg.map f,?_⟩
  change f.toRingHom.mapMatrix g.val = _
  rw [e,map_add,map_one]
  congr 1
  ext a b
  change f (tau K 2 * algebraMap K (Jet K 2) (X a b)) = j * algebraMap K R (X a b)
  rw [map_mul, f.commutes,show f (tau K 2) = j from fromJet_tau _ _ _]

def stable (T : TorusChart r G) (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ t, ∀ x ∈ H, T.t t * x * (T.t t)⁻¹ ∈ H

def weight (T : TorusChart r G) (a : Weight r) (X : Mat n K) : Prop :=
  ∀ t, (T.t t).val * X * ((T.t t)⁻¹).val = ST.ev a t • X

def occurs (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) : Prop :=
  ∃ X ∈ tangent H, X ≠ 0 ∧ weight T a X

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 ST
open PI.CQ.Tangent (OH atPoint)

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem conj_point {R : Type} [CommRing R] [Algebra K R] (x : MatGroup n K)
    (h : ∀ y ∈ H, x * y * x⁻¹ ∈ H) {g : GroupMatrices n R} (hg : Point H g) :
    Point H (extGL R x * g * (extGL R x)⁻¹) := by
  obtain ⟨f,rfl⟩ := realize hg
  let z := extGL (OH H) x * uni H * (extGL (OH H) x)⁻¹
  have hp : Point H z := by
    intro p hv
    apply Subtype.ext
    funext u
    let q := atPoint (OH H) u
    have hq : Matrix.GeneralLinearGroup.map q.toRingHom (uni H) = u.val := by
      apply Units.ext
      ext i j
      exact gen_eval (true,i,j) u
    have hz : Matrix.GeneralLinearGroup.map q.toRingHom z = x * u.val * x⁻¹ := by
      rw [show z = _ from rfl,map_mul,map_mul,map_inv,hq,map_extGL,extGL_self]
    have he : (fun i => q (vec z i)) = vec (x * u.val * x⁻¹) := by
      funext i
      change q.toRingHom (vec z i) = _
      rw [← vec_map q.toRingHom, hz]
    change q (MvPolynomial.aeval (vec z) p) = 0
    rw [MvPolynomial.comp_aeval_apply,he,MvPolynomial.aeval_eq_eval]
    exact hv ⟨_,h _ u.property⟩
  have hs := hp.map f
  unfold z at hs
  rw [map_mul,map_mul,map_inv,map_extGL] at hs
  exact hs

theorem conj_lead {R : Type} [CommRing R] [Algebra K R] (j : R) (x : MatGroup n K)
    (X : Mat n K) :
    (extGL R x).val * (j • X.map (algebraMap K R)) * ((extGL R x)⁻¹).val =
      j • (x.val * X * (x⁻¹).val).map (algebraMap K R) := by
  have hxi : (extGL R x)⁻¹ = extGL R x⁻¹ := (map_inv _ _).symm
  rw [hxi,extVal,extVal,Matrix.mul_smul,Matrix.smul_mul,Matrix.map_mul,Matrix.map_mul]

theorem tangent_conj (x : MatGroup n K) (h : ∀ y ∈ H, x * y * x⁻¹ ∈ H)
    {X : Mat n K} (hX : X ∈ tangent H) : x.val * X * (x⁻¹).val ∈ tangent H := by
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H X).mp hX
  refine (mem_tangent_iff H _).mpr ⟨_,conj_point x h hg,?_⟩
  rw [Units.val_mul,Units.val_mul,e,mul_add,mul_one,add_mul,
    show (extGL (Jet K 2) x).val * ((extGL (Jet K 2) x)⁻¹).val = 1 from
      (extGL (Jet K 2) x).val_inv,conj_lead]

theorem ev_add (a b : Weight r) (t : SplitPoints r K) :
    ev (a+b) t = ev a t * ev b t := congrArg Units.val (PI.CQ.character_add a b t)

theorem ev_sub (a b : Weight r) (t : SplitPoints r K) :
    ev (a-b) t = ev a t * ev b t⁻¹ := by
  have hm : wtEval (a-b) t = wtEval a t * wtEval b t⁻¹ := by
    simp only [wtEval,Pi.sub_apply,Pi.inv_apply,inv_zpow, zpow_sub,
      Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  exact congrArg Units.val hm

theorem ev_nsmul (a : Weight r) (i : ℕ) (t : SplitPoints r K) :
    ev (i • a) t = ev a t ^ i := by
  induction i with
  | zero => simp [ev,wtEval]
  | succ i ih => rw [succ_nsmul,ev_add,ih,pow_succ]

theorem weight_zero (T : TorusChart r G) (a : Weight r) : weight T a 0 := by
  intro t
  simp

theorem weight_sub {T : TorusChart r G} {a : Weight r} {X Y : Mat n K}
    (hx : weight T a X) (hy : weight T a Y) : weight T a (X-Y) := by
  intro t
  rw [mul_sub,sub_mul,hx t,hy t,smul_sub]

theorem weight_smul {T : TorusChart r G} {a : Weight r} {X : Mat n K}
    (hx : weight T a X) (u : K) : weight T a (u • X) := by
  intro t
  rw [Matrix.mul_smul,Matrix.smul_mul,hx t,smul_comm]

theorem weight_mul {T : TorusChart r G} {a b : Weight r} {X Y : Mat n K}
    (hx : weight T a X) (hy : weight T b Y) : weight T (a+b) (X*Y) := by
  intro t
  rw [ev_add,← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul,← hx t,← hy t]
  simp only [mul_assoc]
  rw [← mul_assoc ((T.t t)⁻¹).val (T.t t).val,
    show ((T.t t)⁻¹).val * (T.t t).val = 1 from (T.t t).inv_val,one_mul]

theorem weight_sum {T : TorusChart r G} {a : Weight r} {ι : Type}
    (s : Finset ι) (X : ι → Mat n K) (h : ∀ i ∈ s, weight T a (X i)) :
    weight T a (∑ i ∈ s, X i) := by
  intro t
  rw [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t

variable [IsAlgClosed K]

theorem matrix_spectrum (T : TorusChart r G) :
    ∃ s : Finset (Weight r), ∀ X : Mat n K, ∃ f : Weight r → Mat n K,
      (∑ a ∈ s, f a) = X ∧ ∀ a ∈ s, weight T a (f a) := by
  classical
  obtain ⟨u,A,ha,hw⟩ := ST.decompose T
  let p := u ×ˢ u
  let d := fun a : Weight r × Weight r => a.1 - a.2
  let s := p.image d
  refine ⟨s,fun X => ?_⟩
  let C := fun b : Weight r × Weight r => A b.1 * X * A b.2
  refine ⟨fun a => ∑ b ∈ p with d b = a, C b, ?_, ?_⟩
  · rw [Finset.sum_fiberwise_of_maps_to
       (show ∀ b ∈ p, d b ∈ s from fun b hb => Finset.mem_image_of_mem d hb)]
    dsimp only [p,C]
    rw [Finset.sum_product]
    simp only [← Matrix.mul_sum,← Matrix.sum_mul,ha,one_mul,mul_one]
  · intro a _
    apply weight_sum
    intro b hb
    obtain ⟨hb', rfl⟩ := Finset.mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hb'
    intro t
    have top := (hw t b.1 h₁).1
    have bot := (hw t⁻¹ b.2 h₂).2
    rw [map_inv] at bot
    dsimp only [d,C]
    rw [← mul_assoc,← mul_assoc,top,mul_assoc _ _ ((T.t t)⁻¹).val,bot,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,ev_sub,mul_comm]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 ST

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem extract {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (s : Finset (Weight r)) (f : Weight r → V)
    (h : ∀ t : SplitPoints r K, (∑ a ∈ s, ev a t • f a) ∈ S) :
    ∀ a ∈ s, f a ∈ S := by
  intro a ha
  by_contra he
  have hz : S.mkQ (f a) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp he
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hz
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  let c := fun b => l (S.mkQ (f b))
  have eq : ∑ b ∈ s, c b • (fun t : SplitPoints r K => ev b t) = 0 := by
    funext t
    have hb := congrArg l ((Submodule.Quotient.mk_eq_zero S).mpr (h t))
    change l (S.mkQ _) = _ at hb
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
    simpa only [mul_comm] using hb
  exact one_ne_zero (hl.symm.trans (linearIndependent_iff'.mp lin s c eq a ha))

theorem decomp (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (hstable : stable T H)
    (X : Mat n K) (hx : X ∈ tangent H) :
    ∃ s : Finset (Weight r), ∃ f : Weight r → Mat n K, (∑ a ∈ s, f a) = X ∧
      ∀ a ∈ s, f a ∈ tangent H ∧ weight T a (f a) := by
  obtain ⟨s,hs⟩ := matrix_spectrum T
  obtain ⟨f,he,hf⟩ := hs X
  have hk : ∀ t : SplitPoints r K, (∑ a ∈ s, ev a t • f a) ∈ tangent H := by
    intro t
    have h := tangent_conj (T.t t) (hstable t) hx
    rw [← he,Matrix.mul_sum,Matrix.sum_mul] at h
    exact (Finset.sum_congr rfl fun a ha => hf a ha t) ▸ h
  exact ⟨s,f,he,fun a ha => ⟨extract _ s f hk _ ha,hf _ ha⟩⟩

theorem relative (T : TorusChart r G) (L : Submodule K (Mat n K)) (a : Weight r) (X : Mat n K)
    (h : ∀ t, (T.t t).val * X * ((T.t t)⁻¹).val - ev a t • X ∈ L) :
    ∃ Y : Mat n K, weight T a Y ∧ X - Y ∈ L := by
  classical
  obtain ⟨s,hs⟩ := matrix_spectrum T
  obtain ⟨f,he,hf⟩ := hs X
  let f' := fun b => if b ∈ s then f b else 0
  let e := fun b => if b = a then X else 0
  let u := insert a s
  have hq : ∀ t : SplitPoints r K, (∑ b ∈ u, ev b t • (f' b - e b)) ∈ L := by
    intro t
    simp only [smul_sub,Finset.sum_sub_distrib]
    have e₁ : ∑ b ∈ u, ev b t • f' b = (T.t t).val * X * ((T.t t)⁻¹).val := by
      rw [← he,Matrix.mul_sum,Matrix.sum_mul]
      symm
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans
        (Finset.sum_subset (show s ⊆ u from Finset.subset_insert _ _) (fun b _ hb => ?_))
      · simpa only [f',ite_eq_left hb] using hf b hb t
      · simp [f',hb]
    rw [e₁,Finset.sum_eq_single a]
    · simpa only [e,ite_true] using h t
    · intro b _ hb; simp [e,hb]
    · simp [u]
  have hx := extract L u (fun b => f' b - e b) hq a (Finset.mem_insert_self _ _)
  refine ⟨f' a,?_,?_⟩
  · by_cases ha : a ∈ s
    · simpa [f',ha] using hf a ha
    · simpa [f',ha] using weight_zero T a
  · simpa [e] using L.neg_mem hx

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def cut (K : Type) [Field K] (d : ℕ) : K[X] →ₐ[K] Jet K d :=
  Ideal.Quotient.mkₐ K ((jetI K)^d)

theorem cut_X (K : Type) [Field K] (d : ℕ) : cut K d X = tau K d := rfl

theorem cut_C (K : Type) [Field K] (d : ℕ) (a : K) :
    cut K d (C a) = algebraMap K (Jet K d) a := (cut K d).commutes a

theorem cut_aeval (K : Type) [Field K] (d : ℕ) :
    Polynomial.aeval (R := K) (tau K d) = cut K d := by
  apply Polynomial.algHom_ext
  exact aeval_X _

theorem cut_eq {p q : K[X]} {d : ℕ} :
    cut K d p = cut K d q ↔ X^d ∣ p-q := by
  change Ideal.Quotient.mk _ p = Ideal.Quotient.mk _ q ↔ _
  rw [Ideal.Quotient.eq,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_zero {p : K[X]} {d : ℕ} : cut K d p = 0 ↔ X^d ∣ p := by
  change Ideal.Quotient.mk _ p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_all {p q : K[X]} (h : ∀ d : ℕ, 2 ≤ d → cut K d p = cut K d q) : p = q := by
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (cut_eq.mp (h (i+2) (by omega))) i (by omega)

def topCoeff (K : Type) [Field K] (i : ℕ) : Jet K (i+2) :=
  tau K (i+2) ^ (i+1)

theorem top_mem (K : Type) [Field K] (i : ℕ) : topCoeff K i ∈ layer (jetI K) i :=
  tau_mem K i

theorem top_sq (K : Type) [Field K] (i : ℕ) : topCoeff K i * topCoeff K i = 0 :=
  ST.small_mul (layer (jetI K) i) (layer_sq _ _) (top_mem K i) (top_mem K i)

theorem top_eval {i : ℕ} (p : K[X]) :
    topCoeff K i * cut K (i+2) p =
    topCoeff K i * algebraMap K (Jet K (i+2)) (p.coeff 0) := by
  change cut K (i+2) X ^ (i+1) * cut K (i+2) p = cut K (i+2) X ^ (i+1) * _
  rw [← cut_C,← map_pow,← map_mul,← map_mul,cut_eq,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp))

theorem top_repr {i : ℕ} {x : Jet K (i+2)} (hx : x ∈ layer (jetI K) i) :
    ∃ a : K, x = topCoeff K i * algebraMap K (Jet K (i+2)) a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [layer_mk,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨q,rfl⟩ := hx
  refine ⟨q.coeff 0,?_⟩
  change cut K (i+2) (X ^ (i+1) * q) = _
  rw [map_mul,map_pow,cut_X]
  exact top_eval q

theorem top_ne (K : Type) [Field K] (i : ℕ) : topCoeff K i ≠ 0 := by
  change cut K (i+2) X ^ (i+1) ≠ 0
  rw [← map_pow,ne_eq,cut_zero]
  intro h
  have hz := X_pow_dvd_iff.mp h (i+1) (by omega)
  simp at hz

theorem top_cancel {i : ℕ} {x y : K}
    (h : topCoeff K i * algebraMap K (Jet K (i+2)) x =
      topCoeff K i * algebraMap K (Jet K (i+2)) y) : x = y := by
  by_contra he
  have hu : IsUnit (algebraMap K (Jet K (i+2)) (x-y)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map _
  apply top_ne K i
  apply hu.mul_left_inj.mp
  rw [zero_mul,map_sub,mul_sub,h,sub_self]

def evaluateZero (K : Type) [Field K] (i : ℕ) : Jet K (i+1) →ₐ[K] K :=
  fromJet (i+1) 0 (zero_pow (Nat.succ_ne_zero _))

theorem at_zero_cut (p : K[X]) (i : ℕ) :
    evaluateZero K i (cut K (i+1) p) = p.coeff 0 := by
  change aeval (0 : K) p = _
  rw [aeval_def,coeff_zero_eq_eval_zero]
  exact eval₂_at_apply (RingHom.id K) (r := 0) (p := p)

theorem zero_iff {i : ℕ} {x : Jet K (i+2)} :
    evaluateZero K (i+1) x = 0 ↔ x ∈ baseIdeal (jetI K) i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [baseIdeal_mk]
  change evaluateZero K (i+1) (cut K (i+2) p) = 0 ↔ p ∈ Ideal.span ({X} : Set K[X])
  rw [Ideal.mem_span_singleton,X_dvd_iff,at_zero_cut]

def toTop (K : Type) [Field K] (i : ℕ) : Jet K 2 →ₐ[K] Jet K (i+2) :=
  fromJet 2 (topCoeff K i) (by rw [pow_two,top_sq])

theorem toTop_tau (K : Type) [Field K] (i : ℕ) :
    toTop K i (tau K 2) = topCoeff K i := fromJet_tau _ _ _

theorem toTop_inj (K : Type) [Field K] (i : ℕ) : Function.Injective (toTop K i) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have he : (evaluateZero K (i+1)).comp ((toTop K i).comp (cut K 2)) =
      (evaluateZero K 1).comp (cut K 2) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,cut_X,toTop_tau,
      zero_iff.mpr (layer_le _ _ (top_mem K i))]
    exact (fromJet_tau 2 (0 : K) (zero_pow (by decide))).symm
  have hz : evaluateZero K 1 x = 0 := by
    obtain ⟨p,hp⟩ : ∃ p, cut K 2 p = x := Ideal.Quotient.mk_surjective x
    have h := DFunLike.congr_fun he p
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,hp,hx,map_zero] at h
    exact h.symm
  have hm : x ∈ layer (jetI K) 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [layer_mk,pow_one]
    exact (baseIdeal_mk (jetI K) 0 p).mp (zero_iff.mp hz)
  obtain ⟨a,ha⟩ := top_repr hm
  rw [ha,topCoeff,pow_one,map_mul,toTop_tau,AlgHom.commutes] at hx
  have az : a = 0 := top_cancel (i := i) (by rw [hx,map_zero,mul_zero])
  rw [ha,az,map_zero,mul_zero]
  exact Ideal.zero_mem _

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def dilation {R : Type} [CommRing R] [Algebra K R] (u : R) (X : Mat n K) : Mat n R :=
  u • X.map (algebraMap K R)

theorem dilation_map {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (u : R) (X : Mat n K) :
    f.toRingHom.mapMatrix (dilation u X) = dilation (f u) X := by
  ext i j
  change f (u * algebraMap K R (X i j)) = f u * algebraMap K S (X i j)
  rw [map_mul,AlgHom.commutes]

theorem dilation_add {R : Type} [CommRing R] [Algebra K R] (u : R) (X Y : Mat n K) :
    dilation u (X+Y) = dilation u X + dilation u Y := by
  rw [dilation,dilation,dilation,Matrix.map_add _ (map_add _),smul_add]

theorem dilation_sub {R : Type} [CommRing R] [Algebra K R] (u : R) (X Y : Mat n K) :
    dilation u (X-Y) = dilation u X - dilation u Y := by
  rw [dilation,dilation,dilation,Matrix.map_sub _ (map_sub _),smul_sub]

theorem dilation_scale {R : Type} [CommRing R] [Algebra K R] (u : R) (a : K) (X : Mat n K) :
    dilation u (a • X) = dilation (algebraMap K R a * u) X := by
  ext i j
  change u * algebraMap K R (a * X i j) = algebraMap K R a * u * algebraMap K R (X i j)
  rw [map_mul,mul_left_comm,mul_assoc]

theorem dilation_mul {R : Type} [CommRing R] [Algebra K R] (u v : R) (X Y : Mat n K) :
    dilation u X * dilation v Y = dilation (u*v) (X*Y) := by
  rw [dilation,dilation,dilation,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.map_mul]

theorem dilation_eq_zero {R : Type} [CommRing R] [Algebra K R] (u : R) :
    dilation u (0 : Mat n K) = 0 := by
  rw [dilation, Matrix.map_zero _ (map_zero _), smul_zero]

theorem dilation_zero {R : Type} [CommRing R] [Algebra K R] (X : Mat n K) :
    dilation (0 : R) X = 0 := by rw [dilation,zero_smul]

theorem dilation_inj {i : ℕ} : Function.Injective
    (dilation (topCoeff K i) : Mat n K → Mat n (Jet K (i+2))) := by
  intro x y h
  ext a b
  exact top_cancel (i := i) (congrArg (fun z : Mat n (Jet K (i+2)) => z a b) h)

theorem point_of_map {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (hf : Function.Injective f) {g : GroupMatrices n R}
    (h : Point H (Matrix.GeneralLinearGroup.map f.toRingHom g)) : Point H g := by
  intro p hp
  apply hf
  rw [map_zero,MvPolynomial.comp_aeval_apply]
  have hv : (fun i => f (vec g i)) = vec (Matrix.GeneralLinearGroup.map f.toRingHom g) :=
    funext (fun i => (vec_map f.toRingHom _ i).symm)
  rw [hv]
  exact h p hp

theorem smallUnit {R : Type} [CommRing R] [Algebra K R] (u : R) (hu : u*u = 0) (X : Mat n K) :
    (1 + dilation u X) * (1 - dilation u X) = 1 := by
  rw [add_mul,one_mul,mul_sub,mul_one,dilation_mul,hu,dilation_zero]
  abel

theorem tangent_of_top {X : Mat n K} {i : ℕ} (g : GroupMatrices n (Jet K (i+2)))
    (hg : Point H g) (he : g.val = 1 + dilation (topCoeff K i) X) : X ∈ tangent H := by
  let y := Units.mkOfMulEqOne _ _ (smallUnit (tau K 2) (by rw [← pow_two,tau_pow]) X)
  have h : Matrix.GeneralLinearGroup.map (toTop K i).toRingHom y = g := by
    apply Units.ext
    change (toTop K i).toRingHom.mapMatrix (1 + dilation (tau K 2) X) = g.val
    rw [he,map_add,map_one,dilation_map,toTop_tau]
  exact (mem_tangent_iff _ _).mpr ⟨y,point_of_map (toTop K i) (toTop_inj K i) (h.symm ▸ hg),rfl⟩

theorem top_vanish (X : Mat n K) (i : ℕ) {Y : Mat n (Jet K (i+2))}
    (hY : (evaluateZero K (i+1)).toRingHom.mapMatrix Y = 1) :
    dilation (topCoeff K i) X * Y = dilation (topCoeff K i) X := by
  have h : dilation (topCoeff K i) X * (Y - 1) = 0 := by
    apply ST.small_product _ _ (layer_mul (jetI K) i)
    · intro a b
      exact (layer (jetI K) i).mul_mem_right _ (top_mem K i)
    · intro a b
      apply zero_iff.mp
      have h := congrArg (fun M : Mat n K => M a b)
        (show (evaluateZero K (i+1)).toRingHom.mapMatrix (Y-1) = 0 by
          rw [map_sub,hY,map_one,sub_self])
      exact h
  rwa [mul_sub,mul_one,sub_eq_zero] at h

theorem diff_tangent {X : Mat n K} {i : ℕ} {g h : GroupMatrices n (Jet K (i+2))}
    (hg : Point H g) (hh : Point H h)
    (h0 : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom h = 1)
    (he : g.val - h.val = dilation (topCoeff K i) X) : X ∈ tangent H := by
  apply tangent_of_top (g*h⁻¹) (hg.mul hh.inv)
  have hv : (evaluateZero K (i+1)).toRingHom.mapMatrix (h⁻¹).val = 1 := by
    exact congrArg Units.val (show Matrix.GeneralLinearGroup.map
      (evaluateZero K (i+1)).toRingHom h⁻¹ = 1 by rw [map_inv,h0,inv_one])
  rw [Units.val_mul,← sub_add_cancel g.val h.val,he,add_mul,top_vanish X i hv,
      show h.val * (h⁻¹).val = 1 from h.val_inv]
  exact add_comm _ _

theorem tangent_adjust {i : ℕ} {g : GroupMatrices n (Jet K (i+2))}
    (hg : Point H g) (h0 : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom g = 1)
    {X : Mat n K} (hX : X ∈ tangent H) :
    ∃ y : GroupMatrices n (Jet K (i+2)), Point H y ∧
      y.val = g.val + dilation (topCoeff K i) X := by
  obtain ⟨u,hu,e⟩ := tangent_lift hX _ (top_sq K i)
  refine ⟨u*g,hu.mul hg,?_⟩
  have hv : (evaluateZero K (i+1)).toRingHom.mapMatrix g.val = 1 := congrArg Units.val h0
  rw [Units.val_mul,e,add_mul,one_mul]
  exact congrArg (g.val + ·) (top_vanish X i hv)

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def polyVal (u : R) : Mat n K[X] →+* Mat n R :=
  (Polynomial.aeval (R := K) u).toRingHom.mapMatrix

theorem polyVal_apply (u : R) (P : Mat n K[X]) (i j : Fin n) :
    polyVal u P i j = Polynomial.aeval u (P i j) := rfl

theorem map_polyVal (f : R →ₐ[K] S) (u : R) (P : Mat n K[X]) :
    f.toRingHom.mapMatrix (polyVal u P) = polyVal (f u) P := by
  ext i j
  exact (aeval_algHom_apply f u (P i j)).symm

theorem polyVal_top (u : R) (d : ℕ) (Y : Mat n K) :
    polyVal u (dilation (X^d : K[X]) Y) = dilation (u^d) Y := by
  change (aeval u).toRingHom.mapMatrix _ = _
  rw [dilation_map,aeval_X_pow]

def equivariant (T : TorusChart r G) (a : Weight r) (P : Mat n K[X]) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (u : R) (t : SplitPoints r K),
    (extGL R (T.t t)).val * polyVal u P * ((extGL R (T.t t))⁻¹).val =
      polyVal (algebraMap K R (ev a t)*u) P

theorem eqv_one (T : TorusChart r G) (a : Weight r) : equivariant T a 1 := by
  intro R _ _ u t
  rw [map_one,map_one,mul_one]
  exact (extGL R (T.t t)).val_inv

variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

theorem equivariant.add (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P+Q) := by
  intro R _ _ u t
  rw [map_add,mul_add,add_mul,hP u t,hQ u t,map_add]

theorem equivariant.sub (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P-Q) := by
  intro R _ _ u t
  rw [map_sub,mul_sub,sub_mul,hP u t,hQ u t,map_sub]

theorem equivariant.mul (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P*Q) := by
  intro R _ _ u t
  rw [map_mul,map_mul,← hP u t,← hQ u t]
  let g := extGL R (T.t t)
  simp only [mul_assoc]
  rw [← mul_assoc (g⁻¹).val g.val, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]

theorem eqv_mono (T : TorusChart r G) (a : Weight r) (d : ℕ) {Y : Mat n K}
    (hw : weight T (d • a) Y) :
    equivariant T a (dilation (X^d : K[X]) Y) := by
  intro R _ _ u t
  rw [polyVal_top,polyVal_top]
  change (extGL R (T.t t)).val * (u^d • Y.map (algebraMap K R)) *
    ((extGL R (T.t t))⁻¹).val = _
  rw [conj_lead, hw t, ev_nsmul,mul_pow,← map_pow]
  exact dilation_scale _ _ _

def subVar (P : Mat n K[X]) (c : K) := polyVal (C c * X) P

theorem eval_subVar (P : Mat n K[X]) (c : K) (u : R) :
    polyVal u (subVar P c) = polyVal (algebraMap K R c * u) P := by
  change (aeval u).toRingHom.mapMatrix (polyVal (C c * X) P) = _
  rw [map_polyVal,map_mul,aeval_C,aeval_X]

theorem equivariant.subVar (hP : equivariant T a P) (c : K) :
    equivariant T a (FL.subVar P c) := by
  intro R _ _ u t
  rw [eval_subVar,eval_subVar,hP _ t,mul_left_comm (algebraMap K R (ev a t))]

theorem polyVal_zero (P : Mat n K[X]) (R : Type) [CommRing R] [Algebra K R]
    (h : polyVal (0 : K) P = 1) : polyVal (0 : R) P = 1 := by
  have e := map_polyVal (Algebra.ofId K R) (0 : K) P
  rw [h,map_one,map_zero] at e
  exact e.symm

theorem layer_extract {i : ℕ} {Y : Mat n (Jet K (i+2))} (h :
    (down K (jetI K) i).toRingHom.mapMatrix Y = polyVal (tau K (i+1)) P) :
    ∃ Z : Mat n K, Y = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Z := by
  let d := down K (jetI K) i
  have hd : d (tau K (i+2)) = tau K (i+1) := Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := jetI K) (show i+1 ≤ i+2 by omega)) X
  have he : d.toRingHom.mapMatrix (Y - polyVal (tau K (i+2)) P) = 0 := by
    rw [map_sub,map_polyVal,hd]
    exact sub_eq_zero.mpr h
  have hE (a b : Fin n) : (Y - polyVal (tau K (i+2)) P) a b ∈ layer (jetI K) i :=
    congrArg (fun M : Mat n (Jet K (i+1)) => M a b) he
  choose f hf using fun a b => top_repr (hE a b)
  refine ⟨Matrix.of f,?_⟩
  rw [add_comm (polyVal _ _),← sub_eq_iff_eq_add]
  exact Matrix.ext hf

theorem layer_cut {i : ℕ} (Z : Mat n K) :
    (down K (jetI K) i).toRingHom.mapMatrix (dilation (topCoeff K i) Z) = 0 := by
  have hz : down K (jetI K) i (topCoeff K i) = 0 := top_mem K i
  rw [dilation_map,hz,dilation_zero]

theorem top_reduce {i : ℕ} (Z : Mat n K) :
    (evaluateZero K (i+1)).toRingHom.mapMatrix (dilation (topCoeff K i) Z) = 0 := by
  have hz := zero_iff.mpr (layer_le (jetI K) i (top_mem K i))
  rw [dilation_map,hz,dilation_zero]

theorem polyVal_all {P Q : Mat n K[X]}
    (h : ∀ d : ℕ, 2 ≤ d → polyVal (tau K d) P = polyVal (tau K d) Q) : P = Q := by
  ext a b : 1
  apply cut_all
  intro d hd
  have e := congrArg (fun M : Mat n (Jet K d) => M a b) (h d hd)
  change polyVal (tau K d) P a b = polyVal (tau K d) Q a b at e
  rw [polyVal_apply,polyVal_apply,cut_aeval] at e
  exact e

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

def stretch (d : ℕ) (z : K) : Jet K d →ₐ[K] Jet K d :=
  fromJet d (algebraMap K (Jet K d) z * tau K d) (by
    rw [mul_pow,tau_pow,mul_zero])

theorem stretch_tau (d : ℕ) (z : K) :
    stretch d z (tau K d) = algebraMap K (Jet K d) z * tau K d := fromJet_tau _ _ _

theorem stretch_top (i : ℕ) (z : K) :
    stretch (i+2) z (topCoeff K i) =
      algebraMap K (Jet K (i+2)) (z^(i+1)) * topCoeff K i := by
  rw [topCoeff,map_pow,stretch_tau,mul_pow,map_pow]

theorem adj_top (i : ℕ) (x : MatGroup n K) (Y : Mat n K) :
    (extGL (Jet K (i+2)) x).val * dilation (topCoeff K i) Y *
      ((extGL (Jet K (i+2)) x)⁻¹).val =
        dilation (topCoeff K i) (x.val * Y * (x⁻¹).val) := conj_lead _ _ _

theorem leading_error {i : ℕ} {Y : Mat n K} {g : GroupMatrices n (Jet K (i+2))}
    (hP : equivariant T a P)
    (he : g.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y)
    (t : SplitPoints r K) :
    ((extGL (Jet K (i+2)) (T.t t)) * g * (extGL (Jet K (i+2)) (T.t t))⁻¹).val -
      (Matrix.GeneralLinearGroup.map (stretch (i+2) (ev a t)).toRingHom g).val =
        dilation (topCoeff K i) ((T.t t).val * Y * ((T.t t)⁻¹).val -
          ev ((i+1) • a) t • Y) := by
  let f := stretch (i+2) (ev a t)
  change _ - f.toRingHom.mapMatrix g.val = _
  dsimp only [f]
  rw [Units.val_mul,Units.val_mul,he,map_add,map_polyVal,stretch_tau,dilation_map,
    stretch_top,mul_add,add_mul,hP _ t,adj_top,dilation_sub,dilation_scale,ev_nsmul]
  abel

theorem correct_homogeneous [IsAlgClosed K] (hs : stable T H)
    {i : ℕ} {g : GroupMatrices n (Jet K (i+2))} (hg : Point H g)
    (hP : equivariant T a P) (h0 : polyVal (0 : K) P = 1)
    (h : (down K (jetI K) i).toRingHom.mapMatrix g.val = polyVal (tau K (i+1)) P) :
    ∃ (Y : Mat n K) (v : GroupMatrices n (Jet K (i+2))),
      weight T ((i+1) • a) Y ∧ Point H v ∧
      v.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y := by
  obtain ⟨Z,hZ⟩ := layer_extract h
  have base (X : Mat n K) {u : GroupMatrices n (Jet K (i+2))} (z : Jet K (i+2))
      (hz : evaluateZero K (i+1) z = 0)
      (he : u.val = polyVal z P + dilation (topCoeff K i) X) :
      Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom u = 1 := by
    apply Units.ext
    change (evaluateZero K (i+1)).toRingHom.mapMatrix u.val = 1
    rw [he,map_add,map_polyVal,hz,h0,top_reduce,add_zero]
  have ht : evaluateZero K (i+1) (tau K (i+2)) = 0 := fromJet_tau _ _ _
  have hz (t : SplitPoints r K) : (T.t t).val * Z * ((T.t t)⁻¹).val -
      ev ((i+1) • a) t • Z ∈ tangent H := by
    let f := stretch (i+2) (ev a t)
    refine diff_tangent (conj_point _ (hs t) hg) (hg.map f) ?_ (leading_error hP hZ t)
    apply base ((ev a t)^(i+1) • Z) (f (tau K (i+2)))
    · rw [show f = _ from rfl,stretch_tau,map_mul,ht,mul_zero]
    · change f.toRingHom.mapMatrix g.val = _
      unfold f
      rw [hZ,map_add,map_polyVal,dilation_map,stretch_top,dilation_scale]
  obtain ⟨Y,hY,hy⟩ := relative T (tangent H) _ Z hz
  obtain ⟨v,hv,e⟩ := tangent_adjust hg (base Z _ ht hZ) ((tangent H).neg_mem hy)
  refine ⟨Y,v,hY,hv,?_⟩
  rw [e,hZ,neg_sub,dilation_sub]
  abel

theorem exact_top {i : ℕ} {Y Z : Mat n K} {g : GroupMatrices n (Jet K (i+2))}
    (hP : equivariant T a P)
    (hg : g.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y)
    (hQ : equivariant T a Q)
    (he : (g⁻¹).val = polyVal (tau K (i+2)) Q + dilation (topCoeff K i) Z)
    (hw : weight T ((i+1) • a) Y) :
    weight T ((i+1) • a) Z := by
  intro t
  have e := leading_error hP hg t
  rw [hw t, sub_self, dilation_eq_zero] at e
  let u := extGL (Jet K (i+2)) (T.t t)
  let f := stretch (i+2) (ev a t)
  have eg : u*g*u⁻¹ = Matrix.GeneralLinearGroup.map f.toRingHom g :=
    Units.ext (sub_eq_zero.mp e)
  have ei : u*g⁻¹*u⁻¹ = Matrix.GeneralLinearGroup.map f.toRingHom g⁻¹ := by
    rw [map_inv,← eg,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have b := leading_error hQ he t
  rw [ei,sub_self] at b
  apply sub_eq_zero.mp
  exact dilation_inj (i := i) (b.symm.trans (dilation_eq_zero _).symm)

end
end FL
end

section
namespace FL
noncomputable section
open ST ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem finite_weights (T : TorusChart r G) :
    Set.Finite {a : Weight r | ∃ X : Mat n K, X ≠ 0 ∧ weight T a X} := by
  classical
  obtain ⟨s,hs⟩ := matrix_spectrum T
  apply s.finite_toSet.subset
  rintro a ⟨X,hX,hw⟩
  by_contra ha
  obtain ⟨f,he,hf⟩ := hs X
  let v := fun b : Weight r => if b = a then X else 0
  let w := fun b => if b ∈ s then f b else 0
  have h (t : SplitPoints r K) :
      ∑ b ∈ insert a s, ev b t • v b = ∑ b ∈ insert a s, ev b t • w b := by
    rw [Finset.sum_eq_single a]
    · unfold v
      rw [ite_eq_left rfl, ← hw t, ← he, Matrix.mul_sum, Matrix.sum_mul]
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans
        (Finset.sum_subset (Finset.subset_insert a s) (fun b _ hb => ?_))
      · simpa only [w,ite_eq_left hb] using hf b hb t
      · simp [w,hb]
    · intro b _ hb
      simp [v,hb]
    · simp
  have e := ST.coeffs _ v w h a (Finset.mem_insert_self _ _)
  change a ∉ s at ha
  exact hX (by simpa [v,w,ha] using e)

theorem finite_occurs (T : TorusChart r G) (H : Subgroup (MatGroup n K)) :
    Set.Finite {a : Weight r | occurs T H a} := by
  apply (finite_weights T).subset
  rintro a ⟨X,_,hx,hw⟩
  exact ⟨X,hx,hw⟩

theorem high (T : TorusChart r G) {a : Weight r} (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → ∀ X : Mat n K, weight T (i • a) X → X = 0 := by
  have hf := (finite_weights T).preimage (IsAddTorsionFree.nsmul_left_injective ha).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N, fun i hi X hw => ?_⟩
  by_contra hX
  exact hi.not_ge (hN (show i ∈ (fun m : ℕ => m • a) ⁻¹'
    {b : Weight r | ∃ Y : Mat n K, Y ≠ 0 ∧ weight T b Y} from ⟨X,hX,hw⟩))

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

def realized (H : Subgroup (MatGroup n K)) (d : ℕ) (P Q : Mat n K[X]) : Prop :=
  ∃ g : GroupMatrices n (Jet K d), Point H g ∧
    g.val = polyVal (tau K d) P ∧ (g⁻¹).val = polyVal (tau K d) Q

theorem down_tau (K : Type) [Field K] (i : ℕ) :
    down K (jetI K) i (tau K (i+2)) = tau K (i+1) :=
  Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := jetI K)
    (show i+1 ≤ i+2 by omega)) X

theorem realized.down {i : ℕ} (h : realized H (i+2) P Q) : realized H (i+1) P Q := by
  obtain ⟨g,hg,he,hq⟩ := h
  let f := ST.down K (jetI K) i
  refine ⟨_,hg.map f,?_,?_⟩
  · change f.toRingHom.mapMatrix g.val = _
    rw [he,map_polyVal,down_tau]
  · rw [← map_inv]
    change f.toRingHom.mapMatrix (g⁻¹).val = _
    rw [hq,map_polyVal,down_tau]

theorem realized.lower {d : ℕ} (h : realized H d P Q) (e : ℕ)
    (he : 1 ≤ e) (hle : e ≤ d) : realized H e P Q := by
  induction d,hle using Nat.le_induction with
  | base => exact h
  | succ d hd ih =>
    obtain ⟨j,rfl⟩ : ∃ j, d=j+1 := ⟨d-1,by omega⟩
    exact ih h.down

variable {Y : Mat n K}

structure Seed (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (a : Weight r) (Y : Mat n K) (i : ℕ) (P Q : Mat n K[X]) : Prop where
  ph : equivariant T a P
  qh : equivariant T a Q
  p0 : polyVal (0 : K) P = 1
  q0 : polyVal (0 : K) Q = 1
  p1 : polyVal (tau K 2) P = 1 + dilation (tau K 2) Y
  atJet : realized H (i+2) P Q

theorem first_seed (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ P Q, Seed T H a Y 0 P Q := by
  let Z := dilation (X^(1:ℕ) : K[X]) Y
  have he : equivariant T a Z := eqv_mono T a 1 (by simpa using hw)
  obtain ⟨g,hg,hg'⟩ := (mem_tangent_iff H Y).mp hy
  have hz : polyVal (0 : K) Z = 0 := by rw [show Z = _ from rfl,polyVal_top,pow_one,dilation_zero]
  have hz' : polyVal (tau K 2) Z = dilation (tau K 2) Y := by
    rw [show Z = _ from rfl,polyVal_top,pow_one]
  have hP : polyVal (tau K 2) (1 + Z) = 1 + dilation (tau K 2) Y := by
    rw [map_add,map_one,hz']
  refine ⟨1+Z,1-Z,equivariant.add (eqv_one T a) he,equivariant.sub (eqv_one T a) he,?_,?_,hP,?_⟩
  · rw [map_add,map_one,hz,add_zero]
  · rw [map_sub,map_one,hz,sub_zero]
  · refine ⟨g,hg,hg'.trans hP.symm,?_⟩
    change (g⁻¹).val = polyVal (tau K 2) (1-Z)
    rw [map_sub,map_one,hz']
    apply g.isUnit.mul_right_inj.mp
    rw [show g.val * (g⁻¹).val = 1 from g.val_inv,hg']
    exact (smallUnit (tau K 2) (by rw [← pow_two,tau_pow]) Y).symm

theorem polyVal_later (Z : Mat n K) {d : ℕ} (hd : 2 ≤ d) :
    polyVal (tau K 2) (dilation (X^d : K[X]) Z) = 0 := by
  rw [polyVal_top,pow_eq_zero_of_le hd (tau_pow K 2),dilation_zero]

theorem polyVal_base (Z : Mat n K) {d : ℕ} (hd : 0 < d) :
    polyVal (0 : K) (dilation (X^d : K[X]) Z) = 0 := by
  rw [polyVal_top,zero_pow hd.ne',dilation_zero]

variable [IsAlgClosed K]

theorem extend_pair (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {i : ℕ} (h : realized H (i+1) P Q) (hP : equivariant T a P) (hQ : equivariant T a Q)
    (h0 : polyVal (0 : K) P = 1) :
    ∃ Z W : Mat n K, weight T ((i+1) • a) Z ∧ weight T ((i+1) • a) W ∧
      realized H (i+2) (P + dilation (X^(i+1) : K[X]) Z)
        (Q + dilation (X^(i+1) : K[X]) W) := by
  obtain ⟨g,hg,hp,hq⟩ := h
  let f := ST.down K (jetI K) i
  have hf : Function.Surjective f :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := jetI K)
      (show i+1 ≤ i+2 by omega))
  have hnil : IsNilpotent (RingHom.ker f) := ⟨2,layer_sq (jetI K) i⟩
  obtain ⟨u,hu,hug⟩ := ST.lift hi hc f hf hnil hg
  have hu' : f.toRingHom.mapMatrix u.val = polyVal (tau K (i+1)) P :=
    (congrArg Units.val hug).trans hp
  obtain ⟨Z,v,hZ,hv,he⟩ := correct_homogeneous hs hu hP h0 hu'
  have hv' : Matrix.GeneralLinearGroup.map f.toRingHom v = g := by
    apply Units.ext
    change f.toRingHom.mapMatrix v.val = g.val
    rw [he,map_add,map_polyVal,down_tau,layer_cut,hp,add_zero]
  have hr : f.toRingHom.mapMatrix (v⁻¹).val = polyVal (tau K (i+1)) Q := by
    have hh : Matrix.GeneralLinearGroup.map f.toRingHom v⁻¹ = g⁻¹ :=
      by rw [map_inv,hv']
    exact (congrArg Units.val hh).trans hq
  obtain ⟨W,hW⟩ := layer_extract hr
  refine ⟨Z,W,hZ,exact_top hP he hQ hW hZ,v,hv,?_,?_⟩
  · rw [map_add,polyVal_top]; exact he
  · rw [map_add,polyVal_top]; exact hW

theorem seed_step (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {i : ℕ} (h : Seed T H a Y i P Q) :
    ∃ Z W : Mat n K, weight T ((i+2) • a) Z ∧ weight T ((i+2) • a) W ∧
      Seed T H a Y (i+1) (P + dilation (X^(i+2) : K[X]) Z)
        (Q + dilation (X^(i+2) : K[X]) W) := by
  obtain ⟨Z,W,hZ,hW,hw⟩ := extend_pair hi hc hs h.atJet h.ph h.qh h.p0
  refine ⟨Z,W,hZ,hW,equivariant.add h.ph (eqv_mono _ _ _ hZ),equivariant.add h.qh (eqv_mono _ _ _ hW),
    ?_,?_,?_,hw⟩
  · rw [map_add,h.p0,polyVal_base Z (by omega),add_zero]
  · rw [map_add,h.q0,polyVal_base W (by omega),add_zero]
  · rw [map_add,h.p1,polyVal_later Z (by omega),add_zero]

theorem realize_all (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    (ha : a ≠ 0) (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ P Q : Mat n K[X], Seed T H a Y 0 P Q ∧ ∀ i : ℕ, realized H (i+2) P Q := by
  have ex (i : ℕ) : ∃ P Q, Seed T H a Y i P Q := by
    induction i with
    | zero => exact first_seed hy hw
    | succ i ih =>
      obtain ⟨p,q,h⟩ := ih
      obtain ⟨Z,W,_,_,hz⟩ := seed_step hi hc hs h
      exact ⟨_,_,hz⟩
  obtain ⟨N,hn⟩ := high T ha
  obtain ⟨p,q,h⟩ := ex N
  have all (i : ℕ) (hi' : N ≤ i) : Seed T H a Y i p q := by
    induction i,hi' using Nat.le_induction with
    | base => exact h
    | succ i hni ih =>
      obtain ⟨Z,W,hZ,hW,hh⟩ := seed_step hi hc hs ih
      rw [hn _ (by omega) _ hZ,hn _ (by omega) _ hW,dilation_eq_zero,add_zero,add_zero] at hh
      exact hh
  have jets (i : ℕ) : realized H (i+2) p q :=
    (all (N+i) (by omega)).atJet.lower _ (by omega) (by omega)
  exact ⟨p,q,⟨h.ph,h.qh,h.p0,h.q0,h.p1,jets 0⟩,jets⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

theorem actual (h : ∀ i, realized H (i+2) P Q) :
    ∃ g : GroupMatrices n K[X], Point H g ∧ g.val = P ∧ (g⁻¹).val = Q := by
  have hi : P * Q = 1 := by
    apply polyVal_all
    intro d hd
    obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
    obtain ⟨g,_,e,e'⟩ := h i
    rw [map_mul,map_one,← e,← e']
    exact g.val_inv
  let x : GroupMatrices n K[X] := Units.mkOfMulEqOne P Q hi
  refine ⟨x,?_,rfl,rfl⟩
  intro p hp
  apply cut_all
  intro d hd
  obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
  obtain ⟨g,hg,hp',_⟩ := h i
  let f := Polynomial.aeval (R := K) (tau K (i+2))
  have hm : Matrix.GeneralLinearGroup.map f.toRingHom x = g := Units.ext hp'.symm
  have hv : (fun j => f (vec x j)) = vec g := by
    rw [← hm]
    exact funext fun j => (vec_map f.toRingHom x j).symm
  rw [← cut_aeval,map_zero,MvPolynomial.comp_aeval_apply]
  exact (by rw [hv];exact hg p hp :
    (MvPolynomial.aeval (fun j => f (vec x j))) p = 0)

structure Curve (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r)
    (Y : Mat n K) (g : GroupMatrices n K[X]) : Prop where
  mem : Point H g
  eqv : equivariant T a g.val
  eqvinv : equivariant T a (g⁻¹).val
  zero : polyVal (0 : K) g.val = 1
  one : polyVal (tau K 2) g.val = 1 + dilation (tau K 2) Y

theorem curve [IsAlgClosed K] (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {a : Weight r} (ha : a ≠ 0) {Y : Mat n K} (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ g : GroupMatrices n K[X], Curve T H a Y g := by
  obtain ⟨P,Q,h,hj⟩ := realize_all hi hc hs ha hy hw
  obtain ⟨g,hg,rfl,rfl⟩ := actual hj
  exact ⟨g,hg,h.ph,h.qh,h.p0,h.p1⟩

def plug {R : Type} [CommRing R] [Algebra K R] (u : R) :
    GroupMatrices n K[X] →* GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (Polynomial.aeval (R := K) u).toRingHom

theorem plug_val {R : Type} [CommRing R] [Algebra K R] (u : R)
    (g : GroupMatrices n K[X]) : (plug u g).val = polyVal u g.val := rfl

theorem plug_conj {R : Type} [CommRing R] [Algebra K R] (u : R)
    (g : GroupMatrices n K[X]) (he : equivariant T a g.val) (t : SplitPoints r K) :
    extGL R (T.t t) * plug u g * (extGL R (T.t t))⁻¹ =
      plug (algebraMap K R (ev a t)*u) g := Units.ext (he u t)

theorem zero_plug {g : GroupMatrices n K[X]} (h0 : polyVal (0 : K) g.val = 1)
    (i : ℕ) : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom
    (plug (tau K (i+2)) g) = 1 := by
  apply Units.ext
  have ht : evaluateZero K (i+1) (tau K (i+2)) = 0 := fromJet_tau _ _ _
  change (evaluateZero K (i+1)).toRingHom.mapMatrix (polyVal _ g.val) = 1
  rw [map_polyVal,ht,h0]

theorem unique_curve (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a))
    {g h : GroupMatrices n K[X]} (hg : Point H g) (hh : Point H h)
    (eg : equivariant T a g.val) (eh : equivariant T a h.val)
    (h0 : polyVal (0 : K) h.val = 1)
    (h1 : polyVal (tau K 2) g.val = polyVal (tau K 2) h.val) : g = h := by
  apply Units.ext
  apply polyVal_all
  intro d hd
  induction d,hd using Nat.le_induction with
  | base => exact h1
  | succ d hd ih =>
    obtain ⟨i,rfl⟩ : ∃ i, d = i+1 := ⟨d-1,by omega⟩
    have hdown : (down K (jetI K) i).toRingHom.mapMatrix
        (polyVal (tau K (i+2)) g.val) = polyVal (tau K (i+1)) h.val := by
      rw [map_polyVal,down_tau,ih]
    obtain ⟨Z,hz⟩ := layer_extract hdown
    let f := Polynomial.aeval (R := K) (tau K (i+2))
    have ht : Z ∈ tangent H :=
      diff_tangent (hg.map f) (hh.map f) (zero_plug h0 i)
        (sub_eq_iff_eq_add'.mpr hz)
    have hw : weight T ((i+1) • a) Z := by
      intro t
      have heq := leading_error (g := plug (tau K (i+2)) g) eh hz t
      have he : Matrix.GeneralLinearGroup.map (stretch (i+2) (ev a t)).toRingHom
          (plug (tau K (i+2)) g) =
          plug (algebraMap K (Jet K (i+2)) (ev a t)*tau K (i+2)) g := by
        apply Units.ext
        change (stretch _ _).toRingHom.mapMatrix (polyVal _ g.val) = polyVal _ g.val
        rw [map_polyVal,stretch_tau]
      rw [plug_conj _ g eg t,he,sub_self] at heq
      exact sub_eq_zero.mp (dilation_inj (i := i) (heq.symm.trans (dilation_eq_zero _).symm))
    have zn : Z = 0 := by
      by_contra hZ
      exact hm _ hd ⟨Z,ht,hZ,hw⟩
    rw [hz,zn,dilation_eq_zero,add_zero]

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

def resize (g : GroupMatrices n K[X]) (c : K) : GroupMatrices n K[X] :=
  plug (C c * X) g

theorem resize_val (g : GroupMatrices n K[X]) (c : K) :
    (resize g c).val = subVar g.val c := rfl

theorem Curve.fx (h : Curve T H a Y g) (c : K) :
    polyVal (tau K 2) (resize g c).val = 1 + dilation (tau K 2) (c • Y) := by
  have e := map_polyVal (stretch 2 c) (tau K 2) g.val
  rw [h.one,map_add,map_one,dilation_map,stretch_tau] at e
  rw [resize_val,eval_subVar,← e,dilation_scale]

theorem Curve.point (h : Curve T H a Y g) (hc : ZClosed H) (u : K) : plug u g ∈ H :=
  (h.mem.map (aeval u)).ofField hc

theorem Curve.actual_zero (h : Curve T H a Y g) : plug (0 : K) g = 1 :=
  Units.ext h.zero

theorem Curve.action (h : Curve T H a Y g) (t : SplitPoints r K) (u : K) :
    T.t t * plug u g * (T.t t)⁻¹ = plug (ev a t * u) g := by
  have e := plug_conj u g h.eqv t
  rw [extGL_self] at e
  exact e

theorem Curve.product (h : Curve T H a Y g)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) (u v : K) :
    resize g (u+v) = resize g u * resize g v := by
  have hp (c : K) : Point H (resize g c) := h.mem.map (aeval (C c * X))
  have he (c : K) : equivariant T a (resize g c).val :=
    equivariant.subVar h.eqv c
  have hz (c : K) : polyVal (0 : K) (resize g c).val = 1 := by
    rw [resize_val,eval_subVar,mul_zero,h.zero]
  apply unique_curve hm (hp _) ((hp u).mul (hp v)) (he _) (equivariant.mul (he _) (he _))
  · rw [Units.val_mul,map_mul,hz,hz,one_mul]
  · rw [Units.val_mul,map_mul,h.fx,h.fx,h.fx,add_smul,dilation_add]
    rw [add_mul,one_mul,mul_add,mul_one,dilation_mul,← pow_two,tau_pow,dilation_zero]
    abel

theorem Curve.add (h : Curve T H a Y g)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) (u v : K) :
    plug (u+v) g = plug u g * plug v g := by
  have e (c : K) : plug (1 : K) (resize g c) = plug c g := by
    apply Units.ext
    rw [plug_val,resize_val,eval_subVar,mul_one]
    rfl
  simpa only [map_mul,e] using congrArg (plug (1 : K)) (h.product hm u v)

theorem Curve.derivative (h : Curve T H a Y g) (i j : Fin n) :
    (g.val i j).coeff 1 = Y i j := by
  have hz : cut K 2 (g.val i j) =
      cut K 2 ((1 : Mat n K[X]) i j + X * C (Y i j)) := by
    rw [map_add,map_mul,cut_C,cut_X]
    have e := congrArg (fun M : Mat n (Jet K 2) => M i j) h.one
    dsimp only [polyVal_apply] at e
    rw [cut_aeval] at e
    have id : cut K 2 ((1 : Mat n K[X]) i j) = (1 : Mat n (Jet K 2)) i j :=
      congrArg (fun M : Mat n (Jet K 2) => M i j) (map_one (cut K 2).toRingHom.mapMatrix)
    rw [id]
    exact e
  have hl := X_pow_dvd_iff.mp (cut_eq.mp hz) 1 (by decide)
  rw [coeff_sub,sub_eq_zero,coeff_add,mul_comm X,coeff_C_mul,coeff_X] at hl
  have h1 : ((1 : Mat n K[X]) i j).coeff 1 = 0 := by
    rw [Matrix.one_apply]
    split
    · rw [← C_1,coeff_C]; simp
    · rw [coeff_zero]
  rw [h1,zero_add] at hl
  simpa using hl

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem extract_pow {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (ha : a ≠ 0) (s : Finset ℕ) (f : ℕ → V)
    (h : ∀ t : SplitPoints r K, (∑ i ∈ s, (ev a t)^i • f i) ∈ S) :
    ∀ i ∈ s, f i ∈ S := by
  intro i hi
  by_contra he
  have hz : S.mkQ (f i) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp he
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hz
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  have lin' : LinearIndependent K (fun (j : ℕ) (t : SplitPoints r K) => ev a t ^ j) := by
    have hs := lin.comp (fun j : ℕ => j • a) (IsAddTorsionFree.nsmul_left_injective ha)
    simpa only [Function.comp_def,ev_nsmul] using hs
  let c := fun j => l (S.mkQ (f j))
  have eq : ∑ j ∈ s, c j • (fun t : SplitPoints r K => ev a t ^ j) = 0 := by
    funext t
    have hb := congrArg l ((Submodule.Quotient.mk_eq_zero S).mpr (h t))
    change l (S.mkQ _) = _ at hb
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
    simpa only [mul_comm] using hb
  exact one_ne_zero (hl.symm.trans (linearIndependent_iff'.mp lin' s c eq i hi))

theorem coefficient (S : Submodule K K[X]) (ha : a ≠ 0) (p : K[X])
    (h : ∀ t : SplitPoints r K, aeval (C (ev a t) * X) p ∈ S) :
    ∀ i : ℕ, C (p.coeff i) * X^i ∈ S := by
  intro i
  let d := p.natDegree+i+1
  have hsum (t : SplitPoints r K) :
      ∑ j ∈ Finset.range d, ev a t ^ j • (C (p.coeff j) * X^j) ∈ S := by
    have e : aeval (C (ev a t) * X) p =
        ∑ j ∈ Finset.range d, ev a t ^ j • (C (p.coeff j) * X^j) := by
      calc
        _ = aeval (C (ev a t) * X) (∑ j ∈ Finset.range d, C (p.coeff j) * X^j) :=
          congrArg _ (as_sum_range_C_mul_X_pow' p (by dsimp [d]; omega))
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul,aeval_C,aeval_X_pow,mul_pow,Algebra.smul_def]
          change C (p.coeff j) * (C (ev a t)^j * X^j) =
            C (ev a t ^ j) * (C (p.coeff j)*X^j)
          rw [map_pow,mul_left_comm]
    rw [← e]
    exact h t
  exact extract_pow S ha (Finset.range d) (fun j => C (p.coeff j) * X^j) hsum i
    (Finset.mem_range.mpr (by dsimp [d]; omega))

omit [IsAlgClosed K] in
theorem evalX (P : Mat n K[X]) : polyVal (X : K[X]) P = P := by
  ext i j
  rw [polyVal_apply,aeval_X_left]
  rfl

def matrixAlg (g : GroupMatrices n K[X]) : Subalgebra K K[X] :=
  (MvPolynomial.aeval (R := K) (fun b : Fin n × Fin n => g.val b.1 b.2)).range

theorem coeff_in_matrixAlg (h : Curve T H a Y g) (ha : a ≠ 0) (i j : Fin n) (d : ℕ) :
    C ((g.val i j).coeff d) * X^d ∈ matrixAlg g := by
  apply coefficient (matrixAlg g).toSubmodule ha
  intro t
  let M := matrixAlg g
  have hM (k l : Fin n) : g.val k l ∈ M := ⟨MvPolynomial.X (k,l),MvPolynomial.aeval_X _ _⟩
  have e := h.eqv (X : K[X]) t
  rw [evalX] at e
  change polyVal (algebraMap K K[X] (ev a t) * X) g.val i j ∈ M
  rw [← e,Matrix.mul_apply]
  refine M.sum_mem fun k _ => M.mul_mem ?_ ?_
  · rw [Matrix.mul_apply]
    exact M.sum_mem fun l _ => M.mul_mem (M.algebraMap_mem _) (hM l k)
  · rw [show (extGL K[X] (T.t t))⁻¹ = extGL K[X] (T.t t)⁻¹ from (map_inv _ _).symm]
    exact M.algebraMap_mem _

theorem inversePolynomial (h : Curve T H a Y g) (ha : a ≠ 0) (hy : Y ≠ 0) :
    ∃ p : MvPolynomial (Fin n × Fin n) K, ∀ x : K,
      MvPolynomial.eval (fun b => (plug x g).val b.1 b.2) p = x := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  have hm := coeff_in_matrixAlg h ha i j 1
  rw [h.derivative,pow_one] at hm
  have hX : X ∈ matrixAlg g := by
    have k := (matrixAlg g).mul_mem ((matrixAlg g).algebraMap_mem (Y i j)⁻¹) hm
    change C (Y i j)⁻¹ * (C (Y i j) * X) ∈ matrixAlg g at k
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hij,map_one,one_mul] at k
  obtain ⟨p,hp⟩ := hX
  refine ⟨p,fun x => ?_⟩
  change MvPolynomial.aeval (R := K) (fun b : Fin n × Fin n => g.val b.1 b.2) p = X at hp
  have e := congrArg (Polynomial.aeval x) hp
  rw [MvPolynomial.comp_aeval_apply,Polynomial.aeval_X,MvPolynomial.aeval_eq_eval] at e
  exact e

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem Curve.rootMap (h : Curve T H a Y g) (hc : ZClosed H) (ha : a ≠ 0) (hy : Y ≠ 0)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) :
    RootMap T H a (fun x => plug x g) := by
  refine ⟨ha,h.actual_zero,h.add hm,h.point hc,?_,inversePolynomial h ha hy,h.action⟩
  intro i j
  refine ⟨g.val i j, fun x => ?_⟩
  rw [plug_val,polyVal_apply,aeval_def]
  exact eval₂_at_apply (RingHom.id K) (r := x) (p := g.val i j)

theorem root (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {a : Weight r} (ha : a ≠ 0) (ho : occurs T H a)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) :
    Positive T H a := by
  obtain ⟨Y,hy,hn,hw⟩ := ho
  obtain ⟨g,hg⟩ := curve T H hi hc hs ha hy hw
  exact ⟨_,hg.rootMap hc ha hn hm⟩

end
end FL
end
