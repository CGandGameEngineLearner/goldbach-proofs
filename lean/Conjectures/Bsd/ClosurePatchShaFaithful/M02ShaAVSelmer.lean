import Conjectures.Bsd.ClosurePatchShaFaithful.M01ShaAVCore

/-!
Faithful sugar-free, zero-instance, zero-lemma export of the Selmer algebra and
Corollary 1.10 statement layer of OAI/NumberTheory/ShaAV.lean.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV.lean
  OAI/NumberTheory/ShaAV/Statement/{SelmerAlgebra,Selmer}.lean

Note: Local `letI` and inline `have` terms replace upstream `instance` and helper
`lemma` declarations so zero extra theorems, lemmas, or instances are exported.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaFaithful.SAV

open AlgebraicGeometry CategoryTheory Filter Topology
open IsDedekindDomain NumberField
open scoped MonObj TensorProduct

/-! ## Selmer algebra (Statement/SelmerAlgebra.lean) -/

namespace Selmer

variable (p : ℕ) [Fact p.Prime] (S : Type*) [AddCommGroup S]

/-- `ℤ_p` as a submodule of `ℚ_p`. -/
def integers : Submodule ℤ_[p] ℚ_[p] := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

/-- `ℚ_p / ℤ_p`. -/
abbrev QpZp := ℚ_[p] ⧸ integers p

/-- Class of `p^(-n)` in `ℚ_p / ℤ_p`. -/
def basic (n : ℕ) : QpZp p := (integers p).mkQ ((p : ℚ_[p]) ^ n)⁻¹

def corank := Module.rank ℤ_[p] (S →+ QpZp p)

/-- `p`-adic Tate module `Hom(ℚ_p/ℤ_p, S)`. -/
def Tp := QpZp p →+ S

def tpAddCommGroup : AddCommGroup (Tp p S) :=
  inferInstanceAs (AddCommGroup (QpZp p →+ S))

def Tp.asHom {p : ℕ} [Fact p.Prime] {S : Type*} [AddCommGroup S] :
    @AddEquiv (Tp p S) (QpZp p →+ S)
      (tpAddCommGroup p S).toAdd (inferInstance : Add (QpZp p →+ S)) :=
  letI := tpAddCommGroup p S
  AddEquiv.refl (QpZp p →+ S)

def tpModule :
    letI := tpAddCommGroup p S
    Module ℤ_[p] (Tp p S) :=
  letI := tpAddCommGroup p S
  { smul := fun a t =>
      Tp.asHom.symm
        { toFun := fun x => Tp.asHom t (a • x)
          map_zero' := by rw [smul_zero, map_zero]
          map_add' := fun x y => by rw [smul_add, map_add] }
    one_smul := fun t => Tp.asHom.injective <| AddMonoidHom.ext fun x => by
      change Tp.asHom t ((1 : ℤ_[p]) • x) = Tp.asHom t x
      rw [one_smul]
    mul_smul := fun a b t => Tp.asHom.injective <| AddMonoidHom.ext fun x => by
      change Tp.asHom t ((a * b) • x) = Tp.asHom t (b • (a • x))
      rw [mul_comm, mul_smul]
    smul_zero := fun _ => Tp.asHom.injective <| AddMonoidHom.ext fun _ => rfl
    smul_add := fun _ _ _ => Tp.asHom.injective <| AddMonoidHom.ext fun _ => rfl, add_smul := fun a b t => Tp.asHom.injective <| AddMonoidHom.ext fun x => by
      change Tp.asHom t ((a + b) • x) = Tp.asHom t (a • x) + Tp.asHom t (b • x)
      rw [add_smul, map_add]
    zero_smul := fun t => Tp.asHom.injective <| AddMonoidHom.ext fun x => by
      change Tp.asHom t ((0 : ℤ_[p]) • x) = 0
      rw [zero_smul, map_zero] }

def Tp.map {T : Type*} [AddCommGroup T] (f : S →+ T) :
    letI := tpAddCommGroup p S
    letI := tpAddCommGroup p T
    letI := tpModule p S
    letI := tpModule p T
    Tp p S →ₗ[ℤ_[p]] Tp p T :=
  letI := tpAddCommGroup p S
  letI := tpAddCommGroup p T
  letI := tpModule p S
  letI := tpModule p T
  { toFun := fun t => Tp.asHom.symm (f.comp (Tp.asHom t))
    map_add' := fun _ _ => Tp.asHom.injective (AddMonoidHom.ext fun _ => f.map_add _ _)
    map_smul' := fun _ _ => Tp.asHom.injective (AddMonoidHom.ext fun _ => rfl) }

/-- Rational Tate module `ℚ_p ⊗_{ℤ_p} T_p(S)`. -/
abbrev Vp :=
  letI := tpAddCommGroup p S
  letI := tpModule p S
  ℚ_[p] ⊗[ℤ_[p]] Tp p S

def Vp.map {S : Type*} [AddCommGroup S] {T : Type*} [AddCommGroup T] (f : S →+ T) :
    letI := tpAddCommGroup p S
    letI := tpAddCommGroup p T
    letI := tpModule p S
    letI := tpModule p T
    Vp p S →ₗ[ℚ_[p]] Vp p T :=
  letI := tpAddCommGroup p S
  letI := tpAddCommGroup p T
  letI := tpModule p S
  letI := tpModule p T
  (Tp.map p S f).baseChange ℚ_[p]

/-- For `K : ℚ_p/ℤ_p ⊗ M → S`, send `m` to `d ↦ K(d ⊗ m)`. -/
def pointTate {p : ℕ} [Fact p.Prime] {M S : Type*} [AddCommGroup M] [AddCommGroup S]
    (K : QpZp p ⊗[ℤ] M →+ S) (m : M) : Tp p S :=
  letI := tpAddCommGroup p S
  Tp.asHom.symm <| K.comp <| ((TensorProduct.mk ℤ _ _).flip m).toAddMonoidHom

/-- Divisibility as an abelian group. -/
def IsDivisible {S : Type*} [AddCommGroup S] (H : AddSubgroup S) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x ∈ H, ∃ y ∈ H, n • y = x

end Selmer

/-! ## Level-n and p^∞ Selmer groups (Statement/Selmer.lean) -/

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K] [Algebra k K]

/-- Cocycles with coefficients in `A[n]`. -/
def Zn (n : ℕ) :
    @AddSubgroup (A.Z K)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  { carrier := {z | n • z = 0}
    zero_mem' := smul_zero _, add_mem' := fun h h' => (smul_add _ _ _).trans (by rw [h, h', add_zero])
    neg_mem' := fun h => (smul_neg _ _).trans (by rw [h, neg_zero]) }

/-- Coboundaries of points of `A[n]`. -/
def Bn (n : ℕ) :
    @AddSubgroup (A.Zn K n)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  { carrier := {z | ∃ Q, n • Q = 0 ∧ A.d K Q = z.val}
    zero_mem' := ⟨0, smul_zero _, (A.d K).map_zero⟩, add_mem' := by
      rintro _ _ ⟨Q, hQ, eQ⟩ ⟨R, hR, eR⟩
      exact ⟨Q + R, by rw [smul_add, hQ, hR, add_zero], by rw [map_add, eQ, eR]; rfl⟩
    neg_mem' := by
      rintro _ ⟨Q, hQ, eQ⟩
      exact ⟨-Q, by rw [smul_neg, hQ, neg_zero], by rw [map_neg, eQ]; rfl⟩ }

/-- `H¹(K, A[n])`. -/
def Hn (n : ℕ) : Type :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  A.Zn K n ⧸ A.Bn K n

def hnAddCommGroup (n : ℕ) : AddCommGroup (A.Hn K n) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  inferInstanceAs (AddCommGroup (A.Zn K n ⧸ A.Bn K n))

def mkHn (n : ℕ) :
    @AddMonoidHom (A.Zn K n) (A.Hn K n)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance)
      (A.hnAddCommGroup K n).toAddZeroClass.toAddZero :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  QuotientAddGroup.mk' _

def resZn {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : Lift k K L) (n : ℕ) :
    @AddMonoidHom (A.Zn K n) (A.Zn L n)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure L)
        infer_instance) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  letI := A.pointAddCommGroup (AlgebraicClosure L)
  ((A.resZ f).comp (A.Zn K n).subtype).codRestrict _ (fun z => by
    change n • A.resZ f z.val = 0
    rw [← map_nsmul, show n • z.val = 0 from z.property, map_zero])

def resHn {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : Lift k K L) (n : ℕ) :
    @AddMonoidHom (A.Hn K n) (A.Hn L n)
      (A.hnAddCommGroup K n).toAddZeroClass.toAddZero
      (A.hnAddCommGroup L n).toAddZeroClass.toAddZero := by
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  letI := A.pointAddCommGroup (AlgebraicClosure L)
  have map_act_h : ∀ (σ : GK L) (P : A.Point (AlgebraicClosure K)),
      A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
    intro σ P
    have hres_spec : ∀ x : AlgebraicClosure K, f.top (f.res σ x) = σ (f.top x) := by
      intro x
      unfold Lift.res
      exact (show ∃ τ : GK K, ∀ y, f.top (τ y) = σ (f.top y) from by
        let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (galHom k σ).comp f.top
        have h : ∀ y, f.top (algebraMap K _ y) = g (algebraMap K _ y) := by
          intro y
          change f.top (algebraMap K _ y) = σ (f.top (algebraMap K _ y))
          rw [f.comm, AlgEquiv.commutes]
        let _ := f.top.toRingHom.toAlgebra
        let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
        have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
          .of_algebraMap_eq fun _ => rfl
        let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
          { g.toRingHom with commutes' := fun y => (h y).symm }
        exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩).choose_spec x
    have hcomp : f.top.comp (galHom k (f.res σ)) = (galHom k σ).comp f.top :=
      AlgHom.ext hres_spec
    have specMap_comp_h : ∀ {R S T : Type} [CommRing R] [Algebra k R]
        [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
        (g : S →ₐ[k] T) (h' : R →ₐ[k] S),
        specMap (g.comp h') = specMap g ≫ specMap h' := by
      intro R S T _ _ _ _ _ _ g h'
      ext1
      exact Spec.map_comp (CommRingCat.ofHom h'.toRingHom) (CommRingCat.ofHom g.toRingHom)
    change specMap f.top ≫ (specMap (galHom k (f.res σ)) ≫ Additive.toMul P) =
      specMap (galHom k σ) ≫ (specMap f.top ≫ Additive.toMul P)
    rw [← Category.assoc, ← Category.assoc, ← specMap_comp_h, ← specMap_comp_h, hcomp]
  exact QuotientAddGroup.map _ _ (A.resZn f n) (by
    rintro z ⟨Q, hQ, eQ⟩
    refine ⟨A.map f.top Q, by rw [← map_nsmul, hQ, map_zero], ?_⟩
    have hres_d : A.resZ f (A.d K Q) = A.d L (A.map f.top Q) :=
      Subtype.ext (funext fun σ => by
        change A.map f.top (A.act (f.res σ) Q - Q) =
          A.act σ (A.map f.top Q) - A.map f.top Q
        rw [map_sub, map_act_h])
    exact hres_d.symm.trans (congrArg (A.resZ f) eQ))

def incZn {n m : ℕ} (h : n ∣ m) :
    @AddMonoidHom (A.Zn K n) (A.Zn K m)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  AddSubgroup.inclusion (fun x hz => by
    obtain ⟨s, rfl⟩ := h
    change (n * s) • x = 0
    rw [mul_comm, mul_smul, hz, smul_zero])

def incHn {n m : ℕ} (h : n ∣ m) :
    @AddMonoidHom (A.Hn K n) (A.Hn K m)
      (A.hnAddCommGroup K n).toAddZeroClass.toAddZero
      (A.hnAddCommGroup K m).toAddZeroClass.toAddZero :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  QuotientAddGroup.map _ _ (A.incZn K h) (by
    rintro z ⟨Q, hQ, eQ⟩
    obtain ⟨s, rfl⟩ := h
    exact ⟨Q, by rw [mul_comm, mul_smul, hQ, smul_zero], eQ⟩)

/-- Inclusion of `K`-points into geometric points. -/
def toGeom :
    @AddMonoidHom (A.Point K) (A.Point (AlgebraicClosure K))
      (A.pointAddCommGroup K).toAddZeroClass.toAddZero
      (A.pointAddCommGroup (AlgebraicClosure K)).toAddZeroClass.toAddZero :=
  A.map (IsScalarTower.toAlgHom k K (AlgebraicClosure K))

/-- `x ∈ H¹(K, A[n])` is the Kummer class of `P ∈ A(K)`. -/
def IsKummer (n : ℕ) (P : A.Point K) (x : A.Hn K n) : Prop :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  ∃ Q, n • Q = A.toGeom K P ∧
    ∃ z : A.Zn K n, A.d K Q = z.val ∧ A.mkHn K n z = x

/-- Level-`n` Selmer group `Sel^(n)(A/K)`. -/
def Sel [NumberField K] (n : ℕ) :
    @AddSubgroup (A.Hn K n) (A.hnAddCommGroup K n).toAddGroup := by
  letI := A.hnAddCommGroup K n
  refine
    { carrier := {x | ∀ v : Place K,
        letI := v.normedField.toField
        letI := v.algebra (k := k)
        ∃ P, A.IsKummer v.Completion n P (A.resHn (v.lift k) n x)}
      zero_mem' := fun v => by
        letI := v.normedField.toField
        letI := v.algebra (k := k)
        letI := A.pointAddCommGroup v.Completion
        letI := A.pointAddCommGroup (AlgebraicClosure v.Completion)
        letI := A.hnAddCommGroup v.Completion n
        rw [map_zero]
        exact ⟨0, 0, by simp, 0, (A.d v.Completion).map_zero, (A.mkHn v.Completion n).map_zero⟩, add_mem' := fun {a b} ha hb v => by
        letI := v.normedField.toField
        letI := v.algebra (k := k)
        letI := A.pointAddCommGroup v.Completion
        letI := A.pointAddCommGroup (AlgebraicClosure v.Completion)
        letI := A.hnAddCommGroup v.Completion n
        rw [map_add]
        obtain ⟨P, Q, hQ, z, eQ, hz⟩ := ha v
        obtain ⟨P', R, hR, z', eR, hz'⟩ := hb v
        exact ⟨P + P', Q + R, by rw [smul_add, hQ, hR, map_add], z + z',
          by rw [map_add, eQ, eR]; rfl, by rw [map_add, hz, hz']⟩
      neg_mem' := fun {a} ha v => by
        letI := v.normedField.toField
        letI := v.algebra (k := k)
        letI := A.pointAddCommGroup v.Completion
        letI := A.pointAddCommGroup (AlgebraicClosure v.Completion)
        letI := A.hnAddCommGroup v.Completion n
        rw [map_neg]
        obtain ⟨P, Q, hQ, z, eQ, hz⟩ := ha v
        exact ⟨-P, -Q, by rw [smul_neg, hQ, map_neg], -z,
          by rw [map_neg, eQ]; rfl, by rw [map_neg, hz]⟩ }

/-- Transition map `Sel^(p^i)(A/K) → Sel^(p^j)(A/K)` for `i ≤ j`. -/
def transition [NumberField K] (p i j : ℕ) (h : i ≤ j) :
    letI := A.hnAddCommGroup K (p ^ i)
    letI := A.hnAddCommGroup K (p ^ j)
    A.Sel K (p ^ i) →+ A.Sel K (p ^ j) :=
  letI := A.hnAddCommGroup K (p ^ i)
  letI := A.hnAddCommGroup K (p ^ j)
  ((A.incHn K (pow_dvd_pow p h)).comp (A.Sel K (p ^ i)).subtype).codRestrict _ (fun x v => by
    letI := v.normedField.toField
    letI := v.algebra (k := k)
    letI := A.pointAddCommGroup v.Completion
    letI := A.pointAddCommGroup (AlgebraicClosure K)
    letI := A.pointAddCommGroup (AlgebraicClosure v.Completion)
    letI := A.hnAddCommGroup v.Completion (p ^ i)
    letI := A.hnAddCommGroup v.Completion (p ^ j)
    obtain ⟨P, Q, hQ, z, eQ, hz⟩ := x.property v
    have hcomm : A.resHn (v.lift k) (p ^ j) (A.incHn K (pow_dvd_pow p h) x.val) =
        A.incHn v.Completion (pow_dvd_pow p h) (A.resHn (v.lift k) (p ^ i) x.val) := by
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective (A.Bn K (p ^ i)) x.val
      rw [← hw]
      rfl
    have he : p ^ j = p ^ (j - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel h]
    change ∃ _, A.IsKummer v.Completion (p ^ j) _
      (A.resHn (v.lift k) (p ^ j) (A.incHn K (pow_dvd_pow p h) x.val))
    rw [hcomm, ← hz]
    exact ⟨p ^ (j - i) • P, Q, by rw [he, mul_smul, hQ, map_nsmul],
      A.incZn v.Completion (pow_dvd_pow p h) z, eQ, rfl⟩)

def selDirectedSystem [NumberField K] (p : ℕ) :
    letI : ∀ i, AddCommGroup (A.Sel K (p ^ i)) :=
      fun i =>
        letI := A.hnAddCommGroup K (p ^ i)
        inferInstance
    DirectedSystem (fun i => A.Sel K (p ^ i)) (fun i j h => A.transition K p i j h) :=
  letI : ∀ i, AddCommGroup (A.Sel K (p ^ i)) :=
    fun i =>
      letI := A.hnAddCommGroup K (p ^ i)
      inferInstance
  { map_self := fun {i} x => by
      apply Subtype.ext
      letI := A.pointAddCommGroup (AlgebraicClosure K)
      change A.incHn K _ x.val = x.val
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (A.Bn K (p ^ i)) x.val
      rw [← hz]
      rfl
    map_map := fun {k' j i} h h' x => by
      apply Subtype.ext
      letI := A.pointAddCommGroup (AlgebraicClosure K)
      change A.incHn K (pow_dvd_pow p h') (A.incHn K (pow_dvd_pow p h) x.val) =
        A.incHn K (pow_dvd_pow p (h.trans h')) x.val
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (A.Bn K (p ^ i)) x.val
      rw [← hz]
      rfl }

/-- The `p^∞` Selmer group `Sel^(p^∞)(A/K)`. -/
def SelInf [NumberField K] (p : ℕ) : Type :=
  letI : ∀ i, AddCommGroup (A.Sel K (p ^ i)) :=
    fun i =>
      letI := A.hnAddCommGroup K (p ^ i)
      inferInstance
  letI := A.selDirectedSystem K p
  AddCommGroup.DirectLimit (fun i => A.Sel K (p ^ i)) (A.transition K p)

def selInfAddCommGroup [NumberField K] (p : ℕ) : AddCommGroup (A.SelInf K p) :=
  letI : ∀ i, AddCommGroup (A.Sel K (p ^ i)) :=
    fun i =>
      letI := A.hnAddCommGroup K (p ^ i)
      inferInstance
  letI := A.selDirectedSystem K p
  inferInstanceAs
    (AddCommGroup (AddCommGroup.DirectLimit (fun i => A.Sel K (p ^ i)) (A.transition K p)))

def ofLevel [NumberField K] (p i : ℕ) :
    letI := A.hnAddCommGroup K (p ^ i)
    letI := A.selInfAddCommGroup K p
    A.Sel K (p ^ i) →+ A.SelInf K p :=
  letI : ∀ j, AddCommGroup (A.Sel K (p ^ j)) :=
    fun j =>
      letI := A.hnAddCommGroup K (p ^ j)
      inferInstance
  letI := A.selDirectedSystem K p
  AddCommGroup.DirectLimit.of (fun j => A.Sel K (p ^ j)) (A.transition K p) i

/-- Kummer compatibility predicate for `κ : ℚ_p/ℤ_p ⊗ A(K) → Sel^(p^∞)(A/K)`. -/
def KummerFormula [NumberField K] (p : ℕ) [Fact p.Prime]
    (κ :
      letI := A.pointAddCommGroup K
      letI := A.selInfAddCommGroup K p
      Selmer.QpZp p ⊗[ℤ] A.Point K →+ A.SelInf K p) : Prop :=
  letI := A.pointAddCommGroup K
  letI := A.selInfAddCommGroup K p
  ∀ (i : ℕ) (P : A.Point K),
    letI := A.hnAddCommGroup K (p ^ i)
    ∃ x : A.Sel K (p ^ i), A.IsKummer K (p ^ i) P x.val ∧
      κ (Selmer.basic p i ⊗ₜ[ℤ] P) = A.ofLevel K p i x

/-- Galois action compatibility predicate for `ρ : Gal(K/k) →* End(Sel^(p^∞)(A/K))`. -/
def GaloisFormula [NumberField K] (p : ℕ)
    (ρ :
      letI := A.selInfAddCommGroup K p
      Gal(K/k) →* AddMonoid.End (A.SelInf K p)) : Prop :=
  letI := A.selInfAddCommGroup K p
  ∀ (σ : Gal(K/k)) (f : Lift k K K), f.base = σ.toAlgHom →
    ∀ (i : ℕ),
      letI := A.hnAddCommGroup K (p ^ i)
      ∀ (x : A.Sel K (p ^ i)),
        ∃ y : A.Sel K (p ^ i), y.val = A.resHn f (p ^ i) x.val ∧
          ρ σ (A.ofLevel K p i x) = A.ofLevel K p i y

end AbVar

/-- Corollary 1.10 of ShaAV: Selmer descent and comparison of Tate modules
    (`SAV.Corollary1_10` / `SAV.cor10` in OAI/NumberTheory/ShaAV.lean). -/
def Corollary1_10 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] (p : ℕ) [Fact p.Prime],
    letI := A.pointAddCommGroup K
    letI := A.selInfAddCommGroup K p
    letI := Selmer.tpAddCommGroup p (A.SelInf K p)
    letI := Selmer.tpModule p (A.SelInf K p)
    let S := A.SelInf K p
    let M := A.Point K
    Module.Finite ℤ M ∧
    (∀ x : S, ∃ n : ℕ, p ^ n • x = 0) ∧
    (∃! κ, A.KummerFormula K p κ) ∧
    (∃! ρ, A.GaloisFormula K p ρ) ∧
    ∀ κ ρ, A.KummerFormula K p κ → A.GaloisFormula K p ρ →
      Function.Injective κ ∧
      IsGreatest {H | Selmer.IsDivisible H} κ.range ∧
      Finite (S ⧸ κ.range) ∧
      Selmer.corank p S = Module.rank ℤ M ∧
      ∃ e : ℚ_[p] ⊗[ℤ] M ≃ₗ[ℚ_[p]] Selmer.Vp p S,
        (∀ (q : ℚ_[p]) (P : M), e (q ⊗ₜ[ℤ] P) = q ⊗ₜ[ℤ_[p]] Selmer.pointTate κ P) ∧
        ∀ (σ : Gal(K/k)) v, Selmer.Vp.map p (ρ σ) (e v) =
          e ((A.map σ.toAlgHom).toIntLinearMap.baseChange ℚ_[p] v)

end Conjectures.Bsd.PatchShaFaithful.SAV
