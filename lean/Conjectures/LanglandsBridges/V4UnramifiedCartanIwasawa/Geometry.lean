import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Orbital
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Orbit
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Instability

/- Over the series field we use maximal minors on the two sides at
once. The two Gauss reductions give a block element. Regularity and
specialization identify it with a torus element. We read its orders
using the given uniformizing element, then choose a dominant weight.
The Weyl group calculation includes points on chamber walls. -/

noncomputable section
namespace SatakeData.Cartan

lemma extend_ring {E L : Type} [Field E] [Field L] (O : ValuationSubring E)
    (i : E →+* L) : ∃ V : ValuationSubring L, ∀ x, i x ∈ V ↔ x ∈ O := by
  let f := i.comp O.subtype
  obtain ⟨V,w,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let φ := f.codRestrict V.toSubring w
  refine ⟨V,fun x => ⟨?_,fun hx => w ⟨x,hx⟩⟩⟩
  intro hx
  rcases O.mem_or_inv_mem x with h|h
  · exact h
  by_cases hz : x = 0
  · exact hz.symm ▸ O.zero_mem
  let y : O := ⟨x⁻¹,h⟩
  let z : V := ⟨i x,hx⟩
  have hu : IsUnit (φ y) := by
    refine ⟨⟨φ y,z,?_,?_⟩,rfl⟩
    · apply Subtype.ext
      change i x⁻¹ * i x = 1
      rw [←map_mul,inv_mul_cancel₀ hz,map_one]
    · apply Subtype.ext
      change i x * i x⁻¹ = 1
      rw [←map_mul,mul_inv_cancel₀ hz,map_one]
  have hv : IsUnit y := IsUnit.of_map φ y hu
  have he : x⁻¹ * hv.unit.inv.val = 1 := congrArg Subtype.val hv.unit.val_inv
  have eq : hv.unit.inv.val = x := by
    calc
      _ = x * (x⁻¹ * hv.unit.inv.val) := (mul_inv_cancel_left₀ hz _).symm
      _ = x := by rw [he,mul_one]
  exact eq ▸ hv.unit.inv.property

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

lemma specialize (K A : Type) [Field K] [IsAlgClosed K] [CommRing A]
    [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ ψ : A →+* K, ∀ c, ψ (algebraMap K A c) = c := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk I),fun c => φ.commutes c⟩

variable {A : Type} [CommRing A]

lemma component_eq (i : A →+* B) (hi : Function.Injective i)
    (ρ : A →+* K) (x : ICv.G (Fin n) A) {y : (M B n)ˣ} (ex : ICv.mp i x = y)
    (a b : Fin n) (hz : y.val a b = 0) : (ICv.mp ρ x).val a b = 0 := by
  have h : x.val a b = 0 := hi (by
    rw [map_zero]
    exact (congrArg (fun u => u.val a b) ex).trans hz)
  change ρ _ = 0
  rw [h,map_zero]

lemma diag_lift (i : A →+* B) (hi : Function.Injective i)
    (ρ : A →+* K) (x : ICv.G (Fin n) A) (hx : diag (ICv.mp i x).val) :
    diag (ICv.mp ρ x).val :=
  fun a b h => component_eq i hi ρ x rfl a b (hx _ _ h)

lemma pull_normal [Algebra K A]
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (i : A →+* B) (hi : Function.Injective i)
    (ρ : A →+* K) (hρ : ∀ z, ρ (algebraMap K A z) = z)
    (z : ICv.G (Fin n) A) (hz : normal (mats G) (ICv.mp i z).val) :
    normal (mats Y) (ICv.mp ρ z).val := by
  have hu : ICv.mp ρ z ∈ Y :=
    (hy _).mpr (ICv.go ρ ((reflect_good i hi z).mp ((hg _).mp (of_mem_mats hz.1))))
  have lift (x : (M K n)ˣ) (hx : T (mats Y) x.val) :
      T (mats G) (ICv.mp i (ICv.mp (algebraMap K A) x)).val := by
    have h := (hy _).mp (of_mem_mats hx.1)
    refine ⟨mats_mem ((hg _).mpr (ICv.go i (ICv.go _ h))),?_⟩
    intro a b hab
    change i (algebraMap K A (x.val a b)) = 0
    rw [hx.2 _ _ hab,map_zero,map_zero]
  have back (x : (M K n)ˣ) : ICv.mp ρ (ICv.mp (algebraMap K A) x) = x :=
    Units.ext (Matrix.ext (fun a b => hρ _))
  refine ⟨mats_mem hu,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hd⟩
    have h := (hz.2.1 _ (lift x ⟨mats_mem hx,hd⟩)).2
    rw [←Matrix.coe_units_inv] at h ⊢
    have hh := diag_lift i hi ρ (z * ICv.mp (algebraMap K A) x * z⁻¹)
      (by rw [map_mul,map_mul,map_inv];exact h)
    rw [map_mul,map_mul,map_inv,back] at hh
    exact ⟨mats_mem (Y.mul_mem (Y.mul_mem hu hx) (Y.inv_mem hu)),hh⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hd⟩
    have h := (hz.2.2 _ (lift x ⟨mats_mem hx,hd⟩)).2
    rw [←Matrix.coe_units_inv] at h ⊢
    have hh := diag_lift i hi ρ (z⁻¹ * ICv.mp (algebraMap K A) x * z)
      (by rw [map_mul,map_mul,map_inv];exact h)
    rw [map_mul,map_mul,map_inv,back] at hh
    exact ⟨mats_mem (Y.mul_mem (Y.mul_mem (Y.inv_mem hu) hx) hu),hh⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open MvPolynomial

lemma clear_coord (K : Type) [Field K] (j : Bi n) :
    ∃ (d : ℕ) (p : WG.P K n), ∀ (L : Type) [Field L] [Algebra K L] (x : (M L n)ˣ),
      WG.ev x.val p = x.val.det ^ d * ICv.coord x j := by
  rcases j with ⟨_|_,i,j⟩
  · obtain ⟨d,p,hp⟩ := clear_inv (X (i,j) : WG.P K n)
    refine ⟨d,p,?_⟩
    intro L _ _ x
    rw [hp L x.val ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit),
      Matrix.inv_eq_right_inv x.val_inv,WG.ev,aeval_X]
    rfl
  · exact ⟨0,X (i,j),fun L _ _ x => by rw [pow_zero,one_mul,WG.ev,aeval_X];rfl⟩

lemma clear_eqn (K : Type) [Field K] (f : MvPolynomial (Bi n) ℤ) :
    ∃ (d : ℕ) (p : WG.P K n), ∀ (L : Type) [Field L] [Algebra K L] (x : (M L n)ˣ),
      WG.ev x.val p = x.val.det ^ d * ICv.ev x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C (c : K),?_⟩
    intro L _ _ x
    rw [ICv.ev,eval₂_C,WG.ev,aeval_C,pow_zero,one_mul,map_intCast]
    rfl
  | add f g hf hg =>
    obtain ⟨d,p,hp⟩ := hf
    obtain ⟨e,q,hq⟩ := hg
    refine ⟨d+e,detPoly K n ^ e * p + detPoly K n ^ d * q,?_⟩
    intro L _ _ x
    rw [map_add,map_mul,map_mul,map_pow,map_pow,ev_detPoly,hp L x,hq L x,
      pow_add]
    simp only [ICv.ev,eval₂_add]
    ring
  | mul_X f j hf =>
    obtain ⟨d,p,hp⟩ := hf
    obtain ⟨e,q,hq⟩ := clear_coord K j
    refine ⟨d+e,p*q,?_⟩
    intro L _ _ x
    rw [map_mul,hp L x,hq L x,pow_add]
    simp only [ICv.ev,eval₂_mul,eval₂_X]
    ring

lemma good_of_point [Algebra K E] (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (x : (M E n)ˣ) (hp : WG.point (mats Y) x.val) : ICv.good S x := by
  intro f hf
  obtain ⟨d,p,hp'⟩ := clear_eqn K f
  have h : WG.zero (mats Y) p := by
    rintro _ ⟨y,hy',rfl⟩
    rw [←ev_self,hp' K y,(hy y).mp hy' f hf,mul_zero]
  have h0 := hp _ h
  rw [hp' E x] at h0
  exact (((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).pow d).mul_right_eq_zero.mp h0

lemma closed_points (hy : ∀ x, x ∈ Y ↔ ICv.good S x) : WG.closed (mats Y) :=
  fun x hx hp => mats_mem ((hy hx.unit).mpr (good_of_point hy hx.unit hp))

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed K] [Algebra K E]

/-- Equations in both matrix coordinates yield the defining polynomial
relations in the positive matrix coordinates over arbitrary extensions. -/
lemma point_of_good (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (x : (M E n)ˣ) (hx : ICv.good S x) : WG.point (mats Y) x.val := by
  classical
  intro f hf
  by_contra hn
  let c := WG.ev x.val f
  let A := Algebra.adjoin K (insert c⁻¹ (Set.range (ICv.coord x)))
  haveI : Algebra.FiniteType K A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  obtain ⟨a,ha⟩ := ICv.lift A x (fun t => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self t)))
  have hi : Function.Injective A.val.toRingHom := fun _ _ h => Subtype.ext h
  have he : ICv.good S a := (reflect_good _ hi a).mp (ha.symm ▸ hx)
  obtain ⟨ρ,hρ⟩ := specialize K A
  let φ : A →ₐ[K] K := { ρ with commutes' := hρ }
  let u : A := ⟨c⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have eq : WG.ev a.val f * u = 1 := by
    apply hi
    change A.val _ = A.val _
    rw [map_mul,map_one,ev_map]
    change WG.ev (ICv.mp A.val.toRingHom a).val f * c⁻¹ = 1
    rw [ha]
    exact mul_inv_cancel₀ hn
  have hz : φ (WG.ev a.val f) = 0 := by
    rw [ev_map,ev_self]
    exact hf _ (mats_mem ((hy _).mpr (ICv.go ρ he)))
  have h := congrArg φ eq
  rw [map_mul,hz,zero_mul,map_one] at h
  exact zero_ne_one h

lemma point_subfield (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    {x : M E n} (hp : WG.point (mats Y) x) (h : IsUnit x) :
    ICv.good S h.unit := good_of_point hy h.unit hp

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [Algebra K E] [IsAlgClosed K] {v : Fin n → ℤ}

theorem lower_bounded (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hw : co (mats Y) v) (hb : Bruhat (mats Y) v)
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O)
    {u : M E n} (hu : WG.point (mats Y) u) (hl : Lower v u)
    (hf : ∀ s ∈ mats Y, minor v (u*s.map (algebraMap K E)) ∈ O) :
    ∀ i j, u i j ∈ O := by
  let L := AlgebraicClosure E
  let i := algebraMap E L
  letI : Algebra K L := (i.comp (algebraMap K E)).toAlgebra
  let r : E →ₐ[K] L := { i with commutes' := fun _ => rfl }
  obtain ⟨V,hV⟩ := extend_ring O i
  have hk' (a : K) : algebraMap K L a ∈ V := (hV _).mpr (hk a)
  have hu' : WG.point (mats Y) (u.map i) := point_map hu r
  have hl' : Lower v (u.map i) := by
    intro a b hab
    rw [Matrix.map_apply,hl a b hab]
    by_cases h : a = b <;> simp [Matrix.one_apply,h]
  have hf' (s : M K n) (hs : s ∈ mats Y) : minor v (u.map i*s.map (algebraMap K L)) ∈ V := by
    have h := (hV _).mpr (hf s hs)
    rw [map_minor,Matrix.map_mul] at h
    exact h
  intro a b
  exact (hV _).mp (integral_lower (group Y) (closed_points hy) hw hb V hk'
    _ hu' hl' hf' a b)

def RightPeak (Y : Subgroup (M K n)ˣ) (v : Fin n → ℤ)
    (O : ValuationSubring E) (x : M E n) :=
  ∀ z ∈ mats Y, ∃ c : O, c.val * minor v x = minor v (x*z.map (algebraMap K E))

theorem peak_gauss (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hw : co (mats Y) v) (hb : Bruhat (mats Y) v)
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O)
    (x : (M E n)ˣ) (hx : ICv.good S x) (hc : OpenCell v x.val)
    (hm : RightPeak Y v O x.val) :
    ∃ p u : (M E n)ˣ, ICv.good S p ∧ ICv.good S u ∧ High v 0 p.val ∧ Lower v u.val ∧
      x = p*u ∧ (∀ i j, u.val i j ∈ O) := by
  obtain ⟨q,u,hq,hu,he,hq',hu',hqG,huG⟩ :=
    big_cell (group Y) hw x.val (point_of_good hy _ hx) x.isUnit hc
  have hq1 : minor v q * minor v x.val = 1 := by
    rw [←hq.minor_mul,he,hu.minor_eq_one]
  have hbnd := lower_bounded hy hw hb O hk huG hu (by
    intro s hs
    obtain ⟨c,hc⟩ := hm _ hs
    rw [←he,Matrix.mul_assoc,hq.minor_mul,←hc,mul_left_comm,hq1,mul_one]
    exact c.property)
  have hqp : ICv.good S hq'.unit := good_of_point hy _ hqG
  obtain ⟨Q,hQ⟩ := ICv.groupE (algebraMap K E) S Y hy
  refine ⟨hq'.unit⁻¹,hu'.unit,(hQ _).mp (Q.inv_mem ((hQ _).mpr hqp)),
    good_of_point hy _ huG,?_,hu,?_,hbnd⟩
  · rw [Matrix.coe_units_inv]
    exact hq.inv hq'
  · exact (eq_inv_mul_iff_mul_eq).mpr (Units.ext he)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open Matrix

def trUnit (x : (M E n)ˣ) : (M E n)ˣ :=
  ⟨x.valᵀ,x.invᵀ,by rw [←transpose_mul,x.inv_val,transpose_one],
    by rw [←transpose_mul,x.val_inv,transpose_one]⟩

lemma tr_tr (x : (M E n)ˣ) : trUnit (trUnit x) = x := Units.ext (transpose_transpose _)
lemma tr_mul (x y : (M E n)ˣ) : trUnit (x*y) = trUnit y * trUnit x :=
  Units.ext (transpose_mul _ _)

def trGroup (Y : Subgroup (M K n)ˣ) : Subgroup (M K n)ˣ where
  carrier := {x | trUnit x ∈ Y}
  one_mem' := (show trUnit (1 : (M K n)ˣ) = 1 from Units.ext transpose_one).symm ▸ Y.one_mem
  mul_mem' := by
    intro a b ha hb
    change trUnit (a*b) ∈ Y
    rw [tr_mul]
    exact Y.mul_mem hb ha
  inv_mem' := fun {_} ha => Y.inv_mem ha

lemma tr_mats {x : M K n} : x ∈ mats (trGroup Y) ↔ xᵀ ∈ mats Y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact mats_mem (show trUnit a ∈ Y from ha)
  · rintro ⟨a,ha,he⟩
    refine ⟨trUnit a,show trUnit (trUnit a) ∈ Y by rw [tr_tr];exact ha,?_⟩
    exact (congrArg Matrix.transpose he).trans (transpose_transpose x)

def trEqns (S : Set (MvPolynomial (Bi n) ℤ)) :=
  MvPolynomial.rename (fun z : Bi n => (z.1,z.2.2,z.2.1)) '' S

lemma tr_good (x : (M E n)ˣ) : ICv.good (trEqns S) x ↔ ICv.good S (trUnit x) := by
  have eq (f : MvPolynomial (Bi n) ℤ) :
      ICv.ev x (MvPolynomial.rename (fun z : Bi n => (z.1,z.2.2,z.2.1)) f) =
        ICv.ev (trUnit x) f := by
    rw [ICv.ev,MvPolynomial.eval₂_rename]
    rfl
  constructor
  · exact fun h f hf => (eq f).symm.trans (h _ ⟨f,hf,rfl⟩)
  · rintro h _ ⟨f,hf,rfl⟩
    exact (eq f).trans (h _ hf)

lemma tr_equations (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (x : (M K n)ˣ) :
    x ∈ trGroup Y ↔ ICv.good (trEqns S) x := (hy _).trans (tr_good x).symm

lemma tr_co {v : Fin n → ℤ} (h : co (mats Y) v) : co (mats (trGroup Y)) v := by
  intro c
  rw [tr_mats,pt,diagonal_transpose]
  exact h c

lemma tr_diag {x : M K n} (h : WY.diag x) : WY.diag xᵀ :=
  fun i j he => h j i he.symm

lemma tr_torus {x : M K n} (h : T (mats (trGroup Y)) x) : T (mats Y) xᵀ :=
  ⟨tr_mats.mp h.1,tr_diag h.2⟩

lemma tr_back {x : M K n} (h : T (mats Y) xᵀ) : T (mats (trGroup Y)) x :=
  ⟨tr_mats.mpr h.1,fun i j he => h.2 j i he.symm⟩

lemma tr_normal {x : M K n} (h : normal (mats Y) x) : normal (mats (trGroup Y)) xᵀ := by
  refine ⟨tr_mats.mpr (by rw [transpose_transpose]; exact h.1),?_,?_⟩
  · intro t ht
    apply tr_back
    rw [transpose_mul,transpose_mul,transpose_nonsing_inv,transpose_transpose,
      ←Matrix.mul_assoc]
    exact h.2.2 _ (tr_torus ht)
  · intro t ht
    apply tr_back
    rw [transpose_mul,transpose_mul,transpose_nonsing_inv,transpose_transpose,
      ←Matrix.mul_assoc]
    exact h.2.1 _ (tr_torus ht)

lemma tr_high {v : Fin n → ℤ} {x : M K n} (h : High (-v) 0 x) :
    High v 0 xᵀ := by
  intro i j he
  exact h j i (by simp only [Pi.neg_apply];omega)

lemma tr_bruhat {v : Fin n → ℤ} (h : Bruhat (mats Y) (-v)) :
    Bruhat (mats (trGroup Y)) v := by
  intro x hx
  obtain ⟨p,q,z,hp,hq,ph,qh,hn,he⟩ := h _ (tr_mats.mp hx)
  refine ⟨qᵀ,pᵀ,zᵀ,tr_mats.mpr (by simpa using hq),tr_mats.mpr (by simpa using hp),
    tr_high qh,tr_high ph,tr_normal hn,?_⟩
  have h' := congrArg Matrix.transpose he
  rw [transpose_transpose,transpose_mul,transpose_mul,←Matrix.mul_assoc] at h'
  exact h'

lemma tr_minor (v : Fin n → ℤ) (x : M E n) : WN.minor v xᵀ = WN.minor v x := by
  unfold WN.minor
  exact Finset.prod_congr rfl fun i _ => Matrix.det_transpose (principal v i x)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open MvPolynomial Matrix

variable [Algebra K E]

/-- A two-sided version of the finite span in LiuWeyl.WN.finite_values. -/
lemma finite_range_span {ι J : Type} (p : MvPolynomial ι E)
    (f : J → ι → K) (S : Set J) :
    (Submodule.span K ((fun t => eval ((algebraMap K E) ∘ f t) p) '' S)).FG := by
  let b := Module.Free.chooseBasis K E
  obtain ⟨s,g,hg⟩ := WN.expansion b p
  haveI : FiniteDimensional K (Submodule.span K (b '' (s : Set _))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet.image _))
  refine Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span K (b '' (s : Set _))) (Submodule.span_le.mpr ?_))
  rintro _ ⟨t,_,rfl⟩
  dsimp only
  rw [hg s le_rfl]
  refine Submodule.sum_mem _ fun i hi => ?_
  have he : b i * aeval ((algebraMap K E) ∘ f t) (g i) = eval (f t) (g i) • b i := by
    rw [Algebra.smul_def,mul_comm,eval₂_comp,aeval_def]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

def genericSide (n : ℕ) (E : Type) [Field E] (b : Bool) :
    M (MvPolynomial (Bi n) E) n := Matrix.of fun i j => X (b,i,j)

def both (x : M E n) (v : Fin n → ℤ) (t : M K n × M K n) : E :=
  WN.minor v (t.1.map (algebraMap K E) * x * t.2.map (algebraMap K E))

lemma both_fg (x : M E n) (v : Fin n → ℤ) (P : Set (M K n × M K n)) :
    (Submodule.span K (both x v '' P)).FG := by
  let p := WN.minor v (genericSide n E true * x.map C * genericSide n E false)
  let z := fun t : M K n × M K n => SatakeData.coord t.1 t.2
  have he : both x v = fun t : M K n × M K n => eval ((algebraMap K E) ∘ z t) p := by
    funext t
    let u : MvPolynomial (Bi n) E →+* E := eval ((algebraMap K E) ∘ z t)
    have h1 : (genericSide n E true).map u = t.1.map (algebraMap K E) :=
      by ext i j; simp [genericSide,u,z,SatakeData.coord]
    have h2 : (genericSide n E false).map u = t.2.map (algebraMap K E) :=
      by ext i j; simp [genericSide,u,z,SatakeData.coord]
    have h3 : (x.map (C : E →+* MvPolynomial (Bi n) E)).map u = x :=
      by ext i j; simp [u]
    change _ = u (WN.minor _ (_ * _ * _))
    rw [map_minor,Matrix.map_mul,Matrix.map_mul,h1,h2,h3]
    rfl
  rw [he]
  exact finite_range_span p z P

theorem both_max (x : (M E n)ˣ) (hx : WG.point (mats Y) x.val) (v : Fin n → ℤ)
    (O : ValuationSubring E) (hk : ∀ a : K, algebraMap K E a ∈ O) :
    ∃ a ∈ Y, ∃ b ∈ Y,
      let y := ICv.mp (algebraMap K E) a * x * ICv.mp (algebraMap K E) b
      OpenCell v y.val ∧ RightPeak Y v O y.val ∧ RightPeak (trGroup Y) v O y.valᵀ ∧
      ∀ s ∈ mats Y, ∀ t ∈ mats Y, ∃ c : O, c.val * WN.minor v y.val =
        WN.minor v (s.map (algebraMap K E) * y.val * t.map (algebraMap K E)) := by
  let ι := algebraMap K E
  let P := (mats Y) ×ˢ (mats Y)
  obtain ⟨z,hz,hz'⟩ := move_open (group Y) v _ hx x.isUnit
  have hn : both x.val v (1,z) ≠ 0 := by
    simpa only [both,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul] using
      (minor_ne.mpr hz')
  obtain ⟨_,⟨⟨_,_⟩,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩,hne,hmax⟩ :=
    finite_max O hk _ (both_fg x.val v P) ⟨_,⟨(1,z),⟨(group Y).one,hz⟩,rfl⟩,hn⟩
  let y := ICv.mp ι a * x * ICv.mp ι b
  have hm (s : M K n) (hs : s ∈ mats Y) (t : M K n) (ht : t ∈ mats Y) :
      ∃ c : O, c.val * WN.minor v y.val = WN.minor v (s.map ι * y.val * t.map ι) := by
    have has := ((group Y).group _ hs).2.2 _ (mats_mem ha)
    have hbt := ((group Y).group _ (mats_mem hb)).2.2 _ ht
    obtain ⟨c,hc⟩ := hmax _ ⟨(s*a.val,b.val*t),⟨has,hbt⟩,rfl⟩
    refine ⟨c,?_⟩
    change _ * WN.minor v y.val = both _ _ (s*a.val,b.val*t) at hc
    rw [hc,both,Matrix.map_mul,Matrix.map_mul]
    change _ = WN.minor _ (_ * (a.val.map ι * x.val * b.val.map ι) * _)
    simp only [Matrix.mul_assoc,ι]
  refine ⟨a,ha,b,hb,minor_ne.mp hne,?_,?_,hm⟩
  · intro t ht
    simpa only [Matrix.map_one ι (map_zero _) (map_one _),Matrix.one_mul] using hm 1 (group Y).one t ht
  · intro s hs
    obtain ⟨c,he⟩ := hm sᵀ (tr_mats.mp hs) 1 (group Y).one
    rw [Matrix.map_one ι (map_zero _) (map_one _),Matrix.mul_one] at he
    change ∃ c : O, c.val * WN.minor v y.valᵀ = WN.minor v (y.valᵀ * s.map ι)
    rw [tr_minor,←tr_minor v (y.valᵀ * s.map ι),transpose_mul,transpose_transpose]
    exact ⟨c,he⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open SatakeLeading
variable [IsAlgClosed B] {h : Lattice r}

lemma upper_regular (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M B n)ˣ} (hx : x ∈ G) (hp : High (grade w h) 0 x.val) :
    SatakeLeading.upper (grade w h) x.val ∧ T (mats G) (lead x.val) := by
  obtain ⟨v,hv,href⟩ := refine_order (group G) (hg.grade_co h)
  obtain ⟨p,q,z,pg,qg,ph,qh,zn,he⟩ := bruhat (group G) hg.irreducible
    hg.isClosed hg.param hg.maximal hg.rank _ hv.1 _ (mats_mem hx)
  have weaker {m : M B n} (hm : High v 0 m) : High (grade w h) 0 m :=
    fun i j hij => hm _ _ (sub_neg.mpr (href i j (sub_neg.mp hij)))
  have he' : p⁻¹ * x.val * q⁻¹ = z := by
    rw [he,←Matrix.mul_assoc p⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ ((group G).det pg),
      Matrix.mul_nonsing_inv_cancel_right _ _ ((group G).det qg)]
  have hz : High (grade w h) 0 z := by
    rw [←he']
    exact (((weaker ph).inv ((group G).group _ pg).1).mul hp).mul
      ((weaker qh).inv ((group G).group _ qg).1)
  have hb := normal_hi_block (group G) (hg.grade_co h) zn
    (hz.minor_unit ((group G).group _ zn.1).1)
  have hd := regular_central (group G) hg.irreducible hg.isClosed hg.param hg.maximal
    _ (hg.grade_co h) (hg.regular _ hr) _ zn hb
  apply hg.borel hr hv href (mats_mem hx)
  rw [he]
  exact (ph.mul (diag_high hd v)).mul qh

theorem block_torus (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M B n)ˣ} (hx : x ∈ G) (hp : block (grade w h) x.val) :
    ∃ z, x.val = tor w z := by
  have hh : High (grade w h) 0 x.val := fun i j hij => hp i j (sub_neg.mp hij).ne
  have hu := (upper_regular hg hr hx hh).1
  have hd : WY.diag x.val := by
    intro i j hne
    by_cases he : grade w h i = grade w h j
    · exact hu i j hne he.le
    · exact hp i j he
  exact hg.2.2.2.2.2.1 _ hx fun z => comm_diag hd (tor_diag _ z)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {A : Type} [CommRing A]

lemma separate [IsAlgClosed K] [Algebra K E] {s : Set E} (hs : s.Finite)
    {a b : Algebra.adjoin K s}
    (h : ∀ ρ : Algebra.adjoin K s →+* K, ρ a = ρ b) : a = b := by
  classical
  by_contra hn
  let d := a.val - b.val
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun he => hn (Subtype.ext he))
  let R := Algebra.adjoin K (insert d⁻¹ s)
  haveI : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (hs.insert d⁻¹)
  let i := Subalgebra.inclusion (show Algebra.adjoin K s ≤ R from
    Algebra.adjoin_mono (Set.subset_insert _ _))
  let t : R := ⟨d⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have he : (i a - i b)*t = 1 := Subtype.ext (mul_inv_cancel₀ hd)
  obtain ⟨ρ,_⟩ := specialize K R
  have e : ρ (i a) = ρ (i b) := h (ρ.comp i.toRingHom)
  have he' := congrArg ρ he
  rw [map_one,map_mul,map_sub,e,sub_self,zero_mul] at he'
  exact zero_ne_one he'

def cchi (z : Fin r → Aˣ) (v : Lattice r) : Aˣ := ∏ i, z i ^ v i

lemma map_cchi {T : Type} [CommRing T] (ρ : A →+* T)
    (z : Fin r → Aˣ) (v : Lattice r) :
    Units.map ρ.toMonoidHom (cchi z v) = cchi (fun j => Units.map ρ.toMonoidHom (z j)) v := by
  simp only [cchi,map_prod,map_zpow]

def unit_diagonal (x : (M A n)ˣ) (hd : ∀ i j, i ≠ j → x.val i j = 0)
    (i : Fin n) : Aˣ := by
  have he := congrArg (fun y : M A n => y i i) x.val_inv
  change (x.val*x.inv) i i = (1 : M A n) i i at he
  rw [Matrix.one_apply_eq,Matrix.mul_apply,Finset.sum_eq_single i] at he
  · exact ⟨x.val i i,x.inv i i,he,(mul_comm _ _).trans he⟩
  · exact fun b _ hb => by rw [hd i b hb.symm,zero_mul]
  · simp

def reads (c : Fin r → Fin n → ℤ) (d : Fin n → Aˣ) (j : Fin r) :=
  ∏ i, d i ^ c j i

lemma readback (c : Fin r → Fin n → ℤ)
    (hc : ∀ j l, (Pi.single j (1 : ℤ) : Lattice r) l = ∑ i, c j i * w i l)
    {d : Fin n → Aˣ} (ρ : A →+* K) (z : Fin r → Kˣ)
    (h : ∀ i, ρ (d i).val = (chi z (w i)).val) (j : Fin r) :
    Units.map ρ.toMonoidHom (reads c d j) = z j := by
  have hd (i : Fin n) : Units.map ρ.toMonoidHom (d i) = chi z (w i) := Units.ext (h i)
  simp only [reads,map_prod,map_zpow,hd,←chi_combo]
  rw [←show (Pi.single j (1 : ℤ) : Lattice r) = _ from funext (hc j)]
  simp [chi,Pi.single_apply]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed K] [IsAlgClosed B] {h : Lattice r}

lemma descend_torus (α : K →+* B) (hG : model G w D)
    (x : M K n) (z : Fin r → Bˣ) (hz : x.map α = tor w z) : ∃ t, x = tor w t := by
  choose c hc using fun j : Fin r => hG.2.2.2.1 (Pi.single j 1)
  have hd (i : Fin n) : α (x i i) = (chi z (w i)).val := by
    have e := congrArg (fun m : M B n => m i i) hz
    simpa only [Matrix.map_apply,tor,Matrix.diagonal_apply_eq] using e
  let d := fun i => Units.mk0 (x i i) (fun he =>
    (chi z (w i)).ne_zero ((hd i).symm.trans (by rw [he,map_zero])))
  let t := reads c d
  have he : (fun j => Units.map α.toMonoidHom (t j)) = z := funext (readback c hc (d:=d) α z hd)
  refine ⟨t,?_⟩
  ext i j
  apply α.injective
  by_cases hij : i = j
  · subst j
    rw [hd,tor,Matrix.diagonal_apply_eq]
    exact congrArg Units.val ((map_cchi α t (w i)).trans (by rw [he];rfl)).symm
  · have a := congrArg (fun m : M B n => m i j) hz
    simpa only [Matrix.map_apply,tor,Matrix.diagonal_apply_ne _ hij,map_zero] using a

theorem torus_extension [Algebra K E] (α : K →+* B)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hG : model G w D)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M E n)ˣ} (hx : ICv.good S x) (hb : block (grade w h) x.val) :
    ∃ z, x.val = tor w z := by
  classical
  let A := Algebra.adjoin K (Set.range (ICv.coord x))
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i => Algebra.subset_adjoin (Set.mem_range_self i))
  have hi : Function.Injective A.val.toRingHom := fun _ _ e => Subtype.ext e
  have hA := (reflect_good A.val.toRingHom hi a).mp (show ICv.good S _ from ha.symm ▸ hx)
  have hev (ρ : A →+* K) : ∃ z, (ICv.mp ρ a).val = tor w z := by
    have h1 := (hg _).mpr (ICv.go α (ICv.go ρ hA))
    have h2 : block (grade w h) (ICv.mp α (ICv.mp ρ a)).val := by
      intro i j hne
      change α ((ICv.mp ρ a).val i j) = 0
      rw [component_eq _ hi ρ a ha i j (hb _ _ hne),map_zero]
    obtain ⟨z,hz⟩ := block_torus hG hr h1 h2
    exact descend_torus α hG _ z hz
  have hd : ∀ i j, i ≠ j → a.val i j = 0 := by
    intro i j hij
    refine separate (K:=K) (Set.finite_range (ICv.coord x)) ?_
    intro ρ
    obtain ⟨z,hz⟩ := hev ρ
    rw [map_zero]
    change (ICv.mp ρ a).val i j = _
    rw [hz]
    exact tor_diag _ _ _ _ hij
  choose c hc using fun j : Fin r => hG.2.2.2.1 (Pi.single j 1)
  let d := unit_diagonal a hd
  let t := reads c d
  have hm (i : Fin n) : a.val i i = (cchi t (w i)).val := by
    refine separate (K:=K) (Set.finite_range (ICv.coord x)) ?_
    intro ρ
    obtain ⟨z,hz⟩ := hev ρ
    have e (k : Fin n) : ρ (a.val k k) = (chi z (w k)).val := by
      change (ICv.mp ρ a).val k k = _
      rw [hz,tor,Matrix.diagonal_apply_eq]
    have h' : (fun j => Units.map ρ.toMonoidHom (t j)) = z :=
      funext (readback c hc (d:=d) ρ z e)
    rw [e]
    exact congrArg Units.val ((map_cchi ρ t (w i)).trans (by rw [h'];rfl)).symm
  let ρ := A.val.toRingHom
  refine ⟨fun j => Units.map ρ.toMonoidHom (t j),?_⟩
  rw [←ha]
  ext i j
  change ρ (a.val i j) = _
  by_cases hij : i = j
  · subst j
    rw [hm,tor,Matrix.diagonal_apply_eq]
    exact congrArg Units.val (map_cchi ρ t (w i))
  · rw [hd _ _ hij,map_zero,tor_diag _ _ _ _ hij]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {O : ValuationSubring E} {Q : Subgroup (M E n)ˣ} {v : Fin n → ℤ}
open Matrix

def IsIntMat (O : ValuationSubring E) (x : (M E n)ˣ) :=
  ∀ i j, x.val i j ∈ O ∧ x.inv i j ∈ O

lemma IsIntMat.inv {x : (M E n)ˣ} (hx : IsIntMat O x) : IsIntMat O x⁻¹ :=
  fun i j => (hx i j).symm

lemma mul_bdd {x y : M E n} (hx : Bdd O x) (hy : Bdd O y) : Bdd O (x*y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.toSubring.sum_mem (fun k _ => mul_mem (hx _ k) (hy k _))

lemma IsIntMat.mul {x y : (M E n)ˣ} (hx : IsIntMat O x) (hy : IsIntMat O y) :
    IsIntMat O (x*y) := fun i j =>
  ⟨mul_bdd (x:=x.val) (y:=y.val) (fun a b => (hx a b).1) (fun a b => (hy a b).1) i j,
   mul_bdd (x:=y.inv) (y:=x.inv) (fun a b => (hy a b).2) (fun a b => (hx a b).2) i j⟩

def integralSub (Q : Subgroup (M E n)ˣ) (O : ValuationSubring E) : Subgroup (M E n)ˣ where
  carrier := {x | x ∈ Q ∧ IsIntMat O x}
  one_mem' := by
    refine ⟨Q.one_mem,fun i j => ?_⟩
    change (1 : M E n) i j ∈ O ∧ (1 : M E n) i j ∈ O
    rw [Matrix.one_apply]
    split <;> simp
  mul_mem' := fun ha hb => ⟨Q.mul_mem ha.1 hb.1,ha.2.mul hb.2⟩
  inv_mem' := fun ha => ⟨Q.inv_mem ha.1,ha.2.inv⟩

lemma lower_mem {u : (M E n)ˣ} (hu : Lower v u.val) (hb : Bdd O u.val) : IsIntMat O u := by
  have hd : u.val.det = 1 := by
    rw [hu.tri.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have he : u.val.toSquareBlock v a = 1 := by
      ext i j
      change u.val i.val j.val = _
      rw [hu _ _ (le_of_eq (j.property.trans i.property.symm))]
      simp [Matrix.one_apply, Subtype.val_inj]
    rw [he, Matrix.det_one]
  have he : u.val.adjugate = u.inv := by
    have hg := Matrix.mul_adjugate u.val
    rw [hd,one_smul] at hg
    exact (Matrix.inv_eq_right_inv hg).symm.trans (Matrix.inv_eq_right_inv u.val_inv)
  have ha := hb.adjugate
  rw [he] at ha
  exact fun i j => ⟨hb i j,ha i j⟩

lemma lower_high {u : M E n} (hu : Lower v u) : High (-v) 0 u := by
  intro i j h
  simp only [Pi.neg_apply] at h
  have hn : i ≠ j := by intro e;subst j;omega
  rw [hu _ _ (by omega),Matrix.one_apply_ne hn]

lemma high_product {x y : (M E n)ˣ} (hx : High v 0 x.val) (hy : High v 0 y.val) :
    High v 0 (x*y).val := by
  simpa only [Units.val_mul,zero_add] using hx.mul hy

lemma high_inverse {x : (M E n)ˣ} (hx : High v 0 x.val) : High v 0 (x⁻¹).val := by
  rw [Matrix.coe_units_inv]
  exact hx.inv x.isUnit

lemma both_block {x : M E n} (hx : High v 0 x) (hy : High (-v) 0 x) : block v x := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hx i j (by omega)
  exact hy i j (by simp only [Pi.neg_apply];omega)

lemma constant_mem [Algebra K E] (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hk : ∀ c : K, algebraMap K E c ∈ O) {x : (M K n)ˣ} (hx : x ∈ Y) :
    ICv.mp (algebraMap K E) x ∈ integralSub Q O :=
  ⟨(hq _).mpr (ICv.go _ ((hy _).mp hx)),fun i j => ⟨hk _,hk _⟩⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed K] [IsAlgClosed B]

theorem bruhat_pull (α : K →+* B)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hG : model G w D) (a : Lattice r) :
    Bruhat (mats Y) (grade w a) := by
  classical
  rintro _ ⟨x,hx,rfl⟩
  have hx' := (hg _).mpr (ICv.go α ((hy _).mp hx))
  obtain ⟨_,_,t,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,h1,h2,ht,he⟩ :=
    hG.decomposition a _ (mats_mem hx')
  obtain ⟨z,hz,rfl⟩ := ht.1
  letI := α.toAlgebra
  let A := Algebra.adjoin K (Set.range (ICv.coord p) ∪
    Set.range (ICv.coord q) ∪ Set.range (ICv.coord z))
  haveI : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
  let i := A.val.toRingHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  obtain ⟨p',ep⟩ := ICv.lift A p (fun j => Algebra.subset_adjoin
    (Or.inl (Or.inl (Set.mem_range_self j))))
  obtain ⟨q',eq⟩ := ICv.lift A q (fun j => Algebra.subset_adjoin
    (Or.inl (Or.inr (Set.mem_range_self j))))
  obtain ⟨z',ez⟩ := ICv.lift A z (fun j => Algebra.subset_adjoin
    (Or.inr (Set.mem_range_self j)))
  obtain ⟨ρ,hρ⟩ := specialize K A
  have hp' : ICv.mp ρ p' ∈ Y := (hy _).mpr (ICv.go ρ
    ((reflect_good i hi p').mp (ep.symm ▸ (hg _).mp hp)))
  have hq' : ICv.mp ρ q' ∈ Y := (hy _).mpr (ICv.go ρ
    ((reflect_good i hi q').mp (eq.symm ▸ (hg _).mp hq)))
  have hn := pull_normal hg hy i hi ρ hρ z' (by change normal _ (ICv.mp A.val.toRingHom z').val;rw [ez];exact ht)
  refine ⟨_,_,_,mats_mem hp',mats_mem hq',fun j l h => component_eq i hi ρ p' ep j l (h1 j l h),
    fun j l h => component_eq i hi ρ q' eq j l (h2 j l h),hn,?_⟩
  have he' : ICv.mp (algebraMap K A) x = p' * z' * q' := by
    have inj : Function.Injective (ICv.mp (I:=Fin n) i) :=
      fun a b h => Units.ext (Matrix.ext fun j l => hi
        (congrArg (fun t => t.val j l) h))
    apply inj
    change ICv.mp A.val.toRingHom _ = ICv.mp A.val.toRingHom _
    rw [map_mul,map_mul,ep,eq,ez]
    exact Units.ext he
  have eb : ICv.mp ρ (ICv.mp (algebraMap K A) x) = x :=
    Units.ext (Matrix.ext (fun j l => hρ _))
  rw [he',map_mul,map_mul] at eb
  exact congrArg Units.val eb.symm

lemma co_pull (α : K →+* B) (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hG : model G w D) (a : Lattice r) :
    co (mats Y) (grade w a) := by
  intro t
  let s := Units.map α.toMonoidHom t
  have he : (pt (grade w a) t).map α = pt (grade w a) s := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [pt,Matrix.map_apply,Matrix.diagonal_apply_eq]
      exact congrArg Units.val (map_zpow (Units.map α.toMonoidHom) t _)
    · simp [pt,Matrix.diagonal_apply_ne _ h,h]
  have hi : IsUnit (pt (grade w a) t) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [pt,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (t ^ grade w a i).ne_zero))
  have hm : (ICv.mp α hi.unit).val ∈ mats G := by
    change (pt _ _).map α ∈ mats G
    rw [he]
    exact hG.grade_co a s
  exact mats_mem ((hy _).mpr ((reflect_good α α.injective hi.unit).mp
    ((hg _).mp (of_mem_mats hm))))

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open Matrix
variable [Algebra K E] [IsAlgClosed K] {Q : Subgroup (M E n)ˣ}
    {v : Fin n → ℤ} {h : Lattice r}

theorem two_gauss (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hw : co (mats Y) v) (hb : Bruhat (mats Y) v) (hb' : Bruhat (mats Y) (-v))
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O)
    (y : (M E n)ˣ) (hy' : y ∈ Q) (hc : OpenCell v y.val)
    (hm : RightPeak Y v O y.val) (hm' : RightPeak (trGroup Y) v O y.valᵀ) :
    ∃ l ∈ integralSub Q O, ∃ u ∈ integralSub Q O, ∃ d ∈ Q, block v d.val ∧ y = l*d*u := by
  have hg := (hq _).mp hy'
  obtain ⟨p,u,_,hu,hp,hl,he,hi⟩ := peak_gauss hy hw hb O hk y hg hc hm
  have hyT : ICv.good (trEqns S) (trUnit y) := (tr_good _).mpr (by rw [tr_tr];exact hg)
  have hc' : OpenCell v (trUnit y).val :=
    minor_ne.mp (by change WN.minor v y.valᵀ ≠ 0;rw [tr_minor];exact minor_ne.mpr hc)
  obtain ⟨q,z,_,hz,hq',hz',hf,hzI⟩ := peak_gauss (tr_equations hy) (tr_co hw)
    (tr_bruhat hb') O hk (trUnit y) hyT hc' hm'
  let l := trUnit z
  have hlu : u ∈ integralSub Q O := ⟨(hq _).mpr hu,lower_mem hl hi⟩
  have hli : l ∈ integralSub Q O :=
    ⟨(hq _).mpr ((tr_good _).mp hz),fun i j => lower_mem (O:=O) hz' hzI j i⟩
  let d := l⁻¹*y*u⁻¹
  have hs : d ∈ Q := Q.mul_mem (Q.mul_mem (Q.inv_mem hli.1) hy') (Q.inv_mem hlu.1)
  refine ⟨l,hli,u,hlu,d,hs,both_block ?_ ?_,?_⟩
  · have h1 : High v 0 l.val := tr_high (lower_high hz')
    have he' : d = l⁻¹*p := by rw [show d = l⁻¹*y*u⁻¹ from rfl,he,←mul_assoc,mul_inv_cancel_right]
    rw [he']
    exact high_product (high_inverse h1) hp
  · have h2 : High (-v) 0 (trUnit q).val :=
      tr_high (by rw [neg_neg];exact hq')
    have hyq : y = l * trUnit q := by
      simpa only [tr_tr,tr_mul] using congrArg trUnit hf
    have hf' : d = trUnit q*u⁻¹ := by
      rw [show d = l⁻¹*y*u⁻¹ from rfl,hyq,inv_mul_cancel_left]
    rw [hf']
    exact high_product h2 (high_inverse (lower_high hl))
  · dsimp only [d]
    simp only [mul_assoc,inv_mul_cancel, mul_inv_cancel,one_mul,mul_one, mul_inv_cancel_left]

theorem geometric_torus [IsAlgClosed B] (α : K →+* B)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (hG : model G w D)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O)
    (x : (M E n)ˣ) (hx : x ∈ Q) :
    ∃ l ∈ integralSub Q O, ∃ u ∈ integralSub Q O, ∃ d ∈ Q,
      (∃ z, d.val = tor w z) ∧ x = l*d*u := by
  let v := grade w h
  have hn : -v = grade w (-h) := by
    funext i
    simp only [v,grade,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have hbr : Bruhat (mats Y) (-v) := hn.symm ▸ bruhat_pull α hg hy hG (-h)
  obtain ⟨a,ha,b,hb,hc,hm,hn',_⟩ := both_max x (point_of_good hy _ ((hq _).mp hx)) v O hk
  have ia := constant_mem hy hq hk ha
  have ib := constant_mem hy hq hk hb
  obtain ⟨l,hl,u,hu,d,hd,hd',he⟩ := two_gauss hy hq (co_pull α hg hy hG h)
    (bruhat_pull α hg hy hG h) hbr O hk _ (Q.mul_mem (Q.mul_mem ia.1 hx) ib.1) hc hm hn'
  let R := integralSub Q O
  refine ⟨_,R.mul_mem (R.inv_mem ia) hl,_,R.mul_mem hu (R.inv_mem ib),d,hd,
    torus_extension α hg hG hr ((hq _).mp hd) hd',?_⟩
  rw [mul_assoc _ l d,←mul_assoc _ u, mul_assoc _ (l*d) u,←he]
  simp only [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel_left]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {O : ValuationSubring E} {Q : Subgroup (M E n)ˣ}
    {A : Subfield E} {x y : (M E n)ˣ}

def Over (A : Subfield E) (x : (M E n)ˣ) := ∀ i j, x.val i j ∈ A

lemma Over.mul (hx : Over A x) (hy : Over A y) : Over A (x*y) := by
  intro i j
  rw [Units.val_mul,Matrix.mul_apply]
  exact A.toSubring.sum_mem (fun k _ => mul_mem (hx _ k) (hy k _))

lemma Over.inv (hx : Over A x) : Over A x⁻¹ := by
  let u : M A n := Matrix.of fun i j => ⟨x.val i j,hx i j⟩
  have he : u.map A.subtype = x.val := rfl
  have hi : IsUnit u := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hh
    have hz := congrArg A.subtype hh
    rw [RingHom.map_det, map_zero] at hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero hz
  have h : ICv.mp A.subtype hi.unit = x := Units.ext he
  rw [←h,←map_inv]
  exact fun i j => ((hi.unit⁻¹).val i j).property

lemma Over.lift (hx : Over A x) : ∃ a, ICv.mp A.subtype a = x := by
  let u : M A n := Matrix.of fun i j => ⟨x.val i j,hx i j⟩
  have hi : IsUnit u := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hh
    have hz := congrArg A.subtype hh
    rw [RingHom.map_det,map_zero] at hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero hz
  exact ⟨hi.unit,Units.ext rfl⟩

def geoK (Q : Subgroup (M E n)ˣ) (A : Subfield E) (O : ValuationSubring E) :
    Subgroup (M E n)ˣ where
  carrier := {x | x ∈ Q ∧ Over A x ∧ IsIntMat O x}
  one_mem' := by
    refine ⟨Q.one_mem,?_,(integralSub Q O).one_mem.2⟩
    intro i j
    change (1 : M E n) i j ∈ A
    rw [Matrix.one_apply]
    split <;> simp
  mul_mem' := fun ha hb => ⟨Q.mul_mem ha.1 hb.1,ha.2.1.mul hb.2.1,ha.2.2.mul hb.2.2⟩
  inv_mem' := fun ha => ⟨Q.inv_mem ha.1,ha.2.1.inv,ha.2.2.inv⟩

lemma geoK_map {x : (M A n)ˣ}
    (hx : x ∈ integralSub (Q.comap (ICv.mp A.subtype)) (O.comap A.subtype)) :
    ICv.mp A.subtype x ∈ geoK Q A O :=
  ⟨hx.1,fun i j => (x.val i j).property,hx.2⟩

section
variable {J : Type} [Group J] {R : Subgroup J} {a b c : J}
def Dbl (R : Subgroup J) (a b : J) := ∃ l ∈ R, ∃ u ∈ R, a = l*b*u

lemma Dbl.refl (R : Subgroup J) (a : J) : Dbl R a a :=
  ⟨1,R.one_mem,1,R.one_mem,by rw [one_mul,mul_one]⟩

lemma Dbl.symm (h : Dbl R a b) : Dbl R b a := by
  obtain ⟨l,hl,u,hu,rfl⟩ := h
  exact ⟨_,R.inv_mem hl,_,R.inv_mem hu,by
    rw [←mul_assoc _ (l*b),inv_mul_cancel_left,mul_inv_cancel_right]⟩

lemma Dbl.trans (h : Dbl R a b) (k : Dbl R b c) : Dbl R a c := by
  obtain ⟨l,hl,u,hu,rfl⟩ := h
  obtain ⟨p,hp,q,hq,rfl⟩ := k
  exact ⟨_,R.mul_mem hl hp,_,R.mul_mem hq hu,by simp only [mul_assoc]⟩

lemma Dbl.map (h : Dbl R a b) (F : J →* J) (hf : ∀ x ∈ R, F x ∈ R) : Dbl R (F a) (F b) := by
  obtain ⟨l,hl,u,hu,rfl⟩ := h
  exact ⟨_,hf _ hl,_,hf _ hu,by simp only [map_mul]⟩
end

lemma diag_val (w : Fin n → Lattice r) (e : Lattice r) (t : Eˣ) :
    (diagUnit w e t).val = Matrix.diagonal (fun i => t.val ^ grade w e i) := by
  simp only [diagUnit_val,pt,Units.val_zpow_eq_zpow_val]

lemma over_diag (w : Fin n → Lattice r) (e : Lattice r) {t : Eˣ} (ht : t.val ∈ A) :
    Over A (diagUnit w e t) := by
  intro i j
  rw [diag_val, Matrix.diagonal_apply]
  split
  · exact A.zpow_mem ht _
  exact A.zero_mem

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {O : ValuationSubring E} {Q : Subgroup (M E n)ˣ}
    {A : Subfield E} {v : Fin n → ℤ} {h : Lattice r}
    [IsAlgClosed K] [IsAlgClosed B]

theorem geometric_upper [Algebra K E] (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hco : co (mats Y) v) (hbr : Bruhat (mats Y) v)
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O)
    (x : (M E n)ˣ) (hx : x ∈ Q) :
    ∃ p ∈ Q, ∃ k ∈ integralSub Q O, High v 0 p.val ∧ x = p*k := by
  obtain ⟨_,⟨a,ha,rfl⟩,hc,hm⟩ := maximal_minor (group Y) O hk v x.val
    (point_of_good hy x ((hq _).mp hx)) x.isUnit
  have ia := constant_mem hy hq hk ha
  let j := algebraMap K E
  have hr : RightPeak Y v O (x * ICv.mp j a).val := by
    intro s hs
    obtain ⟨c,he⟩ := hm (a.val*s) (((group Y).group _ (mats_mem ha)).2.2 _ hs)
    rw [Matrix.map_mul,←Matrix.mul_assoc] at he
    exact ⟨c,he⟩
  obtain ⟨p,u,hp,hu,hp',hl,he,hi⟩ := peak_gauss hy hco hbr O hk (x * ICv.mp j a)
    ((hq _).mp (Q.mul_mem hx ia.1)) hc hr
  refine ⟨p,(hq _).mpr hp,_,(integralSub Q O).mul_mem
    (show u ∈ integralSub Q O from ⟨(hq _).mpr hu,lower_mem hl hi⟩)
    ((integralSub Q O).inv_mem ia),hp',?_⟩
  rw [←mul_assoc,←he,mul_inv_cancel_right]

lemma field_group (A : Subfield E) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (x : (M A n)ˣ) : x ∈ Q.comap (ICv.mp A.subtype) ↔ ICv.good S x :=
  (hq _).trans (reflect_good _ A.subtype.injective x)

theorem field_upper (j : K →+* E) (ha : ∀ c, j c ∈ A) (ho : ∀ c, j c ∈ O)
    (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hco : co (mats Y) v) (hbr : Bruhat (mats Y) v)
    {x : (M E n)ˣ} (hx : x ∈ Q) (hx' : Over A x) :
    ∃ p ∈ Q, ∃ k ∈ geoK Q A O, High v 0 p.val ∧ x = p*k := by
  letI := (j.codRestrict A ha).toAlgebra
  obtain ⟨u,rfl⟩ := hx'.lift
  obtain ⟨b,hb,k,hk,hu,he⟩ := geometric_upper hy (field_group A hq) hco hbr
    (O.comap A.subtype) ho u hx
  refine ⟨ICv.mp A.subtype b,hb,_,geoK_map hk,?_,by rw [he,map_mul]⟩
  intro i k hik
  change A.subtype (b.val i k) = _
  rw [hu i k hik,map_zero]

theorem field_torus (α : K →+* B) (j : K →+* E)
    (ha : ∀ c, j c ∈ A) (ho : ∀ c, j c ∈ O)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (hG : model G w D)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M E n)ˣ} (hx : x ∈ Q) (hx' : Over A x) :
    ∃ d : (M A n)ˣ, ICv.mp A.subtype d ∈ Q ∧ (∃ z, d.val = tor w z) ∧
      Dbl (geoK Q A O) x (ICv.mp A.subtype d) := by
  letI := (j.codRestrict A ha).toAlgebra
  obtain ⟨u,rfl⟩ := hx'.lift
  obtain ⟨l,hl,s,hs,d,hd,hd',he⟩ := geometric_torus α hg hy (field_group A hq)
    hG hr (O.comap A.subtype) ho u hx
  exact ⟨d,hd,hd',_,geoK_map hl,_,geoK_map hs,by rw [he,map_mul,map_mul]⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open SatakeLeading
variable [IsAlgClosed B] {h : Lattice r} {v : Fin n → ℤ} {x : (M E n)ˣ}

lemma upper_over (j : B →+* E) (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hx : ICv.good S x) (hu : High (grade w h) 0 x.val) :
    SatakeLeading.upper (grade w h) x.val := by
  letI := j.toAlgebra
  let A := Algebra.adjoin B (Set.range (ICv.coord x))
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i => Algebra.subset_adjoin (Set.mem_range_self i))
  have hi : Function.Injective A.val.toRingHom := fun _ _ e => Subtype.ext e
  have hA := (reflect_good A.val.toRingHom hi a).mp (show ICv.good S _ from ha.symm ▸ hx)
  intro i k hne hik
  have he : a.val i k = 0 := by
    refine separate (K:=B) (Set.finite_range (ICv.coord x)) ?_
    intro ρ
    have h1 := (hg _).mpr (ICv.go ρ hA)
    have h2 : High (grade w h) 0 (ICv.mp ρ a).val :=
      fun p q he => component_eq _ hi ρ a ha p q (hu _ _ he)
    rw [map_zero]
    exact (upper_regular hG hr h1 h2).1 i k hne hik
  rw [←ha]
  change A.val.toRingHom (a.val i k) = 0
  rw [he,map_zero]

lemma upper_tri {y : M E n} (hy : SatakeLeading.upper v y) :
    Tri v (fun i => y i i) y := by
  intro i j hij
  split
  · rename_i he
    rw [he]
  exact hy i j (by assumption) hij

lemma upper_lead_mul {x y : M E n} (hx : SatakeLeading.upper v x)
    (hy : SatakeLeading.upper v y) (he : x*y = 1) : lead x * lead y = 1 := by
  have hm := (upper_tri hx).mul (upper_tri hy)
  rw [he] at hm
  rw [lead,lead,Matrix.diagonal_mul_diagonal]
  ext i k
  by_cases h : i = k
  · subst k
    rw [Matrix.diagonal_apply_eq]
    have h' := hm i i le_rfl
    rw [ite_eq_left rfl] at h'
    exact h'.symm
  rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

lemma lift_lead (j : B →+* E) (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hx : ICv.good S x) (hu : High (grade w h) 0 x.val)
    {d : (M E n)ˣ} (hd : d.val = lead x.val) : ICv.good S d := by
  letI := j.toAlgebra
  apply good_of_specializations (B:=B) S d (Set.range (ICv.coord x) ∪ Set.range (ICv.coord d))
    ((Set.finite_range _).union (Set.finite_range _))
  intro A hA
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i => hA (Or.inl (Set.mem_range_self i)))
  obtain ⟨b,hb⟩ := ICv.lift A d (fun i => hA (Or.inr (Set.mem_range_self i)))
  have hi : Function.Injective A.val.toRingHom := fun _ _ e => Subtype.ext e
  have h0 := (reflect_good A.val.toRingHom hi a).mp (show ICv.good S _ from ha.symm ▸ hx)
  refine ⟨b,hb,?_⟩
  intro ρ
  have h1 := (hg _).mpr (ICv.go ρ h0)
  have h2 : High (grade w h) 0 (ICv.mp ρ a).val :=
    fun p q he => component_eq _ hi ρ a ha p q (hu _ _ he)
  have he : (ICv.mp ρ b).val = lead (ICv.mp ρ a).val := by
    ext i k
    by_cases hik : i = k
    · subst k
      have h3 : b.val i i = a.val i i := by
        apply hi
        change (ICv.mp A.val.toRingHom b).val i i = (ICv.mp A.val.toRingHom a).val i i
        rw [hb,ha,hd,lead,Matrix.diagonal_apply_eq]
      rw [lead,Matrix.diagonal_apply_eq]
      exact congrArg ρ h3
    rw [lead,Matrix.diagonal_apply_ne _ hik]
    exact component_eq _ hi ρ b hb i k (by rw [hd,lead,Matrix.diagonal_apply_ne _ hik])
  apply (hg _).mp
  apply of_mem_mats
  rw [he]
  exact (upper_regular hG hr h1 h2).2.1

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open SatakeLeading
variable [IsAlgClosed B] [IsAlgClosed K] {A : Subfield E}
    {Q : Subgroup (M E n)ˣ} {h : Lattice r} {x : (M E n)ˣ}

theorem rational_lead (α : K →+* B) (j : B →+* E) (ι : K →+* A)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hx : x ∈ Q) (ha : Over A x) (hf : twistMap σ θ x = x)
    (hu : High (grade w h) 0 x.val) :
    SatakeLeading.upper (grade w h) x.val ∧
    ∃ d ∈ Q, d.val = lead x.val ∧ twistMap σ θ d = d ∧
      ∃ a : (M A n)ˣ, ICv.mp A.subtype a = d ∧ ∃ z, a.val = tor w z := by
  have hxg := (hq _).mp hx
  have hup := upper_over j hg hG hr hxg hu
  have hinv := upper_over j hg hG hr ((hq _).mp (Q.inv_mem hx)) (high_inverse hu)
  let d : (M E n)ˣ := ⟨lead x.val,lead x.inv,
    upper_lead_mul hup hinv x.val_inv,upper_lead_mul hinv hup x.inv_val⟩
  have hd : ICv.good S d := lift_lead j hg hG hr hxg hu rfl
  refine ⟨hup,d,(hq _).mpr hd,rfl,?_,?_⟩
  · apply Units.ext
    ext i k
    rw [twist_entry]
    change θ (lead x.val (σ.symm i) (σ.symm k)) = lead x.val i k
    by_cases e : i = k
    · subst k
      rw [lead,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,←twist_entry,hf]
    rw [lead,Matrix.diagonal_apply_ne _ (σ.symm.injective.ne e),
      Matrix.diagonal_apply_ne _ e,map_zero]
  · have hy : Over A d := by
      intro i k
      change Matrix.diagonal (fun b => x.val b b) i k ∈ A
      rw [Matrix.diagonal_apply]
      split
      · exact ha _ _
      exact A.zero_mem
    obtain ⟨a,ea⟩ := hy.lift
    refine ⟨a,ea,?_⟩
    letI := ι.toAlgebra
    have hg' : ICv.good S a :=
      (reflect_good A.subtype A.subtype.injective a).mp (by rw [ea];exact hd)
    apply torus_extension α hg hG hr hg'
    intro i k ne
    apply A.subtype.injective
    change (ICv.mp A.subtype a).val i k = A.subtype 0
    rw [map_zero,ea]
    exact Matrix.diagonal_apply_ne _ (fun h => ne (congrArg _ h))

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K : Type} [Field K] {n : ℕ} {v : Fin n → ℤ}
  {R : Subgroup (M (PowerSeries K) n)ˣ}

def seriesOrder (v : Fin n → ℤ) (x : M (PowerSeries K) n) : Prop :=
  ∀ i j d, d < (v j - v i).toNat → PowerSeries.coeff d (x i j) = 0

lemma seriesOrder.dvd {x : M (PowerSeries K) n} (hx : seriesOrder v x) (i j : Fin n) :
    PowerSeries.X ^ (v j - v i).toNat ∣ x i j :=
  PowerSeries.X_pow_dvd_iff.mpr (hx i j)

lemma seriesOrder.one (v : Fin n → ℤ) : seriesOrder v (1 : M (PowerSeries K) n) := by
  intro i j d hd
  rw [Matrix.one_apply_ne (fun e => by subst j; omega),map_zero]

lemma seriesOrder.mul {x y : M (PowerSeries K) n} (hx : seriesOrder v x)
    (hy : seriesOrder v y) : seriesOrder v (x * y) := by
  intro i j
  apply PowerSeries.X_pow_dvd_iff.mp
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro a _
  have hm := mul_dvd_mul (hx.dvd i a) (hy.dvd a j)
  rw [←pow_add] at hm
  exact dvd_trans (pow_dvd_pow _ (by omega)) hm

def seriesGroup (R : Subgroup (M (PowerSeries K) n)ˣ) (v : Fin n → ℤ) :
    Subgroup (M (PowerSeries K) n)ˣ where
  carrier := {x | x ∈ R ∧ seriesOrder v x.val ∧ seriesOrder v x.inv}
  one_mem' := ⟨R.one_mem,seriesOrder.one _,seriesOrder.one _⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨R.mul_mem hx.1 hy.1,hx.2.1.mul hy.2.1,hy.2.2.mul hx.2.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨R.inv_mem hx.1,hx.2.2,hx.2.1⟩

@[simp] lemma mem_seriesGroup {x : (M (PowerSeries K) n)ˣ} :
    x ∈ seriesGroup R v ↔ x ∈ R ∧ seriesOrder v x.val ∧ seriesOrder v x.inv := Iff.rfl

lemma seriesOrder.rescale {x : M (PowerSeries K) n} (hx : seriesOrder v x) (c : K) :
    seriesOrder v ((PowerSeries.rescale c).mapMatrix x) := by
  intro i j d hd
  change PowerSeries.coeff d (PowerSeries.rescale c (x i j)) = 0
  rw [PowerSeries.coeff_rescale,hx i j d hd,mul_zero]

lemma series_rescale {S : Set (MvPolynomial (Bi n) ℤ)}
    (hR : ∀ x, x ∈ R ↔ ICv.good S x) (v : Fin n → ℤ) (c : K)
    (x : (M (PowerSeries K) n)ˣ) (hx : x ∈ seriesGroup R v) :
    ICv.mp (PowerSeries.rescale c) x ∈ seriesGroup R v := by
  obtain ⟨hr,h,h'⟩ := mem_seriesGroup.mp hx
  exact mem_seriesGroup.mpr
    ⟨(hR _).mpr (ICv.go _ ((hR _).mp hr)),h.rescale c,h'.rescale c⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
  {t : E}

include hO in
lemma series_integral (u : PowerSeries K) : W u ∈ O := by
  have hu : W u ∈ W.range := ⟨u,rfl⟩
  rw [←hO] at hu
  exact hu.2

include hi in
lemma series_X_ne : W PowerSeries.X ≠ 0 :=
  fun h => PowerSeries.X_ne_zero (hi (h.trans (map_zero W).symm))

include hi hO

lemma series_X_pow (u : PowerSeries K) (m : ℕ) :
    W u / W PowerSeries.X ^ m ∈ O ↔
    ∀ d : ℕ, d < m → PowerSeries.coeff d u = 0 := by
  have hp := pow_ne_zero m (series_X_ne W hi)
  rw [← PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h
    have hm : W u / W PowerSeries.X ^ m ∈ W.range := by
      rw [←hO]
      have hx : W PowerSeries.X ∈ Subfield.closure (Set.range W) :=
        Subfield.subset_closure ⟨PowerSeries.X,rfl⟩
      exact ⟨(Subfield.closure (Set.range W)).div_mem
        (Subfield.subset_closure ⟨u,rfl⟩)
        (pow_mem hx m),h⟩
    obtain ⟨z,hz⟩ := hm
    refine ⟨z,hi ?_⟩
    rw [map_mul,map_pow,hz,mul_comm,div_mul_cancel₀ _ hp]
  · rintro ⟨z,hz⟩
    rw [hz,map_mul,map_pow,mul_comm,mul_div_cancel_right₀ _ hp]
    exact series_integral O W hO z

lemma series_X_not_unit : (W PowerSeries.X)⁻¹ ∉ O := by
  intro h
  have he : W 1 / W PowerSeries.X ^ 1 ∈ O := by simpa using h
  have hz := (series_X_pow O W hi hO 1 1).mp he 0 (by decide)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_one] at hz
  exact one_ne_zero hz

lemma series_ratios (htF : t ∈ Subfield.closure (Set.range W))
    (hto : t ∈ O) (ht' : t⁻¹ ∉ O)
    (hh : ∀ x ∈ Subfield.closure (Set.range W), x ∈ O → x⁻¹ ∉ O → x / t ∈ O) :
    W PowerSeries.X / t ∈ O ∧ t / W PowerSeries.X ∈ O := by
  refine ⟨hh _ (Subfield.subset_closure ⟨PowerSeries.X,rfl⟩)
    (series_integral O W hO _) (series_X_not_unit O W hi hO),?_⟩
  have hm : t ∈ W.range := by rw [←hO]; exact ⟨htF,hto⟩
  obtain ⟨u,hu⟩ := hm
  have hnu : ¬ IsUnit u := by
    intro h
    have he : u * h.unit.inv = 1 := h.unit.val_inv
    have he' : W u * W h.unit.inv = 1 := by rw [←map_mul,he,map_one]
    have hwi : (W u)⁻¹ = W h.unit.inv := by
      calc
        (W u)⁻¹ = (W u)⁻¹ * (W u * W h.unit.inv) := by rw [he',mul_one]
        _ = W h.unit.inv := inv_mul_cancel_left₀ (h.map W).ne_zero _
    apply ht'
    rw [←hu,hwi]
    exact series_integral O W hO _
  have hx : PowerSeries.X ∣ u :=
    PowerSeries.X_dvd_iff.mpr (by
      by_contra hn
      exact hnu (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)))
  have hd := (series_X_pow O W hi hO u 1).mpr
    (PowerSeries.X_pow_dvd_iff.mp (by rw [pow_one];exact hx))
  rwa [pow_one,hu] at hd

lemma series_scale (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O)
    (h2 : t / W PowerSeries.X ∈ O) (u : PowerSeries K) (a : ℤ) :
    t ^ a * W u ∈ O ↔ ∀ d : ℕ, d < (-a).toNat → PowerSeries.coeff d u = 0 := by
  have hx := series_X_ne W hi
  by_cases ha : 0 ≤ a
  · have hto := mul_mem h2 (series_integral O W hO PowerSeries.X)
    rw [div_mul_cancel₀ _ hx] at hto
    have hp := pow_mem hto a.toNat
    rw [←zpow_natCast,Int.toNat_of_nonneg ha] at hp
    exact iff_of_true (mul_mem hp (series_integral O W hO u)) (fun d hd => by omega)
  have he : t ^ a = (t ^ (-a).toNat)⁻¹ := by
    rw [←zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -a),zpow_neg,inv_inv]
  rw [he,mul_comm,←div_eq_mul_inv,←series_X_pow O W hi hO]
  constructor
  · intro h
    have hm := mul_mem h (pow_mem h2 (-a).toNat)
    rwa [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ ht)] at hm
  · intro h
    have hm := mul_mem h (pow_mem h1 (-a).toNat)
    rwa [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hx)] at hm

lemma seriesOrder_iff (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O)
    (h2 : t / W PowerSeries.X ∈ O) (v : Fin n → ℤ) (x : M (PowerSeries K) n) :
    seriesOrder v x ↔ ∀ i j, t ^ (v i - v j) * W (x i j) ∈ O := by
  simp only [seriesOrder,series_scale O W hi hO ht h1 h2,neg_sub]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
variable {K E : Type} [Field K] [Field E]
  (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
  {t : E} (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O) (h2 : t / W PowerSeries.X ∈ O)

lemma integral_ratio {x y : E} (hy : y ≠ 0) :
    x / y ∈ O ↔ O.valuation x ≤ O.valuation y := by
  have hp : 0 < O.valuation y := by simp [pos_iff_ne_zero,hy]
  rw [←O.valuation_le_one_iff,map_div₀,div_le_one₀ hp]

lemma same_order {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    x / y ∈ O ∧ y / x ∈ O ↔ O.valuation x = O.valuation y := by
  rw [integral_ratio O hy,integral_ratio O hx,le_antisymm_iff]

include hi hO ht h1 h2

lemma order_strict : StrictAnti (fun a : ℤ => O.valuation t ^ a) := by
  have he := (same_order O (series_X_ne W hi) ht).mp ⟨h1,h2⟩
  apply zpow_right_strictAnti₀ (by simp [pos_iff_ne_zero,ht])
  rw [←he]
  apply lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (series_integral O W hO _))
  intro h
  apply series_X_not_unit O W hi hO
  rw [←O.valuation_le_one_iff,map_inv₀,h,inv_one]

lemma series_valuation {u : PowerSeries K} (hu : u ≠ 0) :
    O.valuation (W u) = O.valuation t ^ u.order.toNat := by
  let f : PowerSeries K →+* O := W.codRestrict O (series_integral O W hO)
  have hm : O.valuation (W (PowerSeries.divXPowOrder u)) = 1 :=
    (O.valuation_eq_one_iff _).mp ((PowerSeries.isUnit_divided_by_X_pow_order hu).map f)
  have he := (same_order O (series_X_ne W hi) ht).mp ⟨h1,h2⟩
  calc
    _ = O.valuation (W (PowerSeries.X ^ u.order.toNat * PowerSeries.divXPowOrder u)) := by
      rw [PowerSeries.X_pow_order_mul_divXPowOrder]
    _ = _ := by rw [map_mul,map_mul,map_pow,map_pow,hm,mul_one,he]

lemma order_exists {x : E} (hx : x ∈ Subfield.closure (Set.range W)) (hne : x ≠ 0) :
    ∃ a : ℤ, O.valuation x = O.valuation t ^ a := by
  have hle : Subring.closure (Set.range W) ≤ W.range :=
    Subring.closure_le.mpr (fun _ h => h)
  obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨u,rfl⟩ := hle ha
  obtain ⟨v,rfl⟩ := hle hb
  have hu : u ≠ 0 := fun h => hne (by rw [h,map_zero,zero_div])
  have hv : v ≠ 0 := fun h => hne (by rw [h,map_zero,div_zero])
  have hne' : O.valuation t ≠ 0 := by simp [ht]
  refine ⟨(u.order.toNat : ℤ) - v.order.toNat,?_⟩
  rw [map_div₀,series_valuation O W hi hO ht h1 h2 hu,
    series_valuation O W hi hO ht h1 h2 hv,zpow_sub₀ hne',zpow_natCast,zpow_natCast]

lemma series_order (z : (Subfield.closure (Set.range W))ˣ) :
    ∃! a : ℤ, z.val.val / t^a ∈ O ∧ t^a / z.val.val ∈ O := by
  have hz : z.val.val ≠ 0 := fun h => z.ne_zero (Subtype.ext h)
  have he (a : ℤ) : z.val.val / t^a ∈ O ∧ t^a / z.val.val ∈ O ↔
      O.valuation z.val.val = O.valuation t ^ a := by
    rw [same_order O hz (zpow_ne_zero _ ht),map_zpow₀]
  obtain ⟨a,ha⟩ := order_exists O W hi hO ht h1 h2 z.val.property hz
  refine ⟨a,(he a).mpr ha,fun b hb => ?_⟩
  exact (order_strict O W hi hO ht h1 h2).injective (((he b).mp hb).symm.trans ha)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY

variable {E : Type} [Field E] {n r : ℕ}

/-- A weakly order-preserving permutation cannot change a value on a finite orbit. -/
lemma orbit_order_fixed {α : Type*} [LinearOrder α] (σ : Equiv.Perm (Fin n))
    (f : Fin n → α) (h : ∀ i j, f i ≤ f j → f (σ i) ≤ f (σ j)) :
    ∀ i, f (σ i) = f i := by
  intro i
  have hn := orderOf_pos σ
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m+1 = orderOf σ := ⟨orderOf σ - 1,by omega⟩
  have he : (σ^(m+1)) i = i := by rw [hm,pow_orderOf_eq_one] <;> rfl
  rcases le_total (f i) (f (σ i)) with hi|hi
  · have aux (l : ℕ) : f (σ i) ≤ f ((σ^(l+1)) i) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ' σ (l+1)]
        exact h i _ (hi.trans ih)
    exact le_antisymm (by simpa only [he] using aux m) hi
  · have aux (l : ℕ) : f ((σ^(l+1)) i) ≤ f (σ i) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ' σ (l+1)]
        exact h _ i (ih.trans hi)
    exact le_antisymm hi (by simpa only [he] using aux m)

lemma valuation_fixed (O : ValuationSubring E) (A : Subfield E) (σ : Equiv.Perm (Fin n))
    (θ : E →+* E) (hθ : ∀ x ∈ A, x ∈ O → θ x ∈ O)
    (z : Fin n → Aˣ)
    (hf : ∀ i, θ (z i).val.val = (z (σ i)).val.val) :
    ∀ i, O.valuation (z (σ i)).val.val = O.valuation (z i).val.val := by
  have hn (j : Fin n) : (z j).val.val ≠ 0 := fun h => (z j).ne_zero (Subtype.ext h)
  apply orbit_order_fixed σ (fun i => O.valuation (z i).val.val)
  intro i j hij
  have hm := hθ _ (A.div_mem (z i).val.property (z j).val.property)
    ((integral_ratio O (hn j)).mpr hij)
  rw [map_div₀,hf,hf] at hm
  exact (integral_ratio O (hn (σ j))).mp hm

lemma chi_valuation (O : ValuationSubring E) (A : Subfield E) {t : E} (ht : t ≠ 0)
    (z : Fin r → Aˣ) (e : Lattice r) (he : ∀ j, O.valuation (z j).val.val = O.valuation t ^ e j)
    (a : Lattice r) :
    O.valuation (chi z a).val.val = O.valuation t ^ pairing a e := by
  have hn : O.valuation t ≠ 0 := by simp [ht]
  have aux (s : Finset (Fin r)) : O.valuation (A.subtype (∏ j ∈ s, z j ^ a j).val) =
      O.valuation t ^ (∑ j ∈ s, a j * e j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,Units.val_mul,map_mul,map_mul,ih,
        Units.val_zpow_eq_zpow_val,map_zpow₀,map_zpow₀,
        show O.valuation (A.subtype (z j).val) = O.valuation t ^ e j from he j,
        zpow_add₀ hn,mul_comm (a j),zpow_mul]
  exact aux _

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
  (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
  {t : E} (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O) (h2 : t / W PowerSeries.X ∈ O)

include hi hO ht h1 h2

theorem torus_order (w : Fin n → Lattice r) (z : Fin r → (Subfield.closure (Set.range W))ˣ) :
    ∃ e : Lattice r,
      (∀ i, (chi z (w i)).val.val / t ^ grade w e i ∈ O ∧
        t ^ grade w e i / (chi z (w i)).val.val ∈ O) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (θ : E →+* E),
        (∀ x ∈ Subfield.closure (Set.range W), x ∈ O → θ x ∈ O) →
        (∀ i, θ (chi z (w i)).val.val = (chi z (w (σ i))).val.val) →
        StableDegree w σ e := by
  choose e he using fun j => order_exists O W hi hO ht h1 h2 (z j).val.property
    (fun h => (z j).ne_zero (Subtype.ext h))
  have ha (i : Fin n) : O.valuation (chi z (w i)).val.val =
      O.valuation t ^ grade w e i := chi_valuation O _ ht z e he (w i)
  refine ⟨e,?_,?_⟩
  · intro i
    have hn : (chi z (w i)).val.val ≠ 0 := fun h => (chi z (w i)).ne_zero (Subtype.ext h)
    rw [same_order O hn (zpow_ne_zero _ ht),map_zpow₀]
    exact ha i
  · intro σ θ hθ hf i
    have hv := valuation_fixed O _ σ θ hθ (fun j => chi z (w j)) hf i
    exact (order_strict O W hi hO ht h1 h2).injective
      ((ha (σ i)).symm.trans (hv.trans (ha i)))

theorem torus_order_map (w : Fin n → Lattice r)
    (z : Fin r → (Subfield.closure (Set.range W))ˣ)
    (x : (M (Subfield.closure (Set.range W)) n)ˣ) (hx : x.val = tor w z)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hθ : ∀ a ∈ Subfield.closure (Set.range W), a ∈ O → θ a ∈ O)
    (hf : twistMap σ θ (ICv.mp (Subfield.closure (Set.range W)).subtype x) =
      ICv.mp (Subfield.closure (Set.range W)).subtype x) :
    ∃ e : Lattice r, StableDegree w σ e ∧
      ∀ i, (x.val i i).val / t ^ grade w e i ∈ O ∧ t ^ grade w e i / (x.val i i).val ∈ O := by
  obtain ⟨e,he,hs⟩ := torus_order O W hi hO ht h1 h2 w z
  have hd (i : Fin n) : (x.val i i).val = (chi z (w i)).val.val := by
    rw [hx,tor,Matrix.diagonal_apply_eq]
  refine ⟨e,hs σ θ hθ ?_,fun i => by rw [hd];exact he i⟩
  intro i
  have hm := congrArg (fun y : (M E n)ˣ => y.val (σ i) (σ i)) hf
  change θ (x.val (σ.symm (σ i)) (σ.symm (σ i))).val = (x.val (σ i) (σ i)).val at hm
  rwa [Equiv.symm_apply_apply,hd,hd] at hm

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {O : ValuationSubring E} {Q : Subgroup (M E n)ˣ}
    {A : Subfield E} {a e : Lattice r}

lemma diag_integral {x : (M E n)ˣ} {f : Fin n → E}
    (he : x.val = Matrix.diagonal f) (hu : ∀ i, f i ∈ O ∧ (f i)⁻¹ ∈ O) : IsIntMat O x := by
  have hn : ∀ i, f i ≠ 0 := by
    have hx := x.isUnit
    rw [he,Matrix.isUnit_diagonal] at hx
    exact fun i => (Pi.isUnit_iff.mp hx i).ne_zero
  have hi : x.inv = Matrix.diagonal (fun i => (f i)⁻¹) := by
    apply left_inv_eq_right_inv x.inv_val
    rw [he,Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hn _),Matrix.diagonal_one]
  intro i j
  rw [he,hi,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · exact hu i
  exact ⟨O.zero_mem,O.zero_mem⟩

lemma quotient_geoK {x : (M E n)ˣ} {t : Eˣ} (ht : t.val ∈ A) (hx : x ∈ Q)
    (ha : Over A x) (hd : WY.diag x.val) (hg : diagUnit w e t ∈ Q)
    (hu : ∀ i, x.val i i / t.val ^ grade w e i ∈ O ∧
                t.val ^ grade w e i / x.val i i ∈ O) :
    (diagUnit w e t)⁻¹ * x ∈ geoK Q A O := by
  refine ⟨Q.mul_mem (Q.inv_mem hg) hx,(over_diag w e ht).inv.mul ha,?_⟩
  apply diag_integral (f := fun i => x.val i i / t.val ^ grade w e i)
  · ext i j
    have hinv : (diagUnit w e t)⁻¹ = diagUnit w e t⁻¹ := Units.ext rfl
    rw [Units.val_mul,hinv,diag_val,Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Units.val_inv_eq_inv_val,inv_zpow,div_eq_mul_inv,mul_comm]
    rw [hd i j hij,mul_zero,Matrix.diagonal_apply_ne _ hij]
  intro i
  rw [inv_div]
  exact hu i

lemma over_torus (w : Fin n → Lattice r) (z : Fin r → Aˣ)
    {x : (M A n)ˣ} (hx : x.val = tor w z) :
    WY.diag (ICv.mp A.subtype x).val ∧
    ∀ i, (ICv.mp A.subtype x).val i i = (chi z (w i)).val.val := by
  constructor
  · intro i j hij
    change A.subtype (x.val i j) = 0
    rw [hx,tor,Matrix.diagonal_apply_ne _ hij,map_zero]
  intro i
  change A.subtype (x.val i i) = _
  rw [hx,tor,Matrix.diagonal_apply_eq]
  rfl

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open WeylStep

def Dominant (D : Finset (Lattice r × Lattice r)) (h a : Lattice r) :=
  ∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.1 a

variable [IsAlgClosed B] {h e a : Lattice r}

lemma weight_mul (hg : model G w D) (σ τ : ModelW G) (e : Lattice r) :
    grade w e ∘ WY.coord (σ * τ) = (grade w e ∘ WY.coord τ) ∘ WY.coord σ := by
  funext i
  exact congrArg (fun z => pairing z e) (hg.coord_mul σ τ i)

lemma weight_one (hg : model G w D) (e : Lattice r) :
    grade w e ∘ WY.coord (1 : ModelW G) = grade w e := by
  funext i
  exact congrArg (fun z => pairing z e) (hg.coord_one i)

lemma moved_lattice (hg : model G w D) (σ : ModelW G) (e : Lattice r) :
    ∃ a, grade w a = grade w e ∘ WY.coord σ :=
  hg.coordinates _ (actLinear σ (⟨grade w e,hg.grade_co e⟩ : CW (group G))).property

lemma reflect_gain (hg : model G w D) {d : Lattice r × Lattice r}
    (hd : d ∈ D) (hp : 0 < pairing d.1 h) (hn : pairing d.1 a < 0)
    {ρ : ModelW G} (hr : Reflects w ρ d.1 d.2) :
    score (grade w h) (grade w a) < score (grade w h) (grade w a ∘ WY.coord ρ) := by
  have he : score (grade w h) (grade w a ∘ WY.coord ρ) =
      score (grade w h) (grade w a) - pairing d.1 a * pairing d.2 (dualHeight w h) := by
    unfold score grade
    rw [pairing_dualHeight,Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply,hr]
    ring
  rw [he]
  have ht := mul_neg_of_neg_of_pos hn ((hg.gram_pos h hd).mpr hp)
  omega

theorem choose_dominant (hg : model G w D) (e h : Lattice r) :
    ∃ a, Dominant D h a ∧ ∃ σ : ModelW G, grade w a = grade w e ∘ WY.coord σ := by
  classical
  letI := wg_finite (group G)
  letI : Fintype (ModelW G) := Fintype.ofFinite _
  obtain ⟨σ,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (ModelW G))
    (fun σ => score (grade w h) (grade w e ∘ WY.coord σ)) Finset.univ_nonempty
  obtain ⟨a,ha⟩ := moved_lattice hg σ e
  refine ⟨a,?_,σ,ha⟩
  intro d hd hp
  by_contra! hn
  obtain ⟨ρ,hr⟩ := hg.weyl_reflect hd
  have hu := hm (ρ*σ) (Finset.mem_univ _)
  rw [weight_mul hg,←ha] at hu
  exact (reflect_gain hg hd hp hn hr).not_ge hu

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open WeylStep

variable [IsAlgClosed B] {h e a : Lattice r}

lemma wall_of_flip (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (ha : Dominant D h a) (he : Dominant D h e) (σ : ModelW G)
    (hs : grade w a = grade w e ∘ WY.coord σ) (hn : σ ≠ 1) :
    ∃ ρ : ModelW G, grade w a = grade w a ∘ WY.coord ρ ∧
      score (grade w h) (grade w h ∘ WY.coord σ) <
        score (grade w h) (grade w h ∘ WY.coord (ρ * σ)) := by
  let H : CW (group G) := ⟨grade w h,hg.grade_co h⟩
  let U : CW (group G) := ⟨grade w e,hg.grade_co e⟩
  have hc := WC.regular_central (group G) hg.irreducible hg.isClosed hg.param hg.maximal
  obtain ⟨i,j,hij,hp,hq⟩ := sign_flip hc σ hn H (active_regular hg hr)
  obtain ⟨b,hb⟩ := active_root hg hij
  have hp' : 0 < pairing (w i - w j) h := by rw [pairing_sub];exact sub_pos.mpr hp
  obtain ⟨i',j',hij',hm⟩ := active_move σ H (active_regular hg hr) i j hij
  obtain ⟨b',hb'⟩ := active_root hg hij'
  have hq' : 0 < pairing (-(w i' - w j')) h := by
    rw [(hm H).1,(hm H).2] at hq
    rw [pairing_left_neg,pairing_sub]
    exact neg_pos.mpr (sub_neg.mpr hq)
  have hle : 0 ≤ pairing (-(w i' - w j')) e := he _ (hg.neg_root hb') hq'
  have h0 : pairing (w i - w j) a = 0 := by
    refine le_antisymm ?_ (ha _ hb hp')
    rw [pairing_left_neg,pairing_sub] at hle
    rw [pairing_sub]
    change grade w a i - grade w a j ≤ 0
    rw [hs]
    change (actLinear σ U).val i - (actLinear σ U).val j ≤ 0
    rw [(hm U).1,(hm U).2]
    exact neg_nonneg.mp hle
  obtain ⟨ρ,hρ⟩ := hg.weyl_reflect hb
  refine ⟨ρ,?_,?_⟩
  · funext k
    change pairing (w k) a = pairing (w (WY.coord ρ k)) a
    rw [hρ,h0,mul_zero,sub_zero]
  · obtain ⟨c,hc'⟩ := moved_lattice hg σ h
    rw [weight_mul hg,←hc']
    refine reflect_gain hg hb hp' ?_ hρ
    change pairing (w i - w j) c < 0
    rw [pairing_sub]
    change grade w c i - grade w c j < 0
    rw [hc']
    exact sub_neg.mpr hq

theorem dominant_unique (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (ha : Dominant D h a) (he : Dominant D h e)
    (horb : ∃ σ : ModelW G, grade w a = grade w e ∘ WY.coord σ) : a = e := by
  classical
  haveI := wg_finite (group G)
  letI : Fintype (ModelW G) := Fintype.ofFinite _
  let P := Finset.univ.filter fun σ : ModelW G => grade w a = grade w e ∘ WY.coord σ
  have hp : P.Nonempty := by
    obtain ⟨σ,hσ⟩ := horb
    exact ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσ⟩⟩
  obtain ⟨σ,hs,hm⟩ := Finset.exists_max_image P
    (fun σ => score (grade w h) (grade w h ∘ WY.coord σ)) hp
  have hs' : grade w a = grade w e ∘ WY.coord σ := (Finset.mem_filter.mp hs).2
  by_cases h1 : σ = 1
  · rw [h1,weight_one hg] at hs'
    exact hg.grade_inj (congrFun hs')
  obtain ⟨ρ,hρ,hn⟩ := wall_of_flip hg hr ha he σ hs' h1
  exact False.elim (hn.not_ge (hm (ρ*σ) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [weight_mul hg,←hs'];exact hρ⟩)))

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

open WeylStep Matrix
variable {O : ValuationSubring E} {Q : Subgroup (M E n)ˣ}
    {A : Subfield E} {a e : Lattice r}

lemma constant_geoK (j : K →+* E) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (ha : ∀ c, j c ∈ A) (ho : ∀ c, j c ∈ O) {x : (M K n)ˣ} (hx : ICv.good S x) :
    ICv.mp j x ∈ geoK Q A O :=
  ⟨(hq _).mpr (ICv.go _ hx),fun _ _ => ha _,fun _ _ => ⟨ho _,ho _⟩⟩

lemma moved_diag {x : (M E n)ˣ} (hr : Rel (grade w a) (grade w e) x.val) (t : Eˣ) :
    diagUnit w a t = x * diagUnit w e t * x⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  ext i j
  rw [Units.val_mul,Units.val_mul,diag_val,diag_val,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : x.val i j = 0
  · rw [h,zero_mul,mul_zero]
  rw [hr _ _ h,mul_comm]

variable [IsAlgClosed B]

lemma orbit_of_rel (hg : model G w D) {x : (M B n)ˣ} (hx : x ∈ G)
    (hn : x ∈ Subgroup.normalizer (torGroup G))
    (he : Rel (grade w a) (grade w e) x.val) :
    ∃ σ : ModelW G, grade w a = grade w e ∘ WY.coord σ := by
  let z : WY.Norm (mats G) := ⟨x.val,torGroup_normal hx hn⟩
  let σ : ModelW G := ⟨onT (group G) z,z,rfl⟩
  let U : CW (group G) := ⟨grade w e,hg.grade_co e⟩
  obtain ⟨π,hπ⟩ := WY.nz_perm x.val ((group G).det (mats_mem hx))
  refine ⟨σ,funext fun i => ?_⟩
  exact (he i _ (hπ i)).trans ((moved_entries σ z rfl U).1 i _ (hπ i)).symm

lemma dbl_of_orbit [IsAlgClosed K] (α : K →+* B) (j : K →+* E)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (ha : ∀ c, j c ∈ A) (ho : ∀ c, j c ∈ O) (t : Eˣ)
    (horb : ∃ σ : ModelW G, grade w a = grade w e ∘ WY.coord σ) :
    Dbl (geoK Q A O) (diagUnit w a t) (diagUnit w e t) := by
  obtain ⟨σ,hσ⟩ := horb
  obtain ⟨z,hz⟩ := σ.property
  obtain ⟨x,hx,ex⟩ := z.property.1
  have hr : Rel (grade w a) (grade w e) x.val := by
    rw [ex,hσ]
    exact (moved_entries σ z hz ⟨grade w e,hG.grade_co e⟩).1
  obtain ⟨y,hy,hs⟩ := const_support α ((hg _).mp hx)
  have hrel : Rel (grade w a) (grade w e) y.val := fun i k h => hr i k (hs i k h)
  have hy' := constant_geoK j hq ha ho hy
  exact ⟨_,hy',_,(geoK Q A O).inv_mem hy',moved_diag (hrel.map j) t⟩

lemma permutation_grade (hg : model G w D) (σ : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j) (e : Lattice r) :
    ∃ a, grade w a = grade w e ∘ σ.symm := by
  apply hg.coordinates
  intro c
  obtain ⟨x,hx,hx'⟩ := hg.grade_co e c
  obtain ⟨y,hy,hy'⟩ := hs x hx
  refine ⟨y,hy,?_⟩
  ext i j
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [hy',hx']
  simp [pt,Matrix.diagonal_apply]

lemma twist_diag (σ : Equiv.Perm (Fin n)) (θ : E →+* E) {t : Eˣ} (ht : θ t.val = t.val)
    (ha : grade w a = grade w e ∘ σ.symm) :
    twistMap σ θ (diagUnit w e t) = diagUnit w a t := by
  apply Units.ext
  ext i j
  rw [twist_entry,diag_val,diag_val,ha]
  by_cases hn : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,map_zpow₀,ht]
    rfl
  rw [Matrix.diagonal_apply_ne _ (σ.symm.injective.ne hn),Matrix.diagonal_apply_ne _ hn,map_zero]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K : Type} [Field K] {n : ℕ} {Y : Subgroup (M K n)ˣ}
  {R : Subgroup (M (PowerSeries K) n)ˣ} {S : Set (MvPolynomial (Bi n) ℤ)}

lemma series_ring [IsAlgClosed K] (hY : ∀ x, x ∈ Y ↔ ICv.good S x) :
    ∃ R : Subgroup (M (PowerSeries K) n)ˣ, ∀ x, x ∈ R ↔ ICv.good S x := by
  let E := FractionRing (PowerSeries K)
  let j := algebraMap (PowerSeries K) E
  have hj : Function.Injective j := IsFractionRing.injective _ _
  obtain ⟨H,hH⟩ := ICv.groupE (j.comp PowerSeries.C) S Y hY
  refine ⟨H.comap (ICv.mp j),?_⟩
  intro x
  exact (hH _).trans (reflect_good j hj x)

def seriesAction (σ : Equiv.Perm (Fin n)) (f : K →+* K) :
    (M (PowerSeries K) n)ˣ →* (M (PowerSeries K) n)ˣ :=
  (Units.map (Matrix.reindexRingEquiv (PowerSeries K) σ).toMonoidHom).comp
    (ICv.mp (PowerSeries.map f))

lemma series_twist_good [IsAlgClosed K] (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (σ : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : K →+* K) (x : (M (PowerSeries K) n)ˣ) (hx : ICv.good S x) :
    ICv.good S (seriesAction σ f x) := by
  let E := FractionRing (PowerSeries K)
  let j := algebraMap (PowerSeries K) E
  have hj : Function.Injective j := IsFractionRing.injective _ _
  apply (reflect_good j hj _).mp
  have he : ICv.mp j (seriesAction σ f x) =
      twistMap σ (RingHom.id E) (ICv.mp j (ICv.mp (PowerSeries.map f) x)) := by
    apply Units.ext
    apply Matrix.ext
    intro i l
    rfl
  rw [he]
  exact twist_good S hY (j.comp PowerSeries.C) σ hs (RingHom.id E) _
    (ICv.go j (ICv.go (PowerSeries.map f) hx))

lemma series_twist [IsAlgClosed K] (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hR : ∀ x, x ∈ R ↔ ICv.good S x) (v : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (hv : ∀ i, v (σ i) = v i)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : K →+* K) (x : (M (PowerSeries K) n)ˣ) (hx : x ∈ seriesGroup R v) :
    seriesAction σ f x ∈ seriesGroup R v := by
  obtain ⟨hr,h,h'⟩ := mem_seriesGroup.mp hx
  have hs' (i : Fin n) : v (σ.symm i) = v i := by
    rw [←hv (σ.symm i),Equiv.apply_symm_apply]
  have ht (a : (M (PowerSeries K) n)ˣ) (ha : seriesOrder v a.val) :
      seriesOrder v (seriesAction σ f a).val := by
    intro i j d hd
    change PowerSeries.coeff d (PowerSeries.map f (a.val (σ.symm i) (σ.symm j))) = 0
    rw [PowerSeries.coeff_map,ha (σ.symm i) (σ.symm j) d (by rwa [hs',hs']),map_zero]
  exact mem_seriesGroup.mpr
    ⟨(hR _).mpr (series_twist_good hY σ hs f x ((hR _).mp hr)),ht x h,by
      change seriesOrder v ((seriesAction σ f x)⁻¹).val
      rw [←map_inv]
      exact ht x⁻¹ h'⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)}
  (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)

include hi hO in
lemma lift_integral (x : (M E n)ˣ) (hx : ICv.good S x)
    (ha : ∀ i j, x.val i j ∈ Subfield.closure (Set.range W))
    (hb : ∀ i j, x.inv i j ∈ Subfield.closure (Set.range W))
    (hc : ∀ i j, x.val i j ∈ O ∧ x.inv i j ∈ O) :
    ∃ y : (M (PowerSeries K) n)ˣ, ICv.mp W y = x ∧ ICv.good S y := by
  have hv (i j) : ∃ z : PowerSeries K, W z = x.val i j := by
    change x.val i j ∈ W.range
    rw [←hO]
    exact ⟨ha i j,(hc i j).1⟩
  have hv' (i j) : ∃ z : PowerSeries K, W z = x.inv i j := by
    change x.inv i j ∈ W.range
    rw [←hO]
    exact ⟨hb i j,(hc i j).2⟩
  choose a ea using hv
  choose b eb using hv'
  let A : M (PowerSeries K) n := Matrix.of a
  let B : M (PowerSeries K) n := Matrix.of b
  let r : M (PowerSeries K) n →+* M E n := W.mapMatrix
  have er : Function.Injective r := fun _ _ h =>
    Matrix.ext fun i j => hi (congrArg (fun m : M E n => m i j) h)
  have hA : r A = x.val := Matrix.ext ea
  have hB : r B = x.inv := Matrix.ext eb
  have ab : A * B = 1 := er (by rw [map_mul,hA,hB,x.val_inv,map_one])
  have ba : B * A = 1 := er (by rw [map_mul,hB,hA,x.inv_val,map_one])
  let y : (M (PowerSeries K) n)ˣ := ⟨A,B,ab,ba⟩
  have hy : ICv.mp W y = x := Units.ext hA
  refine ⟨y,hy,(reflect_good W hi y).mp ?_⟩
  rwa [hy]

include hi hO in
lemma series_constant_zero (u : PowerSeries K) :
    PowerSeries.constantCoeff u = 0 ↔ W u = 0 ∨ (W u)⁻¹ ∉ O := by
  constructor
  · intro h
    by_cases hz : W u = 0
    · exact Or.inl hz
    right
    intro hm
    have hr : (W u)⁻¹ ∈ W.range := by
      rw [←hO]
      exact ⟨(Subfield.closure (Set.range W)).inv_mem (Subfield.subset_closure ⟨u,rfl⟩),hm⟩
    obtain ⟨a,ha⟩ := hr
    have he : u * a = 1 := hi (by rw [map_mul,ha,mul_inv_cancel₀ hz,map_one])
    have he' := congrArg PowerSeries.constantCoeff he
    rw [map_mul,h,zero_mul,map_one] at he'
    exact zero_ne_one he'
  · intro h
    by_contra hn
    have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    have hw := (hu.map W).ne_zero
    have he : W u * W hu.unit.inv = 1 := by
      rw [←map_mul,show u * hu.unit.inv = 1 from hu.unit.val_inv,map_one]
    apply h.resolve_left hw
    have he' : (W u)⁻¹ = W hu.unit.inv := by
      calc
        (W u)⁻¹ = (W u)⁻¹ * (W u * W hu.unit.inv) := by rw [he,mul_one]
        _ = W hu.unit.inv := inv_mul_cancel_left₀ hw _
    rw [he']
    exact series_integral O W hO _

variable {x : (M E n)ˣ} {y : (M (PowerSeries K) n)ˣ}

include hi hO in
lemma reduce_integral (hy : ICv.mp W y = x) (hx : ICv.good S x) :
    ICv.good S (ICv.mp PowerSeries.constantCoeff y) ∧
    ∀ i j, (ICv.mp PowerSeries.constantCoeff y).val i j = 0 ↔
      x.val i j = 0 ∨ (x.val i j)⁻¹ ∉ O := by
  subst x
  exact ⟨ICv.go _ ((reflect_good W hi y).mp hx),fun i j =>
    series_constant_zero O W hi hO (y.val i j)⟩

include hi in
lemma lift_fixed (hy : ICv.mp W y = x) (σ : Equiv.Perm (Fin n))
    (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hf : twistMap σ θ x = x) : seriesAction σ f y = y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply hi
  change W (PowerSeries.map f (y.val (σ.symm i) (σ.symm j))) = W (y.val i j)
  rw [←hw]
  change (twistMap σ θ (ICv.mp W y)).val i j = (ICv.mp W y).val i j
  rw [hy,hf]

lemma reduce_fixed (σ : Equiv.Perm (Fin n)) (f : K →+* K)
    (hf : seriesAction σ f y = y) :
    twistMap σ f (ICv.mp PowerSeries.constantCoeff y) = ICv.mp PowerSeries.constantCoeff y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have he : PowerSeries.map f (y.val (σ.symm i) (σ.symm j)) = y.val i j :=
    congrArg (fun z : (M (PowerSeries K) n)ˣ => z.val i j) hf
  have hz := congrArg (PowerSeries.coeff 0) he
  rw [PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
  exact hz

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
  {t : E}

lemma series_subfield (u : PowerSeries K) : W u ∈ Subfield.closure (Set.range W) :=
  Subfield.subset_closure ⟨u,rfl⟩

include hO in
lemma series_action_mem (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (x : E) (hx : x ∈ Subfield.closure (Set.range W)) (ho : x ∈ O) :
    θ x ∈ Subfield.closure (Set.range W) ∧ θ x ∈ O := by
  have he : x ∈ W.range := by rw [←hO];exact ⟨hx,ho⟩
  obtain ⟨u,rfl⟩ := he
  rw [hw]
  exact ⟨series_subfield W _,series_integral O W hO _⟩

include hi hO in
lemma uniform_ratios (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (ht : t ≠ 0) (htA : t ∈ Subfield.closure (Set.range W))
    (hto : t ∈ O) (ht' : t⁻¹ ∉ O)
    (hp : ∀ x ∈ Subfield.closure (Set.range W), θ x = x →
      x ∈ O → x⁻¹ ∉ O → ∃ y ∈ O, x = t*y) :
    W PowerSeries.X / t ∈ O ∧ t / W PowerSeries.X ∈ O := by
  have hx : W PowerSeries.X / t ∈ O := by
    obtain ⟨y,hy,hs⟩ := hp _ (series_subfield W PowerSeries.X)
      (by rw [hw,PowerSeries.map_X]) (series_integral O W hO _) (series_X_not_unit O W hi hO)
    rw [hs,mul_div_cancel_left₀ _ ht]
    exact hy
  apply series_ratios O W hi hO htA hto ht'
  intro x ha ho hn
  have hm : x ∈ W.range := by rw [←hO];exact ⟨ha,ho⟩
  obtain ⟨u,rfl⟩ := hm
  have hc := (series_constant_zero O W hi hO u).mpr (Or.inr hn)
  obtain ⟨z,rfl⟩ := PowerSeries.X_dvd_iff.mpr hc
  rw [map_mul,mul_div_right_comm]
  exact mul_mem hx (series_integral O W hO _)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {O : ValuationSubring E}
    {h a e : Lattice r} [IsAlgClosed B] [IsAlgClosed K]

theorem geometric_cartan (α : K →+* B) (j : B →+* E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {t : Eˣ} (ht : t.val ∈ Subfield.closure (Set.range W))
    (h1 : W PowerSeries.X / t.val ∈ O) (h2 : t.val / W PowerSeries.X ∈ O)
    {x : (M E n)ˣ} (hx : x ∈ Q) (hx' : Over (Subfield.closure (Set.range W)) x) :
    ∃ e, Dominant D h e ∧ Dbl (geoK Q (Subfield.closure (Set.range W)) O) x (diagUnit w e t) := by
  let c := W.comp PowerSeries.C
  let A := Subfield.closure (Set.range W)
  have ca : ∀ z, c z ∈ A := fun _ => series_subfield W _
  have co' : ∀ z, c z ∈ O := fun _ => series_integral O W hO _
  obtain ⟨d,hd,⟨z,hz⟩,hdx⟩ := field_torus α c ca co' hg hy hq hG hr hx hx'
  obtain ⟨e,he,_⟩ := torus_order O W hi hO t.ne_zero h1 h2 w z
  obtain ⟨ha,heq⟩ := over_torus w z hz
  have hi' := quotient_geoK ht hd (fun i k => (d.val i k).property) ha
    ((hq _).mpr (hG.diagUnit_good S hg j e t)) (fun i => by rw [heq];exact he i)
  have hc : Dbl (geoK Q A O) (ICv.mp A.subtype d) (diagUnit w e t) :=
    ⟨1,(geoK Q A O).one_mem,_,hi',by rw [one_mul,mul_inv_cancel_left]⟩
  obtain ⟨a,ha',horb⟩ := choose_dominant hG e h
  exact ⟨a,ha',(hdx.trans hc).trans (dbl_of_orbit α c hg hq hG ca co' t horb).symm⟩

theorem geoK_stable (j : B →+* E) (W : PowerSeries K →+* E)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z)) :
    ∀ x ∈ geoK Q (Subfield.closure (Set.range W)) O,
      twistMap σ θ x ∈ geoK Q (Subfield.closure (Set.range W)) O := by
  intro x hx
  have hm := series_action_mem O W hO θ f hw
  have hq' := (hq _).mpr (twist_good S hg j σ hs θ x ((hq _).mp hx.1))
  refine ⟨hq',fun i k => ?_,fun i k => ?_⟩
  · rw [twist_entry]
    exact (hm _ (hx.2.1 _ _) (hx.2.2 _ _).1).1
  · constructor
    · rw [twist_entry]
      exact (hm _ (hx.2.1 _ _) (hx.2.2 _ _).1).2
    change ((twistMap σ θ x)⁻¹).val i k ∈ O
    rw [←map_inv,twist_entry]
    exact (hm _ (hx.2.1.inv _ _) (hx.2.2 _ _).2).2

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed B] {a e h : Lattice r}

theorem maximizing_dominant (hg : model G w D) {e h : Lattice r}
    (hm : ∀ σ : ModelW G, score (grade w h) (grade w e ∘ WY.coord σ) ≤
      score (grade w h) (grade w e)) : Dominant D h e := by
  intro d hd hp
  by_contra! hn
  obtain ⟨ρ,hr⟩ := hg.weyl_reflect hd
  exact (reflect_gain hg hd hp hn hr).not_ge (hm ρ)

lemma dominant_score (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (he : Dominant D h e) (τ : ModelW G) :
    score (grade w h) (grade w e ∘ WY.coord τ) ≤ score (grade w h) (grade w e) := by
  classical
  haveI := wg_finite (group G)
  letI : Fintype (ModelW G) := Fintype.ofFinite _
  obtain ⟨σ,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (ModelW G))
    (fun σ => score (grade w h) (grade w e ∘ WY.coord σ)) Finset.univ_nonempty
  obtain ⟨a,ha⟩ := moved_lattice hg σ e
  have hd : Dominant D h a := by
    apply maximizing_dominant hg
    intro ρ
    rw [ha,←weight_mul hg]
    exact hm _ (Finset.mem_univ _)
  have heq := dominant_unique hg hr hd he ⟨σ,ha⟩
  have ht := hm τ (Finset.mem_univ _)
  rwa [←ha,heq] at ht

theorem dominant_fixed (hg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (he : Dominant D h e) (σ : Equiv.Perm (Fin n)) (hv : StableDegree w σ h)
    (ha : grade w a = grade w e ∘ σ.symm)
    (horb : ∃ τ : ModelW G, grade w a = grade w e ∘ WY.coord τ) :
    StableDegree w σ e := by
  have hs : score (grade w h) (grade w a) = score (grade w h) (grade w e) := by
    rw [ha,score,score,←Equiv.sum_comp σ
      (fun i => grade w h i * (grade w e ∘ σ.symm) i)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hv i,Function.comp_apply,Equiv.symm_apply_apply])
  have hd : Dominant D h a := by
    apply maximizing_dominant hg
    intro ρ
    obtain ⟨τ,hτ⟩ := horb
    rw [hs,hτ,←weight_mul hg]
    exact dominant_score hg hr he _
  have heq := dominant_unique hg hr hd he horb
  intro i
  have hm := congrFun ha (σ i)
  rwa [heq,Function.comp_apply,Equiv.symm_apply_apply] at hm

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC

variable {k : Type} [Field k] {n r : ℕ} {v : Fin n → ℤ}
  {G : Subgroup (M k n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)}

def parabolic (G : Subgroup (M k n)ˣ) (v : Fin n → ℤ) :
    Subgroup (M k n)ˣ where
  carrier := {x | x ∈ G ∧ High v 0 x.val}
  one_mem' := by
    refine ⟨G.one_mem,?_⟩
    intro i j h
    exact Matrix.one_apply_ne (fun e => by subst j; omega)
  mul_mem' := by
    intro x y hx hy
    exact ⟨G.mul_mem hx.1 hy.1,hx.2.mul hy.2⟩
  inv_mem' := by
    intro x hx
    refine ⟨G.inv_mem hx.1,?_⟩
    rw [Matrix.coe_units_inv]
    exact hx.2.inv x.isUnit

@[simp] lemma mem_parabolic {x : (M k n)ˣ} :
    x ∈ parabolic G v ↔ x ∈ G ∧ High v 0 x.val := Iff.rfl

lemma parabolic_reduce_mem [Infinite k] (hg : model G w D) (b : Lattice r)
    {x : M k n} (hx : x ∈ mats G) (ho : OpenCell (grade w b) x) :
    reduce (grade w b) x ∈ mats (parabolic G (grade w b)) := by
  let v := grade w b
  have h := group G
  have hq := reduce_high v x
  have hu := reduce_lower (w:=v) ho
  have ht := triangular_point h (hg.grade_co b) _ _ _ (rational_point hx)
    (h.group _ hx).1 hq hu rfl
  have hux := hg.isClosed _ hu.unit ht
  have hm := (h.group _ hux).2.2 _ (h.group _ hx).2.1
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hx)] at hm
  obtain ⟨q,hgq,he⟩ := hm
  exact ⟨q,mem_parabolic.mpr ⟨hgq,by rw [he];exact hq⟩,he⟩

lemma parabolic_reduce_surj {z : M k n} (hz : z ∈ mats (parabolic G v)) :
    ∃ x ∈ mats G, OpenCell v x ∧ reduce v x = z := by
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨hyg,hh⟩ := mem_parabolic.mp ((parabolic G v).inv_mem hy)
  have ho := minor_ne.mp (hh.minor_unit (y⁻¹).isUnit)
  refine ⟨(y⁻¹).val,mats_mem hyg,ho,?_⟩
  have hh' := (reduce_high v (y⁻¹).val).mul hh
  have hu : reduce v (y⁻¹).val * (y⁻¹).val = 1 := by
    apply Matrix.ext
    intro i j
    by_cases he : v j ≤ v i
    · exact reduce_lower ho i j he
    have hne : i ≠ j := fun e => he (by subst j; exact le_rfl)
    rw [hh' i j (by omega),Matrix.one_apply_ne hne]
  have he := congrArg (fun a : M k n => a*y.val) hu
  change reduce v (y⁻¹).val * y.inv * y.val = 1 * y.val at he
  rwa [Matrix.mul_assoc,y.inv_val,Matrix.mul_one,Matrix.one_mul] at he

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC

variable {k : Type} [Field k] {n : ℕ} {v : Fin n → ℤ}

def CellRat (v : Fin n → ℤ) (f : M k n → k) : Prop :=
  ∃ p q : WG.P k n, ∀ x : M k n, OpenCell v x →
    ev x q ≠ 0 ∧ ev x p = ev x q * f x

lemma CellRat.const (v : Fin n → ℤ) (a : k) :
    CellRat v (fun _ : M k n => a) :=
  ⟨MvPolynomial.C a,1,fun x _ => by simp [ev]⟩

lemma CellRat.add {f g : M k n → k} (hf : CellRat v f) (hg : CellRat v g) :
    CellRat v (fun x => f x + g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨s,t,hs⟩ := hg
  refine ⟨p*t+s*q,q*t,fun x hx => ?_⟩
  rw [map_mul,map_add,map_mul,map_mul,(hp x hx).2,(hs x hx).2]
  exact ⟨mul_ne_zero (hp x hx).1 (hs x hx).1,by ring⟩

lemma CellRat.mul {f g : M k n → k} (hf : CellRat v f) (hg : CellRat v g) :
    CellRat v (fun x => f x * g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨s,t,hs⟩ := hg
  refine ⟨p*s,q*t,fun x hx => ?_⟩
  rw [map_mul,map_mul,(hp x hx).2,(hs x hx).2]
  exact ⟨mul_ne_zero (hp x hx).1 (hs x hx).1,by ring⟩

lemma CellRat.entry (v : Fin n → ℤ) (i j : Fin n) :
    CellRat v (fun x : M k n => reduce v x i j) := by
  by_cases h : v j ≤ v i
  · let A := principal v i (genericMatrix k n)
    let a : Cut v i := ⟨i,le_rfl⟩
    let b : Cut v i := ⟨j,h⟩
    refine ⟨A.adjugate a b,A.det,fun x hx => ?_⟩
    have hA : (ev (k:=k) x).mapMatrix A = principal v i x := by
      apply Matrix.ext
      intro c d
      exact MvPolynomial.aeval_X (coords x) (c.val,d.val)
    have hu := hx i
    have ha : (principal v i x).adjugate =
        (principal v i x).det • (principal v i x)⁻¹ := by
      rw [Matrix.nonsing_inv_apply _ hu,smul_smul,mul_comm,hu.val_inv_mul,one_smul]
    rw [AlgHom.map_det,hA]
    refine ⟨hu.ne_zero,?_⟩
    change (ev (k:=k) x).mapMatrix A.adjugate a b = _
    rw [AlgHom.map_adjugate,hA,ha,Matrix.smul_apply,smul_eq_mul]
    simp only [reduce,Matrix.of_apply,dif_pos h,a,b]
  · simp only [reduce,Matrix.of_apply,dif_neg h]
    exact CellRat.const v 0

lemma CellRat.evaluate (v : Fin n → ℤ) (p : WG.P k n) :
    CellRat v (fun x : M k n => ev (reduce v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [WG.ev,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact CellRat.const v a
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul]
    exact hf.mul (by simp only [WG.ev,MvPolynomial.aeval_X];exact CellRat.entry _ i.1 i.2)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC

variable {k : Type} [Field k] {n r : ℕ} {v : Fin n → ℤ}
  {G : Subgroup (M k n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)}

lemma parabolic_zero {f p q : WG.P k n}
    (hf : ∀ x : M k n, OpenCell v x →
      ev x q ≠ 0 ∧ ev x p = ev x q * ev (reduce v x) f)
    (hp : zero (mats G) p) : zero (mats (parabolic G v)) f := by
  intro z hz
  obtain ⟨x,hx,ho,rfl⟩ := parabolic_reduce_surj hz
  have he := hp _ hx
  rw [← ev_self,(hf x ho).2] at he
  rw [← ev_self]
  exact (mul_eq_zero.mp he).resolve_left (hf x ho).1

lemma parabolic_irred [Infinite k] (hg : model G w D) (b : Lattice r) :
    irred (mats (parabolic G (grade w b))) := by
  let v := grade w b
  intro f g hz
  obtain ⟨p,q,hp⟩ := CellRat.evaluate v f
  obtain ⟨s,t,hs⟩ := CellRat.evaluate v g
  have hn : ¬zero (mats G) (cellPoly v 1) := by
    intro h
    have he := h _ (group G).one
    rw [← ev_self,minor_ev,minor_one] at he
    exact one_ne_zero he
  have hps : zero (mats G) (p*s) := by
    apply irr_cut hg.irreducible hn
    rintro x ⟨hx,ho⟩
    rw [minor_ev,minor_ne] at ho
    have he := hz _ (parabolic_reduce_mem hg b hx ho)
    rw [← ev_self,map_mul] at he
    rw [← ev_self,map_mul,(hp x ho).2,(hs x ho).2,mul_mul_mul_comm,he,mul_zero]
  exact (hg.irreducible _ _ hps).imp (parabolic_zero hp) (parabolic_zero hs)

lemma vanish_mats (H : Subgroup (M k n)ˣ) (p : MvPolynomial (Bi n) k) :
    vanish H p ↔ ∀ z ∈ mats H, MvPolynomial.eval (coord z z⁻¹) p = 0 := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    rw [Matrix.inv_eq_right_inv x.val_inv]
    exact h x hx
  · intro h x hx
    have he := h _ (mats_mem hx)
    rwa [Matrix.inv_eq_right_inv x.val_inv] at he

theorem parabolic_prime [IsAlgClosed k] (hg : model G w D) (b : Lattice r) :
    ∀ f g, vanish (parabolic G (grade w b)) (f*g) →
      vanish (parabolic G (grade w b)) f ∨ vanish (parabolic G (grade w b)) g := by
  intro f g hz
  rw [vanish_mats,vanish_mats]
  rw [vanish_mats] at hz
  apply irred_rational (parabolic_irred hg b) (fun _ hx => (group _).det hx)
    (rat_eval f) (rat_eval g)
  intro z hz'
  have he := hz z hz'
  rwa [map_mul] at he

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K : Type} [Field K] {n : ℕ} {Y : Subgroup (M K n)ˣ}
  {S : Set (MvPolynomial (Bi n) ℤ)}

def parabolicEquations (S : Set (MvPolynomial (Bi n) ℤ)) (v : Fin n → ℤ) :=
  S ∪ {f | ∃ i j, v i < v j ∧ f = MvPolynomial.X (true,i,j)}

lemma parabolic_good (hY : ∀ x, x ∈ Y ↔ ICv.good S x) (v : Fin n → ℤ)
    (x : (M K n)ˣ) :
    x ∈ parabolic Y v ↔ ICv.good (parabolicEquations S v) x := by
  have he (i j : Fin n) :
      ICv.ev x (MvPolynomial.X (true,i,j)) = x.val i j := by
    rw [ICv.ev,MvPolynomial.eval₂_X]
    rfl
  rw [mem_parabolic,hY]
  constructor
  · rintro ⟨hx,hh⟩ f (hf|⟨i,j,hi,rfl⟩)
    · exact hx f hf
    · rw [he,hh _ _ (sub_neg.mpr hi)]
  · intro hx
    refine ⟨fun f hf => hx _ (Or.inl hf),?_⟩
    intro i j hij
    rw [←he]
    exact hx _ (Or.inr ⟨i,j,sub_neg.mp hij,rfl⟩)

lemma parabolic_twist (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hv : ∀ i, v (σ i) = v i)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : K →+* K) (x : (M K n)ˣ) (hx : x ∈ parabolic Y v) :
    twistMap σ f x ∈ parabolic Y v := by
  obtain ⟨hy,hh⟩ := mem_parabolic.mp hx
  obtain ⟨y,hyg,he⟩ := hs _ ((hY _).mpr (ICv.go f ((hY _).mp hy)))
  have hm : twistMap σ f x = y := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [he,twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply] <;> rfl
  refine mem_parabolic.mpr ⟨hm.symm ▸ hyg,?_⟩
  intro i j h
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [hv,hv] at h
  rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hh _ _ h,map_zero]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY

variable {K B : Type} [Field K] [Field B] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
  {G : Subgroup (M B n)ˣ}

lemma descend_stable (α : K →+* B)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j) :
    ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j := by
  intro x hx
  let y := twistMap σ (RingHom.id K) x
  have hv (i j : Fin n) : y.val (σ i) (σ j) = x.val i j := by
    unfold y
    rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply] <;> rfl
  obtain ⟨z,hz,he⟩ := hσ _ ((hg _).mpr (ICv.go α ((hY x).mp hx)))
  have hy : ICv.mp α y = z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [he]
    exact congrArg α (hv _ _)
  refine ⟨y,(hY y).mpr ((reflect_good α α.injective _).mp ?_),hv⟩
  rw [hy]
  exact (hg z).mp hz

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} (L : PlaceData K E n) {t : L.Fˣ}

theorem shape_unique (hd : L.Diagonals w) (hg : model G w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O) (hc : L.Cover w h t) :
    ∀ x : L.H, ∃! e, ∃ b : L.H, TopShape w h t.val.val b e ∧ ∃ k ∈ L.C, x = b*k := by
  have ch := L.chart hd hg ht ht' hc
  obtain ⟨C⟩ := ch.coordinates
  have read {x b : L.H} {e : Lattice r} (hb : TopShape w h t.val.val b e)
      {k : L.H} (hk : k ∈ L.C) (he : x = b*k) :
      (C.idx (cls L.C x)).val = e := by
    let i : Index w L.σ := ⟨e,L.stable_shape ht ht' hb⟩
    have hu := (shape_iff (h:=h) (x:=b) (L.torEl_val hd t i)).mp hb
    have hi := (ch.read C (i:=i) hu).1
    rw [mul_inv_cancel_left] at hi
    have hx : cls L.C b = cls L.C x := QuotientGroup.eq.mpr (by
      rw [he,inv_mul_cancel_left]
      exact hk)
    rw [←hx,hi] <;> rfl
  intro x
  obtain ⟨b,e,hb,k,hk,he⟩ := hc x
  refine ⟨e,⟨b,hb,k,hk,he⟩,?_⟩
  rintro a ⟨y,hy,u,hu,eu⟩
  exact (read hy hu eu).symm.trans (read hb hk he)

theorem norm_unique (hd : L.Diagonals w) (hg : model G w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O) (hc : L.Cover w h t) :
    ∀ v : Lattice r → ℂ, ∃! φ : L.H → ℂ, L.normSection w h t φ v := by
  have hs := shape_unique L hd hg ht ht' hc
  choose e he using fun x => (hs x).exists
  intro v
  refine ⟨fun x => v (e x),?_,?_⟩
  · intro b a hb k hk
    exact congrArg v ((hs (b*k)).unique (he _) ⟨b,hb,k,hk,rfl⟩)
  · intro φ hφ
    funext x
    obtain ⟨b,hb,k,hk,hx⟩ := he x
    exact (congrArg φ hx).trans (hφ _ _ hb _ hk)

end SatakeData.Cartan
end
