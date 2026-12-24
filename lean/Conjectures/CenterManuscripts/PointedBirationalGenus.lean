import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.Cover
import Conjectures.CenterManuscripts.FieldParamNormalize

import Conjectures.CenterManuscripts.FieldPoleCubicGenerators
import Conjectures.CenterManuscripts.FieldPolePrincipalParts

/- The generic point gives an embedding into the elliptic function field.
We descend linear relations in the space of principal parts by tracing
only a finite intermediate field of coefficients and corrections. -/
namespace CurveDescent
noncomputable section
open MvPolynomial IntermediateField Conjectures.CenterManuscripts.PlaneHighAux PoleFiltration
variable {K F M L : Type} [Field K] [Field F] [Field M] [Field L] [Algebra K F]

abbrev A (K : Type) [Field K] := MvPolynomial (Fin 2) K
variable {P : A K} {x : Fin 2 → F}

lemma irreducible_of_abs [Algebra K L] (h : Irreducible (MvPolynomial.map (algebraMap K L) P)) :
    Irreducible P := by
  let f := algebraMap K L
  have : IsLocalHom (MvPolynomial.map (σ := Fin 2) f) := by
    constructor
    intro q hu
    simp only [MvPolynomial.isUnit_iff,coeff_map,isNilpotent_iff_eq_zero,isUnit_iff_ne_zero,
      map_eq_zero_iff _ f.injective,ne_eq] at hu ⊢
    exact hu
  exact Irreducible.of_map (f := MvPolynomial.map f) h

lemma kernel (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) :
    RingHom.ker (aeval x : A K →ₐ[K] F) = Ideal.span {P} := by
  let I := RingHom.ker (aeval x : A K →ₐ[K] F)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal I hi.ne_top
  refine PointedGenerator.curve_ideal hp hi (RingHom.mem_ker.mpr hx) hm.isPrime
    (lt_of_le_of_ne hle ?_)
  intro he
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure K) hm
  have ha (l : Fin 2) : IsAlgebraic K (x l) := by
    obtain ⟨q,hq,eq⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) (v l))
    have h : Polynomial.aeval (X l) q ∈ I := by
      unfold I
      rw [he,hv,mem_vanishingIdeal_singleton_iff, ← Polynomial.aeval_algHom_apply,aeval_X]
      exact eq
    have hh := RingHom.mem_ker.mp h
    rw [← Polynomial.aeval_algHom_apply,aeval_X] at hh
    exact ⟨q,hq,hh⟩
  exact hn ⟨ha 0,ha 1⟩



lemma embedding [Algebra K M] {y : Fin 2 → M}
    (hk : RingHom.ker (aeval x : A K →ₐ[K] F) = RingHom.ker (aeval y : A K →ₐ[K] M))
    (hg : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Nonempty (F →ₐ[K] M) := by
  let f := (aeval x : A K →ₐ[K] F)
  let g := (aeval y : A K →ₐ[K] M)
  have : IsFractionRing f.range F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p,q,h⟩ := (mem_adjoin_range_iff K x z).mp (by rw [hg]; trivial)
    exact ⟨f.rangeRestrict p,f.rangeRestrict q,h⟩
  have eq : RingHom.ker f.rangeRestrict = RingHom.ker g.rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict,AlgHom.ker_rangeRestrict]
    exact hk
  have he : Nonempty (f.range ≃ₐ[K] g.range) := by
    let a := Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective
    let b := Ideal.quotientKerAlgEquivOfSurjective g.rangeRestrict_surjective
    suffices hh : Nonempty ((A K ⧸ RingHom.ker f.rangeRestrict) ≃ₐ[K] g.range) from
      ⟨a.symm.trans hh.some⟩
    rw [eq]
    exact ⟨b⟩
  obtain ⟨e⟩ := he
  exact ⟨IsFractionRing.liftAlgHom (g := g.range.val.comp e.toAlgHom)
    (Subtype.val_injective.comp e.injective)⟩

section Descent
variable [Algebra K M] [Algebra F M] [IsScalarTower K F M] [CharZero K]

/-- For arbitrary integral charts, independence descends against
an algebraic scalar even when the ambient extension is not finite. -/
lemma trace_relation (R S : Type) [CommRing R] [CommRing S] [Algebra R F] [Algebra S F]
    [Algebra R M] [Algebra S M] [IsScalarTower R F M] [IsScalarTower S F M]
    (v : Place K F) (φ : v.1 →ₐ[K] K) {z w : F}
    (hi : independentClasses R S K z w) {k : M} (hk : IsIntegral K k)
    (h : decomposes R S (algebraMap F M z + k * algebraMap F M w)) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  let T : Set M := {a,b,k}
  let N := IntermediateField.adjoin F T
  have hT : ∀ x ∈ T, IsIntegral F x := by
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl)
    · exact ha.tower_top
    · exact hb.tower_top
    · exact hk.tower_top
  have : FiniteDimensional F N := finiteDimensional_adjoin hT
  let a' : N := ⟨a,subset_adjoin F T (by simp [T])⟩
  let b' : N := ⟨b,subset_adjoin F T (by simp [T])⟩
  let k' : N := ⟨k,subset_adjoin F T (by simp [T])⟩
  have : IsScalarTower R N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply R F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply R F M]
  have : IsScalarTower S N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply S F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply S F M]
  have : IsScalarTower K N M := IsScalarTower.of_algebraMap_eq fun x =>
    by rw [IsScalarTower.algebraMap_apply K F N x,← IsScalarTower.algebraMap_apply F N M,
      ← IsScalarTower.algebraMap_apply K F M]
  have ha' : IsIntegral R a' := IsIntegral.tower_bot (algebraMap N M).injective ha
  have hb' : IsIntegral S b' := IsIntegral.tower_bot (algebraMap N M).injective hb
  have hk' : IsIntegral K k' := IsIntegral.tower_bot (algebraMap N M).injective hk
  have e : algebraMap F N z + w • k' = a' + b' := by
    rw [Algebra.smul_def,mul_comm]
    exact Subtype.ext he
  have hd := decomposes_trace R S (F := F)
    (show decomposes R S (algebraMap F N z + w • k') from ⟨a',b',ha',hb',e⟩)
  have hc := (Algebra.isIntegral_trace (L := F) hk').isAlgebraic
  obtain ⟨c,hc⟩ := constants v φ (fun u _ => regularConst u hc) (regularConst v hc)
  rw [map_add,Algebra.trace_algebraMap,map_smul,hc,smul_eq_mul,mul_comm w,
      ← Algebra.smul_def,← Nat.cast_smul_eq_nsmul K] at hd
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (hi _ _ hd).1
end Descent

section Constants
variable [Algebra K M] [Algebra K L] [Algebra L M] [IsScalarTower K L M]
    [Algebra.IsAlgebraic K L]

lemma base_change (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] (u z : M) :
    regular K u z ↔ regular L u z := by
  constructor
  · intro h V hL
    apply h V
    intro c
    rw [IsScalarTower.algebraMap_apply K L M]
    exact hL _
  intro h V hK
  apply h V
  intro c
  exact (zeroChart _).mpr (IsAlgebraic.restrictScalars K (isAlgebraic_algebraMap c))
    V hK V.zero_mem

variable [CharZero K] [Algebra F M] [IsScalarTower K F M]
lemma independent_lift (L : Type) [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] (v : Place K F) (φ : v.1 →ₐ[K] K)
    {t z w : F} (hi : independentClasses (chart K t) (chart K t⁻¹) K z w) :
    independentClasses (chart L (algebraMap F M t)) (chart L (algebraMap F M t)⁻¹)
      L (algebraMap F M z) (algebraMap F M w) := by
  let j := algebraMap F M
  let : Algebra (chart K t) M := (j.comp (algebraMap (chart K t) F)).toAlgebra
  let : Algebra (chart K t⁻¹) M := (j.comp (algebraMap (chart K t⁻¹) F)).toAlgebra
  have : IsScalarTower (chart K t) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (chart K t⁻¹) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have oneWay (z w : F) (hi : independentClasses (chart K t) (chart K t⁻¹) K z w)
      (c d : L) (h : correctable L (j t) (c • j z + d • j w)) : c = 0 := by
    by_contra hc
    have e := correctable_smul h c⁻¹
    rw [smul_add,inv_smul_smul₀ hc,smul_smul,Algebra.smul_def] at e
    obtain ⟨b,hb,ha⟩ := e
    have hk : IsIntegral K (algebraMap L M (c⁻¹*d)) :=
      (IsAlgebraic.restrictScalars K (isAlgebraic_algebraMap _)).isIntegral
    apply trace_relation _ _ v φ hi hk
    rw [← map_inv₀] at hb
    exact ⟨_,b,pull_integral t ((regular_iff K _ _).mp ((base_change K L _ _).mpr ha)),
      pull_integral t⁻¹ ((regular_iff K _ _).mp ((base_change K L _ _).mpr hb)),
      (sub_add_cancel _ b).symm⟩
  intro c d h
  have hd := (correctable_iff L (j t) _).mpr h
  refine ⟨oneWay _ _ hi c d hd,oneWay w z ?_ d c (by rwa [add_comm])⟩
  intro r s hrs
  rw [add_comm] at hrs
  exact (hi _ _ hrs).symm
end Constants

lemma elliptic [CharZero K]
    (v : Place K F) (φ : v.1 →ₐ[K] K) (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] (e : F →ₐ[K] M)
    (bound : ∀ {u a b : M}, u ≠ 0 → overlap L u a → overlap L u b →
      ¬ independentClasses (chart L u) (chart L u⁻¹) L a b) :
    ¬ obstructionCert K F := by
  let : Algebra F M := e.toRingHom.toAlgebra
  have : IsScalarTower K F M :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  rintro ⟨t,z,w,ht,hz,hw,hi⟩
  have extend (a : F) (ha : overlap K t a) : overlap L (e t) (e a) := by
    obtain ⟨n,h,g⟩ := overlap_map e ha
    exact ⟨n,(base_change K L _ _).mp h,(base_change K L _ _).mp g⟩
  exact bound ((map_ne_zero_iff _ e.injective).mpr ht.ne_zero)
    (extend z hz) (extend w hw) (independent_lift (M := M) L v φ hi)

open CurveParts

lemma globally {t z : F} (hz : z ∈ reg K t) : regular K t z := by
  intro V hK ht
  let U : Subalgebra K F := { V.toSubring with algebraMap_mem' := hK }
  by_cases he : U = ⊤
  · change z ∈ U
    rw [he];trivial
  exact reg_iff.mp hz ⟨U,he,V.mem_or_inv_mem'⟩ ht

lemma to_overlap (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) : overlap K t z := by
  have hz' : Overlap K t⁻¹ z := fun v h h' => hz v (by rwa [inv_inv] at h') h
  obtain ⟨m,hm⟩ := clearPower poles ht hz
  obtain ⟨n,hn⟩ := clearPower poles (inv_ne_zero ht) hz'
  exact ⟨max m n,globally (hm _ (le_max_left ..)),
    by rw [← inv_pow];exact globally (hn _ (le_max_right ..))⟩

theorem genus_le_one (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hl : Approx K t) (hr : Approx K t⁻¹) (hg : Generates K t)
    (htr : Transcendental K t) (hn : ¬obstructionCert K F) :
    let A := Submodule.span K (parts K F)
    let B := Submodule.span K {f : Places K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
    Module.finrank K (A ⧸ B.comap A.subtype) ≤ 1 := by
  classical
  intro A B
  let N := B.comap A.subtype
  let put : F →ₗ[K] A :=
    { toFun := fun z => ⟨fun v => if t ∈ v.1 then 0 else z, by
        apply Submodule.subset_span
        apply (poles t).subset
        intro v h he
        exact h (by simp [he])⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else a+b) = (if t ∈ v.1 then 0 else a) + (if t ∈ v.1 then 0 else b)
        split <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else c • a) = c • (if t ∈ v.1 then 0 else a)
        split <;> simp }
  let π := N.mkQ.comp put
  have zero (a : A) (c : F) (h : ∀ v, a.val v - c ∈ v.1) : N.mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_comap.mpr
      (Submodule.subset_span (show a.val ∈ {f : Places K F → F | ∃ c : F, ∀ v, f v-c ∈ v.1} from ⟨c,h⟩)))
  have put_at (x : F) (v : Places K F) : (put x).val v = if t ∈ v.1 then 0 else x := rfl
  have kill_correctable (z : F) (h : correctable K t z) : π z = 0 := by
    obtain ⟨b,hb,ha⟩ := h
    apply zero _ (z-b)
    intro v
    rw [put_at]
    split
    · rw [zero_sub]
      exact v.1.neg_mem (ha (placeVal v) v.1.algebraMap_mem ‹_›)
    rw [sub_sub_cancel]
    exact hb (placeVal v) v.1.algebraMap_mem ((v.2.2 t).resolve_left ‹_›)
  have reach (y : A ⧸ N) : ∃ z, overlap K t z ∧ π z = y := by
    obtain ⟨a,rfl⟩ := N.mkQ_surjective y
    have ha : a.val ∈ parts K F := finiteSupport a.property
    obtain ⟨c,hc⟩ := interpolate hl _ ha
    obtain ⟨d,hd⟩ := interpolate hr _ ha
    have hov : Overlap K t (d-c) := by
      intro v h k
      simpa using v.1.sub_mem (hc v h) (hd v k)
    have eq : N.mkQ a = π (d-c) := by
      apply sub_eq_zero.mp
      change N.mkQ a - N.mkQ (put (d-c)) = 0
      rw [← map_sub]
      apply zero _ c
      intro v
      change a.val v - (put (d-c)).val v - c ∈ v.1
      rw [put_at]
      split
      · rw [sub_zero]; exact hc v ‹_›
      rw [show a.val v - (d-c) - c = a.val v - d by abel]
      exact hd v ((v.2.2 t).resolve_left ‹_›)
    exact ⟨_,to_overlap poles ht hov,eq.symm⟩
  have : FiniteDimensional K (A ⧸ N) := twoCharts poles ht hl hr hg
  apply finrank_le_one_iff.mpr
  by_cases h : ∀ y : A ⧸ N, y = 0
  · exact ⟨0,fun w => ⟨0,by rw [zero_smul,h w]⟩⟩
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz,rfl⟩ := reach y
  refine ⟨π z,fun y => ?_⟩
  obtain ⟨w,hw,rfl⟩ := reach y
  have hzw : ¬independentClasses (chart K t) (chart K t⁻¹) K z w :=
    fun h => hn ⟨t,z,w,htr,hz,hw,h⟩
  obtain ⟨c,hc⟩ := second_part (fun h => hy (kill_correctable _ h)) hzw
  have eq := kill_correctable _ hc
  rw [map_add,map_smul] at eq
  exact ⟨-c,by rw [neg_smul,neg_eq_iff_add_eq_zero];exact eq⟩

omit [Field F] in
lemma pair_set (a b : F) : Set.range ![a,b] = ({a,b} : Set F) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|h)
    · exact ⟨0,rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨1,rfl⟩


lemma transfer [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] [Algebra L M]
    (v : Place K F) (φ : v.1 →ₐ[K] K)
    {x y : F} (hx : aeval ![x,y] P = 0) (hn : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y))
    (hg : IntermediateField.adjoin K ({x,y} : Set F) = ⊤)
    (hp : Irreducible (MvPolynomial.map (algebraMap K L) P))
    {r s : M} (hd : aeval ![r,s] (MvPolynomial.map (algebraMap K L) P) = 0 ∧
      ¬ (IsAlgebraic L r ∧ IsAlgebraic L s))
    (bound : ∀ {u a b : M}, u ≠ 0 → overlap L u a → overlap L u b →
      ¬ independentClasses (chart L u) (chart L u⁻¹) L a b) :
    ¬ obstructionCert K F := by
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr : MvPolynomial.aeval ![r,s] P = 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap L]
    exact hd.1
  have hs : ¬ (IsAlgebraic K r ∧ IsAlgebraic K s) :=
    fun h => hd.2 ⟨h.1.extendScalars (algebraMap K L).injective,
      h.2.extendScalars (algebraMap K L).injective⟩
  have irr := irreducible_of_abs (L := L) (P := P) hp
  obtain ⟨e⟩ := embedding ((kernel irr hx hn).trans (kernel irr hr hs).symm)
    (by rw [pair_set];exact hg)
  exact elliptic v φ L e bound

end
end CurveDescent

open CurveDescent Conjectures.CenterManuscripts.PlaneHighAux in
theorem Conjectures.CenterManuscripts.PointedBirationalGenus : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let Gen := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (F : Type) [Field F] [Algebra K F] => ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ¬ Hi a p → ∀ (F : Type) [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], Gen a p F → (R K F).Nonempty → genus K F ≤ 1) := by
  intro A P pol valid val Z H Abs Sm Par Hi V R genus Gen K _ _ a l _ p hp hh F _ _ _ _ _ hg hv
  obtain ⟨x,y,hx,hn,hg⟩ := hg
  obtain ⟨v,⟨φ⟩⟩ := hv
  let L := AlgebraicClosure K
  change ¬ ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x,y] (MvPolynomial.map (algebraMap K L) (H a p)) = 0 →
    IsAlgebraic L x ∧ IsAlgebraic L y at hh
  simp only [not_forall] at hh
  obtain ⟨E,he,r,s,hd,hnm⟩ := hh
  have hno := transfer (P := H a p) (K := K) (L := L) (M := E.toAffine.FunctionField)
    (x := x) (y := y) (r := r) (s := s) v φ hx hn hg hp ⟨hd,hnm⟩
    (fun ht hz hw => elliptic_obstruction E.toAffine ht hz hw)
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have inv : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  obtain ⟨hl,hg⟩ := CurveParts.affine (F := F) X gen
  have hr := (CurveParts.affine (F := F) X⁻¹ inv).1
  rw [map_inv₀] at hr
  refine genus_le_one (Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero) hl hr hg ?_ hno
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr
    RatFunc.transcendental_X
