import Conjectures.Liuxiv.FunctionFieldAdeleRing
import Mathlib.FieldTheory.Galois.Basic

/-!
# Functorial action on all places and on the adele ring

Liu, 2612.0205v1, p. 145, proof of Theorem 6.11. In the self-dual matrix
calculation both the involution and a trace-one element have to be rational.

For an automorphism fixing the constant field, the source of an output
coordinate is the inverse image of its valuation ring. The local map extends
to the completion, preserving its integers in both directions. Uniqueness at
each single place proves the composition law for the restricted product.
In particular no density of the global diagonal in the adeles is required.

For a separable quadratic extension the nonidentity automorphism acts by
a continuous involution. We identify the fixed principal adeles and produce
a principal trace-one element without a restriction on the characteristic.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdeleAction

section Local
open UniformSpace

/-- Preservation of the two valuation rings identifies the order on values and so
also the neighbourhood bases of zero. -/
theorem continuous_of_mem_valuationRing {A B Γ Δ : Type*} [Field A] [Field B]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    [u : Valued A Γ] [t : Valued B Δ] (e : A ≃+* B)
    (he : ∀ x, u.v x ≤ 1 ↔ t.v (e x) ≤ 1) : Continuous e := by
  have hv : u.v.IsEquiv (t.v.comap e.toRingHom) :=
    Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => he x)
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨b, hb⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (t.v : B →*₀ Δ) γ.val
  change t.v.restrict b = γ.val at hb
  obtain ⟨a, rfl⟩ := e.surjective b
  have ha : u.v.restrict a ≠ 0 := by
    intro h
    rw [u.v.restrict.zero_iff] at h
    rw [h, map_zero, map_zero] at hb
    exact γ.ne_zero hb.symm
  refine ⟨Units.mk0 _ ha, trivial, ?_⟩
  intro x hx
  change u.v.restrict x < u.v.restrict a at hx
  change t.v.restrict (e x) < γ.val
  rw [← hb, t.v.restrict_lt_iff]
  exact hv.lt_iff_lt.mp (u.v.restrict_lt_iff.mp hx)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (σ : F ≃ₐ[k] F) (v w : GlobalFunctionFieldPlace k F)
variable (h : ∀ x : F, x ∈ v.valSubring ↔ σ x ∈ w.valSubring)

/-- The field isomorphism retyped using the valuations at the matched places. -/
def valuedMap : WithVal v.valSubring.valuation ≃+* WithVal w.valSubring.valuation :=
  WithVal.congr _ _ σ.toRingEquiv

include h in
theorem valuedMap_mem (x : WithVal v.valSubring.valuation) :
    Valued.v x ≤ 1 ↔ Valued.v (valuedMap σ v w x) ≤ 1 := by
  change v.valSubring.valuation x.ofVal ≤ 1 ↔ w.valSubring.valuation (σ x.ofVal) ≤ 1
  rw [v.valSubring.valuation_le_one_iff, w.valSubring.valuation_le_one_iff]
  exact h x.ofVal

/-- Extension of the transported isomorphism to completed fields. -/
def localMap : v.localField ≃+* w.localField :=
  Completion.mapRingEquiv (valuedMap σ v w)
    (continuous_of_mem_valuationRing _ (valuedMap_mem σ v w h))
    (continuous_of_mem_valuationRing _ (fun x => by
      simpa using (valuedMap_mem σ v w h ((valuedMap σ v w).symm x)).symm))

theorem localMap_toLocal (x : F) :
    localMap σ v w h (v.toLocal x) = w.toLocal (σ x) :=
  Completion.mapRingHom_coe (f := (valuedMap σ v w).toRingHom)
    (continuous_of_mem_valuationRing _ (valuedMap_mem σ v w h))
    (WithVal.toVal v.valSubring.valuation x)

theorem localMap_continuous : Continuous (localMap σ v w h) :=
  Completion.continuous_map (f := valuedMap σ v w)

theorem localMap_continuous_symm : Continuous (localMap σ v w h).symm :=
  Completion.continuous_map (f := (valuedMap σ v w).symm)

theorem localMap_integral (x : v.localField) :
    localMap σ v w h x ∈ w.localIntegers ↔ x ∈ v.localIntegers := by
  refine v.algebraMap_denseRange.induction_on x ?_ (fun a => ?_)
  · have hl : IsClopen ((localMap σ v w h) ⁻¹' (w.localIntegers : Set w.localField)) :=
      (Valued.isClopen_valuationSubring _).preimage (localMap_continuous σ v w h)
    have hr : IsClopen (v.localIntegers : Set v.localField) :=
      Valued.isClopen_valuationSubring _
    simp only [iff_iff_implies_and_implies, imp_iff_not_or]
    exact (hl.compl.1.union hr.1).inter (hr.compl.1.union hl.1)
  · rw [← v.toLocal_apply, localMap_toLocal, w.toLocal_apply, v.toLocal_apply,
      w.mem_localIntegers_iff, v.mem_localIntegers_iff]
    exact (h a).symm

end Local

open Filter Topology
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (σ τ : F ≃ₐ[k] F) (v : GlobalFunctionFieldPlace k F)

theorem ext_place {a b : GlobalFunctionFieldPlace k F} (h : a.valSubring = b.valSubring) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

def source : GlobalFunctionFieldPlace k F where
  valSubring := v.valSubring.comap σ.toRingEquiv.toRingHom
  ne_top := by
    intro he
    apply v.ne_top
    refine top_unique fun x _ => ?_
    obtain ⟨y,rfl⟩ := σ.surjective x
    change y ∈ v.valSubring.comap σ.toRingEquiv.toRingHom
    rw [he]
    trivial
  isTrivialOn := by
    let A := v.valSubring.comap σ.toRingEquiv.toRingHom
    have hm (c : k) : A.valuation (algebraMap k F c) ≤ 1 := by
      apply (A.valuation_le_one_iff _).mpr
      change σ (algebraMap k F c) ∈ v.valSubring
      rw [σ.commutes]
      exact v.valSubring.algebraMap_mem_of_isTrivialOn c
    constructor
    intro c hc
    have hi := hm c⁻¹
    rw [map_inv₀, map_inv₀] at hi
    exact le_antisymm (hm c)
      ((inv_le_one₀ (show 0 < A.valuation (algebraMap k F c) from
        A.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap k F).injective).mpr hc))).mp hi)

theorem mem_source (x : F) : x ∈ (source σ v).valSubring ↔ σ x ∈ v.valSubring := Iff.rfl

theorem source_one : source (1 : F ≃ₐ[k] F) v = v :=
  ext_place (ValuationSubring.ext _ _ fun _ => Iff.rfl)

theorem source_mul : source (σ * τ) v = source τ (source σ v) :=
  ext_place (ValuationSubring.ext _ _ fun _ => Iff.rfl)

def reindex : Equiv.Perm (GlobalFunctionFieldPlace k F) where
  toFun := source σ
  invFun := source σ⁻¹
  left_inv v := by rw [← source_mul, mul_inv_cancel, source_one]
  right_inv v := by rw [← source_mul, inv_mul_cancel, source_one]

theorem tendsto_source : Tendsto (source σ) cofinite cofinite :=
  (reindex σ).injective.tendsto_cofinite

def lift : FunctionFieldAdeleRing k F →+* FunctionFieldAdeleRing k F :=
  RestrictedProduct.mapAlongRingHom
    (fun u : GlobalFunctionFieldPlace k F => u.localField)
    (fun u : GlobalFunctionFieldPlace k F => u.localField)
    (B₁ := fun u => u.localIntegers) (B₂ := fun u => u.localIntegers)
    (source σ) (tendsto_source σ)
    (fun u => (localMap σ (source σ u) u (mem_source σ u)).toRingHom)
    (.of_forall fun u x hx => (localMap_integral σ (source σ u) u (mem_source σ u) x).mpr hx)

theorem lift_apply (x : FunctionFieldAdeleRing k F) :
    lift σ x v = localMap σ (source σ v) v (mem_source σ v) (x (source σ v)) := rfl

theorem lift_continuous : Continuous (lift σ) :=
  RestrictedProduct.mapAlong_continuous
    (fun u : GlobalFunctionFieldPlace k F => u.localField)
    (fun u : GlobalFunctionFieldPlace k F => u.localField)
    (A₁ := fun u => u.localIntegers) (A₂ := fun u => u.localIntegers)
    (source σ) (tendsto_source σ)
    (fun u => localMap σ (source σ u) u (mem_source σ u))
    (.of_forall fun u x hx => (localMap_integral σ (source σ u) u (mem_source σ u) x).mpr hx)
    (fun u => localMap_continuous σ (source σ u) u (mem_source σ u))

theorem lift_integral (x : FunctionFieldAdeleRing k F) :
    lift σ x v ∈ v.localIntegers ↔ x (source σ v) ∈ (source σ v).localIntegers :=
  localMap_integral σ _ _ (mem_source σ v) _

theorem integral_iff (x : FunctionFieldAdeleRing k F) :
    lift σ x ∈ Set.range (integralAdelesHom k F) ↔ x ∈ Set.range (integralAdelesHom k F) := by
  rw [mem_range_integralAdelesHom,mem_range_integralAdelesHom]
  simp only [lift_integral]
  exact ((reindex σ).surjective.forall (p := fun w => x w ∈ w.localIntegers)).symm

def atPlace (u : GlobalFunctionFieldPlace k F)
    (f : FunctionFieldAdeleRing k F → FunctionFieldAdeleRing k F) : Prop :=
  ∃ T : u.localField → v.localField, Continuous T ∧
    (∀ a : F, T (u.toLocal a) = v.toLocal (σ a)) ∧ ∀ x, f x v = T (x u)

theorem lift_matches : atPlace σ v (source σ v) (lift σ) :=
  ⟨_,localMap_continuous σ _ _ (mem_source σ v),localMap_toLocal σ _ _ (mem_source σ v),
    lift_apply σ v⟩

theorem lift_unique (f : FunctionFieldAdeleRing k F → FunctionFieldAdeleRing k F)
    (h : ∀ u, atPlace σ u (source σ u) f) : f = lift σ := by
  funext x
  apply RestrictedProduct.ext
  intro u
  obtain ⟨T,ht,ht',he⟩ := h u
  obtain ⟨R,hr,hr',hrx⟩ := lift_matches σ u
  have htr : T = R := (source σ u).algebraMap_denseRange.equalizer ht hr
    (funext fun a => (ht' a).trans (hr' a).symm)
  rw [he,hrx,htr]

theorem lift_one (x : FunctionFieldAdeleRing k F) :
    lift (1 : F ≃ₐ[k] F) x = x := by
  have he : id = ⇑(lift (1 : F ≃ₐ[k] F)) := by
    apply lift_unique
    intro u
    rw [source_one]
    exact ⟨id,continuous_id,fun _ => rfl,fun _ => rfl⟩
  exact congrFun he.symm x

theorem lift_mul (x : FunctionFieldAdeleRing k F) :
    lift (σ * τ) x = lift σ (lift τ x) := by
  have he : lift σ ∘ lift τ = ⇑(lift (σ * τ)) := by
    apply lift_unique
    intro u
    rw [source_mul]
    obtain ⟨T,ht,hT,he⟩ := lift_matches σ u
    obtain ⟨R,hr,hR,hd⟩ := lift_matches τ (source σ u)
    exact ⟨T ∘ R,ht.comp hr,fun a => by rw [Function.comp_apply,hR,hT]; rfl,
      fun y => by rw [Function.comp_apply,he,hd]; rfl⟩
  exact congrFun he.symm x

def action : FunctionFieldAdeleRing k F ≃+* FunctionFieldAdeleRing k F where
  toFun := lift σ
  invFun := lift σ⁻¹
  left_inv x := by rw [← lift_mul, inv_mul_cancel, lift_one]
  right_inv x := by rw [← lift_mul, mul_inv_cancel, lift_one]
  map_add' := map_add _
  map_mul' := map_mul _

theorem action_apply (x : FunctionFieldAdeleRing k F) :
    action σ x v = localMap σ (source σ v) v (mem_source σ v) (x (source σ v)) := rfl

theorem action_symm : (action σ).symm = action σ⁻¹ := by
  ext
  rfl

theorem action_continuous : Continuous (action σ) := lift_continuous σ

theorem action_continuous_symm : Continuous (action σ).symm := lift_continuous σ⁻¹

def representation : (F ≃ₐ[k] F) →* (FunctionFieldAdeleRing k F ≃+* FunctionFieldAdeleRing k F) where
  toFun := action
  map_one' := RingEquiv.ext lift_one
  map_mul' a b := RingEquiv.ext (lift_mul a b)

theorem involutive (hs : Function.Involutive σ) : Function.Involutive (action σ) := by
  intro x
  have h2 : σ * σ = 1 := AlgEquiv.ext hs
  exact (lift_mul σ σ x).symm.trans (h2 ▸ lift_one x)

variable [Algebra (RatFunc k) F] (H : IsGlobalFunctionField k F)

theorem principal_action (x : F) :
    action σ (diagonalEmbedding H x) = diagonalEmbedding H (σ x) := by
  apply RestrictedProduct.ext
  intro w
  exact localMap_toLocal σ _ _ (mem_source σ w) x

theorem principal_stable (x : FunctionFieldAdeleRing k F)
    (hx : x ∈ (diagonalEmbedding H).range) : action σ x ∈ (diagonalEmbedding H).range := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨_,(principal_action σ H a).symm⟩

theorem principal_iff (x : FunctionFieldAdeleRing k F) :
    action σ x ∈ (diagonalEmbedding H).range ↔ x ∈ (diagonalEmbedding H).range := by
  refine ⟨fun h => ?_,principal_stable σ H x⟩
  have h' := principal_stable σ⁻¹ H _ h
  rwa [← action_symm, RingEquiv.symm_apply_apply] at h'

include H in
theorem faithful : Function.Injective (representation (k := k) (F := F)) := by
  intro a b he
  apply AlgEquiv.ext
  intro x
  apply diagonalEmbedding_injective H
  rw [← principal_action,← principal_action]
  exact DFunLike.congr_fun he _

def idelic : (FunctionFieldAdeleRing k F)ˣ ≃* (FunctionFieldAdeleRing k F)ˣ :=
  Units.mapEquiv (action σ).toMulEquiv

theorem idelic_principal (x : Fˣ) :
    idelic σ (diagonalUnitsEmbedding H x) =
      diagonalUnitsEmbedding H (Units.mapEquiv σ.toRingEquiv.toMulEquiv x) :=
  Units.ext (principal_action σ H x.val)

omit [Algebra (RatFunc k) F] in
theorem idelic_continuous : Continuous (idelic σ) := by
  apply Units.continuous_iff.mpr
  exact ⟨(action_continuous σ).comp Units.continuous_val,
    (action_continuous σ).comp Units.continuous_coe_inv⟩

abbrev scalarAlgebra : Algebra k (FunctionFieldAdeleRing k F) :=
  ((diagonalEmbedding H).comp (algebraMap k F)).toAlgebra

def scalarAction :
    letI := scalarAlgebra H
    FunctionFieldAdeleRing k F ≃ₐ[k] FunctionFieldAdeleRing k F :=
  letI := scalarAlgebra H
  { __ := action σ
    commutes' x := by
      change action σ (diagonalEmbedding H (algebraMap k F x)) = diagonalEmbedding H (algebraMap k F x)
      rw [principal_action, σ.commutes] }

omit [Algebra (RatFunc k) F] in
theorem trace_one (hs : Function.Involutive σ) (hne : σ ≠ 1) :
    ∃ t : F, t + σ t = 1 := by
  have hy : ∃ y : F, y + σ y ≠ 0 := by
    by_contra! h
    have hu : (1 : F) + 1 = 0 := by simpa using h 1
    apply hne
    apply AlgEquiv.ext
    intro y
    change σ y = y
    apply add_left_cancel (a := y)
    rw [h]
    calc
      (0 : F) = (1 + 1) * y := by rw [hu, zero_mul]
      _ = y + y := by rw [add_mul, one_mul]
  obtain ⟨y,hy⟩ := hy
  refine ⟨y / (y + σ y), ?_⟩
  rw [map_div₀,map_add,hs y,add_comm (σ y) y,← add_div,div_self hy]

theorem trace_one_adelic (hs : Function.Involutive σ) (hne : σ ≠ 1) :
    ∃ t ∈ (diagonalEmbedding H).range, t + action σ t = 1 := by
  obtain ⟨t,ht⟩ := trace_one σ hs hne
  refine ⟨diagonalEmbedding H t,⟨t,rfl⟩,?_⟩
  rw [principal_action,← map_add,ht,map_one]

theorem scalar_involutive (hs : Function.Involutive σ) :
    letI := scalarAlgebra H
    Function.Involutive (scalarAction σ H) :=
  involutive σ hs

theorem scalar_continuous :
    letI := scalarAlgebra H
    Continuous (scalarAction σ H) :=
  action_continuous σ

section Quadratic
variable (E : Type*) [Field E] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra.IsSeparable E F]

theorem card_aut : Fintype.card (F ≃ₐ[E] F) = 2 := by
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    Algebra.IsQuadraticExtension.finrank_eq_two]

theorem other_exists : ∃ a : F ≃ₐ[E] F, a ≠ 1 :=
  Fintype.exists_ne_of_one_lt_card (by rw [card_aut]; decide) 1

def conjugation : F ≃ₐ[E] F := (other_exists (F := F) E).choose

theorem conjugation_ne : conjugation (F := F) E ≠ 1 :=
  (other_exists (F := F) E).choose_spec

theorem aut_cases (a : F ≃ₐ[E] F) : a = 1 ∨ a = conjugation E := by
  classical
  by_contra! ha
  have h := Finset.card_le_univ ({a,conjugation E,1} : Finset (F ≃ₐ[E] F))
  rw [card_aut] at h
  simp [ha.1,ha.2,conjugation_ne] at h

theorem conjugation_involutive : Function.Involutive (conjugation (F := F) E) := by
  have h := pow_card_eq_one (x := conjugation (F := F) E)
  rw [card_aut, sq] at h
  exact fun x => DFunLike.congr_fun h x

theorem conjugation_fixed (x : F) :
    conjugation E x = x ↔ x ∈ Set.range (algebraMap E F) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun h a => ?_,fun h => h _⟩
  rcases aut_cases E a with rfl | rfl
  · rfl
  · exact h

variable [Algebra k E] [IsScalarTower k E F]

def bar : F ≃ₐ[k] F := (conjugation (F := F) E).restrictScalars k

omit [Algebra (RatFunc k) F] in
theorem bar_ne : bar (k := k) (F := F) E ≠ 1 :=
  fun h => conjugation_ne E (F := F) (AlgEquiv.restrictScalars_injective k h)

omit [Algebra (RatFunc k) F] in
theorem bar_involutive : Function.Involutive (bar (k := k) (F := F) E) :=
  conjugation_involutive E

omit [Algebra (RatFunc k) F] in
theorem adelic_involutive :
    Function.Involutive (action (bar (k := k) (F := F) E)) :=
  involutive _ (bar_involutive E)

theorem quadratic_trace_one :
    ∃ t ∈ (diagonalEmbedding H).range, t + action (bar E) t = 1 :=
  trace_one_adelic _ H (bar_involutive E) (bar_ne E)

theorem principal_fixed (x : F) :
    action (bar E) (diagonalEmbedding H x) = diagonalEmbedding H x ↔
      x ∈ Set.range (algebraMap E F) := by
  rw [principal_action,(diagonalEmbedding_injective H).eq_iff]
  exact conjugation_fixed E x

/-- Scalars from the lower field of the quadratic extension act diagonally. -/
abbrev baseAlgebra : Algebra E (FunctionFieldAdeleRing k F) :=
  ((diagonalEmbedding H).comp (algebraMap E F)).toAlgebra

def quadraticAction :
    letI := baseAlgebra H E
    FunctionFieldAdeleRing k F ≃ₐ[E] FunctionFieldAdeleRing k F :=
  letI := baseAlgebra H E
  { __ := action (bar E)
    commutes' x := (principal_fixed H E _).mpr ⟨x,rfl⟩ }

theorem quadratic_action_data :
    letI := baseAlgebra H E
    let b := quadraticAction H E
    b ≠ 1 ∧ Function.Involutive b ∧ Continuous b ∧
      (∀ x, b x ∈ (diagonalEmbedding H).range ↔ x ∈ (diagonalEmbedding H).range) ∧
      ∃ t ∈ (diagonalEmbedding H).range, t + b t = 1 := by
  refine ⟨fun h => ?_,adelic_involutive E,action_continuous (bar E),principal_iff (bar E) H,
    quadratic_trace_one H E⟩
  apply bar_ne (k := k) (F := F) E
  apply faithful H
  rw [map_one]
  exact RingEquiv.ext fun x => DFunLike.congr_fun h x

end Quadratic

end Liuxiv.FunctionFieldAdeleAction
