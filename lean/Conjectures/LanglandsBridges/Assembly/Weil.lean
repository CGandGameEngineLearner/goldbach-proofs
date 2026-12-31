import Mathlib
noncomputable section
namespace DanusWeil
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
abbrev G (K : Type) [Field K] := Field.absoluteGaloisGroup K
def phi : G k := (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))⁻¹
def emb : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
def res : G F →ₜ* G k :=
  letI := (emb k F).toAlgebra
  Field.absoluteGaloisGroup.mapOfAlgebra k F
def W : Subgroup (G F × Multiplicative ℤ) where
  carrier := {x | res k F x.1 = phi k ^ x.2.toAdd}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change res k F x.1 = _ at hx
    change res k F y.1 = _ at hy
    change res k F (x.1 * y.1) = phi k ^ (x.2 * y.2).toAdd
    rw [map_mul,hx,hy,← zpow_add]; rfl
  inv_mem' := by
    intro x hx
    change res k F x.1 = _ at hx
    change res k F x.1⁻¹ = phi k ^ x.2⁻¹.toAdd
    rw [map_inv,hx,← zpow_neg]; rfl
def deg : W k F →* Multiplicative ℤ :=
  (MonoidHom.snd _ _).comp (W k F).subtype
theorem open_geo : IsOpen ((deg k F).ker : Set (W k F)) := by
  exact isOpen_discrete ({1} : Set (Multiplicative ℤ)) |>.preimage
    (show Continuous (fun x : W k F => x.val.2) by fun_prop)
open Polynomial
theorem phi_injective : Function.Injective (fun n : ℤ => phi k ^ n) := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  rintro h
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  change (σ⁻¹)^n = 1 at he
  rw [inv_pow, inv_eq_one] at he
  have hp : (X : Polynomial (AlgebraicClosure k)) ^ (Fintype.card k ^ n) = X := by
    apply Polynomial.funext
    intro x
    simp only [eval_pow, eval_X]
    have a := congrArg (fun e : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k => e x) he
    change (⇑(σ ^ n)) x = x at a
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at a
    exact a
  have dd := congrArg natDegree hp
  rw [natDegree_X_pow,natDegree_X] at dd
  exact (one_lt_pow₀ (Fintype.one_lt_card : 1 < Fintype.card k) hn.ne').ne dd.symm

theorem forget_injective : Function.Injective (fun x : W k F => x.val.1) := by
  intro x y he
  apply Subtype.ext
  refine Prod.ext he ?_
  apply Multiplicative.toAdd.injective
  apply phi_injective k
  exact x.property.symm.trans ((congrArg (res k F) he).trans y.property)

open IntermediateField
theorem absCompact : CompactSpace (G F) := by
  let E := AlgebraicClosure F
  let P := perfectClosure F E
  have : IsGalois P E := by
    rw [isGalois_iff]
    constructor <;> infer_instance
  let f : (E ≃ₐ[P] E) →* (E ≃ₐ[F] E) := AlgEquiv.restrictScalarsHom F
  have hf : Function.Surjective f := by
    intro σ
    have hfix (x : P) : σ x.val = x.val := by
      obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp x.property
      have := expChar_of_injective_algebraMap (algebraMap F E).injective (ringExpChar F)
      apply iterateFrobenius_inj E (ringExpChar F) n
      simp only [iterateFrobenius_def, ← map_pow, ← hy, σ.commutes]
    exact ⟨{ σ.toRingEquiv with commutes' := hfix },rfl⟩
  have hc : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    refine ((galGroupBasis P E).nhds_one_hasBasis.tendsto_iff
      (galGroupBasis F E).nhds_one_hasBasis).mpr ?_
    rintro _ ⟨_, ⟨K, hK : FiniteDimensional F K, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨adjoin P (K : Set E), ?_, rfl⟩, rfl⟩, fun σ hσ x => ?_⟩
    · have : Algebra.EssFiniteType P (adjoin P (K : Set E)) := by
        have : Algebra.EssFiniteType F K := inferInstance
        rw [essFiniteType_iff] at this ⊢
        obtain ⟨s,rfl⟩ := this
        rw [adjoin_adjoin_right]
        exact ⟨s,rfl⟩
      exact Algebra.finite_of_essFiniteType_of_isAlgebraic
    · exact hσ ⟨x,subset_adjoin _ _ x.property⟩
  exact hf.compactSpace hc

theorem compact_geo : IsCompact ((deg k F).ker : Set (W k F)) := by
  have : CompactSpace (G F) := absCompact F
  have : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have eq : Subtype.val '' ((deg k F).ker : Set (W k F)) =
      {x : G F | res k F x = 1} ×ˢ ({1} : Set (Multiplicative ℤ)) := by
    apply Set.ext
    rintro ⟨x,n⟩
    constructor
    · rintro ⟨⟨⟨a,b⟩,ha⟩,hn,he⟩
      change (a,b) = (x,n) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      change b = 1 at hn
      subst b
      exact ⟨by simpa using (show res k F a = phi k ^ (0:ℤ) from ha),rfl⟩
    · rintro ⟨h,hn⟩
      change n = 1 at hn
      subst n
      exact ⟨⟨(x,1),by change res k F x = phi k ^ (0:ℤ); rw [zpow_zero]; exact h⟩,rfl,rfl⟩
  erw [eq]
  exact (isClosed_eq (res k F).continuous continuous_const).isCompact.prod isCompact_singleton
theorem restrict_surjective
    (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) :
    Function.Surjective (res k F) := by
  let E := AlgebraicClosure F
  let K := AlgebraicClosure k
  let P := perfectClosure F E
  have : IsGalois P E := by rw [isGalois_iff]; constructor <;> infer_instance
  have : IsGalois k K := by rw [isGalois_iff]; constructor <;> infer_instance
  have : CompactSpace (G F) := absCompact F
  let R : G F →* (K ≃ₐ[k] K) := (res k F).toMonoidHom
  have hc : Continuous R := (res k F).continuous
  let H : ClosedSubgroup (K ≃ₐ[k] K) := ⟨R.range,(isCompact_range hc).isClosed⟩
  have hf : fixedField H.toSubgroup = ⊥ := by
    apply bot_unique
    intro x hx
    have hfix (σ : E ≃ₐ[F] E) : σ (emb k F x) = emb k F x := by
      have h := (mem_fixedField_iff H.toSubgroup x).mp hx (R σ) ⟨σ,rfl⟩
      let _ := (emb k F).toAlgebra
      exact ((σ.restrictScalars k).restrictNormal_commutes K x).symm.trans (congrArg (emb k F) h)
    have hp : emb k F x ∈ P := by
      obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥P)
        (K := E) (emb k F x)).mpr fun σ => hfix (σ.restrictScalars F)
      exact (show (u : E) = emb k F x from hu) ▸ u.property
    obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp hp
    have halg : IsAlgebraic k y := by
      let j := IsScalarTower.toAlgHom k F E
      apply (isAlgebraic_algHom_iff j j.injective).mp
      change IsAlgebraic k (algebraMap F E y)
      rw [hy, ← map_pow]
      exact (isAlgebraic_algHom_iff (emb k F) (emb k F).injective).mpr
        (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨a,rfl⟩ := full y halg
    have he : algebraMap k K a = x ^ (ringExpChar F)^n := by
      apply (emb k F).injective
      rw [map_pow]
      exact ((emb k F).commutes a).trans ((IsScalarTower.algebraMap_apply k F E a).trans hy)
    have := expChar_of_injective_algebraMap (algebraMap k F).injective (ringExpChar k)
    have eq := ringExpChar.eq F (ringExpChar k)
    rw [eq] at he
    obtain ⟨b,hb⟩ := (Finite.surjective_of_injective (iterateFrobenius_inj k (ringExpChar k) n)) a
    apply IntermediateField.mem_bot.mpr
    refine ⟨b,?_⟩
    have := expChar_of_injective_algebraMap (algebraMap k K).injective (ringExpChar k)
    apply iterateFrobenius_inj K (ringExpChar k) n
    rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← he]
    exact congrArg (algebraMap k K) hb
  have hh := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hf,fixingSubgroup_bot] at hh
  exact MonoidHom.range_eq_top.mp (show R.range = ⊤ from hh.symm)


theorem weil_degree
    (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) :
    Function.Surjective (deg k F) ∧
    ∃ z : W k F, deg k F z = Multiplicative.ofAdd 1 ∧
      ∀ w : W k F, w * (z ^ (deg k F w).toAdd)⁻¹ ∈ (deg k F).ker := by
  have hs : Function.Surjective (deg k F) := by
    intro n
    obtain ⟨g,hg⟩ := restrict_surjective k F full (phi k ^ n.toAdd)
    exact ⟨⟨(g,n),hg⟩,rfl⟩
  obtain ⟨z,hz⟩ := hs (Multiplicative.ofAdd 1)
  refine ⟨hs,z,hz,fun w => ?_⟩
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hz]
  rw [← ofAdd_zsmul,smul_eq_mul,mul_one]
  exact mul_inv_cancel _
#print axioms forget_injective
#print axioms open_geo
#print axioms compact_geo
#print axioms weil_degree
end DanusWeil
