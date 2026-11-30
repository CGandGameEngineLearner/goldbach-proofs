import Lib.CM.ReflexField
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.ClassField.Global.CMSplittingCharacters
import Lib.GaloisRep.Main.AttachedRepresentations

/-! # Extending the polarizing character across a CM extension

The finite character prescribed on the maximal real subfield and the prescribed
infinity type have to agree on real principal ideles. An auxiliary open level
can then be chosen upstairs. On this level the ratio of a principal element
with its conjugate is an integral element of absolute value one at every
embedding. Excluding the finitely many nonidentity roots of unity forces the
principal element to be real, where the given compatibility applies.
-/

noncomputable section

open NumberField New Topology Filter

namespace ERH.DKRibet

open scoped Classical

section MaximalReal

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "F" => maximalRealSubfield E
private abbrev incl := Units.map (finAdeleIncl F E).toMonoidHom

omit [IsCMField E] in
private theorem incl_principal (x : Fˣ) :
    incl (principalIdele x) = principalIdele (x.map (maximalRealSubfield E).subtype) := by
  apply Units.ext
  simp [incl, principalIdele, Subfield.algebraMap_ofSubfield]

private theorem star_incl (b : (𝔸f F)ˣ) : star (incl b) = incl b := by
  apply Units.ext
  exact mem_range_finAdeleIncl_iff.mp ⟨b.val,rfl⟩ (IsCMField.complexConj E)

private theorem star_principal (x : Eˣ) : star (principalIdele x) = principalIdele (star x) :=
  Units.ext (star_algebraMap_finAdele x.val)

private theorem exists_rigid_level :
    ∃ W : OpenSubgroup (𝔸f E)ˣ, ∀ x : Eˣ, principalIdele (x / star x) ∈ W → star x = x := by
  classical
  let N := NumberField.Units.torsionOrder E
  have : NeZero N := ⟨NumberField.Units.torsionOrder_ne_zero E⟩
  let points := Set.range (fun z : rootsOfUnity N E ↦ principalIdele z.val)
  let bad := points \ {1}
  have hfin : bad.Finite := (Set.finite_range _).sdiff
  have h1 : (1 : (𝔸f E)ˣ) ∉ bad := fun h ↦ h.2 rfl
  obtain ⟨W,hW⟩ := NonarchimedeanGroup.is_nonarchimedean (G := (𝔸f E)ˣ)
    _ ((isOpen_idelesUnitOff ∅).inter hfin.isClosed.isOpen_compl |>.mem_nhds ⟨one_mem _,h1⟩)
  refine ⟨W,fun x hx ↦ ?_⟩
  let z := x / star x
  obtain ⟨hu,hnot⟩ := hW hx
  have hint : IsIntegral ℤ (z : E) := by
    apply algebraMap_mem_Ô.mp
    apply mem_Ô.mpr
    intro w
    exact (mem_idelesUnitOff.mp hu w (Set.notMem_empty w)).le
  let u : unitary E := ⟨z.val, by simp [z, Unitary.mem_iff_star_mul_self, div_eq_mul_inv, mul_assoc]⟩
  have hpow := pow_torsionOrder_eq_one u hint
  have hz : z = 1 := by
    by_contra h
    apply hnot
    refine ⟨⟨⟨z, show z ^ N = 1 from Units.ext hpow⟩, rfl⟩, ?_⟩
    intro he
    apply h
    apply Units.ext
    apply (algebraMap E (𝔸f E)).injective
    exact (congrArg Units.val (show principalIdele z = 1 from he)).trans (map_one _).symm
  exact (div_eq_one.mp hz).symm

/-- Extend a finite-idele character from the maximal real subfield to an
algebraic Hecke character with the specified infinity type on the CM field.
The equality on real principal ideles is both necessary and sufficient. -/
theorem hilbert_exists_cm_character_extension
    (χ : (𝔸f F)ˣ →* ℂˣ) (hχ : χ.ker.IsOpen) (m : (E →+* ℂ) → ℤ)
    (hreal : ∀ t : Fˣ, (χ (principalIdele t) : ℂ) = ∏ σ : E →+* ℂ, σ (t.val : E) ^ (-m σ)) :
    ∃ θ : AlgHeckeChar E, θ.infinityType = m ∧ ∀ b : (𝔸f F)ˣ, θ.character (Units.map (finAdeleIncl F E).toMonoidHom b) = χ b := by
  classical
  let A : Eˣ →* ℂˣ := ∏ σ : E →+* ℂ, (Units.map σ.toMonoidHom) ^ (-m σ)
  have ha (x : Eˣ) : (A x : ℂ) = ∏ σ : E →+* ℂ, σ x.val ^ (-m σ) := by
    simp [A, MonoidHom.finsetProd_apply]
  obtain ⟨W,hrigid⟩ := exists_rigid_level (E := E)
  have hind : IsInducing (incl (E := E)) :=
    (CMType.isInducing_adeleMap (algebraMap F E)).units_map
  have hker : (χ.ker : Set (𝔸f F)ˣ) ∈ comap incl (𝓝 1) := by
    rw [← map_one (incl (E := E)), ← hind.nhds_eq_comap]
    exact hχ.mem_nhds χ.ker.one_mem
  obtain ⟨U,hU,hle⟩ := mem_comap.mp hker
  have hdiv : Continuous (fun y : (𝔸f E)ˣ ↦ y / star y) := by fun_prop
  have hv : {y : (𝔸f E)ˣ | y / star y ∈ W} ∈ 𝓝 1 :=
    hdiv.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds (by simp))
  obtain ⟨V,hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ (inter_mem hU hv)
  let f := (principalIdele (K := E)).coprod (incl (E := E))
  obtain ⟨γ,hγker,hγ⟩ := exists_monoidHom_extend f (A.coprod χ) V.toSubgroup (by
    rintro ⟨x,b⟩ hx
    have h := hV hx
    have he : principalIdele (x / star x) ∈ W := by
      simpa only [Set.mem_ofPred_eq, f, MonoidHom.coprod_apply,star_mul,star_principal,star_incl,
        mul_comm (incl b) (principalIdele (star x)), mul_div_mul_right_eq_div, map_div] using h.2
    have hr := hrigid x he
    have ht : x.val ∈ F := (IsCMField.complexConj_eq_self_iff E x.val).mp (congrArg Units.val hr)
    let t : Fˣ := Units.mk0 ⟨x.val,ht⟩ (fun h ↦ x.ne_zero (congrArg Subtype.val h))
    have hxt : t.map (maximalRealSubfield E).subtype = x := Units.ext rfl
    have hin : incl (principalIdele t * b) ∈ U := by
      rw [map_mul,incl_principal,hxt]
      exact h.1
    have hχone : χ (principalIdele t * b) = 1 := hle hin
    have heq : A x = χ (principalIdele t) := Units.ext ((ha x).trans (hreal t).symm)
    exact (congrArg (· * χ b) heq).trans ((χ.map_mul _ _).symm.trans hχone))
  have hg (x : Eˣ) : γ (principalIdele x) = A x := by
    simpa [f] using hγ (x,1)
  refine ⟨⟨(γ,Multiplicative.ofAdd m),Subgroup.isOpen_mono hγker V.isOpen,
    fun x ↦ (congrArg Units.val (hg x)).trans (ha x)⟩,rfl,fun b ↦ ?_⟩
  change γ (incl b) = χ b
  simpa [f] using hγ (1,b)

end MaximalReal

section Quadratic

variable {E : Type} [Field E] [CMType E]
local notation "F" => maximalRealSubfield E

variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

/-- On a quadratic CM extension of the given real field, put the entire
exponent on the chosen CM type. On real principal ideles the condition is the
ordinary signed field norm to this exponent. -/
theorem hilbert_exists_cm_type_twist (χ : (𝔸f K)ˣ →* ℂˣ) (hχ : χ.ker.IsOpen)
    (j : ℕ) (hp : ∀ t : Kˣ, (χ (principalIdele t) : ℂ) = ((Algebra.norm ℚ t.val : ℚ) : ℂ)^j) :
    ∃ θ : AlgHeckeChar E, (∀ σ, θ.infinityType σ = if σ = Φ (.mk σ) then -(j : ℤ) else 0) ∧
      ∀ b : (𝔸f K)ˣ, θ.character (Units.map (finAdeleIncl K E).toMonoidHom b) = χ b := by
  classical
  let e := CMExtension.equivMaximalRealSubfield K E
  let u := Units.map (adeleMap e.symm.toRingHom).toMonoidHom
  let ν := χ.comp u
  have hu : Continuous u := (continuous_adeleMap e.symm.toRingHom).units_map _
  let m (σ : E →+* ℂ) : ℤ := if σ = Φ (.mk σ) then -(j : ℤ) else 0
  obtain ⟨θ,hm,hν⟩ := hilbert_exists_cm_character_extension (E := E) ν (hχ.preimage hu) m (by
    intro t
    let t' := t.map e.symm.toMonoidHom
    have he : u (principalIdele t) = principalIdele t' := Units.ext (adeleMap_algebraMap _ _)
    have hn : Algebra.norm ℚ t'.val = Algebra.norm ℚ t.val :=
      Algebra.norm_eq_of_algEquiv (e.symm.toRatAlgEquiv) t.val
    have prod : ∏ w : InfinitePlace E, Φ w (t.val : E) = ((Algebra.norm ℚ t.val : ℚ) : ℂ) := by
      change _ = algebraMap ℚ ℂ (Algebra.norm ℚ t.val)
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ t.val]
      exact ((RingHom.equivRatAlgHom F ℂ).bijective.comp (Cohomology.bijective_cmType_restrict (L := E))).prod_comp fun φ ↦ φ t.val
    change (χ (u (principalIdele t)) : ℂ) = _
    rw [he,hp,hn,Variety.prod_embeddings_eq_prod_pairs]
    simpa [m,Finset.prod_pow] using congrArg (· ^ j) prod.symm)
  refine ⟨θ,fun σ ↦ congrFun hm σ,fun b ↦ ?_⟩
  let a := Units.map (adeleMap e.toRingHom).toMonoidHom b
  have h₁ : Units.map (finAdeleIncl F E).toMonoidHom a = Units.map (finAdeleIncl K E).toMonoidHom b := by
    apply Units.ext
    exact adeleMap_adeleMap _ _ _
  have h₂ : u a = b := by
    apply Units.ext
    change adeleMap e.symm.toRingHom (adeleMap e.toRingHom b.val) = b.val
    rw [adeleMap_adeleMap, show e.symm.toRingHom.comp e.toRingHom = RingHom.id K by ext x; exact e.symm_apply_apply x, adeleMap_id]
  rw [← h₁,hν]
  exact congrArg χ h₂

end Quadratic

end ERH.DKRibet
