import Conjectures.LanglandsBridges.Assembly.Relevel
import Conjectures.LanglandsBridges.Assembly.Core.InputPlaces

/-! Reindexing the source representation without losing any of the input places.
For the quantified level choice, see liuxiv:2612.0205v3, Proposition 2.5, pp. 17–18.
`allow` can include both group-unramified conditions in addition to hyperspeciality.
These conditions must still be supplied for the actual groups. -/

open Filter
namespace LiuSynthesis
section Transport
variable {A B E X : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ B E} {π : Representation ℂ B X}

theorem Occurs.alongEquiv (h : Occurs ρ π) (e : A ≃ₜ* B) :
    Occurs (ρ.comp e.toMulEquiv.toMonoidHom) (π.comp e.toMulEquiv.toMonoidHom) := by
  obtain ⟨⟨V,hV,q,hq,eq⟩,smooth,adm⟩ := h
  refine ⟨⟨V,fun a => hV (e a),q,hq,fun a => eq (e a)⟩,
    fun x => (smooth x).comp_continuous e.continuous,?_⟩
  intro L ho hc
  let H := L.map e.toMulEquiv.toMonoidHom
  have op : IsOpen (H : Set B) := by
    have hset : (H : Set B) = e.symm ⁻¹' (L : Set A) := by
      ext b
      change (∃ a ∈ L, e a = b) ↔ e.symm b ∈ L
      constructor
      · rintro ⟨a,ha,rfl⟩; simpa using ha
      · exact fun hb => ⟨_,hb,e.apply_symm_apply b⟩
    rw [hset]
    exact ho.preimage e.symm.continuous
  have cp : IsCompact (H : Set B) := hc.image e.continuous
  obtain ⟨D,fin,fix⟩ := adm H op cp
  refine ⟨D,fin,fun x => (fix x).trans ?_⟩
  constructor
  · exact fun h a ha => h (e a) ⟨a,ha,rfl⟩
  · rintro h b ⟨a,ha,rfl⟩; exact h a ha

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem CyclicSimple.alongEquiv (h : CyclicSimple π) (e : A ≃* B) :
    CyclicSimple (π.comp e.toMonoidHom) := by
  intro x hx
  have he : Set.range (fun a => π (e a) x) = Set.range (fun b => π b x) := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨e a,rfl⟩
    · rintro ⟨b,rfl⟩; exact ⟨e.symm b,congrArg (fun z => π z x) (e.apply_symm_apply b)⟩
  change Submodule.span ℂ (Set.range fun a => π (e a) x) = ⊤
  rw [he]; exact h x hx
end Transport
end LiuSynthesis

open LiuSynthesis
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  [DecidableEq (Point F k)]
  {G H E X : Type} [Group G] [Group H] [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  (α : W k F →* MulAut G) (β : W k F →* MulAut H)
  (r : SemidirectProduct G (W k F) α →* SemidirectProduct H (W k F) β)
  (A : Point F k → Type) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, IsTopologicalGroup (A i)] (K : ∀ i, Subgroup (A i))
  [Fact (∀ i, IsOpen (K i : Set (A i)))]

/-- A cofinite filter alone cannot justify dropping a point. Instead choose R
from the actual allowable levels and prove the equality even after a further
restriction B, provided B contains the full independently specified good locus. -/
theorem selectExactInputPlaces (ρ : Representation ℂ (Adeles A K) E)
    (π : Representation ℂ (Adeles A K) X) (occ : Occurs ρ π) (simple : CyclicSimple π)
    (x : X) (hx : x ≠ 0) (allow : ∀ i, Set (Subgroup (A i)))
    (ok : ∀ᶠ i in cofinite, K i ∈ allow i)
    (hK : ∀ i, IsCompact (K i : Set (A i)))
    (hallow : ∀ i, ∀ M ∈ allow i, IsOpen (M : Set (A i)) ∧ IsCompact (M : Set (A i))) :
    let U := {i | (∃ M ∈ allow i, ∃ y : X, y ≠ 0 ∧
      ∀ a ∈ M, π (RestrictedProduct.mulSingle K i a) y = y) ∧
      ∀ w ∈ inertiaAt k F i, α w = 1 ∧ β w = 1 ∧ (r ⟨1,w⟩).left = 1}
    ∃ (L : ∀ i, Subgroup (A i)) (h : ∀ᶠ i in cofinite, L i = K i),
      let R := {i | L i ∈ allow i}
      let π' := π.comp (relevel h).toMulEquiv.toMonoidHom
      (∀ i, IsOpen (L i : Set (A i)) ∧ IsCompact (L i : Set (A i))) ∧
      Occurs (ρ.comp (relevel h).toMulEquiv.toMonoidHom) π' ∧ CyclicSimple π' ∧
      (Rᶜ).Finite ∧ U ⊆ R ∧ U ⊆ sourcePlaces A L π' ∧
      inputPlaces k F α β r (sourcePlaces A L π' ∩ R) = U ∧
      (∀ B : Set (Point F k), U ⊆ B →
        inputPlaces k F α β r (sourcePlaces A L π' ∩ (R ∩ B)) = U) ∧
      (U = Set.univ → R = Set.univ ∧ sourcePlaces A L π' = Set.univ ∧
        inputPlaces k F α β r (sourcePlaces A L π' ∩ R) = Set.univ) := by
  intro U
  obtain ⟨L,h,hout,hin,eq⟩ := selectSourceLevels π allow ok x hx (occ.2.1 x)
  let R := {i | L i ∈ allow i}
  let π' := π.comp (relevel h).toMulEquiv.toMonoidHom
  have eqU : inputPlaces k F α β r (sourcePlaces A L π' ∩ R) = U := by
    unfold R π'
    rw [eq]
    rfl
  have sub : U ⊆ sourcePlaces A L π' ∩ R := by
    rw [← eqU]; exact fun _ hi => hi.1
  have subR : U ⊆ R := fun _ hi => (sub hi).2
  have subS : U ⊆ sourcePlaces A L π' := fun _ hi => (sub hi).1
  have co : (Rᶜ).Finite := by
    have ev : ∀ᶠ i in cofinite, L i ∈ allow i := (h.and ok).mono fun i hi => hi.1.symm ▸ hi.2
    exact ev
  refine ⟨L,h,?_,occ.alongEquiv (relevel h),simple.alongEquiv (relevel h).toMulEquiv,
    co,subR,subS,eqU,?_,?_⟩
  · intro i
    by_cases hi : L i ∈ allow i
    · exact hallow i _ hi
    · rw [hout i (fun hu => hi (hin i hu))]
      exact ⟨Fact.out (p := ∀ i, IsOpen (K i : Set (A i))) i,hK i⟩
  · intro B hb
    apply Set.Subset.antisymm
    · intro i hi
      rw [← eqU]; exact ⟨⟨hi.1.1,hi.1.2.1⟩,hi.2⟩
    · intro i hi
      have hu := hi
      rw [← eqU] at hu
      exact ⟨⟨hu.1.1,hu.1.2,hb hi⟩,hu.2⟩
  · intro hu
    exact ⟨Set.eq_univ_of_univ_subset (hu ▸ subR), Set.eq_univ_of_univ_subset (hu ▸ subS), eqU.trans hu⟩

#print axioms LiuSynthesis.Occurs.alongEquiv
#print axioms LiuSynthesis.CyclicSimple.alongEquiv
#print axioms selectExactInputPlaces
end DanusWeil.Places
