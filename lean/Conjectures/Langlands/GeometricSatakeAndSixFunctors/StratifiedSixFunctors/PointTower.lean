import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.PointRestriction


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LAdic LAdicTower Six.IntegralHeart
open scoped Classical
namespace EtalePoint
open EtaleOps (site continuousSite)
open EtaleSheaves (etaleProperty siteContinuous)
open scoped LFInfra.StratifiedSixFunctors.EtaleOps LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X U Z : Scheme.{0}} (j : U ⟶ X)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finite_zero {F : AbSh X} (h : IsZero F) : finiteConstant X F :=
  ⟨zeroGroup,inferInstanceAs (Finite (Fin 0 → ℤ)),⟨h.iso (vanishes X)⟩⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem by_cover {ι : Type} [Fintype ι] {W : ι → Scheme.{0}} (a : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (a i)] (cover : ∀ x : X, ∃! i, x ∈ Set.range (a i))
    {F : AbSh X} (h : ∀ i, finiteConstant (W i) ((restrict (a i)).obj F)) :
    constructible X F := by
  let e := (Fintype.equivFin ι).symm
  refine Or.inr ⟨_,fun z => W (e z),fun z => a (e z),fun _ => inferInstance,?_,?_⟩
  · intro x
    obtain ⟨i,hi,uniq⟩ := cover x
    exact ⟨e.symm i,Eq.mpr (congrArg (fun z => x ∈ Set.range (a z)) (e.apply_symm_apply i)) hi,fun z hz => e.eq_symm_apply.mpr (uniq _ hz)⟩
  · intro z y
    refine ⟨_,𝟙 _,inferInstance,⟨y,rfl⟩,?_⟩
    rw [Category.id_comp]
    exact chart _ (h (e z))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A two-stratum constructibility certificate, uniform in the torsion exponent. -/
theorem on_pair [IsOpenImmersion j] (i : Z ⟶ X) [IsOpenImmersion i]
    (cover : Set.range i = (Set.range j)ᶜ) {F : AbSh X}
    (h : finiteConstant U ((restrict j).obj F)) (k : IsZero ((restrict i).obj F)) :
    constructible X F := by
  let W : Bool → Scheme.{0} := fun b => cond b U Z
  let a : ∀ b, W b ⟶ X := fun b => Bool.casesOn (motive := fun b => W b ⟶ X) b i j
  have : ∀ b, IsOpenImmersion (a b) := fun b => by
    cases b; exact ‹IsOpenImmersion i›; exact ‹IsOpenImmersion j›
  refine by_cover a ?_ ?_
  · intro x
    by_cases hx : x ∈ Set.range j
    · refine ⟨true,hx,?_⟩
      rintro (_ | _) t
      · exact False.elim ((show x ∈ (Set.range j)ᶜ from cover ▸ (show x ∈ Set.range i from t)) hx)
      · rfl
    refine ⟨false,show x ∈ Set.range i from cover.symm ▸ (show x ∈ (Set.range j)ᶜ from hx),?_⟩
    rintro (_ | _) t
    · rfl
    exact False.elim (hx t)
  intro b
  cases b
  · exact finite_zero k
  exact h

variable [IsOpenImmersion j] [IsClosedImmersion j] (C : Coeff)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev complement : X.Opens := ⟨(Set.range j)ᶜ,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def rank (m : ℕ) :
    (restrict j).obj (reduce C.l X m ((direct j).obj (integers U))) ≅
      residue (C.l ^ (m+1)) U :=
  reduceIso j _ _ _ ≪≫ (reduceF C U m).mapIso (here j _) ≪≫ constantIso _ _ _

omit [IsOpenImmersion j] [IsClosedImmersion j] in
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem off (i : Z ⟶ X) [Etale i] (d : Disjoint (Set.range i) (Set.range j)) (m : ℕ) :
    IsZero ((restrict i).obj (reduce C.l X m ((direct j).obj (integers U)))) := by
  let e := reduceIso i C.l m ((direct j).obj (integers U))
  have k := away j i d (integers U)
  exact k.of_iso (e ≪≫ cokernelIsoOfEq (k.eq_of_src _ _) ≪≫ cokernelZeroIsoTarget)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The ℓ-adic skyscraper on the whole scheme. Reduction compatibility is the
iterated cokernel law applied to one integral direct image. -/
def sky : Constructible C X :=
  completion C.l ((direct j).obj (integers U)) fun m => by
    have cov : Set.range (complement j).ι = (Set.range j)ᶜ := Scheme.Opens.range_ι _
    refine on_pair j (complement j).ι cov ?_ (off j C _ ?_ m)
    · exact ⟨AddCommGrpCat.of (ZMod (C.l^(m+1))),inferInstanceAs (Finite (ZMod (C.l^(m+1)))),
        ⟨rank j C m⟩⟩
    rw [cov]
    exact disjoint_compl_left

end EtalePoint

end LFInfra.StratifiedSixFunctors
end
