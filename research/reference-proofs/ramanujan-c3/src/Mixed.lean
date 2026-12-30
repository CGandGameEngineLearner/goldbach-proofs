import ReadVector
import Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {U : Type} {I : Type*} [AddCommGroup U] [Module ℂ U]
    (A : I → End ℂ U) (h : ∀ i j, Commute (A i) (A j))

lemma span_central {x y : End ℂ U} (hx : x ∈ Submodule.span ℂ (Set.range A))
    (hy : ∀ i, Commute (A i) y) : Commute x y := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact hy i
  | zero => exact Commute.zero_left _
  | add _ _ _ _ h1 h2 => exact h1.add_left h2
  | smul r _ _ ih => exact ih.smul_left r

attribute [local instance 100] LieRing.ofAssociativeRing
variable [FiniteDimensional ℂ U]
include h in
lemma commuting_zero (hn : ∀ i, IsNilpotent (A i)) (l : List I)
    (hl : finrank ℂ U ≤ l.length) : (l.map A).prod = 0 := by
  let S := Submodule.span ℂ (Set.range A)
  have bracket (x y : End ℂ U) (hx : x ∈ S) (hy : y ∈ S) : ⁅x,y⁆ = 0 := by
    change x * y - y * x = 0
    exact sub_eq_zero.mpr (span_central A hx (fun i =>
      (span_central A hy (fun j => h j i)).symm)).eq
  let L : LieSubalgebra ℂ (End ℂ U) := ⟨S,fun {x y} hx hy => by
    rw [bracket x y hx hy]
    exact S.zero_mem⟩
  have : IsLieAbelian L := ⟨fun x y => Subtype.ext (bracket _ _ x.property y.property)⟩
  let f : I → L := fun i => ⟨A i,Submodule.subset_span ⟨i,rfl⟩⟩
  have he := Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts L U (l.map f)
    (by rwa [List.length_map]) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact hn i)
  rw [List.map_map] at he
  exact he

include h in
theorem mixed_zero (x : U) (hx : ∀ i, (A i ^ finrank ℂ U) x = 0)
    (l : List I) (hl : finrank ℂ U ≤ l.length) : (l.map A).prod x = 0 := by
  let S := ⨅ i, LinearMap.ker (A i ^ finrank ℂ U)
  have stable (i) : ∀ y ∈ S, A i y ∈ S := by
    intro y hy
    apply (Submodule.mem_iInf _).mpr
    intro j
    have hz : (A j ^ finrank ℂ U) y = 0 := (Submodule.mem_iInf _).mp hy j
    rw [LinearMap.mem_ker,← mul_apply_eq_comp,((h j i).pow_left _).eq,mul_apply_eq_comp,hz,map_zero]
  let B := fun i => (A i).restrict (stable i)
  have hc (i j) : Commute (B i) (B j) := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (LinearMap.congr_fun (h i j).eq y.val)
  have hn (i) : IsNilpotent (B i) := by
    refine ⟨finrank ℂ U,?_⟩
    unfold B
    rw [End.pow_restrict]
    apply LinearMap.ext
    intro y
    exact Subtype.ext ((Submodule.mem_iInf _).mp y.property i)
  have eq (u : List I) (y : S) : (u.map A).prod y.val = ((u.map B).prod y).val := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_apply_eq_comp,ih]
      rfl
  let y : S := ⟨x,(Submodule.mem_iInf _).mpr (fun i => hx i)⟩
  exact (eq l y).trans (by rw [commuting_zero B hc hn l (S.finrank_le.trans hl)];rfl)
