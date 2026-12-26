import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Geo

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo

open NumberField FractionalIdeal
open scoped nonZeroDivisors

variable {H : Type} [Field H] [NumberField H]

lemma partition (v : Vec H) (hv : v ≠ 0) :
    ∃ c : Vec H, (∀ i j, IsIntegral ℤ (c i * v j)) ∧ ∑ i, c i * v i = 1 := by
  let I : FractionalIdeal (𝓞 H)⁰ H :=
    ⟨Submodule.span (𝓞 H) (Set.range v),
      isFractional_of_fg (Submodule.fg_span (Set.finite_range v))⟩
  have h (i) : v i ∈ I := Submodule.subset_span (Set.mem_range_self i)
  have hi : I ≠ 0 := fun hz => hv (funext fun i =>
    (mem_zero_iff _).mp (by rw [← hz];exact h i))
  have h1 : (1:H) ∈ I⁻¹ * I := by
    rw [inv_mul_cancel₀ hi,mem_one_iff];exact ⟨1,map_one _⟩
  have hh : ∃ c : Vec H, (∀ i, c i ∈ I⁻¹) ∧ ∑ i, c i * v i = 1 := by
    refine FractionalIdeal.mul_induction_on (C:=fun x => ∃ c : Vec H,
      (∀ i, c i ∈ I⁻¹) ∧ ∑ i, c i * v i = x) h1 ?_ ?_
    · intro a ha b hb
      obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 H) (v:=v)).mp hb
      refine ⟨fun i => t i • a,fun i => (I⁻¹).val.smul_mem (t i) ha,?_⟩
      rw [← ht,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,mul_smul_comm]
    · rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
      refine ⟨a+b,fun i => (I⁻¹).val.add_mem (ha i) (hb i),?_⟩
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ea,eb]
  obtain ⟨c,hc,he⟩ := hh
  refine ⟨c,fun i j => ?_,he⟩
  obtain ⟨x,hx⟩ := (mem_one_iff _).mp ((mem_inv_iff hi).mp (hc i) _ (h j))
  rw [← hx];exact x.property

def system (W : Projective H) (P : W.toAffine.Point) (U : Rows H) : Prop :=
  (∀ i j, IsIntegral ℤ (U i j)) ∧ ∑ i, U i i = 1 ∧
  ∀ i, ∃ c : H, U i = c • row P

lemma project {W : Projective H} (P : W.toAffine.Point) : ∃ U, system W P U := by
  obtain ⟨c,hc,he⟩ := partition (row P) (pnz (ns P))
  exact ⟨fun i => c i • row P,hc,he,fun i => ⟨_,rfl⟩⟩

end Geo

end
end PRank
