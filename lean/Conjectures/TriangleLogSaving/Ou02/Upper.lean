import Conjectures.TriangleLogSaving.Ou02.BlockC
import Conjectures.TriangleLogSaving.Ou02.Mirrors

namespace OU02
open Finset
open scoped Classical
namespace Deduce
open OR03.Sweep

private lemma turn_mark {C : Finset ℕ} (hc : C ⊆ D) :
    complement (mark C) = mark (D \ C) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : i ∈ D
  · rw [flip_bit _ (mem_range.mp hi),Bool.not_eq_true',Bool.eq_false_iff,Ne,mem_mark,
      mem_mark,mem_sdiff]
    simp only [hi,true_and]
  · have no : i ∉ C := fun h => hi (hc h)
    have e : (mark C).testBit i = false :=
      Bool.eq_false_iff.mpr (fun h => no ((mem_mark _ _).mp h))
    have l : ¬i < 171 := fun v => hi (mem_range.mpr v)
    rw [complement,Nat.testBit_xor,e,Nat.testBit_two_pow_sub_one,decide_eq_false l,
      mem_mark,mem_sdiff]
    simp [hi]

/- The exhaustive tree starts with point zero in the chosen side.
   Complementing a cut preserves the conditions needed at its leaves. -/
private lemma start {X : Finset ℕ} (p : Possible reject X) (z : 0 ∈ X) : False := by
  apply block32 X p
  change Known (mark X) ((2^0 : ℕ),0)
  intro i _
  change ((2^0:ℕ).testBit i = true → (mark X).testBit i = true) ∧
    ((0:ℕ).testBit i = true → (mark X).testBit i = false)
  constructor
  · intro h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst i
    exact (mem_mark _ _).mpr z
  · simp

end Deduce

open Deduce in
theorem upper {C : Finset ℕ} (hc : C ∈ fixes)
    (obs : ∀ i : ℕ, i < 2 → ∑ x ∈ C, weight i x ≠ 0) : mark C ∈ tops := by
  by_contra bad
  have info := (mem_filter.mp hc).2
  have sub : C ⊆ D := info.1.1
  have smallC : C.card ≤ 85 := info.1.2.2
  have okC : ok C := info.2.1
  have a := live sub okC obs bad
  have b := live (show D \ C ⊆ D from sdiff_subset) (ok_change okC) (obs_change sub obs)
    (not_change sub smallC)
  by_cases z : 0 ∈ C
  · exact start (X := C) ⟨⟨C,hc,fun _ h => h⟩,sub,a,by rw [turn_mark sub]; exact b⟩ z
  · have hx : 0 ∈ D \ C := mem_sdiff.mpr ⟨mem_range.mpr (by decide),z⟩
    refine start (X := D \ C) ⟨⟨C,hc,side_change⟩,sdiff_subset,b,?_⟩ hx
    rw [← turn_mark sub,OR03.Sweep.complement,OR03.Sweep.complement,
      Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    exact a

end OU02
