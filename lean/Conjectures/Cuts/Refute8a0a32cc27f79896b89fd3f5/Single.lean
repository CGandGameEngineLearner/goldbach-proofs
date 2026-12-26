import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.BlockE
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Mirrors

namespace OT03
open Finset
open scoped Classical
namespace Deduce
open OR03.Sweep

/- The exhaustive tree starts with point zero in the chosen side.
   Complementing a cut preserves the conditions needed at its leaves. -/
private lemma start {X : Finset ℕ} (p : Possible reject X) (z : 0 ∈ X) : False := by
  apply block42 X p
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
theorem single {C : Finset ℕ} (hc : C ∈ E) :
    allowed (mark C) (total C) = true := by
  by_contra bad
  have info := (mem_filter.mp hc).2
  have sub : C ⊆ D := info.1.1
  have okC : ok C := info.2.1
  have a := live sub okC bad
  have b := live (show D \ C ⊆ D from sdiff_subset) (ok_change okC)
    (by rw [flip_ok sub]; exact bad)
  have turn : OR03.Sweep.complement (mark C) = mark (D \ C) := (opp_mark sub).symm
  by_cases z : 0 ∈ C
  · exact start (X := C) ⟨⟨C,hc,fun _ h => h⟩,sub,a,by rw [turn]; exact b⟩ z
  · have hx : 0 ∈ D \ C := mem_sdiff.mpr ⟨mem_range.mpr (by decide),z⟩
    refine start (X := D \ C) ⟨⟨C,hc,side_change⟩,sdiff_subset,b,?_⟩ hx
    rw [← turn,OR03.Sweep.complement,OR03.Sweep.complement,
      Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    exact a

end OT03
