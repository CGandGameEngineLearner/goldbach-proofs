/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.PurelyInseparablePthRootTower

/-!
# A degree-p final step in a finite purely inseparable extension

A nontrivial finite purely inseparable extension `L/K` in characteristic `p` has an
intermediate field `M` with `L = M(z)`, `z^p ∈ M` and `[L : M] = p`.

## Implementation details

`M` is the penultimate field of the `p`-th root tower `exists_pth_root_tower`, whose length is
positive because the extension is nontrivial.

## References

* Stacks Project, More on Algebra, Tag 07PR
* Stacks Project, Fields, Tags 09HI and 09G9
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

namespace IsPurelyInseparable

/-- A nontrivial finite purely inseparable extension in positive characteristic has a
degree-`p` final step obtained by adjoining a `p`th root: an intermediate field `M`, finite
and purely inseparable over `K` of smaller degree, with `L = M(z)`, `z^p ∈ M` and
`[L : M] = p`. -/
theorem exists_degree_p_intermediate (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] [IsPurelyInseparable K L]
    (p : ℕ) [CharP K p] (hp : 0 < p) (hdeg : 1 < Module.finrank K L) :
    ∃ (M : IntermediateField K L) (z : L),
      Module.Finite K M ∧ IsPurelyInseparable K M ∧
      Module.finrank K M < Module.finrank K L ∧
      IntermediateField.adjoin M ({z} : Set L) = ⊤ ∧
      (∃ f : M, z ^ p = (f : L)) ∧ Module.finrank M L = p := by
  have : Fact (Nat.Prime p) :=
    ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp.ne'⟩
  obtain ⟨n, α, _, _, _, _, hfinal⟩ := exists_pth_root_tower K L p
  have hne : (⊥ : IntermediateField K L) ≠ ⊤ := by
    intro h
    have hfin : Module.finrank K L = 1 := by
      calc
        Module.finrank K L = Module.finrank (⊥ : IntermediateField K L) L :=
          (IntermediateField.finrank_bot' (F := K) (E := L)).symm
        _ = Module.finrank (⊤ : IntermediateField K L) L :=
          congrArg (fun (M : IntermediateField K L) =>
            Module.finrank M L) h
        _ = 1 := IntermediateField.finrank_top (F := K) (E := L)
    omega
  obtain ⟨M, z, hn, hM_eq, hz, htop, hMfin, hMpi, hlt, hadj, hdegM, hf, _⟩ := hfinal hne
  refine ⟨M, z, hMfin, hMpi, hlt, ?_, ?_, hdegM⟩
  · apply top_unique
    intro x hx
    exact hadj x
  · obtain ⟨f, hf⟩ := hf
    refine ⟨f, ?_⟩
    exact hf.symm

end IsPurelyInseparable
