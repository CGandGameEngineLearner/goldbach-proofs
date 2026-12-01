import New.Derivatives.Vacuum.PhysicalCMSerreTensor

/-!
# The abelian variety of the half-ideal lattice

The complex torus `ℂ^(Φ × Unit) / realLattice (P.E s) Unit` of the Weil dictionary, for the
physical fields `P.E s`, is the complex torus of a projective abelian variety over `ℂ` with an
action of the integers of `P.E s`, with no hypothesis, inside this tree.

The lattice is the image of a fractional ideal `I⁻¹` (`I = P.halfIdealDenom s`), which is not in
general the lattice of a frame of the theta engine of `Lib/Shimura`. The lattice of the integers
of the bottom stage `P.E 0` is (`New.exists_abelianVariety_integers`,
`New.Parameters.cmBase`), and the half-ideal lattice of every stage is a projective module over
those integers; the variety is the kernel of the idempotent matrix of a presentation of that
module on a power of `P.cmBase` (`New.Parameters.exists_stageVariety`). So it is defined by
equations in a power of one variety, and a model of `P.cmBase` over any base gives a model of it.

## Main statement

* `New.Parameters.exists_halfIdeal_abelianVariety`: the variety, its projective embedding with the
  parallelogram law, its dimension, its uniformisation with lattice `realLattice (P.E s) Unit`
  and the action of the integers, and its inclusion in and retraction from the power
  `(P.cmBase)^(P.stageRank s + 1)`.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField LineBundle Variety ThetaTori PointFn Space

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **The physical CM abelian variety as a tensor product.** For every stage `s` there is an
abelian scheme `K` over `ℂ` with an action of the integers of `P.E s`, embedded in projective
space by a linear system `M` whose class satisfies the parallelogram law, of relative dimension
the number of infinite places of `P.E s`, with a uniformisation `u` by `ℂ^(Φ × Unit)` whose period
lattice is `realLattice (P.E s) Unit`, compatible with the action of the integers; and `K` is the
kernel of the idempotent `matEnd (P.stageMatrix s 1)` of the power `(P.cmBase)^(P.stageRank s + 1)`:
there are a closed immersion `i` and a retraction `ρ`, both homomorphisms, with
`ρ ≫ i = matEnd (P.stageMatrix s 1)`, `i ≫ ρ = 𝟙`, and an integer `c` of `P.E s` acts on `K` through
`matEnd (P.stageMatrix s c)`. -/
theorem Parameters.exists_halfIdeal_abelianVariety (P : Parameters k) (s : ℕ) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 (P.E s)) K) (ι : Type)
      (_ : Finite ι) (M : LineBundle K.left ι)
      (u : Uniformisation K (InfinitePlace (P.E s) × Unit → ℂ)),
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) K.hom ∧
      (∀ (d : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
        u.expMap (fun p ↦ Φ p.1 (d : P.E s) * z p) = d • u.expMap z) ∧
      u.lattice = realLattice (P.E s) Unit ∧
      ∃ (i : K ⟶ powObj P.cmBase (P.stageRank s)) (ρ : powObj P.cmBase (P.stageRank s) ⟶ K),
        IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧
        ρ ≫ i = matEnd (P.stageMatrix s 1) ∧ i ≫ ρ = 𝟙 K ∧
        ∀ {T' : Over ℂS} (c : 𝓞 (P.E s)) (x : T' ⟶ K),
          (c • x) ≫ i = x ≫ i ≫ matEnd (P.stageMatrix s c) :=
  P.exists_stageVariety s

end New
