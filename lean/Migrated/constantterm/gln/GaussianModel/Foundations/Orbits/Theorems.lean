-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Orbits.Bezout
import GaussianModel.Foundations.Orbits.Primes
import GaussianModel.Foundations.Orbits.Converse

namespace GaussianFoundations.Curve
open Filter Topology Orbits
variable {Z : Flow} [IsMulCommutative Z] {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Fibres c]
  {ψ : Z → ℝ} {π : Primes Z} {d : PrimeDivisors L π.P}

theorem exists_orbit (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) :
    ∀ᶠ p in cofinite, ∃ γ : c.Orbit, 1 < Z.pos γ.period ∧ ∃ k : ℕ, π.cls p = γ.period ^ k :=
  (l.exists_periodic lie 1).mono fun p ⟨v, a, m⟩ => ⟨⟦v⟧, by rw [v.period_mk]; exact ⟨a, exists_pow (π.pos_pos p) v.pos m⟩⟩

variable [RegularDivisors L] [Graphs c] [GraphBoxes c]

theorem IsBump.weil (b : c.IsBump ψ) (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent) : π.Weil ψ :=
  (b.crossings lip).primes_le i (exists_orbit l lie)

variable [GraphHeights c]

omit [IsMulCommutative Z] [Fibres c] in
variable (c) in
theorem exists_isBump {V : Set Z} (v : V ∈ 𝓝 1) : ∃ ψ, c.IsBump ψ ∧ tsupport ψ ⊆ V :=
  (c.exists_bump v).imp fun _ ⟨p, k, s, pos, e, t⟩ => ⟨⟨p, k, pos, e, _, t⟩, s⟩

variable (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent)
include lip l lie i

theorem weilInequality : π.WeilInequality := fun _ v =>
  (c.exists_isBump v).imp fun _ ⟨b, s⟩ => ⟨b.continuous, b.compact, b.nonneg, s, b.pos, b.balanced, b.weil lip l lie i⟩

end GaussianFoundations.Curve
