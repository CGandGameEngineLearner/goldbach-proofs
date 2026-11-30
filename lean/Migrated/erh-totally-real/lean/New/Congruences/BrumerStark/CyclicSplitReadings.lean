import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import New.Congruences.BrumerStark.CyclicOrbitComponents
import New.BrumerStark.CharacterFourierInterpolation

/-! # All conjugate integral readings of a selected cyclic layer -/

noncomputable section
namespace ERH.DKRibet.CyclicRoster

open Polynomial New.Selmer New.BrumerStark
open scoped MonoidAlgebra
variable {B K G : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field K] [CharZero K] [IsAlgClosed K] [Algebra B K] [Module.IsTorsionFree B K]
  [CommGroup G] [Finite G] {g : G} (cyclic : ∀ t : G, ∃ n : ℕ, t = g ^ n)

private instance : NeZero (orderOf g : ℕ) := ⟨(orderOf_pos g).ne'⟩

/-- An integral primitive root for the entire cyclic group, chosen before
selecting the supported characters. -/
def splitGenerator (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : G) : K :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (orderOf g)).choose

private theorem primitive : IsPrimitiveRoot (splitGenerator K g) (orderOf g) :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (orderOf g)).choose_spec

abbrev SplitCoeff (B K : Type) [CommRing B] [Field K] [CharZero K] [IsAlgClosed K] [Algebra B K] (g : G) :=
  Algebra.adjoin B {splitGenerator K g}

omit [IsDomain B] [IsIntegrallyClosed B] [Module.IsTorsionFree B K] in
private theorem integral_splitGenerator : IsIntegral B (splitGenerator K g) := by
  refine ⟨X ^ orderOf g - C 1, monic_X_pow_sub_C _ (orderOf_pos g).ne', ?_⟩
  simp [(primitive (K := K) (g := g)).pow_eq_one]

/-- Constant power-basis coordinate, integral even for wildly ramified orders. -/
def splitFunctional : SplitCoeff B K g →ₗ[B] B :=
  let b := Algebra.adjoin.powerBasis' (integral_splitGenerator (B := B) (K := K) (g := g))
  b.basis.coord ⟨0,b.dim_pos⟩

theorem splitFunctional_one : splitFunctional (B := B) (K := K) (g := g) 1 = 1 := by
  let b := Algebra.adjoin.powerBasis' (integral_splitGenerator (B := B) (K := K) (g := g))
  let z : Fin b.dim := ⟨0,b.dim_pos⟩
  have hb : b.basis z = 1 := by rw [b.basis_eq_pow]; exact pow_zero _
  change b.basis.coord z 1 = 1
  rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

variable (s : Set (Orbit B K g))

/-- Each geometric root of each selected orbit polynomial occurs in the split
roster. A single representative of the orbit need not separate the extension. -/
abbrev SplitReading := Σ i : s, {x : K // (i.val.val.map (algebraMap B K)).IsRoot x}

omit [IsDomain B] [IsIntegrallyClosed B] [CharZero K] [IsAlgClosed K] [Module.IsTorsionFree B K] in
private theorem orbit_monic (j : Orbit B K g) : j.val.Monic := by
  rw [← representative_minpoly j]
  exact minpoly.monic (generator_integral _)

instance : Finite (SplitReading s) := by
  let (i : s) : Finite {x : K // (i.val.val.map (algebraMap B K)).IsRoot x} :=
    (finite_setOfPred_isRoot ((orbit_monic i.val).map _).ne_zero).to_subtype
  infer_instance

omit [CharZero K] [IsAlgClosed K] in
private theorem orbit_dvd_order (j : Orbit B K g) : j.val ∣ (X ^ orderOf g - 1 : B[X]) := by
  rw [← representative_minpoly j]
  apply minpoly.isIntegrallyClosed_dvd (generator_integral _)
  have hu := congrArg Units.val (show representative j g ^ orderOf g = 1 by rw [← map_pow, pow_orderOf_eq_one, map_one])
  simpa using sub_eq_zero.mpr hu

omit [CharZero K] [IsAlgClosed K] in
theorem orbit_map_dvd_order (j : Orbit B K g) : j.val.map (algebraMap B K) ∣ (X ^ orderOf g - 1 : K[X]) := by
  simpa using Polynomial.map_dvd (algebraMap B K) (orbit_dvd_order j)

omit [CharZero K] [IsAlgClosed K] in
private theorem root_pow (j : SplitReading s) : j.2.val ^ orderOf g = 1 := by
  have h := j.2.property.dvd (orbit_map_dvd_order j.1.val)
  simpa [IsRoot.def, sub_eq_zero] using h

omit [CharZero K] [IsAlgClosed K] in
/-- The orbit polynomial is also the minimal polynomial of each of its
geometric readings, including at residue primes dividing the order. -/
theorem splitReading_minpoly (j : SplitReading s) : minpoly B j.2.val = j.1.val.val := by
  have root : aeval j.2.val j.1.val.val = 0 := by
    simpa [IsRoot.def, eval_map, aeval_def] using j.2.property
  have mono := orbit_monic j.1.val
  have intg : IsIntegral B j.2.val := ⟨_, mono, root⟩
  have irr : Irreducible j.1.val.val := by
    rw [← representative_minpoly j.1.val]
    exact minpoly.irreducible (generator_integral _)
  exact eq_of_monic_of_associated (minpoly.monic intg) mono
    ((minpoly.irreducible intg).associated_of_dvd irr (minpoly.isIntegrallyClosed_dvd intg root))

/-- Integral value of the generator at a geometric reading. -/
def splitValue (j : SplitReading s) : SplitCoeff B K g := by
  refine ⟨j.2.val, ?_⟩
  obtain ⟨n,_,hn⟩ := (primitive (K := K) (g := g)).eq_pow_of_pow_eq_one (root_pow s j)
  rw [← hn]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _

/-- The full group character of this root with coefficients in the common order. -/
def splitCharacter (j : SplitReading s) : G →* (SplitCoeff B K g)ˣ := by
  have hv : splitValue s j ^ orderOf g = 1 := Subtype.ext (root_pow s j)
  let u := (IsUnit.of_pow_eq_one hv (orderOf_pos g).ne').unit
  have hu : orderOf u ∣ orderOf g := orderOf_dvd_of_pow_eq_one (Units.ext hv)
  have hg (t : G) : t ∈ Subgroup.zpowers g := by
    obtain ⟨n, rfl⟩ := cyclic t
    exact Subgroup.npow_mem_zpowers g n
  exact monoidHomOfForallMemZpowers hg hu

theorem splitCharacter_generator (j : SplitReading s) : (splitCharacter cyclic s j g : SplitCoeff B K g) = splitValue s j := by
  simp [splitCharacter]

/-- Surjective polynomial presentation of the full supported split order. -/
abbrev splitProjection :=
  (characterEvaluation (splitCharacter cyclic s)).rangeRestrict.comp (evalGen (SplitCoeff B K g) g).toRingHom

theorem splitProjection_surjective : Function.Surjective (splitProjection cyclic s) :=
  (characterEvaluation (splitCharacter cyclic s)).rangeRestrict_surjective.comp
    (evalGen_surjective (O := SplitCoeff B K g) cyclic)

theorem splitProjection_value (f : (SplitCoeff B K g)[X]) (j : SplitReading s) :
    (splitProjection cyclic s f).val j = f.eval (splitValue s j) := by
  change MonoidAlgebra.lift _ _ G _ (aeval (MonoidAlgebra.of _ G g) f) = _
  rw [← aeval_algHom_apply]
  simp [MonoidAlgebra.of, MonoidAlgebra.lift_single, splitCharacter_generator, aeval_def]

end ERH.DKRibet.CyclicRoster
