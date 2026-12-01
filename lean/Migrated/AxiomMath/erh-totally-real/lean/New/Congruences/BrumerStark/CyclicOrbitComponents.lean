import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import New.Congruences.BrumerStark.CyclicCharacterRoster

/-! # Faithful integral projections for the cyclic layer

A polynomial in the group generator vanishes on a character orbit exactly
when the orbit's minimal polynomial divides it over the integral coefficient
ring. Taken together the orbits detect the full group ring, even when their
resultants are nonunits.
-/

noncomputable section

namespace ERH.DKRibet.CyclicRoster

open New.Selmer New.BrumerStark Polynomial
open scoped MonoidAlgebra

variable {B K G : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Field K] [Algebra B K] [Module.IsTorsionFree B K]
  [CommGroup G] [Finite G] {g : G} (cyclic : ∀ t : G, ∃ n : ℕ, t = g ^ n)

/-- The surjective map to a family of integral character orbits. -/
abbrev project (s : Set (Orbit B K g)) :=
  (orbitCharEvalToRing B G (fun i : s ↦ Coeff i.val) (fun i ↦ reading cyclic i.val)).toRingHom

/-- Individual evaluation in the integral order of this orbit. -/
abbrev valueAt (j : Orbit B K g) : B[G] →ₐ[B] Coeff j :=
  MonoidAlgebra.lift B _ G ((Units.coeHom _).comp (reading cyclic j))

omit [IsDomain B] [IsIntegrallyClosed B] [Module.IsTorsionFree B K] [Finite G] in
theorem project_value (s : Set (Orbit B K g)) (x : B[G]) (i : s) :
    (project cyclic s x).val i = valueAt cyclic i.val x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [project]
  | single t c => simp [project, orbitCharEvalToRing, valueAt, MonoidAlgebra.lift_single, Algebra.smul_def]
  | add x y hx hy =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hx hy

theorem project_evalGen_zero_iff (s : Set (Orbit B K g)) (f : B[X]) :
    project cyclic s (evalGen B g f) = 0 ↔ ∀ i : s, i.val.val ∣ f := by
  have value (i : s) : (project cyclic s (evalGen B g f)).val i =
      aeval (reading cyclic i.val g : Coeff i.val) f := by
    change orbitCharEval B G _ _ (aeval (MonoidAlgebra.of B G g) f) i = _
    rw [← aeval_algHom_apply, aeval_pi_apply₂]
    change aeval (orbitCharEval B G (fun i : s ↦ Coeff i.val) (fun i ↦ reading cyclic i.val) (MonoidAlgebra.single g 1) i) f = _
    simp
  have divides (i : s) : (project cyclic s (evalGen B g f)).val i = 0 ↔ i.val.val ∣ f := by
    rw [value, minpoly.isIntegrallyClosed_dvd_iff (.of_finite B _) f, reading_minpoly]
  constructor
  · intro h i
    apply (divides i).1
    rw [h]
    rfl
  · intro h
    exact Subtype.ext (funext fun i ↦ (divides i).2 (h i))

include cyclic in
omit [IsDomain B] [IsIntegrallyClosed B] [Module.IsTorsionFree B K] in
/-- Every root of the cyclic relation gives an orbit represented in the roster. -/
private theorem root_orbit (x : K) (hx : x ^ orderOf g = 1) :
    minpoly B x ∈ Orbit B K g := by
  have hpos := orderOf_pos g
  have hn : x ≠ 0 := by rintro rfl; simp [hpos.ne'] at hx
  let u := Units.mk0 x hn
  have hu : orderOf u ∣ orderOf g := orderOf_dvd_of_pow_eq_one (Units.ext hx)
  have hg (t : G) : t ∈ Subgroup.zpowers g := by
    obtain ⟨n, rfl⟩ := cyclic t
    exact Subgroup.npow_mem_zpowers g n
  exact ⟨monoidHomOfForallMemZpowers hg hu, by simp [u]⟩

/-- Projections to any complementary subfamilies detect the original integral
element. The residue characteristic may divide the cyclic order. -/
theorem project_joint [CharZero K] [IsAlgClosed K] (s : Set (Orbit B K g)) (x : B[G])
    (hs : project cyclic s x = 0) (hc : project cyclic sᶜ x = 0) : x = 0 := by
  classical
  obtain ⟨f, rfl⟩ := evalGen_surjective (O := B) cyclic x
  have all (j : Orbit B K g) : j.val ∣ f := by
    by_cases h : j ∈ s
    · exact (project_evalGen_zero_iff cyclic s f).1 hs ⟨j, h⟩
    · exact (project_evalGen_zero_iff cyclic sᶜ f).1 hc ⟨j, h⟩
  change f ∈ RingHom.ker (evalGen B g : B[X] →+* B[G])
  rw [ker_evalGen (O := B) (g := g) (orderOf_pos g) (fun i ↦ orderOf_dvd_iff_pow_eq_one.symm), Ideal.mem_span_singleton]
  let m := orderOf g
  have monic : (X ^ m - 1 : B[X]).Monic := by simpa using monic_X_pow_sub_C (1 : B) (orderOf_pos g).ne'
  apply (map_dvd_map _ (FaithfulSMul.algebraMap_injective B K) monic).mp
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  let fK := f.map (algebraMap B K)
  change (X ^ m - 1 : K[X]) ∣ fK
  by_cases hf : fK = 0
  · rw [hf]; exact dvd_zero _
  have sep : (X ^ m - 1 : K[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr (orderOf_pos g).ne')
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (by simpa using monic_X_pow_sub_C (1 : K) (orderOf_pos g).ne' |>.ne_zero)
  apply (Multiset.le_iff_subset (nodup_roots sep)).2
  intro t ht
  have hp : t ^ m = 1 := by
    simpa [IsRoot.def, sub_eq_zero] using isRoot_of_mem_roots ht
  have hd := all ⟨minpoly B t, root_orbit cyclic t hp⟩
  have ht0 : aeval t f = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval B t)
  exact (mem_roots hf).2 (by simpa [fK, IsRoot.def, eval_map, aeval_def] using ht0)

end ERH.DKRibet.CyclicRoster
