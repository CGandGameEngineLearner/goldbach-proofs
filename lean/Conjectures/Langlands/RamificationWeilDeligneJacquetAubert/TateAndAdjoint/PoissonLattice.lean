
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Finite harmonic analysis on adelic lattices

For a compact open additive lattice K the discrete diagonal has finite intersection
with K and Kᗮ, and A/(F+K) is finite. The input on duality is separation of the
latter quotient by the diagonal characters trivial on K. We count those characters
by summing a bicharacter in the two possible orders. The covolume normalization
uses A/(F+K), never the number of dual lattice points.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A]

/-- The finite data attached to a single lattice in the additive adeles. -/
structure AdelicLattice (ψ : AddChar A ℂ) where
  K : AddSubgroup A
  C : AddSubgroup A
  T : AddSubgroup F
  sumSpace : ∀ x : A, x ∈ C ↔ ∃ t : F, algebraMap F A t - x ∈ K
  dual : ∀ t : F, t ∈ T ↔ ∀ x ∈ K, ψ (x * algebraMap F A t) = 1
  discrete : {t : F | algebraMap F A t ∈ K}.Finite
  dualFinite : Finite T
  cocompact : Finite (A ⧸ C)
  separates : ∀ x ∉ C, ∃ t : T, ψ (x * algebraMap F A t.val) ≠ 1
  volume : ℂ
  covolume : volume * (Nat.card (A ⧸ C) : ℂ) =
    (Nat.card {t : F // algebraMap F A t ∈ K} : ℂ)

variable {F A} {ψ : AddChar A ℂ}

namespace AdelicLattice

variable (L : AdelicLattice F A ψ)

abbrev proj := QuotientAddGroup.mk' L.C

theorem proj_zero_iff (x : A) : L.proj x = 0 ↔ x ∈ L.C :=
  QuotientAddGroup.eq_zero_iff x

/-- The phase on adelic cosets, evaluated on a representative. -/
def phase (c : A ⧸ L.C) (t : L.T) : ℂ :=
  ψ (Function.surjInv (QuotientAddGroup.mk'_surjective L.C) c * algebraMap F A t.val)

variable (triv : ∀ z : F, ψ (algebraMap F A z) = 1)

include triv in
theorem phase_proj (x : A) (t : L.T) : L.phase (L.proj x) t =
    ψ (x * algebraMap F A t.val) := by
  let y := Function.surjInv (QuotientAddGroup.mk'_surjective L.C) (L.proj x)
  have hy : L.proj y = L.proj x := Function.surjInv_eq _ _
  have hd : y - x ∈ L.C := by
    rw [← L.proj_zero_iff, map_sub, hy, sub_self]
  obtain ⟨s, hs⟩ := (L.sumSpace _).mp hd
  have hk := (L.dual t.val).mp t.property _ hs
  have h : ψ ((y - x) * algebraMap F A t.val) = 1 := by
    calc
      _ = ψ ((algebraMap F A s - (y - x)) * algebraMap F A t.val) *
          ψ ((y - x) * algebraMap F A t.val) := by rw [hk, one_mul]
      _ = 1 := by
        rw [← ψ.map_add_eq_mul, ← add_mul, sub_add_cancel, ← map_mul, triv]
  change ψ (y * algebraMap F A t.val) = _
  calc
    _ = ψ (((y - x) + x) * algebraMap F A t.val) := by rw [sub_add_cancel]
    _ = _ := by rw [add_mul, ψ.map_add_eq_mul, h, one_mul]

/- Sum on the dual of the finite quotient. -/
include triv in
theorem dual_sum [Fintype L.T] (x : A) [Decidable (x ∈ L.C)] :
    (∑ t : L.T, ψ (x * algebraMap F A t.val)) =
      if x ∈ L.C then (Fintype.card L.T : ℂ) else 0 := by
  classical
  let χ : AddChar L.T ℂ :=
    ⟨fun t => ψ (x * algebraMap F A t.val), by simp,
      fun s t => by simp only [AddSubgroup.coe_add, map_add, mul_add, ψ.map_add_eq_mul]⟩
  change ∑ t, χ t = _
  by_cases hx : x ∈ L.C
  · rw [ite_eq_left hx]
    obtain ⟨s, hs⟩ := (L.sumSpace _).mp hx
    have h0 : χ = 0 := by
      ext t
      change ψ (x * algebraMap F A t.val) = 1
      have hk := (L.dual t.val).mp t.property _ hs
      calc
        _ = ψ ((algebraMap F A s - x) * algebraMap F A t.val) *
            ψ (x * algebraMap F A t.val) := by rw [hk, one_mul]
        _ = 1 := by
          rw [← ψ.map_add_eq_mul, ← add_mul, sub_add_cancel, ← map_mul, triv]
    rw [AddChar.sum_eq_ite, ite_eq_left h0]
  · rw [ite_eq_right hx, AddChar.sum_eq_zero_iff_ne_zero]
    obtain ⟨t, ht⟩ := L.separates x hx
    intro h
    apply ht
    exact DFunLike.congr_fun h t

include triv in
theorem quotient_sum [Fintype (A ⧸ L.C)] (nontriv : ∃ z : A, ψ z ≠ 1)
    (t : L.T) [Decidable (t = 0)] :
    (∑ c : A ⧸ L.C, L.phase c t) =
      if t = 0 then (Fintype.card (A ⧸ L.C) : ℂ) else 0 := by
  classical
  let χ : AddChar (A ⧸ L.C) ℂ :=
    ⟨fun c => L.phase c t, by rw [← map_zero L.proj, L.phase_proj triv]; simp,
      fun c d => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L.C c
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective L.C d
        rw [← map_add, L.phase_proj triv, L.phase_proj triv, L.phase_proj triv, add_mul, ψ.map_add_eq_mul]⟩
  change ∑ c, χ c = _
  by_cases ht : t = 0
  · rw [ite_eq_left ht, AddChar.sum_eq_ite, ite_eq_left]
    ext c
    change L.phase c t = 1
    simp [phase, ht]
  rw [ite_eq_right ht, AddChar.sum_eq_zero_iff_ne_zero]
  intro h
  obtain ⟨z, hz⟩ := nontriv
  apply hz
  have ht' : t.val ≠ 0 := fun he => ht (Subtype.ext he)
  have he : L.phase (L.proj (z * algebraMap F A t.val⁻¹)) t = 1 :=
    DFunLike.congr_fun h _
  rwa [L.phase_proj triv, mul_assoc, ← map_mul, inv_mul_cancel₀ ht', map_one, mul_one] at he

include triv in
/-- The additive class group and its character group have the same order.
The proof uses the nontriviality of the adelic character and diagonal separation. -/
theorem dual_count (nontriv : ∃ z : A, ψ z ≠ 1) :
    (Nat.card L.T : ℂ) = Nat.card (A ⧸ L.C) := by
  classical
  let _ := L.dualFinite
  let _ := L.cocompact
  let _ := Fintype.ofFinite L.T
  let _ := Fintype.ofFinite (A ⧸ L.C)
  have hrow (c : A ⧸ L.C) :
      (∑ t : L.T, L.phase c t) = if c = 0 then (Fintype.card L.T : ℂ) else 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L.C c
    simp only [L.phase_proj triv, L.dual_sum triv, L.proj_zero_iff]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    _ = ∑ c : A ⧸ L.C, ∑ t : L.T, L.phase c t := by simp_rw [hrow]; simp
    _ = _ := by rw [Finset.sum_comm]; simp_rw [L.quotient_sum triv nontriv]; simp

/-- Indicator of a translate x + K. -/
def cell (x : A) : A → ℂ :=
  {y : A | y - x ∈ L.K}.indicator (fun _ => 1)

/-- Translation by an element of K fixes its indicator. -/
theorem cell_fixed {x : A} (hx : x ∈ L.K) : L.cell x = L.cell 0 := by
  have h : {y : A | y - x ∈ L.K} = {y : A | y - 0 ∈ L.K} := by
    ext y
    simp only [Set.mem_ofPred_eq, sub_zero]
    exact ⟨fun h => by simpa using L.K.add_mem h hx, fun h => L.K.sub_mem h hx⟩
  unfold cell
  rw [h]

theorem count (x : A) [Decidable (x ∈ L.C)] :
    Summable (fun t : F => L.cell x (algebraMap F A t)) ∧
    (∑' t : F, L.cell x (algebraMap F A t)) =
      if x ∈ L.C then (Nat.card {t : F // algebraMap F A t ∈ L.K} : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ L.C
  · rw [ite_eq_left hx]
    obtain ⟨s, hs⟩ := (L.sumSpace _).mp hx
    let P := {t : F | algebraMap F A t ∈ L.K}
    let _ : Fintype P := L.discrete.fintype
    let f := fun t : F => L.cell x (algebraMap F A t)
    have he : f ∘ Equiv.addRight s = P.indicator (fun _ => 1) := by
      ext t
      have hm (y : A) : y + (algebraMap F A s - x) ∈ L.K ↔ y ∈ L.K :=
        ⟨fun h => by simpa using L.K.sub_mem h hs, fun h => L.K.add_mem h hs⟩
      simp only [Function.comp_apply, Equiv.coe_addRight, f, cell, P,
        Set.indicator_apply, map_add, add_sub_assoc, Set.mem_ofPred_eq,
        hm]
    constructor
    · change Summable f
      rw [← (Equiv.addRight s).summable_iff, he, ← summable_subtype_iff_indicator]
      exact L.discrete.summable _
    · change ∑' t, f t = (Nat.card P : ℂ)
      rw [← (Equiv.addRight s).tsum_eq f]
      change ∑' t, (f ∘ Equiv.addRight s) t = _
      rw [he, ← tsum_subtype, tsum_fintype, Nat.card_eq_fintype_card]
      simp
  · have hzero (t : F) : L.cell x (algebraMap F A t) = 0 := by
      apply Set.indicator_of_notMem
      exact fun h => hx ((L.sumSpace _).mpr ⟨t, h⟩)
    simp [hzero, hx]

end AdelicLattice

end LanglandsAutomorphic.TateAndAdjoint
