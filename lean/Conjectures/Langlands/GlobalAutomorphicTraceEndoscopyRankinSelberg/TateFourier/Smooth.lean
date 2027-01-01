
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.BruhatSchwartz
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Gauss
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Topology.Algebra.IsOpenUnits


/-! The usual smooth quasicharacters have precisely the two conductor types. -/

noncomputable section
open TopologicalSpace Set Topology
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F]

/-- Extension by zero, leaving the nonzero values unchanged. -/
def extend (ω : Fˣ →* ℂˣ) : F →*₀ ℂ :=
  (WithZero.lift' ((Units.coeHom ℂ).comp ω)).comp WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom

theorem extend_apply (ω : Fˣ →* ℂˣ) (x : Fˣ) :
    extend ω x = (ω x : ℂ) := by
  change (WithZero.lift' ((Units.coeHom ℂ).comp ω))
    (WithZero.withZeroUnitsEquiv.symm (x : F)) = _
  rw [WithZero.withZeroUnitsEquiv_symm_apply_coe,
    WithZero.lift'_coe]
  rfl

variable [TopologicalSpace F] [MeasurableSpace F] (D : Datum F)

/-- Conductor zero. -/
def Unramified (χ : F →*₀ ℂ) : Prop := ∀ x ∈ D.U, χ x = 1

/-- Triviality on the principal units of level `n`. -/
def TrivialAt (χ : F →*₀ ℂ) (n : ℤ) : Prop :=
  ∀ w ∈ D.U, w - 1 ∈ D.B n → χ w = 1

theorem trivialAt_zero (χ : F →*₀ ℂ) : TrivialAt D χ 0 ↔ Unramified D χ :=
  ⟨fun h x hx => h x hx ((D.B 0).sub_mem hx.1 D.one_unit.1), fun h x hx _ => h x hx⟩

theorem congr_of_trivialAt {χ : F →*₀ ℂ} {n : ℤ} (h : TrivialAt D χ n)
    (x : F) (hx : x ∈ D.U) (y : F) (hy : y ∈ D.U) (hxy : x - y ∈ D.B n) : χ x = χ y := by
  have hy0 := (D.unit_iff.mp hy).1
  have hm : x * y⁻¹ - 1 ∈ D.B n := by
    have h' := D.mul_B (j := 0) hxy (D.inv_unit hy).1
    rwa [add_zero, sub_mul, mul_inv_cancel₀ hy0] at h'
  have he := h _ (D.mul_unit hx (D.inv_unit hy)) hm
  rw [← one_mul (χ y), ← he, ← map_mul, inv_mul_cancel_right₀ hy0]

/-- Taking the least trivial level supplies a witness at the preceding level. -/
theorem classify_of_trivialAt {χ : F →*₀ ℂ} {n : ℤ} (h : TrivialAt D χ n) :
    Unramified D χ ∨ ∃ c, Primitive D.B D.U χ c := by
  have he : ∃ m : ℕ, TrivialAt D χ m :=
    ⟨n.toNat, fun w hw hm => h w hw (D.mono (Int.self_le_toNat n) hm)⟩
  have hm := Nat.find_spec he
  by_cases hz : Nat.find he = 0
  · rw [hz, Nat.cast_zero] at hm
    exact .inl ((trivialAt_zero D χ).mp hm)
  · refine .inr ⟨Nat.find he, by omega, congr_of_trivialAt D hm, ?_⟩
    have hn := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    rw [show ((Nat.find he - 1 : ℕ) : ℤ) = (Nat.find he : ℤ) - 1 by omega] at hn
    unfold TrivialAt at hn
    push Not at hn
    exact hn

variable [IsTopologicalRing F]

include D in
/-- Enumerate centers modulo each level inside each compact ball. -/
theorem Datum.secondCountable : SecondCountableTopology F := by
  choose R hR using fun n m : ℤ =>
    exists_residues (B := D.B) (c := m) (D.compact n) (D.opened m)
  let V := fun t : Σ n : ℤ, Σ m : ℤ, ↥(R n m) => D.cell t.2.2 t.2.1
  refine IsTopologicalBasis.secondCountableTopology ?_ (countable_range V)
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨⟨n, m, a⟩, rfl⟩
    exact D.cell_open _ _
  · intro x u hx hu
    obtain ⟨m, hm⟩ := D.cell_basis (hu.mem_nhds hx)
    obtain ⟨a, ha, hxa⟩ := (hR (D.v x) m).cover x (D.mem.mpr (.inr le_rfl))
    refine ⟨D.cell a m, ⟨⟨D.v x, m, a, ha⟩, rfl⟩, hxa, ?_⟩
    intro y hy
    apply hm
    show y - x ∈ D.B m
    simpa only [sub_sub_sub_cancel_right] using (D.B m).sub_mem (show y - a ∈ D.B m from hy) hxa

/-- A locally constant character of `Fˣ` is trivial on a principal unit group. -/
theorem classify [IsOpenUnits F] {ω : Fˣ →* ℂˣ} (hω : IsLocallyConstant ω) :
    Unramified D (extend ω) ∨ ∃ c, Primitive D.B D.U (extend ω) c := by
  have ho := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (hω.isOpen_fiber 1)
  obtain ⟨n, hn⟩ := D.cell_basis (ho.mem_nhds
    (show (1 : F) ∈ Units.val '' {a : Fˣ | ω a = 1} from ⟨1, map_one ω, rfl⟩))
  apply classify_of_trivialAt D (n := n)
  intro w _ hw
  obtain ⟨a, ha, rfl⟩ := hn hw
  rw [extend_apply, show ω a = 1 from ha, Units.val_one]

end LFInfra.TateFourier
