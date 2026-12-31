
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierScalar
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Padics.ProperSpace
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Fourier


/-!
# Existence of a conductor-zero character and the unramified test over ℚₚ

A rational-circle character of F/O detecting [π⁻¹] gives the required unitary character.
The standard integer representatives in ℚₚ provide the residue partition for every prime.
-/
noncomputable section
open MeasureTheory
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer

def rationalCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      intro a h
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)

theorem rationalCircle_ne {x : AddCircle (1 : ℚ)} (h : x ≠ 0) : rationalCircle x ≠ 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  intro e
  change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at e
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  apply h
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨k, ?_⟩
  rw [zsmul_one] at hk ⊢
  exact_mod_cast hk

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (U : Uniformizer F)

def integers (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] : AddSubgroup F :=
  { carrier := {x | ‖x‖ ≤ 1}, add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy),
    zero_mem' := by simp,
    neg_mem' := fun {x} hx => by change ‖-x‖ ≤ 1; rw [norm_neg]; exact hx }

theorem character_exists : ∃ χ : F → ℂ,
    (∀ a b, χ (a + b) = χ a * χ b) ∧ (∀ a, ‖χ a‖ = 1) ∧
    (∀ a, ‖a‖ ≤ 1 → χ a = 1) ∧ χ U.π⁻¹ ≠ 1 := by
  let pr := QuotientAddGroup.mk' (integers F)
  have hn : pr U.π⁻¹ ≠ 0 := by
    intro e
    have he : ‖U.π⁻¹‖ ≤ 1 := (QuotientAddGroup.eq_zero_iff (N := integers F) U.π⁻¹).mp e
    rw [norm_inv] at he
    exact (one_lt_inv₀ U.norm_pos).mpr U.norm_lt |>.not_ge he
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hn
  let v : F →+ AddCircle (1 : ℝ) :=
    rationalCircle.comp ((c : F ⧸ integers F →+ AddCircle (1 : ℚ)).comp pr)
  refine ⟨fun x => (AddCircle.toCircle (v x) : ℂ), ?_, fun x => Circle.norm_coe _, ?_, ?_⟩
  · intro a b
    simp only [map_add, AddCircle.toCircle_add, Circle.coe_mul]
  · intro a ha
    have hz : pr a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ha
    have hv : v a = 0 := by
      change rationalCircle (c (pr a)) = 0
      rw [hz, map_zero, map_zero]
    simp only [hv, AddCircle.toCircle_zero, Circle.coe_one]
  · intro he
    apply rationalCircle_ne hc
    change v U.π⁻¹ = 0
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext he

def chosen [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) : Data F n :=
  U.data n U.character_exists.choose U.character_exists.choose_spec.1
    U.character_exists.choose_spec.2.1 U.character_exists.choose_spec.2.2.1
    ⟨1, by simp, by rw [one_mul]; exact U.character_exists.choose_spec.2.2.2⟩

variable (p : ℕ) [hp : Fact p.Prime]

def padic : Uniformizer ℚ_[p] where
  q := p
  q_gt := hp.out.one_lt
  π := (p : ℚ_[p])
  norm_π := Padic.norm_p
  discrete a ha := ⟨a.valuation, by
    rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_p, zpow_neg, inv_zpow]⟩
  rep i := (i.val : ℚ_[p])
  integral i := by simpa using Padic.norm_int_le_one (p := p) i.val
  residues a ha := by
    have e := PadicInt.existsUnique_mem_range (⟨a, ha⟩ : ℤ_[p])
    simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def] at e
    have eq (x : ℚ_[p]) : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
      simpa [Padic.norm_p] using Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0
    obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := e
    refine ⟨⟨i, hi⟩, (eq _).mp hi', fun j hj => Fin.ext ?_⟩
    exact hu j.val ⟨j.isLt, (eq _).mpr hj⟩

def padicData [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ) : Data ℚ_[p] n :=
  (padic p).chosen n

theorem padic_nonempty (n : ℕ) :
    letI : MeasurableSpace ℚ_[p] := borel ℚ_[p]
    ∃ D : Data ℚ_[p] n, D.q = p ∧ D.π = (p : ℚ_[p]) ∧ D.fourier D.standard = D.standard := by
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have : BorelSpace ℚ_[p] := ⟨rfl⟩
  exact ⟨padicData p n, rfl, rfl, (padicData p n).fourier_standard⟩

end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier.Uniformizer
