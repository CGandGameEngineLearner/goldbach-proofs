import Conjectures.Liuxiv.FunctionFieldCharacterDivisor
import Conjectures.Liuxiv.FiniteFieldCharacterDuality
noncomputable section
namespace Liuxiv.FunctionFieldWeilDifferential
open FunctionFieldCharacterDivisor FunctionFieldAdeleDuality FunctionFieldIdeleDivisor
open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldPoleGrowth
open FiniteFieldCharacterDuality

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (ψ : AddChar k ℂ) (hψ : ψ ≠ 0)
    (χ : AddChar (FunctionFieldAdeleRing k F) ℂ) (ω η : FunctionFieldAdeleRing k F →+ k)
    (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def scale (t : k) (x : FunctionFieldAdeleRing k F) : FunctionFieldAdeleRing k F :=
  diagonalEmbedding h (algebraMap k F t) * x

def linear : Prop := ∀ t x, ω (scale h t x) = t * ω x

def vanishes : Prop := ∀ x ∈ box h D, ω x = 0

def weil : Prop :=
  linear h ω ∧ (∀ a, ω (diagonalEmbedding h a) = 0) ∧ ∃ B, vanishes h ω B

def hasDivisor : Prop := ∀ B, vanishes h ω B ↔ B ≤ D

def associated : AddChar (FunctionFieldAdeleRing k F) ℂ := ψ.compAddMonoidHom ω

def differential (h : IsGlobalFunctionField k F) (ψ : AddChar k ℂ) (hψ : ψ ≠ 0)
    (χ : AddChar (FunctionFieldAdeleRing k F) ℂ) : FunctionFieldAdeleRing k F →+ k := by
  have : Finite k := h.1
  let : Algebra k (FunctionFieldAdeleRing k F) :=
    ((diagonalEmbedding h).comp (algebraMap k F)).toAlgebra
  exact (form ψ hψ χ).toAddMonoidHom

omit [Algebra (RatFunc k) F] in
theorem associated_apply (x : FunctionFieldAdeleRing k F) :
    associated ψ ω x = ψ (ω x) := rfl

theorem differential_apply (x : FunctionFieldAdeleRing k F) :
    ψ (differential h ψ hψ χ x) = χ x := by
  have : Finite k := h.1
  let : Algebra k (FunctionFieldAdeleRing k F) :=
    ((diagonalEmbedding h).comp (algebraMap k F)).toAlgebra
  exact form_apply ψ hψ χ x

theorem differential_linear : linear h (differential h ψ hψ χ) := by
  have : Finite k := h.1
  let : Algebra k (FunctionFieldAdeleRing k F) :=
    ((diagonalEmbedding h).comp (algebraMap k F)).toAlgebra
  intro t x
  exact map_smul (form ψ hψ χ) t x

theorem differential_kernel (x : FunctionFieldAdeleRing k F) :
    differential h ψ hψ χ x = 0 ↔ ∀ t, χ (scale h t x) = 1 := by
  have : Finite k := h.1
  let : Algebra k (FunctionFieldAdeleRing k F) :=
    ((diagonalEmbedding h).comp (algebraMap k F)).toAlgebra
  exact FiniteFieldCharacterDuality.kernel ψ hψ χ x

theorem associated_differential : associated ψ (differential h ψ hψ χ) = χ :=
  AddChar.ext _ _ (differential_apply h ψ hψ χ)

theorem differential_associated (hl : linear h ω) : differential h ψ hψ (associated ψ ω) = ω := by
  have : Finite k := h.1
  apply AddMonoidHom.ext
  intro x
  apply separates ψ hψ
  intro t
  rw [← differential_linear h ψ hψ, differential_apply, associated_apply, hl]

theorem scale_box (t : k) {x : FunctionFieldAdeleRing k F} (hx : x ∈ box h D) :
    scale h t x ∈ box h D := by
  have ht : diagonalEmbedding h (algebraMap k F t) ∈ box h 0 := by
    rw [diagonal_mem_box, FunctionFieldRiemannRochBounds.space_zero, Submodule.mem_span_singleton]
    exact ⟨t, by rw [Algebra.smul_def, mul_one]⟩
  simpa only [scale, zero_add] using mul_box h 0 D ht hx

theorem vanishes_iff : vanishes h (differential h ψ hψ χ) D ↔ kills h χ D := by
  constructor
  · intro hv x hx
    rw [← differential_apply h ψ hψ χ x, hv x hx, AddChar.map_zero_eq_one]
  · intro hk x hx
    exact (differential_kernel h ψ hψ χ x).mpr fun t => hk _ (scale_box h D t hx)

theorem divisor_iff : hasDivisor h (differential h ψ hψ χ) D ↔ conductor h χ D := by
  unfold hasDivisor FunctionFieldCharacterDivisor.conductor
  simp only [vanishes_iff]

theorem principal_iff :
    (∀ a, differential h ψ hψ χ (diagonalEmbedding h a) = 0) ↔ principalTrivial h χ := by
  constructor
  · intro he a
    rw [← differential_apply h ψ hψ χ, he, AddChar.map_zero_eq_one]
  · intro hp a
    apply (differential_kernel h ψ hψ χ _).mpr
    intro t
    rw [scale, ← map_mul, hp]

theorem vanishes_lc (hv : vanishes h ω D) : IsLocallyConstant ω := by
  intro S
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ho := (isOpen_box h D).preimage
    (continuous_id.sub continuous_const : Continuous fun y => y - x)
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · change x - x ∈ box h D
    rw [sub_self]
    exact (boxGroup h D).zero_mem
  · intro y hy
    have he := hv (y-x) hy
    rw [map_sub, sub_eq_zero] at he
    exact (show ω y ∈ S by rw [he]; exact hx)

theorem associated_lc (hw : weil h ω) : IsLocallyConstant (associated ψ ω) := by
  obtain ⟨B, hv⟩ := hw.2.2
  exact (vanishes_lc h ω B hv).comp ψ

theorem associated_principal (hw : weil h ω) : principalTrivial h (associated ψ ω) := by
  intro a
  rw [associated_apply, hw.2.1, AddChar.map_zero_eq_one]

theorem weil_iff : weil h (differential h ψ hψ χ) ↔ principalTrivial h χ ∧ IsLocallyConstant χ := by
  constructor
  · intro hw
    refine ⟨(principal_iff h ψ hψ χ).mp hw.2.1, ?_⟩
    have he := associated_lc h ψ _ hw
    rwa [associated_differential] at he
  · rintro ⟨hp, hl⟩
    obtain ⟨B, hb⟩ := kills_exists h χ hl
    exact ⟨differential_linear h ψ hψ χ, (principal_iff h ψ hψ χ).mpr hp,
      B, (vanishes_iff h ψ hψ χ B).mpr hb⟩

theorem differential_ne_iff : differential h ψ hψ χ ≠ 0 ↔ χ ≠ 0 := by
  apply not_congr
  constructor
  · intro he
    apply AddChar.ext
    intro x
    rw [← differential_apply h ψ hψ χ, he, AddMonoidHom.zero_apply, AddChar.map_zero_eq_one,
      AddChar.zero_apply]
  · rintro rfl
    exact AddMonoidHom.ext fun x => (differential_kernel h ψ hψ _ x).mpr fun _ => rfl

include hψ in
theorem associated_ne_iff (hl : linear h ω) : associated ψ ω ≠ 0 ↔ ω ≠ 0 := by
  rw [← differential_ne_iff h ψ hψ, differential_associated h ψ hψ ω hl]

include ψ hψ in
theorem divisor_character (hl : linear h ω) :
    hasDivisor h ω D ↔ conductor h (associated ψ ω) D := by
  rw [← divisor_iff h ψ hψ, differential_associated h ψ hψ ω hl]

include h in
theorem exists_basic : ∃ θ : AddChar k ℂ, θ ≠ 0 := by
  have : Finite k := h.1
  let _ := Fintype.ofFinite k
  have : Nontrivial (AddChar k ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  exact exists_ne 0

theorem exists_divisor (hw : weil h ω) (hn : ω ≠ 0) : ∃! B, hasDivisor h ω B := by
  obtain ⟨θ, ht⟩ := exists_basic h
  have he := exists_conductor h (associated θ ω) ((associated_ne_iff h θ ht ω hw.1).mpr hn)
    (associated_principal h θ ω hw) (associated_lc h θ ω hw)
  simp_rw [divisor_character h θ ht ω _ hw.1]
  exact he

theorem exists_weil :
    ∃ (τ : FunctionFieldAdeleRing k F →+ k) (B : GlobalFunctionFieldPlace k F →₀ ℤ),
      τ ≠ 0 ∧ weil h τ ∧ hasDivisor h τ B := by
  obtain ⟨θ, ht⟩ := exists_basic h
  obtain ⟨ξ, B, hn, hp, hl, hd⟩ := exists_pair h
  exact ⟨differential h θ ht ξ, B, (differential_ne_iff h θ ht ξ).mpr hn,
    (weil_iff h θ ht ξ).mpr ⟨hp, hl⟩, (divisor_iff h θ ht ξ B).mpr hd⟩

def multiple (a : F) : FunctionFieldAdeleRing k F →+ k :=
  ω.comp (AddMonoidHom.mulLeft (diagonalEmbedding h a))

theorem multiple_apply (a : F) (x : FunctionFieldAdeleRing k F) :
    multiple h ω a x = ω (diagonalEmbedding h a * x) := rfl

theorem multiple_linear (hl : linear h ω) (a : F) : linear h (multiple h ω a) := by
  intro t x
  rw [multiple_apply, multiple_apply, ← hl, scale, scale, mul_left_comm]

theorem multiple_add (a b : F) : multiple h ω (a+b) = multiple h ω a + multiple h ω b := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.add_apply, multiple_apply, multiple_apply, multiple_apply, map_add, add_mul, map_add]

theorem multiple_mul (a b : F) : multiple h (multiple h ω a) b = multiple h ω (a*b) := by
  apply AddMonoidHom.ext
  intro x
  rw [multiple_apply, multiple_apply, multiple_apply, map_mul (diagonalEmbedding h), mul_assoc]

theorem multiple_one : multiple h ω 1 = ω := by
  apply AddMonoidHom.ext
  intro x
  rw [multiple_apply, map_one, one_mul]

theorem associate_multiple (a : F) : associated ψ (multiple h ω a) = orbit h (associated ψ ω) a := rfl

theorem multiple_weil (hw : weil h ω) (a : F) : weil h (multiple h ω a) := by
  obtain ⟨θ, ht⟩ := exists_basic h
  have hl := multiple_linear h ω hw.1 a
  have hloc : IsLocallyConstant (orbit h (associated θ ω) a) :=
    (associated_lc h θ ω hw).comp_continuous (continuous_const.mul continuous_id)
  have he := (weil_iff h θ ht _).mpr
    ⟨orbit_principal h _ (associated_principal h θ ω hw) a, hloc⟩
  rw [← associate_multiple, differential_associated h θ ht _ hl] at he
  exact he

theorem unique_multiple (hw : weil h ω) (hn : ω ≠ 0) (he : weil h η) :
    ∃! a : F, multiple h ω a = η := by
  obtain ⟨θ, ht⟩ := exists_basic h
  obtain ⟨a, ha, hu⟩ := exists_unique_orbit h (associated θ ω) (associated θ η)
    ((associated_ne_iff h θ ht ω hw.1).mpr hn) (associated_principal h θ ω hw)
    (associated_principal h θ η he) (associated_lc h θ ω hw) (associated_lc h θ η he)
  refine ⟨a, ?_, fun b hb => hu b ?_⟩
  · rw [← associate_multiple] at ha
    have hh := congrArg (differential h θ ht) ha
    rwa [differential_associated h θ ht _ (multiple_linear h ω hw.1 a),
      differential_associated h θ ht η he.1] at hh
  · exact congrArg (associated θ) hb

theorem multiple_zero : multiple h ω 0 = 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [multiple_apply, map_zero, zero_mul, map_zero]; rfl

theorem multiple_ne_iff (hn : ω ≠ 0) (a : F) :
    multiple h ω a ≠ 0 ↔ a ≠ 0 := by
  constructor
  · exact fun he hz => he (hz ▸ multiple_zero h ω)
  · intro ha he
    apply hn
    rw [← multiple_one h ω, ← mul_inv_cancel₀ ha, ← multiple_mul, he]
    rfl

theorem unique_nonzero (hw : weil h ω) (hn : ω ≠ 0) (he : weil h η) (hn' : η ≠ 0) :
    ∃! u : Fˣ, multiple h ω u.val = η := by
  obtain ⟨a, ha, hu⟩ := unique_multiple h ω η hw hn he
  have hne := (multiple_ne_iff h ω hn a).mp (ha.symm ▸ hn')
  exact ⟨Units.mk0 a hne, ha, fun u hU => Units.ext (hu _ hU)⟩

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)

omit [Algebra (RatFunc k) F] in
theorem trace_apply (x : FunctionFieldAdeleRing k F) :
    associated (AddChar.traceChar k hz) ω x = ζ ^ (Algebra.trace (ZMod p) k (ω x)).val :=
  AddChar.traceChar_apply hz (ω x)

include hz in
theorem trace_exists (hp : principalTrivial h χ) (hl : IsLocallyConstant χ) :
    ∃! τ : FunctionFieldAdeleRing k F →+ k, weil h τ ∧
      ∀ x : FunctionFieldAdeleRing k F, χ x = ζ ^ (Algebra.trace (ZMod p) k (τ x)).val := by
  have : Finite k := h.1
  let θ := AddChar.traceChar k hz
  have ht : θ ≠ 0 := prime_ne hz
  refine ⟨differential h θ ht χ, ⟨(weil_iff h θ ht χ).mpr ⟨hp, hl⟩, fun x => ?_⟩, ?_⟩
  · exact (differential_apply h θ ht χ x).symm.trans (AddChar.traceChar_apply hz _)
  · rintro τ ⟨hw, he⟩
    have heq : associated θ τ = χ := AddChar.ext _ _ fun x => (trace_apply τ hz x).trans (he x).symm
    rw [← heq, differential_associated h θ ht τ hw.1]

end Liuxiv.FunctionFieldWeilDifferential
