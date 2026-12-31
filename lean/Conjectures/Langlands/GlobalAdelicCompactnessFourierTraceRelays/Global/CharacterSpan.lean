import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! A separating family of unitary characters gives a dense linear
span in the uniform norm. Only ordinary continuous maps are used. -/

noncomputable section
namespace LanglandsBCGlobal.Fourier

open MeasureTheory Topology
variable {A Q : Type*} [AddCommGroup A] [AddCommGroup Q] [TopologicalSpace Q]

structure Complete (χ : A →+ AddChar Q ℂ) : Prop where
  continuous : ∀ a, Continuous (χ a)
  unit : ∀ a x, ‖χ a x‖ = 1
  injective : Function.Injective χ
  separates : ∀ x y : Q, x ≠ y → ∃ a, χ a x ≠ χ a y

namespace Complete

variable {χ : A →+ AddChar Q ℂ} (h : Complete χ)

def wave (a : A) : C(Q,ℂ) := ⟨χ a,h.continuous a⟩

theorem waveZero : h.wave 0 = 1 := by
  ext x
  change χ 0 x = 1
  rw [map_zero, AddChar.zero_apply]

theorem waveAdd (a b : A) : h.wave (a+b) = h.wave a * h.wave b := by
  ext x
  change χ (a+b) x = χ a x * χ b x
  rw [map_add, AddChar.add_apply]

theorem waveStar (a : A) : h.wave (-a) = star (h.wave a) := by
  ext x
  change χ (-a) x = star (χ a x)
  rw [map_neg, AddChar.neg_apply,AddChar.map_neg_eq_inv,Complex.inv_eq_conj (h.unit a x)]
  rfl

def products : Submonoid C(Q,ℂ) where
  carrier := Set.range h.wave
  one_mem' := ⟨0,h.waveZero⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,h.waveAdd a b⟩

def polynomials : StarSubalgebra ℂ C(Q,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range h.wave)
  star_mem' := by
    let L := Algebra.adjoin ℂ (Set.range h.wave)
    change L ≤ star L
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact Algebra.subset_adjoin ⟨-a,h.waveStar a⟩

theorem underlying : h.polynomials.toSubalgebra.toSubmodule =
    Submodule.span ℂ (Set.range h.wave) := by
  change (Algebra.adjoin ℂ (h.products : Set C(Q,ℂ))).toSubmodule = _
  rw [Algebra.adjoin_eq_span,Submonoid.closure_eq]
  rfl

include h in
theorem separatesPoints : h.polynomials.SeparatesPoints := by
  intro x y ne
  obtain ⟨a,ha⟩ := h.separates x y ne
  exact ⟨_,⟨h.wave a,Algebra.subset_adjoin ⟨a,rfl⟩,rfl⟩,ha⟩

theorem dense [CompactSpace Q] :
    (Submodule.span ℂ (Set.range h.wave)).topologicalClosure = ⊤ := by
  rw [← h.underlying]
  exact congrArg (fun S : StarSubalgebra ℂ C(Q,ℂ) => S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ h.separatesPoints)

end Complete
end LanglandsBCGlobal.Fourier
end

end LanglandsBCKit.GlobalInterfaces
