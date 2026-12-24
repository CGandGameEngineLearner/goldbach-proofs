import Mathlib

namespace MultiplierTest
open NumberField FractionalIdeal
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

lemma half : ¬ IsIntegral ℤ (1/2 : K) := by
  intro h
  have z : IsIntegral ℤ ((algebraMap ℚ K) (1/2:ℚ)) := by simpa using h
  obtain ⟨a,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.tower_bot (algebraMap ℚ K).injective z)
  rw [eq_div_iff (by norm_num),algebraMap_int_eq] at e
  change (a:ℚ)*2 = 1 at e
  have p : a*2 = 1 := by exact_mod_cast e
  omega

omit [NumberField K] in
lemma unit_iff {z : K} :
    z ∈ (1 : FractionalIdeal (RingOfIntegers K)⁰ K) ↔ IsIntegral ℤ z := by
  rw [mem_one_iff]
  exact ⟨by rintro ⟨w,rfl⟩;exact w.property, fun h => ⟨⟨z,h⟩,rfl⟩⟩

omit [NumberField K] in
lemma extend {S : Set K} {x y : K} (hx : x ∈ Submodule.span (RingOfIntegers K) S)
    (hy : ∀ t ∈ S, IsIntegral ℤ (y*t)) : IsIntegral ℤ (y*x) := by
  induction hx using Submodule.span_induction with
  | mem t ht => exact hy t ht
  | zero => rw [mul_zero];exact isIntegral_zero
  | add a b _ _ p q => rw [mul_add];exact p.add q
  | smul r a _ p =>
    rw [Algebra.smul_def,mul_left_comm]
    exact (show IsIntegral ℤ (algebraMap (RingOfIntegers K) K r) from r.property).mul p

theorem dual {S : Set K} (fg : (Submodule.span (RingOfIntegers K) S).FG) (x : K) :
    x ∈ Submodule.span (RingOfIntegers K) S ↔
      ∀ y : K, (∀ t ∈ S, IsIntegral ℤ (y*t)) → IsIntegral ℤ (y*x) := by
  refine ⟨fun h _ => extend h,?_⟩
  intro h
  let I : FractionalIdeal (RingOfIntegers K)⁰ K := ⟨_,isFractional_of_fg fg⟩
  have incl (t) (ht : t ∈ S) : t ∈ I := Submodule.subset_span ht
  change x ∈ I
  by_cases z : I = 0
  · rw [z,mem_zero_iff]
    by_contra ne
    apply half (K := K)
    have q := h ((1/2)/x) (fun t ht => by
      have u := incl t ht
      rw [z,mem_zero_iff] at u
      rw [u,mul_zero];exact isIntegral_zero)
    rwa [div_mul_cancel₀ _ ne] at q
  rw [← inv_inv I,mem_inv_iff (inv_ne_zero z)]
  intro y hy
  rw [mul_comm,unit_iff]
  exact h y fun t ht => unit_iff.mp ((mem_inv_iff z).mp hy t (incl t ht))

end MultiplierTest


theorem Conjectures.CenterManuscripts.SubringDualSeparation : (by
  classical
  exact let L := fun {K : Type} [Field K] [NumberField K] (s : Set K) => Submodule.span (NumberField.RingOfIntegers K) s; ∀ (K : Type) [Field K] [NumberField K], ∀ (s : Finset K) (x : K), (x ∈ L (↑s : Set K) ↔ (∀ y : K, (∀ t ∈ s, IsIntegral ℤ (y*t)) → IsIntegral ℤ (y*x)))) := by
  intro L K _ _ s x
  exact MultiplierTest.dual (S := ↑s) ⟨s,rfl⟩ x
