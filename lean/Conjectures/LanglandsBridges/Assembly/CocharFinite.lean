import Mathlib

namespace V1Assembly

theorem cocharFinite {D : Type} [Group D] [Finite D] (g : ℂˣ →* D) (x : ℂˣ) :
    g x = 1 := by
  have hd : 0 < Nat.card D := Nat.card_pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hd
  have hne : a ≠ 0 := by
    intro e
    rw [e, zero_pow hd.ne'] at ha
    exact x.ne_zero ha.symm
  have h : (Units.mk0 a hne) ^ Nat.card D = x := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using ha
  rw [← h, map_pow, pow_card_eq_one']

theorem cocharComponent {B : Type*} [Group B] {D : Type} [Group D] [Finite D]
    (θ : B →* D) (μ : ℂˣ →* B) (x : ℂˣ) : θ (μ x) = 1 :=
  cocharFinite (θ.comp μ) x

#print axioms cocharFinite
#print axioms cocharComponent

end V1Assembly
