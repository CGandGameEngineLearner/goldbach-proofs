import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Nat.Find

namespace LanglandsBCKit.LocalInterfaces

/-! Reduction of a correspondence to minimal conductors. The comparison
is made on all twists of a minimal representative. No choice of representatives,
compatibility of choices or freedom of the twisting action is required. -/

noncomputable section
namespace LanglandsBCLocal.Orbit

variable {H X Y T : Type*} [Group H]
  (A : H →* Equiv.Perm X) (f : X → T) (c : T → ℕ)

def tests (x : X) (χ : H) : T := f (A χ x)

def Minimal (x : X) : Prop := ∀ χ : H, c (f x) ≤ c (tests A f x χ)

def Converse : Prop :=
  ∀ x x', Minimal A f c x → Minimal A f c x' → tests A f x = tests A f x' → x = x'

theorem minimum (x : X) : ∃ χ : H, Minimal A f c (A χ x) := by
  classical
  have h : ∃ n : ℕ, ∃ χ : H, c (tests A f x χ) = n := ⟨_, 1, rfl⟩
  obtain ⟨χ, hχ⟩ := Nat.find_spec h
  refine ⟨χ, fun ψ => ?_⟩
  change c (tests A f x χ) ≤ c (f (A ψ (A χ x)))
  rw [hχ, ← Equiv.Perm.mul_apply, ← map_mul]
  exact Nat.find_min' h ⟨ψ * χ, rfl⟩

variable (B : H →* Equiv.Perm Y) (g : Y → T)

def Covers : Prop :=
  ∀ x, Minimal A f c x → ∃ y, tests A f x = tests B g y

variable {A f c B g} {x : X} {y : Y}

theorem twistTests (h : tests A f x = tests B g y) (χ : H) :
    tests A f (A χ x) = tests B g (B χ y) := by
  funext ψ
  simpa only [tests, map_mul, Equiv.Perm.mul_apply] using congrFun h (ψ * χ)

theorem value (h : tests A f x = tests B g y) : f x = g y := by
  simpa only [tests, map_one, Equiv.Perm.one_apply] using congrFun h 1

theorem minimalTransport (h : tests A f x = tests B g y) (hx : Minimal A f c x) :
    Minimal B g c y := by
  intro χ
  rw [← value h, ← h]
  exact hx χ

theorem separates (sep : Converse A f c) : Function.Injective (tests A f) := by
  intro x z h
  obtain ⟨χ, hχ⟩ := minimum A f c x
  have ht := twistTests h χ
  exact (A χ).injective (sep _ _ hχ (minimalTransport ht hχ) ht)

theorem extend (cover : Covers A f c B g) (x : X) : ∃ y, tests A f x = tests B g y := by
  obtain ⟨χ, hχ⟩ := minimum A f c x
  obtain ⟨y, h⟩ := cover _ hχ
  refine ⟨B χ⁻¹ y, ?_⟩
  simpa only [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Equiv.Perm.one_apply] using twistTests h χ⁻¹

def Compatible (A : H →* Equiv.Perm X) (f : X → T) (B : H →* Equiv.Perm Y)
    (g : Y → T) (e : X ≃ Y) : Prop :=
  (∀ x, f x = g (e x)) ∧ ∀ χ x, e (A χ x) = B χ (e x)

theorem compatibleTests {e : X ≃ Y} (h : Compatible A f B g e) (x : X) :
    tests A f x = tests B g (e x) := by
  funext χ
  rw [tests, tests, h.1, h.2]

theorem correspondence (left : Converse A f c) (right : Converse B g c)
    (forward : Covers A f c B g) (backward : Covers B g c A f) :
    ∃! e : X ≃ Y, Compatible A f B g e := by
  choose k hk using extend forward
  have inj : Function.Injective k := by
    intro x z h
    apply separates left
    rw [hk, hk z, h]
  have sur : Function.Surjective k := by
    intro y
    obtain ⟨x, hx⟩ := extend backward y
    exact ⟨x, separates right ((hk x).symm.trans hx.symm)⟩
  refine ⟨Equiv.ofBijective k ⟨inj, sur⟩,
    ⟨fun x => value (hk x), fun χ x => ?_⟩, fun e he => ?_⟩
  · exact separates right ((hk (A χ x)).symm.trans (twistTests (hk x) χ))
  · exact Equiv.ext fun x => separates right ((compatibleTests he x).symm.trans (hk x))

end LanglandsBCLocal.Orbit
end

end LanglandsBCKit.LocalInterfaces
