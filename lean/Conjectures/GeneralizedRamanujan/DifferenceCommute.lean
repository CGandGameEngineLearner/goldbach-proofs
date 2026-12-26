import Mathlib

theorem Conjectures.GeneralizedRamanujan.DifferenceCommute : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V) (x y : ℂ) (j k : ℕ), Commute A B → Commute ((A-x • 1)^j) ((B-y • 1)^k)) := by
  intro V _ _ A B x y j k h
  rw [← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Module.End ℂ V) x,
    ← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Module.End ℂ V) y]
  have hx : Commute (A - algebraMap ℂ (Module.End ℂ V) x) B :=
    h.sub_left (Algebra.commute_algebraMap_left x B)
  have hxy : Commute (A - algebraMap ℂ (Module.End ℂ V) x)
      (B - algebraMap ℂ (Module.End ℂ V) y) :=
    hx.sub_right (Algebra.commute_algebraMap_right y (A - algebraMap ℂ (Module.End ℂ V) x))
  exact hxy.pow_pow j k
