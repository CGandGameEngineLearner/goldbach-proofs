import Mathlib

theorem Conjectures.GeneralizedRamanujan.PreserveLeg : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V) (v : V) (x y : ℂ) (j k : ℕ), Commute A B → ((B-y • 1)^k) v=0 → ((B-y • 1)^k) (((A-x • 1)^j) v)=0) := by
  classical
  intro V _ _ A B v x y j k hAB hv
  have hA : Commute A (B - y • (1 : Module.End ℂ V)) :=
    hAB.sub_right ((Commute.one_right A).smul_right y)
  have hx : Commute (x • (1 : Module.End ℂ V)) (B - y • (1 : Module.End ℂ V)) :=
    ((Commute.one_left B).smul_left x).sub_right
      ((Commute.one_right (x • (1 : Module.End ℂ V))).smul_right y)
  have hAB' : Commute (A - x • (1 : Module.End ℂ V)) (B - y • (1 : Module.End ℂ V)) :=
    hA.sub_left hx
  have hpow : Commute ((A - x • (1 : Module.End ℂ V)) ^ j)
      ((B - y • (1 : Module.End ℂ V)) ^ k) :=
    (hAB'.pow_left j).pow_right k
  have hmul : ((B - y • (1 : Module.End ℂ V)) ^ k) * ((A - x • (1 : Module.End ℂ V)) ^ j) =
      ((A - x • (1 : Module.End ℂ V)) ^ j) * ((B - y • (1 : Module.End ℂ V)) ^ k) :=
    hpow.symm.eq
  rw [← Module.End.mul_apply, hmul, Module.End.mul_apply, hv]
  simp
