import Conjectures.Bsd.ClosureEcExistence.EcBuildEnv
import Conjectures.Bsd.ClosureEcExistence.EcCosTwist
import Conjectures.Bsd.ClosureEcExistence.EcFrozenEnvTransfer

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Existence blob 3cb6e24d29bc1eeb69a32125d95a879a1838f16c, positive branch.
-- The constructed original environment retains finite generators and period data,
-- allowing transfer to the frozen environment without extra hypotheses.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Existence

variable {a b : ℤ}

theorem frozen_positive (hd : 4*a^3 + 27*b^2 ≠ 0) {r : ℕ} (hr : 0 < r)
    (P : Fin r → Points a b ℚ) (hP : LinearIndependent ℤ P) :
    ∃ F : Conjectures.Bsd.SeedEc.Env, F.Matches (shortCurve a b) r := by
  obtain ⟨T,h⟩ := exists_fits hd
  let M := h.model
  let D := standard.curve (F:=ℚ) (smooth_char_zero hd)
  let i := algebraMap ℚ ℂ
  let s := (D.map M.curve i).comp (Steps.combine P)
  have inj : Function.Injective s :=
    (D.map_injective ..).comp (Steps.injective hP)
  have rat x : M.Rational (s x) := by
    intro g
    unfold s
    rw [AddMonoidHom.comp_apply]
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,← M.curve_x,D.x_map M.curve]
      exact map_ratCast ..
    · rw [Model.curve_y,M.auto_y,← M.curve_y,D.y_map M.curve]
      exact map_ratCast ..
  obtain ⟨E,ha,hb,rank,rad,gen,hgen,ho⟩ :=
    Model.env_tuned (rad := 1) hr one_ne_zero inj rat
  have hmatch : E.Matches (shortCurve a b) r := by
    refine ⟨.inr ⟨rank.symm,rad⟩, E.cos_twist ?_ ?_⟩
    · rw [rad,one_pow,one_mul]; exact ha
    · rw [rad,one_pow,one_mul]; exact hb
  obtain ⟨F,_,_,_,_,hF⟩ :=
    Conjectures.Bsd.SeedEc.Transfer.exists_frozenEnv (E := E) gen hgen ho
  exact ⟨F,hF _ _ hmatch⟩

end OAI.NumberTheory.RankCircuits.EC.Existence
