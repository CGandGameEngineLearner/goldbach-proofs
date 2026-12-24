import Conjectures.Bsd.ClosureDotPort02.HwSpectralSeries
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_RankCircuits_Spectral_Coupons

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   Spectral/Color 1b345d67562cd3e03929013d8b23373fd24cb4cc, lines 11–26 and 44–64.
   Exact graded coupon and its zero-dew unary producer. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env} {X C : Type*}

def dewCell (J : Job E) (s : X → Grid J.d) :=
  cell (fun x => E.T.zeta ((s x).val + J.b))

/-- A graded coupon with colors. -/
def ColoredDraw (J : Job E) (c : X → C) (s t : X → Grid J.d)
    (d e m n : ℕ) (u : X → J.K) : Prop :=
  ∃ a b, Draw (J.incl ∘ u)
    (series E.T d a (fun x => (s x).val.up) *
      series E.T e b (fun x => (t x).val.up) * pull c ⊤)
    (dewCell J s ⊔ dewCell J t) m n

theorem ColoredDraw.unary {J : Job E} {s : X → Grid J.d}
    {d : ℕ} {a : Z} {u : X → J.K}
    (h : Below (cell (J.incl ∘ u)) (series E.T d a (fun x => (s x).val.up)))
    (c : X → C) (t : X → Grid J.d) :
    ColoredDraw J c s t d 0 0 0 u := by
  refine ⟨a, 0, Draw.zero_zero.mpr (h.trans (Below.of_le ?_))⟩
  rw [Nat.cast_zero, series_zero,mul_one]
  exact le_trans (mul_one _).symm.le (mul_le_mul' le_rfl ((map_one (pull c)).symm.le.trans
    (pull_mono _ le_top)))

theorem Test.draw_smul {J : Job E} (T : Test J) (c : X → C) (s t : X → Grid J.d)
    (a : ℤ) :
    ColoredDraw J c s t (2*a.natAbs^2) 0 0 0 (T.read ∘ (a • s)) := by
  have read := T.reads (a • s) (fun x => a • (s x).val.up) (fun x => by rw [map_zsmul,pr_up]; rfl)
  apply ColoredDraw.unary (a := a • T.label)
  have cast : ((2*a.natAbs^2:ℕ) : ℤ) = a^2*2 := by simp [mul_comm]
  rw [cast]
  apply (read.below).trans (Below.of_le ?_)
  intro v hv
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hv
  exact mem_series_of (hf.pull a) _

end OAI.NumberTheory.RankCircuits.Spectral
