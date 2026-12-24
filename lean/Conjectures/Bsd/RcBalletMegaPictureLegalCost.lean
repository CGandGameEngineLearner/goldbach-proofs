import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Window

lemma gap_at_least_twice (e : Return) : 2 * logp e.p ≤ e.gap := by
  have hk : (1:ℝ) ≤ e.k := by exact_mod_cast e.hk
  have hp : 0 ≤ logp e.p := Real.log_nonneg (by exact_mod_cast e.p.property.one_lt.le)
  unfold Return.gap
  exact mul_le_mul_of_nonneg_right (by linarith) hp

theorem Conjectures.Bsd.RcBalletMegaPictureLegalCost : (
Conjectures.Bsd.RcBalletMega.Targets.AssemblyPictureLegalAndCost
) := by
  refine ⟨gap_at_least_twice,?_,?_,?_⟩
  · intro S d h
    have hx := S.big
    have hn : (1 : ℝ) ≤ d.N := by exact_mod_cast d.pos
    unfold SceneTarget
    split
    · next hr =>
        linarith [(h.rank hr).1]
    · have he : S.X^12 ≤ Real.exp (100*S.X) := by
        calc
          _ ≤ (Real.exp S.X)^12 := pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp S.X]) _
          _ = Real.exp (12*S.X) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le hn)
  · intro S d
    unfold SceneTarget
    split
    · norm_num
    · exact Real.one_le_exp (by linarith [S.big])
  · intro I A P i j h k x hx hy
    have hi := P.inside i
    have hj := P.inside j
    have hg := gap_at_least_twice P.e
    have he := P.span
    have same : h = k := by
      cases h <;> cases k <;> try rfl
      all_goals
        simp [Cell.box,width] at hx hy
        linarith
    subst k
    refine ⟨?_,rfl⟩
    by_contra hne
    have ha := P.apart i j hne
    rcases lt_abs.mp ha with a|a <;> cases h <;>
      simp [Cell.box,width] at hx hy <;> linarith

