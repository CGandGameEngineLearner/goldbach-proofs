import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix

namespace AxisCopies

def copyAt {a : ℕ} (i : Fin a) (n : ℕ) : Post a :=
  ⟨a * (2*n) + i.val, (i, 2*n)⟩

lemma cell {a : ℕ} (i : Fin a) (n : ℕ) {k : ℕ} (hk : k ∈ (copyAt i n).fr.axes) :
    8 * (a * (2*n) + i.val) ≤ k ∧ k ≤ 8 * (a * (2*n) + i.val) + 8 := by
  simp only [Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hk
  rcases hk with h|⟨l,hl,j,_,hj⟩
  · rw [h]; simp [copyAt,xi]
  · subst l; rw [←hj]; simp only [copyAt,mu]; omega

lemma separated {a : ℕ} (i : Fin a) {n m : ℕ} (lt : n < m) :
    (copyAt i n).Twin (copyAt i m) := by
  refine ⟨⟨Finset.disjoint_left.mpr ?_⟩,rfl⟩
  intro k hx hy
  have a1 : 0 < a := Nat.zero_lt_of_lt i.isLt
  have aa : a * (2*n+2) ≤ a * (2*m) := Nat.mul_le_mul_left a (by omega)
  rw [Nat.mul_add] at aa
  have h1 := (cell i n hx).2
  have h2 := (cell i m hy).1
  omega

lemma five {a : ℕ} (i : Fin a) :
    List.Pairwise Post.Twin [copyAt i 1, startPost i, copyAt i 2, copyAt i 3, copyAt i 4] := by
  have h0 : copyAt i 0 = startPost i := by simp [copyAt,startPost]
  rw [←h0]
  have h10 : (copyAt i 1).Twin (copyAt i 0) := by
    have h := separated i (n:=0) (m:=1) (by decide)
    exact ⟨⟨h.apart.disj.symm⟩,rfl⟩
  simp [List.pairwise_cons]
  repeat' apply And.intro
  all_goals first | exact h10 | (apply separated i; decide)
end AxisCopies

theorem Conjectures.Bsd.ClosureMegaC15Stage : (∀ [Conjectures.Bsd.MegaC14C15.Mix.RestorationThm] [Conjectures.Bsd.MegaC14C15.Mix.ReturnsThm] [Conjectures.Bsd.MegaC14C15.Mix.PropagationThm] [Conjectures.Bsd.MegaC14C15.Mix.ComparisonThm] [Conjectures.Bsd.MegaC14C15.Mix.SupportThm] [Conjectures.Bsd.MegaC14C15.Mix.Independence], Conjectures.Bsd.MegaC14C15.C15.Stage) := by
  intro _ _ _ _ _ _
  constructor
  intro T _ _ _ W _ _ _ Ps _ a gs hd bm M core _ _ _ cfg
  apply Independence.independent gs hd bm M cfg.pos
  let _ : Mix.Laws M := core.toLaws
  let _ : Mix.Action M gs := core.toAction
  let _ : Mix.Restores M := RestorationThm.restores gs M cfg.scalars
  obtain ⟨p,hp⟩ := Ps.exists_mem
  obtain ⟨D,hd'⟩ := ComparisonThm.comparison Ps gs hd bm M cfg
  obtain ⟨E,he⟩ := PropagationThm.propagates gs M
  intro R₀
  let C : ℝ := max (max R₀ D) (max E (200 * (a : ℝ)))
  obtain ⟨R,hr,c,hc⟩ := ReturnsThm.simultaneous gs hd bm M cfg hp C
    (fun i => AxisCopies.copyAt i 1) (fun _ => rfl)
  have hdR : D ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr.le
  have heR : E ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr.le
  have haC : 200 * (a : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have rp : 0 < R := lt_of_le_of_lt (le_trans (show 0 ≤ 200 * (a : ℝ) by positivity) haC) hr
  refine ⟨R,le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr.le,?_⟩
  intro i
  obtain ⟨size,ret⟩ := hc i
  refine ⟨(c i : ℚ),?_,?_⟩
  · rw [Rat.cast_intCast]
    exact le_trans (mul_le_mul_of_nonneg_right haC rp.le) size.le
  · have ht := AxisCopies.separated i (n:=3) (m:=4) (by decide)
    have pr := he R heR (W.place_weight (some p)) (W.extended (some p))
      (AxisCopies.five i) ret
    exact SupportThm.support Ps gs hd bm M cfg rp ht.apart
      (hd' R hdR p hp (c i) ht) pr
