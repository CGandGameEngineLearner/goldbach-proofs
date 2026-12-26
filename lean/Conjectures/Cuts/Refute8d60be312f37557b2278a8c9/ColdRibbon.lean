import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Sample2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Scores2
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B04

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromColdRibbon

noncomputable section
namespace Conjectures.Bsd.BookModel.Stamp

open Filter
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical Topology

variable {K : Type} [Field K] [ScoreAPI] [WidthAPI]

private theorem quote_direct_empty {C : Tariff K} [C.Full] (na : ¬ C.arch)
    (P : Price Site C) {D : Decor Empty} {L : Layout Empty} (g : Card K D L)
    (part : Bool → Matrix (D.Let L) g.X K) {sites : Finset Plane}
    (hne : sites.Nonempty) (h : g.Split sites (part true) (part false)) :
    D.quote P g = soft (width sites) (fun b => D.quote P (g.set (part b))) := by
  let V := ((D.view L).prod g.view).map (cloud 1)
  have hv : V.Separates := ((D.view_sep L).prod g.sep).map _
  have hs : V.Score (g.s ∘ Prod.snd) := (D.asGen g).hs.map _
  have supp : V.supp ⊆ ↑(sites.image (cloud 1)) := by
    intro a ha
    simp only [V, View.supp_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
    rcases View.supp_prod (D.view L) g.view hp with hd | hg
    · obtain ⟨i, _⟩ := Set.mem_iUnion.mp (View.supp_pi _ hd)
      exact (L.tag i).elim
    · exact h.supp hg
  let T (b : Bool) : D.Let L × g.X → K := fun x => part b x.1 x.2
  have total : ∑ b, T b = g.tensor := by
    rw [Fintype.sum_bool]
    funext x
    change part true x.1 x.2 + part false x.1 x.2 = g.T x.1 x.2
    rw [h.total, Matrix.add_apply]
  have disjoint : ∀ a ∈ sites.image (cloud 1), ∀ b c x y,
      V.rel a x y → T b x ≠ 0 → T c y ≠ 0 → b = c := by
    intro a ha b c x y rel hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have hxy : g.view.rel p x.2 y.2 := (rel p rfl).2
    cases b <;> cases c
    · rfl
    · exact (h.disjoint p hp y.1 x.1 y.2 x.2 hy hx (g.view.symm hxy)).elim
    · exact (h.disjoint p hp x.1 y.1 x.2 y.2 hx hy hxy).elim
    · rfl
  have eq := P.score_direct hv hs (hne.image (cloud 1)) supp T disjoint
  rw [total, width_cloud, abs_one, one_mul, show C.c = 0 from ite_eq_right na, add_zero] at eq
  exact eq

theorem Spec.raw_direct_empty [CharZero K] {I : Type 1} {S : Setup K I}
    (s : Spec S) (D : Decor Empty) {J : ℝ} (_hJ : 0 < J) : (s.raw D).Direct J := by
  intro L g A B sites w _ good lim
  let part (b : Bool) (i : I) := if b then A i else B i
  let price (t : S.Pair) (b : Bool) := D.quote t.2 ((g t.1).set (part b t.1))
  have eq : (s.raw D).val g =
      Money.bill s.u (fun t => soft (width (sites t.1)) (price t)) := by
    change Money.bill s.u (fun t => D.quote t.2 (g t.1)) = _
    apply Money.bill_congr
    filter_upwards [s.eventually_fst.mpr good] with t ht
    exact quote_direct_empty (D := D) (L := L) (S.na t.1) t.2 (g t.1)
      (fun b => part b t.1) (sites := sites t.1) ⟨0, ht.1⟩ ht.2.2
  have fst : Tendsto (Sigma.fst : S.Pair → I) s.u S.u := by
    rw [← s.map]
    exact le_rfl
  have hw : Tendsto (fun t : S.Pair => width (sites t.1)) s.u (𝓝 w) := lim.comp fst
  have hn : ∀ᶠ t : S.Pair in s.u, 0 ≤ width (sites t.1) :=
    Eventually.of_forall fun _ => width_nonneg _
  refine eq.trans ((Money.bill_soft hn hw price).trans ?_)
  congr 1
  funext b
  cases b <;> rfl

end Conjectures.Bsd.BookModel.Stamp

end
end FromColdRibbon
