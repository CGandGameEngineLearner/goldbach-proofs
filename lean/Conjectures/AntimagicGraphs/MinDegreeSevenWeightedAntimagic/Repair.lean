import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Demands
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.ResidueSolve
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.FlexSide

namespace WAM.CutWitness.Reserved
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma shift_choice (a b : ZMod 3) : ∃ t : ZMod 3, a + t ≠ 0 ∧ b - t ≠ 0 := by
  exact (by decide : ∀ u v : ZMod 3, ∃ t : ZMod 3, u + t ≠ 0 ∧ v - t ≠ 0) a b

lemma shift_pair (w : V → ℤ) (adj : Bool) (ξ : R.H → ZMod 3)
    (x y : C.X) (hne : y ≠ x) (hs : R.Same x y) :
    ∃ ζ : R.H → ZMod 3,
      (∑ i, ζ i) = ∑ i, ξ i ∧
      R.initial w adj ζ x ≠ 0 ∧ R.initial w adj ζ y ≠ 0 ∧
      ∀ v : V, v ≠ x → v ≠ y → R.initial w adj ζ v = R.initial w adj ξ v := by
  obtain ⟨t, ht, ht'⟩ := shift_choice (R.initial w adj ξ x) (R.initial w adj ξ y)
  let d : V → ZMod 3 := fun v => (if v = (x : V) then t else 0) -
    (if v = (y : V) then t else 0)
  have hd : ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c →
      (∑ v, h v * d v) = c * 0 := by
    intro h c hr
    simp only [d, mul_sub, mul_ite, mul_zero, sum_sub_distrib]
    simp [hs h c hr]
  obtain ⟨ρ, hρ, hval⟩ := R.solve d 0 hd
  let ζ := fun i => ξ i + ρ i
  have he (v : V) : R.initial w adj ζ v = R.initial w adj ξ v + d v := by
    unfold initial
    simp only [ζ, mul_add, sum_add_distrib, hval]
    ac_rfl
  have hv : (y : V) ≠ (x : V) := fun h => hne (Subtype.ext h)
  refine ⟨ζ, by dsimp only [ζ]; rw [sum_add_distrib, hρ]; simp, ?_, ?_, ?_⟩
  · rw [he]
    simpa [d, Ne.symm hv] using ht
  · rw [he]
    simpa [d, hv, sub_eq_add_neg] using ht'
  · intro v hx hy
    rw [he]
    simp [d, hx, hy]

lemma repair_twins (w : V → ℤ) (adj : Bool) (z : V → ZMod 3)
    (A B : Finset C.X)
    (h : ∃ ξ : R.H → ZMod 3, (∑ i, ξ i) = R.total ∧
      ∀ v, ¬R.Slack A B v → R.initial w adj ξ v = z v)
    (S : Finset C.X) :
    ∃ ξ : R.H → ZMod 3, (∑ i, ξ i) = R.total ∧
      (∀ v, ¬R.Slack A B v → R.initial w adj ξ v = z v) ∧
      ∀ x ∈ S, R.Twin x → R.initial w adj ξ x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨ξ, hξ, hz⟩ := h
    exact ⟨ξ, hξ, hz, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨ξ, hξ, hz, hg⟩ := ih
    by_cases hgood : R.Twin x → R.initial w adj ξ x ≠ 0
    · refine ⟨ξ, hξ, hz, ?_⟩
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hgood
      · exact hg v hv
    push Not at hgood
    have htx := hgood.1
    obtain ⟨y, hne, hs, hy0, hy'⟩ := htx.2.2
    have hty : R.Twin y :=
      ⟨hy0, hy', x, Ne.symm hne, (fun h c hr => (hs h c hr).symm), htx.1, htx.2.1⟩
    obtain ⟨ζ, hζ, hx, hy, he⟩ := R.shift_pair w adj ξ x y hne hs
    refine ⟨ζ, hζ.trans hξ, ?_, ?_⟩
    · intro v hn
      have hvx : v ≠ x := fun h => hn (.inl ⟨x, h.symm, .inr htx⟩)
      have hvy : v ≠ y := fun h => hn (.inl ⟨y, h.symm, .inr hty⟩)
      exact (he v hvx hvy).trans (hz v hn)
    · intro v hv ht
      by_cases h1 : v = x
      · subst v; exact hx
      by_cases h2 : v = y
      · subst v; exact hy
      rw [he v (fun e => h1 (Subtype.ext e)) (fun e => h2 (Subtype.ext e))]
      exact hg _ ((mem_insert.mp hv).resolve_left h1) ht

lemma slack_x {A B : Finset C.X} (x : C.X) (h : R.Slack A B x) :
    (x ∉ A ∧ x ∉ B ∧ p ≠ some x) ∨ R.Twin x := by
  rcases h with ⟨z, he, hz⟩ | ⟨y, he, -⟩
  · exact Subtype.ext he ▸ hz
  · exact (xy_ne C x y he.symm).elim

lemma not_slack_matched (A B : Finset C.X) (x : C.X) :
    ¬ R.Slack A B (C.m x) := by
  rintro (⟨z, he, -⟩ | ⟨y, he, hn⟩)
  · exact xy_ne C z (C.m x) he
  · exact hn ⟨x, (Subtype.ext he).symm⟩

theorem ready_of_demands (w : V → ℤ) {W : Finset C.X} (P : R.ctrl.Roots W)
    (h : R.Demands w P.A P.B) : R.Ready w P.A P.B := by
  obtain ⟨adj, α, z, hA, hB, hM, hp, hs⟩ := h
  obtain ⟨ξ, hξ, hval⟩ := R.solve_free (fun v => z v - R.weight w adj v) R.total
    (R.Slack P.A P.B) hs
  have he : ∀ v, ¬ R.Slack P.A P.B v → R.initial w adj ξ v = z v := by
    intro v hv
    rw [initial, hval v hv]
    abel
  obtain ⟨ζ, hζ, hz, ht⟩ :=
    R.repair_twins w adj z P.A P.B ⟨ξ, hξ, he⟩ univ
  refine ⟨adj, α, ζ, hζ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (hz x ?_).trans (hA x hx)
    intro hn
    rcases R.slack_x x hn with hn | hn
    · exact hn.1 hx
    · have h0 := hn.1
      have h1 := P.A_pos hx
      omega
  · intro x hx
    by_cases htx : R.Twin x
    · exact ht x (mem_univ _) htx
    have hn : ¬ R.Slack P.A P.B x :=
      fun h => ((R.slack_x x h).resolve_right htx).2.1 hx
    rw [hz x hn]
    exact hB x hx
  · intro x hn
    exact (hz _ (R.not_slack_matched _ _ x)).trans ((hM x).resolve_right hn)
  · intro x heq
    have hn : ¬ R.Slack P.A P.B x := by
      intro hx
      rcases R.slack_x x hx with h' | h'
      · exact h'.2.2 heq
      · exact h'.2.1 heq
    rw [hz x hn]
    exact hp x heq

end WAM.CutWitness.Reserved
