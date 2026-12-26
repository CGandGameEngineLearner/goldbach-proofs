import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.ApplyAux
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Perm

/-! Label the unreserved edges while preserving the root constraints
and sign the controls. See Deng and Yu, arXiv:2612.08507, Section 4, Step 2. -/
namespace WAM.CutWitness.Reserved

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

/-- Right hand side of the equality constraints, supported on the
designated center if one exists. -/
def applyTarget (C : CutWitness G) (p : Option C.X) (α : ZMod 3) (v : V) : ZMod 3 :=
  if h : v ∈ C.X then (if p = some ⟨v, h⟩ then α else 0) else 0

lemma applyTarget_X (α : ZMod 3) (x : C.X) :
    applyTarget C p α x = if p = some x then α else 0 := by
  simp [applyTarget, x.property]

lemma applyTarget_Y (α : ZMod 3) (y : C.Y) : applyTarget C p α y = 0 := by
  simp [applyTarget, apply_not_X]

lemma apply_checks {W : Finset C.X} (P : R.ctrl.Roots W) (α : ZMod 3) (z : V → ZMod 3) :
    ((∀ v ∈ R.equations P.A, z v - applyTarget C p α v = 0) ∧
      (∀ v ∈ R.tests P.B, z v - applyTarget C p α v ≠ 0)) ↔
    ((∀ x ∈ P.A, z x = 0) ∧ (∀ x ∈ P.B, p ≠ some x → z x ≠ 0) ∧
      (∀ x, p ≠ some x → z (C.m x) = 0) ∧ (∀ x, p = some x → z x = α)) := by
  have ha (x : C.X) (hx : x ∈ P.A) : p ≠ some x := by
    intro he
    have := P.A_pos hx
    rw [R.apply_iso he] at this
    contradiction
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have h := he x (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ hx)))))
      simpa [applyTarget_X, ha x hx] using h
    · intro x hx hp
      have h := hn x (mem_image_of_mem _ (mem_filter.mpr ⟨hx, hp⟩))
      simpa [applyTarget_X, hp] using h
    · intro x hp
      have h := he (C.m x) (mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, hp⟩))))))
      simpa [applyTarget_Y] using h
    · intro x hp
      have h := he x (mem_union.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, hp⟩))))
      simpa [applyTarget_X, hp, sub_eq_zero] using h
  · rintro ⟨hA, hB, hM, hP⟩
    constructor
    · intro v hv
      simp only [equations, mem_union, mem_image, mem_filter] at hv
      rcases hv with (⟨x, hx, rfl⟩|⟨x, ⟨_, hx⟩, rfl⟩)|⟨x, ⟨_, hx⟩, rfl⟩
      · simp [applyTarget_X, hA x hx, ha x hx]
      · simp [applyTarget_Y, hM x hx]
      · simp [applyTarget_X, hP x hx, hx]
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      obtain ⟨hb, hx⟩ := mem_filter.mp hx
      simpa [applyTarget_X, hx] using hB x hb hx

theorem apply_ready (hd : ∀ v, 7 ≤ G.degree v) (hy : C.Y.Nonempty) (hp : C.designateOk p)
    (w : V → ℤ) {W : Finset C.X} (P : R.ctrl.Roots W) (h : R.Ready w P.A P.B) :
    ∃ (adj : Bool) (l : R.H → ℕ) (s : C.Y → ZMod 3), R.Conditions w adj l s := by
  obtain ⟨adj, α, ξ, hsum, hA, hB, hM, hP⟩ := h
  have hj (x : C.X) : R.ctrl.deg x + 3 ≤ G.degree (x : V) := by
    change C.dj R.a R.b x + 3 ≤ _
    have := R.jbound x
    have := hd x
    omega
  have hb := P.budget (fun x => G.degree (x : V)) (fun x => hd x) hj
  simp only [Fintype.card_coe] at hb
  obtain ⟨hcost, hend⟩ := R.budget hd hy P.A P.B (fun _ he => P.B_iso (R.apply_iso he)) hb
  let w' := fun v => R.weight w adj v - applyTarget C p α v
  have heq (ζ : R.H → ZMod 3) (v : V) :
      w' v + ∑ i, R.coeff v i * ζ i = R.initial w adj ζ v - applyTarget C p α v := by
    unfold initial w'
    abel
  have hchecks := (R.apply_checks P α (R.initial w adj ξ)).mpr
    ⟨hA, fun x hx _ => hB x hx, hM, fun x he => (hP x he).1⟩
  obtain ⟨l, hl, he, hn⟩ := perm_residues (R.equations P.A) (R.tests P.B)
    R.coeff w' (3*C.Y.card) ξ hsum
    (fun v hv => (heq ξ v).trans (hchecks.1 v hv))
    (fun v hv => by rw [heq]; exact hchecks.2 v hv) hcost hend
  let ζ : R.H → ZMod 3 := fun i => l i
  let z := R.initial w adj ζ
  have hgood := (R.apply_checks P α z).mp
    ⟨fun v hv => (heq ζ v).symm.trans (he v hv),
     fun v hv => by rw [← show w' v + ∑ i, R.coeff v i * ζ i =
       z v - applyTarget C p α v from heq ζ v]; exact hn v hv⟩
  obtain ⟨ha, hne, hm, hx⟩ := hgood
  have hnz (x : C.X) (hb : x ∈ P.B) : z x ≠ 0 := by
    by_cases hdg : p = some x
    · rw [hx x hdg]
      exact (hP x hdg).2.1
    exact hne x hb hdg
  obtain ⟨s, hs, hscore⟩ := P.sign (fun x => z x) ha hnz
  refine ⟨adj, l, s, ?_⟩
  unfold Conditions
  simp only [R.apply_partial_cast]
  refine ⟨by simpa only [Fintype.card_coe] using hl, hs, hscore, hm, ?_⟩
  intro x hdg
  change R.ctrl.score (fun i => z i) s x ≠ z (C.m x)
  have hy' : z (C.m x) = R.total + ∑ y : C.Y, (w y : ZMod 3) :=
    R.apply_exception hp w adj l hl hm x hdg
  rw [Controls.score, R.apply_hit hdg, sum_empty, add_zero, hx x hdg, hy']
  exact (hP x hdg).2.2

end WAM.CutWitness.Reserved
