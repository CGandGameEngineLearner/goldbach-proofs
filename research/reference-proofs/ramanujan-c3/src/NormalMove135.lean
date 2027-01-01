import WeightReflection135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {g : GLPoints m ℂ}
    {A : Weight r →+ Weight r} (hi : Function.Involutive A)
    (he : ∀ t, ∃ s, g * T.t t * g⁻¹ = T.t s ∧ ∀ x, wtEval (A x) t = wtEval x s)

include hi he in
theorem move_normal_weight (hU : U ≤ neutral B) (hn : NormalIn U L) (hg : g ∈ L) (x : Weight r)
    (hx : Positive T U x) : Positive T U (A x) := by
  obtain ⟨f,hf⟩ := hx
  have h0 : A x ≠ 0 := fun h => hf.1 (hi.injective (h.trans (map_zero A).symm))
  refine ⟨reflectedLine g f,h0,?_,?_,?_,reflected_polynomial (root_enlarge hU hf) g,?_,?_⟩
  · simp [reflectedLine,hf.2.1]
  · intro y z
    unfold reflectedLine
    rw [hf.2.2.1]
    group
  · intro z
    have h := hn.2 g⁻¹ (L.inv_mem hg) (f z) (hf.2.2.2.1 z)
    rw [inv_inv] at h
    exact h
  · obtain ⟨p,hp⟩ := hf.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g f z * g⁻¹ = f z by
      unfold reflectedLine; group,hp]
  · intro t y
    obtain ⟨s,es,hs⟩ := he t
    unfold reflectedLine
    rw [hs,← hf.2.2.2.2.2.2,← es]
    group

#print axioms move_normal_weight
