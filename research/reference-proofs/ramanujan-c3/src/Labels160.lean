import SpectralTests160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W] (P : WeylAction r W)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def LabelLifts (s : Finset I) (T : I → End ℂ E) (b : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (σ : J → SatTorus r → ℂ) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (n : ℕ) (x : Fin n → H) (T' : I → End ℂ H) (U' : J → End ℂ H)
    (v : Fin n → I → ℂ) (y : Fin n → SatTorus r),
    Orthogonal Finset.univ x ∧ EigenOn s Finset.univ x T' v ∧
    EigenOn t Finset.univ x U' (fun a j => σ j (y a)) ∧
    Nonempty (BatchLift s T b T' (∑ a, x a)) ∧ Nonempty (BatchLift t U z U' (∑ a, x a)) ∧
    ∀ a, x a ≠ 0 → P.Stable (y a) ∧ (P.Good O (y a) → ∃ c ∈ target, ∀ i ∈ s, v a i = c i)

omit [Fintype W] in
theorem lifts_of_labels {s : Finset I} {T : I → End ℂ E} {b : E}
    {t : Finset J} {U : J → End ℂ L} {z : L}
    {σ : J → SatTorus r → ℂ} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (h : LabelLifts P s T b t U z σ O target) :
    Lifts s T b t U z (P.admitted t σ O) target := by
  obtain ⟨H,_,_,n,x,T',U',v,y,ho,hv,hw,hb,hz,he⟩ := h
  refine ⟨H,_,_,n,x,T',U',v,fun a j => σ j (y a),ho,hv,hw,hb,hz,?_⟩
  intro a ha hg
  exact (he a ha).2 (hg (y a) (he a ha).1 (fun _ _ => rfl))

#print axioms lifts_of_labels
