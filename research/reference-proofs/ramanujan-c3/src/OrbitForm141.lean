import LiftAverage141
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

variable (C : PinnedAction D) (H : Matrix (Fin m) (Fin m) ℂ)

structure OrbitForm : Prop where
  pos : H.PosDef
  torus : ∀ t, (matrixOf E (D.target.t t))ᴴ * H = H * matrixOf E (D.target.t (barT t))
  roots : ∀ (b : Weight r) (u : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b u →
    ∀ z, ∃ (w : ℂ → GLPoints m ℂ) (y : ℂ), RootMap D.target (neutral B) (-b) w ∧
      ∀ g, (matrixOf E (dualConj (B := B) (C.lift g) (u z)))ᴴ * H =
        H * matrixOf E (dualConj (B := B) (C.lift g) (w y))

theorem torus_pair (h : OrbitForm E C H) (t : SplitPoints r ℂ) :
    (matrixOf E (D.target.t t))ᴴ * pulled E C H =
      pulled E C H * matrixOf E (D.target.t (barT t)) := by
  apply pulled_pair
  intro g
  obtain ⟨s,he,hf⟩ := torus_transport C g t
  rw [he,hf]
  exact h.torus s

theorem compact_of_form (h : OrbitForm E C H) : CompactPinning C := by
  obtain ⟨P,hp⟩ := gram_factor _ (pulled_pos E C H h.pos)
  refine ⟨E.trans (coordChange P),?_,?_,?_⟩
  · intro g
    exact change_pair _ _ _ _ hp (pulled_lift E C H g)
  · intro t
    exact ⟨barT t,change_pair _ _ _ _ hp (torus_pair E C H h t)⟩
  intro b u hu z
  obtain ⟨w,y,hw,he⟩ := h.roots b u hu z
  exact ⟨w,y,hw,change_pair _ _ _ _ hp (pulled_pair E C H _ _ he)⟩

#print axioms compact_of_form
