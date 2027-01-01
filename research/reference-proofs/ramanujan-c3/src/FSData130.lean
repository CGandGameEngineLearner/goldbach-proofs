import V1Equiv130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

abbrev LeviFSAt :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X), SquareIntegrableModCenter τ → p.weil →* K.frame.G

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

def ReadsFS : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ)
    (b : ExcursionWord p.weil K.frame.G K.frame.J) (x : X),
    (T R K b).op { V := X, π := τ, smooth := h.1.2.1 } x =
      jointValue (fs R K X τ h) b • x

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)

def FSSquare : Prop :=
  ∃ h : SquareIntegrableModCenter τ, PureZero P ∧
    ∃ g : K.frame.G, g.val ∈ K.frame.J ∧
      ∀ w, g * fs R K X τ h w * g⁻¹ = P.r w

theorem FSSquare.read (hr : ReadsFS fs T) (hp : FSSquare fs K τ P) :
    SquareCompletion K τ (T R K) P := by
  obtain ⟨h,hu,g,hg,he⟩ := hp
  refine ⟨h,hu,fun b x => ?_⟩
  exact (hr R K X τ h b x).trans (congrArg (fun a : ℂ => a • (show X from x))
    (congrFun (jointValue_conj (fs R K X τ h) P.r g hg he) b))

#print axioms FSSquare.read
