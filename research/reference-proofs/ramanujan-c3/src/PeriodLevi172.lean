import PeriodTests172
import GramLevi171
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration JointSelection
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

def SquareWindows (T : LeviCentersAt C p) : Prop :=
  ∀ (S : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p S)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : S.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    let M : SmoothModule S.analytic.L := { V := X, π := τ, smooth := h.1.2.1 }
    (∃ P : LocalWD p.frame K.frame, LocalWordTest (T S K) M P) ∧
    WindowTests τ (T S K) (pureValues p.frame K.frame)

theorem window_sampling (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (T : LeviCentersAt C p) (h : SquareWindows T) : SquareSampling T := by
  apply two_place_sampling k T
  intro S K X _ _ τ ht
  obtain ⟨u,q⟩ := h S K X τ ht
  exact ⟨u,places_of_gram_tests (grams_of_period_tests q)⟩
#print axioms window_sampling
