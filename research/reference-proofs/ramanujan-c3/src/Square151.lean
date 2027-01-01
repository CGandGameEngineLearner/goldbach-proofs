import Samples151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration JointSelection
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

theorem sampled_pure {M : SmoothModule R.analytic.L}
    {T : ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L}
    (h : Samples M T (pureValues p.frame K.frame)) (P : LocalWD p.frame K.frame)
    (hr : LocalWordTest T M P) : PureApprox P := by
  intro s ε he
  obtain ⟨Q,hq,herr⟩ := p_one p.frame K.frame h P hr s he
  exact ⟨⟨Q,hq⟩,fun _ hi => pointwise he herr hi⟩

theorem same_weil_read {A W V : Type} [Group A] [TopologicalSpace A]
    [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    {D : WeilFrame W} {B : DualFrame W V}
    {T : ExcursionWord W B.G B.J → BernsteinOperator A} {M : SmoothModule A}
    {P Q : LocalWD D B} (he : Q.r = P.r) (hr : LocalWordTest T M P) : LocalWordTest T M Q :=
  fun i x => by rw [he];exact hr i x

theorem sampled_completion {M : SmoothModule R.analytic.L}
    {T : ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L}
    (h : Samples M T (pureValues p.frame K.frame)) (P : LocalWD p.frame K.frame)
    (hr : LocalWordTest T M P) :
    ∃ Q : LocalWD p.frame K.frame, Q.r = P.r ∧ PureZero Q ∧ LocalWordTest T M Q := by
  obtain ⟨Q,he,hq⟩ := (levi_pure_iff K P).mp (sampled_pure K h P hr)
  exact ⟨Q,he,hq,same_weil_read he hr⟩

def SquareSampling (T : LeviCentersAt C p) : Prop :=
  ∀ (S : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p S)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : S.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    let M : SmoothModule S.analytic.L := { V := X, π := τ, smooth := h.1.2.1 }
    (∃ P : LocalWD p.frame K.frame, LocalWordTest (T S K) M P) ∧
    Samples M (T S K) (pureValues p.frame K.frame)

theorem samples_approx (T : LeviCentersAt C p) (h : SquareSampling T) : SquarePureApprox T := by
  intro S K X _ _ τ ht
  obtain ⟨⟨P,hp⟩,hs⟩ := h S K X τ ht
  exact ⟨P,hp,sampled_pure K hs P hp⟩

#print axioms sampled_completion
#print axioms samples_approx
