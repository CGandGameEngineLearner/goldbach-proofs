import CentralTests168
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration JointSelection
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

def SquareCentral (T : LeviCentersAt C p) : Prop :=
  ∀ (S : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p S)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : S.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    let M : SmoothModule S.analytic.L := { V := X, π := τ, smooth := h.1.2.1 }
    (∃ P : LocalWD p.frame K.frame, LocalWordTest (T S K) M P) ∧
    CentralTests τ (T S K) (pureValues p.frame K.frame)

theorem central_level_sampling (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (T : LeviCentersAt C p) (h : SquareCentral T) : SquareSampling T := by
  intro S K X _ _ τ ht
  obtain ⟨u,q⟩ := h S K X τ ht
  have h1 := group_second G.group v k
  have h2 := group_compact G.group v k
  obtain ⟨ha,hb,hc⟩ := mod_center_topology S.analytic
  exact ⟨u,samples_of_right ht (right_of_lifts ht.1.2.2.2.1 (lifts_of_boxes (boxes_of_packets (packets_of_spherical (spherical_of_roots (roots_of_iw (iw_of_spectral (spectral_of_labels (labels_of_cartan (cartan_of_unitary (unitary_of_central_tests q)))))))))))⟩

#print axioms central_level_sampling
