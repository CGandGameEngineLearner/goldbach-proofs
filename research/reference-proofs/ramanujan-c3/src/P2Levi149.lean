import Bound149
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

theorem levi_models (C : PinnedAction D) (p : PlaceLift v) : LeviModels C p :=
  models_of_uniform (bound_of_polar (PinForm.CompactLie.general_polar C p))

theorem levi_pure_iff (P : LocalWD p.frame K.frame) :
    PureApprox P ↔ ∃ Z : LocalWD p.frame K.frame, Z.r = P.r ∧ PureZero Z := by
  constructor
  · intro h
    exact levi_compact_completion K P
      (pure_approx_compact P (uniform_models (levi_models C p R K)) h)
  · rintro ⟨Z,hz,hp⟩ s ε he
    refine ⟨⟨Z,hp⟩,fun i _ => ?_⟩
    simpa [hz] using he

theorem square_approx_iff (T : LeviCentersAt C p) :
    SquarePureApprox T ↔ SquareCenterSupply T := by
  refine ⟨square_approx_supply T (levi_models C p),?_⟩
  intro h S L X _ _ τ ht
  obtain ⟨Z,_,hz,he⟩ := h S L X τ ht
  exact ⟨Z,he,(levi_pure_iff L Z).mpr ⟨Z,rfl,hz⟩⟩

#print axioms levi_models
#print axioms levi_pure_iff
#print axioms square_approx_iff
