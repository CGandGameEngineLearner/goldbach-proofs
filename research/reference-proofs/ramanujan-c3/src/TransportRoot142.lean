import RootConsequence141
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


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

variable (C : PinnedAction D) (g : absoluteGaloisGroup F)

theorem outer_inside {x : GLPoints m ℂ} (hx : x ∈ neutral B) :
    outer C g * x * (outer C g)⁻¹ ∈ neutral B := by
  change asGL m _ ∈ B.J
  simp only [outer,map_mul,map_inv,MulEquiv.apply_symm_apply]
  exact B.normal _ (C.lift g).property _ hx

theorem outer_torus (t : SplitPoints r ℂ) (a : Weight r) :
    ∃ s, (outer C g)⁻¹ * D.target.t t * outer C g = D.target.t s ∧
      wtEval (C.chars g a) t = wtEval a s := by
  obtain ⟨s,hs,he⟩ := C.transport g⁻¹ t
  refine ⟨s,?_,?_⟩
  · simp only [outer,dualConj,map_inv,Subgroup.coe_inv,inv_inv] at hs ⊢
    exact hs
  have hw := he (C.chars g a)
  rw [map_inv] at hw
  exact hw.symm.trans (congrArg (fun b => wtEval b s) ((C.chars g).symm_apply_apply a))

theorem outer_root (hu : RootMap D.target (neutral B) b u) :
    RootMap D.target (neutral B) (C.chars g b) (fun z => outer C g * u z * (outer C g)⁻¹) := by
  refine ⟨fun he => hu.1 ((C.chars g).injective (he.trans (map_zero _).symm)),?_,?_,
    fun z => outer_inside C g (hu.2.2.2.1 z),?_,?_,?_⟩
  · simp [hu.2.1]
  · intro x y
    dsimp only
    rw [hu.2.2.1];group
  · have h := reflected_polynomial hu (outer C g)⁻¹
    simpa only [reflectedLine,inv_inv] using h
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate (outer C g)) p,fun z => ?_⟩
    rw [eval_conjugate,show (outer C g)⁻¹ * (outer C g * u z * (outer C g)⁻¹) * outer C g =
      u z by group,hp]
  intro t x
  obtain ⟨s,hs,e⟩ := outer_torus C g t b
  dsimp only
  rw [e,← hu.2.2.2.2.2.2,← hs]
  group

#print axioms outer_root
