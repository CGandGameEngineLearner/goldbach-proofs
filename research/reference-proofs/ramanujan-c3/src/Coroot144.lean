import Reflection144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}

theorem coroot (M : DualLeviAt C p R) (a b : Weight r) (h : CorootOf R.torus a b) :
    CorootOf D.source a b := by
  let := M.embedding.i.toAlgebra
  obtain ⟨hab,x,hx,hg⟩ := h
  obtain ⟨u,hu,ht⟩ := transport (algebraMap F (AlgebraicClosure F)) G.group.equations x
    (equations M.embedding M.aligned.1 x hx)
  refine ⟨hab,u,(G.group.cut _ u).mpr hu,fun t => ht _ _ ?_⟩
  have e (s : SplitPoints r (AlgebraicClosure F)) :
      extendGL (AlgebraicClosure (LocalField v)) (D.source.t s) =
        R.torus.t (change M.embedding.i s) := M.aligned.2.2 s
  rw [e,e,reflect,hg]

#print axioms coroot

def PositiveExtension (C : PinnedAction D) : Prop :=
  ∀ (w : Ramanujan.Place F) (q : PlaceLift w)
    (S : StandardLevi (G.group.localPoints w) r) (_ : DualLeviAt C q S) (a : Weight r),
    Positive S.torus S.G.borel.geom a ↔ Positive D.source G.borel.geom a

theorem alignment (h : PositiveExtension C) : PinForm.SimpleAlignment C := by
  intro w q S M a b hs hc
  refine ((D.reversed a b).mp ?_).1
  refine ⟨⟨(h w q S M a).mp hs.1,?_⟩,coroot M a b hc⟩
  rintro ⟨x,y,hx,hy,e⟩
  exact hs.2 ⟨x,y,(h w q S M x).mpr hx,(h w q S M y).mpr hy,e⟩

#print axioms alignment
