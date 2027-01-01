import Cov145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}


theorem positive_source (M : DualLeviAt C p R) (a : Weight r)
    (h : Positive R.torus R.G.borel.geom a) : Positive D.source G.borel.geom a := by
  let := M.embedding.i.toAlgebra
  have ht : Compatible D.source R.torus := M.aligned.2.2
  refine positive_down D.source R.torus ht ?_ a h
  intro S g x hx
  apply (G.borel.cut _ _).mpr
  intro q hq
  exact cut g (algebraMap F (AlgebraicClosure F)) x q
    (equations M.embedding M.aligned.2.1 _ hx q hq)

#print axioms positive_source
