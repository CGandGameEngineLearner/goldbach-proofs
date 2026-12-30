import Torus145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}


open MvPolynomial

theorem positive_target (M : DualLeviAt C p R) (a : Weight r)
    (h : Positive D.source G.borel.geom a) : Positive R.torus R.G.borel.geom a := by
  let := M.embedding.i.toAlgebra
  have ht : Compatible D.source R.torus := M.aligned.2.2
  obtain ⟨u,ha,h0,hm,hu,hp,⟨q,hq⟩,htor⟩ := h
  obtain ⟨w,hw⟩ := build (L := AlgebraicClosure (LocalField v)) u h0 hm hp
  refine ⟨w,ha,hw.2.2.1,hw.2.2.2,?_,hw.1,⟨_,inverse_up hw q hq⟩,
    covariance_up D.source R.torus ht hw a htor⟩
  intro x
  apply (R.G.borel.cut _ _).mpr
  intro z hz
  rw [M.aligned.2.1] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [eval₂_map,← show M.embedding.i.comp (algebraMap F (AlgebraicClosure F)) =
    (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (embedLocal v)
      from RingHom.ext M.embedding.extendsBase]
  exact cut_up hw _ y (fun b => (G.borel.cut _ _).mp (hu b) y hy) x

theorem extension (C : PinnedAction D) : PositiveExtension C :=
  fun _ _ _ M a => ⟨positive_source M a,positive_target M a⟩

#print axioms extension
