import Conjugate144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

def change (i : K →+* L) (t : SplitPoints r K) : SplitPoints r L :=
  fun j => Units.map i.toMonoidHom (t j)

omit [Algebra K L] in
theorem reflect (i : K →+* L) (a b : Weight r) (t : SplitPoints r K) :
    change i (t * coEval b (wtEval a t)⁻¹) =
      change i t * coEval b (wtEval a (change i t))⁻¹ := by
  funext j
  simp only [change,Pi.mul_apply,coEval,wtEval,map_mul,map_zpow,map_inv,map_prod]

#print axioms reflect

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
open MvPolynomial

theorem equations (j : CompletionEmbedding p) {G : GroupModel F n}
    {H : GroupModel (LocalField v) n} (he : ScalarExtensionAt G H)
    (x : GLPoints n (AlgebraicClosure (LocalField v))) (hx : x ∈ H.geom) :
    ∀ q ∈ G.equations, eval₂ (j.i.comp (algebraMap F (AlgebraicClosure F))) (entriesInv x) q = 0 := by
  intro q hq
  have h := (H.cut _ x).mp hx _ (show MvPolynomial.map (embedLocal v) q ∈ H.equations by
    rw [he];exact ⟨_,hq,rfl⟩)
  rw [eval₂_map] at h
  rw [show j.i.comp (algebraMap F (AlgebraicClosure F)) =
    (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (embedLocal v)
      from RingHom.ext j.extendsBase]
  exact h

#print axioms equations
