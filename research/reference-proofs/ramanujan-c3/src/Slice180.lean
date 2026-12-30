import System180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]
structure Slice (E K : Type) [Field E] [NormedField K] where
  k : Type
  [field : Field k]
  [finite : Finite k]
  j : k →+* K
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : b < 1
  ordered : a ≤ b
  left : ∃ t : K, ‖t‖ = a
  right : ∃ t : K, ‖t‖ = b
  emb : LaurentSeries k →+* E
  alg : let _ := emb.toAlgebra
        Algebra.IsAlgebraic (LaurentSeries k) E

attribute [local instance] Slice.field Slice.finite
namespace Slice
variable (D : Slice E K)

def locus : Set (E →+* K) := {g | g.comp D.emb ∈ branch D.j D.a D.b}

theorem restriction [IsAlgClosed K] :
    (fun g : E →+* K => g.comp D.emb) '' D.locus = branch D.j D.a D.b := by
  ext g
  constructor
  · rintro ⟨G,hG,rfl⟩
    exact hG
  intro hg
  let _ := D.emb.toAlgebra
  let _ := g.toAlgebra
  let _ : Algebra.IsAlgebraic (LaurentSeries D.k) E := D.alg
  let G : E →ₐ[LaurentSeries D.k] K := IsAlgClosed.lift
  have he : G.toRingHom.comp D.emb = g := RingHom.ext fun x => G.commutes x
  refine ⟨G.toRingHom,?_,he⟩
  change G.toRingHom.comp D.emb ∈ branch D.j D.a D.b
  rwa [he]
#print axioms restriction
