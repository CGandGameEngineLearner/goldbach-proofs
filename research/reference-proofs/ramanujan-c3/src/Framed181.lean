import Simultaneous181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite

variable {C : Type} [Field C] {c : C →+* E} {j : C →+* K}
structure Framed (c : C →+* E) (target : C →+* K) extends Slice E K where
  baseMap : toSlice.k →+* C
  algebraic : let _ := baseMap.toAlgebra
              Algebra.IsAlgebraic toSlice.k C
  compatible : ∀ a, c (baseMap a) = toSlice.emb (inc toSlice.k (PowerSeries.C a))
  fixed : toSlice.j = target.comp baseMap

namespace Framed
variable (D L : Framed c j)

def points : Set (E →+* K) := {g | g.comp c = j ∧ g.comp D.emb ∈ band D.k K D.a D.b}

theorem image [IsAlgClosed K] :
    (fun g : E →+* K => g.comp D.emb) '' D.points = branch D.j D.a D.b := by
  ext g
  constructor
  · rintro ⟨G,⟨hg,h⟩,rfl⟩
    refine ⟨h,?_⟩
    rw [D.fixed]
    ext a
    change G (D.emb (inc D.k (PowerSeries.C a))) = j (D.baseMap a)
    rw [← D.compatible]
    exact DFunLike.congr_fun hg _
  rintro ⟨hb,hg⟩
  let _ := D.baseMap.toAlgebra
  let _ : Algebra.IsAlgebraic D.k C := D.algebraic
  have hj : Agrees j g := by
    intro a
    change j (D.baseMap a) = constants g a
    rw [hg,D.fixed]
    rfl
  obtain ⟨G,hc,he⟩ := simultaneous c D.emb D.compatible D.alg j g hj
  exact ⟨G,⟨hc,he.symm ▸ hb⟩,he⟩
#print axioms image
