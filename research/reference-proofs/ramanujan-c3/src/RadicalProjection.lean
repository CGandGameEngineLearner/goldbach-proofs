import ResidualEvaluation
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

open PolySection
local notation "Ω" => AlgebraicClosure F

structure RootProjection (s : PolySection U d) (A : RadicalData Q U) where
  read : Fin d → Reg n F
  inside : ∀ x, (s.point x).val ∈ A.radical.points F
  section_eq : ∀ x, coords read (algebraMap F F) (s.point x).val = x
  add : ∀ r ∈ A.radical.geom, ∀ t ∈ A.radical.geom,
    coords read (algebraMap F Ω) (r*t) =
      coords read (algebraMap F Ω) r + coords read (algebraMap F Ω) t
  kernel : ∀ r ∈ A.radical.geom, coords read (algebraMap F Ω) r = 0 → r ∈ A.derived.geom

namespace RootProjection
variable {s : PolySection U d} {A : RadicalData Q U} (p : RootProjection s A)

theorem same {r t : MatGroup n Ω} (hr : r ∈ A.radical.geom) (ht : t ∈ A.radical.geom)
    (h : coords p.read (algebraMap F Ω) r = coords p.read (algebraMap F Ω) t) :
    r⁻¹ * t ∈ A.derived.geom := by
  have hm := A.radical.geom.mul_mem (A.radical.geom.inv_mem hr) ht
  apply p.kernel _ hm
  have e := p.add r hr _ hm
  rw [mul_inv_cancel_left,h] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem covers [Infinite F] [Algebra F E] (r : MatGroup n E) (hr : r ∈ A.radical.points E) :
    (s.extendTo (algebraMap F E) (coords p.read (algebraMap F E) r))⁻¹ * r ∈
      A.derived.points E := by
  apply (A.derived.cut E _).mpr
  intro q hq
  rw [← s.eval_residual]
  refine geometric_vanish A.radical _ ?_ r hr
  intro t ht
  rw [s.eval_residual]
  apply (A.derived.cut Ω _).mp _ q hq
  exact p.same (s.extend_mem p.inside _) ht (s.extend_coords _ p.section_eq _ _)

include p in
theorem local_cover [Infinite F] (v : Ramanujan.Place F) : CoversAt s A v := by
  intro r
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact ⟨coords p.read (algebraMap F (LocalField v)) r.val,p.covers r.val r.property⟩
end RootProjection
