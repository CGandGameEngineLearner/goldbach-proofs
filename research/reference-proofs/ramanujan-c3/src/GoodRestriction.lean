import GoodPlace
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

theorem good_restriction (h : WDRestriction s p t P)
    (hg : UnitRoots (labelAction s (p.toGlobal p.frame.frob))) :
    P.N = 0 ∧ PureZero P := by
  have hs := roots_of_frobenius_part h.1 hg
  have hz := monodromy_zero_of_roots P hs
  exact ⟨hz,pure_zero_of_unramified_spectrum P hz hs⟩

theorem local_block_transfer (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {u : Ramanujan.Place F} (a : PlaceLift u)
    (hg : UnitRoots (labelAction s (a.toGlobal a.frame.frob)))
    (hw : WDRestriction s p t P)
    (hk : LieAlgebra.IsKilling ℂ (derivedLie B.J))
    (hl : ∀ X, Tangent B.J X → IsNilpotent X → X ∈ derivedSpace B.J)
    (hb : ¬ UnitRoots (labelAction s (p.toGlobal p.frame.frob)) →
      ∃ n : ℕ, 2 ≤ n ∧ P.N^n = 0 ∧ TwistedBlocks P n (labelAction s)
        (a.toGlobal a.frame.frob) (placeDegree k u) (placeDegree k v)) :
    PureZero P := by
  by_cases hy : UnitRoots (labelAction s (p.toGlobal p.frame.frob))
  · exact (good_restriction s p t P hw hy).2
  obtain ⟨n,hn,hz,ht⟩ := hb hy
  exact pure_of_twisted_blocks P n (labelAction s) hn hz s.semisimple _ hg _ _
    (positive_degree k u) ht (completion_of_derived P hk (hl _ P.tangent P.nilpotent))
