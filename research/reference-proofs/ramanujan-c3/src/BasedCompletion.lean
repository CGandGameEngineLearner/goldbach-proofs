import BasedKilling
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {G : QuasiSplitModel F n} (D : BasedDual G B r)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

include D

theorem based_completion : ∃ ψ, Completes P ψ :=
  completion_of_derived P (Reynolds.based_killing D)
    (nilpotent_in_derived (Reynolds.based_faithful D) P.tangent P.nilpotent)

theorem based_linear_iff : PureZero P ↔
    ∃ χ : p.weil × SL →* fullGL (Fin m → ℂ),
      RealizesWD (linearWeil P) p.frame.half P.N χ ∧ UnitRoots (wdValue χ (p.frame.frob,1)) := by
  rw [pure_iff_linear_completion]
  exact and_iff_right (based_completion D p P)

theorem based_pure_blocks (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {u : Ramanujan.Place F} (a : PlaceLift u)
    (hg : UnitRoots (labelAction s (a.toGlobal a.frame.frob)))
    (hw : WDRestriction s p t P)
    (hb : ¬ UnitRoots (labelAction s (p.toGlobal p.frame.frob)) →
      ∃ n : ℕ, 2 ≤ n ∧ P.N^n = 0 ∧ TwistedBlocks P n (labelAction s)
        (a.toGlobal a.frame.frob) (placeDegree k u) (placeDegree k v)) :
    PureZero P :=
  local_block_transfer s p t P k a hg hw (Reynolds.based_killing D)
    (fun _ => nilpotent_in_derived (Reynolds.based_faithful D)) hb
