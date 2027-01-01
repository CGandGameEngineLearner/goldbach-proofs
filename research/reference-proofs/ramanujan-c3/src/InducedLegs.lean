import InducedTest
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds
variable {v : Ramanujan.Place F} (p : PlaceLift v) (n : ℕ)


attribute [local instance] Coefficient.add Coefficient.linear Coefficient.finite
variable {s r : ℕ} {G : QuasiSplitModel F s}


variable (D : BasedDual G B r)


variable {U V Γ Δ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [Group Γ] [Group Δ]
attribute [local instance] LegMaps.add LegMaps.linear

def inducedLegs (L : LegMaps U Γ B.G B.J n) : LegMaps U Γ B.G B.J n where
  M C := L.M (inducedTest B p n D C)
  create C := L.create (inducedTest B p n D C)
  act C := L.act (inducedTest B p n D C)
  annihilate C := L.annihilate (inducedTest B p n D C)
  natural C E h := L.natural _ _ (induced_arrow B p n D C E h)

theorem induced_comparison {L : LegMaps U Γ B.G B.J n} {R : LegMaps V Δ B.G B.J n}
    {φ : Γ →* Δ} {f : U →ₗ[ℂ] V} (h : LegComparison φ f L R) :
    LegComparison φ f (inducedLegs B p n D L) (inducedLegs B p n D R) :=
  fun C => h (inducedTest B p n D C)

open Field GRPoint
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
  (rels : OperatorRelations (wordOperator L) B.sub ι)
  (support : SectorSupport B L)

include rels support in
theorem induced_word (b : ExcursionWord p.weil B.G B.J) :
    wordOperator (fun j => inducedLegs B p j D (L j)) (globalizeWord (B := B) p b) =
    wordOperator L (globalizeWord (B := B) p b) :=
  local_independence B D.red.1 L rels support p b.legs _ (canonical (globalizeWord (B := B) p b))
    (induced_read B p b.arity D _)
