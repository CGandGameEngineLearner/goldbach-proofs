import ReductiveSplit134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

open MvPolynomial
theorem levi_closed : ZClosed (leviGroup K) := by
  intro x hx
  apply K.frame.closed
  intro q hq
  have e (y : GLPoints m ℂ) : eval (entriesInv y) (bind₁ testSlot q) =
      test q (asGL m y).val := eval_test_poly _ _
  change test q (asGL m x).val = 0
  rw [← e]
  apply hx
  intro y hy
  rw [e]
  exact hq _ hy

def LeviRadicalFree : Prop :=
  ∀ U, ZClosed U → ZIrreducible U → NormalIn U (leviGroup K) → AllUnipotent U → U = ⊥

theorem levi_red (h : LeviRadicalFree K) : GeomReductive (leviGroup K) :=
  ⟨levi_closed K,levi_irreducible K,h⟩

theorem levi_split (h : LeviRadicalFree K) (d : ℕ) :
    SplitFiniteTranslations K.frame.G K.frame.J d := by
  let _ := K.frame.groupDelta
  let B' : MatrixFrame F m := {
    G := K.frame.G
    J := K.frame.J
    sub := K.frame.sub
    closed := K.frame.closed
    normal := K.frame.normal
    Delta := K.frame.Delta
    groupDelta := K.frame.groupDelta
    finiteDelta := K.frame.finiteDelta
    proj := K.frame.proj
    kernel := K.frame.kernel
    action := 1
    locallyConstant := by
      rw [MonoidHom.ker_one]
      exact isOpen_univ }
  exact (torus_single_trace (B := B') (leviTorus K) (levi_red K h)).pair.split d

#print axioms levi_closed
#print axioms levi_split
