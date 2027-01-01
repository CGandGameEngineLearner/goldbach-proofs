import Equivariant147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


def pureFrame (B : MatrixFrame F m) : MatrixFrame F m where
  G := B.J
  J := B.J
  sub := le_rfl
  closed := B.closed
  normal := fun u hu g hg => B.normal u (B.sub hu) g hg
  Delta := Unit
  groupDelta := inferInstance
  finiteDelta := inferInstance
  proj := 1
  kernel := fun g => ⟨fun _ => g.property,fun _ => rfl⟩
  action := 1
  locallyConstant := by rw [MonoidHom.ker_one];exact isOpen_univ

theorem pure_split (D : BasedDual G B r) : SplitFiniteTranslations B.J B.J 1 :=
  (torus_single_trace (B := pureFrame B) D.target D.red).pair.split 1

#print axioms pure_split
