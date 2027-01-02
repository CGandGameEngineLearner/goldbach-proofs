import Conjectures.LanglandsBridges.Assembly.LiuV4.FlatFibres
import Conjectures.LanglandsBridges.V4ConnectedHopfDomain
namespace LiuGlobalTransfer
set_option maxHeartbeats 4000000
theorem connectedDomainDone : ConnectedHopfDomain :=
  Conjectures.LanglandsBridges.V4ConnectedHopfDomain

theorem domainsByFlatness
    (O : Type) [CommRing O] (k L : Type)
    [Field k] [Field L] [IsAlgClosed k] [IsAlgClosed L] [Algebra O k] [Algebra O L]
    (inj : Function.Injective (algebraMap O L))
    (A : Type) [CommRing A] [HopfAlgebra O A] [Algebra.Smooth O A]
    (gc : ∀ e : TensorProduct O L A, e * e = e → e = 0 ∨ e = 1)
    (sc : ∀ e : TensorProduct O k A, e * e = e → e = 0 ∨ e = 1) :
    IsDomain A ∧ IsDomain (TensorProduct O k A) := by
  have dom := connectedDomainDone
  unfold ConnectedHopfDomain at dom
  haveI : IsDomain (TensorProduct O L A) := dom L _ inferInstance gc
  have incA := Algebra.TensorProduct.includeRight_injective (B := A) inj
  exact ⟨incA.isDomain (Algebra.TensorProduct.includeRight : A →ₐ[O] TensorProduct O L A).toRingHom,
    dom k _ inferInstance sc⟩

theorem fibresByRadical (rad : GeometricRadical) : GeometricFibres :=
  fibresByAlgebra connectedDomainDone rad
#print axioms connectedDomainDone
#print axioms domainsByFlatness
#print axioms fibresByRadical
end LiuGlobalTransfer
