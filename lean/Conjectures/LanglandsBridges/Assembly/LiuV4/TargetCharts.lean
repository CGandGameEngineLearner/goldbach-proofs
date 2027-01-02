import Conjectures.LanglandsBridges.Assembly.LiuV4.QuasiPresentation
import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetReturn
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}


def InEveryChart (Q : Subgroup (U (Fin n) (B F))) (σ : G F →* Equiv.Perm (Fin n))
    (V : Place F → ValuationSubring (B F))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (f : Restricted (fun v => ↥(D v)) K → ℂ)
    (N : Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ)) :=
  ∀ (m : ℕ) (H : Subgroup (U (Fin m) (B F))) (t : H ≃* Q),
    QuasiChart σ t → Returned H t V D K f N

theorem inEveryChart (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (ho : IsOpen (σ.ker : Set (G F))) (hQ : ClosedModel Q)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (st : stable Q σ)
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (hd : ∀ v g, g ∈ D v ↔ ICv.good S g ∧ g.val ∈ closure
      {x : M (Fin n) (E (V v)) | ∃ y, Descent σ y ∧ ∀ i k, x i k=coeV (V v) (y i k)})
    (hk : ∀ v, ∀ g : D v, g ∈ K v ↔ ∀ i k, g.val.val i k ∈ O (V v) ∧ g.val.inv i k ∈ O (V v))
    (f : Restricted (fun v => ↥(D v)) K → ℂ)
    (N : Submodule ℂ (Restricted (fun v => ↥(D v)) K → ℂ))
    (aut : Automorphic (fun x => ∃ y, Descent σ y ∧
      ∀ v i k, (x v).val.val i k = coeV (V v) (y i k)) f N) :
    InEveryChart Q σ V D K f N := by
  intro m H t ht
  exact returnViaLink (quasiLink p ho hQ hq st t ht V hv D K hd hk) aut
#print axioms inEveryChart
end LiuGlobalTransfer.Form
