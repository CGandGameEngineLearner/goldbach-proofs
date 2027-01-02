import Conjectures.LanglandsBridges.Assembly.LiuV4.LocalRingProof
import Conjectures.LanglandsBridges.Assembly.LiuV4.GeometricLevel
namespace LiuGlobalTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 40000
def ConnectedHopfDomain : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [HopfAlgebra k A],
  Algebra.Smooth k A → (∀ e : A, e * e = e → e = 0 ∨ e = 1) → IsDomain A

def GeometricRadical : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra O k]
    (A : Type) [CommRing A] [HopfAlgebra O A],
    let P := WithConv (A →ₐ[O] k)
    let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → k) (a : Fin n → A) =>
      ∑ i, c i * x.val.ofConv (a i)
    let closed := fun (N : Subgroup Pˣ) =>
      ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
    let connected := fun (N : Subgroup Pˣ) =>
      ∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
        (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
    let unipotent := fun (N : Subgroup Pˣ) =>
      ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1
    Algebra.Smooth O A →
    (∀ e : TensorProduct O k A, e * e = e → e = 0 ∨ e = 1) →
    (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
    ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥

theorem byFlatness (dom : ConnectedHopfDomain) (rad : GeometricRadical)
    (O : Type) [CommRing O] [io : IsDomain O] [dv : IsDiscreteValuationRing O]
    (k L : Type) [Field k] [Field L] [IsAlgClosed k] [IsAlgClosed L] [Algebra O k] [Algebra O L]
    (inj : Function.Injective (algebraMap O L)) :
    ∀ (A : Type) [CommRing A] [HopfAlgebra O A],
    let P := WithConv (A →ₐ[O] k)
    let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → k) (a : Fin n → A) =>
      ∑ i, c i * x.val.ofConv (a i)
    let closed := fun (N : Subgroup Pˣ) =>
      ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
    let connected := fun (N : Subgroup Pˣ) =>
      ∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
        (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
    let unipotent := fun (N : Subgroup Pˣ) =>
      ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1
    Algebra.Smooth O A →
    (∀ e : TensorProduct O L A, e * e = e → e = 0 ∨ e = 1) →
    (∀ e : TensorProduct O k A, e * e = e → e = 0 ∨ e = 1) →
    (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
    IsDomain A ∧ IsDomain (TensorProduct O k A) ∧
    ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥ := by
  intro A ca ha P ev closed connected unipotent sm gc sc uni
  unfold ConnectedHopfDomain at dom
  haveI : IsDomain (TensorProduct O L A) := dom L _ inferInstance gc
  have incA := Algebra.TensorProduct.includeRight_injective (B := A) inj
  unfold GeometricRadical at rad
  exact ⟨incA.isDomain (Algebra.TensorProduct.includeRight : A →ₐ[O] TensorProduct O L A).toRingHom, dom k _ inferInstance sc,@rad O _ io dv k _ _ _ A ca ha sm sc uni⟩

theorem forValuation (dom : ConnectedHopfDomain) (rad : GeometricRadical)
    (D : Type) [Field D] (O : ValuationSubring D) [IsDiscreteValuationRing O] :
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    letI : Algebra (↥O) k := red.toAlgebra
    let L := AlgebraicClosure D
    letI : Algebra (↥O) L := ((algebraMap D L).comp O.subtype).toAlgebra
    ∀ (A : Type) [CommRing A] [HopfAlgebra (↥O) A],
    let P := WithConv (A →ₐ[O] k)
    let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → k) (a : Fin n → A) =>
      ∑ i, c i * x.val.ofConv (a i)
    let closed := fun (N : Subgroup Pˣ) =>
      ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
    let connected := fun (N : Subgroup Pˣ) =>
      ∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
        (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
    let unipotent := fun (N : Subgroup Pˣ) =>
      ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1
    Algebra.Smooth (↥O) A →
    (∀ e : TensorProduct (↥O) L A, e * e = e → e = 0 ∨ e = 1) →
    (∀ e : TensorProduct (↥O) k A, e * e = e → e = 0 ∨ e = 1) →
    (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
    IsDomain A ∧ IsDomain (TensorProduct (↥O) k A) ∧
    ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥ := by
  intro κ k red L
  letI : Algebra (↥O) k := red.toAlgebra
  letI : Algebra (↥O) L := ((algebraMap D L).comp O.subtype).toAlgebra
  exact byFlatness dom rad (↥O) k L ((algebraMap D L).injective.comp Subtype.val_injective)

theorem fibresByAlgebra (dom : ConnectedHopfDomain) (rad : GeometricRadical) :
    GeometricFibres := by
  classical
  unfold GeometricFibres
  intro p hp F hf alg ff B v V E OE inc D O κ k red L hv
  obtain ⟨dv,hen,fin⟩ := localRingProperties p F v V hv
  exact ⟨dv,hen,fin,@forValuation dom rad D _ O dv⟩
#print axioms fibresByAlgebra
end LiuGlobalTransfer
