import Conjectures.LanglandsBridges.Assembly.LiuV4.GenericLevel
namespace LiuGlobalTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def GeometricFibres : Prop := (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    letI : Algebra (↥O) k := red.toAlgebra
    let L := AlgebraicClosure (↥D)
    letI : Algebra (↥O) L := ((algebraMap (↥D) L).comp O.subtype).toAlgebra
    V.comap (algebraMap F B) = v.val →
    IsDiscreteValuationRing O ∧ HenselianLocalRing O ∧ Finite κ ∧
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
    ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥)
def GeometricLevel {E : Type} [Field E] (D : Subfield E)
    (O : ValuationSubring D) {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (K : Subgroup H) : Prop := by
  classical
  exact
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    letI : Algebra (↥O) k := red.toAlgebra
    let L := AlgebraicClosure (↥D)
    letI : Algebra (↥O) L := ((algebraMap (↥D) L).comp O.subtype).toAlgebra
    ∃ (A : Type) (ca : CommRing A),
    letI := ca
    ∃ ha : HopfAlgebra (↥O) A,
    letI := ha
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
    Algebra.Smooth (↥O) A ∧
    (∀ e : TensorProduct (↥O) L A, e * e = e → e = 0 ∨ e = 1) ∧
    (∀ e : TensorProduct (↥O) k A, e * e = e → e = 0 ∨ e = 1) ∧
    (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) ∧
    GenericLevel D.subtype O H K A
theorem atGeometricLevel (hg : GeometricFibres) : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    V.comap (algebraMap F B) = v.val →
    ∀ (n : ℕ) (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) (K : Subgroup H),
    GeometricLevel D O H K → HopfLevel D.subtype O H K) := by
  classical
  intro p hp F hf alg ff B v V E OE inc D O hv n H K lev
  unfold GeometricFibres at hg
  obtain ⟨dv,hen,fin,prop⟩ := hg p F v V hv
  obtain ⟨A,ca,ha,sm,gc,sc,u,gen⟩ := lev
  obtain ⟨dom,fiber,uni⟩ := prop A sm gc sc u
  exact genericToHopf D.subtype O H K A gen hen fin sm dom fiber uni
#print axioms atGeometricLevel
end LiuGlobalTransfer
