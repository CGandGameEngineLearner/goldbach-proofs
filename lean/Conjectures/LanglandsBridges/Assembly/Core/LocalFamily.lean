import Conjectures.LanglandsBridges.Assembly.Core.NormalizedComparison
import Conjectures.LanglandsBridges.AdelicUniformBadLevel

open LiuSynthesis LiuEisenstein Conjectures.LanglandsBridges
namespace LiuAssembly
noncomputable section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  (L : ∀ i, Subgroup (G i))

def productLevel : Subgroup (Adeles G K) where
  carrier := {y | ∀ i, y i ∈ L i}
  one_mem' := fun i => (L i).one_mem
  mul_mem' := fun {_ _} h h' i => (L i).mul_mem (h i) (h' i)
  inv_mem' := fun {_} h i => (L i).inv_mem (h i)

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  (hK : ∀ i, IsCompact (K i : Set (G i))) (V : Set I)

def cells (i : I) (a : G i) : Partition (K i) a :=
  partition (K i) a (small _ ((Fact.out : ∀ i, IsOpen (K i : Set (G i))) i) (hK i))

theorem product_compact [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hV : (Vᶜ).Finite) (hgood : ∀ i ∈ V, L i = K i)
    (hbad : ∀ i ∉ V, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) :
    IsOpen (productLevel G K L : Set (Adeles G K)) ∧ IsCompact (productLevel G K L : Set (Adeles G K)) := by
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨N,ho,hc,hN,_⟩ := AdelicUniformBadLevel I G K V ℂ (1 : Representation ℂ (Adeles G K) ℂ)
    (fun i => ⟨hop i,hK i⟩) hV (fun x => IsLocallyConstant.const x)
    (fun _ _ _ => ⟨⊤,inferInstance,fun _ => ⟨fun _ _ _ => rfl,fun _ => trivial⟩⟩)
    L hgood hbad
  have eq : N = productLevel G K L := Subgroup.ext hN
  subst N
  exact ⟨ho,hc⟩

variable (X : I → Type) [∀ i, CommGroup (X i)]
    (T : ∀ v : V, BorelData (K v.val) (X v.val))

def satakePolynomial (i : I) (a : G i) : MonoidAlgebra ℂ (X i) := by
  classical
  exact if h : i ∈ V then (T ⟨i,h⟩).polynomial a
    (small _ ((Fact.out : ∀ i, IsOpen (K i : Set (G i))) i) (hK i)) else 0

def satakeValue (i : I) (a : G i) (t : X i →* ℂˣ) : ℂ :=
  BorelData.eval t (satakePolynomial G K hK V X T i a)

theorem satakeValue_good (v : V) (a : G v.val) (t : X v.val →* ℂˣ) :
    satakeValue G K hK V X T v.val a t =
      BorelData.eval t ((T v).polynomial a
        (small _ ((Fact.out : ∀ i, IsOpen (K i : Set (G i))) v.val) (hK v.val))) := by
  classical
  unfold satakeValue satakePolynomial
  rw [dite_eq_left v.property]

variable [DecidableEq I] [∀ i, T2Space (G i)]

theorem section_polynomials
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hV : (Vᶜ).Finite) (hgood : ∀ i ∈ V, L i = K i)
    (hbad : ∀ i ∉ V, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    {Γ Q : Subgroup (Adeles G K)} (hQ : IsClosed (Q : Set (Adeles G K)))
    {r : ℕ} {D : Chart r} (S : LeviSection D Γ (productLevel G K L) Q)
    (t : ∀ v : V, X v.val →* ℂˣ)
    (B : ∀ v : V, LocalLevi S (placeGroup G K v.val))
    (C : ∀ v : V, Restriction G K v.val (B v) (T v) (t v)) :
    ∃ val : ∀ v : V, G v.val → TorusRing r,
      (∀ v a x g, ∑ i, S.induce x (g * RestrictedProduct.mulSingle K v.val
        ((cells G K hK v.val a).b i)) = D.ev x (val v a) * S.induce x g) ∧
      ∀ v a, atOne r (val v a) = satakeValue G K hK V X T v.val a (t v) := by
  obtain ⟨ho,hc⟩ := product_compact G K L V hK hV hgood hbad
  refine ⟨fun v a => localPolynomial G K v.val (B v) (cells G K hK v.val a).b,?_,?_⟩
  · intro v a
    exact at_place G K v.val (B v) L (fun _ => Iff.rfl) ho hc hQ (hgood _ v.property)
      (cells G K hK v.val a).reps
  · intro v a
    rw [satakeValue_good]
    exact normalized_comparison G K v.val (B v) (T v) (t v) (C v) ho hc hQ
      (fun u hu => by rw [← hgood _ v.property];exact hu v.val)
      _ (cells G K hK v.val a).reps

end
end LiuAssembly
#print axioms LiuAssembly.product_compact
#print axioms LiuAssembly.section_polynomials
