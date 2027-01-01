import Conjectures.LanglandsBridges.Assembly.Synthesis
import Conjectures.LanglandsBridges.AdelicUniformBadLevel
import Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector
import Conjectures.LanglandsBridges.PrescribedJointEigenvector

namespace LiuSynthesis

open Conjectures.LanglandsBridges

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
/-- In a smooth representation, invariance under each coordinate implies invariance
under the entire good-place product, including when infinitely many coordinates occur. -/
lemma fixedProduct (U : Set I) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (Adeles G K) V) (x : V)
    (hsm : IsLocallyConstant (fun a => τ a x))
    (hx : ∀ i ∈ U, ∀ k ∈ K i, τ (RestrictedProduct.mulSingle K i k) x = x) :
    ∀ g ∈ level G K U, τ g x = x := by
  intro g hg
  let lift : (∀ i, K i) → Adeles G K :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hcont : Continuous lift := RestrictedProduct.isEmbedding_structureMap.continuous
  have hin (i : I) : g i ∈ K i := by
    by_cases hi : i ∈ U
    · exact hg.1 i hi
    · rw [hg.2 i hi]; exact (K i).one_mem
  let b : ∀ i, K i := fun i => ⟨g i, hin i⟩
  have hnear : ∀ᶠ z in nhds b, τ (lift z) x = τ g x :=
    (hcont.continuousAt (x := b)).eventually (hsm.eventually_eq (lift b))
  rw [nhds_pi] at hnear
  obtain ⟨S, t, ht, hs⟩ := Filter.mem_pi'.mp hnear
  let cut (T : Finset I) : ∀ i, K i := fun i => if i ∈ T then b i else 1
  have hfix (T : Finset I) : τ (lift (cut T)) x = x := by
    induction T using Finset.induction_on with
    | empty =>
      have h : lift (cut ∅) = 1 := by
        ext i
        change ((cut ∅ i).val : G i) = 1
        simp [cut]
      simp [h]
    | @insert i T hi ih =>
      have h : lift (cut (insert i T)) =
          RestrictedProduct.mulSingle K i (g i) * lift (cut T) := by
        ext j
        change (cut (insert i T) j).val =
          RestrictedProduct.mulSingle K i (g i) j * (cut T j).val
        by_cases he : j = i
        · subst j; simp [cut, hi, b]
        · simp [cut, he]
      rw [h, map_mul, mul_apply_eq_comp, ih]
      by_cases hu : i ∈ U
      · exact hx i hu (g i) (hin i)
      · rw [hg.2 i hu]; simp
  have hmem : cut S ∈ Set.pi (↑S) t := by
    intro i hi
    rw [show cut S i = b i by exact ite_eq_left hi]
    exact mem_of_mem_nhds (ht i)
  exact (show τ (lift (cut S)) x = τ g x from hs hmem).symm.trans (hfix S)

/-- A cofinite set of good places and one common bad level produce the
finite-dimensional subspace needed for the passage from finite tests to all tests. -/
theorem existsFixedSpace [∀ i, T2Space (G i)]
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
      (∀ x, x ∈ E ↔ ∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
      ∀ x ∈ E, ∀ g ∈ level G K U, τ g x = x := by
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨_, _, _, _, E, hE, he⟩ := AdelicUniformBadLevel I G K U V τ
    (fun i => ⟨hop i, hK i⟩) hU hτ.2.1 hτ.2.2 L hgood hbad
  rw [Subsingleton.elim (α := DecidableEq I)
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq I)] at he
  refine ⟨E, hE, he, ?_⟩
  intro x hx
  apply fixedProduct G K U τ x (hτ.2.1 x)
  intro i hi k hk
  exact (he x).mp hx i k (by rwa [hgood i hi])

end LiuSynthesis

#print axioms LiuSynthesis.existsFixedSpace
