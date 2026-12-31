import Conjectures.LanglandsBridges.Assembly.AtLevel
import Conjectures.LanglandsBridges.Assembly.Core.Local

open Conjectures.LanglandsBridges LiuAssembly

namespace LiuSynthesis
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

/-- For a fixed smooth simple representation it suffices to find a different
eigenvector at each place. No cofiniteness, common bad level or admissibility
assumption is needed in this direction. -/
theorem fromSeparatePlaces
    (U : Set I) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (τ : Representation ℂ (Adeles G K) V)
    (hs : ∀ x, IsLocallyConstant (fun g => τ g x))
    (hsimple : CyclicSimple τ) (hK : ∀ i, IsCompact (K i : Set (G i)))
    (J X : U → Type) [∀ v, CommGroup (X v)]
    (a : ∀ v, J v → G v.val)
    (cover : ∀ v h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (t : ∀ v, X v →* ℂˣ)
    (hplace : ∀ v : U, ∃ x : V, x ≠ 0 ∧
      (∀ k ∈ K v.val, τ (RestrictedProduct.mulSingle K v.val k) x = x) ∧
      ∀ j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = ev v j (t v) • x) :
    (∀ v, Spherical (K v.val) (a v) (ev v)
      (fun h => τ (RestrictedProduct.mulSingle K v.val h)) (t v)) ∧
    ∃ x : V, x ≠ 0 ∧ (∀ g ∈ level G K U, τ g x = x) ∧
      ∀ v : U, ∀ j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x =
        ev v j (t v) • x := by
  have spherical (v : U) : Spherical (K v.val) (a v) (ev v)
      (fun h => τ (RestrictedProduct.mulSingle K v.val h)) (t v) := by
    obtain ⟨x,hx,hfx,he⟩ := hplace v
    exact localAction G K v.val (hK v.val) τ hs x hfx (hsimple x hx)
      (J v) (X v) (a v) (cover v) (n v) (b v) (hb v) (ev v) (t v) he
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have h := RestrictedProductSimultaneousSphericalVector I G K U V τ
    (fun i => ⟨hop i, hK i⟩) hs hsimple
  rw [Subsingleton.elim (α := DecidableEq I)
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq I)] at h
  obtain ⟨x,hx,hKx⟩ := h.mp (fun i hi => by
    obtain ⟨y,hy,hfy,_⟩ := hplace ⟨i,hi⟩
    exact ⟨y,hy,hfy⟩)
  have fixed : ∀ g ∈ level G K U, τ g x = x := fun g hg => hKx g hg.1 hg.2
  refine ⟨spherical, x, hx, fixed, ?_⟩
  intro v j
  exact spherical v x (fun k hk => fixed _ (fixedSingle G K U v k hk))
    j _ _ (hb v j)

end LiuSynthesis

#print axioms LiuSynthesis.fromSeparatePlaces
