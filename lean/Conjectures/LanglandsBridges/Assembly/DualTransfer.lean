import Conjectures.LanglandsBridges.Assembly.AutoLevel
import Conjectures.LanglandsBridges.Assembly.SeparatePlaces
import Conjectures.LanglandsBridges.Assembly.Core.Transfer

open LiuSynthesis

namespace LiuAssembly
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]
  (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρ : Representation ℂ (Adeles G K) A)
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)
  (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)

/-- A dual criterion supplying a single irreducible subquotient. -/
theorem realizeFromDual
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ)
    (hcomm : ∀ v j k x, (∀ g ∈ level G K U, τ g x = x) →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, (∀ g ∈ level G K U, τ g x = x) ∧ φ x ≠ 0)
    (heigen : ∀ v j x, (∀ g ∈ level G K U, τ g x = x) →
      φ (heckeSum G K τ v.val (b v j) x) = ev v j (t v) * φ x) :
    Realizes G K U ρ J X a ev t := by
  obtain ⟨x,hx,hne⟩ := hφ
  obtain ⟨L,hgood,hbad,hfixed⟩ := vectorLevel G K U τ hK x (hτ.2.1 x)
    (fun i hi k hk => hx _ (fixedSingle G K U ⟨i,hi⟩ k hk))
  have toGood (y : V) (hy : LevelFixed G K τ L y) :
      ∀ g ∈ level G K U, τ g y = y :=
    fixedProduct G K U τ y (hτ.2.1 y) fun i hi k hk => hy i k (by rwa [hgood i hi])
  obtain ⟨z,hz,hf,_,he⟩ := eigenvectorAtLevel G K U ρ τ hτ hK hU L hgood
    (fun i _ => hbad i) J a n b hb (fun v j k y hy => hcomm v j k y (toGood y hy))
    (fun v j => ev v j (t v)) φ ⟨x,hfixed,hne⟩ (fun v j y hy => heigen v j y (toGood y hy))
  apply realize G K U ρ J X a ev t n b hK hU cover hb
  exact ⟨V, inferInstance, inferInstance, τ, hτ, L, hgood, fun i _ => hbad i,
    fun _ => ⟨z, hz, hf, fun j _ => he j.1 j.2⟩⟩

/-- One fixed irreducible occurrence suffices if the vectors were only
constructed separately at each good place, without a uniform level. -/
theorem realizeFromSeparate
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hsimple : CyclicSimple τ)
    (hplace : ∀ v : U, ∃ x : V, x ≠ 0 ∧
      (∀ k ∈ K v.val, τ (RestrictedProduct.mulSingle K v.val k) x = x) ∧
      ∀ j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = ev v j (t v) • x) :
    Realizes G K U ρ J X a ev t := by
  obtain ⟨hact,x,hx,hfix,_⟩ := fromSeparatePlaces G K U τ hτ.2.1 hsimple
    hK J X a cover n b hb ev t hplace
  exact ⟨V, inferInstance, inferInstance, τ, hτ, hsimple, ⟨x,hx,hfix⟩, hact⟩

end LiuAssembly

#print axioms LiuAssembly.realizeFromDual
#print axioms LiuAssembly.realizeFromSeparate
