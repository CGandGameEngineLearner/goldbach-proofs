import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Glue
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Patch
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.Global

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection : (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A) (m : ℕ → Ω → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let op := fun i f => ∑ a∈R i, tr a f
    let avg := fun {k : Type} [Field k] (f : Ω → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x, ∀ a∈D, lab (x*a) = lab x) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (elliptic → ∀ p W, (S p W).Nonempty ∧ ∀ a∈S p W, rad p a) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I)
        (N : Finset ℕ) (P : Finset B) (Y : Finset Ω),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k)
        (z : ∀ t i, Fin (m t i) → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ a∈L, rat a → ∀ x∈L, f (lab (a*x)) = f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        (∀ t∈N, ∀ x g : Fin (d t + 1) → A,
          (∀ j, x j∈L ∧ g j∈L) →
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad p y →
            (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
          ∀ t∈N, ∀ i∈Y, ∀ x∈L, ∀ g∈L,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x))) →
    ∃ f : A → ℂ,
      let Z := span f
      let Q := Submodule.span ℂ ({f} : Set (A → ℂ))
      f x₀ = 1 ∧ (∀ a∈D, tr a f = f) ∧ (∀ i, op i f = (c i : ℂ) • f) ∧
      Q ≤ Z ∧ Module.finrank ℂ Q = 1 ∧ FiniteDimensional ℂ Q ∧
      (∀ h∈Z, ∀ a, tr a h∈Z) ∧
      (∀ h∈Z, (∀ a, rat a → ∀ x, h (a*x) = h x) ∧ IsLocallyConstant (fun a => tr a h)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ V : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ V ∧ ∀ h∈Z, (∀ a∈L, tr a h=h) → h∈V) ∧
      (∀ t, ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ d t ∧ ∀ h∈Z, (∀ a∈J t, tr a h=h) → h∈V) ∧
      (∀ h∈Q, ∀ a, good a → tr a h=h) ∧
      (∀ i, ∀ h∈Q, op i h∈Q ∧ ∀ j, op i (op j h) = op j (op i h)) ∧
      (elliptic →
        (∀ h∈Z, h ≠ 0 → span h = Z) ∧
        (∀ Y : Submodule ℂ (A → ℂ), Y ≤ Z → (∀ h∈Y, ∀ a, tr a h∈Y) →
          ∃ V : Submodule ℂ (A → ℂ), (∀ h∈V, ∀ a, tr a h∈V) ∧ Disjoint Y V ∧ Y ⊔ V = Z) ∧
        ∀ h∈Z, ∀ p : B, ∀ x : A, ∃ W : Finset A, W.Nonempty ∧
          (∀ a∈W, rad p a) ∧ ∀ y, rad p y → (∑ a∈W, h (a*y*x)) = 0)) := by
  classical
  intro A I B Ω _ _ _ _ rat good rad ell D J lab x₀ pt R C c d reps S m b tr span op avg
    ho hg hl hJ hbase hpt hr hs hyp
  obtain ⟨f,z,hx,hrat,he,hd,hell⟩ :=
    HFD.patch A I B Ω rat good rad ell D J lab x₀ pt R C c d reps S m b
      (@HFD.glue C) hyp
  exact HFD.globalize A I B Ω rat good rad ell D J lab x₀ pt R C c d reps S m b
    ho hg hl hJ hbase hpt hr hs f z hx hrat he hd hell
