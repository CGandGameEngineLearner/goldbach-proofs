import Conjectures.LanglandsBridges.Assembly.AtLevel

namespace LiuSynthesis

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

/-- Test any finite set of places, imposing all local test indices at
those places. Only coordinate invariance is assumed. The same ambient
representation and the same bad levels are used for all finite sets. -/
theorem packFinite [∀ i, T2Space (G i)]
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (J : U → Type) (Test : ∀ v : U, J v → V → Prop)
    (hplaces : ∀ F : Finset U, ∃ x : V, x ≠ 0 ∧
      (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
      ∀ v ∈ F, ∀ j, Test v j x) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
      ∀ F : Finset (Σ v : U, J v), ∃ x ∈ E, x ≠ 0 ∧
        (∀ a ∈ level G K U, τ a x = x) ∧ ∀ t ∈ F, Test t.1 t.2 x := by
  classical
  obtain ⟨E, hE, he, hk⟩ := existsFixedSpace G K U ρ τ hτ hK hU L hgood hbad
  refine ⟨E, hE, ?_⟩
  intro F
  obtain ⟨x, hx, hfix, ht⟩ := hplaces (F.image Sigma.fst)
  have hxE := (he x).mpr hfix
  exact ⟨x, hxE, hx, hk x hxE, fun t h => ht t.1 (Finset.mem_image_of_mem _ h) t.2⟩


theorem uniformTransfer [∀ i, T2Space (G i)]
    (U : Set I) (A : Type) [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    (S X W J : U → Type) [∀ v, CommGroup (X v)] [∀ v, Group (W v)] [∀ v, Fintype (W v)]
    (σ : ∀ v, W v →* MulAut (X v))
    (s : ∀ v, S v) (r : ∀ v, S v → (X v →* ℂˣ))
    (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (hspan : ∀ v (m : X v), ∃ F : Finset (J v), ∃ c : J v → ℂ, ∀ t : X v →* ℂˣ,
      ∑ w : W v, (t (σ v w m) : ℂ) = ∑ j ∈ F, c j * ev v j t)
    (hlocal : ∀ (P : Type) [AddCommGroup P] [Module ℂ P]
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π → CyclicSimple π →
      ∀ v : U, (∃ y : P, y ≠ 0 ∧ ∀ k ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k) y = y) →
        ∃ t : X v →* ℂˣ, Spherical (K v.val) (a v) (ev v)
          (fun h => π (RestrictedProduct.mulSingle K v.val h)) t)
    (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ)
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hplaces : ∀ F : Finset U, ∃ x : V, x ≠ 0 ∧
      (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
      ∀ v ∈ F, ∀ j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = ev v j (r v (s v)) • x) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K U, π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v) (ev v) (fun h => π (RestrictedProduct.mulSingle K v.val h))
        (∃ t, sat t) ∧ ∀ t, sat t →
          orbit (σ v) t = orbit (σ v) (r v (s v)) := by
  obtain ⟨E, hE, hfinite⟩ := packFinite G K U ρ τ hτ hK hU L hgood hbad J
    (fun v j x => ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = ev v j (r v (s v)) • x) hplaces
  exact simultaneousTransfer G K U A ρ S X W J σ s r a n b hb ev hspan hlocal V τ hτ E hfinite

theorem uniformHaar
    (U : Set I) (A : Type) [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    (S X W J : U → Type) [∀ v, CommGroup (X v)] [∀ v, Group (W v)] [∀ v, Fintype (W v)]
    (σ : ∀ v, W v →* MulAut (X v))
    (s : ∀ v, S v) (r : ∀ v, S v → (X v →* ℂˣ))
    (a : ∀ v, J v → G v.val)
    [∀ i, T2Space (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ v : U, MeasureTheory.Measure (G v.val)) [∀ v, (μ v).IsHaarMeasure]
    (hm : ∀ v : U, μ v (K v.val : Set (G v.val)) = 1)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (hspan : ∀ v (m : X v), ∃ F : Finset (J v), ∃ c : J v → ℂ, ∀ t : X v →* ℂˣ,
      ∑ w : W v, (t (σ v w m) : ℂ) = ∑ j ∈ F, c j * ev v j t)
    (hlocal : ∀ (P : Type) [AddCommGroup P] [Module ℂ P]
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π → CyclicSimple π →
      ∀ v : U, (∃ y : P, y ≠ 0 ∧ ∀ k ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k) y = y) →
        ∃ t : X v →* ℂˣ, Spherical (K v.val) (a v) (ev v)
          (fun h => π (RestrictedProduct.mulSingle K v.val h)) t)
    (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ)
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hplaces : ∀ F : Finset U, ∃ x : V, x ≠ 0 ∧
      (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
      ∀ v ∈ F, ∀ j, ∀ ℓ : V →ₗ[ℂ] ℂ,
        (∫ h in DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val),
          ℓ (τ (RestrictedProduct.mulSingle K v.val h) x) ∂(μ v)) =
          ℓ (ev v j (r v (s v)) • x)) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K U, π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v) (ev v) (fun h => π (RestrictedProduct.mulSingle K v.val h))
        (∃ t, sat t) ∧ ∀ t, sat t →
          orbit (σ v) t = orbit (σ v) (r v (s v)) := by
  obtain ⟨E, hE, hfinite⟩ := packFinite G K U ρ τ hτ hK hU L hgood hbad J
    (fun v j x => ∀ ℓ : V →ₗ[ℂ] ℂ,
        (∫ h in DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val),
          ℓ (τ (RestrictedProduct.mulSingle K v.val h) x) ∂(μ v)) =
          ℓ (ev v j (r v (s v)) • x)) hplaces
  exact haarTransfer G K U A ρ S X W J σ s r a μ (fun v => hK v.val) hm ev hspan hlocal V τ hτ E hfinite

end LiuSynthesis

#print axioms LiuSynthesis.uniformTransfer
#print axioms LiuSynthesis.uniformHaar
