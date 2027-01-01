import Conjectures.LanglandsBridges.GlobalFunctorialityAllGoodPlaces
import Conjectures.LanglandsBridges.SatakeOrbitCharacterSeparation
import Conjectures.LanglandsBridges.NormalizedHaarHeckeTranslates

namespace LiuSynthesis
open Conjectures.LanglandsBridges

/-- Orbit as a set, in the precomposition convention. -/
def orbit {X W : Type} [CommGroup X] [Group W] (σ : W →* MulAut X)
    (s : X →* ℂˣ) : Set (X →* ℂˣ) :=
  {u | ∃ w : W, ∀ m : X, u m = s (σ w m)}

lemma orbit_eq {X W : Type} [CommGroup X] [Group W] (σ : W →* MulAut X)
    {s t : X →* ℂˣ} (h : ∃ w : W, ∀ m : X, s m = t (σ w m)) :
    orbit σ s = orbit σ t := by
  obtain ⟨w, hw⟩ := h
  ext u
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨w*v, fun m => by rw [hv, hw, map_mul]; rfl⟩
  · rintro ⟨v, hv⟩
    refine ⟨w⁻¹*v, fun m => ?_⟩
    rw [hv, hw]
    change t (σ v m) = t ((σ w * σ (w⁻¹ * v)) m)
    rw [← map_mul, mul_inv_cancel_left]

/-- Occurrence, smoothness and admissibility, with the same fields as the imported criterion. -/
def Occurs {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ G A) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  (∃ B : Submodule ℂ A, (∀ a, ∀ x ∈ B, ρ a x ∈ B) ∧
    ∃ q : B →ₗ[ℂ] V, Function.Surjective q ∧
      ∀ a (x y : B), y.val = ρ a x.val → q y = π a (q x)) ∧
  (∀ x : V, IsLocallyConstant (fun a => π a x)) ∧
  ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
    ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
      ∀ x, Iff (x ∈ D) (∀ a ∈ L, π a x = x)

def CyclicSimple {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  ∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤

section Places
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

abbrev Adeles := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite

/-- No condition on the size of U. Outside U the subgroup is trivial. -/
def level (U : Set I) : Subgroup (Adeles G K) where
  carrier := {a | (∀ i ∈ U, a i ∈ K i) ∧ ∀ i ∉ U, a i = 1}
  one_mem' := ⟨fun i _ => (K i).one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun i hi => (K i).mul_mem (ha.1 i hi) (hb.1 i hi),
      fun i hi => show a i * b i = 1 by rw [ha.2 i hi, hb.2 i hi, one_mul]⟩
  inv_mem' := by
    intro a ha
    exact ⟨fun i hi => (K i).inv_mem (ha.1 i hi),
      fun i hi => show (a i)⁻¹ = 1 by rw [ha.2 i hi, inv_one]⟩

def Reps {H : Type} [Group H] (L : Subgroup H) (a : H) (n : ℕ) (b : Fin n → H) : Prop :=
  (∀ z : H, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ j, (b j)⁻¹ * z ∈ L) ∧
  (∀ j k, (b j)⁻¹ * b k ∈ L → j = k)

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

/-- Local spherical parameter expressed by its action on the entire local fixed space. -/
def Spherical {H X J : Type} [Group H] [CommGroup X] (L : Subgroup H)
    (a : J → H) (ev : J → (X →* ℂˣ) → ℂ) {P : Type} [AddCommGroup P] [Module ℂ P]
    (π : H → Module.End ℂ P) (t : X →* ℂˣ) : Prop :=
  ∀ y : P, (∀ k ∈ L, π k y = y) →
    ∀ (j : J) (d : ℕ) (p : Fin d → H), Reps L (a j) d p →
      ∑ i, π (p i) y = ev j t • y

omit [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
lemma fixedSingle (U : Set I) (v : U) (k : G v.val) (hk : k ∈ K v.val) :
    RestrictedProduct.mulSingle K v.val k ∈ level G K U := by
  constructor
  · intro i _
    by_cases h : i = v.val
    · subst i
      simpa using hk
    · simp [h]
  · intro i hi
    have h : i ≠ v.val := fun e => hi (e.symm ▸ v.property)
    simp [h]

/-- Conditional on the local spectral dictionary, spanning of orbit sums by
normalized Satake transforms, and finite solvability in one fixed space. -/
theorem simultaneousTransfer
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
    (hτ : Occurs ρ τ) (E : Submodule ℂ V) [FiniteDimensional ℂ E]
    (hfinite : ∀ F : Finset (Σ v : U, J v), ∃ x ∈ E, x ≠ 0 ∧
      (∀ g ∈ level G K U, τ g x = x) ∧ ∀ t ∈ F,
        ∑ i, τ (RestrictedProduct.mulSingle K t.1.val (b t.1 t.2 i)) x =
          ev t.1 t.2 (r t.1 (s t.1)) • x) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K U, π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v) (ev v) (fun h => π (RestrictedProduct.mulSingle K v.val h))
        (∃ t, sat t) ∧ ∀ t, sat t →
          orbit (σ v) t = orbit (σ v) (r v (s v)) := by
  classical
  let g (v : U) (j : J v) (i : Fin (n v j)) : Adeles G K :=
    RestrictedProduct.mulSingle K v.val (b v j i)
  have transfer := GlobalFunctorialityAllGoodPlaces (Adeles G K) A U ρ (level G K U)
    J n g (fun _ _ _ => 1) S (fun v => X v →* ℂˣ) s r ev
  obtain ⟨P, iP, mP, π, hπ, hirr, x, hx, hK, ht⟩ := transfer.mpr
    ⟨V, inferInstance, inferInstance, τ, hτ, E, inferInstance, by
      intro F
      obtain ⟨y, hy, hy0, hyK, hyF⟩ := hfinite F
      exact ⟨y, hy, hy0, hyK, fun t h => by simpa only [one_smul] using hyF t h⟩⟩
  refine ⟨P, iP, mP, π, hπ, hirr, x, hx, hK, ?_⟩
  intro v
  have fixed : ∀ k ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k) x = x :=
    fun k hk => hK _ (fixedSingle G K U v k hk)
  refine ⟨hlocal P π hπ hirr v ⟨x, hx, fixed⟩, ?_⟩
  intro t ht'
  have heigen := ht' x fixed
  have eq (j : J v) : ev v j t = ev v j (r v (s v)) := by
    apply smul_left_injective ℂ hx
    change ev v j t • x = ev v j (r v (s v)) • x
    rw [← heigen j _ _ (hb v j)]
    simpa only [one_smul] using ht v j
  refine orbit_eq (σ v) ((SatakeOrbitCharacterSeparation (X v) (W v) (σ v) t (r v (s v))).mp ?_)
  intro m
  obtain ⟨F, c, h⟩ := hspan v m
  rw [h t, h (r v (s v))]
  exact Finset.sum_congr rfl fun j _ => by rw [eq j]

/-- The finite tests can be posed directly as normalized Haar integrals
of scalar matrix coefficients. No coset choices are required as input. -/
theorem haarTransfer
    (U : Set I) (A : Type) [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    (S X W J : U → Type) [∀ v, CommGroup (X v)] [∀ v, Group (W v)] [∀ v, Fintype (W v)]
    (σ : ∀ v, W v →* MulAut (X v))
    (s : ∀ v, S v) (r : ∀ v, S v → (X v →* ℂˣ))
    (a : ∀ v, J v → G v.val)
    [∀ i, T2Space (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ v : U, MeasureTheory.Measure (G v.val)) [∀ v, (μ v).IsHaarMeasure]
    (hc : ∀ v : U, IsCompact (K v.val : Set (G v.val)))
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
    (hτ : Occurs ρ τ) (E : Submodule ℂ V) [FiniteDimensional ℂ E]
    (hfinite : ∀ F : Finset (Σ v : U, J v), ∃ x ∈ E, x ≠ 0 ∧
      (∀ g ∈ level G K U, τ g x = x) ∧ ∀ t ∈ F, ∀ ℓ : V →ₗ[ℂ] ℂ,
        (∫ h in DoubleCoset.doubleCoset (a t.1 t.2) (K t.1.val) (K t.1.val),
          ℓ (τ (RestrictedProduct.mulSingle K t.1.val h) x) ∂(μ t.1)) =
          ℓ (ev t.1 t.2 (r t.1 (s t.1)) • x)) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K U, π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v) (ev v) (fun h => π (RestrictedProduct.mulSingle K v.val h))
        (∃ t, sat t) ∧ ∀ t, sat t →
          orbit (σ v) t = orbit (σ v) (r v (s v)) := by
  classical
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have existsReps (v : U) (j : J v) :
      ∃ n, ∃ b : Fin n → G v.val, Reps (K v.val) (a v j) n b :=
    (NormalizedHaarHeckeTranslates (G v.val) (Adeles G K) V
      (RestrictedProduct.mulSingleMonoidHom K v.val) τ (μ v) (K v.val) (a v j) 0
      (hc v) (hop v.val) (hm v) (fun k _ => map_zero _)).1
  choose n b hb using existsReps
  apply simultaneousTransfer G K U A ρ S X W J σ s r a n b hb ev hspan hlocal V τ hτ E
  intro F
  obtain ⟨x, hx, hx0, hxK, htest⟩ := hfinite F
  refine ⟨x, hx, hx0, hxK, ?_⟩
  rintro ⟨v, j⟩ ht
  obtain ⟨y, _, hy, hint⟩ := (NormalizedHaarHeckeTranslates (G v.val) (Adeles G K) V
    (RestrictedProduct.mulSingleMonoidHom K v.val) τ (μ v) (K v.val) (a v j) x
    (hc v) (hop v.val) (hm v) (fun k hk => hxK _ (fixedSingle G K U v k hk))).2
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub]
  apply sub_eq_zero.mpr
  exact (congrArg ℓ (hy _ _ (hb v j))).symm.trans
    ((hint ℓ).trans (htest ⟨v, j⟩ ht ℓ))

end Places
end LiuSynthesis

#print axioms LiuSynthesis.simultaneousTransfer
#print axioms LiuSynthesis.haarTransfer
