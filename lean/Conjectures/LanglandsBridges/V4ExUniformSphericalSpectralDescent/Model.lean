import Mathlib
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel

set_option maxHeartbeats 400000 in
theorem US.fromModel : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : Representation ℂ G V)
      (B K I J : Subgroup G) (a : B) (M : Submodule ℂ V),
    let fixed := fun (L : Subgroup G) (x : V) => ∀ g ∈ L, ρ g x = x
    let inv := fun U : Submodule ℂ V => ∀ g : G, ∀ x ∈ U, ρ g x ∈ U
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let right := fun (L : Subgroup G) (f : G → ℂ) => ∀ g ∈ L, tr g f = f
    let stable := fun U : Submodule ℂ (G → ℂ) => ∀ g : G, ∀ f ∈ U, tr g f ∈ U
    let op := fun (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) (f : G → ℂ) =>
      ∑ i, c i • tr (g i) f
    J ≤ I → I ≤ K → IsOpen (J : Set G) → IsCompact (J : Set G) →
    IsOpen (I : Set G) → IsCompact (I : Set G) → IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val) →
    (∀ x : V, IsLocallyConstant (fun g => ρ g x)) →
    (∀ g : G, ∀ x : V, ‖ρ g x‖ = ‖x‖) →
    (∀ x, x ∈ M ↔ fixed J x) → FiniteDimensional ℂ M →
    (∀ U : Submodule ℂ V, inv U → U ⊓ M ≠ ⊥ →
      (∀ W : Submodule ℂ V, W ≤ U → inv W → W ≠ ⊥ → W = U) →
      ∃ (χ : B →* ℂˣ) (P Y W : Submodule ℂ (G → ℂ)) (Q : W →ₗ[ℂ] V),
      (∀ b : B, b.val ∈ K → χ b = 1) ∧
      (∀ L : Subgroup G, L ≤ K → IsOpen (L : Set G) →
        ∃ n : ℕ, ∀ i : I, ∃ b : B, ∃ l : L, χ b = 1 ∧
          a.val ^ n * i.val * (a.val ^ n)⁻¹ = b.val * l.val) ∧
      (∀ f, f ∈ P ↔ ((∀ b : B, ∀ x, f (b.val * x) = (χ b : ℂ) * f x) ∧
        ∃ L : Subgroup G, IsOpen (L : Set G) ∧ right L f)) ∧
      (∀ f, f ∈ Y ↔ f ∈ P ∧ right I f) ∧
      (∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y → Z ≠ ⊥ →
        (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
          (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) → Z = Y) ∧
      W ≤ P ∧ stable W ∧ LinearMap.range Q = U ∧
      ∀ g (x y : W), y.val = tr g x.val → Q y = ρ g (Q x)) →
    ∀ U : Submodule ℂ V, inv U → U ⊓ M ≠ ⊥ →
      (∀ W : Submodule ℂ V, W ≤ U → inv W → W ≠ ⊥ → W = U) →
      ∃ x ∈ U, x ≠ 0 ∧ fixed K x) := by
  classical
  intro G V _ _ _ _ _ _ ρ B K I J a M fixed inv tr right stable op
    _ hik _ _ hio hic hko hkc hbk _ _ _ _ hh U hu hm hs
  obtain ⟨χ,P,Y,W,Q,hχ,hc,hp,hy,hsimp,hw,hwst,hq,he⟩ := hh U hu hm hs
  have h := Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel
    G B K I χ a P Y hik hio hic hko hkc hbk hχ hc hp hy
  let Z := Q.ker.map W.subtype
  have hz : Z ≤ W := by
    rintro _ ⟨w,_,rfl⟩
    exact w.property
  have hzs : stable Z := by
    rintro g _ ⟨w,hw0,rfl⟩
    let y : W := ⟨tr g w.val,hwst g _ w.property⟩
    refine ⟨y,LinearMap.mem_ker.mpr ?_,rfl⟩
    rw [he g w y rfl,LinearMap.mem_ker.mp hw0,map_zero]
  have hlt : Z < W := by
    refine lt_of_le_not_ge hz ?_
    intro hle
    apply hm
    apply eq_bot_iff.mpr
    rintro x ⟨hx,_⟩
    rw [← hq] at hx
    obtain ⟨w,rfl⟩ := hx
    obtain ⟨v,hv,hvw⟩ := hle w.property
    have e : v = w := Subtype.ext hvw
    subst v
    exact LinearMap.mem_ker.mp hv
  obtain ⟨f,_,hf,_,ht⟩ := h.2.2.2.2 hsimp
  obtain ⟨hfw,hfz⟩ := ht W Z hlt hw hwst hzs
  let w : W := ⟨f,hfw⟩
  refine ⟨Q w, hq ▸ LinearMap.mem_range_self Q w, ?_, ?_⟩
  · exact fun e => hfz ⟨w,LinearMap.mem_ker.mpr e,rfl⟩
  · intro g hg
    exact (he g w w (hf g hg).symm).symm
