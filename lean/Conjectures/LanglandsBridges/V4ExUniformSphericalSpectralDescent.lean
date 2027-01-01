import Conjectures.LanglandsBridges.V4ExUniformSphericalSpectralDescent.Model
import Conjectures.LanglandsBridges.V4ExUniformSphericalSpectralDescent.Average
import Conjectures.LanglandsBridges.V4ExUniformSphericalSpectralDescent.Orbit
import Conjectures.LanglandsBridges.V4ExUniformSphericalSpectralDescent.Compress

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4ExUniformSphericalSpectralDescent : (by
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
    ∃ (A : Module.End ℂ V) (S : Finset G),
      (∀ x : V, ∃ F : Finset V, (F : Set V) = Set.range (fun k : K => ρ k.val x) ∧
        A x = (F.card : ℂ)⁻¹ • ∑ y ∈ F, y) ∧
      S.card ≤ Module.finrank ℂ M ∧
      (∀ x ∈ M, x ≠ 0 → ∃ g ∈ S, A (ρ g x) ≠ 0 ∧ fixed K (A (ρ g x)) ∧
        A (ρ g x) ∈ Submodule.span ℂ (Set.range (fun h => ρ h x)) ∧
        ∀ T : Module.End ℂ V, (∀ h, Commute T (ρ h)) →
          ∀ c : ℂ, T x = c • x → T (A (ρ g x)) = c • A (ρ g x)) ∧
      (∀ x ∈ M, ∀ T : Module.End ℂ V, (∀ h, Commute T (ρ h)) →
        (T x = 0 ↔ ∀ g ∈ S, T (A (ρ g x)) = 0))) := by
  classical
  intro G V _ _ _ _ _ _ ρ B K I J a M fixed inv tr right stable op
    hji hik hjo hjc hio hic hko hkc hbk hl hn hm hfd hh
  have hf := US.fromModel G V ρ B K I J a M hji hik hjo hjc hio hic hko hkc hbk hl hn hm hfd hh
  obtain ⟨P,hp,hpf,_,hip,_⟩ := US.average ρ J hjc hl hn
  obtain ⟨A,ha,haf,hfix,_,hc⟩ := US.average ρ K hkc hl hn
  let f := fun g => A.comp (ρ g)
  let D := ⨅ g, (f g).ker
  have hd (y : V) : y ∈ D ↔ ∀ g, A (ρ g y) = 0 := by
    simp [D,Submodule.mem_iInf,f]
  have hst : US.Stable ρ D := by
    intro g y hy
    apply (hd _).mpr
    intro t
    simpa only [map_mul,Module.End.mul_apply] using (hd _).mp hy (t*g)
  have ht : ∀ x ∈ M, x ≠ 0 → ∃ g, f g x ≠ 0 := by
    intro x hx hx0
    by_contra! h
    have hm0 : D ⊓ M ≠ ⊥ :=
      (D ⊓ M : Submodule ℂ V).ne_bot_iff.mpr ⟨x,⟨(hd _).mpr h,hx⟩,hx0⟩
    obtain ⟨U,hU,hu,hmn,hs⟩ := US.simple ρ hn hm hp hpf hip D hst hm0
    obtain ⟨y,hy,hy0,hyf⟩ := hf U hu hmn hs
    have ey := (hd _).mp (hU hy) 1
    rw [map_one,Module.End.one_apply,hfix y hyf] at ey
    exact hy0 ey
  obtain ⟨S,hs,hts⟩ := US.compress f M ht
  have he (T : Module.End ℂ V) (hT : ∀ h, Commute T (ρ h)) (g : G) (x : V) :
      T (ρ g x) = ρ g (T x) := DFunLike.congr_fun (hT g).eq x
  refine ⟨A,S,ha,hs,?_,?_⟩
  · intro x hx hx0
    obtain ⟨g,hg,hg'⟩ := hts x hx hx0
    refine ⟨g,hg,hg',haf _,US.avg_mem ρ ha (US.orbitStable ρ x)
      (Submodule.subset_span ⟨g,rfl⟩),?_⟩
    intro T hT c e
    rw [hc T hT,he T hT,e,map_smul,map_smul]
  · intro x hx T hT
    constructor
    · intro h g _
      rw [hc T hT,he T hT,h,map_zero,map_zero]
    · intro h
      have htx : T x ∈ M := by
        apply (hm _).mpr
        intro g hg
        rw [← he T hT,(hm x).mp hx g hg]
      by_contra hne
      obtain ⟨g,hg,hg'⟩ := hts _ htx hne
      have hh := h g hg
      rw [hc T hT,he T hT] at hh
      exact hg' hh
