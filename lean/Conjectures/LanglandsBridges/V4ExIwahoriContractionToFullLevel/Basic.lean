import Mathlib

theorem IW.basic : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (B K I : Subgroup G) (χ : B →* ℂˣ) (a : B)
      (V Y : Submodule ℂ (G → ℂ)),
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let fixed := fun (J : Subgroup G) (f : G → ℂ) => ∀ j ∈ J, tr j f = f
    let stable := fun U : Submodule ℂ (G → ℂ) => ∀ g : G, ∀ f ∈ U, tr g f ∈ U
    let op := fun (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) (f : G → ℂ) =>
      ∑ i, c i • tr (g i) f
    let simpleCorner := ∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y → Z ≠ ⊥ →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) → Z = Y
    let simpleInd := ∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U → U = V
    I ≤ K → IsOpen (I : Set G) → IsCompact (I : Set G) →
    IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val) →
    (∀ b : B, b.val ∈ K → χ b = 1) →
    (∀ L : Subgroup G, L ≤ K → IsOpen (L : Set G) →
      ∃ n : ℕ, ∀ i : I, ∃ b : B, ∃ l : L, χ b = 1 ∧
        a.val ^ n * i.val * (a.val ^ n)⁻¹ = b.val * l.val) →
    (∀ f, f ∈ V ↔ ((∀ b : B, ∀ x, f (b.val * x) = (χ b : ℂ) * f x) ∧
      ∃ L : Subgroup G, IsOpen (L : Set G) ∧ fixed L f)) →
    (∀ f, f ∈ Y ↔ f ∈ V ∧ fixed I f) →
    stable V ∧ ∃ f ∈ V, fixed K f ∧ f 1 = 1) := by
  classical
  intro G _ _ _ _ B K I χ a V Y tr fixed stable op simpleCorner simpleInd hIK hIo hIc hKo hKc hBK hχ hco hV hY
  constructor
  · intro g f hf
    obtain ⟨he,L,ho,hf⟩ := (hV f).mp hf
    apply (hV _).mpr
    constructor
    · intro b x
      dsimp [tr]
      rw [mul_assoc,he]
    · let J := L.comap (MulAut.conj g⁻¹).toMonoidHom
      refine ⟨J, ho.preimage (show Continuous (fun x : G => g⁻¹ * x * g⁻¹⁻¹) by fun_prop), ?_⟩
      intro j hj
      have hm : g⁻¹ * j * g ∈ L := by
        change g⁻¹ * j * g⁻¹⁻¹ ∈ L at hj
        rwa [inv_inv] at hj
      funext x
      have eq := congrFun (hf _ hm) (x*g)
      simpa [tr,mul_assoc] using eq
  · have dec := hBK
    choose b k hk using dec
    let f := fun x => (χ (b x) : ℂ)
    have val (c : B) (y : K) : f (c.val * y.val) = (χ c : ℂ) := by
      let x := c.val * y.val
      have hm : ((c⁻¹ * b x : B) : G) ∈ K := by
        change c.val⁻¹ * (b x).val ∈ K
        have ht : (b x).val = c.val * y.val * (k x).val⁻¹ :=
          eq_mul_inv_of_mul_eq (hk x).symm
        rw [ht, ← mul_assoc, inv_mul_cancel_left]
        exact K.mul_mem y.property (K.inv_mem (k x).property)
      have h := hχ _ hm
      rw [map_mul,map_inv,inv_mul_eq_one] at h
      exact congrArg (fun u : ℂˣ => (u : ℂ)) h.symm
    have hfix : fixed K f := by
      intro j hj
      funext x
      obtain ⟨c,y,rfl⟩ := hBK x
      change f (c.val * y.val * j) = f (c.val * y.val)
      rw [mul_assoc, val c y]
      exact val c (y * ⟨j,hj⟩)
    refine ⟨f, (hV f).mpr ⟨?_,K,hKo,hfix⟩, hfix, ?_⟩
    · intro c x
      obtain ⟨d,y,rfl⟩ := hBK x
      rw [← mul_assoc, val d y]
      exact (val (c*d) y).trans (by rw [map_mul,Units.val_mul])
    · simpa using val 1 1
