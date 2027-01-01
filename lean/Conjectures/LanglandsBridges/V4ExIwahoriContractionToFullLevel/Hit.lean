import Conjectures.LanglandsBridges.V225Part5AuxiliaryLevelRemoval


theorem IW.hit : (by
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
    (∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U →
      ∃ f ∈ U, f ∈ Y ∧ f 1 = 1)) := by
  classical
  intro G _ _ _ _ B K I χ a V Y tr fixed stable op simpleCorner simpleInd
    hIK hIo hIc hKo hKc hBK hχ hcontract hV hY U hu hn hst
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hf0
  change f p ≠ 0 at hp
  let d := tr p f
  have hd : d ∈ U := hst p _ hf
  have hd1 : d 1 ≠ 0 := by simpa [d, tr] using hp
  obtain ⟨hdB, L, ho, hfix⟩ := (hV _).mp (hu hd)
  obtain ⟨n, h⟩ := hcontract (L ⊓ K) inf_le_right (ho.inter hKo)
  let A : B := a ^ n
  let v := tr A.val⁻¹ d
  have hv : v ∈ U := hst _ _ hd
  have hvI (i : I) : v i.val = v 1 := by
    obtain ⟨b,l,hb,he⟩ := h i
    have he' : i.val * A.val⁻¹ = (A⁻¹ * b).val * l.val := by
      change _ = A.val⁻¹ * b.val * l.val
      rw [mul_assoc, ← he]
      change _ = A.val⁻¹ * (A.val * i.val * A.val⁻¹)
      group
    have hh : d l.val = d 1 := by
      simpa [tr] using congrFun (hfix l.val l.property.1) 1
    have hh' := hdB A⁻¹ 1
    rw [Subgroup.coe_inv, mul_one] at hh'
    change d (i.val * A.val⁻¹) = d (1 * A.val⁻¹)
    rw [he', hdB, hh, map_mul, hb, mul_one, one_mul, hh']
  have hv1 : v 1 ≠ 0 := by
    change d (1 * A.val⁻¹) ≠ 0
    rw [one_mul, ← Subgroup.coe_inv, ← mul_one (A⁻¹).val, hdB]
    exact mul_ne_zero (Units.ne_zero _) hd1
  let ρ : Representation ℂ I (G → ℂ) :=
    { toFun := fun i =>
        { toFun := tr i.val
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_one' := by
        apply LinearMap.ext
        intro f
        funext x
        change f (x * (1 : I).val) = f x
        simp
      map_mul' := by
        intro i j
        apply LinearMap.ext
        intro f
        funext x
        change f (x * (i*j).val) = f (x * i.val * j.val)
        rw [Subgroup.coe_mul, mul_assoc] }
  obtain ⟨_, P, hopen, hPf⟩ := (hV _).mp (hu hv)
  have hlc : IsLocallyConstant (fun i : I => ρ i v) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro i
    have ho' := hopen.preimage (show Continuous (fun j : I => i.val⁻¹*j.val) by fun_prop)
    filter_upwards [ho'.mem_nhds (show i ∈ _ by simp)] with j hj
    funext x
    change v (x * j.val) = v (x * i.val)
    have hh := congrFun (hPf (i.val⁻¹ * j.val) hj) (x * i.val)
    simpa [tr, mul_assoc] using hh
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp hIc
  let R : (G → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  obtain ⟨w, hw, hw1, hwfix, _⟩ := auxCompactRestrictionLift ℂ I (G → ℂ) ℂ ρ R U v hv
    (fun i x hx => hst i.val x hx) hlc (fun i => by
      change v (1 * i.val) = v 1
      rw [one_mul, hvI])
  change w 1 = v 1 at hw1
  have hwY : w ∈ Y := (hY _).mpr ⟨hu hw, fun i hi => hwfix ⟨i, hi⟩⟩
  refine ⟨(v 1)⁻¹ • w, U.smul_mem _ hw, Y.smul_mem _ hwY, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hw1, inv_mul_cancel₀ hv1]
