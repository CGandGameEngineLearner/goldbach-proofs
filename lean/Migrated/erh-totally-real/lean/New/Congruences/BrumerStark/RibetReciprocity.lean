import New.Congruences.BrumerStark.RibetNablaComparison

/-! # Comparing the global reciprocity and Ribet classes

Dasgupta–Kakde §6.2 and Theorem 9.8 compare two global classes by their restrictions to
the class field. A central element of the abelian quotient acts on coefficients with
invertible difference from the identity. Its commutators give both uniqueness up to
coboundary and the surjectivity on the class term. -/

namespace ERH.DKRibet

open LinearMap Submodule New.OddPart.RitterWeiss

variable {R G Q V : Type*} [CommRing R] [Group G] [CommGroup Q]
  [AddCommGroup V] [Module R V]

/-- The commutator used in DK (159), with τ placed first. -/
def kernelCommutator (π : G →* Q) (τ g : G) : π.ker :=
  ⟨(τ*g) * (g*τ)⁻¹, by
    change π ((τ*g) * (g*τ)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (π g) (π τ), mul_inv_cancel]⟩

/-- Conjugate a class-field element before applying reciprocity. -/
def kernelConjugate (π : G →* Q) (g : G) (n : π.ker) : π.ker :=
  ⟨g * n.val * g⁻¹, by
    change π (g * n.val * g⁻¹) = 1
    simp [show π n.val = 1 from n.property]⟩

/-- Formula (159) with any unit χ(τ)−1. At complex conjugation this is half the
reciprocity value of [g,τ]. It extends an equivariant homomorphism on the class-field
kernel and vanishes at τ. The representative is explicit in the original coefficient
module. -/
def reciprocityCocycle (π : G →* Q) (τ : G) (w : Rˣ) (ray : π.ker → V) (g : G) : V :=
  (↑w⁻¹ : R) • ray (kernelCommutator π τ g)

theorem reciprocityCocycle_spec (π : G →* Q) (χ : G →* Rˣ)
    (τ : G) (w : Rˣ) (hw : (χ τ : R) - 1 = w) (ray : π.ker → V)
    (hm : ∀ n m, ray (n*m) = ray n + ray m)
    (he : ∀ g n, ray (kernelConjugate π g n) = (χ g : R) • ray n) :
    let l := reciprocityCocycle π τ w ray
    (∀ g h, l (g*h) = l g + (χ g : R) • l h) ∧
    (∀ n : π.ker, l n.val = ray n) ∧ l τ = 0 := by
  intro l
  have h1 : ray 1 = 0 := by simpa using (hm 1 1).symm
  have hinv (n : π.ker) : ray n⁻¹ = -ray n := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hm, inv_mul_cancel, h1]
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    have hprod : kernelCommutator π τ (g*h) =
        kernelCommutator π τ g * kernelConjugate π g (kernelCommutator π τ h) := by
      apply Subtype.ext
      change (τ*(g*h))*((g*h)*τ)⁻¹ =
        ((τ*g)*(g*τ)⁻¹) * (g*((τ*h)*(h*τ)⁻¹)*g⁻¹)
      group
    dsimp only [l, reciprocityCocycle]
    rw [hprod, hm, he, smul_add, smul_comm (↑w⁻¹ : R) (χ g : R)]
  · intro n
    have hn : kernelCommutator π τ n = kernelConjugate π τ n * n⁻¹ := by
      apply Subtype.ext
      change (τ*n.val)*(n.val*τ)⁻¹ = (τ*n.val*τ⁻¹) * n.val⁻¹
      group
    dsimp only [l, reciprocityCocycle]
    rw [hn, hm, he, hinv, ← sub_eq_add_neg]
    rw [show (χ τ : R) • ray n - ray n = ((χ τ : R)-1) • ray n by rw [sub_smul, one_smul],
      hw, ← mul_smul, Units.inv_mul, one_smul]
  · have hz : kernelCommutator π τ τ = 1 := Subtype.ext (mul_inv_cancel _)
    simp [l, reciprocityCocycle, hz, h1]

theorem continuous_reciprocityCocycle [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace V] [ContinuousConstSMul R V] (π : G →* Q) (τ : G)
    (w : Rˣ) (ray : π.ker → V) (h : Continuous ray) :
    Continuous (reciprocityCocycle π τ w ray) := by
  apply Continuous.const_smul
  apply h.comp
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_id).mul (continuous_id.mul continuous_const).inv

/-- If two twisted cocycles agree on the kernel of an abelian quotient, their
difference is the coboundary of the difference of their values at τ divided by χ(τ)−1.
The character is automatically trivial on the commutators appearing in the proof. -/
theorem equal_on_kernel_coboundary (π : G →* Q) (χ : G →* Rˣ)
    (f k : G → V)
    (hf : ∀ g h, f (g*h) = f g + (χ g : R) • f h)
    (hk : ∀ g h, k (g*h) = k g + (χ g : R) • k h)
    (hres : ∀ g ∈ π.ker, f g = k g) (τ : G) (w : Rˣ) (hw : (χ τ : R) - 1 = w) :
    ∀ g, f g = k g + ((χ g : R) - 1) • ((↑w⁻¹ : R) • (f τ - k τ)) := by
  let d (g : G) := f g - k g
  have hd (g h) : d (g*h) = d g + (χ g : R) • d h := by
    dsimp only [d]
    rw [hf, hk, smul_sub]
    abel
  intro g
  let c := (τ*g) * (g*τ)⁻¹
  have hc : c ∈ π.ker := by
    change π c = 1
    simp only [c, map_mul, map_inv]
    rw [mul_comm (π g) (π τ), mul_inv_cancel]
  have hχ : χ c = 1 := by
    simp only [c, map_mul, map_inv]
    rw [mul_comm (χ g) (χ τ), mul_inv_cancel]
  have hd0 : d c = 0 := sub_eq_zero.mpr (hres c hc)
  have hcg : c * (g*τ) = τ*g := by simp [c, mul_assoc]
  have he := congrArg d hcg
  rw [hd c, hd0, hχ, Units.val_one, one_smul, zero_add, hd g, hd τ] at he
  have hmul : (w : R) • d g = ((χ g : R) - 1) • d τ := by
    rw [← hw, sub_smul, sub_smul, one_smul, one_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he.symm)
  have hv := congrArg (fun x : V ↦ (↑w⁻¹ : R) • x) hmul
  rw [← smul_comm ((χ g : R) - 1) (↑w⁻¹ : R)] at hv
  simp only [← mul_smul, Units.inv_mul, one_smul] at hv
  change f g = k g + ((χ g : R) - 1) • ((↑w⁻¹ : R) • d τ)
  exact eq_add_of_sub_eq' (by simpa only [mul_smul] using hv)

/-- The normalized cocycle is the image of (159) on every Galois element once the
two maps agree on Artin classes. Evaluation at one commutator suffices. -/
theorem map_reciprocityCocycle {A : Type*} [AddCommGroup A] [Module R A]
    (π : G →* Q) (χ : G →* Rˣ) (κ : G → V)
    (hk : ∀ g h, κ (g*h) = κ g + (χ g : R) • κ h)
    (τ : G) (hτ : κ τ = 0) (w : Rˣ) (hw : (χ τ : R) - 1 = w)
    (ray : π.ker → A) (α : A →ₗ[R] V) (hrec : ∀ n : π.ker, α (ray n) = κ n.val) (g : G) :
    α (reciprocityCocycle π τ w ray g) = κ g := by
  let c := kernelCommutator π τ g
  have hχ : χ c.val = 1 := by
    simp only [c, kernelCommutator, map_mul, map_inv]
    rw [mul_comm (χ g) (χ τ), mul_inv_cancel]
  have he : κ (c.val * (g*τ)) = κ (τ*g) := by
    congr 1
    simp [c, kernelCommutator, mul_assoc]
  rw [hk c.val, hk g, hk τ, hτ, hχ, Units.val_one, one_smul, smul_zero, add_zero, zero_add] at he
  have hc : κ c.val = (w : R) • κ g := by
    rw [← hw, sub_smul, one_smul]
    exact eq_sub_of_add_eq he
  change α ((↑w⁻¹ : R) • ray c) = κ g
  rw [map_smul, hrec, hc, ← mul_smul, Units.inv_mul, one_smul]

/-- The α map in (124) has image exactly B⁰. Artin reciprocity generates the class
term through the restriction of λ, and the ordinary class agrees with αλ on that subgroup. -/
theorem range_of_reciprocity {A : Type*} [AddCommGroup A] [Module R A]
    (π : G →* Q) (χ : G →* Rˣ) (κ : G → V)
    (hk : ∀ g h, κ (g*h) = κ g + (χ g : R) • κ h)
    (τ : G) (hτ : κ τ = 0) (hu : IsUnit ((χ τ : R) - 1))
    (α : A →ₗ[R] V) (l : G → A) (hrec : ∀ g ∈ π.ker, α (l g) = κ g)
    (hgen : span R (l '' (π.ker : Set G)) = ⊤) :
    α.range = span R (Set.range κ) := by
  rw [← span_restricted_cocycle π χ κ hk τ hτ hu, ← Submodule.map_top, ← hgen, Submodule.map_span]
  congr 1
  rw [Set.image_image]
  exact Set.image_congr (fun g hg ↦ hrec g hg)


variable {ι L₀ L₁ G₀ G₁ : Type*}
  [Fintype ι] [DecidableEq ι] [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]

/-- DK (124)–(127), from reciprocity on the kernel and one explicit snake-map computation
per place. Both vertical epimorphisms are constructed. The equality of cohomology classes,
the range of α, and the choice of compatible lifts are consequences. -/
theorem nabla_surjects_of_reciprocity (P : TateSquare R L₀ L₁ G₀ G₁)
    (π : G →* Q) (χ : G →* Rˣ) (H : ι → Subgroup G) (κ : G → V) (lines : ι → V)
    (hk : ∀ g h, κ (g*h) = κ g + (χ g : R) • κ h) (τ : G) (hτ : κ τ = 0)
    (w : Rˣ) (hw : (χ τ : R) - 1 = w)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : R) • (-lines v) - (-lines v))
    (hgen : span R (Set.range κ ∪ Set.range lines) = ⊤)
    (places : ker (onCokernels P) ≃ₗ[R] (∀ v, R ⧸ placeIdeal χ H v))
    (ray : π.ker → (ker P.glob ⧸ range (onKernels P)))
    (hm : ∀ n m, ray (n*m) = ray n + ray m)
    (he : ∀ g n, ray (kernelConjugate π g n) = (χ g : R) • ray n)
    (hArtin : span R (Set.range ray) = ⊤)
    (α : (ker P.glob ⧸ range (onKernels P)) →ₗ[R] V)
    (hrec : ∀ n : π.ker, α (ray n) = κ n.val)
    (hsnake : ∀ v, ∃ x : Nabla P, places (placeProjection P x) = Pi.single v 1 ∧
      ∀ g : H v, classInclusion P (ray (kernelCommutator π τ g.val)⁻¹) =
        (-(w : R)) • (((χ g.val : R) - 1) • x)) :
    ∃ (β : Nabla P →ₗ[R] V)
      (γ : (∀ v, R ⧸ placeIdeal χ H v) →ₗ[R] (V ⧸ span R (Set.range κ))),
      Function.Surjective β ∧ Function.Surjective γ ∧ β.comp (classInclusion P) = α ∧
      (span R (Set.range κ)).mkQ.comp β = γ.comp (places.toLinearMap.comp (placeProjection P)) := by
  let l := reciprocityCocycle π τ w ray
  obtain ⟨_, hray, _⟩ := reciprocityCocycle_spec π χ τ w hw ray hm he
  have hr (g) (hg : g ∈ π.ker) : α (l g) = κ g := by
    rw [show l g = ray ⟨g,hg⟩ from hray ⟨g,hg⟩]
    exact hrec ⟨g,hg⟩
  have him : l '' (π.ker : Set G) = Set.range ray := by
    ext a
    exact ⟨fun ⟨g,hg,ha⟩ ↦ ⟨⟨g,hg⟩, (hray ⟨g,hg⟩).symm.trans ha⟩,
      fun ⟨n,hn⟩ ↦ ⟨n.val,n.property,(hray n).trans hn⟩⟩
  have hα := range_of_reciprocity π χ κ hk τ hτ (hw ▸ w.isUnit) α l hr (him ▸ hArtin)
  have hcl := map_reciprocityCocycle π χ κ hk τ hτ w hw ray α hrec
  apply nabla_surjects_of_local_classes P χ H κ lines hloc hgen places α hα
  intro v y hy
  obtain ⟨x, hx, hs⟩ := hsnake v
  have hyx : y - x ∈ range (classInclusion P) := by
    rw [range_classInclusion, mem_ker, map_sub, sub_eq_zero]
    exact places.injective (hy.trans hx.symm)
  have h1 : ray 1 = 0 := by simpa using (hm 1 1).symm
  have hi (n : π.ker) : ray n⁻¹ = -ray n := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hm, inv_mul_cancel, h1]
  have hlocal (g : H v) : classInclusion P (l g.val) = ((χ g.val : R) - 1) • x := by
    have h := hs g
    rw [hi, map_neg, neg_smul, neg_inj] at h
    dsimp only [l, reciprocityCocycle]
    rw [map_smul, h, ← mul_smul, Units.inv_mul, one_smul]
  obtain ⟨b, hb⟩ := hyx
  refine ⟨α b, hα ▸ (show α b ∈ α.range from ⟨b,rfl⟩), fun g ↦ ?_⟩
  refine ⟨l g.val + ((χ g.val : R) - 1) • b, ?_, ?_⟩
  · rw [map_add, map_smul, hb, hlocal g, smul_sub]
    abel
  · rw [map_add, map_smul, show α (l g.val) = _ from hcl g.val]

end ERH.DKRibet
