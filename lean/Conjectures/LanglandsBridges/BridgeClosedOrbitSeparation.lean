import Mathlib

theorem Cos.point {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ φ : A →ₐ[k] k, ∀ f ∈ I, φ f = 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  have hbij : Function.Bijective (Algebra.ofId k (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(AlgEquiv.ofBijective _ hbij).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  intro f hf
  have h : Ideal.Quotient.mkₐ k m f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hle hf)
  rw [AlgHom.comp_apply, h, map_zero]


theorem Conjectures.LanglandsBridges.BridgeClosedOrbitSeparation : (by
  classical
  exact
    ∀ (k G X : Type) [Field k] [Group G] [MulAction G X]
      (A : Subalgebra k (X → k)),
      let orb := fun x : X => Set.range (fun g : G => g • x)
      let cl := fun x : X => {y : X | ∀ f : A, (∀ g : G, f.val (g • x) = 0) → f.val y = 0}
      let inv := fun f : A => ∀ (g : G) (x : X), f.val (g • x) = f.val x
      (∀ φ : A →ₐ[k] k, ∃ x, ∀ f : A, φ f = f.val x) →
      IsAlgClosed k → Algebra.FiniteType k A →
      ∀ E : A →ₗ[k] A, E 1 = 1 → (∀ f, inv (E f)) →
      (∀ f, (E f).val ∈ Submodule.span k (Set.range fun g : G => (fun x => f.val (g • x)))) →
      ∀ x y, cl x = orb x → cl y = orb y →
        (∀ f : A, inv f → f.val x = f.val y) → ∃ g : G, g • x = y) := by
  intro k G X _ _ _ A orb cl inv hpt hk hft E hE1 hEinv hEspan x y hx hy hxy
  let I : X → Ideal A := fun x => ⨅ g : G,
    RingHom.ker ((Pi.evalRingHom (fun _ : X => k) (g • x)).comp A.val.toRingHom)
  have hI : ∀ x (f : A), f ∈ I x ↔ ∀ g : G, f.val (g • x) = 0 := by
    intro x f
    rw [Ideal.mem_iInf]
    exact Iff.rfl
  have hE0 : ∀ x (f : A), f ∈ I x → (E f).val x = 0 := by
    intro x f hf
    have h : Submodule.span k (Set.range fun g : G => (fun x => f.val (g • x))) ≤
        LinearMap.ker (LinearMap.proj x : (X → k) →ₗ[k] k) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact (hI x f).1 hf g
    exact h (hEspan f)
  have hne : I x ⊔ I y ≠ ⊤ := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
    have h1 := hE0 x a ha
    have h2 := hE0 y b hb
    have h3 := hxy (E a) (hEinv a)
    have h4 : (E a).val y + (E b).val y = 1 := by
      have h5 : E a + E b = 1 := by rw [← map_add, hab, hE1]
      exact congrFun (congrArg Subtype.val h5) y
    rw [← h3, h1, h2] at h4
    simp at h4
  obtain ⟨φ, hφ⟩ := Cos.point (k := k) _ hne
  obtain ⟨z, hz⟩ := hpt φ
  have hz0 : ∀ f ∈ I x ⊔ I y, f.val z = 0 := fun f hf => (hz f).symm.trans (hφ f hf)
  have h1 : z ∈ cl x := fun f hf => hz0 f ((Ideal.mem_sup_left ((hI x f).2 hf)))
  have h2 : z ∈ cl y := fun f hf => hz0 f ((Ideal.mem_sup_right ((hI y f).2 hf)))
  rw [hx] at h1
  rw [hy] at h2
  obtain ⟨g, hg⟩ := h1
  obtain ⟨h, hh⟩ := h2
  refine ⟨h⁻¹ * g, ?_⟩
  have hg' : g • x = z := hg
  have hh' : h • y = z := hh
  rw [mul_smul, hg', ← hh', inv_smul_smul]
