import Mathlib

namespace DGL

variable {k L Ω I : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]

private theorem control (u : I → L →ₐ[k] Ω) (B : Set Ω)
    (x : Ω) (hx : x ∈ IntermediateField.adjoin k (B ∪ ⋃ i, Set.range (u i))) :
    ∃ T : Finset L, ∀ σ : Ω ≃ₐ[k] Ω, (∀ i z, z ∈ T → σ (u i z) = u i z) →
      (∀ y ∈ B, σ y = y) → σ x = x := by
  classical
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with h | h
    · exact ⟨∅, fun _ _ hB => hB _ h⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨z, rfl⟩ := hi
      exact ⟨{z}, fun _ hT _ => hT i z (Finset.mem_singleton_self _)⟩
  | algebraMap y => exact ⟨∅, fun σ _ _ => σ.commutes y⟩
  | inv y _ ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨T, fun σ hf hB => by rw [map_inv₀, hT σ hf hB]⟩
  | add x y _ _ ix iy =>
    obtain ⟨S,hS⟩ := ix
    obtain ⟨T,hT⟩ := iy
    refine ⟨S ∪ T, fun σ hf hB => ?_⟩
    rw [map_add, hS σ (fun i z hz => hf i z (Finset.mem_union_left _ hz)) hB,
      hT σ (fun i z hz => hf i z (Finset.mem_union_right _ hz)) hB]
  | mul x y _ _ ix iy =>
    obtain ⟨S,hS⟩ := ix
    obtain ⟨T,hT⟩ := iy
    refine ⟨S ∪ T, fun σ hf hB => ?_⟩
    rw [map_mul, hS σ (fun i z hz => hf i z (Finset.mem_union_left _ hz)) hB,
      hT σ (fun i z hz => hf i z (Finset.mem_union_right _ hz)) hB]

variable [IsAlgClosed Ω]

private theorem adjustOne (u : I → L →ₐ[k] Ω) (t : L)
    (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i t))) z)
    (B : Set Ω) (x : Ω) :
    ∃ T : Finset L, ∀ σ : Ω ≃ₐ[k] Ω, (∀ i z, z ∈ T → σ (u i z) = u i z) →
      (∀ y ∈ B, σ y = y) → ∃ γ : Ω ≃ₐ[k] Ω,
      (∀ i z, γ (u i z) = u i z) ∧ (∀ y ∈ B, γ y = y) ∧ γ (σ x) = x := by
  classical
  let K := IntermediateField.adjoin k (B ∪ ⋃ i, Set.range (u i))
  have hu (i : I) (z : L) : u i z ∈ K :=
    IntermediateField.subset_adjoin k _ (Or.inr (Set.mem_iUnion.mpr ⟨i,z,rfl⟩))
  have hle : Algebra.adjoin k (Set.range (fun i => u i t)) ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hu i t
  have hK (z : Ω) : IsAlgebraic K z := (halg z).tower_top_of_subalgebra_le hle
  letI : Normal K Ω := { isAlgebraic := hK, splits' := fun _ => IsAlgClosed.splits _ }
  let p := minpoly K x
  choose T hT using fun j : ℕ => control u B (p.coeff j).val (p.coeff j).property
  refine ⟨(Finset.range (p.natDegree + 1)).biUnion T, fun σ hf hB => ?_⟩
  have he : Polynomial.aeval (σ x) p = 0 := by
    calc
      _ = σ (Polynomial.aeval x p) := by
        rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
        rw [show σ (algebraMap K Ω (p.coeff j)) = algebraMap K Ω (p.coeff j) from
          hT j σ (fun i z hz => hf i z (Finset.mem_biUnion.mpr ⟨j,hj,hz⟩)) hB]
      _ = 0 := by rw [show Polynomial.aeval x p = 0 from minpoly.aeval K x, map_zero]
  obtain ⟨γ,hγ⟩ := minpoly.exists_algEquiv_of_root (hK x) he
  exact ⟨γ.restrictScalars k, fun i z => γ.commutes ⟨u i z, hu i z⟩,
    fun y hy => γ.commutes ⟨y, IntermediateField.subset_adjoin k _ (Or.inl hy)⟩, hγ⟩

private theorem adjustFinite (u : I → L →ₐ[k] Ω) (t : L)
    (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i t))) z)
    (S : Finset Ω) (B : Set Ω) :
    ∃ T : Finset L, ∀ σ : Ω ≃ₐ[k] Ω, (∀ i z, z ∈ T → σ (u i z) = u i z) →
      (∀ y ∈ B, σ y = y) → ∃ γ : Ω ≃ₐ[k] Ω,
      (∀ i z, γ (u i z) = u i z) ∧ (∀ y ∈ B, γ y = y) ∧ ∀ x ∈ S, γ (σ x) = x := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨∅, fun _ _ _ => ⟨AlgEquiv.refl, fun _ _ => rfl, fun _ _ => rfl, by simp⟩⟩
  | @insert x S _ ih =>
    obtain ⟨T,hT⟩ := adjustOne u t halg B x
    obtain ⟨U,hU⟩ := ih (insert x B)
    refine ⟨T ∪ U, fun σ hf hB => ?_⟩
    obtain ⟨γ,hγ,hγB,hγx⟩ := hT σ (fun i z hz => hf i z (Finset.mem_union_left _ hz)) hB
    obtain ⟨δ,hδ,hδB,hδS⟩ := hU (σ.trans γ)
      (fun i z hz => by rw [AlgEquiv.trans_apply, hf i z (Finset.mem_union_right _ hz), hγ])
      (fun y hy => by
        rcases Set.mem_insert_iff.mp hy with rfl|hy
        · exact hγx
        · rw [AlgEquiv.trans_apply, hB y hy, hγB y hy])
    refine ⟨γ.trans δ, fun i z => by rw [AlgEquiv.trans_apply, hγ, hδ],
      fun y hy => by rw [AlgEquiv.trans_apply, hγB y hy, hδB y (Set.mem_insert_of_mem _ hy)], ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [AlgEquiv.trans_apply, hγx]
      exact hδB _ (Set.mem_insert _ _)
    · exact hδS _ hy

private theorem liftSurj {G H A : Type} [Group G] [Group H] [Monoid A]
    (π : G →* H) (hs : Function.Surjective π) (ρ : G →* A)
    (hρ : ∀ g, π g = 1 → ρ g = 1) :
    ∃ r : H →* A, ∀ g, r (π g) = ρ g := by
  choose v hv using hs
  have hc (g : G) : ρ (v (π g)) = ρ g := by
    have h := hρ (v (π g) * g⁻¹) (by rw [map_mul, hv, map_inv, mul_inv_cancel])
    calc
      _ = ρ (v (π g) * g⁻¹ * g) := by rw [inv_mul_cancel_right]
      _ = ρ g := by rw [map_mul, h, one_mul]
  refine ⟨{ toFun := fun x => ρ (v x), map_one' := hρ _ (hv 1), map_mul' := ?_ }, hc⟩
  intro a b
  simpa only [map_mul, hv] using hc (v a * v b)

theorem descent (u : I → L →ₐ[k] Ω) (t : L)
    (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i t))) z)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ))
    (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ))) (π : D →* (I → W))
    (hsur : Function.Surjective π)
    (hact : ∀ g i, (π g i).val.2 = g.val.2 i ∧
      (g.val.2 = 1 → ∀ z, u i ((π g i).val.1 z) = g.val.1 (u i z)))
    (hfull : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i z, σ (u i z) = u i z) → (σ,1) ∈ D)
    (hker : ∀ g : D, π g = 1 ↔ ∀ i z, g.val.1 (u i z) = u i z)
    {E : Type} [NormedField E] {n : ℕ} (ρ : D →* Matrix (Fin n) (Fin n) E)
    (hρ : ∀ g, π g = 1 → ρ g = 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : D, g.val.2 = 1 →
      (∀ z ∈ S, g.val.1 z = z) → ∀ a b, ‖(ρ g - 1) a b‖ < ε) :
    ∃! r : (I → W) →* Matrix (Fin n) (Fin n) E,
      (∀ g, r (π g) = ρ g) ∧
      ∀ ε : ℝ, 0 < ε → ∃ S : Finset L, ∀ w : I → W,
        (∀ i, (w i).val.2 = 1) → (∀ i, ∀ z ∈ S, (w i).val.1 z = z) →
        ∀ a b, ‖(r w - 1) a b‖ < ε := by
  obtain ⟨r,hr⟩ := liftSurj π hsur ρ hρ
  refine ⟨r,⟨hr, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨S,hS⟩ := hc ε hε
    obtain ⟨T,hT⟩ := adjustFinite u t halg S ∅
    refine ⟨T, fun w hw hf => ?_⟩
    obtain ⟨g,rfl⟩ := hsur w
    have hg : g.val.2 = 1 := funext fun i => (hact g i).1.symm.trans (hw i)
    obtain ⟨γ,hγ,_,hγS⟩ := hT g.val.1
      (fun i z hz => by rw [← (hact g i).2 hg, hf i z hz]) (by simp)
    let d : D := ⟨(γ,1), hfull γ hγ⟩
    have hd : π d = 1 := (hker d).2 hγ
    have hdeg : (d * g).val.2 = 1 := by
      change (1 : I → Multiplicative ℤ) * g.val.2 = 1
      rw [hg, one_mul]
    have h := hS (d * g) hdeg hγS
    rw [map_mul, hρ d hd, one_mul] at h
    rw [hr]
    exact h
  · intro r' hr'
    apply MonoidHom.ext
    intro w
    obtain ⟨g,rfl⟩ := hsur w
    exact (hr'.1 g).trans (hr g).symm

end DGL
