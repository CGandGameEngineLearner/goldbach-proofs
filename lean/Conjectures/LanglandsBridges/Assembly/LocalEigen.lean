import Mathlib

namespace V1Assembly
open MeasureTheory
set_option maxHeartbeats 1500000

/-- A spherical eigenvector generates a representation with at most one fixed line.
Average scalar-valued matrix coefficients so that W needs no topology. -/
theorem localEigen (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup W] [Module ℂ W] (K : Subgroup G)
    (π : Representation ℂ G W) (z : W) (n : G → ℕ) (p : ∀ h, Fin (n h) → G)
    (c : G → ℂ) (hK : IsOpen (K : Set G) ∧ IsCompact (K : Set G))
    (hl : ∀ w, IsLocallyConstant (fun g => π g w))
    (hp : ∀ h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K)
      (∃ j, (p h j)⁻¹*x ∈ K)) ∧ (∀ j k, (p h j)⁻¹*p h k ∈ K → j = k))
    (he : ∀ h, ∑ j, π (p h j) z = c h • z) (hz : ∀ k ∈ K, π k z = z)
    (y : W) (hy : y ∈ Submodule.span ℂ (Set.range (fun g => π g z)))
    (hky : ∀ k ∈ K, π k y = y) : y ∈ Submodule.span ℂ ({z} : Set W) := by
  classical
  by_contra h
  obtain ⟨L, hLy, hker⟩ := Submodule.exists_le_ker_of_notMem h
  have hLz : L z = 0 := hker (Submodule.subset_span (Set.mem_singleton z))
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.2
  let _ : MeasurableSpace ↥K := borel ↥K
  let _ : BorelSpace ↥K := ⟨rfl⟩
  let μ : Measure ↥K := Measure.haar
  let φ := fun (w : W) (k : ↥K) => L (π k.val⁻¹ w)
  have hint (w : W) : Integrable (φ w) μ := by
    have hcont : Continuous (φ w) :=
      (((hl w).comp L).continuous).comp (continuous_subtype_val.inv)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : W →ₗ[ℂ] ℂ := {
    toFun := fun w => ∫ k, φ w k ∂μ
    map_add' := by
      intro x y
      simpa only [φ, map_add] using integral_add (hint x) (hint y)
    map_smul' := by
      intro a x
      simpa only [φ, map_smul, RingHom.id_apply] using
        integral_smul (μ := μ) a (φ x) }
  have hA (w : W) (k : ↥K) : A (π k.val w) = A w := by
    change (∫ x, φ (π k.val w) x ∂μ) = ∫ x, φ w x ∂μ
    rw [← integral_mul_left_eq_self (μ := μ) (φ w) k⁻¹]
    simp only [φ, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul,
      mul_apply_eq_comp]
  have hfix (w : W) (hw : ∀ k ∈ K, π k w = w) : A w = μ.real Set.univ • L w := by
    have e : φ w = fun _ => L w := funext fun k => congrArg L (hw _ (K.inv_mem k.property))
    change (∫ x, φ w x ∂μ) = _
    rw [e, integral_const]
  have hAz : A z = 0 := by rw [hfix z hz, hLz, smul_zero]
  have hspan : Submodule.span ℂ (Set.range (fun g => π g z)) ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change A (π g z) = 0
    have eq (j : Fin (n g)) : A (π (p g j) z) = A (π g z) := by
      have hm := (hp g).1 (p g j) |>.mpr ⟨j, by simp⟩
      obtain ⟨a,ha,b,hb,eq⟩ := DoubleCoset.mem_doubleCoset.mp hm
      rw [eq, map_mul, mul_apply_eq_comp, hz b hb, map_mul, mul_apply_eq_comp]
      exact hA (π g z) ⟨a,ha⟩
    obtain ⟨j, _⟩ := ((hp g).1 g).mp (DoubleCoset.mem_doubleCoset_self K K g)
    have hh := congrArg A (he g)
    simp only [map_sum, eq, map_smul, hAz, smul_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)))
  have hAy : A y = 0 := hspan hy
  rw [hfix y hky] at hAy
  exact hLy ((smul_eq_zero.mp hAy).resolve_left (ne_of_gt measureReal_univ_pos))

#print axioms localEigen
end V1Assembly
