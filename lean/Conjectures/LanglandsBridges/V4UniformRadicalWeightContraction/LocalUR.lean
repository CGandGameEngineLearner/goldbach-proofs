import Mathlib

open Filter Topology

namespace UniformRad
variable {E : Type} [Field E] {n : ℕ} {H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}

private lemma inv_upper (d : Fin n → ℤ) (x : H)
    (hx : ∀ i j, d i ≤ d j → x.val.val i j = (1 : Matrix (Fin n) (Fin n) E) i j) :
    ∀ i j, d i ≤ d j → (x⁻¹).val.val i j = (1 : Matrix (Fin n) (Fin n) E) i j := by
  classical
  intro i j hij
  let S := Finset.univ.filter fun k =>
    d k ≤ d j ∧ (x⁻¹).val.val k j ≠ (1 : Matrix (Fin n) (Fin n) E) k j
  by_contra he
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S d ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hij, he⟩⟩
  obtain ⟨hkj,hbad⟩ := (Finset.mem_filter.mp hk).2
  have mul : x.val.val * (x⁻¹).val.val = 1 := x.val.val_inv
  apply hbad
  have h := congrArg (fun M => M k j) mul
  change (x.val.val * (x⁻¹).val.val) k j = _ at h
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at h
  · simpa only [hx k k le_rfl, Matrix.one_apply_eq, one_mul] using h
  · intro l _ hl
    by_cases hkl : d k ≤ d l
    · rw [hx k l hkl, Matrix.one_apply_ne (Ne.symm hl), zero_mul]
    · have hlj : d l < d j := lt_of_lt_of_le (lt_of_not_ge hkl) hkj
      have hh : (x⁻¹).val.val l j = (1 : Matrix (Fin n) (Fin n) E) l j := by
        by_contra hn
        exact hkl (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlj.le,hn⟩))
      rw [hh, Matrix.one_apply_ne (ne_of_apply_ne d hlj.ne), mul_zero]
  · simp

private lemma diag_inv (d : Fin n → ℤ) (t : Eˣ) (a : H)
    (ha : a.val.val = Matrix.diagonal (fun i => (t.val) ^ d i)) :
    (a⁻¹).val.val = Matrix.diagonal (fun i => (t.val) ^ (-d i)) := by
  apply (show IsUnit a.val.val from a.val.isUnit).mul_right_inj.mp
  change a.val.val * a.val.inv = _
  rw [a.val.val_inv, ha, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ t.ne_zero)]

variable [TopologicalSpace E] [IsTopologicalRing E]

private theorem shrink (d : Fin n → ℤ) (s : Eˣ)
    (hs : Tendsto (fun m : ℕ => s.val ^ m) atTop (𝓝 0))
    (a : ℕ → Fin n → ℤ) (ha : ∀ (m : ℕ) i j, d j < d i → (m : ℤ) ≤ a m i - a m j)
    (t : ℕ → H) (ht : ∀ m, (t m).val.val = Matrix.diagonal (fun i => s.val ^ a m i))
    (u : ℕ → H) (hu : ∀ m i j, d i ≤ d j → (u m).val.val i j =
      (1 : Matrix (Fin n) (Fin n) E) i j)
    (f : Filter ℕ) (hf : f ≤ atTop) (v : H) (hv : Tendsto u f (𝓝 v)) :
    Tendsto (fun m => (t m * u m * (t m)⁻¹).val.val) f (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have e (m : ℕ) : (t m * u m * (t m)⁻¹).val.val i j =
      s.val ^ (a m i - a m j) * (u m).val.val i j := by
    change ((t m).val.val * (u m).val.val * ((t m)⁻¹).val.val) i j = _
    rw [ht m, diag_inv (a m) s (t m) (ht m), Matrix.mul_diagonal,
      Matrix.diagonal_mul, sub_eq_add_neg, zpow_add₀ s.ne_zero]
    ring
  simp only [e]
  by_cases hij : d i ≤ d j
  · simp only [fun m => hu m i j hij]
    by_cases h : i = j
    · subst j
      simp only [sub_self, zpow_zero, one_mul]
      exact tendsto_const_nhds
    · simp only [Matrix.one_apply_ne h, mul_zero]
      exact tendsto_const_nhds
  · have hgap (m : ℕ) := ha m i j (lt_of_not_ge hij)
    let b := fun m => (a m i - a m j).toNat
    have hb : Tendsto b atTop atTop :=
      tendsto_atTop_mono (f := id) (fun m => by
        change m ≤ (a m i - a m j).toNat
        have := hgap m
        omega) tendsto_id
    have hpow : Tendsto (fun m => s.val ^ (a m i - a m j)) f (𝓝 0) := by
      refine ((hs.comp hb).mono_left hf).congr (fun m => ?_)
      change s.val ^ (a m i - a m j).toNat = _
      have h : 0 ≤ a m i - a m j := (Int.natCast_nonneg m).trans (hgap m)
      rw [← zpow_natCast, Int.toNat_of_nonneg h]
    have hval : Continuous (fun x : H => x.val.val i j) :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
    rw [Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact hij le_rfl)]
    simpa only [Function.comp_def, zero_mul] using hpow.mul ((hval.tendsto v).comp hv)

theorem local_contraction (d : Fin n → ℤ) (C W : Set H)
    (hC : IsCompact C) (hW : W ∈ 𝓝 1) (s : Eˣ)
    (hs : Tendsto (fun m : ℕ => s.val ^ m) atTop (𝓝 0)) :
    ∃ m : ℕ, ∀ a : Fin n → ℤ, (∀ i j, d j < d i → (m : ℤ) ≤ a i - a j) →
      ∀ t : H, t.val.val = Matrix.diagonal (fun i => s.val ^ a i) →
      ∀ u ∈ C, (∀ i j, d i ≤ d j → u.val.val i j = (1 : Matrix (Fin n) (Fin n) E) i j) →
        t * u * t⁻¹ ∈ W := by
  classical
  by_contra! h
  choose a ha ht using h
  choose t ht hu using ht
  choose u hu hrad hbad using hu
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have hmem : C ∈ Filter.map u (f : Filter ℕ) := Filter.mem_map.mpr (Eventually.of_forall hu)
  obtain ⟨v, _, hv⟩ := hC.ultrafilter_le_nhds (f.map u) (le_principal_iff.mpr hmem)
  have hlim : Tendsto u (f : Filter ℕ) (𝓝 v) := hv
  have hfv : (f : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h₁ := shrink d s hs a ha t ht u hrad f hfv v hlim
  have h₂ := shrink d s hs a ha t ht (fun m => (u m)⁻¹)
    (fun m => inv_upper d (u m) (hrad m)) f hfv v⁻¹ hlim.inv
  have hcon : Tendsto (fun m => t m * u m * (t m)⁻¹) (f : Filter ℕ) (𝓝 (1 : H)) := by
    apply tendsto_subtype_rng.mpr
    apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    have h₃ : Tendsto (fun m => ((t m * u m * (t m)⁻¹)⁻¹).val.val) (f : Filter ℕ) (𝓝 1) := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using h₂
    exact h₁.prodMk_nhds ((MulOpposite.continuous_op.tendsto
      (1 : Matrix (Fin n) (Fin n) E)).comp h₃)
  obtain ⟨m, hm⟩ := (hcon.eventually hW).exists
  exact hbad m hm

end UniformRad
