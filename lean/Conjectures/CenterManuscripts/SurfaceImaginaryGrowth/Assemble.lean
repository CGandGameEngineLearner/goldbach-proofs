import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.PolyCount

/-! Abstract counting assembly (steps S3 and S5 of PLAN.md).
A family of sets S H of 4-tuples of lattice points, bounded by H, containing finitely many
pairwise distinct polynomial curves t mapsto (t, p1 t, p2 t, p3 t) of common maximal degree j,
such that every other point has a small first coordinate and every fibre is small.
Then the count of S H divided by H^(2/j) tends to a positive constant. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Polynomial

/-- Evaluation of a polynomial tuple. -/
noncomputable def pev {U : Type} (p : U → Fin 4 → ℂ[X]) (u : U) (t : ℂ) : Fin 4 → ℂ :=
  fun i => (p u i).eval t

/-- Parameter region of one family. -/
def Nreg (ω : ℂ) {U : Type} (p : U → Fin 4 → ℂ[X]) (u : U) (B : ℝ) : Set ℂ :=
  {t : ℂ | (∃ x y : ℤ, t = x + y * ω) ∧ ∀ i, ‖(p u i).eval t‖ ≤ B}

/-- Collision parameters of two distinct families. -/
def Col {U : Type} (p : U → Fin 4 → ℂ[X]) : Set ℂ :=
  {t | ∃ u u', u ≠ u' ∧ pev p u t = pev p u' t}

lemma pev_zero {U : Type} (p : U → Fin 4 → ℂ[X]) (hX : ∀ u, p u 0 = X) (u : U) (t : ℂ) :
    pev p u t 0 = t := by
  simp [pev, hX]

lemma pev_inj {U : Type} (p : U → Fin 4 → ℂ[X]) (hX : ∀ u, p u 0 = X) (u : U) :
    Function.Injective (pev p u) := by
  intro s t h
  have := congrFun h 0
  rwa [pev_zero p hX, pev_zero p hX] at this

lemma col_finite {U : Type} [Fintype U] (p : U → Fin 4 → ℂ[X])
    (hinj : Pairwise fun u u' => p u ≠ p u') : (Col p).Finite := by
  have hsub : Col p ⊆ ⋃ u : U, ⋃ u' : U, {t | u ≠ u' ∧ pev p u t = pev p u' t} := by
    rintro t ⟨u, u', h⟩
    exact Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨u', h⟩⟩
  refine Set.Finite.subset (Set.finite_iUnion fun u => Set.finite_iUnion fun u' => ?_) hsub
  by_cases huu : u = u'
  · subst huu
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hinj huu)
    have hne : p u i - p u' i ≠ 0 := sub_ne_zero.2 hi
    refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
    rintro t ⟨_, ht⟩
    have := congrFun ht i
    simp only [pev] at this
    simp [Polynomial.IsRoot, this]

lemma nreg_finite (ω : ℂ) (hω : ω.im ≠ 0) {U : Type} (p : U → Fin 4 → ℂ[X])
    (hX : ∀ u, p u 0 = X) (u : U) (B : ℝ) : (Nreg ω p u B).Finite := by
  refine (disk_finite ω hω (B ^ 2)).subset ?_
  rintro t ⟨h1, h2⟩
  have := h2 0
  rw [hX u, eval_X] at this
  exact ⟨h1, by nlinarith [norm_nonneg t]⟩

/-- Linear upper bound for the disk count. -/
lemma disk_upper (ω : ℂ) (hω : ω.im ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ,
    ({z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R}.ncard : ℝ) ≤ C * (|R| + 1) := by
  obtain ⟨κ, hκ0, hκ⟩ := disk_count ω hω
  have ev := hκ.eventually (gt_mem_nhds (show κ < κ + 1 by linarith))
  obtain ⟨R0, hR0⟩ := (ev.and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  set C0 : ℝ := ({z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R0}.ncard : ℝ) with hC0
  have hC0n : 0 ≤ C0 := Nat.cast_nonneg _
  refine ⟨C0 + κ + 1, by linarith, fun R => ?_⟩
  have hR1 : 0 ≤ |R| := abs_nonneg R
  rcases le_or_gt R R0 with h | h
  · have : ({z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R}.ncard : ℝ) ≤ C0 := by
      have hsub : {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R} ⊆
          {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R0} := fun z hz => ⟨hz.1, hz.2.trans h⟩
      have h' := Set.ncard_le_ncard hsub (disk_finite ω hω R0)
      rw [hC0]
      exact_mod_cast h'
    nlinarith [mul_nonneg hC0n hR1, mul_nonneg hκ0.le hR1]
  · obtain ⟨h1, h2⟩ := hR0 R h.le
    rw [Nat.card_coe_set_eq, div_lt_iff₀ h2] at h1
    nlinarith [le_abs_self R, mul_nonneg hC0n hR1, mul_nonneg hκ0.le hR1]

/-- The abstract count. -/
theorem abstract_count (ω : ℂ) (hω : ω.im ≠ 0) {U : Type} [Fintype U] [Nonempty U]
    (p : U → Fin 4 → ℂ[X]) (j : ℕ) (hj : 0 < j)
    (hX : ∀ u, p u 0 = X) (hdeg : ∀ u i, (p u i).natDegree ≤ j)
    (hlead : ∀ u, ∃ i, (p u i).coeff j ≠ 0) (hinj : Pairwise fun u u' => p u ≠ p u')
    (S : ℕ → Set (Fin 4 → ℂ))
    (hbox : ∀ (H : ℕ) v, v ∈ S H → ∀ i, (∃ x y : ℤ, v i = x + y * ω) ∧ ‖v i‖ ≤ (H : ℝ))
    (hfam : ∀ (H : ℕ) u t, (∃ x y : ℤ, t = x + y * ω) → (∀ i, ‖(p u i).eval t‖ ≤ (H : ℝ)) →
      pev p u t ∈ S H)
    (L M : ℕ → ℝ)
    (hrest : ∀ (H : ℕ) v, v ∈ S H → (∃ u, v = pev p u (v 0)) ∨ ‖v 0‖ ≤ L H)
    (hmult : ∀ (H : ℕ) t, ({v | v ∈ S H ∧ v 0 = t}.ncard : ℝ) ≤ M H)
    (hsmall : Tendsto (fun H : ℕ => (L H ^ 2 + 1) * M H / (H : ℝ) ^ (2 / (j : ℝ)))
      atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ (∀ H, (S H).Finite) ∧
      Tendsto (fun H : ℕ => ((S H).ncard : ℝ) / (H : ℝ) ^ (2 / (j : ℝ))) atTop (𝓝 c) := by
  classical
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have he0 : 0 < 2 / (j : ℝ) := div_pos two_pos hj'
  -- finiteness
  have hfin : ∀ H, (S H).Finite := by
    intro H
    refine (Set.Finite.pi (t := fun _ : Fin 4 =>
      {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ (H : ℝ) ^ 2})
      (fun _ => disk_finite ω hω _)).subset ?_
    intro v hv i _
    obtain ⟨h1, h2⟩ := hbox H v hv i
    exact ⟨h1, by nlinarith [norm_nonneg (v i)]⟩
  -- family constants
  have hc : ∀ u, ∃ c : ℝ, 0 < c ∧ Tendsto (fun H : ℕ =>
      ((Nreg ω p u H).ncard : ℝ) / (H : ℝ) ^ (2 / (j : ℝ))) atTop (𝓝 c) := by
    intro u
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
      (fun i => ‖(p u i).coeff j‖) Finset.univ_nonempty
    obtain ⟨i1, hi1⟩ := hlead u
    have ha : 0 < ‖(p u i0).coeff j‖ :=
      lt_of_lt_of_le (norm_pos_iff.2 hi1) (hi0 i1 (Finset.mem_univ _))
    obtain ⟨c, hc0, -, hcl⟩ := poly_count ω hω (p u) j hj _ (hdeg u)
      (fun i => hi0 i (Finset.mem_univ _)) i0 rfl ha
    refine ⟨c, hc0, ?_⟩
    have := hcl.comp tendsto_natCast_atTop_atTop
    refine this.congr (fun H => ?_)
    rw [Function.comp_apply, Nat.card_coe_set_eq]
    rfl
  choose c hc0 hcl using hc
  obtain ⟨C, hC0, hCb⟩ := disk_upper ω hω
  have hColf := col_finite p hinj
  -- the family part and the rest
  set Fam : Set (Fin 4 → ℂ) := {v | ∃ u, v = pev p u (v 0)} with hFam
  have hM0 : ∀ H, 0 ≤ M H := fun H => le_trans (Nat.cast_nonneg _) (hmult H 0)
  -- rest bound
  have hR : ∀ H : ℕ, ((S H \ Fam).ncard : ℝ) ≤ C * (L H ^ 2 + 1) * M H := by
    intro H
    set D : Set ℂ := {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ L H ^ 2} with hD
    have hDf : D.Finite := disk_finite ω hω _
    have hsub : S H \ Fam ⊆ ⋃ t ∈ hDf.toFinset, {v | v ∈ S H ∧ v 0 = t} := by
      rintro v ⟨hv, hvF⟩
      have hL := (hrest H v hv).resolve_left hvF
      refine Set.mem_iUnion₂.2 ⟨v 0, ?_, hv, rfl⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨(hbox H v hv 0).1, by nlinarith [norm_nonneg (v 0)]⟩
    have hU : (⋃ t ∈ hDf.toFinset, {v | v ∈ S H ∧ v 0 = t}).Finite :=
      (hfin H).subset (by
        intro v hv
        obtain ⟨t, -, hv'⟩ := Set.mem_iUnion₂.1 hv
        exact hv'.1)
    have h1 := Set.ncard_le_ncard hsub hU
    have h2 := Finset.set_ncard_biUnion_le hDf.toFinset (fun t => {v | v ∈ S H ∧ v 0 = t})
    have h3 : (∑ t ∈ hDf.toFinset, (({v | v ∈ S H ∧ v 0 = t}).ncard : ℝ)) ≤
        hDf.toFinset.card * M H := by
      have := Finset.sum_le_card_nsmul hDf.toFinset
        (fun t => (({v | v ∈ S H ∧ v 0 = t}).ncard : ℝ)) (M H) (fun t _ => hmult H t)
      simpa [nsmul_eq_mul] using this
    have h4 : (hDf.toFinset.card : ℝ) ≤ C * (L H ^ 2 + 1) := by
      have := hCb (L H ^ 2)
      rw [abs_of_nonneg (sq_nonneg _)] at this
      rw [← Set.ncard_eq_toFinset_card D hDf]
      exact this
    have h12 : ((S H \ Fam).ncard : ℝ) ≤
        ∑ t ∈ hDf.toFinset, (({v | v ∈ S H ∧ v 0 = t}).ncard : ℝ) := by
      exact_mod_cast h1.trans h2
    calc ((S H \ Fam).ncard : ℝ) ≤ hDf.toFinset.card * M H := h12.trans h3
      _ ≤ C * (L H ^ 2 + 1) * M H := mul_le_mul_of_nonneg_right h4 (hM0 H)
  -- family upper bound
  have hFu : ∀ H : ℕ, ((S H ∩ Fam).ncard : ℝ) ≤ ∑ u, ((Nreg ω p u H).ncard : ℝ) := by
    intro H
    have hsub : S H ∩ Fam ⊆ ⋃ u ∈ (Finset.univ : Finset U), pev p u '' Nreg ω p u H := by
      rintro v ⟨hv, u, hu⟩
      refine Set.mem_iUnion₂.2 ⟨u, Finset.mem_univ _, v 0, ⟨(hbox H v hv 0).1, fun i => ?_⟩,
        hu.symm⟩
      have := (hbox H v hv i).2
      rw [hu] at this
      simpa [pev] using this
    have hU : (⋃ u ∈ (Finset.univ : Finset U), pev p u '' Nreg ω p u H).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _)
        (fun u _ => (nreg_finite ω hω p hX u H).image _)
    have h1 := Set.ncard_le_ncard hsub hU
    have h2 := Finset.set_ncard_biUnion_le (Finset.univ : Finset U)
      (fun u => pev p u '' Nreg ω p u H)
    simp only [Set.ncard_image_of_injective _ (pev_inj p hX _)] at h2
    exact_mod_cast h1.trans h2
  -- family lower bound
  have hFl : ∀ H : ℕ, ∑ u, ((Nreg ω p u H).ncard : ℝ) - Fintype.card U * (Col p).ncard ≤
      ((S H ∩ Fam).ncard : ℝ) := by
    intro H
    set G : U → Set (Fin 4 → ℂ) := fun u => pev p u '' (Nreg ω p u H \ Col p) with hG
    have hGf : ∀ u, (G u).Finite := fun u =>
      ((nreg_finite ω hω p hX u H).subset Set.sdiff_subset).image _
    have hdisj : Pairwise (Function.onFun Disjoint G) := by
      intro u u' huu
      rw [Function.onFun, Set.disjoint_left]
      rintro v ⟨t, ⟨-, htc⟩, rfl⟩ ⟨t', ⟨-, -⟩, hv⟩
      have h0 := congrFun hv 0
      rw [pev_zero p hX, pev_zero p hX] at h0
      subst h0
      exact htc ⟨u, u', huu, hv.symm⟩
    have hsub : (⋃ u, G u) ⊆ S H ∩ Fam := by
      intro v hv
      obtain ⟨u, t, ⟨ht, -⟩, rfl⟩ := Set.mem_iUnion.1 hv
      exact ⟨hfam H u t ht.1 ht.2, u, by rw [pev_zero p hX]⟩
    have h1 := Set.ncard_le_ncard hsub ((hfin H).subset Set.inter_subset_left)
    rw [Set.ncard_iUnion_of_finite hGf hdisj, finsum_eq_sum_of_fintype] at h1
    have h2 : ∀ u, ((Nreg ω p u H).ncard : ℝ) - (Col p).ncard ≤ (G u).ncard := by
      intro u
      rw [hG, Set.ncard_image_of_injective _ (pev_inj p hX u)]
      have e1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Nreg ω p u H) (Col p)
        (nreg_finite ω hω p hX u H)
      have e2 := Set.ncard_le_ncard (Set.inter_subset_right (s := Nreg ω p u H)) hColf
      have e1' : ((Nreg ω p u H ∩ Col p).ncard : ℝ) + ((Nreg ω p u H \ Col p).ncard : ℝ) =
          (Nreg ω p u H).ncard := by exact_mod_cast e1
      have e2' : ((Nreg ω p u H ∩ Col p).ncard : ℝ) ≤ (Col p).ncard := by exact_mod_cast e2
      linarith
    have h3 : ∑ u, ((Nreg ω p u H).ncard : ℝ) - Fintype.card U * (Col p).ncard ≤
        ∑ u, ((G u).ncard : ℝ) := by
      have := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset U)) => h2 u)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have h1' : (∑ u, ((G u).ncard : ℝ)) ≤ ((S H ∩ Fam).ncard : ℝ) := by exact_mod_cast h1
    linarith
  -- the split
  have hsplit : ∀ H : ℕ, ((S H).ncard : ℝ) = ((S H ∩ Fam).ncard : ℝ) + ((S H \ Fam).ncard : ℝ) := by
    intro H
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (S H) Fam (hfin H)
    exact_mod_cast this.symm
  -- limits
  have hpow : Tendsto (fun H : ℕ => (H : ℝ) ^ (2 / (j : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun H : ℕ => ((H : ℝ) ^ (2 / (j : ℝ)))⁻¹) atTop (𝓝 0) :=
    hpow.inv_tendsto_atTop
  have hsum : Tendsto (fun H : ℕ => ∑ u, ((Nreg ω p u H).ncard : ℝ) / (H : ℝ) ^ (2 / (j : ℝ)))
      atTop (𝓝 (∑ u, c u)) := tendsto_finsetSum _ (fun u _ => hcl u)
  have hlow : Tendsto (fun H : ℕ => ∑ u, ((Nreg ω p u H).ncard : ℝ) / (H : ℝ) ^ (2 / (j : ℝ)) -
      (Fintype.card U * (Col p).ncard) * ((H : ℝ) ^ (2 / (j : ℝ)))⁻¹) atTop
      (𝓝 (∑ u, c u - (Fintype.card U * (Col p).ncard) * 0)) :=
    hsum.sub (hinv.const_mul _)
  have hupp : Tendsto (fun H : ℕ => ∑ u, ((Nreg ω p u H).ncard : ℝ) / (H : ℝ) ^ (2 / (j : ℝ)) +
      C * ((L H ^ 2 + 1) * M H / (H : ℝ) ^ (2 / (j : ℝ)))) atTop
      (𝓝 (∑ u, c u + C * 0)) :=
    hsum.add (hsmall.const_mul _)
  rw [mul_zero, sub_zero] at hlow
  rw [mul_zero, add_zero] at hupp
  refine ⟨∑ u, c u, Finset.sum_pos (fun u _ => hc0 u) Finset.univ_nonempty, hfin, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hHp : (0 : ℝ) < (H : ℝ) ^ (2 / (j : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hH) _
    rw [← Finset.sum_div, ← div_eq_mul_inv, ← sub_div]
    apply div_le_div_of_nonneg_right _ hHp.le
    rw [hsplit H]
    have := hFl H
    have : (0 : ℝ) ≤ ((S H \ Fam).ncard : ℝ) := Nat.cast_nonneg _
    linarith
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hHp : (0 : ℝ) < (H : ℝ) ^ (2 / (j : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hH) _
    rw [← Finset.sum_div, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hHp.le
    rw [hsplit H]
    have := hFu H
    have := hR H
    nlinarith

end SurfaceImaginaryGrowth
