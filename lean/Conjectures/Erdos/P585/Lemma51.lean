import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.SpectralBridge

/-!
# Section 5 Lemma 5.1, BFS Ball Orientation, Eq (4.1), and Local-Dirichlet `Conc43` (`2612.05410v1`)

This module proves:
1. **Lemma 5.1 (`lemma51_main : Spec.Prop_Lemma51`, fully unconditional)**:
   vertex deletion preserving Condition (P), majority-extension energy bound (5.1),
   and small-set bound (5.2).
2. **BFS Ball Orientation, 5/2 Ball Growth, and Equation (4.1)**:
   orientation of radius-`k` balls under `BlockPartition.SatisfiesCycleCond`,
   walk-kernel bounds (`eq41_rwPow_le_of_cycleCond`, `eq41_rwPow_sq_sum_le`),
   and exponential ball growth (`ball_growth_five_halves`).
3. **Disjoint-Support Product Independence & Weighted Local-Dirichlet `Conc43` Wrapper**:
   connecting `FinProbSpace.pi` coordinate supports with `Conc43.concentration_on_L_43_of_conditionP`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Lemma 5.1 (`Spec.Prop_Lemma51`, Unconditional) -/

/-- One-step random-walk mass into `Z` equals `|N(x) ∩ Z| / d(x)`. -/
lemma rwMass_one_eq_card_div_deg {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (Z : Finset V) :
    Spec.rwMass H 1 x Z = ((H.neighborFinset x ∩ Z).card : ℝ) / (H.degree x : ℝ) := by
  unfold Spec.rwMass
  have h1 : ∀ y : V, Spec.rwPow H 1 x y = Spec.rwStep H x y := rwPow_one H x
  simp_rw [h1]
  unfold Spec.rwStep
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 1
  exact_mod_cast congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset, and_comm])

/-- Comparison of total Dirichlet energy on `H` and induced subgraph `H[W]` for `W = univ \ Z`. -/
lemma dirichletEnergy_le_induce_add_Z {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Z : Finset V) (f : V → ℝ) :
    let W : Finset V := Finset.univ \ Z
    dirichletEnergy H f ≤
      dirichletEnergy (Spec.induceFinset H W) (fun w => f w.1) +
        ∑ x ∈ Z, localDirichlet H x f := by
  intro W
  have hW_dir :
      2 * dirichletEnergy (Spec.induceFinset H W) (fun w => f w.1) =
        ∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ W, (f x - f y) ^ 2 := by
    unfold dirichletEnergy localDirichlet
    have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * ∑ w : W,
        ∑ u ∈ (Spec.induceFinset H W).neighborFinset w, (f w.1 - f u.1) ^ 2) =
        ∑ w : W, ∑ u ∈ (Spec.induceFinset H W).neighborFinset w, (f w.1 - f u.1) ^ 2 := by ring
    rw [h2, ← Finset.sum_coe_sort W]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Spec.induceFinset,
        SimpleGraph.induce_adj, Finset.mem_inter] at hu ⊢
      exact ⟨hu, u.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, Spec.induceFinset,
        SimpleGraph.induce_adj]
      exact hy.1
    · intro _ _; rfl
  have hWZ_cross :
      ∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ Z, (f x - f y) ^ 2 ≤
        ∑ z ∈ Z, localDirichlet H z f := by
    have h1 : ∀ x : V,
        ∑ y ∈ H.neighborFinset x ∩ Z, (f x - f y) ^ 2 =
          ∑ z ∈ Z, if H.Adj x z then (f x - f z) ^ 2 else 0 := by
      intro x
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    have hle :
        ∑ x ∈ W, (if H.Adj x z then (f x - f z) ^ 2 else 0) ≤
          ∑ x : V, (if H.Adj x z then (f x - f z) ^ 2 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun _ _ _ => by
        split_ifs <;> positivity
    refine le_trans hle ?_
    rw [← Finset.sum_filter]
    unfold localDirichlet
    have hfilt : Finset.univ.filter (fun x : V => H.Adj x z) = H.neighborFinset z := by
      ext x
      simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
    rw [hfilt]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => by ring)
  have htotal :
      2 * dirichletEnergy H f =
        (∑ x ∈ W, localDirichlet H x f) + ∑ x ∈ Z, localDirichlet H x f := by
    unfold dirichletEnergy
    have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * ∑ x : V, localDirichlet H x f) =
        ∑ x : V, localDirichlet H x f := by ring
    rw [h2]
    exact (Finset.sum_sdiff (s₁ := Z) (s₂ := Finset.univ) (Finset.subset_univ Z)).symm
  have hW_split :
      ∑ x ∈ W, localDirichlet H x f =
        (∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ W, (f x - f y) ^ 2) +
        (∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ Z, (f x - f y) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold localDirichlet
    have hdisj : Disjoint (H.neighborFinset x ∩ W) (H.neighborFinset x ∩ Z) := by
      refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hunion : (H.neighborFinset x ∩ W) ∪ (H.neighborFinset x ∩ Z) = H.neighborFinset x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  linarith only [hW_dir, hWZ_cross, htotal, hW_split]

/-- Indicator variance identity: for `{0, 1}`-valued `f`,
`degNormSq H (f - degMean H f) = (1 - degMean H f) * degNormSq H f`. -/
lemma degNormSq_sub_degMean_indicator {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ x : V, 0 < H.degree x) [Nonempty V]
    (f : V → ℝ) (hf : ∀ x : V, f x = 0 ∨ f x = 1) :
    degNormSq H (fun x => f x - degMean H f) = (1 - degMean H f) * degNormSq H f := by
  let Dtot : ℝ := ∑ x : V, (H.degree x : ℝ)
  have hDpos : 0 < Dtot :=
    Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hdeg x)) Finset.univ_nonempty
  have hsq : ∀ x : V, (f x) ^ 2 = f x := fun x => by rcases hf x with h | h <;> simp [h]
  have hsum_f : ∑ x : V, (H.degree x : ℝ) * f x = degNormSq H f := by
    rw [degNormSq_eq_sum_sq]
    exact Finset.sum_congr rfl fun x _ => by rw [hsq x]
  have hmean : degMean H f * Dtot = degNormSq H f := by
    unfold degMean
    rw [hsum_f]
    exact div_mul_cancel₀ _ (ne_of_gt hDpos)
  rw [degNormSq_eq_sum_sq]
  have hexp :
      ∑ x : V, (H.degree x : ℝ) * (f x - degMean H f) ^ 2 =
        (∑ x : V, (H.degree x : ℝ) * (f x) ^ 2) -
        2 * degMean H f * (∑ x : V, (H.degree x : ℝ) * f x) +
        (degMean H f) ^ 2 * Dtot := by
    have hpt : ∀ x : V,
        (H.degree x : ℝ) * (f x - degMean H f) ^ 2 =
          (H.degree x : ℝ) * (f x) ^ 2 -
          2 * degMean H f * ((H.degree x : ℝ) * f x) +
          (degMean H f) ^ 2 * (H.degree x : ℝ) := fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hexp, ← degNormSq_eq_sum_sq, hsum_f]
  have hsq_mean : (degMean H f) ^ 2 * Dtot = degMean H f * degNormSq H f := by
    calc (degMean H f) ^ 2 * Dtot = degMean H f * (degMean H f * Dtot) := by ring
      _ = degMean H f * degNormSq H f := by rw [hmean]
  rw [hsq_mean]
  ring

/-- Helper packaging the spectral decomposition from `SpectralBridge` with `‖g‖_d² ≤ ‖f‖_d²`,
`E(g) ≤ E(f)`, `E(h) ≤ E(f)`, and `‖h‖_d² ≤ 2 E(h)`. -/
lemma spectral_decomp_bounds {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ x : V, 0 < H.degree x) {ν : ℝ} (hν0 : 0 < ν) (hνhalf : ν ≤ 1 / 2)
    (f : V → ℝ) :
    ∃ g h : V → ℝ,
      (∀ x : V, f x = g x + h x) ∧
      g ∈ Spec.spectralSubspace H ν ∧
      degNormSq H g ≤ degNormSq H f ∧
      dirichletEnergy H g ≤ dirichletEnergy H f ∧
      dirichletEnergy H h ≤ dirichletEnergy H f ∧
      degNormSq H h ≤ 2 * dirichletEnergy H h := by
  obtain ⟨g, h, hdecomp, hgL, hhorth⟩ := spectral_decomp_exists H hdeg ν f
  have hf_eq : f = fun x => g x + h x := funext hdecomp
  have hEadd : dirichletEnergy H f = dirichletEnergy H g + dirichletEnergy H h := by
    rw [hf_eq]
    exact spectral_decomp_energy_add H hdeg hgL hhorth
  have hNadd : degNormSq H f = degNormSq H g + degNormSq H h := by
    rw [hf_eq]
    have horth_gh : degInner H g h = 0 := hhorth g hgL
    unfold degNormSq degInner at horth_gh ⊢
    have hpt : ∀ x : V,
        (H.degree x : ℝ) * (g x + h x) * (g x + h x) =
          (H.degree x : ℝ) * g x * g x + 2 * ((H.degree x : ℝ) * g x * h x) +
            (H.degree x : ℝ) * h x * h x := fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, horth_gh]
    ring
  have hh_norm : degNormSq H h ≤ 2 * dirichletEnergy H h :=
    (spectral_orth_norm_le_two_energy H hdeg hν0 hνhalf hhorth).2
  refine ⟨g, h, hdecomp, hgL, ?_, ?_, ?_, hh_norm⟩
  · linarith only [hNadd, degNormSq_nonneg H h]
  · linarith only [hEadd, dirichletEnergy_nonneg H h]
  · linarith only [hEadd, dirichletEnergy_nonneg H g]

/-- **Section 5, Lemma 5.1 (`Spec.Prop_Lemma51`)** — fully unconditional! -/
theorem lemma51_main : Spec.Prop_Lemma51 := by
  intro c_deg C_deg ν C_P hc_pos hc_le hν0 hν1 hCP
  let η₀ : ℝ := 1 / 200
  let C_P' : ℝ := 2 * C_P
  let C_ext : ℝ := max 78 ((8 * C_deg * C_P / c_deg + 156) / c_deg)
  have hC_deg_pos : 0 < C_deg := lt_of_lt_of_le hc_pos hc_le
  have hCext_pos : 0 < C_ext := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 78) (le_max_left _ _)
  refine ⟨η₀, C_P', C_ext, by norm_num, by norm_num, by linarith, hCext_pos, ?_⟩
  intro D T η hD1 hT2 hη_pos hη_le V _ _ _ H _ Z hdeg_bounds hP hZ_mass hZ_loc
  have hη_200 : η ≤ 1 / 200 := hη_le
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 : 0 < c_deg * D := mul_pos hc_pos (by linarith)
    exact Nat.cast_pos.mp (lt_of_lt_of_le h1 (hdeg_bounds x).1)
  have hZ_deg : ∀ x : V, ((H.neighborFinset x ∩ Z).card : ℝ) ≤ η * (H.degree x : ℝ) := by
    intro x
    have hm := hZ_mass x
    rw [rwMass_one_eq_card_div_deg] at hm
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hdeg_pos x))).mp hm
  have hsurv_ne : ∀ x : V, (H.neighborFinset x \ Z).Nonempty := by
    intro x
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsplit : (H.neighborFinset x \ Z).card + (H.neighborFinset x ∩ Z).card = H.degree x := by
      rw [Finset.card_sdiff_add_card_inter, H.card_neighborFinset_eq_degree]
    rw [hemp, Finset.card_empty, zero_add] at hsplit
    have hle := hZ_deg x
    have hcast : ((H.neighborFinset x ∩ Z).card : ℝ) = (H.degree x : ℝ) := by exact_mod_cast hsplit
    have hpos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    nlinarith only [hη_200, hle, hcast, hpos]
  let W : Finset V := Finset.univ \ Z
  have hW_ne : W.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    obtain ⟨y, hy⟩ := hsurv_ne x₀
    exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩⟩
  -- Part 1: Condition (P) on `H[W]` with constant `C_P' = 2 * C_P`.
  have hPW : ConditionP (Spec.induceFinset H W) C_P' T := by
    intro fW
    let f : V → ℝ := fun x =>
      if hx : x ∈ W then fW ⟨x, hx⟩
      else (∑ y ∈ H.neighborFinset x \ Z,
        if hy : y ∈ W then fW ⟨y, hy⟩ else 0) / ((H.neighborFinset x \ Z).card : ℝ)
    have hf_W : ∀ x (hx : x ∈ W), f x = fW ⟨x, hx⟩ := fun x hx => by simp [f, hx]
    have hf_Z_avg : ∀ x ∈ Z,
        f x = (∑ y ∈ H.neighborFinset x \ Z, f y) / ((H.neighborFinset x \ Z).card : ℝ) := by
      intro x hxZ
      have hxW : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hxZ
      simp only [f, hxW, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
      simp [hyW]
    have hext : ∀ x ∈ Z, ∀ c : ℝ,
        ∑ y ∈ H.neighborFinset x \ Z, (f x - f y) ^ 2 ≤
          2 * ∑ y ∈ H.neighborFinset x \ Z, (c - f y) ^ 2 := by
      intro x hxZ c
      rw [hf_Z_avg x hxZ]
      have havg := unif_avg_sq_error_le (H.neighborFinset x \ Z) (hsurv_ne x) f c
      have hnn : 0 ≤ ∑ y ∈ H.neighborFinset x \ Z, (c - f y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [havg, hnn]
    obtain ⟨g, h, hdecomp, hgL, _, hg_dir, hh_dir, hh_norm⟩ :=
      spectral_decomp_bounds H hdeg_pos hν0 (by linarith) f
    have h51 := lemma51_energy_bound H Z η hη_pos.le (by linarith only [hη_200]) hZ_deg f g h
      hdecomp hext
      (le_trans (hZ_loc g hgL) (mul_le_mul_of_nonneg_left hg_dir hη_pos.le))
      (by
        have h1 : degreeNormSq H h = degNormSq H h := (degNormSq_eq_sum_sq H h).symm
        have h2 : totalEnergy H f = dirichletEnergy H f := rfl
        rw [h1, h2]
        linarith only [hh_norm, hh_dir])
    have hZ_en : ∑ x ∈ Z, localDirichlet H x f ≤ 78 * η * dirichletEnergy H f := by
      have hnn : 0 ≤ ∑ x ∈ Z, (H.degree x : ℝ) * (h x) ^ 2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      rw [Finset.sum_add_distrib] at h51
      exact le_trans (le_add_of_nonneg_right hnn) h51
    have hcomp := dirichletEnergy_le_induce_add_Z H Z f
    dsimp only at hcomp
    have hEW_ge : dirichletEnergy H f ≤ 2 * dirichletEnergy (Spec.induceFinset H W) fW := by
      have hfW_eq : (fun w : W => f w.1) = fW := funext fun w => hf_W w.1 w.2
      rw [hfW_eq] at hcomp
      have h78 : 78 * η ≤ 1 / 2 := by linarith only [hη_200]
      have hen_nn : 0 ≤ dirichletEnergy H f := dirichletEnergy_nonneg H f
      nlinarith only [hcomp, hZ_en, h78, hen_nn]
    obtain ⟨a, ha⟩ := hP f
    refine ⟨a, ?_⟩
    have hdeg_ind_le : ∀ w : W, ((Spec.induceFinset H W).degree w : ℝ) ≤ (H.degree w.1 : ℝ) := by
      intro w
      exact_mod_cast (by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hinj :
            ((Spec.induceFinset H W).neighborFinset w).card =
              (((Spec.induceFinset H W).neighborFinset w).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [hinj]
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu)
    have hnorm_le :
        degNormSq (Spec.induceFinset H W) (fun w => fW w - a) ≤
          degNormSq H (fun x => f x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      calc ∑ w : W, ((Spec.induceFinset H W).degree w : ℝ) * (fW w - a) ^ 2
          ≤ ∑ w : W, (H.degree w.1 : ℝ) * (f w.1 - a) ^ 2 := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [hf_W w.1 w.2]
            exact mul_le_mul_of_nonneg_right (hdeg_ind_le w) (sq_nonneg _)
        _ = ∑ x ∈ W, (H.degree x : ℝ) * (f x - a) ^ 2 :=
            Finset.sum_coe_sort W (fun x => (H.degree x : ℝ) * (f x - a) ^ 2)
        _ ≤ ∑ x : V, (H.degree x : ℝ) * (f x - a) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc degNormSq (Spec.induceFinset H W) (fun w => fW w - a)
        ≤ degNormSq H (fun x => f x - a) := hnorm_le
      _ ≤ C_P * T ^ 2 * dirichletEnergy H f := ha
      _ ≤ C_P * T ^ 2 * (2 * dirichletEnergy (Spec.induceFinset H W) fW) :=
          mul_le_mul_of_nonneg_left hEW_ge (by positivity)
      _ = C_P' * T ^ 2 * dirichletEnergy (Spec.induceFinset H W) fW := by simp only [C_P']; ring
  -- Part 2: Majority extension for every smaller side `S : Finset W`.
  refine ⟨hW_ne, hPW, ?_⟩
  intro S hS_small
  let SV : Finset V := S.image Subtype.val
  have hSV_sub : SV ⊆ W := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact w.2
  have hSV_card : SV.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  let Sstar : Finset V :=
    SV ∪ Z.filter (fun x => (H.neighborFinset x \ Z).card ≤ 2 * (H.neighborFinset x ∩ SV).card)
  have hagree : ∀ w : W, w.1 ∈ Sstar ↔ w ∈ S := by
    intro w
    have hw_not_Z : w.1 ∉ Z := (Finset.mem_sdiff.mp w.2).2
    simp only [Sstar, Finset.mem_union, Finset.mem_filter, hw_not_Z, false_and, or_false, SV,
      Finset.mem_image]
    constructor
    · rintro ⟨w', hw', heq⟩
      have : w' = w := Subtype.ext heq
      rwa [← this]
    · intro hw
      exact ⟨w, hw, rfl⟩
  let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
  have hf01 : ∀ v : V, f v = 0 ∨ f v = 1 := fun v => by
    simp only [f]
    split_ifs <;> simp
  have hext : ∀ x ∈ Z, ∀ c : ℝ,
      ∑ y ∈ H.neighborFinset x \ Z, (f x - f y) ^ 2 ≤
        2 * ∑ y ∈ H.neighborFinset x \ Z, (c - f y) ^ 2 := by
    intro x hxZ c
    have hA_ne := hsurv_ne x
    have hcard_pos : (0 : ℝ) < ((H.neighborFinset x \ Z).card : ℝ) :=
      Nat.cast_pos.mpr hA_ne.card_pos
    have hsum_f :
        ∑ y ∈ H.neighborFinset x \ Z, f y = ((H.neighborFinset x ∩ SV).card : ℝ) := by
      have hpt : ∀ y ∈ H.neighborFinset x \ Z,
          f y = if y ∈ SV then (1 : ℝ) else 0 := by
        intro y hy
        have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
        have hiff : y ∈ Sstar ↔ y ∈ SV := by
          rw [hagree ⟨y, hyW⟩]
          simp only [SV, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨y, hyW⟩, h, rfl⟩
          · rintro ⟨w, hw, heq⟩; have : w = ⟨y, hyW⟩ := Subtype.ext heq; rwa [← this]
        simp [f, hiff]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact congrArg Finset.card (by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hyN, _⟩, hySV⟩; exact ⟨hyN, hySV⟩
        · rintro ⟨hyN, hySV⟩
          exact ⟨⟨hyN, (Finset.mem_sdiff.mp (hSV_sub hySV)).2⟩, hySV⟩)
    have hfx_eq :
        f x = if (1 / 2 : ℝ) ≤ (∑ y ∈ H.neighborFinset x \ Z, f y) /
            ((H.neighborFinset x \ Z).card : ℝ) then 1 else 0 := by
      rw [hsum_f]
      have hx_not_SV : x ∉ SV := fun hxSV => (Finset.mem_sdiff.mp (hSV_sub hxSV)).2 hxZ
      have hx_mem : x ∈ Sstar ↔
          (H.neighborFinset x \ Z).card ≤ 2 * (H.neighborFinset x ∩ SV).card := by
        simp [Sstar, hx_not_SV, hxZ]
      have hineq :
          (1 / 2 : ℝ) ≤ ((H.neighborFinset x ∩ SV).card : ℝ) / ((H.neighborFinset x \ Z).card : ℝ) ↔
            (H.neighborFinset x \ Z).card ≤ 2 * (H.neighborFinset x ∩ SV).card := by
        rw [le_div_iff₀ hcard_pos]
        constructor
        · intro h
          have h2 : ((H.neighborFinset x \ Z).card : ℝ) ≤
              2 * ((H.neighborFinset x ∩ SV).card : ℝ) := by linarith
          exact_mod_cast h2
        · intro h
          have h2 : ((H.neighborFinset x \ Z).card : ℝ) ≤
              2 * ((H.neighborFinset x ∩ SV).card : ℝ) := by exact_mod_cast h
          linarith
      simp only [f, hx_mem, hineq]
    rw [hfx_eq]
    exact unif_majority_sq_error_le (H.neighborFinset x \ Z) hA_ne f (fun y _ => hf01 y) c
  obtain ⟨g, h, hdecomp, hgL, hg_norm, hg_dir, hh_dir, hh_norm⟩ :=
    spectral_decomp_bounds H hdeg_pos hν0 (by linarith) f
  have h51 := lemma51_energy_bound H Z η hη_pos.le (by linarith only [hη_200]) hZ_deg f g h
    hdecomp hext
    (le_trans (hZ_loc g hgL) (mul_le_mul_of_nonneg_left hg_dir hη_pos.le))
    (by
      have h1 : degreeNormSq H h = degNormSq H h := (degNormSq_eq_sum_sq H h).symm
      have h2 : totalEnergy H f = dirichletEnergy H f := rfl
      rw [h1, h2]
      linarith only [hh_norm, hh_dir])
  have hZ_f : ∑ x ∈ Z, localDirichlet H x f ≤ 78 * η * dirichletEnergy H f := by
    have hnn : 0 ≤ ∑ x ∈ Z, (H.degree x : ℝ) * (h x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [Finset.sum_add_distrib] at h51
    exact le_trans (le_add_of_nonneg_right hnn) h51
  have hZ_h : ∑ x ∈ Z, (H.degree x : ℝ) * (h x) ^ 2 ≤ 78 * η * dirichletEnergy H f := by
    have hnn : 0 ≤ ∑ x ∈ Z, localDirichlet H x f :=
      Finset.sum_nonneg fun x _ => localDirichlet_nonneg H x f
    rw [Finset.sum_add_distrib] at h51
    exact le_trans (le_add_of_nonneg_left hnn) h51
  have hvol_Z : ∑ x ∈ Z, (H.degree x : ℝ) ≤ η * ∑ x : V, (H.degree x : ℝ) := by
    have hswap : ∑ x ∈ Z, (H.degree x : ℝ) =
        ∑ y : V, ((H.neighborFinset y ∩ Z).card : ℝ) := by
      have h1 : ∀ x : V, (H.degree x : ℝ) = ∑ y : V, if H.Adj x y then (1 : ℝ) else 0 := by
        intro x
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [← H.card_neighborFinset_eq_degree x]
        exact congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset])
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact congrArg Finset.card
        (by ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm, and_comm])
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hZ_deg y
  have hvol_W : (1 / 2 : ℝ) * ∑ x : V, (H.degree x : ℝ) ≤ ∑ x ∈ W, (H.degree x : ℝ) := by
    have hsplit : (∑ x ∈ W, (H.degree x : ℝ)) + ∑ x ∈ Z, (H.degree x : ℝ) =
        ∑ x : V, (H.degree x : ℝ) :=
      Finset.sum_sdiff (s₁ := Z) (s₂ := Finset.univ) (Finset.subset_univ Z)
    have htot_nn : 0 ≤ ∑ x : V, (H.degree x : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith only [hvol_Z, hsplit, htot_nn, hη_200]
  have hWSV_card : (W.card : ℝ) ≤ 2 * ((W \ SV).card : ℝ) := by
    have h1 : (W \ SV).card + SV.card = W.card := Finset.card_sdiff_add_card_eq_card hSV_sub
    have hsmall : 2 * S.card ≤ W.card := hS_small
    have h2 : W.card ≤ 2 * (W \ SV).card := by omega
    exact_mod_cast h2
  have hWSV_sub_compl : W \ SV ⊆ Finset.univ \ Sstar := by
    intro x hx
    have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
    have hx_not_SV : x ∉ SV := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxStar
    have hxS : ⟨x, hxW⟩ ∈ S := (hagree ⟨x, hxW⟩).mp hxStar
    exact hx_not_SV (Finset.mem_image.mpr ⟨⟨x, hxW⟩, hxS, rfl⟩)
  have hvol_compl :
      (c_deg / (4 * C_deg)) * ∑ x : V, (H.degree x : ℝ) ≤
        ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) := by
    have h1 : c_deg * D * ((W \ SV).card : ℝ) ≤ ∑ x ∈ W \ SV, (H.degree x : ℝ) := by
      calc c_deg * D * ((W \ SV).card : ℝ)
          = ∑ _x ∈ W \ SV, (c_deg * D) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W \ SV, (H.degree x : ℝ) :=
            Finset.sum_le_sum fun x _ => (hdeg_bounds x).1
    have h2 : ∑ x ∈ W, (H.degree x : ℝ) ≤ C_deg * D * (W.card : ℝ) := by
      calc ∑ x ∈ W, (H.degree x : ℝ)
          ≤ ∑ _x ∈ W, (C_deg * D) := Finset.sum_le_sum fun x _ => (hdeg_bounds x).2
        _ = C_deg * D * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ x ∈ W \ SV, (H.degree x : ℝ) ≤ ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hWSV_sub_compl fun _ _ _ => Nat.cast_nonneg _
    have hD_pos : 0 < D := by linarith
    have h4 : (c_deg * D / 2) * (W.card : ℝ) ≤ ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) := by
      have hcd : 0 < c_deg * D := mul_pos hc_pos hD_pos
      nlinarith only [h1, h3, hWSV_card, hcd]
    have h5 : (c_deg / (2 * C_deg)) * ∑ x ∈ W, (H.degree x : ℝ) ≤
        (c_deg * D / 2) * (W.card : ℝ) := by
      have hcoef : 0 ≤ c_deg / (2 * C_deg) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h2 hcoef
      have hsimp : (c_deg / (2 * C_deg)) * (C_deg * D * (W.card : ℝ)) =
          (c_deg * D / 2) * (W.card : ℝ) := by
        field_simp [ne_of_gt hC_deg_pos]
      linarith only [hmul, hsimp]
    have hcoef2 : 0 ≤ c_deg / (2 * C_deg) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hvol_W hcoef2
    have hsimp2 : (c_deg / (2 * C_deg)) * ((1 / 2 : ℝ) * ∑ x : V, (H.degree x : ℝ)) =
        (c_deg / (4 * C_deg)) * ∑ x : V, (H.degree x : ℝ) := by ring
    linarith only [h4, h5, h6, hsimp2]
  have h1m_mean : c_deg / (4 * C_deg) ≤ 1 - degMean H f := by
    let Dtot : ℝ := ∑ x : V, (H.degree x : ℝ)
    have hDpos : 0 < Dtot :=
      Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hdeg_pos x)) Finset.univ_nonempty
    have hnum : ∑ x : V, (H.degree x : ℝ) * f x = ∑ x ∈ Sstar, (H.degree x : ℝ) := by
      simp only [f, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
    have hdiff : Dtot - ∑ x ∈ Sstar, (H.degree x : ℝ) =
        ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) := by
      have h := Finset.sum_sdiff (s₁ := Sstar) (s₂ := Finset.univ)
        (f := fun x => (H.degree x : ℝ)) (Finset.subset_univ Sstar)
      linarith only [h]
    unfold degMean
    rw [hnum, one_sub_div (ne_of_gt hDpos), hdiff, le_div_iff₀ hDpos]
    exact hvol_compl
  have hg_poinc : degNormSq H g ≤ (4 * C_deg * C_P / c_deg) * T ^ 2 * dirichletEnergy H f := by
    have hκ_pos : 0 < c_deg / (4 * C_deg) := by positivity
    have hvar := degNormSq_sub_degMean_indicator H hdeg_pos f hf01
    have hP_f := (conditionP_iff_degMean H C_P T).mp hP f
    have hf_le :
        (c_deg / (4 * C_deg)) * degNormSq H f ≤ C_P * T ^ 2 * dirichletEnergy H f := by
      calc (c_deg / (4 * C_deg)) * degNormSq H f
          ≤ (1 - degMean H f) * degNormSq H f :=
            mul_le_mul_of_nonneg_right h1m_mean (degNormSq_nonneg H f)
        _ = degNormSq H (fun x => f x - degMean H f) := hvar.symm
        _ ≤ C_P * T ^ 2 * dirichletEnergy H f := hP_f
    have hdiv : degNormSq H f ≤ (4 * C_deg * C_P / c_deg) * T ^ 2 * dirichletEnergy H f := by
      have h1 := (le_div_iff₀' hκ_pos).mpr hf_le
      have hsimp : (C_P * T ^ 2 * dirichletEnergy H f) / (c_deg / (4 * C_deg)) =
          (4 * C_deg * C_P / c_deg) * T ^ 2 * dirichletEnergy H f := by
        field_simp [ne_of_gt hc_pos, ne_of_gt hC_deg_pos]
      rwa [hsimp] at h1
    exact le_trans hg_norm hdiv
  refine ⟨Sstar, hagree, ?_, ?_⟩
  · have h78 : (78 : ℝ) ≤ C_ext := le_max_left _ _
    have hηE : 0 ≤ η * dirichletEnergy H f :=
      mul_nonneg hη_pos.le (dirichletEnergy_nonneg H f)
    have hmul := mul_le_mul_of_nonneg_right h78 hηE
    linarith only [hZ_f, hmul]
  · intro B i hBZ hB_mass
    have hlocB : ∑ x ∈ B, (H.degree x : ℝ) * (g x) ^ 2 ≤
        T ^ (-4 : ℤ) * degNormSq H g := by
      have h42 := eq42_degNormSq_on_subset H hdeg_pos hν0 hgL hB_mass
      have hcancel : (ν ^ (2 * i) * T ^ (-4 : ℤ)) * ν ^ (-(2 * (i : ℤ))) = T ^ (-4 : ℤ) := by
        have hne : ν ≠ 0 := ne_of_gt hν0
        have hpow : ν ^ (2 * i) = ν ^ (2 * (i : ℤ)) := by
          rw [← zpow_natCast]
          norm_cast
        rw [hpow]
        calc ν ^ (2 * (i : ℤ)) * T ^ (-4 : ℤ) * ν ^ (-(2 * (i : ℤ)))
            = (ν ^ (2 * (i : ℤ)) * ν ^ (-(2 * (i : ℤ)))) * T ^ (-4 : ℤ) := by ring
          _ = T ^ (-4 : ℤ) := by rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
      rwa [hcancel] at h42
    have h52 := lemma51_small_set_bound H Z B hBZ f g h hdecomp
      D c_deg (T ^ (-4 : ℤ)) (4 * C_deg * C_P / c_deg) T 78 η
      (by positivity)
      (fun x _ => (hdeg_bounds x).1)
      (by
        have h1 : degreeNormSq H g = degNormSq H g := (degNormSq_eq_sum_sq H g).symm
        rwa [h1])
      (by
        have h1 : degreeNormSq H g = degNormSq H g := (degNormSq_eq_sum_sq H g).symm
        rw [h1]
        exact hg_poinc)
      hZ_h
    have hfilt_eq : B.filter (fun x => f x = 1) = B ∩ Sstar := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, f]
      by_cases hx : x ∈ Sstar <;> simp [hx]
    rw [hfilt_eq] at h52
    have hTpow : T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2 =
        (4 * C_deg * C_P / c_deg) * T ^ (-2 : ℤ) := by
      have hTne : T ≠ 0 := by linarith
      have h1 : T ^ (-4 : ℤ) * T ^ 2 = T ^ (-2 : ℤ) := by
        rw [← zpow_natCast T 2, ← zpow_add₀ hTne]
        norm_num
      calc T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2
          = (4 * C_deg * C_P / c_deg) * (T ^ (-4 : ℤ) * T ^ 2) := by ring
        _ = (4 * C_deg * C_P / c_deg) * T ^ (-2 : ℤ) := by rw [h1]
    have hbound1 :
        c_deg * D * ((B ∩ Sstar).card : ℝ) ≤
          (8 * C_deg * C_P / c_deg + 156) * (η + T ^ (-2 : ℤ)) * dirichletEnergy H f := by
      have hE_nn : 0 ≤ dirichletEnergy H f := dirichletEnergy_nonneg H f
      have hT2_nn : 0 ≤ T ^ (-2 : ℤ) := by positivity
      have hA_nn : 0 ≤ 8 * C_deg * C_P / c_deg := by positivity
      have hcoef :
          2 * T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2 + 2 * 78 * η ≤
            (8 * C_deg * C_P / c_deg + 156) * (η + T ^ (-2 : ℤ)) := by
        have hrew : 2 * T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2 =
            (8 * C_deg * C_P / c_deg) * T ^ (-2 : ℤ) := by
          calc 2 * T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2
              = 2 * (T ^ (-4 : ℤ) * (4 * C_deg * C_P / c_deg) * T ^ 2) := by ring
            _ = 2 * ((4 * C_deg * C_P / c_deg) * T ^ (-2 : ℤ)) := by rw [hTpow]
            _ = (8 * C_deg * C_P / c_deg) * T ^ (-2 : ℤ) := by ring
        rw [hrew]
        nlinarith only [hT2_nn, hA_nn, hη_pos]
      exact le_trans h52 (mul_le_mul_of_nonneg_right hcoef hE_nn)
    have hdiv :
        D * ((B ∩ Sstar).card : ℝ) ≤
          ((8 * C_deg * C_P / c_deg + 156) / c_deg) * (η + T ^ (-2 : ℤ)) * dirichletEnergy H f := by
      have h1 : c_deg * (D * ((B ∩ Sstar).card : ℝ)) ≤
          c_deg * (((8 * C_deg * C_P / c_deg + 156) / c_deg) *
            (η + T ^ (-2 : ℤ)) * dirichletEnergy H f) := by
        have hsimp : c_deg * (((8 * C_deg * C_P / c_deg + 156) / c_deg) *
            (η + T ^ (-2 : ℤ)) * dirichletEnergy H f) =
            (8 * C_deg * C_P / c_deg + 156) * (η + T ^ (-2 : ℤ)) * dirichletEnergy H f := by
          field_simp [ne_of_gt hc_pos]
        rw [hsimp]
        linarith only [hbound1]
      exact le_of_mul_le_mul_left h1 hc_pos
    have hCext_ge : (8 * C_deg * C_P / c_deg + 156) / c_deg ≤ C_ext := le_max_right _ _
    have hpos_rest : 0 ≤ (η + T ^ (-2 : ℤ)) * dirichletEnergy H f :=
      mul_nonneg (by positivity) (dirichletEnergy_nonneg H f)
    have hmul := mul_le_mul_of_nonneg_right hCext_ge hpos_rest
    linarith only [hdiv, hmul]

/-! ## Section 2: BFS Ball Orientation, 5/2 Ball Growth, and Equation (4.1) -/

/-- Parity of walk lengths in a bipartite graph. -/
private lemma bipartite_walk_parity {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {u v : V} (p : H.Walk u v) :
    (u ∈ L ↔ v ∈ L) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hflip : ¬ (a ∈ L ↔ b ∈ L) := by
      intro hiff
      rcases hbip.edges_between hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
      · exact hbip.not_mem_left_of_mem_right hbR (hiff.mp haL)
      · exact hbip.not_mem_left_of_mem_right haR (hiff.mpr hbL)
    tauto

/-- Adjacent vertices in a bipartite graph have distinct distances from any root. -/
private lemma bipartite_dist_ne_of_adj {V : Type} {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {x₀ u v : V}
    (hu : H.Reachable x₀ u) (hv : H.Reachable x₀ v) (huv : H.Adj u v) :
    H.dist x₀ u ≠ H.dist x₀ v := by
  obtain ⟨pu, hpu⟩ := hu.exists_walk_length_eq_dist
  obtain ⟨pv, hpv⟩ := hv.exists_walk_length_eq_dist
  have h1 := bipartite_walk_parity hbip pu
  have h2 := bipartite_walk_parity hbip pv
  have hflip : ¬ (u ∈ L ↔ v ∈ L) := by
    intro hiff
    rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact hbip.not_mem_left_of_mem_right hvR (hiff.mp huL)
    · exact hbip.not_mem_left_of_mem_right huR (hiff.mpr hvL)
  intro heq
  rw [hpu, heq] at h1
  rw [hpv] at h2
  tauto

/-- Distance triangle inequality for adjacent vertices. -/
private lemma dist_adj_le_succ {V : Type} {H : SimpleGraph V} {x₀ u v : V}
    (hu : H.Reachable x₀ u) (huv : H.Adj u v) :
    H.dist x₀ v ≤ H.dist x₀ u + 1 := by
  obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
  let hwalk : H.Walk x₀ v := p.concat huv
  calc H.dist x₀ v ≤ hwalk.length := H.dist_le hwalk
    _ = H.dist x₀ u + 1 := by simp [hwalk, hp]

/-- Every non-root reachable vertex has a neighbor strictly closer to the root. -/
private lemma exists_bfs_parent {V : Type} {H : SimpleGraph V} {x₀ v : V}
    (hv : H.Reachable x₀ v) (hne : v ≠ x₀) :
    ∃ p : V, H.Adj v p ∧ H.Reachable x₀ p ∧ H.dist x₀ p + 1 = H.dist x₀ v := by
  obtain ⟨w, hw⟩ := hv.exists_walk_length_eq_dist
  cases hrev : w.reverse with
  | nil =>
    exact absurd rfl hne
  | @cons _ p _ hvp q =>
    have hq_reach : H.Reachable x₀ p := ⟨q.reverse⟩
    have hlen : q.length + 1 = H.dist x₀ v := by
      have h1 : (SimpleGraph.Walk.cons hvp q).length = w.reverse.length := by rw [hrev]
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hw] at h1
      exact h1
    have hle1 : H.dist x₀ p ≤ q.length := by
      simpa using H.dist_le q.reverse
    have hle2 : H.dist x₀ v ≤ H.dist x₀ p + 1 := dist_adj_le_succ hq_reach hvp.symm
    exact ⟨p, hvp, hq_reach, by omega⟩

/-- Prefix of a walk up to the first vertex belonging to a target set `S`. -/
private lemma exists_first_hit_subpath {V : Type} {H : SimpleGraph V} (S : Set V) :
    ∀ {v x₀ : V} (q : H.Walk v x₀), q.IsPath → x₀ ∈ S →
      ∃ (a : V) (q' : H.Walk v a),
        a ∈ S ∧ q'.IsPath ∧ q'.length ≤ q.length ∧
        (∀ w ∈ q'.support, w ∈ q.support) ∧
        (∀ w ∈ q'.support, w ∈ S → w = a) := by
  intro v x₀ q hq hxS
  induction q with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.nil, hxS, SimpleGraph.Walk.IsPath.nil, le_rfl,
      fun _ hw => hw, fun w hw _ => by simpa using hw⟩
  | @cons a b c hab r ih =>
    by_cases haS : a ∈ S
    · exact ⟨a, SimpleGraph.Walk.nil, haS, SimpleGraph.Walk.IsPath.nil, Nat.zero_le _,
        fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; simp,
        fun w hw _ => by simpa using hw⟩
    · have hr_path : r.IsPath := hq.of_cons
      obtain ⟨z, r', hzS, hr'_path, hr'_len, hr'_sub, hr'_first⟩ := ih hr_path hxS
      have ha_not_r' : a ∉ r'.support := fun hmem =>
        ((SimpleGraph.Walk.cons_isPath_iff hab r).mp hq).2 (hr'_sub a hmem)
      refine ⟨z, SimpleGraph.Walk.cons hab r', hzS,
        (SimpleGraph.Walk.cons_isPath_iff hab r').mpr ⟨hr'_path, ha_not_r'⟩,
        by simp; omega, ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        rcases hw with rfl | hwr'
        · exact Or.inl rfl
        · exact Or.inr (hr'_sub w hwr')
      · intro w hw hwS
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwr'
        · exact absurd hwS haS
        · exact hr'_first w hwr' hwS

/-- **BFS Ball Orientation** (Section 4, p. 5): under `bp.SatisfiesCycleCond g₀` with
`2 * k + 1 ≤ g₀`, the ball `Spec.ballFinset H x₀ k` admits an orientation with outdegree `≤ r`. -/
theorem bfs_ball_orientation {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} {r g₀ : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    (hcyc : bp.SatisfiesCycleCond g₀) (x₀ : V) (k : ℕ) (hk : 2 * k + 1 ≤ g₀) :
    ∃ (dir : V → V → Prop),
      let S := Spec.ballFinset H x₀ k
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → dir u v ∨ dir v u) ∧
      ∀ u ∈ S, (by classical exact (S.filter (dir u)).card) ≤ r := by
  classical
  -- Choose BFS parent for every non-root reachable vertex.
  let par : V → V := fun v =>
    if h : H.Reachable x₀ v ∧ v ≠ x₀ then
      Classical.choose (exists_bfs_parent h.1 h.2)
    else v
  have hpar_spec : ∀ v : V, H.Reachable x₀ v → v ≠ x₀ →
      H.Adj v (par v) ∧ H.Reachable x₀ (par v) ∧ H.dist x₀ (par v) + 1 = H.dist x₀ v := by
    intro v hv hne
    have hpar_eq : par v = Classical.choose (exists_bfs_parent hv hne) := by
      dsimp only [par]
      split_ifs
      · rfl
      · exact False.elim (‹¬ (H.Reachable x₀ v ∧ v ≠ x₀)› ⟨hv, hne⟩)
    rw [hpar_eq]
    exact Classical.choose_spec (exists_bfs_parent hv hne)
  -- Construct the unique parent-chain path from any reachable vertex `v` to `x₀`.
  have htoRoot : ∀ d : ℕ, ∀ v : V, H.Reachable x₀ v → H.dist x₀ v = d →
      ∃ p : H.Walk v x₀,
        p.IsPath ∧ p.length = d ∧
        (∀ w ∈ p.support, H.dist x₀ w ≤ d) ∧
        (∀ w ∈ p.support, H.dist x₀ w = d → w = v) ∧
        (v ≠ x₀ → ∀ w ∈ p.support, H.dist x₀ w + 1 = d → w = par v) ∧
        (v ≠ x₀ → s(v, par v) ∈ p.edges) ∧
        (∀ a (ha : a ∈ p.support), a ≠ v → v ≠ x₀ → s(v, par v) ∈ (p.takeUntil a ha).edges) := by
    intro d
    induction d with
    | zero =>
      intro v hv hd
      have hvx : v = x₀ := (hv.dist_eq_zero_iff).mp hd |>.symm
      subst hvx
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp at hw; subst hw; simp
      · intro w hw _; simpa using hw
      · intro hne; exact absurd rfl hne
      · intro hne; exact absurd rfl hne
      · intro a ha hne; simp at ha; exact absurd ha hne
    | succ d ih =>
      intro v hv hd
      have hne : v ≠ x₀ := by
        intro h0
        subst h0
        simp at hd
      obtain ⟨hadj, hreach_p, hdist_p⟩ := hpar_spec v hv hne
      have hd_p : H.dist x₀ (par v) = d := by omega
      obtain ⟨q, hq_path, hq_len, hq_le, hq_eq, _, _, _⟩ := ih (par v) hreach_p hd_p
      have hv_not_q : v ∉ q.support := fun hmem => by
        have := hq_le v hmem
        omega
      let p : H.Walk v x₀ := SimpleGraph.Walk.cons hadj q
      refine ⟨p, (SimpleGraph.Walk.cons_isPath_iff hadj q).mpr ⟨hq_path, hv_not_q⟩,
        by simp [p, hq_len], ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwq
        · omega
        · have := hq_le w hwq; omega
      · intro w hw hwd
        simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwq
        · rfl
        · have := hq_le w hwq; omega
      · intro _ w hw hwd
        simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwq
        · omega
        · exact hq_eq w hwq (by omega)
      · intro _
        simp [p]
      · intro a ha hav _
        have haq : a ∈ q.support := by
          simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons] at ha
          exact ha.resolve_left hav
        have htake : (p.takeUntil a ha) = SimpleGraph.Walk.cons hadj (q.takeUntil a haq) := by
          dsimp only [p, SimpleGraph.Walk.takeUntil]
          simp [hav.symm]
        rw [htake]
        simp
  -- Define orientation: tree edges towards root, non-tree edges from `R` to `L`.
  let dir : V → V → Prop := fun u v =>
    H.Adj u v ∧ ((u ≠ x₀ ∧ v = par u) ∨ (v ≠ par u ∧ u ≠ par v ∧ u ∈ R ∧ v ∈ L))
  let S : Finset V := Spec.ballFinset H x₀ k
  refine ⟨dir, ?_, ?_⟩
  · -- Coverage: every edge in `H[S]` is oriented in at least one direction.
    intro u _ v _ huv
    by_cases h1 : u ≠ x₀ ∧ v = par u
    · exact Or.inl ⟨huv, Or.inl h1⟩
    · by_cases h2 : v ≠ x₀ ∧ u = par v
      · exact Or.inr ⟨huv.symm, Or.inl h2⟩
      · have hne1 : v ≠ par u := by
          intro heq
          by_cases hu0 : u = x₀
          · subst hu0
            simp only [par, ne_eq, not_true_eq_false, and_false, ↓reduceDIte] at heq
            exact huv.ne heq.symm
          · exact h1 ⟨hu0, heq⟩
        have hne2 : u ≠ par v := by
          intro heq
          by_cases hv0 : v = x₀
          · subst hv0
            simp only [par, ne_eq, not_true_eq_false, and_false, ↓reduceDIte] at heq
            exact huv.ne heq
          · exact h2 ⟨hv0, heq⟩
        rcases bp.bipartite.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
        · exact Or.inr ⟨huv.symm, Or.inr ⟨hne2, hne1, hvR, huL⟩⟩
        · exact Or.inl ⟨huv, Or.inr ⟨hne1, hne2, huR, hvL⟩⟩
  · -- Outdegree bound: `∀ u ∈ S, |(S.filter (dir u))| ≤ r`.
    intro u huS
    suffices hcard_goal : (S.filter (dir u)).card ≤ r by
      convert hcard_goal
    have hu_reach : H.Reachable x₀ u := by
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      exact huS.1
    have hu_dist : H.dist x₀ u ≤ k := by
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      exact huS.2
    by_cases hu0 : u = x₀
    · -- Root `x₀` has outdegree 0 (every neighbor `v` has `par v = x₀`).
      have hemp : S.filter (dir u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hdir
        rcases hdir with ⟨huv, ⟨hne, _⟩ | ⟨_, hne_pv, _, _⟩⟩
        · exact hne hu0
        · subst hu0
          have hv_reach : H.Reachable u v := huv.reachable
          have hv_ne : v ≠ u := huv.ne.symm
          obtain ⟨_, hrp, hdp⟩ := hpar_spec v hv_reach hv_ne
          have hdv1 : H.dist u v = 1 := by
            have hle : H.dist u v ≤ 1 := by
              simpa using H.dist_le (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
            have hpos : 0 < H.dist u v := hv_reach.pos_dist_of_ne hv_ne.symm
            omega
          have hdp0 : H.dist u (par v) = 0 := by omega
          exact hne_pv ((hrp.dist_eq_zero_iff).mp hdp0)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le r
    · rcases bp.bipartite.mem_left_or_right u with huL | huR
      · -- `u ∈ L`: only outgoing edge is `u → par u`, so outdegree `≤ 1 ≤ r`.
        have hsub : S.filter (dir u) ⊆ {par u} := by
          intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨_, ⟨_, rfl⟩ | ⟨_, _, huR, _⟩⟩
          · exact Finset.mem_singleton_self _
          · exact absurd huR (bp.bipartite.not_mem_right_of_mem_left huL)
        calc (S.filter (dir u)).card ≤ ({par u} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ ≤ r := hr1
      · -- `u ∈ R`, `u ≠ x₀`: every outgoing neighbor lies in `bp.blockAt u (par u)`.
        obtain ⟨h_up, _, _⟩ := hpar_spec u hu_reach hu0
        have hsub_block : (S.filter (dir u) : Set V) ⊆ bp.blockAt u (par u) := by
          intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          obtain ⟨hvS, huv, hbranch⟩ := hv
          rcases hbranch with ⟨_, rfl⟩ | ⟨hne_pu, hne_pv, _, _⟩
          · exact bp.mem_blockAt_self h_up
          · -- Fundamental cycle through `s(u, v)` and `s(u, par u)` of length `≤ 2k + 1 ≤ g₀`.
            have hv_reach : H.Reachable x₀ v := by
              simp only [S, Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
              exact hvS.1
            have hv_dist : H.dist x₀ v ≤ k := by
              simp only [S, Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
              exact hvS.2
            have hv0 : v ≠ x₀ := by
              intro h0
              subst h0
              have hdu1 : H.dist v u = 1 := by
                have hle : H.dist v u ≤ 1 := by
                  simpa using H.dist_le (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
                have hpos : 0 < H.dist v u := hu_reach.pos_dist_of_ne (Ne.symm hu0)
                omega
              obtain ⟨_, hrp, hdp⟩ := hpar_spec u hu_reach hu0
              have hdp0 : H.dist v (par u) = 0 := by omega
              exact hne_pu ((hrp.dist_eq_zero_iff).mp hdp0)
            obtain ⟨pu, hpu_path, hpu_len, hpu_le, hpu_eq, hpu_pred, _, hpu_take⟩ :=
              htoRoot (H.dist x₀ u) u hu_reach rfl
            obtain ⟨pv, hpv_path, hpv_len, hpv_le, hpv_eq, hpv_pred, _, _⟩ :=
              htoRoot (H.dist x₀ v) v hv_reach rfl
            have hdist_ne := bipartite_dist_ne_of_adj bp.bipartite hu_reach hv_reach huv
            have hdu_le := dist_adj_le_succ hv_reach huv.symm
            have hdv_le := dist_adj_le_succ hu_reach huv
            have hu_not_pv : u ∉ pv.support := by
              intro hmem
              have hle := hpv_le u hmem
              have hcase : H.dist x₀ u + 1 = H.dist x₀ v := by omega
              exact hne_pv (hpv_pred hv0 u hmem hcase)
            have hv_not_pu : v ∉ pu.support := by
              intro hmem
              have hle := hpu_le v hmem
              have hcase : H.dist x₀ v + 1 = H.dist x₀ u := by omega
              exact hne_pu (hpu_pred hu0 v hmem hcase)
            -- Find the first hit `a` of `pv` on `pu.support`.
            obtain ⟨a, q', ha_pu, hq'_path, hq'_len, hq'_sub, hq'_first⟩ :=
              exists_first_hit_subpath {w : V | w ∈ pu.support} pv hpv_path
                (SimpleGraph.Walk.end_mem_support pu)
            have ha_pu_mem : a ∈ pu.support := ha_pu
            have ha_ne_u : a ≠ u := fun h => hu_not_pv (hq'_sub a (SimpleGraph.Walk.end_mem_support q') |> fun hm => h ▸ hm)
            have ha_ne_v : a ≠ v := fun h => hv_not_pu (h ▸ ha_pu_mem)
            let p' : H.Walk u a := pu.takeUntil a ha_pu_mem
            have hp'_path : p'.IsPath := hpu_path.takeUntil ha_pu_mem
            have hp'_len : p'.length ≤ H.dist x₀ u := by
              rw [← hpu_len]
              have hspec := congrArg SimpleGraph.Walk.length (pu.take_spec ha_pu_mem)
              rw [SimpleGraph.Walk.length_append] at hspec
              exact Nat.le.intro hspec
            -- Path `r_walk = q'.append p'.reverse : H.Walk v u`.
            let r_walk : H.Walk v u := q'.append p'.reverse
            have hr_path : r_walk.IsPath := by
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
              rw [List.nodup_append]
              refine ⟨hq'_path.support_nodup, hp'_path.reverse.support_nodup.tail, ?_⟩
              intro w₁ hwq w₂ hwp hEq
              subst hEq
              have hwp_supp : w₁ ∈ p'.support := by
                have h1 : w₁ ∈ p'.reverse.support := List.mem_of_mem_tail hwp
                simpa [SimpleGraph.Walk.support_reverse] using h1
              have hwp_pu : w₁ ∈ pu.support := pu.support_takeUntil_subset_support ha_pu_mem hwp_supp
              have hwa : w₁ = a := hq'_first w₁ hwq hwp_pu
              subst hwa
              have hhead : p'.reverse.support = w₁ :: p'.reverse.support.tail := by
                cases p'.reverse <;> rfl
              have hnod := hp'_path.reverse.support_nodup
              rw [hhead, List.nodup_cons] at hnod
              exact hnod.1 hwp
            have huv_not_r : s(u, v) ∉ r_walk.edges := by
              intro hmem
              rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
              rcases hmem with hq_edge | hp_edge
              · have hu_in_q' : u ∈ q'.support :=
                  SimpleGraph.Walk.fst_mem_support_of_mem_edges q' hq_edge
                exact hu_not_pv (hq'_sub u hu_in_q')
              · have hv_in_p' : v ∈ p'.support := by
                  have h1 : s(u, v) ∈ p'.edges := by
                    simpa [SimpleGraph.Walk.edges_reverse] using hp_edge
                  exact SimpleGraph.Walk.snd_mem_support_of_mem_edges p' h1
                exact hv_not_pu (pu.support_takeUntil_subset_support ha_pu_mem hv_in_p')
            let C : H.Walk u u := SimpleGraph.Walk.cons huv r_walk
            have hC_cyc : C.IsCycle :=
              (SimpleGraph.Walk.cons_isCycle_iff r_walk huv).mpr ⟨hr_path, huv_not_r⟩
            have hC_len : C.length ≤ g₀ := by
              have hlen_eq : C.length = 1 + q'.length + p'.length := by
                simp only [C, r_walk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
                  SimpleGraph.Walk.length_reverse]
                omega
              omega
            have h_uv_mem : s(u, v) ∈ C.edges := by simp [C]
            have h_up_mem : s(u, par u) ∈ C.edges := by
              have h1 : s(u, par u) ∈ p'.edges := hpu_take a ha_pu_mem ha_ne_u hu0
              have h2 : s(u, par u) ∈ p'.reverse.edges := by
                simpa [SimpleGraph.Walk.edges_reverse] using h1
              simp only [C, r_walk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
                List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr h2)
            exact ⟨huv, bp.symm u v (par u) (hcyc u C hC_cyc hC_len u huR v (par u) h_uv_mem h_up_mem)⟩
        have hncard := Set.ncard_le_ncard hsub_block (bp.block_finite u huR (par u) h_up)
        rw [Set.ncard_coe_finset] at hncard
        exact le_trans hncard (bp.block_size_le u huR (par u) h_up)

/-- **Equation (4.1)**: pointwise and `ℓ²` short-walk kernel bounds from `bp.SatisfiesCycleCond`. -/
theorem eq41_rwPow_le_of_cycleCond {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} {r g₀ : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    (hcyc : bp.SatisfiesCycleCond g₀)
    {c_d C_d D : ℝ} (hc : 0 < c_d) (hC : c_d ≤ C_d) (hD : 0 < D)
    (hdeg_lo : ∀ v : V, c_d * D ≤ (H.degree v : ℝ))
    (hdeg_hi : ∀ v : V, (H.degree v : ℝ) ≤ C_d * D)
    (i : ℕ) (hi : 2 * i + 1 ≤ g₀) (x y : V) :
    Spec.rwPow H i x y ≤
      (C_d / c_d) * (2 * Real.sqrt ((r : ℝ) * C_d * D) / (c_d * D)) ^ i :=
  eq41_rwPow_le_of_ball_orientation H hc hC hD hdeg_lo hdeg_hi x i r
    (bfs_ball_orientation bp hr1 hcyc x i hi) y

/-- `ℓ²` short-walk kernel sum bound `∑_y P^i(x, y)^2 ≤ max_y P^i(x, y)`. -/
theorem eq41_rwPow_sq_sum_le {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} {r g₀ : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    (hcyc : bp.SatisfiesCycleCond g₀)
    {c_d C_d D : ℝ} (hc : 0 < c_d) (hC : c_d ≤ C_d) (hD : 0 < D)
    (hdeg_lo : ∀ v : V, c_d * D ≤ (H.degree v : ℝ))
    (hdeg_hi : ∀ v : V, (H.degree v : ℝ) ≤ C_d * D)
    (i : ℕ) (hi : 2 * i + 1 ≤ g₀) (x : V) :
    ∑ y : V, (Spec.rwPow H i x y) ^ 2 ≤
      (C_d / c_d) * (2 * Real.sqrt ((r : ℝ) * C_d * D) / (c_d * D)) ^ i := by
  have hdeg_pos : ∀ v : V, 0 < H.degree v := fun v =>
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hc hD) (hdeg_lo v))
  set B : ℝ := (C_d / c_d) * (2 * Real.sqrt ((r : ℝ) * C_d * D) / (c_d * D)) ^ i
  calc ∑ y : V, (Spec.rwPow H i x y) ^ 2
      = ∑ y : V, Spec.rwPow H i x y * Spec.rwPow H i x y :=
        Finset.sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y : V, B * Spec.rwPow H i x y :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right
            (eq41_rwPow_le_of_cycleCond bp hr1 hcyc hc hC hD hdeg_lo hdeg_hi i hi x y)
            (rwPow_nonneg H i x y)
    _ = B * ∑ y : V, Spec.rwPow H i x y := (Finset.mul_sum _ _ _).symm
    _ = B := by rw [rwPow_row_sum_eq_one H hdeg_pos i x, mul_one]

/-- Support of `Spec.rwPow H i x`: `rwPow H i x y = 0` outside `Spec.ballFinset H x i`. -/
lemma rwPow_eq_zero_of_notMem_ball {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i : ℕ) (x y : V)
    (hy : y ∉ Spec.ballFinset H x i) :
    Spec.rwPow H i x y = 0 := by
  induction i generalizing x y with
  | zero =>
    have hxy : x ≠ y := by
      intro h
      subst h
      apply hy
      simp [Spec.ballFinset]
    rw [rwPow_zero H x y]
    simp [hxy]
  | succ i ih =>
    rw [rwPow_succ]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : H.Adj x z
    · have hyz : y ∉ Spec.ballFinset H z i := by
        intro hmem
        apply hy
        simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        refine ⟨hxz.reachable.trans hmem.1, ?_⟩
        obtain ⟨p, hp⟩ := hmem.1.exists_walk_length_eq_dist
        calc H.dist x y ≤ (SimpleGraph.Walk.cons hxz p).length := H.dist_le _
          _ = H.dist z y + 1 := by simp [hp]
          _ ≤ i + 1 := Nat.add_le_add_right hmem.2 1
      rw [ih z y hyz, mul_zero]
    · simp [Spec.rwStep, hxz]

/-- Upper bound on ball cardinality: `|B(x, k)| ≤ (Δ + 1) ^ k`. -/
theorem ballFinset_card_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {Δ : ℕ} (hΔ : ∀ v : V, H.degree v ≤ Δ)
    (x : V) (k : ℕ) :
    (Spec.ballFinset H x k).card ≤ (Δ + 1) ^ k := by
  induction k with
  | zero =>
    have h0 : Spec.ballFinset H x 0 = {x} := by
      ext y
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hd⟩
        exact (hr.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)).symm
      · rintro rfl
        exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    rw [h0]
    simp
  | succ k ih =>
    have hsub :
        Spec.ballFinset H x (k + 1) ⊆
          Spec.ballFinset H x k ∪ (Spec.ballFinset H x k).biUnion (fun u => H.neighborFinset u) := by
      intro y hy
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hle : H.dist x y ≤ k
      · exact Finset.mem_union_left _ (by simp [Spec.ballFinset, hy.1, hle])
      · have hne : y ≠ x := by
          intro h; subst h; simp at hle
        obtain ⟨p, hyp, hrp, hdp⟩ := exists_bfs_parent hy.1 hne
        have hp_mem : p ∈ Spec.ballFinset H x k := by
          simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hrp, by omega⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp_mem, (SimpleGraph.mem_neighborFinset H p y).mpr hyp.symm⟩)
    have hbi :
        ((Spec.ballFinset H x k).biUnion (fun u => H.neighborFinset u)).card ≤
          Δ * (Spec.ballFinset H x k).card := by
      calc ((Spec.ballFinset H x k).biUnion (fun u => H.neighborFinset u)).card
          ≤ ∑ u ∈ Spec.ballFinset H x k, (H.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Spec.ballFinset H x k, Δ := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [H.card_neighborFinset_eq_degree]
            exact hΔ u
        _ = Δ * (Spec.ballFinset H x k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (Spec.ballFinset H x (k + 1)).card
        ≤ (Spec.ballFinset H x k ∪
            (Spec.ballFinset H x k).biUnion (fun u => H.neighborFinset u)).card :=
          Finset.card_le_card hsub
      _ ≤ (Spec.ballFinset H x k).card +
            ((Spec.ballFinset H x k).biUnion (fun u => H.neighborFinset u)).card :=
          Finset.card_union_le _ _
      _ ≤ (Spec.ballFinset H x k).card + Δ * (Spec.ballFinset H x k).card :=
          Nat.add_le_add_left hbi _
      _ = (Δ + 1) * (Spec.ballFinset H x k).card := by ring
      _ ≤ (Δ + 1) * (Δ + 1) ^ k := Nat.mul_le_mul_left (Δ + 1) ih
      _ = (Δ + 1) ^ (k + 1) := by rw [pow_succ']

/-- **5/2 Exponential Ball Growth** (Section 4, p. 5): under `bp.SatisfiesCycleCond g₀` and
minimum degree `≥ 5 * r`, `|V| ≥ (5 / 2) ^ k` whenever `2 * k + 1 ≤ g₀`. -/
theorem ball_growth_five_halves {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} {r g₀ : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    (hcyc : bp.SatisfiesCycleCond g₀)
    (hmin : ∀ v : V, 5 * r ≤ H.degree v)
    (k : ℕ) (hk : 2 * k + 1 ≤ g₀) :
    (5 / 2 : ℝ) ^ k ≤ (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hstep : ∀ i : ℕ, i < k →
      (5 / 2 : ℝ) * ((Spec.ballFinset H x₀ i).card : ℝ) ≤
        ((Spec.ballFinset H x₀ (i + 1)).card : ℝ) := by
    intro i hi
    obtain ⟨dir, hcov, hout⟩ := bfs_ball_orientation bp hr1 hcyc x₀ (i + 1) (by omega)
    let B0 := Spec.ballFinset H x₀ i
    let B1 := Spec.ballFinset H x₀ (i + 1)
    have hB0_sub : B0 ⊆ B1 := by
      intro u hu
      simp only [B0, B1, Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, Nat.le_succ_of_le hu.2⟩
    have h5r : 5 * r * B0.card ≤ ∑ u ∈ B0, H.degree u := by
      calc 5 * r * B0.card = ∑ _u ∈ B0, (5 * r) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ B0, H.degree u := Finset.sum_le_sum fun u _ => hmin u
    have hdeg_in_B1 : ∀ u ∈ B0, H.neighborFinset u ⊆ B1 := by
      intro u hu v hv
      simp only [B0, Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have huv : H.Adj u v := (SimpleGraph.mem_neighborFinset H u v).mp hv
      simp only [B1, Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu.1.trans huv.reachable, le_trans (dist_adj_le_succ hu.1 huv) (Nat.add_le_add_right hu.2 1)⟩
    have hedge_count : ∑ u ∈ B0, H.degree u ≤ 2 * (r * B1.card) := by
      have hdir_sum :
          ∑ u ∈ B1, (B1.filter (dir u)).card ≤ r * B1.card := by
        calc ∑ u ∈ B1, (B1.filter (dir u)).card
            ≤ ∑ _u ∈ B1, r := Finset.sum_le_sum fun u hu => hout u hu
          _ = r * B1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcov_sum :
          ∑ u ∈ B0, H.degree u ≤
            ∑ u ∈ B1, ∑ v ∈ B1, ((if dir u v then 1 else 0) + (if dir v u then 1 else 0)) := by
        calc ∑ u ∈ B0, H.degree u
            = ∑ u ∈ B0, (H.neighborFinset u).card := by
              refine Finset.sum_congr rfl fun u _ => (H.card_neighborFinset_eq_degree u).symm
          _ = ∑ u ∈ B0, ∑ v ∈ B1, if H.Adj u v then 1 else 0 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              refine congrArg Finset.card ?_
              ext v
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨fun h => ⟨hdeg_in_B1 u hu ((SimpleGraph.mem_neighborFinset H u v).mpr h), h⟩,
                fun h => h.2⟩
          _ ≤ ∑ u ∈ B1, ∑ v ∈ B1, if H.Adj u v then 1 else 0 :=
              Finset.sum_le_sum_of_subset hB0_sub
          _ ≤ ∑ u ∈ B1, ∑ v ∈ B1, ((if dir u v then 1 else 0) + (if dir v u then 1 else 0)) := by
              refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
              by_cases huv : H.Adj u v
              · rcases hcov u hu v hv huv with h | h <;> simp [huv, h]
              · simp [huv]
      have hsplit :
          ∑ u ∈ B1, ∑ v ∈ B1, ((if dir u v then 1 else 0) + (if dir v u then 1 else 0)) =
            2 * ∑ u ∈ B1, (B1.filter (dir u)).card := by
        have h1 : ∀ u : V, ∑ v ∈ B1, (if dir u v then 1 else 0) = (B1.filter (dir u)).card := by
          intro u
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun u v => if dir v u then 1 else 0)]
        simp_rw [h1]
        omega
      omega
    have hnat : 5 * B0.card ≤ 2 * B1.card := by
      have hmul : r * (5 * B0.card) ≤ r * (2 * B1.card) := by
        calc r * (5 * B0.card) = 5 * r * B0.card := by ring
          _ ≤ 2 * (r * B1.card) := le_trans h5r hedge_count
          _ = r * (2 * B1.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hreal : (5 : ℝ) * (B0.card : ℝ) ≤ 2 * (B1.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hind : ∀ i : ℕ, i ≤ k → (5 / 2 : ℝ) ^ i ≤ ((Spec.ballFinset H x₀ i).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hx : x₀ ∈ Spec.ballFinset H x₀ 0 := by simp [Spec.ballFinset]
      have h1 : 1 ≤ (Spec.ballFinset H x₀ 0).card := Finset.card_pos.mpr ⟨x₀, hx⟩
      have h1r : (1 : ℝ) ≤ ((Spec.ballFinset H x₀ 0).card : ℝ) := by exact_mod_cast h1
      simpa using h1r
    | succ i ih =>
      intro hik
      have hprev := ih (Nat.le_of_succ_le hik)
      have hs := hstep i hik
      rw [pow_succ']
      nlinarith
  have hleV : ((Spec.ballFinset H x₀ k).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Spec.ballFinset H x₀ k))
  exact le_trans (hind k le_rfl) hleV

/-! ## Section 3: Disjoint-Support Product Independence and Local-Dirichlet `Conc43` Wrapper -/

/-- Expectation of a product over a finset of functions with pairwise disjoint coordinate supports
factorizes on a finite product probability space `FinProbSpace.pi Q`. -/
theorem pi_expect_prod_of_disjoint_support {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {Ω₀ : V → Type*} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
    (Q : ∀ u, FinProbSpace (Ω₀ u))
    (S : Finset ι) (supp : ι → Finset V) (g : ι → (∀ u, Ω₀ u) → ℝ)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (supp a) (supp b))
    (hsupp : ∀ a ∈ S, ∀ ω₁ ω₂, (∀ u ∈ supp a, ω₁ u = ω₂ u) → g a ω₁ = g a ω₂) :
    (FinProbSpace.pi Q).expect (fun ω => ∏ a ∈ S, g a ω) =
      ∏ a ∈ S, (FinProbSpace.pi Q).expect (g a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [FinProbSpace.expect_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj_as : Disjoint (supp a) (s.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hne
    have hga : ∀ ω₁ ω₂, (∀ u ∈ supp a, ω₁ u = ω₂ u) → g a ω₁ = g a ω₂ :=
      hsupp a (Finset.mem_insert_self a s)
    have hgs : ∀ ω₁ ω₂, (∀ u ∈ s.biUnion supp, ω₁ u = ω₂ u) →
        (∏ b ∈ s, g b ω₁) = ∏ b ∈ s, g b ω₂ := by
      intro ω₁ ω₂ heq
      refine Finset.prod_congr rfl fun b hb =>
        hsupp b (Finset.mem_insert_of_mem hb) ω₁ ω₂ fun u hu =>
          heq u (Finset.mem_biUnion.mpr ⟨b, hb, hu⟩)
    rw [FinProbSpace.pi_expect_mul_of_disjoint_support Q hdisj_as hga hgs]
    congr 1
    exact ih
      (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      (fun x hx => hsupp x (Finset.mem_insert_of_mem hx))

/-- Pairwise disjoint coordinate supports imply `FinProbSpace.MutuallyIndep`. -/
theorem pi_mutuallyIndep_of_disjoint_support {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    {Ω₀ : V → Type*} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
    (Q : ∀ u, FinProbSpace (Ω₀ u))
    (supp : ι → Finset V) (X : ι → (∀ u, Ω₀ u) → ℝ)
    (hdisj : ∀ a b : ι, a ≠ b → Disjoint (supp a) (supp b))
    (hsupp : ∀ a : ι, ∀ ω₁ ω₂, (∀ u ∈ supp a, ω₁ u = ω₂ u) → X a ω₁ = X a ω₂) :
    (FinProbSpace.pi Q).MutuallyIndep X := by
  intro f
  exact pi_expect_prod_of_disjoint_support Q Finset.univ supp (fun a ω => f a (X a ω))
    (fun a _ b _ hab => hdisj a b hab)
    (fun a _ ω₁ ω₂ h => by rw [hsupp a ω₁ ω₂ h])

/-- Pairwise disjoint coordinate supports imply exact joint-probability factorization
(the independence hypothesis required by `Conc43.concentration_on_L_43_of_conditionP`). -/
theorem pi_joint_prob_of_disjoint_support {V ι α : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {Ω₀ : V → Type*} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
    (Q : ∀ u, FinProbSpace (Ω₀ u))
    (supp : ι → Finset V) (X : ι → (∀ u, Ω₀ u) → α)
    (hdisj : ∀ a b : ι, a ≠ b → Disjoint (supp a) (supp b))
    (hsupp : ∀ a : ι, ∀ ω₁ ω₂, (∀ u ∈ supp a, ω₁ u = ω₂ u) → X a ω₁ = X a ω₂)
    (v : ι → α) :
    (Finset.univ.filter (fun ω => ∀ a : ι, X a ω = v a)).sum (FinProbSpace.pi Q).w =
      ∏ a : ι, (Finset.univ.filter (fun ω => X a ω = v a)).sum (FinProbSpace.pi Q).w := by
  let ind : ι → (∀ u, Ω₀ u) → ℝ := fun a ω => if X a ω = v a then 1 else 0
  have hprod_ind : ∀ ω, (∏ a : ι, ind a ω) = if ∀ a : ι, X a ω = v a then 1 else 0 := by
    intro ω
    by_cases hall : ∀ a : ι, X a ω = v a
    · simp [ind, hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨a₀, ha₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ind, ha₀])
  have hlhs :
      (Finset.univ.filter (fun ω => ∀ a : ι, X a ω = v a)).sum (FinProbSpace.pi Q).w =
        (FinProbSpace.pi Q).expect (fun ω => ∏ a : ι, ind a ω) := by
    simp_rw [hprod_ind]
    change (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω => ∀ a : ι, X a ω = v a)) = _
    rw [← (FinProbSpace.pi Q).expect_indicator]
    congr 1
    ext ω
    simp
  have hrhs : ∀ a : ι,
      (Finset.univ.filter (fun ω => X a ω = v a)).sum (FinProbSpace.pi Q).w =
        (FinProbSpace.pi Q).expect (ind a) := by
    intro a
    change (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω => X a ω = v a)) = _
    rw [← (FinProbSpace.pi Q).expect_indicator]
    congr 1
    ext ω
    simp [ind]
  rw [hlhs]
  simp_rw [hrhs]
  exact pi_expect_prod_of_disjoint_support Q Finset.univ supp ind
    (fun a _ b _ hab => hdisj a b hab)
    (fun a _ ω₁ ω₂ h => by simp only [ind, hsupp a ω₁ ω₂ h])

/-- Weighted local-Dirichlet `SymQuadForm` at vertex `x` with weight `c`. -/
def localDirichletQuadForm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (c : ℝ) : SymQuadForm V :=
  SymQuadForm.ofEdgeWeights (fun u v => if u = x ∧ H.Adj u v then c else 0)

lemma localDirichletQuadForm_eval {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (c : ℝ) (g : V → ℝ) :
    (localDirichletQuadForm H x c).eval g = c * localDirichlet H x g := by
  unfold localDirichletQuadForm SymQuadForm.eval SymQuadForm.ofEdgeWeights localDirichlet
  simp only
  have houter :
      ∑ u : V, ∑ v : V, (if u = x ∧ H.Adj u v then c else 0) * (g u - g v) * (g u - g v) =
        ∑ v : V, (if H.Adj x v then c else 0) * (g x - g v) * (g x - g v) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hux
      exact Finset.sum_eq_zero fun v _ => by simp [hux]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [houter, Finset.mul_sum]
  have hfilt :
      ∑ v ∈ H.neighborFinset x, c * (g x - g v) ^ 2 =
        ∑ v : V, if H.Adj x v then c * (g x - g v) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

open Classical in
/-- Direct Matrix-Bernstein Equation (4.3) concentration wrapper for nonnegative vertex-weighted
local Dirichlet sums `∑_x a(x, ω) E_x(g)` with coordinate-support dependency degree `≤ Δ`. -/
theorem conc43_localDirichlet {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    {C_P T_P : ℝ} (hP : ConditionP H C_P T_P) (hdeg : ∀ x : V, 0 < H.degree x)
    {Ω₀ : V → Type} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
    (Q : ∀ u, FinProbSpace (Ω₀ u))
    (supp : V → Finset V) {Δ : ℕ}
    (hdep : ∀ x : V, (Finset.univ.filter (fun y : V => y ≠ x ∧ (supp x ∩ supp y).Nonempty)).card ≤ Δ)
    (a : V → (∀ u, Ω₀ u) → ℝ)
    (ha_nn : ∀ x ω, 0 ≤ a x ω)
    (ha_supp : ∀ x ω₁ ω₂, (∀ u ∈ supp x, ω₁ u = ω₂ u) → a x ω₁ = a x ω₂)
    {M C_mean ε : ℝ} (hM : 0 < M) (hC_mean : 0 ≤ C_mean) (hε : 0 < ε)
    (hbound : ∀ x ω, ∀ g ∈ L, a x ω * localDirichlet H x g ≤ M * dirichletEnergy H g)
    (hmean : ∀ g ∈ L, ∑ x : V, (FinProbSpace.pi Q).expect (a x) * localDirichlet H x g ≤
      C_mean * dirichletEnergy H g) :
    (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω =>
      ∃ g ∈ L, ε * dirichletEnergy H g <
        |∑ x : V, (a x ω - (FinProbSpace.pi Q).expect (a x)) * localDirichlet H x g|)) ≤
      2 * ((Δ + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) *
        Real.exp (- (ε / ((Δ + 1 : ℕ) : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (ε / ((Δ + 1 : ℕ) : ℝ)) / 3))) := by
  classical
  let depG : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ (supp x ∩ supp y).Nonempty
      symm := ⟨fun _ _ ⟨hne, hne'⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hdeg_dep : ∀ x : V, depG.degree x ≤ Δ := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : depG.neighborFinset x =
        Finset.univ.filter (fun y : V => y ≠ x ∧ (supp x ∩ supp y).Nonempty) := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, depG, ne_comm]
    rw [heq]
    exact hdep x
  obtain ⟨cls, hcls⟩ := greedy_coloring_of_maxDegree_le depG hdeg_dep
  let X : V → (∀ u, Ω₀ u) → SymQuadForm V := fun x ω => localDirichletQuadForm H x (a x ω)
  have hX_eval : ∀ x ω g, (X x ω).eval g = a x ω * localDirichlet H x g :=
    fun x ω g => localDirichletQuadForm_eval H x (a x ω) g
  have hX_mean : ∀ x g,
      (∑ ω', (FinProbSpace.pi Q).w ω' * (X x ω').eval g) =
        (FinProbSpace.pi Q).expect (a x) * localDirichlet H x g := by
    intro x g
    simp_rw [hX_eval]
    unfold FinProbSpace.expect
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => by ring
  have hindep : ∀ c : Fin (Δ + 1),
      let S := Finset.univ.filter (fun x : V => cls x = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω => ∀ x : S, X x.1 ω = v x)).sum (FinProbSpace.pi Q).w =
          ∏ x : S, (Finset.univ.filter (fun ω => X x.1 ω = v x)).sum (FinProbSpace.pi Q).w := by
    intro c S v
    have hdisj_S : ∀ x y : S, x ≠ y → Disjoint (supp x.1) (supp y.1) := by
      intro x y hxy
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hne_inter
      have hadj : depG.Adj x.1 y.1 := ⟨hne, hne_inter⟩
      exact hcls x.1 y.1 hadj ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)
    have hsupp_X : ∀ x : S, ∀ ω₁ ω₂, (∀ u ∈ supp x.1, ω₁ u = ω₂ u) → X x.1 ω₁ = X x.1 ω₂ := by
      intro x ω₁ ω₂ heq
      simp only [X, ha_supp x.1 ω₁ ω₂ heq]
    exact pi_joint_prob_of_disjoint_support Q (fun x : S => supp x.1) (fun x : S => X x.1)
      hdisj_S hsupp_X v
  have h43 := concentration_on_L_43_of_conditionP H L hP hdeg
    (FinProbSpace.pi Q).w_nonneg (FinProbSpace.pi Q).sum_w X
    (fun x ω => SymQuadForm.ofEdgeWeights_isShiftInv _)
    (fun x ω g _ => by rw [hX_eval]; exact mul_nonneg (ha_nn x ω) (localDirichlet_nonneg H x g))
    (Nat.succ_pos Δ) cls hindep hM hC_mean hε
    (fun x ω g hg => by rw [hX_eval]; exact hbound x ω g hg)
    (fun g hg => by simp_rw [hX_mean]; exact hmean g hg)
  have hfilt :
      Finset.univ.filter (fun ω =>
        ∃ g ∈ L, ε * dirichletEnergy H g <
          |∑ x : V, (a x ω - (FinProbSpace.pi Q).expect (a x)) * localDirichlet H x g|) =
      Finset.univ.filter (fun ω =>
        ∃ g ∈ L, ε * dirichletEnergy H g <
          |∑ x : V, ((X x ω).eval g - ∑ ω', (FinProbSpace.pi Q).w ω' * (X x ω').eval g)|) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    have hsum :
        ∑ x : V, (a x ω - (FinProbSpace.pi Q).expect (a x)) * localDirichlet H x g =
          ∑ x : V, ((X x ω).eval g - ∑ ω', (FinProbSpace.pi Q).w ω' * (X x ω').eval g) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hX_eval, hX_mean]
      ring
    rw [hsum]
  unfold FinProbSpace.prob
  rw [hfilt]
  exact h43

end Conjectures.Erdos.P585
