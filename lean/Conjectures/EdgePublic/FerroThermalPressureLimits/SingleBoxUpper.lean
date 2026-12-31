import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.OpenBoxDyadic
import Conjectures.EdgePublic.FerroThermalPressureLimits.NeumannCoarse
import Conjectures.EdgePublic.FerroThermalPressureLimits.BoxCollision
import Conjectures.EdgePublic.FerroThermalPressureLimits.BoxPoincare
import Conjectures.EdgePublic.FerroThermalPressureLimits.UpperBoundBox

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 6b: Coarse-Graining Map and Single-Box Upper Bound -/

/-- Coarse-graining map from fine `p`-particle functions on `Box3 L` to `GridPt G`,
averaging over good separated configurations in each coarse cube. -/
noncomputable def coarseMap {L G : Fin 3 → ℕ} {s p : ℕ}
    (_hGs : ∀ i, G i * s ≤ L i) (f : (Fin p → Box3 L) → ℝ) : (Fin p → GridPt G) → ℝ := fun c =>
  let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
  (s : ℝ) ^ ((3 * p : ℝ) / 2) * ((Gd.card : ℝ)⁻¹ * ∑ x ∈ Gd, f x)

private lemma coarseMap_add {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (f g : (Fin p → Box3 L) → ℝ) :
    coarseMap hGs (f + g) = coarseMap hGs f + coarseMap hGs g := by
  ext c; simp only [coarseMap, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma coarseMap_smul {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (r : ℝ) (f : (Fin p → Box3 L) → ℝ) :
    coarseMap hGs (r • f) = r • coarseMap hGs f := by
  ext c; simp only [coarseMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma goodCubeConf_comp_perm {L G : Fin 3 → ℕ} {s p : ℕ}
    (σ : Equiv.Perm (Fin p)) (c : Fin p → GridPt G) (x : Fin p → Box3 L) :
    GoodCubeConf s p (c ∘ σ) x ↔ GoodCubeConf s p c (x ∘ σ.symm) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k i => by simpa [Function.comp] using h1 (σ.symm k) i,
      fun j₁ j₂ hne => h2 (σ.symm j₁) (σ.symm j₂) (fun h => hne (σ.symm.injective h))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k i => by simpa [Function.comp] using h1 (σ k) i,
      fun j₁ j₂ hne => by simpa [Function.comp] using h2 (σ j₁) (σ j₂) (fun h => hne (σ.injective h))⟩

private lemma coarseMap_symm {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    {f : (Fin p → Box3 L) → ℝ} (hf : ∀ σ : Equiv.Perm (Fin p), ∀ x, f (x ∘ σ) = f x) :
    WithLp.toLp 2 (coarseMap hGs f) ∈ symSub G p := by
  intro σ c
  dsimp only [coarseMap, WithLp.ofLp_toLp]
  let e : (Fin p → Box3 L) ≃ (Fin p → Box3 L) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := fun x => funext fun k => by simp [Function.comp]
      right_inv := fun x => funext fun k => by simp [Function.comp] }
  have hGd_card : ((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (c ∘ σ))).card =
      ((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)).card :=
    Finset.card_bij (fun x _ => e x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (goodCubeConf_comp_perm σ c x).mp (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (goodCubeConf_comp_perm σ c (e.symm y)).mpr (by
          rw [show (e.symm y) ∘ σ.symm = y from funext fun k => by simp [e]]
          exact (Finset.mem_filter.mp hy).2)⟩,
        e.apply_symm_apply y⟩)
  have hGd_sum : ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (c ∘ σ)), f x =
      ∑ y ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f y :=
    Finset.sum_bij (fun x _ => e x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (goodCubeConf_comp_perm σ c x).mp (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (goodCubeConf_comp_perm σ c (e.symm y)).mpr (by
          rw [show (e.symm y) ∘ σ.symm = y from funext fun k => by simp [e]]
          exact (Finset.mem_filter.mp hy).2)⟩,
        e.apply_symm_apply y⟩)
      (fun x _ => (hf σ.symm x).symm)
  rw [hGd_card, hGd_sum]

private lemma coarseMap_sq_eq {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) (c : Fin p → GridPt G) :
    let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
    (coarseMap hGs f c) ^ 2 = (s : ℝ) ^ (3 * p) * ((Gd.card : ℝ)⁻¹ * ∑ x ∈ Gd, f x) ^ 2 := by
  intro Gd; dsimp only [coarseMap]; rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ ((3 * p : ℝ) / 2)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg s)]
  congr 1; rw [show (3 * p : ℝ) / 2 * (2 : ℕ) = ((3 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma coarseMap_energy_le {L G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hs_ray : 2 * (4 * p + 5) ^ 3 ≤ s) (hGs : ∀ i, G i * s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) :
    let η_main : ℝ := (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2))
    let η_rem : ℝ := (64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)
    gridEnergyP G (coarseMap hGs f) ≤
      (1 / 2 : ℝ) * (η_main + 3 * (p : ℝ) * η_rem) * (s : ℝ) ^ 2 * rawEnergyP f := by
  intro η_main η_rem
  have hs_pos : 0 < s := by nlinarith
  have hsq : ∀ (k : Fin p) (d : Fin 3),
      ∑ c : Fin p → GridPt G,
        (coarseMap hGs f (Function.update c k (Function.update (c k) d (finNext (c k d)))) - coarseMap hGs f c) ^ 2 ≤
      η_main * (s : ℝ) ^ 2 * ∑ w : Fin p → Box3 L, edgeDiffSq f w k d +
        η_rem * (s : ℝ) ^ 2 * (∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j))) := by
    intro k d
    have heq : ∑ c : Fin p → GridPt G,
        (coarseMap hGs f (Function.update c k (Function.update (c k) d (finNext (c k d)))) - coarseMap hGs f c) ^ 2 =
        (s : ℝ) ^ (3 * p) * ∑ c : Fin p → GridPt G,
          ((((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (Function.update c k (Function.update (c k) d (finNext (c k d)))))).card : ℝ)⁻¹ *
            ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (Function.update c k (Function.update (c k) d (finNext (c k d))))), f x -
          (((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)).card : ℝ)⁻¹ *
            ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [coarseMap]; rw [← mul_sub, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg s)]
      congr 1; rw [show (3 * p : ℝ) / 2 * (2 : ℕ) = ((3 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [heq]; exact coarse_dir_energy_le hp hs_poinc hs_good hs_ray hGs f k d
  have hηr_nn : 0 ≤ η_rem := by
    dsimp only [η_rem]
    exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) (by positivity)
  calc gridEnergyP G (coarseMap hGs f)
      ≤ (1 / 2 : ℝ) * ∑ k : Fin p, ∑ d : Fin 3,
          (η_main * (s : ℝ) ^ 2 * ∑ w : Fin p → Box3 L, edgeDiffSq f w k d +
            η_rem * (s : ℝ) ^ 2 * (∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hsq k d) (by norm_num)
    _ = (1 / 2 : ℝ) * (η_main * (s : ℝ) ^ 2 * rawEnergyP f +
          3 * (p : ℝ) * η_rem * (s : ℝ) ^ 2 *
            (∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)))) := by
        congr 1; simp_rw [Finset.sum_add_distrib]
        congr 1
        · dsimp only [rawEnergyP]; simp_rw [← Finset.mul_sum]
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ) * (η_main * (s : ℝ) ^ 2 * rawEnergyP f +
          3 * (p : ℝ) * η_rem * (s : ℝ) ^ 2 * rawEnergyP f) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (sum_rawEnergyOn_coarseCube_le hGs f)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) hηr_nn) (sq_nonneg _))
    _ = (1 / 2 : ℝ) * (η_main + 3 * (p : ℝ) * η_rem) * (s : ℝ) ^ 2 * rawEnergyP f := by ring

private lemma coarseMap_norm_lb {L G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hGs : ∀ i, G i * s ≤ L i) (hstrip : ∀ i, L i ≤ G i * s + s)
    (r : ℕ → ℕ) (hr_pos : ∀ m, 1 ≤ r m) (hr_mono : ∀ m, r m ≤ r (m + 1))
    (hr0_eq : r 0 = s * s)
    (hL_big : ∀ i, 2 * (p + 2) * r p ≤ L i)
    (hinward : ∀ i, r 0 + s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) :
    let ratioMax := ∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3
    let α_rat := 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * ratioMax + 6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ))
    let α_en := 48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
      6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2
    (1 - α_rat) * (∑ x : Fin p → Box3 L, if Function.Injective x then f x ^ 2 else 0) - α_en * rawEnergyP f ≤
      ‖WithLp.toLp 2 (coarseMap hGs f)‖ ^ 2 := by
  intro ratioMax α_rat α_en
  have hs_pos : 0 < s := by nlinarith
  have hbad := bad_mass_le hp r hr_pos hr_mono hL_big f
  have hbdy := boundary_strip_mass_le hp G s (r 0) hs_pos (hr_pos 0) hstrip hinward f
  have hnorm_eq : ‖WithLp.toLp 2 (coarseMap hGs f)‖ ^ 2 = ∑ c : Fin p → GridPt G, (coarseMap hGs f c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _ ▸ sq_abs _
  have hgood_sum : ∑ c : Fin p → GridPt G,
        ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f x ^ 2 ≤
      1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyP f + ‖WithLp.toLp 2 (coarseMap hGs f)‖ ^ 2 := by
    rw [hnorm_eq]
    have hcell : ∀ c : Fin p → GridPt G,
        ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f x ^ 2 ≤
          1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 *
            rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) +
          (coarseMap hGs f c) ^ 2 := fun c => by
      let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
      let avg := (Gd.card : ℝ)⁻¹ * ∑ x ∈ Gd, f x
      have hcard_lb := goodCube_card_lb hp hs_good hGs c
      have hGd_pos : (0 : ℝ) < (Gd.card : ℝ) := lt_of_lt_of_le (by positivity) hcard_lb
      have hGd_le : (Gd.card : ℝ) ≤ (s : ℝ) ^ (3 * p) := by
        have hsub : Gd ⊆ Fintype.piFinset fun j : Fin p => coarseCube s hGs (c j) := fun x hx =>
          Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1 j⟩
        have hc : (Fintype.piFinset fun j : Fin p => coarseCube s hGs (c j)).card = s ^ (3 * p) := by
          rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hc
      have hvar_id : ∑ x ∈ Gd, f x ^ 2 = ∑ x ∈ Gd, (f x - avg) ^ 2 + (Gd.card : ℝ) * avg ^ 2 := by
        have hsum_f : ∑ x ∈ Gd, f x = (Gd.card : ℝ) * avg := by
          dsimp only [avg]; rw [← mul_assoc, mul_inv_cancel₀ hGd_pos.ne', one_mul]
        have hexp : ∑ x ∈ Gd, (f x - avg) ^ 2 =
            ∑ x ∈ Gd, f x ^ 2 - 2 * avg * (∑ x ∈ Gd, f x) + (Gd.card : ℝ) * avg ^ 2 := by
          have : ∑ x ∈ Gd, (f x - avg) ^ 2 = ∑ x ∈ Gd, (f x ^ 2 - 2 * avg * f x + avg ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_f] at hexp; linarith
      have hvbd := cube_var_bd hp hs_poinc hs_good hGs c f
      rw [hvar_id, coarseMap_sq_eq hGs f c]
      exact add_le_add hvbd (mul_le_mul_of_nonneg_right hGd_le (sq_nonneg _))
    refine (Finset.sum_le_sum fun c _ => hcell c).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sum_rawEnergyOn_coarseCube_le hGs f) (by positivity)) le_rfl
  have hcover : (∑ x : Fin p → Box3 L, if Function.Injective x then f x ^ 2 else 0) ≤
      (∑ x : Fin p → Box3 L, if BadConf (r 0) x then f x ^ 2 else 0) +
      (∑ x : Fin p → Box3 L, if BdyConf G s (r 0) x then f x ^ 2 else 0) +
      ∑ c : Fin p → GridPt G, ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f x ^ 2 := by
    have hdj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p → GridPt G)) : Set (Fin p → GridPt G))
        (fun c => (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)) := by
      intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      apply hne; funext k; funext i
      have a1 := (Finset.mem_filter.mp h1).2.1 k i; have a2 := (Finset.mem_filter.mp h2).2.1 k i
      exact Fin.ext ((Nat.div_eq_of_lt_le a1.1 a1.2).symm.trans (Nat.div_eq_of_lt_le a2.1 a2.2))
    have hbi : ∑ c : Fin p → GridPt G, ∑ x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c), f x ^ 2 =
        ∑ x : Fin p → Box3 L, if ∃ c : Fin p → GridPt G, GoodCubeConf s p c x then f x ^ 2 else 0 := by
      rw [← Finset.sum_biUnion hdj, ← Finset.sum_filter]
      congr 1; ext x; simp
    rw [hbi, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hI : Function.Injective x
    · rw [ite_eq_left hI]
      by_cases hB : BadConf (r 0) x
      · rw [ite_eq_left hB]
        have h1 : 0 ≤ if BdyConf G s (r 0) x then f x ^ 2 else 0 := by
          by_cases h : BdyConf G s (r 0) x
          · rw [ite_eq_left h]; positivity
          · rw [ite_eq_right h]
        have h2 : 0 ≤ if ∃ c : Fin p → GridPt G, GoodCubeConf s p c x then f x ^ 2 else 0 := by
          by_cases h : ∃ c : Fin p → GridPt G, GoodCubeConf s p c x
          · rw [ite_eq_left h]; positivity
          · rw [ite_eq_right h]
        linarith
      · by_cases hD : BdyConf G s (r 0) x
        · rw [ite_eq_left hD]
          have h1 : 0 ≤ if BadConf (r 0) x then f x ^ 2 else 0 := by split_ifs; positivity
          have h2 : 0 ≤ if ∃ c : Fin p → GridPt G, GoodCubeConf s p c x then f x ^ 2 else 0 := by split_ifs; exact sq_nonneg _; exact le_rfl
          linarith
        · have hin : ∀ k i, (x k i).val < G i * s := fun k i => by
            by_contra hge; exact hD ⟨hI, hB, k, i, not_lt.mp hge⟩
          let cx : Fin p → GridPt G := fun k i => ⟨(x k i).val / s, Nat.div_lt_of_lt_mul (by linarith [hin k i])⟩
          have hgood_x : GoodCubeConf s p cx x := by
            refine ⟨fun k i => ⟨Nat.div_mul_le_self _ _, ?_⟩, fun j₁ j₂ hne => ?_⟩
            · dsimp only [cx]; have := Nat.lt_div_mul_add hs_pos (a := (x k i).val); linarith
            · have hsep : 2 * r 0 < distInf (x j₁) (x j₂) := by
                by_contra hle; exact hB ⟨hI, j₁, j₂, hne, not_lt.mp hle⟩
              have hr0_ge : p + 1 ≤ r 0 := by rw [hr0_eq]; nlinarith
              omega
          rw [ite_eq_left (⟨cx, hgood_x⟩ : ∃ c : Fin p → GridPt G, GoodCubeConf s p c x),
              ite_eq_right hB, ite_eq_right hD]; linarith
    · rw [ite_eq_right hI]
      exact add_nonneg (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
        (by split_ifs <;> positivity)
  dsimp only [α_rat, α_en, ratioMax] at *
  linarith [hcover, hbad, hbdy, hgood_sum]

private lemma span_eigvec_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {W : Submodule ℝ (EuclideanSpace ℝ n)}
    (hinv : ∀ v ∈ W, WithLp.toLp 2 (M.mulVec v.ofLp) ∈ W)
    (J : Finset (Fin (Module.finrank ℝ W))) (μ : ℝ)
    (hJ : ∀ j ∈ J, (restrictMat_isSymmetric hM W hinv).eigenvalues rfl j ≤ μ)
    {v : EuclideanSpace ℝ n}
    (hv : v ∈ Submodule.span ℝ ((fun j => ((restrictMat_isSymmetric hM W hinv).eigenvectorBasis rfl j).1) '' (J : Set _))) :
    v ∈ W ∧ dotProduct v.ofLp (M.mulVec v.ofLp) ≤ μ * ‖v‖ ^ 2 := by
  let hTs := restrictMat_isSymmetric hM W hinv
  let eb := hTs.eigenvectorBasis rfl
  let ev := hTs.eigenvalues rfl
  let bJ : J → EuclideanSpace ℝ n := fun j => (eb j.1).1
  have hW_eq : Submodule.span ℝ ((fun j => (eb j).1) '' (J : Set _)) = Submodule.span ℝ (Set.range bJ) := by
    congr 1; ext w; simp [bJ]
  rw [hW_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hv
  rcases hv with ⟨c, rfl⟩
  have hsf : (c.sum fun i a => a • bJ i) = ∑ j : J, c j • (eb j.1).1 :=
    Finsupp.sum_fintype c (fun i a => a • bJ i) (fun _ => zero_smul _ _)
  rw [hsf]
  have hv_W : ∑ j : J, c j • (eb j.1).1 ∈ W :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (eb j.1).2
  have hquad : dotProduct (∑ j : J, c j • (eb j.1).1).ofLp (M.mulVec (∑ j : J, c j • (eb j.1).1).ofLp) =
      ∑ j : J, ev j.1 * (c j) ^ 2 := by
    have hof : (∑ j : J, c j • (eb j.1).1).ofLp = ∑ j : J, c j • (eb j.1).1.ofLp := by ext η; simp
    rw [hof, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single j₁]
    · have hev1 := congr_arg WithLp.ofLp (congr_arg Subtype.val (hTs.apply_eigenvectorBasis rfl j₁.1))
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change c j₁ * (c j₁ * dotProduct (eb j₁.1).1.ofLp (((restrictMat M W hinv) (eb j₁.1)).1.ofLp)) = _
      rw [show ((restrictMat M W hinv) (eb j₁.1)).1.ofLp = ev j₁.1 • (eb j₁.1).1.ofLp from hev1]
      rw [dotProduct_smul, smul_eq_mul,
          show dotProduct (eb j₁.1).1.ofLp (eb j₁.1).1.ofLp = inner ℝ (eb j₁.1).1 (eb j₁.1).1 by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp,
          real_inner_self_eq_norm_sq, show ‖(eb j₁.1).1‖ = ‖eb j₁.1‖ from rfl,
          eb.orthonormal.1 j₁.1, one_pow, mul_one]; ring
    · intro j₂ _ hne
      have hev2 := congr_arg WithLp.ofLp (congr_arg Subtype.val (hTs.apply_eigenvectorBasis rfl j₂.1))
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change c j₁ * (c j₂ * dotProduct (eb j₁.1).1.ofLp (((restrictMat M W hinv) (eb j₂.1)).1.ofLp)) = 0
      rw [show ((restrictMat M W hinv) (eb j₂.1)).1.ofLp = ev j₂.1 • (eb j₂.1).1.ofLp from hev2]
      rw [dotProduct_smul, smul_eq_mul,
          show dotProduct (eb j₁.1).1.ofLp (eb j₂.1).1.ofLp = inner ℝ (eb j₁.1).1 (eb j₂.1).1 by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]]
      have hor := orthonormal_iff_ite.mp eb.orthonormal j₁.1 j₂.1
      rw [ite_eq_right (fun h => hne (Subtype.ext h.symm))] at hor
      change inner ℝ (eb j₁.1).1 (eb j₂.1).1 = 0 at hor; rw [hor]; ring
    · intro h; exact absurd (Finset.mem_univ j₁) h
  have hnorm : ‖∑ j : J, c j • (eb j.1).1‖ ^ 2 = ∑ j : J, (c j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [inner_sum, Finset.sum_eq_single j₁]
    · rw [real_inner_smul_left, real_inner_smul_right,
          show inner ℝ (eb j₁.1).1 (eb j₁.1).1 = 1 by
            change inner ℝ (eb j₁.1) (eb j₁.1) = 1
            rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 j₁.1, one_pow]]; ring
    · intro j₂ _ hne
      rw [real_inner_smul_left, real_inner_smul_right]
      have hor := orthonormal_iff_ite.mp eb.orthonormal j₁.1 j₂.1
      rw [ite_eq_right (fun h => hne (Subtype.ext h.symm))] at hor
      change inner ℝ (eb j₁.1).1 (eb j₂.1).1 = 0 at hor; rw [hor]; ring
    · intro h; exact absurd (Finset.mem_univ j₁) h
  refine ⟨hv_W, ?_⟩; rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hJ j.1 j.2) (sq_nonneg _)

private lemma coarseMap_win_bd {l p : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (hp : 1 ≤ p)
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hE_eq : E_B = (boxEdges l a b_hi).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩))
    {s : ℕ} {G : Fin 3 → ℕ}
    (hGs : ∀ i, G i * s ≤ b_hi i - a i) (hstrip : ∀ i, b_hi i - a i ≤ G i * s + s)
    (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hs_ray : 2 * (4 * p + 5) ^ 3 ≤ s)
    (r : ℕ → ℕ) (hr_pos : ∀ m, 1 ≤ r m) (hr_mono : ∀ m, r m ≤ r (m + 1)) (hr0_eq : r 0 = s * s)
    (hL_big : ∀ i, 2 * (p + 2) * r p ≤ b_hi i - a i) (hinward : ∀ i, r 0 + s ≤ b_hi i - a i)
    {β Λ δ μ : ℝ} (_hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ) (hμ_le : μ ≤ Λ / β)
    (hα_rat : 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) +
      6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)) ≤ δ / 2)
    (hα_en : (48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
      6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) * (2 * Λ / β) ≤ δ / 2)
    (hη_ub : (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2)) +
      3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) ≤ 1 + δ)
    (v : EuclideanSpace ℝ (boxSet l a b_hi → Bool)) (hv_sec : v ∈ secSub (boxSet l a b_hi) p)
    (hv_en : dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) ≤ μ * ‖v‖ ^ 2) :
    let w := WithLp.toLp 2 (coarseMap hGs (stateToParticle (p := p) hhi v.ofLp))
    let C := ((1 + δ) / (1 - δ)) * (s : ℝ) ^ 2
    (1 - δ) * (p.factorial : ℝ) * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 ∧
    gridEnergyP G w.ofLp ≤ (C * μ) * ‖w‖ ^ 2 := by
  intro w C
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  obtain ⟨hnm_f, hen_f⟩ := stateToParticle_norm_energy hhi E_B hE_eq v hv_sec
  have hnorm_lb := coarseMap_norm_lb hp hs_poinc hs_good hGs hstrip r hr_pos hr_mono hr0_eq hL_big hinward
    (stateToParticle (p := p) hhi v.ofLp)
  have hraw_le : rawEnergyP (stateToParticle (p := p) hhi v.ofLp) ≤ (2 * Λ / β) * ((p.factorial : ℝ) * ‖v‖ ^ 2) := by
    rw [hen_f]
    have h1 : dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) ≤ (Λ / β) * ‖v‖ ^ 2 :=
      hv_en.trans (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _))
    calc 2 * (p.factorial : ℝ) * dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp)
        ≤ 2 * (p.factorial : ℝ) * ((Λ / β) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Λ / β) * ((p.factorial : ℝ) * ‖v‖ ^ 2) := by ring
  have hraw_nn : 0 ≤ rawEnergyP (stateToParticle (p := p) hhi v.ofLp) := rawEnergyP_nonneg _
  have hlb1 : (1 - δ) * ((p.factorial : ℝ) * ‖v‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    have hα_en_nn : 0 ≤ 48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
        6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 := by positivity
    have hnn_p : 0 ≤ (p.factorial : ℝ) * ‖v‖ ^ 2 := by positivity
    rw [hnm_f] at hnorm_lb
    have h1 : (1 - δ / 2) * ((p.factorial : ℝ) * ‖v‖ ^ 2) ≤
        (1 - (16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) +
          6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)))) * ((p.factorial : ℝ) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hα_rat]) hnn_p
    have h2 : (48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
          6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) *
          rawEnergyP (stateToParticle (p := p) hhi v.ofLp) ≤
        (δ / 2) * ((p.factorial : ℝ) * ‖v‖ ^ 2) :=
      calc _ ≤ (48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
            6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) *
            ((2 * Λ / β) * ((p.factorial : ℝ) * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hraw_le hα_en_nn
        _ = ((48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
            6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) *
            (2 * Λ / β)) * ((p.factorial : ℝ) * ‖v‖ ^ 2) := by ring
        _ ≤ (δ / 2) * ((p.factorial : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hα_en hnn_p
    linarith
  have hen_ub : gridEnergyP G w.ofLp ≤ (C * μ) * ‖w‖ ^ 2 := by
    have hcg := coarseMap_energy_le hp hs_poinc hs_good hs_ray hGs (stateToParticle (p := p) hhi v.ofLp)
    calc gridEnergyP G w.ofLp
        ≤ (1 / 2 : ℝ) * (1 + δ) * (s : ℝ) ^ 2 * rawEnergyP (stateToParticle (p := p) hhi v.ofLp) :=
          hcg.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_ub (by norm_num)) (sq_nonneg _)) hraw_nn)
      _ = (1 + δ) * (s : ℝ) ^ 2 * dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) * (p.factorial : ℝ) := by
          rw [hen_f]; ring
      _ ≤ (1 + δ) * (s : ℝ) ^ 2 * (μ * ((p.factorial : ℝ) * ‖v‖ ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hv_en (mul_nonneg (mul_nonneg h1p_pos.le (sq_nonneg (s : ℝ))) (Nat.cast_nonneg p.factorial))
          calc (1 + δ) * (s : ℝ) ^ 2 * dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) * (p.factorial : ℝ)
              = (1 + δ) * (s : ℝ) ^ 2 * (p.factorial : ℝ) * dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) := by ring
            _ ≤ (1 + δ) * (s : ℝ) ^ 2 * (p.factorial : ℝ) * (μ * ‖v‖ ^ 2) := this
            _ = (1 + δ) * (s : ℝ) ^ 2 * (μ * ((p.factorial : ℝ) * ‖v‖ ^ 2)) := by ring
      _ ≤ (1 + δ) * (s : ℝ) ^ 2 * (μ * (‖w‖ ^ 2 / (1 - δ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hμ0) (by positivity)
          rw [le_div_iff₀ h1m_pos]; linarith
      _ = (C * μ) * ‖w‖ ^ 2 := by dsimp only [C]; field_simp [h1m_pos.ne']
  exact ⟨by linarith, hen_ub⟩

private lemma finrank_map_eq_of_injective_on {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (W : Submodule ℝ E) (Φ : E →ₗ[ℝ] F)
    (hinj : ∀ v ∈ W, Φ v = 0 → v = 0) :
    Module.finrank ℝ (W.map Φ) = Module.finrank ℝ W := by
  let Φ_res : W →ₗ[ℝ] W.map Φ :=
    { toFun := fun v => ⟨Φ v.1, Submodule.mem_map_of_mem v.2⟩
      map_add' := fun u v => Subtype.ext (Φ.map_add u.1 v.1)
      map_smul' := fun r' v => Subtype.ext (Φ.map_smul r' v.1) }
  have h1 : Function.Injective Φ_res := by
    rw [injective_iff_map_eq_zero]; intro v hv
    exact Subtype.ext (hinj v.1 v.2 (congr_arg Subtype.val hv))
  have h2 : Function.Surjective Φ_res := fun ⟨w, hw⟩ => by
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  exact (LinearEquiv.ofBijective Φ_res ⟨h1, h2⟩).symm.finrank_eq

private lemma eigval_nonneg_graphHB {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (E_B : Finset (B × B)) (p : ℕ)
    (k : Fin (Module.finrank ℝ (hwSub B p))) :
    0 ≤ (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p)
      (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k := by
  let hTs := restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p)
    (fun _ => graphHB_preserves_hwSub B E_B p)
  let eb := hTs.eigenvectorBasis rfl
  let ev := hTs.eigenvalues rfl
  have hev_k := congr_arg WithLp.ofLp (congr_arg Subtype.val (hTs.apply_eigenvectorBasis rfl k))
  have hq : dotProduct (eb k).1.ofLp ((graphHB B E_B).mulVec (eb k).1.ofLp) = ev k := by
    change dotProduct (eb k).1.ofLp
      (((restrictMat (graphHB B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)) (eb k)).1.ofLp) = ev k
    rw [show ((restrictMat (graphHB B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)) (eb k)).1.ofLp =
      ev k • (eb k).1.ofLp from hev_k]
    rw [dotProduct_smul, smul_eq_mul,
        show dotProduct (eb k).1.ofLp (eb k).1.ofLp = inner ℝ (eb k).1 (eb k).1 by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp,
        real_inner_self_eq_norm_sq, show ‖(eb k).1‖ = ‖eb k‖ from rfl,
        eb.orthonormal.1 k, one_pow, mul_one]
  have hnn_q : 0 ≤ dotProduct (eb k).1.ofLp ((graphHB B E_B).mulVec (eb k).1.ofLp) := by
    dsimp only [graphHB]; rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg fun _ _ => by rw [edgeHB_quad_eq]; positivity
  linarith

private noncomputable def coarseMapLinear {l p s : ℕ} {a b_hi G : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (hGs : ∀ i, G i * s ≤ b_hi i - a i) :
    EuclideanSpace ℝ (boxSet l a b_hi → Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin p → GridPt G) where
  toFun v := WithLp.toLp 2 (coarseMap hGs (stateToParticle (p := p) hhi v.ofLp))
  map_add' u v := by
    have hst : stateToParticle (p := p) hhi (u + v).ofLp =
        stateToParticle (p := p) hhi u.ofLp + stateToParticle (p := p) hhi v.ofLp := by
      ext x; dsimp only [stateToParticle, Pi.add_apply]; split_ifs <;> simp
    ext c; change coarseMap hGs (stateToParticle (p := p) hhi (u + v).ofLp) c = _
    rw [hst, coarseMap_add]; rfl
  map_smul' r' v := by
    have hst : stateToParticle (p := p) hhi (r' • v).ofLp =
        r' • stateToParticle (p := p) hhi v.ofLp := by
      ext x; dsimp only [stateToParticle, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    ext c; change coarseMap hGs (stateToParticle (p := p) hhi (r' • v).ofLp) c = _
    rw [hst, coarseMap_smul]; rfl

private lemma finrank_span_sub_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {n : ℕ} (eb : OrthonormalBasis (Fin n) ℝ W) (J : Finset (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ ((fun j => (eb j).1) '' (J : Set _))) = J.card := by
  let bJ : J → E := fun j => (eb j.1).1
  have ho : Orthonormal ℝ bJ := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    have h := orthonormal_iff_ite.mp eb.orthonormal j₁.1 j₂.1
    change inner ℝ (eb j₁.1).1 (eb j₂.1).1 = _
    by_cases he : j₁ = j₂
    · subst he; rw [ite_eq_left rfl]; rw [ite_eq_left rfl] at h; exact h
    · rw [ite_eq_right he]; rw [ite_eq_right (fun h1 => he (Subtype.ext h1))] at h; exact h
  have hW_eq : Submodule.span ℝ ((fun j => (eb j).1) '' (J : Set _)) = Submodule.span ℝ (Set.range bJ) := by
    congr 1; ext v; simp [bJ]
  rw [hW_eq, finrank_span_eq_card ho.linearIndependent, Fintype.card_coe]

/-- Low-energy sector comparison: for `1 ≤ p ≤ N_0`, the Boltzmann sum over eigenvalues `μ ≤ Λ / β`
is bounded by the symmetric Neumann Boltzmann sum on the coarse grid `G` at temperature `β_eff`. -/
private lemma sector_low_energy_le_sym_neumann {l p : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (hp : 1 ≤ p)
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hE_eq : E_B = (boxEdges l a b_hi).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩))
    {s : ℕ} {G : Fin 3 → ℕ} (hG_pos : ∀ i, 0 < G i)
    (hGs : ∀ i, G i * s ≤ b_hi i - a i) (hstrip : ∀ i, b_hi i - a i ≤ G i * s + s)
    (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hs_ray : 2 * (4 * p + 5) ^ 3 ≤ s)
    (r : ℕ → ℕ) (hr_pos : ∀ m, 1 ≤ r m) (hr_mono : ∀ m, r m ≤ r (m + 1)) (hr0_eq : r 0 = s * s)
    (hL_big : ∀ i, 2 * (p + 2) * r p ≤ b_hi i - a i) (hinward : ∀ i, r 0 + s ≤ b_hi i - a i)
    {β Λ δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα_rat : 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) +
      6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)) ≤ δ / 2)
    (hα_en : (48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
      6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) * (2 * Λ / β) ≤ δ / 2)
    (hη_ub : (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2)) +
      3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) ≤ 1 + δ) :
    let B := boxSet l a b_hi
    let hTs := restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)
    let ev := hTs.eigenvalues rfl
    let β_eff := ((1 - δ) / (1 + δ)) * (β / (s : ℝ) ^ 2)
    ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k => ev k ≤ Λ / β),
      Real.exp (-β * ev k) ≤
    ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) := by
  intro B hTs ev β_eff
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  let C : ℝ := ((1 + δ) / (1 - δ)) * (s : ℝ) ^ 2
  have hC_pos : 0 < C := by positivity
  have hβC : β / C = β_eff := by
    dsimp only [C, β_eff]; field_simp [h1m_pos.ne', h1p_pos.ne', hs_r_pos.ne']
  let S_low := (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k => ev k ≤ Λ / β)
  let eb := hTs.eigenvectorBasis rfl
  let Φ := coarseMapLinear (p := p) hhi hGs
  rw [← hβC]
  have hcard : ∀ k ∈ S_low,
      (S_low.filter fun k' => ev k' ≤ ev k).card ≤
      ((Finset.univ : Finset (Sym (GridPt G) p)).filter fun m => (m.1.map (neumEig3D G)).sum ≤ C * ev k).card := by
    intro k hk
    let J := S_low.filter fun k' => ev k' ≤ ev k
    have hev_k_le : ev k ≤ Λ / β := (Finset.mem_filter.mp hk).2
    have hev_nn : 0 ≤ ev k := eigval_nonneg_graphHB B E_B p k
    let W_in : Submodule ℝ (EuclideanSpace ℝ (B → Bool)) := Submodule.span ℝ ((fun j => (eb j).1) '' (J : Set _))
    let W_out : Submodule ℝ (EuclideanSpace ℝ (Fin p → GridPt G)) := W_in.map Φ
    have hPhi_bd : ∀ v ∈ W_in,
        (1 - δ) * (p.factorial : ℝ) * ‖v‖ ^ 2 ≤ ‖Φ v‖ ^ 2 ∧
        gridEnergyP G (Φ v).ofLp ≤ (C * ev k) * ‖Φ v‖ ^ 2 := fun v hv => by
      obtain ⟨hv_hw, hv_en⟩ := span_eigvec_quad_le (graphHB_isHermitian B E_B)
        (fun _ => graphHB_preserves_hwSub B E_B p) J (ev k)
        (fun j hj => (Finset.mem_filter.mp hj).2) hv
      exact coarseMap_win_bd hhi hp E_B hE_eq hGs hstrip hs_poinc hs_good hs_ray r hr_pos hr_mono hr0_eq
        hL_big hinward hβ hδ0 hδ1 hev_nn hev_k_le hα_rat hα_en hη_ub v hv_hw.1 hv_en
    have hdim_in : Module.finrank ℝ W_in = J.card := finrank_span_sub_orthonormal eb J
    have hdim_eq : Module.finrank ℝ W_out = Module.finrank ℝ W_in :=
      finrank_map_eq_of_injective_on W_in Φ fun v hv hzero => by
        have h0 : ‖Φ v‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow (by norm_num)]
        have hlb := (hPhi_bd v hv).1
        have hfp : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
        have hvn : 0 ≤ ‖v‖ := norm_nonneg v
        have hpos : 0 < (1 - δ) * (p.factorial : ℝ) := mul_pos h1m_pos hfp
        exact norm_eq_zero.mp (le_antisymm (by
          by_contra hgt; push Not at hgt
          have : 0 < (1 - δ) * (p.factorial : ℝ) * ‖v‖ ^ 2 := mul_pos hpos (sq_pos_of_pos hgt)
          linarith) hvn)
    have hWout_sym : W_out ≤ symSub G p := fun w hw => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact coarseMap_symm hGs (stateToParticle_perm hhi v.ofLp)
    have hWout_en : ∀ g ∈ W_out, gridEnergyP G g.ofLp ≤ (C * ev k) * ‖g‖ ^ 2 := fun g hg => by
      rcases Submodule.mem_map.mp hg with ⟨v, hv, rfl⟩
      exact (hPhi_bd v hv).2
    rw [← hdim_in, ← hdim_eq]
    exact sym_neumann_count_le hG_pos p (C * ev k) W_out hWout_sym hWout_en
  exact exp_sum_le_of_sublevel_card S_low (Finset.univ : Finset (Sym (GridPt G) p)) ev (fun m => (m.1.map (neumEig3D G)).sum) hβ hC_pos hcard

private lemma log_N0_tendsto_zero :
    let N0_fn (K : ℕ) : ℕ := ⌈48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1)⌉₊
    Filter.Tendsto (fun K : ℕ => Real.log (3 * ((N0_fn K : ℝ) + 1)) / ((K : ℝ) + 1) ^ 3)
      Filter.atTop (nhds 0) := by
  intro N0_fn
  let C1 : ℝ := 3 * (48 * (3 * ferroC * 8 + 1) + 2)
  have hC1_pos : 0 < C1 := by have := ferroC_pos; positivity
  have hhi : Filter.Tendsto (fun K : ℕ => (C1 * ((K : ℝ) + 1) ^ 2) / ((K : ℝ) + 1) ^ 3) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K : ℕ => C1 / ((K : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine h1.congr fun K => ?_
    have hne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.Eventually.of_forall fun K => by
      refine div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (N0_fn K); linarith)) (by positivity))
    (Filter.Eventually.of_forall fun K => ?_)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hK2 : ((K : ℝ) + 2) ^ 3 ≤ 8 * ((K : ℝ) + 1) ^ 3 := by
    have : (K : ℝ) + 2 ≤ 2 * ((K : ℝ) + 1) := by linarith
    calc _ ≤ (2 * ((K : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * ((K : ℝ) + 1) ^ 3 := by ring
  have hN0_ub : (N0_fn K : ℝ) + 1 ≤ (48 * (3 * ferroC * 8 + 1) + 2) * ((K : ℝ) + 1) ^ 5 := by
    have hc := Nat.ceil_lt_add_one (by have := ferroC_pos; positivity :
      0 ≤ 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1))
    have h1 : 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) ≤
        48 * (3 * ferroC * 8 + 1) * ((K : ℝ) + 1) ^ 5 := by
      have hf := ferroC_pos
      have h3 : (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) ≤ (3 * ferroC * 8 + 1) * ((K : ℝ) + 1) ^ 3 := by
        have : 1 ≤ ((K : ℝ) + 1) ^ 3 := one_le_pow₀ hK1
        nlinarith [hK2, hf]
      calc _ ≤ 48 * ((K : ℝ) + 1) ^ 2 * ((3 * ferroC * 8 + 1) * ((K : ℝ) + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 48 * (3 * ferroC * 8 + 1) * ((K : ℝ) + 1) ^ 5 := by ring
    have h5 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 5 := one_le_pow₀ hK1
    dsimp only [N0_fn]; linarith
  have hlog_ub : Real.log (3 * ((N0_fn K : ℝ) + 1)) ≤ C1 * ((K : ℝ) + 1) ^ 2 := by
    have hpos : 0 < 3 * ((N0_fn K : ℝ) + 1) := by positivity
    have hcube : Real.log (3 * ((N0_fn K : ℝ) + 1)) ≤ 3 * ((3 * ((N0_fn K : ℝ) + 1)) ^ ((1 : ℝ) / 3)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
      rw [Real.log_rpow hpos] at h1; linarith
    have hle_y : 3 * ((N0_fn K : ℝ) + 1) ≤ C1 * ((K : ℝ) + 1) ^ 5 := by dsimp only [C1]; linarith
    have hpow_le : (3 * ((N0_fn K : ℝ) + 1)) ^ ((1 : ℝ) / 3) ≤ (C1 ^ ((1 : ℝ) / 3)) * ((K : ℝ) + 1) ^ 2 := by
      calc _ ≤ (C1 * ((K : ℝ) + 1) ^ 5) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hpos.le hle_y (by norm_num)
        _ = C1 ^ ((1 : ℝ) / 3) * (((K : ℝ) + 1) ^ (5 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [Real.mul_rpow hC1_pos.le (by positivity)]; norm_cast
        _ = C1 ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((5 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (K : ℝ) + 1)]; norm_num
        _ ≤ C1 ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)) (by positivity)
        _ = C1 ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ 2 := by norm_cast
    have hC1_ge6 : 6 ≤ C1 := by have := ferroC_pos; dsimp only [C1]; linarith
    have hC1_rpow : 3 * C1 ^ ((1 : ℝ) / 3) ≤ C1 := by
      have h3 : (3 * C1 ^ ((1 : ℝ) / 3)) ^ 3 ≤ C1 ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (C1 ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hC1_pos.le]
        norm_num
        have hsq : 27 ≤ C1 ^ 2 := by nlinarith [hC1_ge6]
        nlinarith [hsq, hC1_pos]
      by_contra hlt; push Not at hlt
      exact absurd (pow_lt_pow_left₀ hlt (by linarith) (by norm_num) : C1 ^ 3 < (3 * C1 ^ ((1 : ℝ) / 3)) ^ 3) (not_lt.mpr h3)
    exact hcube.trans ((mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans
      (by nlinarith [hC1_rpow, sq_nonneg ((K : ℝ) + 1)]))
  exact div_le_div_of_nonneg_right hlog_ub (by positivity)

private lemma subTrace_hwSub_zero_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (E_B : Finset (B × B)) (t : ℝ) :
    subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B 0)
      (fun _ => graphHB_preserves_hwSub B E_B 0) t = 1 := by
  have hdim0 : Module.finrank ℝ (hwSub B 0) = 1 := by
    let η0 : B → Bool := fun _ => true
    have hmem0 : singleVec η0 ∈ hwSub B 0 := by
      refine ⟨fun η hη => ?_, ?_⟩
      · rw [singleVec_apply, ite_eq_right]
        intro heq; apply hη; rw [heq]; unfold downCount
        rw [Finset.card_eq_zero]; ext x; simp [η0]
      · ext η; change ∑ x : B, (if η x = true then singleVec η0 (Function.update η x false) else 0) = 0
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · rw [singleVec_apply, ite_eq_right fun h => by have := congr_fun h x; simp [η0] at this]
        · rfl
    have hspan : Submodule.span ℝ {(⟨singleVec η0, hmem0⟩ : hwSub B 0)} = ⊤ := by
      rw [eq_top_iff]; rintro ⟨v, hv1, _⟩ _
      rw [Submodule.mem_span_singleton]
      refine ⟨v.ofLp η0, Subtype.ext (by
        ext η; change v.ofLp η0 * singleVec η0 η = v.ofLp η
        rw [singleVec_apply]
        by_cases hη : η = η0
        · subst hη; simp
        · rw [ite_eq_right hη, mul_zero]; symm
          refine hv1 η fun h0 => hη (funext fun x => ?_)
          have hemp : (Finset.univ.filter fun y : B => η y = false) = ∅ := Finset.card_eq_zero.mp h0
          have hx : η x ≠ false := fun hf => by
            have : x ∈ Finset.univ.filter fun y : B => η y = false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          cases h : η x <;> simp_all [η0])⟩
    have hne0 : (⟨singleVec η0, hmem0⟩ : hwSub B 0) ≠ 0 := fun h => by
      have := congr_fun (congr_arg WithLp.ofLp (congr_arg Subtype.val h)) η0; simp [singleVec_apply] at this
    exact ((finrank_span_singleton hne0).symm.trans (by rw [hspan, finrank_top])).symm
  simp only [subTrace]
  have hev0 : ∀ i : Fin (Module.finrank ℝ (hwSub B 0)),
      (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)).eigenvalues rfl i = 0 := fun i => by
    let b0 := (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)).eigenvectorBasis rfl
    have hev := congr_arg WithLp.ofLp (congr_arg Subtype.val
      ((restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)).apply_eigenvectorBasis rfl i))
    have hq : dotProduct (b0 i).1.ofLp ((graphHB B E_B).mulVec (b0 i).1.ofLp) =
        (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)).eigenvalues rfl i := by
      change dotProduct (b0 i).1.ofLp (((restrictMat (graphHB B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)) (b0 i)).1.ofLp) = _
      rw [hev]; change dotProduct (b0 i).1.ofLp ((restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B 0) (fun _ => graphHB_preserves_hwSub B E_B 0)).eigenvalues rfl i • (b0 i).1.ofLp) = _
      rw [dotProduct_smul, smul_eq_mul,
          show dotProduct (b0 i).1.ofLp (b0 i).1.ofLp = inner ℝ (b0 i).1 (b0 i).1 by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp,
          real_inner_self_eq_norm_sq, show ‖(b0 i).1‖ = ‖b0 i‖ from rfl, b0.orthonormal.1 i, one_pow, mul_one]
    rw [← hq]; dsimp only [graphHB]; rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [edgeHB_quad_eq]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η _ => ?_)
    by_cases h0 : downCount B η = 0
    · have hconst : ∀ y : B, η y = true := fun y => by
        have hemp : (Finset.univ.filter fun z : B => η z = false) = ∅ := Finset.card_eq_zero.mp h0
        cases hy : η y
        · exfalso; exact Finset.notMem_empty y (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
        · rfl
      have hsw : η ∘ Equiv.swap e.1 e.2 = η := funext fun y => by
        simp only [Function.comp, Equiv.swap_apply_def]; split_ifs <;> simp [hconst]
      rw [hsw, sub_self, zero_pow (by norm_num)]
    · have hsw_ne : downCount B (η ∘ Equiv.swap e.1 e.2) ≠ 0 := fun hs => h0 (by
        have heq : (Finset.univ.filter fun z : B => η z = false).card =
            (Finset.univ.filter fun z : B => (η ∘ Equiv.swap e.1 e.2) z = false).card :=
          Finset.card_bij (fun z _ => Equiv.swap e.1 e.2 z)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.comp] using (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h => (Equiv.swap e.1 e.2).injective h)
            (fun z hz => ⟨Equiv.swap e.1 e.2 z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.comp] using (Finset.mem_filter.mp hz).2⟩, by simp⟩)
        exact heq.trans hs)
      rw [(b0 i).2.1 η h0, (b0 i).2.1 _ hsw_ne, sub_self, zero_pow (by norm_num)]
  simp_rw [hev0, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim0, nsmul_eq_mul, mul_one, Nat.cast_one]

private lemma sum_subTrace_hwSub_le_all_aux {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (E_B : Finset (B × B)) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ p ∈ Finset.range M,
      subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
        (fun _ => graphHB_preserves_hwSub B E_B p) t ≤
    subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwAllSub B)
      (fun _ => graphHB_preserves_hwAllSub B E_B) t := by
  let H := graphHB B E_B
  let hH := graphHB_isHermitian B E_B
  let bp : ∀ p : Fin M, OrthonormalBasis (Fin (Module.finrank ℝ (hwSub B p.val))) ℝ (hwSub B p.val) :=
    fun p => (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E_B p.val)).eigenvectorBasis rfl
  let evp : ∀ p : Fin M, Fin (Module.finrank ℝ (hwSub B p.val)) → ℝ :=
    fun p => (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E_B p.val)).eigenvalues rfl
  let ι := Σ p : Fin M, Fin (Module.finrank ℝ (hwSub B p.val))
  let e_fin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin (Fintype.card ι) → hwAllSub B := fun j =>
    let q := e_fin j; ⟨(bp q.1 q.2).1, (bp q.1 q.2).2.2⟩
  have horth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    change inner ℝ (bp (e_fin j₁).1 (e_fin j₁).2).1 (bp (e_fin j₂).1 (e_fin j₂).2).1 = _
    by_cases hp : (e_fin j₁).1 = (e_fin j₂).1
    · rcases eq_or_ne j₁ j₂ with rfl | hne
      · rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        have hn : ‖((bp (e_fin j₁).1) (e_fin j₁).2).1‖ = 1 := (bp (e_fin j₁).1).orthonormal.1 (e_fin j₁).2
        rw [hn, one_pow]
      · rw [ite_eq_right hne]
        cases h1 : e_fin j₁ with | mk p₁ k₁ =>
        cases h2 : e_fin j₂ with | mk p₂ k₂ =>
        simp only [h1, h2] at hp; subst hp
        have hk : k₁ ≠ k₂ := fun h => hne (e_fin.injective (by rw [h1, h2, h]))
        exact (bp p₁).orthonormal.2 hk
    · have hne : j₁ ≠ j₂ := fun h => hp (by rw [h])
      rw [ite_eq_right hne]
      have h1 := (bp (e_fin j₁).1 (e_fin j₁).2).2.1
      have h2 := (bp (e_fin j₂).1 (e_fin j₂).2).2.1
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      refine Finset.sum_eq_zero fun η _ => ?_
      by_cases hc : downCount B η = (e_fin j₁).1.val
      · have hne_c : downCount B η ≠ (e_fin j₂).1.val := fun h => hp (Fin.ext (hc.symm.trans h))
        rw [h2 η hne_c, zero_mul]
      · rw [h1 η hc, mul_zero]
  have hpeierls := sum_exp_quad_le_subTrace hH (hwAllSub B) (fun _ => graphHB_preserves_hwAllSub B E_B) u horth ht
  have hquad : ∀ j : Fin (Fintype.card ι),
      dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp) = evp (e_fin j).1 (e_fin j).2 := fun j => by
    let p := (e_fin j).1; let k := (e_fin j).2
    let vj := bp p k
    have hev := (restrictMat_isSymmetric hH (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B E_B p.val)).apply_eigenvectorBasis rfl k
    have hval : H.mulVec vj.1.ofLp = evp p k • vj.1.ofLp := congr_arg WithLp.ofLp (congr_arg Subtype.val hev)
    have hv1 : dotProduct vj.1.ofLp vj.1.ofLp = 1 := by
      have hn : ‖vj.1‖ = 1 := (bp p).orthonormal.1 k
      have hi : inner ℝ vj.1 vj.1 = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hi; simpa [star_trivial] using hi
    change dotProduct vj.1.ofLp (H.mulVec vj.1.ofLp) = evp p k
    rw [hval, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hlhs : ∑ p ∈ Finset.range M, subTrace H hH (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p) t =
      ∑ j : Fin (Fintype.card ι), Real.exp (-t * dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp)) := by
    simp_rw [hquad]
    rw [Fintype.sum_equiv e_fin _ (fun q : ι => Real.exp (-t * evp q.1 q.2)) (fun _ => rfl),
        Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    rfl
  exact hlhs.le.trans hpeierls

private lemma box_half_temp_bound {l K : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (hside_ge2 : ∀ i, 2 ≤ b_hi i - a i)
    {β : ℝ} (hβ_ge4 : 4 ≤ β) (hside_hi : ∀ i, ((b_hi i - a i : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β)
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hE_eq : E_B = (boxEdges l a b_hi).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩)) :
    ∑ p ∈ Finset.range ((boxSet l a b_hi).card / 2 + 1),
      subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _) (hwSub _ p)
        (fun _ => graphHB_preserves_hwSub _ _ p) (β / 2) ≤
      Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3) := by
  have hβ_pos : 0 < β := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt β := by
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
    nlinarith [hsq, Real.sqrt_nonneg β]
  have hBne : (boxSet l a b_hi).Nonempty := by
    have : NeZero (l + 3) := ⟨by have := hhi 0; have := hside_ge2 0; omega⟩
    exact ⟨fun i => ((a i : ℕ) : ZMod (l + 3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      have hv := ZMod.val_natCast_of_lt (by have := hhi i; have := hside_ge2 i; omega : a i < l + 3)
      rw [hv]; have := hside_ge2 i; exact ⟨le_rfl, by omega⟩⟩⟩
  let M_box : ℕ := ⌈((K : ℝ) + 1) * Real.sqrt β⌉₊
  have hMbox_ge2 : 2 ≤ M_box := by
    dsimp only [M_box]
    have h2 : (2 : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β := by nlinarith [Nat.cast_nonneg (α := ℝ) K, hsqrt_ge2]
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hMbox_side : ∀ i, b_hi i - a i ≤ M_box := fun i => by
    dsimp only [M_box]; exact_mod_cast (hside_hi i).trans (Nat.le_ceil _)
  refine (sum_subTrace_hwSub_le_all_aux _ E_B _ (by linarith)).trans ?_
  refine (boxF_le_uniform_bound hhi hMbox_ge2 hMbox_side hBne E_B hE_eq (by linarith : 1 ≤ β / 2)).trans (Real.exp_le_exp.mpr ?_)
  have hMb_le : (M_box : ℝ) ≤ ((K : ℝ) + 2) * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((K : ℝ) + 1) * Real.sqrt β)
    linarith [hsqrt_ge2]
  have hprod_le : (M_box : ℝ) ^ 3 * (β / 2) ^ (-(3 : ℝ) / 2) ≤ 3 * ((K : ℝ) + 2) ^ 3 := by
    have hpow : (M_box : ℝ) ^ 3 ≤ ((K : ℝ) + 2) ^ 3 * (Real.sqrt β) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMb_le 3
    have hsq3 : (Real.sqrt β) ^ 3 * (β / 2) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hβ_pos.le,
        Real.div_rpow hβ_pos.le (by norm_num : (0 : ℝ) ≤ 2),
        show ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num,
        show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
        Real.rpow_neg hβ_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hβ_pos ((3 : ℝ) / 2))]
    have h2_le3 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
    calc _ ≤ ((K : ℝ) + 2) ^ 3 * (Real.sqrt β) ^ 3 * (β / 2) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((K : ℝ) + 2) ^ 3 * ((2 : ℝ) ^ ((3 : ℝ) / 2)) := by rw [mul_assoc, hsq3]
      _ ≤ ((K : ℝ) + 2) ^ 3 * 3 := mul_le_mul_of_nonneg_left h2_le3 (by positivity)
      _ = 3 * ((K : ℝ) + 2) ^ 3 := by ring
  nlinarith [ferroC_pos, hprod_le]

private lemma tail_high_p_le_one {l K N0 : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3)
    {b β : ℝ} (hb : 0 ≤ b) (hβ_pos : 0 < β)
    (hside_hi : ∀ i, ((b_hi i - a i : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β)
    (hN0_ge : 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) ≤ (N0 : ℝ))
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hE_eq : E_B = (boxEdges l a b_hi).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩))
    (hsum_half : ∑ p ∈ Finset.range ((boxSet l a b_hi).card / 2 + 1),
      subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _) (hwSub _ p)
        (fun _ => graphHB_preserves_hwSub _ _ p) (β / 2) ≤
      Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3)) :
    ∑ p ∈ (Finset.range ((boxSet l a b_hi).card / 2 + 1)).filter (fun p => N0 < p),
      Real.exp (-b * (p : ℝ)) * subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _)
        (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) β ≤ 1 := by
  let B := boxSet l a b_hi
  have hpt : ∀ p ∈ (Finset.range (B.card / 2 + 1)).filter (fun p => N0 < p),
      Real.exp (-b * (p : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
        (fun _ => graphHB_preserves_hwSub B E_B p) β ≤
      Real.exp (-(3 * ferroC * ((K : ℝ) + 2) ^ 3)) *
        subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) := fun p hp => by
    have hp_le : 2 * p ≤ B.card := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have hp_gt : (N0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.le
    have hgap : 3 * ferroC * ((K : ℝ) + 2) ^ 3 ≤ (p : ℝ) / (24 * (((K : ℝ) + 1) * Real.sqrt β) ^ 2) * (β / 2) := by
      have h1 : 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3) ≤ (p : ℝ) := by
        have hsq : (0 : ℝ) ≤ 48 * ((K : ℝ) + 1) ^ 2 := by positivity
        nlinarith [hN0_ge, hp_gt, hsq]
      rw [mul_pow, Real.sq_sqrt hβ_pos.le,
        show (p : ℝ) / (24 * (((K : ℝ) + 1) ^ 2 * β)) * (β / 2) = (p : ℝ) / (48 * ((K : ℝ) + 1) ^ 2) by
          have hne1 : (K : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hβ_pos.ne', hne1]; ring,
        le_div_iff₀ (by positivity)]
      linarith
    have hsub_le : subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) β ≤
        Real.exp (-(3 * ferroC * ((K : ℝ) + 2) ^ 3)) *
          subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
            (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) := by
      simp only [subTrace, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      let hTs := restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)
      let bp := hTs.eigenvectorBasis rfl
      have hcas := open_box_casimir_lower hhi (by positivity : 0 < ((K : ℝ) + 1) * Real.sqrt β) hside_hi hp_le E_B hE_eq (bp k).2
      have hq : dotProduct (bp k).1.ofLp ((graphHB B E_B).mulVec (bp k).1.ofLp) = hTs.eigenvalues rfl k := by
        have hev := congr_arg WithLp.ofLp (congr_arg Subtype.val (hTs.apply_eigenvectorBasis rfl k))
        change dotProduct (bp k).1.ofLp (((restrictMat (graphHB B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)) (bp k)).1.ofLp) = _
        rw [hev]; change dotProduct (bp k).1.ofLp (hTs.eigenvalues rfl k • (bp k).1.ofLp) = _
        rw [dotProduct_smul, smul_eq_mul,
            show dotProduct (bp k).1.ofLp (bp k).1.ofLp = inner ℝ (bp k).1 (bp k).1 by
              rw [EuclideanSpace.inner_eq_star_dotProduct]; simp,
            real_inner_self_eq_norm_sq, show ‖(bp k).1‖ = ‖bp k‖ from rfl, bp.orthonormal.1 k, one_pow, mul_one]
      have hcas' : (p : ℝ) / (24 * (((K : ℝ) + 1) * Real.sqrt β) ^ 2) ≤ hTs.eigenvalues rfl k := by
        rw [show ‖(bp k).1‖ = ‖bp k‖ from rfl, bp.orthonormal.1 k, one_pow, mul_one] at hcas
        exact hcas.trans_eq hq
      have hmul := mul_le_mul_of_nonneg_right hcas' (by linarith : 0 ≤ β / 2)
      linarith [hgap, hmul]
    have heb : Real.exp (-b * (p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hb, Nat.cast_nonneg (α := ℝ) p])
    exact (mul_le_mul_of_nonneg_right heb (subTrace_nonneg _ _ _ _ _)).trans (by simpa using hsub_le)
  calc _ ≤ Real.exp (-(3 * ferroC * ((K : ℝ) + 2) ^ 3)) *
          ∑ p ∈ Finset.range (B.card / 2 + 1),
            subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
              (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) :=
        (Finset.sum_le_sum hpt).trans (by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => subTrace_nonneg _ _ _ _ _) (Real.exp_pos _).le)
    _ ≤ Real.exp (-(3 * ferroC * ((K : ℝ) + 2) ^ 3)) * Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_half (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma tail_high_en_le_one {l K N0 : ℕ} {a b_hi : Fin 3 → ℕ}
    {b β : ℝ} (hb : 0 ≤ b) (hβ_pos : 0 < β)
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hsum_half : ∑ p ∈ Finset.range ((boxSet l a b_hi).card / 2 + 1),
      subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _) (hwSub _ p)
        (fun _ => graphHB_preserves_hwSub _ _ p) (β / 2) ≤
      Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3)) :
    let B := boxSet l a b_hi
    let Λ := 6 * ferroC * ((K : ℝ) + 2) ^ 3
    ∑ p ∈ (Finset.range (B.card / 2 + 1)).filter (fun p => 1 ≤ p ∧ p ≤ N0),
      Real.exp (-b * (p : ℝ)) *
        ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k =>
          Λ / β < (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k),
          Real.exp (-β * (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k) ≤ 1 := by
  intro B Λ
  have hpt : ∀ p ∈ (Finset.range (B.card / 2 + 1)).filter (fun p => 1 ≤ p ∧ p ≤ N0),
      Real.exp (-b * (p : ℝ)) *
        ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k =>
          Λ / β < (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k),
          Real.exp (-β * (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k) ≤
      Real.exp (-(Λ / 2)) *
        subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) := fun p _ => by
    have heb : Real.exp (-b * (p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hb, Nat.cast_nonneg (α := ℝ) p])
    refine (mul_le_mul_of_nonneg_right heb (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).trans ?_
    rw [one_mul]; simp only [subTrace, Finset.mul_sum]
    calc _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k =>
            Λ / β < (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k),
            Real.exp (-(Λ / 2)) * Real.exp (-(β / 2) *
              (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k) :=
          Finset.sum_le_sum fun k hk => by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hgt := (Finset.mem_filter.mp hk).2
            have : Λ < β * (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k :=
              (div_lt_iff₀ hβ_pos).mp hgt |> fun h => by linarith
            linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  calc _ ≤ Real.exp (-(Λ / 2)) *
          ∑ p ∈ Finset.range (B.card / 2 + 1),
            subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
              (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) :=
        (Finset.sum_le_sum hpt).trans (by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => subTrace_nonneg _ _ _ _ _) (Real.exp_pos _).le)
    _ ≤ Real.exp (-(Λ / 2)) * Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_half (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; dsimp only [Λ]; ring_nf; exact Real.exp_zero

private lemma low_p_eta_bound {N0 s p : ℕ} {δ : ℝ}
    (hp1 : 1 ≤ p) (hpN : p ≤ N0) (hs_ge4 : 4 ≤ s) (hδ0 : 0 < δ)
    (hMs1 : 20 * N0 * N0 ≤ s)
    (hMs5 : (4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / δ ≤ (s : ℝ)) :
    (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2)) +
      3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) ≤ 1 + δ := by
  have hs_pos : 0 < s := by omega
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hpr : (p : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hpN
  have h3p : 3 * (p : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (2 * (s : ℝ)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_r_pos) (by positivity)]
    have h6N : 6 * N0 ≤ 20 * N0 * N0 := by
      have : 1 ≤ N0 := hp1.trans hpN
      calc 6 * N0 ≤ 20 * N0 := Nat.mul_le_mul_right N0 (by omega)
        _ = 20 * N0 * 1 := by ring
        _ ≤ 20 * N0 * N0 := Nat.mul_le_mul_left _ this
    have : 6 * (p : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 6 * p ≤ s)
    have hmul := mul_le_mul_of_nonneg_right this hs_r_pos.le
    linarith [hmul]
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
  have hmain : (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2)) ≤ 1 + 4 / (s : ℝ) := by
    have hd : 1 - 1 / (2 * (s : ℝ)) ≤ 1 - 3 * (p : ℝ) / (s : ℝ) ^ 2 := by linarith
    have hpos_d : 0 < 1 - 1 / (2 * (s : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hinv : 1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2) ≤ 1 / (1 - 1 / (2 * (s : ℝ))) :=
      one_div_le_one_div_of_le hpos_d hd
    have hinv2 : 1 / (1 - 1 / (2 * (s : ℝ))) ≤ 1 + 1 / (s : ℝ) := by
      rw [div_le_iff₀ hpos_d]
      have : (1 + 1 / (s : ℝ)) * (1 - 1 / (2 * (s : ℝ))) = 1 + 1 / (2 * (s : ℝ)) - 1 / (2 * (s : ℝ) ^ 2) := by
        field_simp [hs_r_pos.ne']; ring
      rw [this]
      have : 1 / (2 * (s : ℝ) ^ 2) ≤ 1 / (2 * (s : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hsq : (1 + 1 / (s : ℝ)) * (1 + 1 / (s : ℝ)) ≤ 1 + 4 / (s : ℝ) := by
      have : (1 + 1 / (s : ℝ)) * (1 + 1 / (s : ℝ)) = 1 + 2 / (s : ℝ) + 1 / (s : ℝ) ^ 2 := by
        field_simp [hs_r_pos.ne']; ring
      rw [this]
      have h1 : 1 / (s : ℝ) ^ 2 ≤ 2 / (s : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs_r_pos) hs_r_pos]
        have := mul_le_mul_of_nonneg_right hs_ge2 hs_r_pos.le
        linarith [this]
      rw [show (4 : ℝ) / (s : ℝ) = 2 / (s : ℝ) + 2 / (s : ℝ) by ring]
      linarith [h1]
    exact (mul_le_mul_of_nonneg_left (hinv.trans hinv2) (by positivity)).trans hsq
  have hrem : 3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) ≤
      3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2) / (s : ℝ) := by
    rw [show 3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) =
      (3 * (p : ℝ) * (64 * (p : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) / (s : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpr (by norm_num))
        (mul_le_mul_of_nonneg_left hpr (by norm_num)) (by positivity) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hpr (by norm_num))
          (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity))
        (by positivity) (by positivity)) hs_r_pos.le
  have hs5 := (div_le_iff₀ hδ0).mp hMs5
  have hsum_s : (4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / (s : ℝ) ≤ δ := by
    rw [div_le_iff₀ hs_r_pos]; linarith
  have hsplit : (4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / (s : ℝ) =
      4 / (s : ℝ) + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2) / (s : ℝ) := by ring
  linarith [hmain, hrem, hsum_s, hsplit]

private lemma low_p_param_bounds {N0 A s p : ℕ} {δ Λ β u : ℝ}
    (hN0_ge1 : 1 ≤ N0) (hA_ge1 : 1 ≤ A) (hp1 : 1 ≤ p) (hpN : p ≤ N0)
    (hs_ge4 : 4 ≤ s) (hδ0 : 0 < δ) (hΛ_pos : 0 < Λ) (hu_ge4 : 4 ≤ u)
    (hβ_eq : β = u ^ 8) (hs_le_u : (s : ℝ) ≤ u)
    (hA_cubed : 4 * (16 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3)) * (N0 : ℝ) / δ ≤ (A : ℝ) ^ 3)
    (hMs1 : 20 * N0 * N0 ≤ s)
    (hMs4 : 24 * (N0 : ℝ) / δ ≤ (s : ℝ))
    (hMs5 : (4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / δ ≤ (s : ℝ))
    (hu_en : (8 * (96 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3) * ((A : ℝ) ^ N0) ^ 2 * Λ) +
      8 * (12 * (N0 : ℝ) * Λ) + 4 * (3200 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * Λ)) / δ ≤ u) :
    let r : ℕ → ℕ := fun m => s * s * A ^ m
    (16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) +
      6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)) ≤ δ / 2) ∧
    ((48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
      6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) * (2 * Λ / β) ≤ δ / 2) ∧
    ((1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2)) +
      3 * (p : ℝ) * ((64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)) ≤ 1 + δ) := by
  intro r
  have hs_pos : 0 < s := by omega
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hu_pos : 0 < u := by linarith
  have hpr : (p : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hpN
  let C_bad : ℝ := 16 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3)
  let C_en_bad : ℝ := 96 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3) * ((A : ℝ) ^ N0) ^ 2 * Λ
  let C_en_bdy : ℝ := 12 * (N0 : ℝ) * Λ
  let C_en_var : ℝ := 3200 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * Λ
  have hα_rat : 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) +
      6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)) ≤ δ / 2 := by
    have hratio : ∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3 ≤ (N0 : ℝ) / (A : ℝ) ^ 3 := by
      have hterm : ∀ ks : Fin p, (r ks.val : ℝ) / (r (ks.val + 1) : ℝ) = 1 / (A : ℝ) := fun ks => by
        dsimp only [r]; push_cast; rw [pow_succ]
        have hne_s : (s : ℝ) ≠ 0 := hs_r_pos.ne'
        have hne_A : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
        field_simp [hne_s, hne_A, pow_ne_zero ks.val hne_A]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div_pow]
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hpr (by positivity)
    have h1 : 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (∑ ks : Fin p, ((r ks.val : ℝ) / (r (ks.val + 1) : ℝ)) ^ 3) ≤ δ / 4 := by
      have hc : 16 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) ≤ C_bad :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hpr 2)
          (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)) (by norm_num)
      have := (div_le_iff₀ hδ0).mp hA_cubed
      calc _ ≤ C_bad * ((N0 : ℝ) / (A : ℝ) ^ 3) :=
            mul_le_mul hc hratio (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (C_bad * (N0 : ℝ)) / (A : ℝ) ^ 3 := by ring
        _ ≤ δ / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 6 * (p : ℝ) * ((s : ℝ) / (r 0 : ℝ)) ≤ δ / 4 := by
      dsimp only [r]; rw [pow_zero, mul_one]; push_cast
      have : (s : ℝ) / ((s : ℝ) * (s : ℝ)) = 1 / (s : ℝ) := by field_simp [hs_r_pos.ne']
      rw [this, mul_one_div, div_le_div_iff₀ hs_r_pos (by norm_num)]
      have := (div_le_iff₀ hδ0).mp hMs4
      nlinarith [this, hpr, hδ0]
    linarith
  have hα_en : (48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 +
      6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) + 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2) * (2 * Λ / β) ≤ δ / 2 := by
    have hAp : (A : ℝ) ^ p ≤ (A : ℝ) ^ N0 := pow_le_pow_right₀ (by exact_mod_cast hA_ge1) hpN
    have hu4_ge : u ≤ u ^ 4 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 1 ≤ 4)
    have hu5_ge : u ≤ u ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 1 ≤ 5)
    have hu6_ge : u ≤ u ^ 6 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 1 ≤ 6)
    have ht1 : 48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) * (r p : ℝ) ^ 2 * (2 * Λ / β) ≤ C_en_bad / u := by
      have hrb : (r p : ℝ) ^ 2 ≤ u ^ 4 * ((A : ℝ) ^ N0) ^ 2 := by
        dsimp only [r]; push_cast
        have hs2 : (s : ℝ) * (s : ℝ) ≤ u ^ 2 := by nlinarith [hs_le_u, hs_r_pos]
        have h1 : (s : ℝ) * (s : ℝ) * (A : ℝ) ^ p ≤ u ^ 2 * (A : ℝ) ^ N0 :=
          mul_le_mul hs2 hAp (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
      have hpb : 48 * ((p : ℝ) ^ 2 * (5 * (p : ℝ)) ^ 3) ≤ 48 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hpr 2)
          (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)) (by norm_num)
      calc _ ≤ 48 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3) * (u ^ 4 * ((A : ℝ) ^ N0) ^ 2) * (2 * Λ / u ^ 8) := by
              rw [hβ_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul hpb hrb (by positivity) (by positivity)) (by positivity)
        _ = C_en_bad / u ^ 4 := by dsimp only [C_en_bad]; field_simp [hu_pos.ne']; ring
        _ ≤ C_en_bad / u := div_le_div_of_nonneg_left (by positivity) hu_pos hu4_ge
    have ht2 : 6 * (p : ℝ) * ((s : ℝ) * (r 0 : ℝ)) * (2 * Λ / β) ≤ C_en_bdy / u := by
      dsimp only [r]; rw [pow_zero, mul_one]; push_cast
      have hs3 : (s : ℝ) * ((s : ℝ) * (s : ℝ)) ≤ u ^ 3 := by
        have := pow_le_pow_left₀ hs_r_pos.le hs_le_u 3; linarith
      calc _ ≤ 6 * (N0 : ℝ) * u ^ 3 * (2 * Λ / u ^ 8) := by
              rw [hβ_eq]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hpr (by norm_num)) hs3 (by positivity) (by positivity)) (by positivity)
        _ = C_en_bdy / u ^ 5 := by dsimp only [C_en_bdy]; field_simp [hu_pos.ne']; ring
        _ ≤ C_en_bdy / u := div_le_div_of_nonneg_left (by positivity) hu_pos hu5_ge
    have ht3 : 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * (2 * Λ / β) ≤ C_en_var / u := by
      have hs2 : (s : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs_r_pos.le hs_le_u 2
      calc _ ≤ 1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * u ^ 2 * (2 * Λ / u ^ 8) := by
              rw [hβ_eq]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpr (by norm_num))
                  (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity))
                  hs2 (by positivity) (by positivity)) (by positivity)
        _ = C_en_var / u ^ 6 := by dsimp only [C_en_var]; field_simp [hu_pos.ne']; ring
        _ ≤ C_en_var / u := div_le_div_of_nonneg_left (by positivity) hu_pos hu6_ge
    have htot_u : (C_en_bad + C_en_bdy + C_en_var) / u ≤ δ / 2 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]
      have := (div_le_iff₀ hδ0).mp hu_en
      nlinarith [this, hδ0, show 0 ≤ C_en_bad by positivity, show 0 ≤ C_en_bdy by positivity, show 0 ≤ C_en_var by positivity]
    have hsum_add : C_en_bad / u + C_en_bdy / u + C_en_var / u = (C_en_bad + C_en_bdy + C_en_var) / u := by ring
    rw [add_mul, add_mul]; linarith [ht1, ht2, ht3, hsum_add, htot_u]
  exact ⟨hα_rat, hα_en, low_p_eta_bound hp1 hpN hs_ge4 hδ0 hMs1 hMs5⟩

private lemma box_combine_sectors {l N0 : ℕ} {a b_hi G : Fin 3 → ℕ}
    {b β β_eff Λ : ℝ} (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hterm_0 : Real.exp (-b * (0 : ℝ)) *
      subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _) (hwSub _ 0)
        (fun _ => graphHB_preserves_hwSub _ _ 0) β = 1)
    (htail_p : ∑ p ∈ (Finset.range ((boxSet l a b_hi).card / 2 + 1)).filter (fun p => N0 < p),
      Real.exp (-b * (p : ℝ)) * subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _)
        (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) β ≤ 1)
    (htail_en : ∑ p ∈ (Finset.range ((boxSet l a b_hi).card / 2 + 1)).filter (fun p => 1 ≤ p ∧ p ≤ N0),
      Real.exp (-b * (p : ℝ)) *
        ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub (boxSet l a b_hi) p)))).filter (fun k =>
          Λ / β < (restrictMat_isSymmetric (graphHB_isHermitian (boxSet l a b_hi) E_B)
            (hwSub (boxSet l a b_hi) p) (fun _ => graphHB_preserves_hwSub _ _ p)).eigenvalues rfl k),
          Real.exp (-β * (restrictMat_isSymmetric (graphHB_isHermitian (boxSet l a b_hi) E_B)
            (hwSub (boxSet l a b_hi) p) (fun _ => graphHB_preserves_hwSub _ _ p)).eigenvalues rfl k) ≤ 1)
    (hlow_p : ∀ p : ℕ, 1 ≤ p → p ≤ N0 →
      ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub (boxSet l a b_hi) p)))).filter (fun k =>
        (restrictMat_isSymmetric (graphHB_isHermitian (boxSet l a b_hi) E_B)
          (hwSub (boxSet l a b_hi) p) (fun _ => graphHB_preserves_hwSub _ _ p)).eigenvalues rfl k ≤ Λ / β),
        Real.exp (-β * (restrictMat_isSymmetric (graphHB_isHermitian (boxSet l a b_hi) E_B)
          (hwSub (boxSet l a b_hi) p) (fun _ => graphHB_preserves_hwSub _ _ p)).eigenvalues rfl k) ≤
      ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum)) :
    ∑ p ∈ Finset.range ((boxSet l a b_hi).card / 2 + 1),
      Real.exp (-b * (p : ℝ)) * subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _)
        (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) β ≤
      3 * ∑ p ∈ Finset.range (N0 + 1),
        Real.exp (-b * (p : ℝ)) * ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)),
          Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) := by
  let B := boxSet l a b_hi
  have hsym_0 : Real.exp (-b * (0 : ℝ)) *
      ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) 0)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) = 1 := by
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hc : (Finset.univ : Finset (Sym (GridPt G) 0)).card = 1 := by
      rw [Finset.card_univ]; exact Fintype.card_unique
    have h0 : ∀ m : Sym (GridPt G) 0, (m.1.map (neumEig3D G)).sum = 0 := fun m => by
      have hm0 : m.1 = 0 := Multiset.card_eq_zero.mp m.2
      change (m.1.map (neumEig3D G)).sum = 0; rw [hm0]; simp
    simp_rw [h0, mul_zero, Real.exp_zero, Finset.sum_const, hc, nsmul_eq_mul, mul_one, Nat.cast_one]
  let S_mid := (Finset.range (B.card / 2 + 1)).filter (fun p => 1 ≤ p ∧ p ≤ N0)
  let S_hi := (Finset.range (B.card / 2 + 1)).filter (fun p => N0 < p)
  have hsplit : ∑ p ∈ Finset.range (B.card / 2 + 1),
        Real.exp (-b * (p : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) β =
      Real.exp (-b * (0 : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B 0)
          (fun _ => graphHB_preserves_hwSub B E_B 0) β +
      ∑ p ∈ S_mid, Real.exp (-b * (p : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) β +
      ∑ p ∈ S_hi, Real.exp (-b * (p : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) β := by
    have h1 : Finset.range (B.card / 2 + 1) = insert 0 (S_mid ∪ S_hi) := by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, S_mid, S_hi]; omega
    have hdj : Disjoint S_mid S_hi := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
    have hnot0 : 0 ∉ S_mid ∪ S_hi := by simp only [Finset.mem_union, Finset.mem_filter, S_mid, S_hi]; omega
    conv_lhs => rw [h1, Finset.sum_insert hnot0, Finset.sum_union hdj]
    ring
  have hmid_le : ∑ p ∈ S_mid, Real.exp (-b * (p : ℝ)) * subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
        (fun _ => graphHB_preserves_hwSub B E_B p) β ≤
      (∑ p ∈ Finset.range (N0 + 1), Real.exp (-b * (p : ℝ)) *
        ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum)) - 1 + 1 := by
    have hsp : ∀ p ∈ S_mid,
        subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
          (fun _ => graphHB_preserves_hwSub B E_B p) β =
        (∑ k ∈ (Finset.univ : Finset _).filter (fun k =>
          (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k ≤ Λ / β),
          Real.exp (-β * _)) +
        (∑ k ∈ (Finset.univ : Finset _).filter (fun k =>
          Λ / β < (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k),
          Real.exp (-β * _)) := fun p _ => by
      simp only [subTrace]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k =>
        (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k ≤ Λ / β)]
      congr 2; ext k; simp [not_le]
    calc _ = (∑ p ∈ S_mid, Real.exp (-b * (p : ℝ)) * ∑ k ∈ Finset.univ.filter _, Real.exp (-β * _)) +
            (∑ p ∈ S_mid, Real.exp (-b * (p : ℝ)) * ∑ k ∈ Finset.univ.filter _, Real.exp (-β * _)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by rw [hsp p hp, mul_add]
      _ ≤ (∑ p ∈ S_mid, Real.exp (-b * (p : ℝ)) *
            ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum)) + 1 := add_le_add (Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_left (hlow_p p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2) (Real.exp_pos _).le) htail_en
      _ ≤ (∑ p ∈ (Finset.range (N0 + 1)).erase 0, Real.exp (-b * (p : ℝ)) *
            ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum)) + 1 := add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_erase.mpr ⟨by have := (Finset.mem_filter.mp hp).2.1; omega,
              Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2.2; omega)⟩)
            (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))) le_rfl
      _ = (∑ p ∈ Finset.range (N0 + 1), Real.exp (-b * (p : ℝ)) *
            ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum)) - 1 + 1 := by
          have her := Finset.add_sum_erase (Finset.range (N0 + 1)) (fun p => Real.exp (-b * (p : ℝ)) *
            ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum))
            (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ N0))
          have hsym_0' : Real.exp (-b * ((0 : ℕ) : ℝ)) *
              ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) 0)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) = 1 := by
            simpa using hsym_0
          linarith [her, hsym_0']
  have hge1 : 1 ≤ ∑ p ∈ Finset.range (N0 + 1), Real.exp (-b * (p : ℝ)) *
      ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) := by
    rw [← hsym_0]
    have h0_mem : 0 ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N0)
    have hpt0 : ∀ p ∈ Finset.range (N0 + 1), 0 ≤ Real.exp (-b * (p : ℝ)) *
        ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) :=
      fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    exact (by simpa using Finset.single_le_sum hpt0 h0_mem)
  linarith [hsplit, hterm_0, hmid_le, htail_p, hge1]

private lemma neumann_final_step {K N0 : ℕ} {G : Fin 3 → ℕ}
    (hG_pos : ∀ i, 0 < G i) (hKr : (3 : ℝ) ≤ (K : ℝ))
    {b ε β β_eff δ u B_n : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (hβ_pos : 0 < β) (hβeff_pos : 0 < β_eff) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hu_pos : 0 < u) {s : ℕ} (hs_r_pos : (0 : ℝ) < (s : ℝ)) (hs_le_u : (s : ℝ) ≤ u)
    (hβ_eq : β = u ^ 8) (hβeff_def : β_eff = ((1 - δ) / (1 + δ)) * (β / (s : ℝ) ^ 2))
    (hmax_u6 : max B_n 4 ≤ u ^ 6 / 3)
    (hG_ub : ∀ i, (G i : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β / (s : ℝ))
    (hδ_K : ((K : ℝ) + 1) * Real.sqrt ((1 + δ) / (1 - δ)) ≤ (K : ℝ) + 3 / 2)
    (hneum_K : ∀ t : ℝ, B_n ≤ t → ∀ M : ℕ,
      ((K + 2 : ℕ) : ℝ) * Real.sqrt t - 2 ≤ (M : ℝ) → (M : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * Real.sqrt t + 2 →
      ∑ q ∈ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val),
        -Real.log (1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤
        ((K + 2 : ℕ) : ℝ) ^ 3 * (pressP b + ε / 8))
    (hK_cube_bd : 16 * (pressP b + 1) / ε ≤ (K : ℝ))
    (hK_lb_bd : 2 * (Real.log (3 / (1 - Real.exp (-b))) + 1) / ε ≤ (K : ℝ))
    (hK_l0_bd : Real.log (3 * ((N0 : ℝ) + 1)) / ((K : ℝ) + 1) ^ 3 ≤ ε / 2) :
    3 * ∑ p ∈ Finset.range (N0 + 1),
      Real.exp (-b * (p : ℝ)) * ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)),
        Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) ≤
    Real.exp (((K : ℝ) + 1) ^ 3 * (pressP b + ε)) := by
  have hP_pos : 0 < pressP b := pressP_pos hb
  have hβeff_ge : max B_n 4 ≤ β_eff := by
    have hratio_ge : (1 / 3 : ℝ) ≤ (1 - δ) / (1 + δ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [hδ_half]
    have hβs2 : u ^ 6 ≤ β / (s : ℝ) ^ 2 := by
      rw [hβ_eq, le_div_iff₀ (sq_pos_of_pos hs_r_pos)]
      have h1 : (s : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs_r_pos.le hs_le_u 2
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu_pos.le 6)
      linarith [h2, show u ^ 6 * u ^ 2 = u ^ 8 by ring]
    calc max B_n 4 ≤ (1 / 3 : ℝ) * u ^ 6 := by linarith
      _ ≤ ((1 - δ) / (1 + δ)) * (β / (s : ℝ) ^ 2) := mul_le_mul hratio_ge hβs2 (by positivity) (by positivity)
      _ = β_eff := hβeff_def.symm
  have hBn_eff : B_n ≤ β_eff := (le_max_left _ _).trans hβeff_ge
  have hsqeff_ge2 : 2 ≤ Real.sqrt β_eff := by
    have h4 : (4 : ℝ) ≤ β_eff := (le_max_right _ _).trans hβeff_ge
    have hsq := Real.mul_self_sqrt hβeff_pos.le
    nlinarith [hsq, Real.sqrt_nonneg β_eff]
  let M : ℕ := ⌊((K : ℝ) + 2) * Real.sqrt β_eff⌋₊
  have hM_lo : ((K + 2 : ℕ) : ℝ) * Real.sqrt β_eff - 2 ≤ (M : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one (((K : ℝ) + 2) * Real.sqrt β_eff)]
  have hM_hi : (M : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * Real.sqrt β_eff + 2 := by
    push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ ((K : ℝ) + 2) * Real.sqrt β_eff)]
  have hG_le_M : ∀ i, G i ≤ M := fun i => by
    have h1 := hG_ub i
    have h2 : Real.sqrt β / (s : ℝ) = Real.sqrt ((1 + δ) / (1 - δ)) * Real.sqrt β_eff := by
      have hdiv_nn : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) (by linarith)
      rw [← Real.sqrt_mul hdiv_nn, ← Real.sqrt_sq hs_r_pos.le, ← Real.sqrt_div hβ_pos.le]
      congr 1; rw [hβeff_def]
      have h1d : 1 - δ ≠ 0 := by linarith
      have h2d : 1 + δ ≠ 0 := by linarith
      field_simp [h1d, h2d, hs_r_pos.ne']
    have h3 : (G i : ℝ) ≤ ((K : ℝ) + 2) * Real.sqrt β_eff - 1 := by
      have h4 : ((K : ℝ) + 1) * Real.sqrt β / (s : ℝ) =
          (((K : ℝ) + 1) * Real.sqrt ((1 + δ) / (1 - δ))) * Real.sqrt β_eff := by rw [mul_div_assoc, h2]; ring
      nlinarith [h1, h4, hδ_K, hsqeff_ge2, Real.sqrt_nonneg β_eff]
    have h5 : (G i : ℝ) ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (((K : ℝ) + 2) * Real.sqrt β_eff)]
    exact_mod_cast h5
  have hneum_bd := hneum_K β_eff hBn_eff M hM_lo hM_hi
  have hcube_bd : ((K + 2 : ℕ) : ℝ) ^ 3 * (pressP b + ε / 8) ≤ ((K : ℝ) + 1) ^ 3 * (pressP b + ε / 2) := by
    have h2 : 16 * (pressP b + 1) ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hK_cube_bd
    push_cast
    have h3 : ((K : ℝ) + 2) ^ 3 ≤ ((K : ℝ) + 1) ^ 3 + 4 * ((K : ℝ) + 1) ^ 2 := by
      have hdiff : ((K : ℝ) + 1) ^ 3 + 4 * ((K : ℝ) + 1) ^ 2 - ((K : ℝ) + 2) ^ 3 = (K : ℝ) ^ 2 - (K : ℝ) - 3 := by ring
      have hnn : 0 ≤ (K : ℝ) ^ 2 - (K : ℝ) - 3 := by
        have := mul_le_mul_of_nonneg_left hKr (by linarith : 0 ≤ (K : ℝ) - 1)
        linarith
      linarith
    have h4a : 4 * (pressP b + ε / 8) ≤ ((K : ℝ) + 1) * (3 * ε / 8) := by
      have hp_le : 4 * pressP b ≤ (K : ℝ) * ε / 4 := by linarith [h2]
      have h1 : (K : ℝ) * ε / 4 + ε / 2 ≤ ((K : ℝ) + 1) * (3 * ε / 8) := by
        have := mul_le_mul_of_nonneg_right hKr hε.le; linarith
      linarith
    have h4 : 4 * ((K : ℝ) + 1) ^ 2 * (pressP b + ε / 8) ≤ ((K : ℝ) + 1) ^ 3 * (3 * ε / 8) :=
      calc 4 * ((K : ℝ) + 1) ^ 2 * (pressP b + ε / 8)
          = ((K : ℝ) + 1) ^ 2 * (4 * (pressP b + ε / 8)) := by ring
        _ ≤ ((K : ℝ) + 1) ^ 2 * (((K : ℝ) + 1) * (3 * ε / 8)) := mul_le_mul_of_nonneg_left h4a (sq_nonneg _)
        _ = ((K : ℝ) + 1) ^ 3 * (3 * ε / 8) := by ring
    have h5 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ pressP b + ε / 8)
    linarith [h4, h5]
  have hlog_sub := sym_boltzmann_sum_le hG_pos N0 hb hβeff_pos
  by_cases hb0 : 0 < b
  · have hpref_pos : 0 < 3 / (1 - Real.exp (-b)) :=
      div_pos (by norm_num) (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)])
    have hlog_b : Real.log (3 / (1 - Real.exp (-b))) ≤ ((K : ℝ) + 1) ^ 3 * (ε / 2) := by
      have h2 := (div_le_iff₀ hε).mp hK_lb_bd
      have h3 : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by
        have : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 3 := by
          simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (K : ℝ) + 1) (by norm_num : 1 ≤ 3)
        linarith
      calc Real.log (3 / (1 - Real.exp (-b)))
          ≤ (K : ℝ) * (ε / 2) := by linarith [h2]
        _ ≤ ((K : ℝ) + 1) ^ 3 * (ε / 2) := mul_le_mul_of_nonneg_right h3 (by linarith)
    have hsplit_0 : ∑ q : GridPt G, -Real.log (1 - Real.exp (-b - β_eff * neumEig3D G q)) =
        -Real.log (1 - Real.exp (-b)) +
        ∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
          -Real.log (1 - Real.exp (-b - β_eff * neumEig3D G q)) := by
      let q0 : GridPt G := fun i => ⟨0, hG_pos i⟩
      have hq0_eig : neumEig3D G q0 = 0 := by simp [neumEig3D, q0]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q0), hq0_eig, mul_zero, sub_zero]
      congr 1; congr 1; ext q; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      constructor
      · intro hne; by_contra hall; push Not at hall
        exact hne (funext fun i => Fin.ext (by change (q i).val = 0; have := hall i; omega))
      · rintro ⟨i, hi⟩ heq
        have hv : (q i).val = 0 := congr_arg Fin.val (congr_fun heq i)
        omega
    calc 3 * ∑ p ∈ Finset.range (N0 + 1), _
        ≤ 3 * Real.exp (∑ q : GridPt G, -Real.log (1 - Real.exp (-b - β_eff * neumEig3D G q))) :=
          mul_le_mul_of_nonneg_left (hlog_sub.1 hb0) (by norm_num)
      _ = (3 / (1 - Real.exp (-b))) *
            Real.exp (∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
              -Real.log (1 - Real.exp (-b - β_eff * neumEig3D G q))) := by
          rw [hsplit_0, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)])]
          ring
      _ = Real.exp (Real.log (3 / (1 - Real.exp (-b))) +
            ∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
              -Real.log (1 - Real.exp (-b - β_eff * neumEig3D G q))) := by
          rw [Real.exp_add, Real.exp_log hpref_pos]
      _ ≤ Real.exp (((K : ℝ) + 1) ^ 3 * (pressP b + ε)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmono := neumann_log_sum_mono_box hG_pos hG_le_M hb hβeff_pos
          linarith [hlog_b, hmono, hneum_bd, hcube_bd]
  · have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
    subst hb_eq
    have hlog_0 : Real.log (3 * ((N0 : ℝ) + 1)) ≤ ((K : ℝ) + 1) ^ 3 * (ε / 2) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1) ^ 3)).mp hK_l0_bd
      linarith
    have hmono := neumann_log_sum_mono_box hG_pos hG_le_M (le_refl 0) hβeff_pos
    simp only [neg_zero, zero_sub, zero_mul, Real.exp_zero, one_mul] at hmono hneum_bd ⊢
    calc 3 * ∑ p ∈ Finset.range (N0 + 1), _
        ≤ (3 * ((N0 : ℝ) + 1)) * Real.exp (∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
            -Real.log (1 - Real.exp (-β_eff * neumEig3D G q))) := by
          have := mul_le_mul_of_nonneg_left hlog_sub.2 (by norm_num : (0 : ℝ) ≤ 3)
          linarith
      _ = Real.exp (Real.log (3 * ((N0 : ℝ) + 1)) +
            ∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
              -Real.log (1 - Real.exp (-β_eff * neumEig3D G q))) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ Real.exp (((K : ℝ) + 1) ^ 3 * (pressP 0 + ε)) := by
          simp_rw [neg_mul] at hmono hneum_bd ⊢
          exact Real.exp_le_exp.mpr (by linarith [hlog_0, hmono, hneum_bd, hcube_bd])

/-- Single-box upper bound on the tilted highest-weight partition function over any box with
side lengths in `[√β, (K + 1) * √β]`, valid uniformly for all `b ≥ 0`! -/
theorem single_box_upper_bound {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 1 ≤ B0 ∧
        ∀ (l : ℕ) (a b_hi : Fin 3 → ℕ) (hhi : ∀ i, b_hi i ≤ l + 3),
          (∀ i, 2 ≤ b_hi i - a i) →
          ∀ β : ℝ, B0 ≤ β →
          (∀ i, Real.sqrt β ≤ ((b_hi i - a i : ℕ) : ℝ)) →
          (∀ i, ((b_hi i - a i : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β) →
          ∀ (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi)),
            E_B = (boxEdges l a b_hi).attach.image (fun ⟨e, he⟩ =>
              (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩)) →
            ∑ p ∈ Finset.range ((boxSet l a b_hi).card / 2 + 1),
              Real.exp (-b * (p : ℝ)) *
                subTrace (graphHB (boxSet l a b_hi) E_B) (graphHB_isHermitian _ _)
                  (hwSub _ p) (fun _ => graphHB_preserves_hwSub _ _ p) β ≤
              Real.exp (((K : ℝ) + 1) ^ 3 * (pressP b + ε)) := by
  have hP_pos : 0 < pressP b := pressP_pos hb
  obtain ⟨K_n, hKn_ge, hneum⟩ := neumann_log_sum_ub hb (show 0 < ε / 8 by linarith)
  let N0_fn (K : ℕ) : ℕ := ⌈48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1)⌉₊
  have hlog_lim_0 : Filter.Tendsto (fun K : ℕ => Real.log (3 * ((N0_fn K : ℝ) + 1)) / ((K : ℝ) + 1) ^ 3)
      Filter.atTop (nhds 0) := log_N0_tendsto_zero
  have hK_ev0 := hlog_lim_0.eventually (ge_mem_nhds (show 0 < ε / 2 by linarith))
  rw [Filter.eventually_atTop] at hK_ev0
  rcases hK_ev0 with ⟨K_l0, hKl0⟩
  obtain ⟨K_lb, hKlb_gt⟩ := exists_nat_gt (max (2 * (Real.log (3 / (1 - Real.exp (-b))) + 1) / ε) 2)
  obtain ⟨K_cube, hKcube_gt⟩ := exists_nat_gt (16 * (pressP b + 1) / ε)
  refine ⟨max K_n (max K_l0 (max K_lb (max K_cube 3))), le_trans hKn_ge (le_max_left _ _), fun K hK => ?_⟩
  have hK_n : K_n ≤ K := (le_max_left _ _).trans hK
  have hK_l0 : K_l0 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_lb : K_lb ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
  have hK_cube : K_cube ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
  have hK_2 : 3 ≤ K := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
  have hKr : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_2
  let N0 : ℕ := N0_fn K
  have hN0_ge1 : 1 ≤ N0 := by
    have h1 : (1 : ℝ) ≤ 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) := by
      have hf := ferroC_pos
      have hsq : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hpos : (1 : ℝ) ≤ 3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1 := by
        linarith [show 0 ≤ 3 * ferroC * ((K : ℝ) + 2) ^ 3 by positivity]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) :=
            mul_le_mul hsq hpos (by norm_num) (by positivity)
        _ ≤ 48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1) := by linarith [mul_nonneg (sq_nonneg ((K : ℝ) + 1)) (by linarith : 0 ≤ 3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1)]
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro hz; have hc := Nat.le_ceil (48 * ((K : ℝ) + 1) ^ 2 * (3 * ferroC * ((K : ℝ) + 2) ^ 3 + 1))
      change _ ≤ (N0 : ℝ) at hc; rw [hz, Nat.cast_zero] at hc; linarith)
  have hN0_r : (1 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge1
  let Λ : ℝ := 6 * ferroC * ((K : ℝ) + 2) ^ 3
  have hΛ_pos : 0 < Λ := by have := ferroC_pos; positivity
  let δ : ℝ := 1 / (4 * ((K : ℝ) + 2))
  have hδ0 : 0 < δ := by positivity
  have hδ_quarter : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_half : δ < 1 / 2 := by linarith
  have hδ_K : ((K : ℝ) + 1) * Real.sqrt ((1 + δ) / (1 - δ)) ≤ (K : ℝ) + 3 / 2 := by
    have h1 : (1 + δ) / (1 - δ) ≤ (1 + 1 / (2 * ((K : ℝ) + 1))) ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
      have hne1 : (K : ℝ) + 1 ≠ 0 := by linarith
      have : (1 + 1 / (2 * ((K : ℝ) + 1))) ^ 2 = 1 + 1 / ((K : ℝ) + 1) + 1 / (4 * ((K : ℝ) + 1) ^ 2) := by
        field_simp [hne1]; ring
      rw [this]; dsimp only [δ]
      have hne2 : (K : ℝ) + 2 ≠ 0 := by linarith
      have hdiff : (1 + 1 / ((K : ℝ) + 1) + 1 / (4 * ((K : ℝ) + 1) ^ 2)) * (1 - 1 / (4 * ((K : ℝ) + 2))) -
          (1 + 1 / (4 * ((K : ℝ) + 2))) =
          (8 * (K : ℝ) ^ 2 + 32 * (K : ℝ) + 27) / (16 * ((K : ℝ) + 1) ^ 2 * ((K : ℝ) + 2)) := by
        field_simp [hne1, hne2]; ring
      linarith [div_nonneg (by positivity : 0 ≤ 8 * (K : ℝ) ^ 2 + 32 * (K : ℝ) + 27)
        (by positivity : 0 ≤ 16 * ((K : ℝ) + 1) ^ 2 * ((K : ℝ) + 2))]
    have h2 : Real.sqrt ((1 + δ) / (1 - δ)) ≤ 1 + 1 / (2 * ((K : ℝ) + 1)) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    calc ((K : ℝ) + 1) * Real.sqrt ((1 + δ) / (1 - δ))
        ≤ ((K : ℝ) + 1) * (1 + 1 / (2 * ((K : ℝ) + 1))) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (K : ℝ) + 3 / 2 := by
          have hne1 : (K : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hne1]
          ring
  let C_bad : ℝ := 16 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3)
  let A : ℕ := max 1 ⌈(4 * C_bad * (N0 : ℝ) / δ) ^ ((1 : ℝ) / 3)⌉₊
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_cubed : 4 * C_bad * (N0 : ℝ) / δ ≤ (A : ℝ) ^ 3 := by
    have h1 : (4 * C_bad * (N0 : ℝ) / δ) ^ ((1 : ℝ) / 3) ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : 0 ≤ 4 * C_bad * (N0 : ℝ) / δ),
      show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h2
  let r : ℕ → ℕ → ℕ := fun s m => s * s * A ^ m
  obtain ⟨B_n, hBn_ge, hneum_K⟩ := hneum (K + 2) (by omega)
  let M_s : ℕ := max (20 * N0 * N0) (max (4 * N0 * N0 * (4 * N0 + 5) ^ 3)
    (max (2 * (4 * N0 + 5) ^ 3) (max ⌈24 * (N0 : ℝ) / δ⌉₊
      ⌈(4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / δ⌉₊)))
  let C_en_bad : ℝ := 96 * ((N0 : ℝ) ^ 2 * (5 * (N0 : ℝ)) ^ 3) * ((A : ℝ) ^ N0) ^ 2 * Λ
  let C_en_bdy : ℝ := 12 * (N0 : ℝ) * Λ
  let C_en_var : ℝ := 3200 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2 * Λ
  let M_u : ℕ := max (max M_s 4) (max (2 * (N0 + 2) * A ^ N0 + 2)
    (max ⌈(8 * C_en_bad + 8 * C_en_bdy + 4 * C_en_var) / δ⌉₊
      ⌈(3 * max B_n 4) ^ ((1 : ℝ) / 6)⌉₊))
  have hMu_ge4 : 4 ≤ M_u := (le_max_right M_s 4).trans (le_max_left _ _)
  refine ⟨(M_u : ℝ) ^ 8, by
    have : (1 : ℝ) ≤ (M_u : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_u)
    exact one_le_pow₀ this, fun l a b_hi hhi hside_ge2 β hβ hside_lo hside_hi E_B hE_eq => ?_⟩
  let u : ℝ := β ^ ((1 : ℝ) / 8)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hu_ge : (M_u : ℝ) ≤ u := by
    have h1 := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : ((M_u : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = (M_u : ℝ) := by
      rw [← Real.rpow_natCast (M_u : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg M_u)]
      norm_num
    rwa [h2] at h1
  have hu_ge4 : (4 : ℝ) ≤ u := (by exact_mod_cast hMu_ge4 : (4 : ℝ) ≤ M_u).trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hβ_eq : β = u ^ 8 := by
    dsimp only [u]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hβ_pos.le]; norm_num
  have hsqrt_eq : Real.sqrt β = u ^ 4 := by
    rw [hβ_eq, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsqrt_pos : 0 < Real.sqrt β := by rw [hsqrt_eq]; positivity
  have hsqrt_ge4 : 4 ≤ Real.sqrt β := by
    rw [hsqrt_eq]
    have h4 : (4 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge4 4
    linarith
  let s : ℕ := ⌊u⌋₊
  have hs_ge_Mu : M_u ≤ s := Nat.le_floor hu_ge
  have hs_ge_Ms : M_s ≤ s := (le_max_left M_s 4).trans ((le_max_left _ _).trans hs_ge_Mu)
  have hs_ge4 : 4 ≤ s := (by omega : 4 ≤ M_u).trans hs_ge_Mu
  have hs_pos : 0 < s := by omega
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_le_u : (s : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hMs1 : 20 * N0 * N0 ≤ s := (le_max_left _ _).trans hs_ge_Ms
  have hMs2 : 4 * N0 * N0 * (4 * N0 + 5) ^ 3 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge_Ms
  have hMs3 : 2 * (4 * N0 + 5) ^ 3 ≤ s := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_ge_Ms
  have hMs4 : 24 * (N0 : ℝ) / δ ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs_ge_Ms)
  have hMs5 : (4 + 3 * (N0 : ℝ) * (64 * (N0 : ℝ)) * (1600 * (N0 : ℝ) * ((N0 : ℝ) + 1) ^ 2)) / δ ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs_ge_Ms)
  have hMu_L : 2 * (N0 + 2) * A ^ N0 + 2 ≤ M_u := (le_max_left _ _).trans (le_max_right _ _)
  have hMu_en : (8 * C_en_bad + 8 * C_en_bdy + 4 * C_en_var) / δ ≤ (M_u : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMu_β : 3 * max B_n 4 ≤ (M_u : ℝ) ^ 6 := by
    have h1 : (3 * max B_n 4) ^ ((1 : ℝ) / 6) ≤ (M_u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 := pow_le_pow_left₀ (by positivity) h1 6
    rwa [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity : 0 ≤ 3 * max B_n 4),
      show ((1 : ℝ) / 6) * (6 : ℕ) = 1 by norm_num, Real.rpow_one] at h2
  let B := boxSet l a b_hi
  let G : Fin 3 → ℕ := fun i => (b_hi i - a i) / s
  have hGs : ∀ i, G i * s ≤ b_hi i - a i := fun i => Nat.div_mul_le_self _ _
  have hstrip : ∀ i, b_hi i - a i ≤ G i * s + s := fun i => (Nat.lt_div_mul_add hs_pos).le
  have hG_pos : ∀ i, 0 < G i := fun i => by
    have hu4 : u ≤ u ^ 4 := by
      have : u ^ 1 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num)
      simpa using this
    have h1 : (s : ℝ) ≤ ((b_hi i - a i : ℕ) : ℝ) :=
      hs_le_u.trans (hu4.trans (hsqrt_eq.symm.le.trans (hside_lo i)))
    exact Nat.div_pos (by exact_mod_cast h1) hs_pos
  have hL_big_all : ∀ i, 2 * (N0 + 2) * r s N0 ≤ b_hi i - a i := fun i => by
    have h1 : ((2 * (N0 + 2) * r s N0 : ℕ) : ℝ) ≤ ((b_hi i - a i : ℕ) : ℝ) := by
      dsimp only [r]; push_cast
      calc (2 * ((N0 : ℝ) + 2)) * ((s : ℝ) * (s : ℝ) * (A : ℝ) ^ N0)
          = (2 * ((N0 : ℝ) + 2) * (A : ℝ) ^ N0) * ((s : ℝ) * (s : ℝ)) := by ring
        _ ≤ (M_u : ℝ) * u ^ 2 := mul_le_mul
              (by have : (2 * (N0 + 2) * A ^ N0 : ℕ) ≤ M_u := by omega
                  exact_mod_cast this)
              (by calc (s : ℝ) * (s : ℝ) ≤ u * u := mul_le_mul hs_le_u hs_le_u hs_r_pos.le hu_pos.le
                      _ = u ^ 2 := by ring) (by positivity) (Nat.cast_nonneg _)
        _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hu_ge (by positivity)
        _ = u ^ 3 := by ring
        _ ≤ u ^ 4 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num)
        _ = Real.sqrt β := hsqrt_eq.symm
        _ ≤ ((b_hi i - a i : ℕ) : ℝ) := hside_lo i
    exact_mod_cast h1
  have hinward : ∀ i, r s 0 + s ≤ b_hi i - a i := fun i => by
    have h1 : r s 0 + s ≤ 2 * (N0 + 2) * r s N0 := by
      dsimp only [r]; rw [pow_zero, mul_one]
      have hss : s ≤ s * s := Nat.le_mul_self s
      have h2 : s * s ≤ s * s * A ^ N0 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) N0)
      calc s * s + s ≤ s * s + s * s := Nat.add_le_add_left hss _
        _ = 2 * 1 * (s * s) := by ring
        _ ≤ 2 * (N0 + 2) * (s * s * A ^ N0) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) h2
    exact h1.trans (hL_big_all i)
  -- Uniform `t = β / 2` bound for tail estimates
  have hβ_ge4 : 4 ≤ β := by
    rw [hβ_eq]
    have h4 : (4 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu_ge4 8
    linarith
  have hsum_half_le : ∑ p ∈ Finset.range (B.card / 2 + 1),
      subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B p)
        (fun _ => graphHB_preserves_hwSub B E_B p) (β / 2) ≤
      Real.exp (3 * ferroC * ((K : ℝ) + 2) ^ 3) :=
    box_half_temp_bound hhi hside_ge2 hβ_ge4 hside_hi E_B hE_eq
  have hterm_0 : Real.exp (-b * (0 : ℝ)) *
      subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) (hwSub B 0)
        (fun _ => graphHB_preserves_hwSub B E_B 0) β = 1 := by
    simp only [mul_zero, Real.exp_zero, one_mul]
    exact subTrace_hwSub_zero_eq_one B E_B β
  have htail_p := tail_high_p_le_one (N0 := N0) hhi hb hβ_pos hside_hi (Nat.le_ceil _) E_B hE_eq hsum_half_le
  have htail_en := tail_high_en_le_one (K := K) (N0 := N0) hb hβ_pos E_B hsum_half_le
  -- Low-energy sectors `1 ≤ p ≤ N0` mapped to symmetric Neumann on `G`!
  let β_eff : ℝ := ((1 - δ) / (1 + δ)) * (β / (s : ℝ) ^ 2)
  have hβeff_pos : 0 < β_eff := by
    dsimp only [β_eff]
    exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos hβ_pos (sq_pos_of_pos hs_r_pos))
  have hlow_p : ∀ p : ℕ, 1 ≤ p → p ≤ N0 →
      ∑ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (hwSub B p)))).filter (fun k =>
        (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k ≤ Λ / β),
        Real.exp (-β * (restrictMat_isSymmetric (graphHB_isHermitian B E_B) (hwSub B p) (fun _ => graphHB_preserves_hwSub B E_B p)).eigenvalues rfl k) ≤
      ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-β_eff * (m.1.map (neumEig3D G)).sum) := fun p hp1 hpN => by
    have hsp : 20 * p * p ≤ s := (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hpN) hpN).trans hMs1
    have hsg : 4 * p * p * (4 * p + 5) ^ 3 ≤ s :=
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpN) hpN)
        (Nat.pow_le_pow_left (by omega : 4 * p + 5 ≤ 4 * N0 + 5) 3)) : _).trans hMs2
    have hsr : 2 * (4 * p + 5) ^ 3 ≤ s :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : 4 * p + 5 ≤ 4 * N0 + 5) 3)).trans hMs3
    have hLp : ∀ i, 2 * (p + 2) * r s p ≤ b_hi i - a i := fun i =>
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
        (Nat.mul_le_mul_left (s * s) (Nat.pow_le_pow_right hA_ge1 hpN))).trans (hL_big_all i)
    obtain ⟨hα_rat, hα_en, hη_ub⟩ := low_p_param_bounds hN0_ge1 hA_ge1 hp1 hpN hs_ge4 hδ0 hΛ_pos
      hu_ge4 hβ_eq hs_le_u hA_cubed hMs1 hMs4 hMs5 (hMu_en.trans hu_ge)
    exact sector_low_energy_le_sym_neumann hhi hp1 E_B hE_eq hG_pos hGs hstrip hsp hsg hsr (r s)
      (fun m => by dsimp only [r]; exact Nat.mul_pos (Nat.mul_pos hs_pos hs_pos) (pow_pos (by omega) m))
      (fun m => by
        dsimp only [r]; rw [pow_succ, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by omega))
      (by dsimp only [r]; simp) hLp hinward hβ_pos hδ0 (by linarith) hα_rat hα_en hη_ub
  have hcomb := box_combine_sectors E_B hterm_0 htail_p htail_en hlow_p
  refine hcomb.trans (neumann_final_step hG_pos hKr hb hε hβ_pos hβeff_pos hδ0 hδ_half hu_pos hs_r_pos hs_le_u
    hβ_eq rfl (by have : (M_u : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_ge 6; linarith [hMu_β])
    (fun i => by rw [le_div_iff₀ hs_r_pos]; exact (by exact_mod_cast hGs i : (G i : ℝ) * (s : ℝ) ≤ _).trans (hside_hi i))
    hδ_K hneum_K (hKcube_gt.le.trans (by exact_mod_cast hK_cube))
    (((le_max_left _ _).trans hKlb_gt.le).trans (by exact_mod_cast hK_lb)) (hKl0 K hK_l0))

end Conjectures.EdgePublic.FerroThermalPressureLimits
