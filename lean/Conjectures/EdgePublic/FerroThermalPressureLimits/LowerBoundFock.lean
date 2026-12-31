import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBound

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 1: Finite Gram-Schmidt Stability & PSD Energy Bound -/

/-- Quadratic form energy of a vector under `graphHB B E`. -/
noncomputable def graphEnergy {α : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    (v : EuclideanSpace ℝ (B → Bool)) : ℝ :=
  dotProduct v.ofLp ((graphHB B E).mulVec v.ofLp)

lemma graphEnergy_nonneg {α : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    (v : EuclideanSpace ℝ (B → Bool)) : 0 ≤ graphEnergy B E v :=
  graphHB_quad_nonneg B E v.ofLp

/-- Minkowski triangle inequality for `√(graphEnergy B E ·)`. -/
lemma sqrt_graphEnergy_add_le {α : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    (u v : EuclideanSpace ℝ (B → Bool)) :
    Real.sqrt (graphEnergy B E (u + v)) ≤
      Real.sqrt (graphEnergy B E u) + Real.sqrt (graphEnergy B E v) := by
  have heq : ∀ x : EuclideanSpace ℝ (B → Bool),
      graphEnergy B E x = (1 / 4 : ℝ) * ∑ e ∈ E, ∑ η : B → Bool, (x.ofLp η - x.ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 := by
    intro x; unfold graphEnergy graphHB
    rw [Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [edgeHB_quad_eq]; rw [← Finset.mul_sum]
  let f : (B × B) × (B → Bool) → ℝ := fun ⟨e, η⟩ => (1 / 2 : ℝ) * (u.ofLp η - u.ofLp (η ∘ Equiv.swap e.1 e.2))
  let g : (B × B) × (B → Bool) → ℝ := fun ⟨e, η⟩ => (1 / 2 : ℝ) * (v.ofLp η - v.ofLp (η ∘ Equiv.swap e.1 e.2))
  let S : Finset ((B × B) × (B → Bool)) := E ×ˢ Finset.univ
  have hnorm : ∀ (x : EuclideanSpace ℝ (B → Bool)) (h : (B × B) × (B → Bool) → ℝ),
      (∀ e η, h (e, η) = (1 / 2 : ℝ) * (x.ofLp η - x.ofLp (η ∘ Equiv.swap e.1 e.2))) →
      Real.sqrt (graphEnergy B E x) = Real.sqrt (∑ p ∈ S, h p ^ 2) := by
    intro x h hh; congr 1; rw [heq x, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_; rw [hh e η]; ring
  have hf := hnorm u f fun _ _ => rfl
  have hg := hnorm v g fun _ _ => rfl
  have hfg := hnorm (u + v) (fun p => f p + g p) fun e η => by
    change (1 / 2 : ℝ) * (u.ofLp η - u.ofLp _) + (1 / 2 : ℝ) * (v.ofLp η - v.ofLp _) =
      (1 / 2 : ℝ) * ((u.ofLp η + v.ofLp η) - (u.ofLp _ + v.ofLp _)); ring
  rw [hf, hg, hfg]
  have hcs : ∑ p ∈ S, f p * g p ≤ Real.sqrt (∑ p ∈ S, f p ^ 2) * Real.sqrt (∑ p ∈ S, g p ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S f g
    have hnn_f : 0 ≤ ∑ p ∈ S, f p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg (f p)
    rw [← Real.sqrt_mul hnn_f]; exact Real.le_sqrt_of_sq_le h1
  have hsq : ∑ p ∈ S, (f p + g p) ^ 2 ≤
      (Real.sqrt (∑ p ∈ S, f p ^ 2) + Real.sqrt (∑ p ∈ S, g p ^ 2)) ^ 2 := by
    have hexp : ∑ p ∈ S, (f p + g p) ^ 2 =
        (∑ p ∈ S, f p ^ 2) + 2 * (∑ p ∈ S, f p * g p) + (∑ p ∈ S, g p ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith only [hcs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma sqrt_graphEnergy_smul {α : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    (c : ℝ) (v : EuclideanSpace ℝ (B → Bool)) :
    Real.sqrt (graphEnergy B E (c • v)) = |c| * Real.sqrt (graphEnergy B E v) := by
  have heq : graphEnergy B E (c • v) = c ^ 2 * graphEnergy B E v := by
    unfold graphEnergy
    change dotProduct (c • v.ofLp) ((graphHB B E).mulVec (c • v.ofLp)) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma sqrt_graphEnergy_sum_le {α ι : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    (s : Finset ι) (c : ι → ℝ) (v : ι → EuclideanSpace ℝ (B → Bool)) :
    Real.sqrt (graphEnergy B E (∑ j ∈ s, c j • v j)) ≤
      ∑ j ∈ s, |c j| * Real.sqrt (graphEnergy B E (v j)) := by
  induction s using Finset.induction_on with
  | empty => simp [graphEnergy]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (sqrt_graphEnergy_add_le B E (c a • v a) _).trans ?_
    rw [sqrt_graphEnergy_smul]
    linarith only [ih]

/-- Quantitative Gram-Schmidt for a nearly orthonormal family in any real inner product space. -/
theorem gram_schmidt_approx {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℕ} (v : Fin r → V) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 16 * ((r : ℝ) + 1) ^ 2 * δ ≤ 1)
    (hgram : ∀ i j : Fin r, |inner ℝ (v i) (v j) - (if i = j then 1 else 0)| ≤ δ) :
    ∃ (u : Fin r → V) (c : Fin r → Fin r → ℝ),
      Orthonormal ℝ u ∧
      (∀ k, u k = ∑ j : Fin r, c k j • v j) ∧
      (∀ k j, |c k j - (if k = j then 1 else 0)| ≤ 8 * ((r : ℝ) + 1) * δ) := by
  have hbuild : ∀ m : ℕ, (hmr' : m ≤ r) →
      ∃ (u : Fin m → V) (c : Fin m → Fin r → ℝ),
        Orthonormal ℝ u ∧
        (∀ k : Fin m, u k = ∑ j : Fin r, c k j • v j) ∧
        (∀ (k : Fin m) (j : Fin r), k.val < j.val → c k j = 0) ∧
        (∀ k : Fin m, |c k ⟨k.val, lt_of_lt_of_le k.isLt hmr'⟩ - 1| ≤ 4 * δ) ∧
        (∀ (k : Fin m) (j : Fin r), j.val < k.val → |c k j| ≤ 8 * (k.val : ℝ) * δ) ∧
        (∀ k : Fin m, ∑ j : Fin r, |c k j| ≤ 2) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0⟩,
        fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
    | succ m ih =>
      intro hmr
      obtain ⟨u, c, horth, hrep, htri, hdiag, hoff, hL1⟩ := ih (by omega)
      let km : Fin r := ⟨m, by omega⟩
      let ip : Fin m → ℝ := fun i => inner ℝ (u i) (v km)
      have hip_bd : ∀ i : Fin m, |ip i| ≤ 2 * δ := by
        intro i; dsimp only [ip]; rw [hrep i, sum_inner]
        have hsum_le : |∑ j : Fin r, inner ℝ (c i j • v j) (v km)| ≤
            ∑ j : Fin r, |c i j| * |inner ℝ (v j) (v km)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [real_inner_smul_left, abs_mul]
        refine hsum_le.trans ?_
        have hterm : ∀ j : Fin r, |c i j| * |inner ℝ (v j) (v km)| ≤ |c i j| * δ := by
          intro j
          by_cases hjk : j = km
          · subst hjk; have hc0 : c i km = 0 := htri i km i.isLt; simp [hc0]
          · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have := hgram j km; rwa [ite_eq_right hjk, sub_zero] at this
        exact (Finset.sum_le_sum fun j _ => hterm j).trans (by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hL1 i) hδ)
      let w : V := v km - ∑ i : Fin m, ip i • u i
      have hw_orth : ∀ i : Fin m, inner ℝ (u i) w = 0 := by
        intro i; dsimp only [w]
        rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one]; simp [ip]
        · intro j _ hji; rw [real_inner_smul_right, horth.2 hji.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hpyth : ‖w‖ ^ 2 = ‖v km‖ ^ 2 - ∑ i : Fin m, ip i ^ 2 := by
        have h1 : inner ℝ w w = inner ℝ w (v km) := by
          conv_lhs => arg 3; change v km - ∑ i : Fin m, ip i • u i
          rw [inner_sub_right, inner_sum, Finset.sum_eq_zero fun i _ => by
            rw [real_inner_smul_right, real_inner_comm (u i) w, hw_orth i, mul_zero], sub_zero]
        have h2 : inner ℝ w (v km) = inner ℝ (v km) (v km) - ∑ i : Fin m, ip i ^ 2 := by
          dsimp only [w]; rw [inner_sub_left, sum_inner]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_left]; dsimp [ip]; ring
        rw [← real_inner_self_eq_norm_sq, h1, h2, real_inner_self_eq_norm_sq]
      have hvk_bd : |‖v km‖ ^ 2 - 1| ≤ δ := by
        have h := hgram km km; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h; exact h
      have hsum_ip_sq : ∑ i : Fin m, ip i ^ 2 ≤ (m : ℝ) * (4 * δ ^ 2) := by
        calc ∑ i : Fin m, ip i ^ 2 ≤ ∑ _i : Fin m, (2 * δ) ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                have := hip_bd i; rw [← sq_abs (ip i)]; nlinarith [abs_nonneg (ip i)]
          _ = (m : ℝ) * (4 * δ ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hδ_small : 16 * ((m : ℝ) + 1) * δ ≤ 1 := by
        have h1 : (m : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
          have hn : m + 1 ≤ (r + 1) ^ 2 := by nlinarith
          exact_mod_cast hn
        nlinarith
      have hδ_le_16 : δ ≤ 1 / 16 := by
        have : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
        nlinarith
      have hw_sq_lo : 1 - 2 * δ ≤ ‖w‖ ^ 2 := by
        have hsum_le : ∑ i : Fin m, ip i ^ 2 ≤ δ := by nlinarith [hsum_ip_sq, hδ_small, hδ]
        linarith only [hpyth, (abs_le.mp hvk_bd).1, hsum_le]
      have hw_sq_hi : ‖w‖ ^ 2 ≤ 1 + δ := by
        have hnn : 0 ≤ ∑ i : Fin m, ip i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [hpyth, (abs_le.mp hvk_bd).2, hnn]
      have hw_lo : (1 / 2 : ℝ) ≤ ‖w‖ := by nlinarith [norm_nonneg w, hw_sq_lo, hδ_le_16]
      have hw_pos : 0 < ‖w‖ := by linarith
      have hinv_bd : |(‖w‖)⁻¹ - 1| ≤ 4 * δ := by
        rw [abs_le]; constructor
        · have h1 : (1 - 4 * δ) * ‖w‖ ≤ 1 := by
            have hsq : ((1 - 4 * δ) * ‖w‖) ^ 2 ≤ 1 := by
              rw [mul_pow]; nlinarith [hw_sq_hi, hδ_le_16, sq_nonneg δ]
            nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * δ by linarith) (norm_nonneg w)]
          have h2 : 1 - 4 * δ ≤ (‖w‖)⁻¹ :=
            le_of_mul_le_mul_right (by rwa [inv_mul_cancel₀ hw_pos.ne']) hw_pos
          linarith
        · have h1 : (1 : ℝ) ≤ (1 + 4 * δ) * ‖w‖ := by
            have hsq : 1 ≤ ((1 + 4 * δ) * ‖w‖) ^ 2 := by
              rw [mul_pow]; nlinarith [hw_sq_lo, hδ_le_16, sq_nonneg δ]
            nlinarith [mul_nonneg (show 0 ≤ 1 + 4 * δ by linarith) (norm_nonneg w)]
          have h2 : (‖w‖)⁻¹ ≤ 1 + 4 * δ :=
            le_of_mul_le_mul_right (by rwa [inv_mul_cancel₀ hw_pos.ne']) hw_pos
          linarith
      let d : Fin r → ℝ := fun j => (if j = km then 1 else 0) - ∑ i : Fin m, ip i * c i j
      have hw_rep : w = ∑ j : Fin r, d j • v j := by
        dsimp only [w, d]
        simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1; simp_rw [hrep, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_smul.symm
      let u' : Fin (m + 1) → V := Fin.snoc u ((‖w‖)⁻¹ • w)
      let c' : Fin (m + 1) → Fin r → ℝ := Fin.snoc c (fun j => (‖w‖)⁻¹ * d j)
      have hc'_last : ∀ j : Fin r, c' (Fin.last m) j = (‖w‖)⁻¹ * d j := fun j => by simp [c']
      have hu'_last : u' (Fin.last m) = (‖w‖)⁻¹ • w := by simp [u']
      have hsum_d_lt : ∀ j : Fin r, j.val < m → |d j| ≤ 4 * (m : ℝ) * δ := by
        intro j hj; dsimp only [d]; rw [ite_eq_right (fun h => by have := congr_arg Fin.val h; dsimp [km] at this; omega), zero_sub, abs_neg]
        calc |∑ i : Fin m, ip i * c i j|
            ≤ ∑ i : Fin m, |ip i| * |c i j| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
          _ ≤ ∑ i : Fin m, (2 * δ) * 2 := Finset.sum_le_sum fun i _ =>
              mul_le_mul (hip_bd i) ((Finset.single_le_sum (fun j' _ => abs_nonneg (c i j')) (Finset.mem_univ j)).trans (hL1 i)) (abs_nonneg _) (by linarith)
          _ = 4 * (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hd_km : d km = 1 := by
        dsimp only [d]; simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun i _ => by rw [htri i km i.isLt, mul_zero], sub_zero]
      have hd_gt : ∀ j : Fin r, m < j.val → d j = 0 := by
        intro j hj; dsimp only [d]
        rw [ite_eq_right (fun h => by have := congr_arg Fin.val h; dsimp [km] at this; omega)]
        rw [Finset.sum_eq_zero fun i _ => by rw [htri i j (by omega), mul_zero], sub_zero]
      have hinv_le2 : (‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hw_pos (by norm_num)]; linarith
      refine ⟨u', c', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro k; refine Fin.lastCases ?_ ?_ k
          · rw [hu'_last, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
          · intro i; simpa [u'] using horth.1 i
        · intro k₁ k₂; refine Fin.lastCases ?_ (fun i₁ => ?_) k₁
          · refine Fin.lastCases (fun h => absurd rfl h) (fun i₂ _ => ?_) k₂
            simp only [u', Fin.snoc_last, Fin.snoc_castSucc, real_inner_smul_left]
            rw [real_inner_comm (u i₂) w, hw_orth i₂, mul_zero]
          · refine Fin.lastCases (fun _ => ?_) (fun i₂ hne => ?_) k₂
            · simp only [u', Fin.snoc_last, Fin.snoc_castSucc, real_inner_smul_right]
              rw [hw_orth i₁, mul_zero]
            · simpa [u'] using horth.2 fun h => hne (congr_arg Fin.castSucc h)
      · intro k; refine Fin.lastCases ?_ (fun i => by simpa [u', c'] using hrep i) k
        rw [hu'_last]; conv_lhs => arg 2; rw [hw_rep]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hc'_last, smul_smul]
      · intro k j hkj; revert hkj; refine Fin.lastCases (fun hkj => ?_) (fun i hkj => by simpa [c'] using htri i j hkj) k
        rw [hc'_last, hd_gt j hkj, mul_zero]
      · intro k; refine Fin.lastCases ?_ (fun i => by simpa [c'] using hdiag i) k
        rw [hc'_last]; have : (⟨(Fin.last m).val, by omega⟩ : Fin r) = km := Fin.ext rfl
        rw [this, hd_km, mul_one]; exact hinv_bd
      · intro k j hjk; revert hjk; refine Fin.lastCases (fun hjk => ?_) (fun i hjk => by simpa [c'] using hoff i j hjk) k
        rw [hc'_last, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
        have := hsum_d_lt j hjk
        calc (‖w‖)⁻¹ * |d j| ≤ 2 * (4 * (m : ℝ) * δ) := mul_le_mul hinv_le2 this (abs_nonneg _) (by norm_num)
          _ = 8 * (m : ℝ) * δ := by ring
      · intro k; refine Fin.lastCases ?_ (fun i => by simpa [c'] using hL1 i) k
        have hpart : ∑ j : Fin r, |c' (Fin.last m) j| =
            |c' (Fin.last m) km| + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), |c' (Fin.last m) j| := by
          have hsub : ∀ j : Fin r, j ≠ km → ¬ j.val < m → c' (Fin.last m) j = 0 := fun j h1 h2 => by
            have : m < j.val := by
              have : j.val ≠ m := fun heq => h1 (Fin.ext heq); omega
            rw [hc'_last, hd_gt j this, mul_zero]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ km)]; congr 1
          symm; refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
            ⟨fun h => by have := (Finset.mem_filter.mp hj).2; rw [h] at this; exact lt_irrefl _ this, Finset.mem_univ j⟩) ?_
          intro j hj hnot
          have hne : j ≠ km := (Finset.mem_erase.mp hj).1
          have hge : ¬ j.val < m := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          rw [hsub j hne hge, abs_zero]
        rw [hpart]
        have hdiag_le : |c' (Fin.last m) km| ≤ 1 + 4 * δ := by
          rw [hc'_last, hd_km, mul_one, abs_of_pos (inv_pos.mpr hw_pos)]; linarith [(abs_le.mp hinv_bd).2]
        have hoff_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), |c' (Fin.last m) j| ≤
            (m : ℝ) * (8 * (m : ℝ) * δ) := by
          calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), (8 * (m : ℝ) * δ) :=
                Finset.sum_le_sum fun j hj => by
                  rw [hc'_last, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
                  have := hsum_d_lt j (Finset.mem_filter.mp hj).2
                  calc (‖w‖)⁻¹ * |d j| ≤ 2 * (4 * (m : ℝ) * δ) := mul_le_mul hinv_le2 this (abs_nonneg _) (by norm_num)
                    _ = 8 * (m : ℝ) * δ := by ring
            _ = ((Finset.univ.filter (fun j : Fin r => j.val < m)).card : ℝ) * (8 * (m : ℝ) * δ) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * (8 * (m : ℝ) * δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcard : (Finset.univ.filter (fun j : Fin r => j.val < m)).card ≤ m := by
                  have hinj : (Finset.univ.filter (fun j : Fin r => j.val < m)).card =
                      ((Finset.univ.filter (fun j : Fin r => j.val < m)).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
                  rw [hinj]
                  exact (Finset.card_le_card fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq (Finset.card_range m)
                exact_mod_cast hcard
        have hm_le : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : m ≤ r)
        have hcoef : 4 + 8 * (m : ℝ) ^ 2 ≤ 16 * ((r : ℝ) + 1) ^ 2 := by
          nlinarith [hm_le, Nat.cast_nonneg (α := ℝ) m]
        nlinarith [hsmall, hδ, hcoef]
  obtain ⟨u, c, horth, hrep, htri, hdiag, hoff, _⟩ := hbuild r le_rfl
  refine ⟨u, c, horth, hrep, fun k j => ?_⟩
  rcases lt_trichotomy j.val k.val with hlt | heq | hgt
  · have hne : k ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rw [ite_eq_right hne, sub_zero]
    have := hoff k j hlt
    have hk : (k.val : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : k.val ≤ r + 1)
    nlinarith
  · have heq' : k = j := Fin.ext heq.symm
    subst heq'; rw [ite_eq_left rfl]
    have := hdiag k; nlinarith [hδ, Nat.cast_nonneg (α := ℝ) r]
  · have hne : k ≠ j := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    rw [ite_eq_right hne, sub_zero, htri k j hgt, abs_zero]; positivity

/-! ### Part 2: `p`-Particle Hardcore Dirichlet Fock States on a Box -/

/-- Number of down-spins in `η : B → Bool`. -/
def downSet {α : Type*} [DecidableEq α] (B : Finset α) (η : B → Bool) : Finset B :=
  Finset.univ.filter fun x => η x = false

/-- Indicator configuration with down-spins exactly on `A : Finset B`. -/
def configOfSet {α : Type*} [DecidableEq α] (B : Finset α) (A : Finset B) : B → Bool :=
  fun x => if x ∈ A then false else true

lemma downSet_configOfSet {α : Type*} [DecidableEq α] (B : Finset α) (A : Finset B) :
    downSet B (configOfSet B A) = A := by
  ext x; simp [downSet, configOfSet]

lemma configOfSet_downSet {α : Type*} [DecidableEq α] (B : Finset α) (η : B → Bool) :
    configOfSet B (downSet B η) = η := by
  ext x; simp only [configOfSet, downSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases η x <;> simp

lemma downCount_configOfSet {α : Type*} [DecidableEq α] (B : Finset α) (A : Finset B) :
    downCount B (configOfSet B A) = A.card := by
  change (downSet B (configOfSet B A)).card = A.card; rw [downSet_configOfSet]

/-- Unnormalized bosonic permanent state on `p`-element subsets `A ⊆ B` with single-particle modes `φ : Fin p → B → ℝ`:
`permState φ η = (∑_{π : Perm (Fin p)} ∏_k φ (π k) (f k))` whenever `downSet B η = range f` (`f : Fin p ↪ B`), and `0` otherwise. -/
noncomputable def permVec {α : Type*} [DecidableEq α] (B : Finset α) {p : ℕ}
    (φ : Fin p → B → ℝ) : EuclideanSpace ℝ (B → Bool) :=
  WithLp.toLp 2 fun η =>
    if h : (downSet B η).card = p then
      let f := (Finset.equivFinOfCardEq h).symm
      ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k).1
    else 0

lemma permVec_mem_secSub {α : Type*} [DecidableEq α] (B : Finset α) {p : ℕ}
    (φ : Fin p → B → ℝ) : permVec B φ ∈ secSub B p := by
  intro η hη; change (if h : (downSet B η).card = p then _ else 0) = 0
  have hne : (downSet B η).card ≠ p := hη
  rw [dite_eq_right hne]

/-- `permVec` is independent of the choice of enumeration `f : Fin p ≃ A`! -/
lemma permVec_apply_equiv {α : Type*} [DecidableEq α] (B : Finset α) {p : ℕ}
    (φ : Fin p → B → ℝ) {η : B → Bool} (f : Fin p ≃ downSet B η) :
    (permVec B φ).ofLp η = ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k).1 := by
  have hcard : (downSet B η).card = p := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr f.symm).trans (Fintype.card_fin p)
  change (if h : (downSet B η).card = p then _ else 0) = _
  rw [dite_eq_left hcard]
  let g := (Finset.equivFinOfCardEq hcard).symm
  let τ : Equiv.Perm (Fin p) := g.trans f.symm
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun π => ?_
  dsimp only [Equiv.coe_fn_mk]
  refine Fintype.prod_equiv τ _ _ fun k => ?_
  have h1 : (Equiv.mulRight τ⁻¹ π) (τ k) = π k := by change π (τ⁻¹ (τ k)) = π k; simp
  have h2 : (f (τ k)).1 = (g k).1 := congr_arg Subtype.val (f.apply_symm_apply (g k))
  rw [h1, h2]

/-- `permVec` inner product expressed as a sum over injective maps `Fin p ↪ B`. -/
lemma inner_permVec {α : Type*} [DecidableEq α] (B : Finset α) {p : ℕ}
    (φ ψ : Fin p → B → ℝ) :
    inner ℝ (permVec B φ) (permVec B ψ) =
      (1 / (p.factorial : ℝ)) * ∑ f : Fin p ↪ B,
        (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) *
        (∑ σ : Equiv.Perm (Fin p), ∏ k : Fin p, ψ (σ k) (f k)) := by
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  have hinj_sum : ∑ f : Fin p ↪ B,
      (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) *
      (∑ σ : Equiv.Perm (Fin p), ∏ k : Fin p, ψ (σ k) (f k)) =
      (p.factorial : ℝ) * ∑ η ∈ Finset.univ.filter (fun η : B → Bool => (downSet B η).card = p),
        (permVec B ψ).ofLp η * (permVec B φ).ofLp η := by
    have hsig_ext : ∀ (η1 η2 : B → Bool) (hc1 : (downSet B η1).card = p) (hc2 : (downSet B η2).card = p)
        (g1 : Fin p ≃ downSet B η1) (g2 : Fin p ≃ downSet B η2),
        η1 = η2 → (∀ k, (g1 k).1 = (g2 k).1) →
        (⟨⟨η1, hc1⟩, g1⟩ : Σ η : {η : B → Bool // (downSet B η).card = p}, (Fin p ≃ downSet B η.1)) = ⟨⟨η2, hc2⟩, g2⟩ := by
      rintro η _ hc1 hc2 g1 g2 rfl hg
      exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun k => Subtype.ext (hg k)))
    let e_emb : (Fin p ↪ B) ≃ Σ η : {η : B → Bool // (downSet B η).card = p}, (Fin p ≃ downSet B η.1) :=
      { toFun := fun f =>
          let hds : downSet B (configOfSet B (Finset.univ.image f)) = Finset.univ.image f := downSet_configOfSet B _
          let hmem : ∀ k : Fin p, f k ∈ downSet B (configOfSet B (Finset.univ.image f)) := fun k => by
            rw [hds]; exact Finset.mem_image_of_mem f (Finset.mem_univ k)
          let hinv : ∀ x : downSet B (configOfSet B (Finset.univ.image f)), ∃ k : Fin p, f k = x.1 := fun x => by
            have hx : x.1 ∈ Finset.univ.image f := (Finset.ext_iff.mp hds x.1).mp x.2
            rcases Finset.mem_image.mp hx with ⟨k, _, hk⟩; exact ⟨k, hk⟩
          ⟨⟨configOfSet B (Finset.univ.image f), by
              rw [hds, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩,
           { toFun := fun k => ⟨f k, hmem k⟩
             invFun := fun x => (hinv x).choose
             left_inv := fun k => f.injective (hinv ⟨f k, hmem k⟩).choose_spec
             right_inv := fun x => Subtype.ext (hinv x).choose_spec }⟩
        invFun := fun ⟨η, g⟩ => ⟨fun k => (g k).1, fun k₁ k₂ h => g.injective (Subtype.ext h)⟩
        left_inv := fun f => by ext k; rfl
        right_inv := fun ⟨⟨η, hc⟩, g⟩ => by
          have hA : Finset.univ.image (fun k => (g k).1) = downSet B η := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨k, hk⟩ => hk ▸ (g k).2, fun hx => ⟨g.symm ⟨x, hx⟩, congr_arg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩⟩
          exact hsig_ext _ _ _ _ _ _ (by change configOfSet B (Finset.univ.image fun k => (g k).1) = η; rw [hA, configOfSet_downSet]) (fun _ => rfl) }
    rw [Fintype.sum_equiv e_emb _ (fun s => (permVec B ψ).ofLp s.1.1 * (permVec B φ).ofLp s.1.1) fun f => by
      dsimp only
      rw [permVec_apply_equiv B φ (e_emb f).2, permVec_apply_equiv B ψ (e_emb f).2, mul_comm]; rfl]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    have hcard_eq : ∀ η : {η : B → Bool // (downSet B η).card = p},
        Fintype.card (Fin p ≃ downSet B η.1) = p.factorial := fun η => by
      have he : Fin p ≃ downSet B η.1 := (Finset.equivFinOfCardEq η.2).symm
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he.symm), Fintype.card_perm, Fintype.card_fin]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq]
    simp_rw [← Finset.mul_sum]
    congr 1
    exact (Finset.sum_subtype (Finset.univ.filter fun η : B → Bool => (downSet B η).card = p)
      (p := fun η => (downSet B η).card = p) (fun _ => by simp)
      (fun η => (permVec B ψ).ofLp η * (permVec B φ).ofLp η)).symm
  have hzero : ∑ η : B → Bool, (permVec B ψ).ofLp η * (permVec B φ).ofLp η =
      ∑ η ∈ Finset.univ.filter (fun η : B → Bool => (downSet B η).card = p), (permVec B ψ).ofLp η * (permVec B φ).ofLp η := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun η _ hnot => ?_
    have hne : (downSet B η).card ≠ p := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩)
    rw [permVec_mem_secSub B φ η hne, mul_zero]
  rw [hzero, hinj_sum]; field_simp [hfac_pos.ne']

/-- Overlap bound between two normalized Fock states whose single-particle modes are orthonormal on `B`
with sup-norm `‖φ‖_∞ ≤ M_sup`. -/
lemma inner_permVec_approx {α : Type*} [DecidableEq α] (B : Finset α) {p : ℕ}
    (φ ψ : Fin p → B → ℝ) {M_sup : ℝ} (hM_nn : 0 ≤ M_sup)
    (hφ_bd : ∀ k x, |φ k x| ≤ M_sup) (hψ_bd : ∀ k x, |ψ k x| ≤ M_sup) :
    |inner ℝ (permVec B φ) (permVec B ψ) -
      ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, ∑ x : B, φ (π k) x * ψ k x| ≤
    (p.factorial : ℝ) * (p : ℝ) ^ 2 * (B.card : ℝ) ^ (p - 1) * M_sup ^ (2 * p) := by
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  -- Express the full (unrestricted) product sum over `f : Fin p → B`!
  have hfull : (1 / (p.factorial : ℝ)) * ∑ f : Fin p → B,
      (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) *
      (∑ σ : Equiv.Perm (Fin p), ∏ k : Fin p, ψ (σ k) (f k)) =
      ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, ∑ x : B, φ (π k) x * ψ k x := by
    have hre : ∀ σ : Equiv.Perm (Fin p), ∑ f : Fin p → B,
        (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) * (∏ k : Fin p, ψ (σ k) (f k)) =
        ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, ∑ x : B, φ (π k) x * ψ k x := by
      intro σ
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π => ?_
      have hterm : ∀ f : Fin p → B,
          (∏ k : Fin p, φ (π k) (f k)) * (∏ k : Fin p, ψ (σ k) (f k)) =
          ∏ k : Fin p, φ ((π * σ⁻¹) k) (f (σ⁻¹ k)) * ψ k (f (σ⁻¹ k)) := fun f => by
        rw [← Finset.prod_mul_distrib]
        exact Fintype.prod_equiv σ _ _ fun k => by
          change φ (π k) (f k) * ψ (σ k) (f k) = φ (π (σ⁻¹ (σ k))) (f (σ⁻¹ (σ k))) * ψ (σ k) (f (σ⁻¹ (σ k)))
          simp
      simp_rw [hterm]
      rw [Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl B)) _
        (fun g : Fin p → B => ∏ k : Fin p, φ ((π * σ⁻¹) k) (g k) * ψ k (g k))
        fun f => Finset.prod_congr rfl fun k _ => by simp [Equiv.arrowCongr]]
      exact (Fintype.prod_sum fun k (x : B) => φ ((π * σ⁻¹) k) x * ψ k x).symm
    have hpull : ∑ f : Fin p → B,
        (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) *
        (∑ σ : Equiv.Perm (Fin p), ∏ k : Fin p, ψ (σ k) (f k)) =
        ∑ σ : Equiv.Perm (Fin p), ∑ f : Fin p → B,
          (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) * (∏ k : Fin p, ψ (σ k) (f k)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hpull]
    have hs : ∑ σ : Equiv.Perm (Fin p), ∑ f : Fin p → B,
        (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) * (∏ k : Fin p, ψ (σ k) (f k)) =
        (p.factorial : ℝ) * ∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, ∑ x : B, φ (π k) x * ψ k x := by
      simp_rw [hre, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hs]; field_simp [hfac_pos.ne']
  rw [inner_permVec, ← hfull, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hfac_pos)]
  -- Difference is strictly over non-injective `f : Fin p → B`!
  let F : (Fin p → B) → ℝ := fun f =>
    (∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, φ (π k) (f k)) *
    (∑ σ : Equiv.Perm (Fin p), ∏ k : Fin p, ψ (σ k) (f k))
  let injSet : Finset (Fin p → B) := Finset.univ.filter Function.Injective
  have hinj_eq : ∑ f : Fin p ↪ B, F f = ∑ f ∈ injSet, F f := by
    refine Finset.sum_bij (fun f _ => (f : Fin p → B)) (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩)
      (fun _ _ _ _ h => DFunLike.coe_injective h)
      (fun f hf => ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hinj_eq, show ∑ f ∈ injSet, F f - ∑ f : Fin p → B, F f = -(∑ f ∈ Finset.univ \ injSet, F f) by
    have := Finset.sum_sdiff (s₁ := injSet) (s₂ := Finset.univ) (f := F) (Finset.filter_subset _ _)
    linarith, abs_neg]
  have hF_bd : ∀ f : Fin p → B, |F f| ≤ (p.factorial : ℝ) ^ 2 * M_sup ^ (2 * p) := by
    intro f; dsimp only [F]; rw [abs_mul]
    have h1 : ∀ (χ : Fin p → B → ℝ), (∀ k x, |χ k x| ≤ M_sup) →
        |∑ π : Equiv.Perm (Fin p), ∏ k : Fin p, χ (π k) (f k)| ≤ (p.factorial : ℝ) * M_sup ^ p := by
      intro χ hχ
      calc _ ≤ ∑ π : Equiv.Perm (Fin p), |∏ k : Fin p, χ (π k) (f k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _π : Equiv.Perm (Fin p), M_sup ^ p := Finset.sum_le_sum fun π _ => by
            rw [Finset.abs_prod]
            refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => hχ _ _)).trans_eq
              (by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        _ = (p.factorial : ℝ) * M_sup ^ p := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ ((p.factorial : ℝ) * M_sup ^ p) * ((p.factorial : ℝ) * M_sup ^ p) :=
            mul_le_mul (h1 φ hφ_bd) (h1 ψ hψ_bd) (abs_nonneg _) (by positivity)
      _ = (p.factorial : ℝ) ^ 2 * M_sup ^ (2 * p) := by rw [two_mul, pow_add]; ring
  have hcard_coll : (Finset.univ \ injSet).card ≤ p ^ 2 * B.card ^ (p - 1) := by
    have hsub : Finset.univ \ injSet ⊆
        (Finset.univ.filter fun q : Fin p × Fin p => q.1 ≠ q.2).biUnion
          (fun q => Finset.univ.filter fun f : Fin p → B => f q.1 = f q.2) := by
      intro f hf
      have hni : ¬ Function.Injective f := fun h => (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
      simp only [Function.Injective, not_forall] at hni
      rcases hni with ⟨i, j, heq, hne⟩
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have heach : ∀ q ∈ Finset.univ.filter (fun q : Fin p × Fin p => q.1 ≠ q.2),
        (Finset.univ.filter fun f : Fin p → B => f q.1 = f q.2).card ≤ B.card ^ (p - 1) := by
      intro ⟨i, j⟩ hq
      have hne : i ≠ j := (Finset.mem_filter.mp hq).2
      let e_del : {f : Fin p → B // f i = f j} ≃ ({k : Fin p // k ≠ j} → B) :=
        { toFun := fun f k => f.1 k.1
          invFun := fun g => ⟨fun k => if hk : k = j then g ⟨i, hne⟩ else g ⟨k, hk⟩, by simp [hne]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun k => by by_cases hk : k = j <;> simp [hk, hf])
          right_inv := fun g => funext fun ⟨k, hk⟩ => by simp [hk] }
      have hc : (Finset.univ.filter fun f : Fin p → B => f i = f j).card =
          Fintype.card ({k : Fin p // k ≠ j} → B) := by
        rw [← Fintype.card_subtype]; exact Fintype.card_congr e_del
      rw [hc, Fintype.card_fun, Fintype.card_coe]
      have hk : Fintype.card {k : Fin p // k ≠ j} = p - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hk]
    calc _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin p × Fin p => q.1 ≠ q.2), B.card ^ (p - 1) := Finset.sum_le_sum heach
      _ ≤ ∑ _q : Fin p × Fin p, B.card ^ (p - 1) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = p ^ 2 * B.card ^ (p - 1) := by simp [Finset.sum_const, nsmul_eq_mul, sq]
  calc (1 / (p.factorial : ℝ)) * |∑ f ∈ Finset.univ \ injSet, F f|
      ≤ (1 / (p.factorial : ℝ)) * ∑ f ∈ Finset.univ \ injSet, |F f| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (p.factorial : ℝ)) * ∑ _f ∈ Finset.univ \ injSet, ((p.factorial : ℝ) ^ 2 * M_sup ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hF_bd f) (by positivity)
    _ = (1 / (p.factorial : ℝ)) * (((Finset.univ \ injSet).card : ℝ) * ((p.factorial : ℝ) ^ 2 * M_sup ^ (2 * p))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (p.factorial : ℝ)) * (((p ^ 2 * B.card ^ (p - 1) : ℕ) : ℝ) * ((p.factorial : ℝ) ^ 2 * M_sup ^ (2 * p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_coll) (by positivity)) (by positivity)
    _ = (p.factorial : ℝ) * (p : ℝ) ^ 2 * (B.card : ℝ) ^ (p - 1) * M_sup ^ (2 * p) := by
          push_cast; field_simp [hfac_pos.ne']

/-- Exact kinetic energy upper bound for `permVec` built from an orthonormal family `χ : Fin r → B → ℝ`
via mode assignment `idx : Fin p → Fin r`: letting `G = (Finset.univ.filter fun τ : Perm (Fin p) => idx ∘ τ = idx).card`
(which equals `∏ m, (n m)!`), `graphEnergy B E (permVec B (χ ∘ idx)) ≤ G * ∑ k, (1/2) * ∑ e ∈ E, (χ (idx k) e.1 - χ (idx k) e.2)^2`! -/
lemma graphEnergy_permVec_le {α : Type*} [DecidableEq α] (B : Finset α) (E : Finset (B × B))
    {p r : ℕ} (χ : Fin r → B → ℝ) (idx : Fin p → Fin r)
    (horth : ∀ a b : Fin r, ∑ x : B, χ a x * χ b x = if a = b then 1 else 0) :
    let G := (Finset.univ.filter fun τ : Equiv.Perm (Fin p) => idx ∘ τ = idx).card
    graphEnergy B E (permVec B (χ ∘ idx)) ≤
      (G : ℝ) * ∑ k : Fin p, (1 / 2 : ℝ) * ∑ e ∈ E, (χ (idx k) e.1 - χ (idx k) e.2) ^ 2 := by
  intro G
  let φ : Fin p → B → ℝ := χ ∘ idx
  have hE : graphEnergy B E (permVec B φ) =
      (1 / 4 : ℝ) * ∑ e ∈ E, ∑ η : B → Bool, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 := by
    unfold graphEnergy graphHB; rw [Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [edgeHB_quad_eq]; rw [← Finset.mul_sum]
  rw [hE]
  have hedge_le : ∀ e : B × B,
      ∑ η : B → Bool, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 ≤
      2 * (G : ℝ) * ∑ k : Fin p, (φ k e.1 - φ k e.2) ^ 2 := by
    intro e
    by_cases hloop : e.1 = e.2
    · rw [hloop, Equiv.swap_self]
      have : ∀ η : B → Bool, η ∘ Equiv.refl _ = η := fun _ => rfl
      simp [this]
    have hsplit_one : ∑ η : B → Bool, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 =
        2 * ∑ η ∈ Finset.univ.filter (fun η : B → Bool => (downSet B η).card = p ∧ e.1 ∈ downSet B η ∧ e.2 ∉ downSet B η),
          ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 := by
      let S1 := Finset.univ.filter fun η : B → Bool => (downSet B η).card = p ∧ e.1 ∈ downSet B η ∧ e.2 ∉ downSet B η
      let S2 := Finset.univ.filter fun η : B → Bool => (downSet B η).card = p ∧ e.2 ∈ downSet B η ∧ e.1 ∉ downSet B η
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun η h1 h2 =>
        (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.1
      have hsub : ∑ η : B → Bool, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 =
          ∑ η ∈ S1 ∪ S2, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun η _ hnot => ?_
        by_contra hnz
        have hsw_ne : η ≠ η ∘ Equiv.swap e.1 e.2 := fun h => hnz (by rw [← h, sub_self, zero_pow (by norm_num)])
        have hmem_xor : (e.1 ∈ downSet B η ∧ e.2 ∉ downSet B η) ∨ (e.2 ∈ downSet B η ∧ e.1 ∉ downSet B η) := by
          have hb : η e.1 ≠ η e.2 := by
            intro heq; apply hsw_ne; ext x
            simp only [Function.comp, Equiv.swap_apply_def]
            by_cases h1 : x = e.1
            · subst h1; simp [heq]
            · by_cases h2 : x = e.2
              · subst h2; simp [h1, heq]
              · simp [h1, h2]
          simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h1 : η e.1 <;> cases h2 : η e.2 <;> simp_all
        have hcp : (downSet B η).card = p := by
          by_contra hc
          have hc2 : (downSet B (η ∘ Equiv.swap e.1 e.2)).card ≠ p := by
            have : (downSet B (η ∘ Equiv.swap e.1 e.2)).card = (downSet B η).card := downCount_comp_swap B η e.1 e.2
            omega
          exact hnz (by rw [permVec_mem_secSub B φ η hc, permVec_mem_secSub B φ _ hc2, sub_self, zero_pow (by norm_num)])
        rcases hmem_xor with hxor | hxor
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ η, hcp, hxor⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ η, hcp, hxor⟩))
      rw [hsub, Finset.sum_union hdisj]
      have hS2_eq : ∑ η ∈ S2, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 =
          ∑ η ∈ S1, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 := by
        refine Finset.sum_bij (fun η _ => η ∘ Equiv.swap e.1 e.2)
          (fun η hη => by
            rcases (Finset.mem_filter.mp hη).2 with ⟨hc, h2, h1⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (downCount_comp_swap B η e.1 e.2).trans hc,
              by simpa [downSet] using h2, by simpa [downSet] using h1⟩)
          (fun η₁ _ η₂ _ h => by
            have h' := congr_arg (fun θ => θ ∘ Equiv.swap e.1 e.2) h
            ext x; exact congr_fun h' x |>.trans (by simp) |>.symm |>.trans (by simp) |>.symm)
          (fun η hη => by
            rcases (Finset.mem_filter.mp hη).2 with ⟨hc, h1, h2⟩
            exact ⟨η ∘ Equiv.swap e.1 e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (downCount_comp_swap B η e.1 e.2).trans hc, by simpa [downSet] using h1, by simpa [downSet] using h2⟩,
              by ext x; simp⟩)
          (fun η _ => by have hinv : (η ∘ Equiv.swap e.1 e.2) ∘ Equiv.swap e.1 e.2 = η := by ext x; simp
                         rw [hinv]; ring)
      rw [hS2_eq]; ring
    rw [hsplit_one]
    cases p with
    | zero =>
      have : (Finset.univ.filter fun η : B → Bool => (downSet B η).card = 0 ∧ e.1 ∈ downSet B η ∧ e.2 ∉ downSet B η) = ∅ := by
        ext η; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hc h1; rw [Finset.card_eq_zero.mp hc] at h1; exact absurd h1 (Finset.notMem_empty _)
      rw [this]; simp
    | succ q =>
      have hqf_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      let Δ : (Fin q → B) → ℝ := fun g =>
        ∑ π : Equiv.Perm (Fin (q + 1)),
          (φ (π 0) e.1 - φ (π 0) e.2) * ∏ j : Fin q, φ (π j.succ) (g j)
      let S1 := Finset.univ.filter fun η : B → Bool => (downSet B η).card = q + 1 ∧ e.1 ∈ downSet B η ∧ e.2 ∉ downSet B η
      have hS1_eq : ∑ η ∈ S1, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 ≤
          (1 / (q.factorial : ℝ)) * ∑ g : Fin q → B, Δ g ^ 2 := by
        have heq_f : ∀ (η : B → Bool) (hη : η ∈ S1) (g : Fin q ≃ ((downSet B η).erase e.1)),
            (permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2) = Δ (fun j => (g j).1) := by
          intro η hη g
          rcases (Finset.mem_filter.mp hη).2 with ⟨_, h1, h2⟩
          have hne_e : e.1 ≠ e.2 := fun h => h2 (h ▸ h1)
          let f1 : Fin (q + 1) ≃ downSet B η :=
            { toFun := Fin.cases ⟨e.1, h1⟩ fun j => ⟨(g j).1, Finset.mem_of_mem_erase (g j).2⟩
              invFun := fun x => if hx : x.1 = e.1 then 0 else (g.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).succ
              left_inv := fun k => Fin.cases (by simp) (fun j => by
                have hne : (g j).1 ≠ e.1 := (Finset.mem_erase.mp (g j).2).1
                simp [hne]) k
              right_inv := fun x => by
                by_cases hx : x.1 = e.1
                · simp [hx]; exact Subtype.ext hx.symm
                · simp [hx] }
          have hds2 : downSet B (η ∘ Equiv.swap e.1 e.2) = insert e.2 ((downSet B η).erase e.1) := by
            have he1_f : η e.1 = false := (Finset.mem_filter.mp h1).2
            have he2_t : η e.2 = true := by
              have : η e.2 ≠ false := fun hf => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
              cases h : η e.2 <;> simp_all
            ext x; simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, Function.comp_apply]
            by_cases hx1 : x = e.1
            · subst hx1; rw [Equiv.swap_apply_left, he2_t]
              exact ⟨fun h => absurd h (by decide), fun h => h.elim (fun he => absurd he hne_e) (fun h' => absurd rfl h'.1)⟩
            · by_cases hx2 : x = e.2
              · subst hx2; rw [Equiv.swap_apply_right, he1_f]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                exact ⟨fun h => Or.inr ⟨hx1, h⟩, fun h => h.elim (fun he => absurd he hx2) (fun h' => h'.2)⟩
          let f2 : Fin (q + 1) ≃ downSet B (η ∘ Equiv.swap e.1 e.2) :=
            { toFun := Fin.cases ⟨e.2, by rw [hds2]; exact Finset.mem_insert_self _ _⟩
                fun j => ⟨(g j).1, by rw [hds2]; exact Finset.mem_insert_of_mem (g j).2⟩
              invFun := fun x =>
                if hx : x.1 = e.2 then 0
                else (g.symm ⟨x.1, (Finset.mem_insert.mp ((Finset.ext_iff.mp hds2 x.1).mp x.2)).resolve_left hx⟩).succ
              left_inv := fun k => Fin.cases (by simp) (fun j => by
                have hne : (g j).1 ≠ e.2 := fun h => h2 (h ▸ Finset.mem_of_mem_erase (g j).2)
                simp [hne]) k
              right_inv := fun x => by
                by_cases hx : x.1 = e.2
                · simp [hx]; exact Subtype.ext hx.symm
                · simp [hx] }
          rw [permVec_apply_equiv B φ f1, permVec_apply_equiv B φ f2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; dsimp only [f1, f2, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]; ring
        let injE := Finset.univ.filter fun g : Fin q → B => Function.Injective g ∧ ∀ j, g j ≠ e.1 ∧ g j ≠ e.2
        have hsum_inj : (q.factorial : ℝ) * ∑ η ∈ S1, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 =
            ∑ g ∈ injE, Δ g ^ 2 := by
          let e_emb : {g : Fin q → B // g ∈ injE} ≃ Σ η : {η : B → Bool // η ∈ S1}, (Fin q ≃ ((downSet B η.1).erase e.1)) :=
            { toFun := fun ⟨g, hg⟩ => by
                rcases (Finset.mem_filter.mp hg).2 with ⟨hinj, hav⟩
                let A := insert e.1 (Finset.univ.image g)
                let η := configOfSet B A
                have hds : downSet B η = A := downSet_configOfSet B A
                have h1not : e.1 ∉ Finset.univ.image g := fun h => by
                  rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact (hav j).1 hj
                have h2not : e.2 ∉ A := by
                  simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
                  exact ⟨Ne.symm hloop, fun ⟨j, hj⟩ => (hav j).2 hj⟩
                have hc : (downSet B η).card = q + 1 := by
                  rw [hds, Finset.card_insert_of_notMem h1not, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
                have her : (downSet B η).erase e.1 = Finset.univ.image g := by
                  rw [hds, Finset.erase_insert h1not]
                have hmem_er : ∀ j : Fin q, g j ∈ (downSet B η).erase e.1 := fun j => by
                  rw [her]; exact Finset.mem_image_of_mem g (Finset.mem_univ j)
                have hinv_er : ∀ x : ((downSet B η).erase e.1), ∃ j : Fin q, g j = x.1 := fun x => by
                  have hx : x.1 ∈ Finset.univ.image g := by rw [← her]; exact x.2
                  rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩; exact ⟨j, hj⟩
                exact ⟨⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ η, hc,
                  by rw [hds]; exact Finset.mem_insert_self _ _, by rw [hds]; exact h2not⟩⟩,
                 { toFun := fun j => ⟨g j, hmem_er j⟩
                   invFun := fun x => (hinv_er x).choose
                   left_inv := fun j => hinj (hinv_er ⟨g j, hmem_er j⟩).choose_spec
                   right_inv := fun x => Subtype.ext (hinv_er x).choose_spec }⟩
              invFun := fun ⟨⟨η, hη⟩, g⟩ => by
                rcases (Finset.mem_filter.mp hη).2 with ⟨_, _, h2⟩
                exact ⟨fun j => (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun j₁ j₂ h => g.injective (Subtype.ext h),
                  fun j => ⟨(Finset.mem_erase.mp (g j).2).1, fun h => h2 (h ▸ Finset.mem_of_mem_erase (g j).2)⟩⟩⟩
              left_inv := fun ⟨g, _⟩ => Subtype.ext rfl
              right_inv := fun ⟨⟨η, hη⟩, g⟩ => by
                rcases (Finset.mem_filter.mp hη).2 with ⟨_, h1, _⟩
                have hA : insert e.1 (Finset.univ.image fun j => (g j).1) = downSet B η := by
                  ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
                  constructor
                  · rintro (rfl | ⟨j, rfl⟩); exact h1; exact Finset.mem_of_mem_erase (g j).2
                  · intro hx; by_cases hx1 : x = e.1
                    · exact Or.inl hx1
                    · exact Or.inr ⟨g.symm ⟨x, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩, congr_arg Subtype.val (g.apply_symm_apply _)⟩
                have hsig : ∀ (η1 η2 : B → Bool) (h1' : η1 ∈ S1) (h2' : η2 ∈ S1)
                    (g1 : Fin q ≃ ((downSet B η1).erase e.1)) (g2 : Fin q ≃ ((downSet B η2).erase e.1)),
                    η1 = η2 → (∀ j, (g1 j).1 = (g2 j).1) →
                    (⟨⟨η1, h1'⟩, g1⟩ : Σ η : {η : B → Bool // η ∈ S1}, (Fin q ≃ ((downSet B η.1).erase e.1))) = ⟨⟨η2, h2'⟩, g2⟩ := by
                  rintro η' _ h1' h2' g1 g2 rfl hg
                  exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun j => Subtype.ext (hg j)))
                exact hsig _ _ _ _ _ _ (by change configOfSet B (insert e.1 (Finset.univ.image fun j => (g j).1)) = η; rw [hA, configOfSet_downSet]) (fun _ => rfl) }
          rw [show ∑ g ∈ injE, Δ g ^ 2 = ∑ g : {g : Fin q → B // g ∈ injE}, Δ g.1 ^ 2 from
            Finset.sum_subtype injE (fun _ => Iff.rfl) (fun g => Δ g ^ 2)]
          rw [Fintype.sum_equiv e_emb _ (fun s => ((permVec B φ).ofLp s.1.1 - (permVec B φ).ofLp (s.1.1 ∘ Equiv.swap e.1 e.2)) ^ 2) fun ⟨g, hg⟩ => by
            dsimp only; rw [heq_f _ (e_emb ⟨g, hg⟩).1.2 (e_emb ⟨g, hg⟩).2]; rfl]
          rw [Fintype.sum_sigma, Finset.mul_sum]
          have hcard : ∀ η : {η : B → Bool // η ∈ S1},
              Fintype.card (Fin q ≃ ((downSet B η.1).erase e.1)) = q.factorial := fun ⟨η, hη⟩ => by
            rcases (Finset.mem_filter.mp hη).2 with ⟨hc, h1, _⟩
            have hce : ((downSet B η).erase e.1).card = q := by rw [Finset.card_erase_of_mem h1, hc]; omega
            have he := (Finset.equivFinOfCardEq hce).symm
            rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he.symm), Fintype.card_perm, Fintype.card_fin]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          simp_rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_subtype S1 (fun _ => Iff.rfl)
            (fun η => ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := injE) (t := Finset.univ)
          (f := fun g => Δ g ^ 2) (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        rw [← hsum_inj] at hle
        rw [one_div_mul_eq_div, le_div_iff₀ hqf_pos]; linarith
      -- Exact evaluation of `∑ g : Fin q → B, Δ g ^ 2 = G * q! * ∑ k, (φ k e.1 - φ k e.2)^2`!
      have hexact : ∑ g : Fin q → B, Δ g ^ 2 =
          (G : ℝ) * (q.factorial : ℝ) * ∑ k : Fin (q + 1), (φ k e.1 - φ k e.2) ^ 2 := by
        have hexp : ∀ g : Fin q → B, Δ g ^ 2 =
            ∑ π : Equiv.Perm (Fin (q + 1)), ∑ σ : Equiv.Perm (Fin (q + 1)),
              (φ (π 0) e.1 - φ (π 0) e.2) * (φ (σ 0) e.1 - φ (σ 0) e.2) *
              ∏ j : Fin q, (φ (π j.succ) (g j) * φ (σ j.succ) (g j)) := fun g => by
          rw [sq]; dsimp only [Δ]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib]; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hswap : ∀ π : Equiv.Perm (Fin (q + 1)),
            ∑ g : Fin q → B, ∑ σ : Equiv.Perm (Fin (q + 1)),
              (φ (π 0) e.1 - φ (π 0) e.2) * (φ (σ 0) e.1 - φ (σ 0) e.2) *
                ∏ j : Fin q, (φ (π j.succ) (g j) * φ (σ j.succ) (g j)) =
            ∑ σ : Equiv.Perm (Fin (q + 1)), ∑ g : Fin q → B,
              (φ (π 0) e.1 - φ (π 0) e.2) * (φ (σ 0) e.1 - φ (σ 0) e.2) *
                ∏ j : Fin q, (φ (π j.succ) (g j) * φ (σ j.succ) (g j)) := fun _ => Finset.sum_comm
        simp_rw [hswap]
        have hprod_g : ∀ π σ : Equiv.Perm (Fin (q + 1)),
            ∑ g : Fin q → B, (φ (π 0) e.1 - φ (π 0) e.2) * (φ (σ 0) e.1 - φ (σ 0) e.2) *
              ∏ j : Fin q, (φ (π j.succ) (g j) * φ (σ j.succ) (g j)) =
            if idx ∘ π = idx ∘ σ then (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 else 0 := by
          intro π σ
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin q) (x : B) => φ (π j.succ) x * φ (σ j.succ) x)]
          simp_rw [show ∀ j : Fin q, ∑ x : B, φ (π j.succ) x * φ (σ j.succ) x =
            if idx (π j.succ) = idx (σ j.succ) then 1 else 0 from fun j => horth _ _]
          by_cases htail : ∀ j : Fin q, idx (π j.succ) = idx (σ j.succ)
          · have h0 : idx (π 0) = idx (σ 0) := by
              have hsum_eq : ∀ a : Fin r,
                  (Finset.univ.filter fun k : Fin (q + 1) => idx (π k) = a).card =
                  (Finset.univ.filter fun k : Fin (q + 1) => idx (σ k) = a).card := fun a =>
                Finset.card_bij (fun k _ => σ⁻¹ (π k))
                  (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩)
                  (fun _ _ _ _ h => π.injective (σ⁻¹.injective h))
                  (fun k hk => ⟨π⁻¹ (σ k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
              have hsplit_c : ∀ τ : Equiv.Perm (Fin (q + 1)),
                  (Finset.univ.filter fun k : Fin (q + 1) => idx (τ k) = idx (π 0)).card =
                  (if idx (τ 0) = idx (π 0) then 1 else 0) +
                  (Finset.univ.filter fun j : Fin q => idx (τ j.succ) = idx (π 0)).card := fun τ => by
                simp only [Finset.card_filter]; rw [Fin.sum_univ_succ]
              have h1 := hsum_eq (idx (π 0))
              rw [hsplit_c π, hsplit_c σ, ite_eq_left rfl] at h1
              have hte : (Finset.univ.filter fun j : Fin q => idx (π j.succ) = idx (π 0)).card =
                  (Finset.univ.filter fun j : Fin q => idx (σ j.succ) = idx (π 0)).card := by
                congr 1; ext j; simp [htail j]
              rw [hte] at h1; by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h1; omega
            have heq_fn : idx ∘ π = idx ∘ σ := funext fun k => Fin.cases h0 htail k
            rw [ite_eq_left heq_fn, show ∏ j : Fin q, (if idx (π j.succ) = idx (σ j.succ) then (1 : ℝ) else 0) = 1 from
              Finset.prod_eq_one fun j _ => ite_eq_left (htail j), mul_one]
            simp only [φ, Function.comp, h0, sq]
          · push Not at htail; rcases htail with ⟨j, hj⟩
            have hne : idx ∘ π ≠ idx ∘ σ := fun h => hj (congr_fun h j.succ)
            rw [ite_eq_right hne, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
        have hsum_inner : ∀ π : Equiv.Perm (Fin (q + 1)),
            ∑ σ : Equiv.Perm (Fin (q + 1)), (if idx ∘ π = idx ∘ σ then (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 else 0) =
            (G : ℝ) * (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 := fun π => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
          have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (q + 1)) => idx ∘ π = idx ∘ σ).card = G := by
            refine Finset.card_bij (fun σ _ => σ * π⁻¹)
              (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun k => by
                have h := congr_fun (Finset.mem_filter.mp hσ).2 (π⁻¹ k)
                change idx (σ (π⁻¹ k)) = idx k
                have : idx (π (π.symm k)) = idx (σ (π⁻¹ k)) := h
                rw [Equiv.apply_symm_apply] at this; exact this.symm⟩)
              (fun _ _ _ _ h => mul_right_cancel h)
              (fun τ hτ => ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun k => by
                have h := congr_fun (Finset.mem_filter.mp hτ).2 (π k)
                change idx (π k) = idx (τ (π k)); exact h.symm⟩, by simp⟩)
          exact_mod_cast hcard
        calc ∑ π : Equiv.Perm (Fin (q + 1)), ∑ σ : Equiv.Perm (Fin (q + 1)), ∑ g : Fin q → B, _
            = ∑ π : Equiv.Perm (Fin (q + 1)), ∑ σ : Equiv.Perm (Fin (q + 1)),
                if idx ∘ π = idx ∘ σ then (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 else 0 :=
                Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => hprod_g π σ
          _ = (G : ℝ) * ∑ π : Equiv.Perm (Fin (q + 1)), (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 := by
                simp_rw [hsum_inner, ← Finset.mul_sum]
          _ = (G : ℝ) * ((q.factorial : ℝ) * ∑ k : Fin (q + 1), (φ k e.1 - φ k e.2) ^ 2) := by
                congr 1
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin (q + 1)) => π 0)
                  (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k),
                    (φ (π 0) e.1 - φ (π 0) e.2) ^ 2 =
                    ((Finset.univ.filter fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k).card : ℝ) * (φ k e.1 - φ k e.2) ^ 2 := by
                  calc _ = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k), (φ k e.1 - φ k e.2) ^ 2 :=
                        Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
                    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                rw [hconst]; congr 1
                have hck : (Finset.univ.filter fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k).card = q.factorial := by
                  have hsame : ∀ k' : Fin (q + 1),
                      (Finset.univ.filter fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k').card =
                      (Finset.univ.filter fun π : Equiv.Perm (Fin (q + 1)) => π 0 = k).card := fun k' =>
                    Finset.card_bij (fun π _ => Equiv.swap k' k * π)
                      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        change Equiv.swap k' k (π 0) = k; rw [(Finset.mem_filter.mp hπ).2, Equiv.swap_apply_left]⟩)
                      (fun _ _ _ _ h => mul_left_cancel h)
                      (fun σ hσ => ⟨Equiv.swap k' k * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        change Equiv.swap k' k (σ 0) = k'; rw [(Finset.mem_filter.mp hσ).2, Equiv.swap_apply_right]⟩,
                        by ext x; simp [Equiv.Perm.mul_apply]⟩)
                  have htot := Finset.card_eq_sum_card_fiberwise
                    (s := (Finset.univ : Finset (Equiv.Perm (Fin (q + 1)))))
                    (t := (Finset.univ : Finset (Fin (q + 1)))) (f := fun π => π 0) (fun _ _ => Finset.mem_univ _)
                  simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                    Fintype.card_perm, Nat.factorial_succ] at htot
                  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) htot.symm
                exact_mod_cast hck
          _ = (G : ℝ) * (q.factorial : ℝ) * ∑ k : Fin (q + 1), (φ k e.1 - φ k e.2) ^ 2 := by ring
      calc 2 * ∑ η ∈ S1, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2
          ≤ 2 * ((1 / (q.factorial : ℝ)) * ∑ g : Fin q → B, Δ g ^ 2) := mul_le_mul_of_nonneg_left hS1_eq (by norm_num)
        _ = 2 * ((1 / (q.factorial : ℝ)) * ((G : ℝ) * (q.factorial : ℝ) * ∑ k : Fin (q + 1), (φ k e.1 - φ k e.2) ^ 2)) := by rw [hexact]
        _ = 2 * (G : ℝ) * ∑ k : Fin (q + 1), (φ k e.1 - φ k e.2) ^ 2 := by field_simp [hqf_pos.ne']
  have hsum_e : ∑ e ∈ E, ∑ η : B → Bool, ((permVec B φ).ofLp η - (permVec B φ).ofLp (η ∘ Equiv.swap e.1 e.2)) ^ 2 ≤
      2 * (G : ℝ) * ∑ k : Fin p, ∑ e ∈ E, (φ k e.1 - φ k e.2) ^ 2 := by
    calc _ ≤ ∑ e ∈ E, 2 * (G : ℝ) * ∑ k : Fin p, (φ k e.1 - φ k e.2) ^ 2 := Finset.sum_le_sum fun e _ => hedge_le e
      _ = 2 * (G : ℝ) * ∑ k : Fin p, ∑ e ∈ E, (φ k e.1 - φ k e.2) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
  rw [show (G : ℝ) * ∑ k : Fin p, (1 / 2 : ℝ) * ∑ e ∈ E, (χ (idx k) e.1 - χ (idx k) e.2) ^ 2 =
      (1 / 4 : ℝ) * (2 * (G : ℝ) * ∑ k : Fin p, ∑ e ∈ E, (φ k e.1 - φ k e.2) ^ 2) by
    rw [← Finset.mul_sum]; dsimp only [φ, Function.comp]; ring]
  exact mul_le_mul_of_nonneg_left hsum_e (by norm_num)

end Conjectures.EdgePublic.FerroThermalPressureLimits
