import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part062
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part077
import Conjectures.Erdos.P99.Part078
import Conjectures.Erdos.P99.Part094
import Conjectures.Erdos.P99.Part096
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part105
import Conjectures.Erdos.P99.Part106
import Conjectures.Erdos.P99.Part108
import Conjectures.Erdos.P99.Part109
import Conjectures.Erdos.P99.Part110

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S06.AllC
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Slim.S06
noncomputable section
structure Under (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  nonneg : ∀ τ, 0 ≤ u τ
  half : ∀ τ, u τ ≤ 1 / 2
  le : ∀ τ, u τ ≤ eRim τ
def RimPriceE (G u : ℝ → ℝ) : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → G (u (L.tilt i α)) ≤ L.a α
section block
open Block Block.Pr
theorem exists_para' (S : Runs) (hR : Tendsto S.R atTop atTop) {θ τ : ℕ → ℝ} {τ₀ r η L B₀ : ℝ} (hη : 0 < η) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r)
    (hτ : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) :
    ∃ Z : Zigzag.Para, Z.η = η ∧ Z.h = η ∧ 0 ≤ Z.B ∧ (Z.𝒰 : Filter ℕ) ≤ atTop ∧ (∀ n, Z.H n = S.R n) ∧ (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) ∧
      (∀ η₁ L₁ r₁, η ≤ η₁ → L₁ ≤ L → r ≤ r₁ → Z.Ok (-τ₀) η₁ L₁ r₁) ∧ ∀ W : ℝ, (∀ᶠ n in atTop, W ≤ eRim (τ n)) → Z.Floor W := by
  choose x k h1 h2 using fun n => exists_offset (θ n - S.β n) (-τ₀)
  have h3 : ∀ n, |x n| ≤ r := fun n => by
    rw [← h2, tilt_sub]
    exact hr n
  have h4 : ∀ n, tiltDist (-τ₀ + x n) (θ n - S.β n) = 0 := fun n => by
    rw [h1 n, tiltDist_comm, tiltDist_add_int, tiltDist_self]
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  refine ⟨⟨η, η, L, |B₀|, fun n => -τ₀ + x n, S.R, hyperfilter ℕ⟩, rfl, rfl, abs_nonneg _, hU, fun _ => rfl, h4, fun η₁ L₁ r₁ a1 a2 a3 => ?_, fun W hW => ?_⟩
  · exact ⟨hη, a1, hη, le_rfl, by change η ≤ 2 * η; linarith, a2, abs_nonneg _, hR.mono_left hU, Eventually.of_forall fun n => by
      change |-τ₀ + x n - -τ₀| ≤ r₁
      rw [add_sub_cancel_left]
      exact (h3 n).trans a3⟩
  · refine hU ?_
    filter_upwards [hW, hR.eventually_gt_atTop 0] with n h5 h6
    obtain ⟨y, l, h7, h8⟩ := exists_offset (-τ n) (-τ₀ + x n)
    refine ⟨-τ₀ + x n + y, ?_, ?_⟩
    · rw [add_sub_cancel_left, ← h8, le_div_iff₀ h6, mul_comm]
      refine (mul_le_mul_of_nonneg_left ?_ h6.le).trans ((hτ n).trans (le_abs_self _))
      refine (tiltDist_triangle _ (θ n - S.β n) _).trans ?_
      rw [tiltDist_comm (θ n - S.β n) (-τ₀ + x n), h4, add_zero, tiltDist_comm, tilt_sub, tiltDist_comm]
    · rw [← eRim_add_int _ l, ← h7, eRim_neg]
      exact h5
theorem limit_priceE {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hP : Zigzag.PriceBounds b) (hS : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b) (hW : S12.RimOwn)
    (hC : Calibration) (hU : PairSupply) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
      ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (W W' B₀ : ℝ), 0 < ι → ι ≤ 1 / 100 → volume.real (S.strip ι \ B.K.E B.p) ≤ C₁ * η * ι * S.lam ^ 2 →
        (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) →
        W ≤ 1 / 2 → (∀ᶠ n in atTop, W ≤ eRim (τ n)) → Pull (2 * b) W W' → (W' - C * (ι + √η)) * S.lam ≤ B.μ.real Set.univ := by
  obtain ⟨C₂, hC₂, η₂, hη₂, hW⟩ := hW
  obtain ⟨C₃, hC₃, hC⟩ := hC
  obtain ⟨η₃, hη₃, Cp, hP⟩ := hP
  obtain ⟨η₄, hη₄, C₄, hS⟩ := hS
  refine ⟨C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1), by positivity, min (min η₂ η₃) (min η₄ (1 / 8)), by positivity, fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have e2 : η ≤ η₂ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : η ≤ η₃ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : η ≤ η₄ := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : η ≤ 1 / 8 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r₂, hr₂, hW⟩ := hW τ₀ hτ₀ η hη e2
  obtain ⟨L₃, r₃, hr₃, hP⟩ := hP (-τ₀) (noCoincidence_neg hτ₀) η hη e3
  obtain ⟨L₄, r₄, hr₄, hS⟩ := hS (-τ₀) (noCoincidence_neg hτ₀) η hη e4
  have hω : 0 < tiltDist τ₀ 0 := Zigzag.Rd.tilt_pos hτ₀
  refine ⟨min (min r₂ r₃) (min r₄ (tiltDist τ₀ 0 / 2)), by positivity, fun S ι θ τ B W W' B₀ hι hι1 hvol hr hτ hWh hWw hWb => ?_⟩
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hlam := S.lam_pos
  have hμ : 0 ≤ B.μ.real Set.univ := measureReal_nonneg
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := by
    rw [Real.le_sqrt hη.le hη.le]
    nlinarith
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = W' - (C₂ + |C₄|) * √η := ⟨_, rfl⟩
  have hWW := hWb.le
  have k1 : 0 ≤ (C₂ + |C₄|) * ι := by positivity
  have k2 : 0 ≤ C₃ * √η := by positivity
  have k3 : 0 ≤ C₃ * (C₁ + 1) * ι := by positivity
  have k4 : C₃ * (C₁ + 1) * η ≤ C₃ * (C₁ + 1) * √η := mul_le_mul_of_nonneg_left hηs (by positivity)
  have k5 : 0 ≤ C₂ * √η := by positivity
  have k6 : C₄ * √η ≤ |C₄| * √η := mul_le_mul_of_nonneg_right (le_abs_self _) hsη.le
  have k7 : 0 ≤ |C₄| * √η := by positivity
  have hsum : W' - (C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1)) * (ι + √η) ≤ m₀ - (8 * η + C₃ * (ι + (C₁ + 1) * η)) := by
    rw [hm₀]
    linarith
  rcases le_or_gt m₀ 0 with h0 | h0
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (hsum.trans ?_) hlam.le) hμ
    have : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
    linarith
  obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := exists_para' S hR (L := max L₃ L₄) hη hr hτ
  have hP := hP Z z1 (z7 _ _ _ e3 (le_max_left _ _) ((min_le_left _ _).trans (min_le_right _ _)))
  have hS := hS Z z1 (z7 _ _ _ e4 (le_max_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  have hpull : Pull (2 * b) (W - (C₂ + |C₄|) * √η) m₀ := by
    rw [hm₀]
    exact hWb.shift (by positivity) (by linarith)
  obtain ⟨v', v1, hv2, v3⟩ := vectorPulled (F := Z.price) (a := b / 2) (C := Cp) (by positivity) (fun ν hν => (hP ν hν).2) (Zigzag.Rd.price_turn Z) h0
    (fun k lam ν a1 a2 a3 => by
      refine le_trans ?_ (hS W k lam ν (z8 W hWw) a1 a2 a3)
      linarith) (by positivity) hpull
  have hm2 : m₀ ≤ 2 * b := by
    have h1 := real_inner_le_norm v' (e (π / 2))
    rw [v1, norm_e, mul_one] at h1
    exact h1.trans hv2
  have hin : ∀ α, (inner ℝ (rot S.φ v') (e α) : ℝ) = inner ℝ v' (e (α - S.φ)) := fun α => by
    rw [Ve.inner_rot_left, rot_e, sub_eq_add_neg]
  classical
  obtain ⟨co, hco⟩ : ∃ co : B.K.ι → ℝ, co = fun i => if i = B.p then 1 else if S.Along (B.K.dir i) then 0 else 1 / 2 := ⟨_, rfl⟩
  have hna : ¬ S.Along (B.K.dir B.p) := not_along B hω fun n => (hr n).trans ((min_le_right _ _).trans (min_le_right _ _))
  have cp : co B.p = 1 := by rw [hco]; simp
  have ca : ∀ i, S.Along (B.K.dir i) → co i = 0 := fun i hi => by
    have : i ≠ B.p := fun h => hna (h ▸ hi)
    rw [hco]
    simp [this, hi]
  have cn : ∀ i, i ≠ B.p → ¬ S.Along (B.K.dir i) → co i = 1 / 2 := fun i h1 h2 => by
    rw [hco]
    simp [h1, h2]
  have hcal := hC S ι ((C₁ + 1) * η) m₀ (1 + 8 * η) 0 B.μ B.K.E B.p co (rot S.φ v') hι hι1 (by positivity) h0.le (by linarith) le_rfl B.K.part B.K.iso
    (hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη.le) hι.le) (sq_nonneg _)))
    (fun i => by
      rw [hco]
      dsimp only
      split_ifs <;> norm_num) cp (by rw [norm_rot]; linarith) (by
      rw [show S.ν = e (S.φ + π / 2) from rfl, hin, add_sub_cancel_left]
      exact v1) (Eventually.of_forall fun x i j c hx hij hc hflat hi hj => ?_) fun x i D hx hD => ?_
  ·
    rw [zero_add] at hcal
    rcases le_or_gt S.lam (B.μ.real Set.univ) with h1 | h1
    · refine le_trans (mul_le_mul_of_nonneg_right (hsum.trans ?_) hlam.le) ((one_mul S.lam).le.trans h1)
      have h2 : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
      linarith
    · have h2 : 8 * η * B.μ.real Set.univ ≤ 8 * η * S.lam := mul_le_mul_of_nonneg_left h1.le (by positivity)
      refine (mul_le_mul_of_nonneg_right hsum hlam.le).trans ?_
      linarith
  ·
    have hc0 := norm_pos_iff.2 hc
    obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
    have hsupply : ∀ (j : B.K.ι) (c : R2d), S.Along (B.K.dir j) → c ≠ 0 → Dens.FlatAt (B.μ.restrict (S.G ι)) x c → Dens.FillsHalf (B.K.E B.p) x (-c) →
        Dens.FillsHalf (B.K.E j) x c → (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro j c hj hc hflat hp hj'
      have hc0 := norm_pos_iff.2 hc
      obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
      have hγ' : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
      have h1 := hU S ι θ B Z j x c (γ - π / 2) hι hj hx (fun h => hna (h ▸ hj)) hc hγ' hflat hp hj' (by rw [z1]; exact hη) (by rw [z2]; exact hη)
        (by rw [z2]; exact e5) z3 z4 z5 z6
      rw [z2, show γ - π / 2 - S.φ + π / 2 = γ - S.φ by ring] at h1
      have h2 := price_le (b := b / 2) (by positivity) (hP _ (norm_e _)).2.1 h1
      have h3 := (v3 _ (norm_e (γ - S.φ))).trans h2
      have h4 : c = ‖c‖ • e γ := by rw [← hγ, smul_inv_smul₀ hc0.ne']
      rw [le_div_iff₀ hc0] at h3
      calc (inner ℝ (rot S.φ v') c : ℝ) = ‖c‖ * inner ℝ v' (e (γ - S.φ)) := by
            conv_lhs => rw [h4]
            rw [inner_smul_right, hin]
        _ ≤ _ := by linarith
    have hhalf : |co i - co j| ≤ 1 / 2 → (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro h1
      have h2 := hF B.lim B.K i j x c hx hij hc hflat hi hj
      have h3 := abs_real_inner_le_norm (rot S.φ v') c
      rw [norm_rot] at h3
      have h4 : ‖v'‖ * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hv2 hc0.le
      calc (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ |(co i - co j) * (inner ℝ (rot S.φ v') c : ℝ)| := le_abs_self _
        _ = |co i - co j| * |(inner ℝ (rot S.φ v') c : ℝ)| := abs_mul _ _
        _ ≤ 1 / 2 * (2 * b * ‖c‖) := mul_le_mul h1 (h3.trans h4) (abs_nonneg _) (by norm_num)
        _ ≤ 1 + 8 * η := by linarith
    by_cases hip : i = B.p
    · subst hip
      by_cases hja : S.Along (B.K.dir j)
      · rw [cp, ca j hja, sub_zero, one_mul]
        exact hsupply j c hja hc hflat hi hj
      · exact hhalf (by rw [cp, cn j hij.symm hja]; norm_num)
    · by_cases hia : S.Along (B.K.dir i)
      · by_cases hjp : j = B.p
        · subst hjp
          rw [cp, ca i hia, zero_sub, neg_one_mul, ← inner_neg_right]
          exact hsupply i (-c) hia (neg_ne_zero.2 hc) (Box.flatAt_neg hflat) (by rwa [neg_neg]) hi
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [ca i hia, ca j hja]; norm_num)
          · exact hhalf (by rw [ca i hia, cn j hjp hja, zero_sub, abs_neg, abs_of_pos] <;> norm_num)
      · by_cases hjp : j = B.p
        · subst hjp
          exact hhalf (by rw [cp, cn i hip hia, abs_le]; constructor <;> norm_num)
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [cn i hip hia, ca j hja, sub_zero, abs_of_pos] <;> norm_num)
          · exact hhalf (by rw [cn i hip hia, cn j hjp hja]; norm_num)
  ·
    rw [add_zero]
    by_cases hip : i = B.p
    · subst hip
      have h1 := hW S ι θ τ B x D W B₀ hι hx hD (fun n => (hr n).trans ((min_le_left _ _).trans (min_le_left _ _))) hτ hWh hWw
      rw [cp, one_mul, hm₀]
      linarith
    · by_cases hia : S.Along (B.K.dir i)
      · rw [ca i hia, zero_mul]
        refine ge_of_tendsto hD ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : 0 < r := hr
        exact div_nonneg measureReal_nonneg (by positivity)
      · rw [cn i hip hia]
        have h1 := hO S ι θ B i x D hι hia hx hD
        linarith
end block
section price
open Block Rim
theorem IsPrice.abs_le {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) (x y : ℝ) : |G x - G y| ≤ |x - y| := by
  rcases le_total x y with h1 | h1
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (h.mono _ _ h1)), abs_of_nonneg (sub_nonneg.2 h1)]
    exact h.lip _ _ h1
  · rw [abs_of_nonneg (sub_nonneg.2 (h.mono _ _ h1)), abs_of_nonneg (sub_nonneg.2 h1)]
    exact h.lip _ _ h1
theorem IsPrice.continuous {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) : Continuous G :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact h.abs_le x y).continuous
def BlockPriceE (G : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : R2d), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B →
      0 ≤ W → W ≤ 1 / 2 → W ≤ eRim τ → (G W - C * (ι + √η)) * N ≤ H.cost ι a N
theorem blockPriceE_of {b c : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b c G) (hE : BlockExists) (hP : Zigzag.PriceBounds b) (hZ : Zigzag.SawtoothWall)
    (hF : Box.PairFloor b) (hO : RimOther b) (hW : S12.RimOwn) (hC : Calibration) (hU : PairSupply) : BlockPriceE G := by
  obtain ⟨σ₁, hσ₁, C₁, hC₁, hE⟩ := hE
  obtain ⟨C, hC0, η₀, hη₀, hL⟩ := limit_priceE hb hb2 hP hZ hF hO hW hC hU hC₁
  refine ⟨C + 2, fun ι hι hι1 => ⟨min (min η₀ σ₁) 1, by positivity, fun η hη hη0 τ₀ hnc => ?_⟩⟩
  have e1 : η ≤ η₀ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ σ₁ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, hL⟩ := hL τ₀ hnc η hη e1
  refine ⟨r, hr, 1, one_pos, fun K Λ B₀ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose A H a N i θ τ V p h1 h2 h3 h4 _ h6 h7 h8 h9 h11 w0 w1 w2 h12 using fun n : ℕ => hcon n
  have hs : 0 < ι + √η := by positivity
  have hD : ∀ n, 0 < (H n).D := fun n => lt_of_lt_of_le (by norm_num) (H n).big
  have hR : ∀ n, 0 < √(H n).D := fun n => Real.sqrt_pos.2 (hD n)
  have hΛ : 0 < Λ := by
    by_contra h
    have h5 : Λ * (N 0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Nat.cast_nonneg _)
    linarith [h2 0, hR 0]
  obtain ⟨⟨lam, u, W⟩, ⟨⟨hl1, -⟩, hu, hW1, hW2⟩, ψ₀, hψ₀, hlim⟩ := (isCompact_Icc.prod ((isCompact_sphere (0 : R2d) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)))).tendsto_subseq
    (x := fun n => ((N n : ℝ) / √(H n).D, e ((H n).α (i n) + π), V n)) (s := Set.Icc (1 / Λ) Λ ×ˢ _) fun n => by
      refine ⟨⟨?_, ?_⟩, ?_, w0 n, w1 n⟩
      · rw [div_le_div_iff₀ hΛ (hR n)]
        linarith [h2 n]
      · rw [div_le_iff₀ (hR n)]
        exact h3 n
      · rw [mem_sphere_zero_iff_norm, norm_e]
  obtain ⟨t1, t23⟩ := Prod.tendsto_iff _ _ |>.1 hlim
  obtain ⟨t2, t3⟩ := Prod.tendsto_iff _ _ |>.1 t23
  obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := u) (by simpa using hu)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hl1
  let S : Runs :=
    { A := fun n => A (ψ₀ n)
      H := fun n => H (ψ₀ n)
      a := fun n => a (ψ₀ n)
      N := fun n => N (ψ₀ n)
      i := fun n => i (ψ₀ n)
      φ := φ
      lam := lam
      K := K
      lam_pos := hlam
      top := tendsto_atTop_mono (fun n => (Nat.cast_le.2 (hψ₀.id_le n)).trans (h1 (ψ₀ n))) tendsto_natCast_atTop_atTop
      len := t1
      turn := fun n => h4 (ψ₀ n)
      lo := fun n => h7 (ψ₀ n)
      hi := fun n => h8 (ψ₀ n)
      dir := by
        rw [← hφ]
        exact t2 }
  obtain ⟨ψ, hψ, X, hX⟩ := hE S ι η (1 / 2 * Λ) (fun n => θ (ψ₀ n)) (fun n => p (ψ₀ n)) hι hι1 hη e3
    ((mul_le_mul_of_nonneg_right (hι1.trans (by norm_num)) hη.le).trans ((one_mul η).le.trans e2)) (fun n => h6 (ψ₀ n)) fun n => by
      refine (h12 (ψ₀ n)).le.trans ?_
      have g1 : G (V (ψ₀ n)) - (C + 2) * (ι + √η) ≤ 1 / 2 := by
        have : 0 ≤ (C + 2) * (ι + √η) := by positivity
        linarith [hG.le_self (w0 (ψ₀ n)), w1 (ψ₀ n)]
      calc _ ≤ 1 / 2 * (N (ψ₀ n) : ℝ) := mul_le_mul_of_nonneg_right g1 (Nat.cast_nonneg _)
        _ ≤ 1 / 2 * (Λ * √(H (ψ₀ n)).D) := mul_le_mul_of_nonneg_left (h3 _) (by norm_num)
        _ = _ := (mul_assoc _ _ _).symm
  have t1' : Tendsto (fun n => (N (ψ₀ (ψ n)) : ℝ) / √(H (ψ₀ (ψ n))).D) atTop (𝓝 lam) := t1.comp hψ.tendsto_atTop
  have t3' : Tendsto (fun n => V (ψ₀ (ψ n))) atTop (𝓝 W) := t3.comp hψ.tendsto_atTop
  have t4' : Tendsto (fun n => G (V (ψ₀ (ψ n)))) atTop (𝓝 (G W)) := (hG.continuous.tendsto W).comp t3'
  obtain ⟨x, hx⟩ : ∃ x, x = max 0 (W - ι) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_left _ _
  have hx1 : W - ι ≤ x := by rw [hx]; exact le_max_right _ _
  have hGx : G W - ι ≤ G x := by
    have := hG.lip x W (by rw [hx]; exact max_le hW1 (by linarith))
    linarith
  obtain ⟨W₁, -, hW₁, hpull⟩ := hG.pull x hx0
  have low := hL (S.comp hψ) ι ((fun n => θ (ψ₀ n)) ∘ ψ) (fun n => τ (ψ₀ (ψ n))) X W₁ (G x) B₀ hι hι1 hX (fun n => h9 _) (fun n => h11 _) (hW₁.trans (by rw [hx]; exact max_le (by norm_num) (by linarith)))
    ((t3'.eventually_const_lt (show W - ι < W by linarith)).mono fun n hn => hW₁.trans (by rw [hx]; exact max_le ((w0 _).trans (w2 _)) (hn.le.trans (w2 _)))) hpull
  have up : X.μ.real Set.univ ≤ (G W - (C + 2) * (ι + √η)) * lam := by
    refine le_of_forall_pos_le_add fun ε hε => X.mass _ ?_
    filter_upwards [((t4'.sub_const ((C + 2) * (ι + √η))).mul t1').eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    have g1 := hR (ψ₀ (ψ n))
    rw [← mul_div_assoc, div_lt_iff₀ g1] at hn
    exact (h12 (ψ₀ (ψ n))).le.trans hn.le
  have h13 : (G x - C * (ι + √η)) * lam ≤ (G W - (C + 2) * (ι + √η)) * lam := low.trans up
  have h14 := le_of_mul_le_mul_right h13 hlam
  have h15 : 0 < √η := Real.sqrt_pos.2 hη
  linarith
theorem blockPriceE {b c : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b c G) (hw : ExistsWave b) (hW : S12.RimOwn) : BlockPriceE G :=
  blockPriceE_of hb hb2 hG (blockExists_of hullLocal column) (Zigzag.priceBounds hb hw) (Zigzag.sawtoothWall hb hw) (Box.pairFloor hb hw) (rimOther hw) hW calibration pairSupply
end price
section few
open ShortRun ShortRun.Fr Rim
theorem ae_density' {u : ℝ → ℝ} (hum : Measurable u) : ∀ᵐ τ₀ : ℝ, ∀ q : ℚ, (q : ℝ) ≤ u τ₀ → ∀ κ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real (Metric.closedBall τ₀ r ∩ {τ | u τ < q}) ≤ κ * r := by
  rw [ae_all_iff]
  intro q
  have hm : MeasurableSet {τ : ℝ | u τ < q} := measurableSet_lt hum measurable_const
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hm] with τ₀ h hq κ hκ
  have hn : τ₀ ∉ {τ : ℝ | u τ < q} := fun h1 => absurd (show u τ₀ < q from h1) (not_lt.2 hq)
  rw [Set.indicator_of_notMem hn] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  filter_upwards [h2.eventually_lt_const (show 0 < κ / 2 by positivity), self_mem_nhdsWithin] with r h3 hr
  have hr : 0 < r := hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, Real.volume_real_closedBall hr.le, div_lt_iff₀ (by positivity),
    Set.inter_comm] at h3
  linarith
theorem excFewE {u : ℝ → ℝ} (hum : Measurable u) : S12.ExcFew u := by
  classical
  filter_upwards [ae_noCoincidence, ae_density' hum] with τ₀ g2 g3
  refine ⟨g2, fun ε hε => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u τ₀ - ε < u τ₀ by linarith)
  obtain ⟨r₁, hr₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (g3 q hq2.le (ε / 24) (by positivity))
  have hr₁ : 0 < r₁ := hr₁
  refine ⟨min (r₁ / 4) (1 / 100), by positivity, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N θr hD hN1 hN2 htilt => ?_⟩⟩
  have hρ2 : ρ ≤ r₁ / 4 := hρ1.trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 100 := hρ1.trans (min_le_right _ _)
  have hG : volume.real (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | u τ < q}) ≤ ε / 24 * (4 * ρ) := h1 (show 4 * ρ ∈ Set.Ioc 0 r₁ from ⟨by positivity, by linarith⟩)
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨t1, t2⟩ := turn_run H hρ (by linarith) hD a hN1
  have t3 : 5 * (N : ℝ) / H.D ≤ 5 * ρ := by
    rw [div_le_iff₀ hD0]
    linarith
  obtain ⟨k, hk⟩ := common_turn H hρ3 (by exact_mod_cast hN0) (t2.trans t3) htilt
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / √H.D := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhs : √H.D * h = 1 := by rw [hh, mul_one_div, div_self (by linarith)]
  have hhρ : h ≤ ρ := by
    rw [div_le_iff₀ hρ] at t1
    refine le_of_mul_le_mul_left ?_ (show 0 < √H.D by linarith)
    rw [hhs]
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = (Finset.Ico a (a + N)).filter fun j => ¬ ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u τ₀ - ε ≤ u τ := ⟨_, rfl⟩
  refine ⟨V, ?_, fun j hj1 hj2 hj => ?_⟩
  · have hcount := card_mul_le (f := fun j => H.α j - θr - k * (π / 3)) (V := V) (c := 3 * √H.D) hh0 (by positivity)
      (fun i _ j _ hij hd => count_short H hij (by rw [← hh]; linarith)) (G := Metric.closedBall τ₀ (4 * ρ) ∩ {τ | u τ < q})
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne (fun j hj τ hτ => by
        rw [hV, Finset.mem_filter, Finset.mem_Ico] at hj
        rw [Metric.mem_closedBall, Real.dist_eq] at hτ
        have b1 := abs_le.1 hτ
        have b2 := abs_le.1 (hk j hj.1.1 hj.1.2)
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, Real.dist_eq]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · by_contra hw
          have hw : (q : ℝ) ≤ u τ := not_lt.1 hw
          refine hj.2 ⟨τ, ?_, by linarith⟩
          have b3 : tiltDist τ (H.α j - θr) ≤ h := by
            have b4 := tiltDist_le_abs τ (H.α j - θr - k * (π / 3))
            have b5 := tiltDist_add_int (H.α j - θr - k * (π / 3)) τ k
            rw [sub_add_cancel] at b5
            rw [tiltDist_comm, b5, tiltDist_comm]
            exact b4.trans hτ
          rw [← hhs]
          exact mul_le_mul_of_nonneg_left b3 (Real.sqrt_nonneg _))
    have c1 : (V.card : ℝ) * h ≤ 3 * √H.D * (ε / 24 * (4 * ρ)) := hcount.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have c2 := mul_le_mul_of_nonneg_left c1 (Real.sqrt_nonneg H.D)
    have c3 : √H.D * ((V.card : ℝ) * h) = V.card := by
      rw [mul_left_comm, hhs, mul_one]
    have c4 : √H.D * (3 * √H.D * (ε / 24 * (4 * ρ))) = ε * (ρ / 2 * H.D) := by
      calc _ = √H.D ^ 2 * (ε * (ρ / 2)) := by ring
        _ = _ := by rw [q2]; ring
    rw [c3, c4] at c2
    exact c2.trans (mul_le_mul_of_nonneg_left hN1 hε.le)
  · by_contra hcon
    exact hj (by rw [hV]; exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj1, hj2⟩, hcon⟩)
end few
section run
open ShortRun ShortRun.As Rim E99Hoop.Price
variable {A : Finset R2d}
theorem no_badE {u : ℝ → ℝ} {H : RimData A} {ι σ ϑ η θr g m w₀ ε s Λ C B K r τ₀ N₀ : ℝ} {V V₁ V₂ : Finset ℤ} {a : ℤ} {N : ℕ} (hD : 0 < √H.D) (hη : 0 < η) (hs : 0 < s) (hC : 0 < C) (hsC : s * C ≤ Λ)
    (hΛ : 1 / s ≤ Λ) (hB : B = 1 + 4 * η / s) (hg1 : g < 1) (hε : 0 < ε) (hg : g = m - 3 * ε) (hm : m ≤ w₀) (hV₁ : V₁ ⊆ V) (hV₂ : V₂ ⊆ V) (hN₀ : 1 ≤ N₀) (hN₀s : N₀ ≤ s * √H.D) (hr : 4 * η / N₀ ≤ r / 2)
    (htilt : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ r / 2)
    (hexc : ∀ j, a ≤ j → j < a + N → j ∉ V₁ → ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w₀ - ε ≤ u τ)
    (hsharp : ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N → H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V₂)
    (hH : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : R2d), √H.D ≤ Λ * N' → (N' : ℝ) ≤ Λ * √H.D → H.turn a' N' ≤ K * N' / H.D → H.Clean ι ϑ a' N' →
      H.FitsStrip ι σ a' N' θ p → a' ≤ i → i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B → w₀ - ε ≤ u τ →
      (m - ε - ε) * N' ≤ H.cost ι a' N')
    (hT : ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → Λ * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' → Lg.Shorter H ι σ ϑ η θr g (N' / C) V a' N' → NotBad H ι g V a' N') :
    ∀ (N' : ℕ) (a' : ℤ), a ≤ a' → a' + N' ≤ a + N → s * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N' := by
  intro N'
  induction N' using Nat.strong_induction_on with
  | _ N' ih =>
  intro a' ha1 ha2 h1 hQ
  have hN := hN₀s.trans h1
  have hN1 : (1 : ℝ) ≤ N' := hN₀.trans hN
  have hN0 : (0 : ℝ) < N' := by linarith
  have hN1' : 1 ≤ N' := by exact_mod_cast hN1
  by_cases hall : ∀ j, a' ≤ j → j < a' + N' → j ∈ V
  · have h1 := share_full hall
    have h2 := cost_nonneg H ι a' N'
    unfold NotBad
    nlinarith
  push Not at hall
  obtain ⟨i, hi1, hi2, hiV⟩ := hall
  have hturn : H.turn a' N' ≤ K * N' / H.D := (hsharp a' N' hN1' ha1 ha2).resolve_right fun h => hiV (hV₂ (h i hi1 hi2))
  obtain ⟨θ, p, hfit, hθ⟩ := hQ.lat
  obtain ⟨τ, hτi, hwτ⟩ := hexc i (by omega) (by omega) fun h => hiV (hV₁ h)
  have hθr : tiltDist (H.α i - θ) (H.α i - θr) ≤ 4 * η / N' := by rwa [tiltDist_sub_left]
  have h4 : 4 * η / N' ≤ r / 2 := (div_le_div_of_nonneg_left (by positivity) (by linarith) hN).trans hr
  have hnear : tiltDist (H.α i - θ) τ₀ ≤ r := by
    have h5 := tiltDist_triangle (H.α i - θ) (H.α i - θr) τ₀
    have h6 := htilt i (by omega) (by omega)
    linarith
  have hττ : tiltDist τ (H.α i - θ) ≤ tiltDist τ (H.α i - θr) + 4 * η / N' := by
    have h5 := tiltDist_triangle τ (H.α i - θr) (H.α i - θ)
    rw [tiltDist_comm (H.α i - θr)] at h5
    linarith
  have hsh := share_nonneg V a' N'
  have hsD : √H.D ≤ 1 / s * N' := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_comm]
    exact h1
  by_cases h2 : (N' : ℝ) ≤ Λ * √H.D
  · have h3 : √H.D * (4 * η / N') ≤ 4 * η / s := by
      calc √H.D * (4 * η / N') ≤ 1 / s * N' * (4 * η / N') := mul_le_mul_of_nonneg_right hsD (by positivity)
        _ = 4 * η / s := by field_simp
    have h4 := hH a' N' i θ τ p (hsD.trans (mul_le_mul_of_nonneg_right hΛ hN0.le)) h2 hturn hQ.clean hfit hi1 hi2 hnear (by
      have h5 := mul_le_mul_of_nonneg_left hττ hD.le
      rw [mul_add] at h5
      rw [hB]
      linarith) hwτ
    unfold NotBad
    have h5 : g * N' < (m - ε - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  · have h2 := (not_le.1 h2).le
    refine hT a' N' ha1 ha2 h2 hQ fun a'' N'' h3 h4 h5 h6 h7 => ih N'' h5 a'' (by omega) (by omega) (le_trans ?_ h6) h7
    rw [le_div_iff₀ hC, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hsC hD.le).trans h2
set_option maxHeartbeats 1600000 in
theorem rimAll_of_parts {b : ℝ} {G u : ℝ → ℝ} (hu : Under u) (hb : 0 < b) (hb1 : 39 / 20 * b < 1) (hG : IsPrice b (39 / 20) G) (hFR : FirstRun) (hEF : S12.ExcFew u) (hSF : SharpFew) (hRL : Rim.RunLattice)
    (hBP : BlockPriceE G) (hLS : LongStepC b) : RimPriceE G u := by
  obtain ⟨σ₀, hσ₀, hFR⟩ := hFR
  obtain ⟨c₁, hc₁, hc₁1, hRL⟩ := hRL
  obtain ⟨CB, hBP⟩ := hBP
  obtain ⟨ι₀, hι₀, hLS⟩ := hLS
  intro A hA L i
  have hae : ∀ᵐ α : ℝ, NoCoincidence (L.tilt i α) ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
      ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
        (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ) →
        ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
          ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u (L.tilt i α) - ε ≤ u τ := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ) (π / 2 - L.θ i)).quasiMeasurePreserving.ae hEF
    filter_upwards [h1] with α h
    have h2 : L.tilt i α = α + (π / 2 - L.θ i) := by rw [HoopLimit.tilt]; ring
    rw [h2]
    exact h
  filter_upwards [hFR A hA L i, hae, L.a_lim] with α h1 h2 h3 hα
  obtain ⟨hnoc, h2⟩ := h2
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  by_contra hcon
  rw [not_le] at hcon
  set τ₀ := L.tilt i α with hτ₀
  set m := G (u τ₀) with hm
  have hm1 : m ≤ 39 / 20 * b := hG.top _
  have hm2 : m ≤ u τ₀ := hG.le_self (hu.nonneg _)
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ L.a α ≤ m - 20 * ε := ⟨(m - L.a α) / 20, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := hSF ε hε
  set C := |CB| + 1 with hC
  have hC1 : 1 ≤ C := by linarith [abs_nonneg CB]
  have hCB : CB ≤ C := by linarith [le_abs_self CB]
  obtain ⟨ι, hι, hι1, hι2, hι3, hι4⟩ : ∃ ι : ℝ, 0 < ι ∧ ι ≤ ι₀ ∧ ι ≤ 1 / 100 ∧ ι ≤ ε / 10 ∧ ι ≤ ε / (2 * C) :=
    ⟨min (min ι₀ (1 / 100)) (min (ε / 10) (ε / (2 * C))), lt_min (lt_min hι₀ (by norm_num)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ηB, hηB, hBP⟩ := hBP ι hι hι2
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧ η ≤ 1 / 200 ∧ η ≤ ηB ∧ η ≤ σ₀ ∧ η ≤ ι₀ ∧ η ≤ (ε / (2 * C)) ^ 2 :=
    ⟨min (min (1 / 200) (1 / 200)) (min (min ηB σ₀) (min ι₀ ((ε / (2 * C)) ^ 2))),
      lt_min (lt_min (by norm_num) (by norm_num)) (lt_min (lt_min hηB hσ₀) (lt_min hι₀ (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsq : √η ≤ ε / (2 * C) := (Real.sqrt_le_sqrt hη6).trans (by rw [Real.sqrt_sq (by positivity)])
  have herr : ∀ C' : ℝ, C' ≤ C → C' * (ι + √η) ≤ ε := by
    intro C' hC'
    calc C' * (ι + √η) ≤ C * (ι + √η) := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ C * (ε / (2 * C) + ε / (2 * C)) := mul_le_mul_of_nonneg_left (add_le_add hι4 hsq) (by linarith)
      _ = ε := by field_simp; ring
  have hη7 : η < 1 / 100 := by linarith
  obtain ⟨ϑR, hϑR, NR, hRL⟩ := hRL ι hι hι2 η hη hη7
  obtain ⟨rB, hrB, ϑB, hϑB, hBP⟩ := hBP η hη hη3 τ₀ hnoc
  set σ := c₁ * ι * η with hσ
  have hσ1 : 0 < σ := by positivity
  have hσ2 : σ ≤ ι * η := by rw [hσ, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc₁1
  have hση : σ ≤ η := hσ2.trans (mul_le_of_le_one_left hη.le (by linarith))
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2, hϑ3⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑR ∧ ϑ ≤ ϑB ∧ ϑ ≤ ι * b / 8 :=
    ⟨min (min ϑR ϑB) (ι * b / 8), lt_min (lt_min hϑR hϑB) (by positivity), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨N₀, hN₀1, hN₀2, hN₀3, hN₀4⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ NR ≤ N₀ ∧ 0 ≤ N₀ ∧ 8 * η / rB ≤ N₀ :=
    ⟨max (max 1 NR) (max 0 (8 * η / rB)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hU : Unique ι σ η N₀ := fun A' H a N hN hN' θ θ' p p' hθ hθ' => (hRL A' H a N (hN₀2.trans hN) hN').2 θ θ' p p' hθ hθ'
  obtain ⟨ΛL, CL, hCL, ρL, hρL, DL, hLS⟩ := hLS ι hι hι1 η σ ϑ N₀ hη hη7 hσ1 (hση.trans hη5) hϑ hϑ3 hU
  obtain ⟨Λ, hΛ1, hΛ2, hΛ3⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ ΛL ≤ Λ ∧ CL ≤ Λ := ⟨max 1 (max ΛL CL), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Λ / CL := ⟨_, rfl⟩
  have hsC : s * CL = Λ := by rw [hs, div_mul_cancel₀ _ hCL.ne']
  have hs1 : 1 ≤ s := by rwa [hs, one_le_div hCL]
  have hs0 : 0 < s := by linarith
  obtain ⟨DB, hBP⟩ := hBP K Λ (1 + 4 * η / s)
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 hα ι σ ϑ N₀ hι hι2 hσ1 (hση.trans hη4) hϑ
    (fun A' H a N hN hN' hcl => (hRL A' H a N (hN₀2.trans hN) hN').1 (clean_mono hcl hϑ1)) ε hε
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 ε hε
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρL ∧ ρ ≤ 1 / 1000 ∧ ρ ≤ rB / 6 :=
    ⟨min (min ρ₁ ρ₂) (min (min ρL (1 / 1000)) (rB / 6)), lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min hρL (by norm_num)) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨De, h2⟩ := h2 ρ hρ hρ2
  obtain ⟨Ds, hK⟩ := hK ρ hρ (by linarith)
  have hev := hA.diam.eventually_ge_atTop (max (max (max De Ds) (max DL DB)) (max (N₀ ^ 2) ((2 * s / ρ) ^ 2)))
  obtain ⟨n, ⟨H, a, N, θr, p, hN1, hN2, hcl, hfit, hcost, htilt⟩, hD⟩ := ((h1 ρ hρ hρ1).and hev).exists
  have hD : max (max (max De Ds) (max DL DB)) (max (N₀ ^ 2) ((2 * s / ρ) ^ 2)) ≤ H.D := hD
  have hDe : De ≤ H.D := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDs : Ds ≤ H.D := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDL : DL ≤ H.D := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDB : DB ≤ H.D := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hD0 : 0 < H.D := by have := H.big; rw [RimData.D]; linarith
  have hsD : 0 < √H.D := Real.sqrt_pos.2 hD0
  have hN₀D : N₀ ≤ s * √H.D := (Real.le_sqrt_of_sq_le (((le_max_left _ _).trans (le_max_right _ _)).trans hD)).trans (le_mul_of_one_le_left hsD.le hs1)
  have hDN : s * √H.D ≤ N := by
    have h4 : 2 * s / ρ ≤ √H.D := Real.le_sqrt_of_sq_le (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
    rw [div_le_iff₀ hρ] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hsD.le
    rw [show √H.D * ρ * √H.D = ρ * (√H.D * √H.D) by ring, Real.mul_self_sqrt hD0.le] at h5
    linarith
  obtain ⟨V₁, hV₁, hexc⟩ := h2 (A n) H a N θr hDe hN1 hN2 htilt
  obtain ⟨V₂, hV₂, hsharp⟩ := hK (A n) H a N hDs hN1 hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := hN2.trans (by have := mul_le_mul_of_nonneg_right hρ4 hD0.le; linarith)
  have key := no_badE (u := u) (H := H) (w₀ := u τ₀) (ι := ι) (σ := σ) (ϑ := ϑ) (η := η) (θr := θr) (g := m - 3 * ε) (m := m) (ε := ε) (s := s) (Λ := Λ) (C := CL)
    (B := 1 + 4 * η / s) (K := K) (r := rB) (τ₀ := τ₀) (N₀ := N₀) (V := V₁ ∪ V₂) (V₁ := V₁) (V₂ := V₂) (a := a) (N := N) hsD hη hs0 hCL hsC.le (((div_le_one hs0).2 hs1).trans hΛ1) rfl
    (by linarith) hε rfl hm2 Finset.subset_union_left Finset.subset_union_right hN₀1 hN₀D
    (by
      rw [div_le_iff₀ hrB] at hN₀4
      rw [div_le_iff₀ (by linarith)]
      linarith)
    (fun j h4 h5 => (htilt j h4 h5).trans (by linarith))
    (fun j h4 h5 h6 => by
      obtain ⟨τ, h7, h8⟩ := hexc j h4 h5 h6
      exact ⟨τ, h7, h8⟩)
    hsharp
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 => by
      have h15 := hBP (A n) H a' N' i θ τ (u τ) p hDB h4 h5 h6 (clean_mono h7 hϑ2) (fitsStrip_mono h8 hσ2) h9 h10 h11 h13 (hu.nonneg τ) (hu.half τ) (hu.le τ)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h15
      have h16 : m - ε ≤ G (u τ) := by
        have h17 := hG.mono _ _ h14
        have h18 := hG.lip _ _ (show u τ₀ - ε ≤ u τ₀ by linarith)
        linarith
      linarith [herr CB hCB])
    (fun a' N' h4 h5 h6 h7 h8 => by
      have h9 : (N' : ℝ) ≤ N := by
        have : (N' : ℤ) ≤ N := by omega
        exact_mod_cast this
      exact hLS (A n) H (m - 3 * ε) θr (V₁ ∪ V₂) a' N' (by linarith) (by linarith) hDL ((mul_le_mul_of_nonneg_right hΛ2 hsD.le).trans h6)
        (h9.trans (hN2.trans (mul_le_mul_of_nonneg_right hρ3 hD0.le))) h7 h8)
  have hQ : Right H ι σ ϑ η θr a N := ⟨hcl, θr, p, hfit, by rw [tiltDist_self]; positivity⟩
  have hbad := key N a le_rfl le_rfl hDN hQ
  unfold NotBad at hbad
  have h4 : share (V₁ ∪ V₂) a N ≤ 2 * ε * N := by
    refine (share_le _ _ _).trans ?_
    have h5 : ((V₁ ∪ V₂).card : ℝ) ≤ V₁.card + V₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have h5 : L.a α * (1 + 10 * ι) + ε ≤ m - 18 * ε := by
    have h6 : L.a α * (10 * ι) ≤ 1 * ε := mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN0.le
  have h7 : 0 < ε * N := mul_pos hε hN0
  nlinarith
theorem rimAll {b : ℝ} {G u : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b (39 / 20) G) (hw : ExistsWave b) (hu : Under u) : RimPriceE G u :=
  have hs := S12.rimSlab_of S12.rimFlat
  rimAll_of_parts hu hb (by linarith) hG firstRun (excFewE hu.meas) sharpFew Rim.runLattice
    (blockPriceE hb hb2 hG hw (S12.rimOwn_of hs)) (longStepC hb hw)
end run
end
end E99Hoop.Slim.S06
end

section -- E99Hoop.Slim.S06.RootD
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Slim.S06.D
noncomputable section
structure Num (b c F θ ρ : ℝ) : Prop where
  hb : 19 / 100 ≤ b
  hb2 : b ≤ 1 / 2
  hc : 0 < c
  hc2 : c ≤ 1 / 2
  hcb : 4 / 3 * c ^ 2 ≤ (2 * b) ^ 2
  hF : c < F
  h0 : 0 ≤ θ
  h1 : θ ≤ 1
  pull : Pull (2 * b) F (F - (1 - θ) * (F - c))
  top : F - (1 - θ) * (F - c) ≤ 39 / 20 * b
  hρ : 0 ≤ ρ
  num : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) ^ 2 + (θ + 2 * ((1 - θ) * z)) ^ 2 ≤ ρ ^ 2 ∧
    (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) ^ 2 + 1 ≤ ρ ^ 2
  lt : ρ * (F - c) < b
def ovr (c F τ : ℝ) : ℝ := max (min (w τ) F - c) 0
def flr (c τ : ℝ) : ℝ := if 0 < tiltDist τ 0 then max (w τ) c else 0
theorem w_half (τ : ℝ) : w τ ≤ 1 / 2 :=
  (wallBasics_holds.2 τ).2.trans (by linarith [Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ≤ 2 ∧ (3 : ℝ) ≤ 2 ^ 2)])
theorem under_flr {c : ℝ} (h2 : c ≤ 1 / 2) (hr : S12.RowWave c) : Under (flr c) where
  meas := Measurable.ite (measurableSet_lt measurable_const (continuous_tiltDist 0).measurable) (wallBasics_holds.1.max measurable_const) measurable_const
  nonneg τ := by
    unfold flr
    split_ifs
    exacts [(w_nonneg τ).trans (le_max_left _ _), le_rfl]
  half τ := by
    unfold flr
    split_ifs
    exacts [max_le (w_half τ) h2, by norm_num]
  le τ := by
    unfold flr
    split_ifs with h
    exacts [max_le (w_le_eRim τ) (S12.eRim_ge (S12.wallWindow_of S12.skinCount) hr h), (w_nonneg τ).trans (w_le_eRim τ)]
variable {A : ℕ → Finset R2d}
def Keep (L : HoopLimit A) : Prop :=
  ∀ (i : L.ι) (S : Set ℝ), MeasurableSet S → S ⊆ L.K i → L.mass ≤ (∫ α in turn ∩ S, L.a α) + ∫ α in turn \ S, w (L.tilt i α)
theorem ae_tilt_ne (L : HoopLimit A) (i : L.ι) (β : ℝ) : ∀ᵐ α, tiltDist (L.tilt i α) β ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (((countable_tiltDist_zero β).preimage (f := L.tilt i) fun a b hab => by
    simp only [HoopLimit.tilt] at hab
    linarith).measure_zero volume)
theorem int_w (L : HoopLimit A) (i : L.ι) : IntegrableOn (fun α => w (L.tilt i α)) turn volume :=
  integrableOn_bdd (L := 1 / 2) (wallBasics_holds.1.comp ((measurable_id.add_const _).sub_const _)) (fun x => abs_le.2 ⟨(by linarith [w_nonneg (L.tilt i x)] : -(1 / 2) ≤ w (L.tilt i x)), w_half _⟩) subset_rfl
def countData {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hX : FluxBound b)
    (hE : Keep L) : CountData b θ (ovr c F) where
  ι := L.ι
  countable := L.countable
  K := L.K
  K_meas := (hT A hA L).1
  K_per := fun i x => by
    show HasTrace _ _ ↔ HasTrace _ _
    unfold HasTrace
    rw [e_add_two_pi]
  K_disj := fun i j hij => Set.disjoint_left.2 fun α h1 h2 => not_two_traces (L.disj hij) α h1 h2
  K_cover := (hT A hA L).2
  t := fun i => π / 2 - L.θ i
  a := fun α => L.a α - c
  a_int := (rimMass A L).1.sub (integrableOn_const measure_Ioc_lt_top.ne)
  lam := L.inner / b
  lam_nonneg := div_nonneg measureReal_nonneg (by linarith [N.hb])
  mass := L.mass - ∫ _ in turn, c
  floor := by
    have := (rimMass A L).2
    rw [mul_div_cancel₀ _ (by linarith [N.hb] : b ≠ 0), integral_sub (rimMass A L).1 (integrableOn_const measure_Ioc_lt_top.ne)]
    linarith
  keep := fun i S hS hSK => by
    have h := hE i S hS hSK
    have i0 : IntegrableOn (fun _ => c) turn volume := integrableOn_const measure_Ioc_lt_top.ne
    have i1 := i0.mono_set (Set.sdiff_subset (s := turn) (t := S))
    have h1 := integral_inter_add_sdiff hS i0
    have hm : Measurable fun α => ovr c F (α + (π / 2 - L.θ i)) := (((wallBasics_holds.1.min measurable_const).sub_const c).max measurable_const).comp (measurable_add_const _)
    have i2 : IntegrableOn (fun α => ovr c F (α + (π / 2 - L.θ i))) (turn \ S) volume := integrableOn_bdd (L := F - c) hm (fun x => by
      unfold ovr
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_sub_right (min_le_right _ _) c) (sub_nonneg.2 N.hF.le)) Set.sdiff_subset
    have h2 : ∫ α in turn \ S, w (L.tilt i α) ≤ ∫ α in turn \ S, (c + ovr c F (α + (π / 2 - L.θ i))) := by
      refine setIntegral_mono_ae ((int_w L i).mono_set Set.sdiff_subset) (i1.add i2) ?_
      filter_upwards [(measurePreserving_add_right volume (π / 2 - L.θ i)).quasiMeasurePreserving.ae hC] with α hα
      show w (L.tilt i α) ≤ c + ovr c F (α + (π / 2 - L.θ i))
      rw [HoopLimit.tilt, add_sub_assoc, ovr, min_eq_left hα]
      linarith [le_max_left (w (α + (π / 2 - L.θ i)) - c) 0]
    rw [integral_add i1 i2] at h2
    rw [integral_sub ((rimMass A L).1.mono_set Set.inter_subset_left) (i0.mono_set Set.inter_subset_left)]
    linarith
  rim := fun i => by
    have hG : IsPrice b (39 / 20) (pl c F (1 - θ)) := isPrice_pl N.hc N.hcb N.hF (sub_nonneg.2 N.h1) (by linarith [N.h0]) N.pull N.top
    filter_upwards [rimAll (by linarith [N.hb]) N.hb2 hG hw (under_flr N.hc2 hr) A hA L i, ae_tilt_ne L i 0] with α h1 h2 hα
    have h3 := h1 hα
    rw [flr, if_pos (lt_of_le_of_ne (tiltDist_nonneg _ _) h2.symm), HoopLimit.tilt, add_sub_assoc, pl] at h3
    rw [ovr]
    rcases le_total (w (α + (π / 2 - L.θ i))) c with h4 | h4
    · rw [max_eq_right h4, min_eq_left N.hF.le, sub_self, max_self] at h3
      rw [max_eq_right (by linarith [min_le_left (w (α + (π / 2 - L.θ i))) F])]
      linarith
    · have h5 := sub_nonneg.2 (le_min h4 N.hF.le)
      rw [max_eq_left h4, max_eq_left h5] at h3
      rw [max_eq_left h5]
      linarith
  flux := fun ψ Λ κ h1 h2 => hX A hA L ψ Λ κ h1 h2
theorem one_class {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hX : FluxBound b)
    (hE : Keep L) : ∃ i, ∀ᵐ α ∂(volume.restrict turn), α ∈ L.K i := by
  have hV := sub_pos.2 N.hF
  obtain ⟨i, hi⟩ := (countData N hw hr hC hA L hT hX hE).one_class (((wallBasics_holds.1.min measurable_const).sub_const c).max measurable_const)
    (fun x => le_max_right _ _) (fun x => max_le (sub_le_sub_right (min_le_right _ _) c) hV.le) (fun x => by rw [ovr, w_periodic x, ovr]) hV N.h0 N.h1 N.num N.hρ N.lt
  refine ⟨i, ?_⟩
  have h1 := (countData N hw hr hC hA L hT hX hE).len_compl i
  rw [hi, sub_self, measureReal_eq_zero_iff ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne] at h1
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun α hα => ?_) h1
  rw [Set.mem_ofPred_eq, Classical.not_imp] at hα
  exact ⟨hα.2, hα.1⟩
theorem rim30 {b : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 1 / 2) (hw : ExistsWave b) : RimPrice30 := by
  intro A hA L ε hε
  have hb0 : 0 < b := by linarith
  have hup := Box.Fin.cStar_le
  have hlow := star hb0 hw
  have h1 := lt_min hε hb0
  have h2 := min_le_right ε b
  obtain ⟨x₀, hx₀, h⟩ := eAt30 hb hw (min ε b) h1
  refine ⟨x₀, hx₀, fun i => ?_⟩
  have hu : Under fun τ => if tiltDist τ (π / 6) ≤ x₀ then cStar - min ε b else 0 :=
    ⟨Measurable.ite (measurableSet_le (continuous_tiltDist _).measurable measurable_const) measurable_const measurable_const, fun τ => by split_ifs <;> linarith,
      fun τ => by split_ifs <;> linarith, fun τ => by
        split_ifs with h3
        · obtain ⟨x, k, h4, h5⟩ := exists_offset τ (π / 6)
          rw [h4, eRim_periodic.int_mul k]
          exact h x (h5 ▸ h3)
        · exact (w_nonneg τ).trans (w_le_eRim τ)⟩
  have hG : IsPrice b (39 / 20) (pl (1.7 * b) (1.71 * b) 0) := by
    refine isPrice_pl (by positivity) (by nlinarith [sq_nonneg b]) (by linarith) le_rfl zero_le_one (fun t t0 t1 => ⟨0, le_rfl, zero_le_one, by linarith, ?_⟩) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ t0 t1 : t ^ 2 ≤ 1) (sq_nonneg b), sq_nonneg b]
  filter_upwards [rimAll hb0 hb2 hG hw hu A hA L i] with α h3 h4 h5
  have h6 := h3 h4
  simp only [if_pos h5, pl, zero_mul, sub_zero] at h6
  rw [min_eq_left (by linarith)] at h6
  linarith [min_le_left ε b]
theorem last_step (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hE : Keep L) (hG : RimPrice30) (hN : WallNear30Half) (hc : C0 < cStar) (i : L.ι)
    (hi : ∀ᵐ α ∂(volume.restrict turn), α ∈ L.K i) : False := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (cStar - C0) ^ 2 / 2 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    have := sub_pos.2 hc
    rw [hγ]
    positivity
  obtain ⟨x₀, hx₀, hG⟩ := hG A hA L (γ / 4) (by positivity)
  obtain ⟨x₁, hx₁, hN⟩ := hN (γ / 4) (by positivity)
  have hNo : IsOpen {α | tiltDist (L.tilt i α) (π / 6) < min x₀ x₁} :=
    isOpen_lt ((continuous_tiltDist _).comp ((continuous_id.add continuous_const).sub continuous_const)) continuous_const
  have hSm := ((hT A hA L).1 i).diff hNo.measurableSet
  have h1 := hE i _ hSm Set.sdiff_subset
  obtain ⟨hai, h2⟩ := rimMass A L
  have h0 : 0 ≤ L.inner := measureReal_nonneg
  have h3 := integral_inter_add_sdiff hSm hai
  set E := turn \ (L.K i \ {α | tiltDist (L.tilt i α) (π / 6) < min x₀ x₁})
  have hEt : E ⊆ turn := Set.sdiff_subset
  have hEf : volume E ≠ ⊤ := ((measure_mono hEt).trans_lt measure_Ioc_lt_top).ne
  have h8 : ∫ _ in E, γ / 2 ≤ ∫ α in E, (L.a α - w (L.tilt i α)) := by
    refine integral_mono_ae (integrableOn_const hEf) ((hai.sub (int_w L i)).mono_set hEt) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.diff hSm), ae_restrict_of_ae_restrict_of_subset hEt hi, ae_restrict_of_ae (ae_tilt_ne L i (π / 6)), ae_restrict_of_ae (hG i)]
      with α hα hK hne hGα
    have hlt : tiltDist (L.tilt i α) (π / 6) < min x₀ x₁ := by
      by_contra hge
      exact hα.2 ⟨hK, hge⟩
    have h6 := hGα hK (hlt.le.trans (min_le_left _ _))
    obtain ⟨x, k, hx, hxd⟩ := exists_offset (L.tilt i α) (π / 6)
    have h7 := hN x (by rw [← hxd]; exact lt_of_le_of_ne (tiltDist_nonneg _ _) hne.symm) (by rw [← hxd]; exact hlt.le.trans (min_le_right _ _))
    rw [← w_add_int _ k, ← hx] at h7
    show γ / 2 ≤ L.a α - w (L.tilt i α)
    linarith
  rw [setIntegral_const, smul_eq_mul, integral_sub (hai.mono_set hEt) ((int_w L i).mono_set hEt)] at h8
  have h9 : 0 < volume.real E := by
    have hp3 : (0 : ℝ) < π / 3 := by positivity
    have h10 := toIocMod_mem_Ioc hp3 0 (π / 6 - π / 2 + L.θ i)
    refine ENNReal.toReal_pos (((isOpen_Ioo.inter hNo).measure_pos volume ⟨toIocMod hp3 0 (π / 6 - π / 2 + L.θ i), ⟨h10.1, ?_⟩, ?_⟩).trans_le
      (measure_mono fun α hα => (⟨Set.Ioo_subset_Ioc_self hα.1, fun h => h.2 hα.2⟩ : α ∈ E))).ne' hEf
    · show _ < 2 * π
      linarith [h10.2, Real.pi_pos]
    · have h11 : L.tilt i (toIocMod hp3 0 (π / 6 - π / 2 + L.θ i)) = π / 6 + ((-toIocDiv hp3 0 (π / 6 - π / 2 + L.θ i) : ℤ) : ℝ) * (π / 3) := by
        rw [HoopLimit.tilt, toIocMod, zsmul_eq_mul]
        push_cast
        ring
      rw [Set.mem_ofPred_eq, h11, tiltDist_add_int, tiltDist_self]
      exact lt_min hx₀ hx₁
  linarith [mul_pos h9 (half_pos hγ0)]
theorem hoopBounded_of {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) : HoopBounded := by
  by_contra hne
  unfold HoopBounded at hne
  push Not at hne
  choose n A h1 h2 h3 using fun j : ℕ => hne (j : ℝ)
  have hA : HoopSeq A := by
    refine ⟨fun j => ?_, h2, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop⟩
    have h4 : (A j).card = n j := (h1 j).isOptimal.1
    rw [h4]
    exact h1 j
  have hb0 : 0 < b := by linarith [N.hb]
  obtain ⟨φ, hφ, ⟨L⟩⟩ := limitExists oneLatticeDisk_large latticeUnique A hA
  have hA' : HoopSeq (A ∘ φ) := ⟨fun j => hA.opt _, fun j => hA.bare _, hA.diam.comp hφ.tendsto_atTop⟩
  have hI := classesIso oneLatticeDisk_large latticeUnique
  have hT := traceParts_of_cover (traceCover_of hI)
  have hc : C0 < cStar := by linarith [C0_lt, star hb0 hw, N.hb]
  have hE : Keep L := exchange_holds _ hA' L
  obtain ⟨i, hi⟩ := one_class N hw hr hC hA' L hT (fluxBound_of hb0 hI (pairPrice_of_wave hb0 hw)) hE
  exact last_step hA' L hT hE (rim30 N.hb N.hb2 hw) (wallNear30 wallPacking hc.le).half hc i hi
theorem erdos_99_of_num {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) : Erdos99.erdos_99_prop :=
  Erdos99Lean.erdos_99_of_halves (section1_of_parts oneLargeCell Corner.commonCorner Close.hoopOfCommonCorner) (hoopBounded_of N hw hr hC)
theorem pull_num {b : ℝ} (hb : 0 < b) : Pull (2 * b) (1.976 * b) (1.976 * b - 0.0413 * b) := by
  intro t t0 t1
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - t := ⟨_, rfl⟩
  have ht : t = 1 - u := by rw [hu]; ring
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  rcases le_total u 0.0836 with h | h
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [← hu]
      nlinarith [mul_le_mul_of_nonneg_left h hb.le]
    · have h2 : (1 + t ^ 2 / 3) * (1 - 1 / 2 + (1 / 2) ^ 2) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1.976 * b)), sq_nonneg b]
  · have hu0 : 0 < u := by linarith
    have hs : 0.0418 / u * u = 0.0418 := div_mul_cancel₀ _ hu0.ne'
    refine ⟨0.0418 / u, by positivity, by rw [div_le_one hu0]; linarith, ?_, ?_⟩
    · rw [← hu, hs]
      linarith
    · have k1 := mul_nonneg (sq_nonneg (u - 0.29)) (sub_nonneg.2 h)
      have key : 1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 * u + 0.0418 ^ 2)) ≤ 4 * u ^ 2 := by
        rw [ht]
        nlinarith [sq_nonneg (u - 0.29), mul_nonneg k1 hu1]
      refine le_of_mul_le_mul_right ?_ (pow_pos hu0 2)
      calc (1.976 * b) ^ 2 * ((1 + t ^ 2 / 3) * (1 - 0.0418 / u + (0.0418 / u) ^ 2)) * u ^ 2
          = b ^ 2 * (1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 / u * u * u + (0.0418 / u * u) ^ 2))) := by ring
        _ = b ^ 2 * (1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 * u + 0.0418 ^ 2))) := by rw [hs]
        _ ≤ b ^ 2 * (4 * u ^ 2) := mul_le_mul_of_nonneg_left key (sq_nonneg b)
        _ = (2 * b) ^ 2 * u ^ 2 := by ring
theorem num_of {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) : Num b c (c + 0.9407 * b) (8994 / 9407) 1.063 where
  hb := hb
  hb2 := by linarith
  hc := by linarith
  hc2 := by linarith
  hcb := by nlinarith
  hF := by linarith
  h0 := by norm_num
  h1 := by norm_num
  pull := by
    have h := (pull_num (by linarith : 0 < b)).shift (δ := 1.0353 * b - c) (by linarith) (by linarith)
    rw [show c + 0.9407 * b - (1 - 8994 / 9407) * (c + 0.9407 * b - c) = 1.976 * b - 0.0413 * b - (1.0353 * b - c) by ring, show c + 0.9407 * b = 1.976 * b - (1.0353 * b - c) by ring]
    exact h
  top := by linarith
  hρ := by norm_num
  num z h0 h1 := by
    have h2 := sub_nonneg.2 h1
    have a1 := mul_nonneg (sq_nonneg (z - 0.717)) h2
    have b2 := mul_nonneg (mul_nonneg (sq_nonneg (z - 1 / 2)) h2) h0
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (z - 0.717)) h0, mul_nonneg a1 h0]
    · nlinarith [sq_nonneg (z - 1 / 2)]
  lt := by linarith
theorem erdos_99_of_waves {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) (hw : ExistsWave b) (hr : S12.RowWave c)
    (hC : ∀ᵐ τ, w τ ≤ c + 0.9407 * b) : Erdos99.erdos_99_prop :=
  erdos_99_of_num (num_of hb hb2 hbc hc) hw hr hC
end
end E99Hoop.Slim.S06.D
end

section -- E99Hoop.Slim.S08.New.RootB
namespace E99Hoop.Slim.S08
theorem erdos_99_of_floors {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) (h : 0.3843 ≤ c + 0.9407 * b)
    (hw : ExistsWave b) (hr : S12.RowWave c) : Erdos99.erdos_99_prop :=
  S06.D.erdos_99_of_waves hb hb2 hbc hc hw hr (w_le.mono fun _ h' => h'.trans h)
theorem erdos_99_of_existsWave_1945 (hw : ExistsWave 0.1945) (hr : S12.RowWave 0.20134) : Erdos99.erdos_99_prop :=
  erdos_99_of_floors (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hr
end E99Hoop.Slim.S08
end

section -- E99Hoop.Slim.S02.End198B
open Real MeasureTheory E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S02.End198
theorem erdos_99_of_two (h : Waves198.Two) (hC : ∀ᵐ τ : ℝ, w τ ≤ 0.391248) : Erdos99.erdos_99_prop :=
  S06.D.erdos_99_of_waves (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2 (hC.mono fun _ h => h.trans (by norm_num))
theorem erdos_99_of_dataM198 {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') (hC : ∀ᵐ τ : ℝ, w τ ≤ 0.391248) : Erdos99.erdos_99_prop :=
  erdos_99_of_two (Waves198.two_of_data cR cA) hC
theorem walls198 : ∀ᵐ τ : ℝ, w τ ≤ 0.391248 := S08.w_le.mono fun _ h => h.trans (by norm_num)
theorem erdos_99_of_certs198 (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : Erdos99.erdos_99_prop :=
  erdos_99_of_two (Waves198.two_of_sorted hR hA) walls198
theorem erdos_99_of_data198B {L : List (List (List S04.PanE))} {M : List Bool} {w₁ : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w₁ Tr R)
    {L₁ L₂ : List (List (List S04.PanE))} {M₁ M₂ : List Bool} {w₂ : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w₂ Tr' R') : Erdos99.erdos_99_prop := erdos_99_of_dataM198 cR cA walls198
end E99Hoop.Slim.S02.End198
end

section -- E99Hoop.Slim.W6.LevL
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
set_option maxRecDepth 1000000 in
def LR : List (List (List PanE)) := [
  low (R000), low (R001), low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]), pick R002 [4], low (R003), low (R004), low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), pick R005 [10], low (R006), low (R007), low (R008), low (R009),
  low (pick R010 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), pick R011 [10, 11], low (R012), low (R013), low (R014), low (R015), low (R016), low (R017), low (R018), low (R019), low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]),
  pick R020 [6], low (R021), low (R022), low (R023), low (R024), low (R025), low (R026), low (R027), low (R028), low (pick R029 [0, 1]), pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], R030,
  low (R031), low (pick R032 [4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), pick R032 [0, 1, 2, 3], low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]), pick R033 [11], low (pick R034 [0, 1, 3, 5, 6, 7]), low (R035), low (R036), low (R037), low (pick R038 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12]), pick R038 [5, 10], low (R039),
  low (pick R040 [0, 2, 3, 4, 6, 7, 9, 10]), pick R040 [1, 5, 8, 11], low (pick R041 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), pick R041 [6], low (R042), low (R043), low (pick R044 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), low (R045), low (R047), low (R048), low (R049), low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13]),
  pick R050 [6, 7], low (R051), low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]), pick R052 [5], low (R053), low (R054), low (pick R055 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), low (R056), low (R057), low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), low (R060),
  low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14]), pick R061 [1, 9, 10], low (R062), R065, R066, R067, pick R068 [0, 1, 2, 3, 4], pick R069 [5, 6, 7], pick R071 [0, 1, 2, 7, 8], R072, R073, pick R076 [0, 1],
  pick R077 [1, 2], pick R078 [0], pick R079 [0], pick R080 [7], pick R081 [2], pick R082 [5], pick R083 [0, 3], low (R084), R085, low (R086), low (pick R087 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14]), pick R087 [7, 8, 9]]
set_option maxRecDepth 1000000 in
def LA : List (List (List PanE) × Bool) := [
  (low (A000), false), (low (A001), false), (low (A002), false), (low (A003), false), (low (A004), false), (low (A005), false), (low (A006), false), (low (A007), false), (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]), false), (pick A008 [11, 12], false), (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (pick A010 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), false),
  (pick A010 [1, 2], false), (low (A011), false), (low (A012), false), (low (A013), false), (low (A014), false), (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), false), (pick A015 [6], false), (low (A016), false), (low (pick A017 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]), false), (pick A017 [14], false), (low (A018), false), (A019, false),
  (low (A020), false), (low (A021), false), (A022, true), (A023, true), (A024, false), (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], true), (A026, true), (A027, true), (A028, true), (A029, true), (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (pick A030 [12, 13, 14], false),
  (low (A031), false), (low (pick A032 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A033), false), (low (A034), false), (low (A035), false), (low (A036), false), (low (pick A037 [1, 2, 3, 4]), false), (A038, true), (low (A039), false), (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), false), (pick A040 [0], false), (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]), false),
  (pick A041 [11, 12], false), (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), false), (pick A042 [12], false), (A043, true), (A044, true), (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13]), false), (pick A045 [10], false), (A046, true), (A047, true), (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A048 [5, 6], false), (A049, true),
  (low (A050), false), (A051, true), (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], true), (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (low (A054), false), (A055, true), (A056, true), (A057, true), (A058, true), (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A059 [3], false), (low (A060), false),
  (low (A061), false), (A062, true), (low (pick A063 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (pick A063 [1], false), (low (A064), false), (A065, true), (A066, true), (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14], true), (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]), false), (low (A069), false), (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], true), (low (A071), false),
  (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], true), (low (A073), false), (A074, true), (A075, true), (A076, false), (low (pick A077 [0]), false), (pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], false), (low (pick A078 [11]), false), (pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], false), (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]), false), (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), false), (pick A080 [13, 14], false),
  (low (pick A081 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A082), false), (low (A083), false), (low (A084), false), (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]), false), (low (A086), false), (low (A087), false), (low (A088), false), (low (A089), false), (A090, true), (low (A091), false), (A092, true),
  (low (pick A093 [1, 2, 3, 4, 5]), false), (A094, true), (A095, true), (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8], true), (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]), false), (pick A097 [6], false), (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), false), (A099, true), (A100, true), (A101, true), (low (A102), false), (low (pick A103 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]), false),
  (pick A103 [4], false), (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]), false), (low (A105), false), (low (pick A106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), false), (A107, true), (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9], true), (A109, true), (A110, true), (A112, true), (pick A113 [2, 3, 4, 5, 6, 7, 8], true), (A116, true), (A117, true),
  (pick A118 [4], true), (A119, true), (A120, true), (pick A121 [0, 1, 2], true), (A122, true), (A123, true), (A124, true), (A125, true), (A126, true), (A127, true), (A129, true), (pick A130 [0, 3], true),
  (pick A131 [0, 1], true), (pick A132 [2], true), (A133, true), (pick A134 [0], true), (pick A135 [2], true), (pick A136 [3], true), (pick A138 [2], true), (pick A139 [0], true), (A141, true), (pick A142 [0, 2], true), (pick A144 [3], true), (A145, true)]
set_option maxRecDepth 1000000 in
def LevU (T : List IntWave) (b : Bool) (c : List (List PanE)) : Prop :=
  if b = true then ∀ lev ∈ c, HoldL s32 32 T (lev.map PanE.p) else ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)
set_option maxRecDepth 1000000 in
noncomputable def errsU (cn : KConst) (K₁ K₂ : Tip5.TipK) (c : List (List PanE)) : Bool :=
  errsB cn c.flatten || (errsTB cn K₁ c.flatten || errsTB cn K₂ c.flatten)
set_option maxRecDepth 1000000 in
theorem errsU_iff {cn : KConst} {K₁ K₂ : Tip5.TipK} {c : List (List PanE)} (h : errsU cn K₁ K₂ c = true) :
    errsB cn c.flatten = true ∨ errsTB cn K₁ c.flatten = true ∨ errsTB cn K₂ c.flatten = true := by
  unfold errsU at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact Or.inl h
  · exact Or.inr ((Bool.or_eq_true _ _).mp h)
set_option maxRecDepth 1000000 in
theorem errs_R : LR.all (errsU kR15N24 Tip5.kRunit Tip5.kRzero) = true := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def errsM (x : List (List PanE) × Bool) : Bool :=
  match x.2 with
  | false => errsB kA15N24 x.1.flatten
  | true => errsU kA15N32 Tip5.kAunit Tip5.kAzero x.1
set_option maxRecDepth 1000000 in
theorem errs_A : LA.all errsM = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem recs_R : CovLR.recs = recsJ LR := recsJ_of (by decide +kernel)
set_option maxRecDepth 1000000 in
theorem recs_A : CovLA.recs = recsJ (LA.map Prod.fst) := recsJ_of (by decide +kernel)
set_option maxRecDepth 1000000 in
theorem sortedR (h : ∀ c ∈ LR, LevU W15b198.tableR false c) : SortedCert W15b198.phiR := by
  refine CovLR.sorted ?_
  rw [recs_R]
  refine claims_recsJ fun c hc => ?_
  have hl : ∀ lev ∈ c, HoldL s24 24 W15b198.tableR (lev.map PanE.p) := by simpa [LevU] using h c hc
  rcases errsU_iff (List.all_eq_true.mp errs_R c hc) with e | e | e
  · exact ChunkOK.claims grid24_R ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRunit ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRzero ⟨hl, e⟩
set_option maxRecDepth 1000000 in
theorem sortedA (h : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : SortedCert W15b198.phiA := by
  refine CovLA.sorted ?_
  rw [recs_A]
  refine claims_recsJ fun c hc => ?_
  obtain ⟨⟨c', b⟩, hx, rfl⟩ := List.mem_map.mp hc
  have e := List.all_eq_true.mp errs_A _ hx
  have hl := h _ hx
  cases b with
  | false =>
    have hl' : ∀ lev ∈ c', HoldL s24 24 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    exact ChunkOK.claims grid24_A ⟨hl', e⟩
  | true =>
    have hl' : ∀ lev ∈ c', HoldL s32 32 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    rcases errsU_iff e with e | e | e
    · exact ChunkG.claims grid32_A ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAunit ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAzero ⟨hl', e⟩
set_option maxRecDepth 1000000 in
theorem erdos_99_of_levelsL (hR : ∀ c ∈ LR, LevU W15b198.tableR false c) (hA : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : Erdos99.erdos_99_prop :=
  Slim.S02.End198.erdos_99_of_certs198 (sortedR hR) (sortedA hA)
end E99Hoop.Slim.W6.L
end
