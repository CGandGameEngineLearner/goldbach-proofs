import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepNearest
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldStar
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfold
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShellWt
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShellsPack
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShellsGood

/-!
  Shell-wise lower bound, LB9 pointwise lower bound, and steep-Gaussian Mellin
  integral lower bound on `[V, ∞)`.
  Follows EDGE-Public D1/paper.md section LB9.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real MeasureTheory Set
open scoped BigOperators Classical
open GeoCD.VertexStar (D)

/-! ### 3. Shell-wise lower bound, LB9 pointwise lower bound, and `[V, ∞)` integral bound -/

private lemma sum_pow4_exp_le (Smax : ℕ) {v : ℝ} (hv : 6 ≤ v) :
    ∑ s ∈ Finset.Icc 3 Smax, (s : ℝ) ^ 4 * Real.exp (-v * (s : ℝ)) ≤ 32 * Real.exp (-2 * v) := by
  have hterm : ∀ s ∈ Finset.Icc 3 Smax,
      (s : ℝ) ^ 4 * Real.exp (-v * (s : ℝ)) ≤ 16 * Real.exp (-2 * v) * Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) := by
    intro s hs
    have hs3 : 3 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_le : (s : ℝ) ≤ 2 * Real.exp ((s : ℝ) / 2) := by
      have := Real.add_one_le_exp ((s : ℝ) / 2); linarith only [this]
    have h4 : (s : ℝ) ^ 4 ≤ 16 * Real.exp (2 * (s : ℝ)) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 4
      calc (s : ℝ) ^ 4 ≤ (2 * Real.exp ((s : ℝ) / 2)) ^ 4 := hp
        _ = 16 * (Real.exp ((s : ℝ) / 2)) ^ 4 := by ring
        _ = 16 * Real.exp (2 * (s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-v * (s : ℝ))).le
    have hexp_le : 2 * (s : ℝ) + -v * (s : ℝ) ≤ -2 * v + -4 * ((s - 3 : ℕ) : ℝ) := by
      have hsr : ((s - 3 : ℕ) : ℝ) = (s : ℝ) - 3 := by rw [Nat.cast_sub hs3]; push_cast; rfl
      rw [hsr]
      have hs3r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      nlinarith only [hv, hs3r]
    calc (s : ℝ) ^ 4 * Real.exp (-v * (s : ℝ))
        ≤ 16 * (Real.exp (2 * (s : ℝ)) * Real.exp (-v * (s : ℝ))) := by linarith only [hmul]
      _ = 16 * Real.exp (2 * (s : ℝ) + -v * (s : ℝ)) := by rw [Real.exp_add]
      _ ≤ 16 * Real.exp (-2 * v + -4 * ((s - 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 16 * Real.exp (-2 * v) * Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) := by rw [Real.exp_add]; ring
  have hgeom_sum : ∑ s ∈ Finset.Icc 3 Smax, Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) ≤ 2 := by
    have hinj : ∑ s ∈ Finset.Icc 3 Smax, Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (Smax - 2), Real.exp (-4 : ℝ) ^ k := by
      refine Finset.sum_bij (fun s _ => s - 3)
        (fun s hs => by simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega)
        (fun s1 h1 s2 h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun k hk => by simp only [Finset.mem_range] at hk; exact ⟨k + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun s _ => by rw [← Real.exp_nat_mul]; congr 1; ring)
    rw [hinj]
    have hlt : Real.exp (-4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hle_half : Real.exp (-4 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num; linarith only [Real.add_one_le_exp (4 : ℝ)]
    calc ∑ k ∈ Finset.range (Smax - 2), Real.exp (-4 : ℝ) ^ k
        ≤ ∑' k : ℕ, Real.exp (-4 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).sum_le_tsum _ (fun _ _ => by positivity)
      _ = (1 - Real.exp (-4 : ℝ))⁻¹ := tsum_geometric_of_lt_one (Real.exp_pos _).le hlt
      _ ≤ 2 := by rw [inv_le_comm₀ (by linarith only [hlt]) (by norm_num)]; linarith only [hle_half]
  calc ∑ s ∈ Finset.Icc 3 Smax, (s : ℝ) ^ 4 * Real.exp (-v * (s : ℝ))
      ≤ ∑ s ∈ Finset.Icc 3 Smax, 16 * Real.exp (-2 * v) * Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 16 * Real.exp (-2 * v) * ∑ s ∈ Finset.Icc 3 Smax, Real.exp (-4 * ((s - 3 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 16 * Real.exp (-2 * v) * 2 :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = 32 * Real.exp (-2 * v) := by ring

private lemma edgeLen_sq_sub_one_abs_le {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 0 < n) (hQ0 : 0 ≤ Q) {i j : Fin n} (he : edge x i j) :
    |edgeLen x i j ^ 2 - 1| ≤ (2 * Q + 1) ^ 2 := by
  have h0 : 0 ≤ edgeLen x i j := edgeLen_nonneg x i j
  have hhi : edgeLen x i j ≤ 2 * Q := edge_len_le_two_Q hx hn he
  rw [abs_le]
  exact ⟨by nlinarith only [sq_nonneg (edgeLen x i j), hQ0],
         by nlinarith only [h0, hhi, hQ0]⟩

private lemma exp_ten_gt : (15000 : ℝ) < Real.exp 10 := by
  have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h10 : (2.71 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at h10
  have hn : (15000 : ℝ) < (2.71 : ℝ) ^ 10 := by norm_num
  simpa using hn.trans h10

private lemma four_pi_div_b_le : 4 * Real.pi / b ≤ 15 := by
  have hb : (0.86 : ℝ) < b := by
    dsimp [b]
    have h3 : (1.72 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith only [h3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [div_le_iff₀ b_pos]; linarith only [hb, hpi]

private lemma nonedge_shell_le {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn3 : 3 ≤ n) (_hQ0 : 0 ≤ Q) (hQH : Q < H n) (hH_200 : 200 ≤ H n)
    (h4 : noFour x) (Smax : ℕ)
    (Uc : ∀ (t : ℕ), t ≤ Smax → ∀ (i : Fin n),
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i →
      LocalUnfold x i (if h : ∃ j, edge x i j then Classical.choose h else i) (3 * t + 3))
    (hUcR : ∀ t ht i hnb, (Uc t ht i hnb).R = (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01)
    (v : ℝ) :
    (∑ t ∈ Finset.Icc 3 Smax,
      ∑ i ∈ Finset.univ.filter (fun i => ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i),
      ∑ w ∈ shellSet t,
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0) ≤
    ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 := by
  have hn_pos : 0 < n := by omega
  have hHp : 0 < H n := H_pos hn_pos
  let IsSet : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter (fun i => ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i)
  let Dom : Finset (Σ t : ℕ, Fin n × (ℤ × ℤ)) :=
    (Finset.Icc 3 Smax).sigma (fun t => IsSet t ×ˢ shellSet t)
  let mapP : (Σ t : ℕ, Fin n × (ℤ × ℤ)) → Fin n × Fin n := fun ⟨t, i, w⟩ =>
    if ht : t ≤ Smax then
      if hi : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i then
        (i, (Uc t ht i hi).φ w)
      else (i, i)
    else (i, i)
  let Cod : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2 ∧ ¬ edge x ij.1 ij.2)
  have hmaps : ∀ p ∈ Dom, mapP p ∈ Cod := by
    rintro ⟨t, i, w⟩ hp
    simp only [Dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, IsSet,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_shellSet_iff] at hp
    obtain ⟨⟨ht3, htS⟩, hi, hwq⟩ := hp
    dsimp only [mapP]; rw [dite_eq_left htS, dite_eq_left hi]
    have hw_le : hexNorm w ≤ 3 * t + 3 := by
      have := hexNorm_le_quadZ w; omega
    have hne_i : i ≠ (Uc t htS i hi).φ w := fun heq => by
      have h0eq : (Uc t htS i hi).φ (0, 0) = (Uc t htS i hi).φ w := (Uc t htS i hi).φ_zero.trans heq
      have h0 := (Uc t htS i hi).φ_inj (0, 0) w (by simp [hexNorm]) hw_le h0eq
      rw [← h0, (quadZ_zero_iff (0, 0)).mpr rfl] at hwq; omega
    have hne_e : ¬ edge x i ((Uc t htS i hi).φ w) := fun he => by
      have hmem_i : H n * chord (x i) (x i) < (Uc t htS i hi).R := by
        rw [hUcR t htS i hi]; simp only [chord, sub_self, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]; positivity
      have hmem_w : H n * chord (x i) (x ((Uc t htS i hi).φ w)) < (Uc t htS i hi).R :=
        (Uc t htS i hi).φ_mem w hw_le
      have hst := (Uc t htS i hi).star_step i _ hmem_i hmem_w he
      have hu6 := (Uc t htS i hi).star_mem i _ hmem_i he
      have hu_eq : w = (Uc t htS i hi).starR i ((Uc t htS i hi).φ w) := by
        have h1 := (Uc t htS i hi).unfold_φ w hw_le
        have h0 := (Uc t htS i hi).unfold_φ (0, 0) (by simp [hexNorm])
        rw [(Uc t htS i hi).φ_zero] at h0
        have hst1 := hst.1
        rw [h1, h0] at hst1
        exact hst1.trans (Prod.ext (zero_add _) (zero_add _))
      have hq1 : quadZ w = 1 := by rw [hu_eq]; exact (quadZ_eq_one_iff _).mpr hu6
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i, hne_e⟩
  have hinj : Set.InjOn mapP Dom := by
    rintro ⟨t1, i1, w1⟩ h1 ⟨t2, i2, w2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [Dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, IsSet,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_shellSet_iff] at h1 h2
    obtain ⟨⟨ht1_3, ht1_S⟩, hi1, hw1⟩ := h1
    obtain ⟨⟨ht2_3, ht2_S⟩, hi2, hw2⟩ := h2
    dsimp only [mapP] at heq
    rw [dite_eq_left ht1_S, dite_eq_left hi1, dite_eq_left ht2_S, dite_eq_left hi2] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hi_eq, hφ_eq⟩ := heq
    subst hi_eq
    have hdeg_c : ∀ t ht, (hnb : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i1) →
        ∀ a, H n * chord (x i1) (x a) < (Uc t ht i1 hnb).R → (Finset.univ.filter (edge x a)).card = 6 := by
      intro t ht hnb a ha
      rw [hUcR t ht i1 hnb] at ha
      have hR_le : (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01 ≤ 1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4 := by
        have := div_le_self (by positivity : 0 ≤ 1.07 * ((3 * t + 3 : ℕ) : ℝ)) (by norm_num : (1 : ℝ) ≤ 1.01)
        linarith only [this]
      have hR_m : (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01 + 1.01 ≤ 1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4 := by
        have := div_le_self (by positivity : 0 ≤ 1.07 * ((3 * t + 3 : ℕ) : ℝ)) (by norm_num : (1 : ℝ) ≤ 1.01)
        linarith only [this, show 0 ≤ 1.07 * ((3 * t + 3 : ℕ) : ℝ) by positivity]
      refine good_vertex_deg_six hx hn3 hQH (by linarith only [hH_200]) h4 a fun j k hf => ?_
      have hnb_aj : ¬ badEdge x a j := fun hb => hnb ⟨a, j, hf.edge hx hQH h4, by linarith only [ha, hR_le], hb⟩
      have hnb_ak : ¬ badEdge x a k := fun hb => hnb ⟨a, k, hf.swap.edge hx hQH h4, by linarith only [ha, hR_le], hb⟩
      have haj_le : H n * chord (x a) (x j) ≤ 1.01 := by
        have hl : |edgeLen x a j - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb_aj ⟨hf.edge hx hQH h4, hlt⟩
        dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
      have hnb_jk : ¬ badEdge x j k := fun hb => hnb ⟨j, k, hf.cycle.edge hx hQH h4, by
        have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i1) (x a) (x j)) hHp.le
        rw [mul_add] at htri; linarith only [htri, ha, haj_le, hR_m], hb⟩
      exact ⟨hnb_aj, hnb_ak, hnb_jk⟩
    have hagree : ∀ (ta tb : ℕ) (hta : ta ≤ Smax) (htb : tb ≤ Smax)
        (ha : ¬ badBall n x (1.01 * (1.07 * ((3 * ta + 3 : ℕ) : ℝ)) + 4) i1)
        (hb : ¬ badBall n x (1.01 * (1.07 * ((3 * tb + 3 : ℕ) : ℝ)) + 4) i1)
        (hle : ta ≤ tb) (q : ℤ × ℤ), hexNorm q ≤ 3 * ta + 3 →
        (Uc ta hta i1 ha).φ q = (Uc tb htb i1 hb).φ q := by
      intro ta tb hta htb ha hb hle q hq
      have h0n : hexNorm (0, 0) = 0 := by simp [hexNorm]
      have h1n : hexNorm (1, 0) = 1 := by simp [hexNorm]
      have he10 := (Uc tb htb i1 hb).φ_starR (0, 0) (1, 0) (by omega) (by change hexNorm (1, 0) ≤ _; omega) (by simp [U6])
      rw [(Uc tb htb i1 hb).φ_zero, show ((0 : ℤ), (0 : ℤ)) + (1, 0) = (1, 0) by decide, (Uc tb htb i1 hb).φ_one] at he10
      have := (unfold_equivariant hx hQH h4 (Uc tb htb i1 hb) (Uc ta hta i1 ha)
        (hdeg_c tb htb hb) (hdeg_c ta hta ha) (p := (0, 0)) (r := 0) (K := 3 * ta + 3)
        (fun z hz => by simp only [Function.iterate_zero_apply, show (0, 0) + z = z from Prod.ext (zero_add _) (zero_add _)]; omega)
        le_rfl (by omega) (by rw [(Uc ta hta i1 ha).φ_zero, (Uc tb htb i1 hb).φ_zero])
        (by rw [(Uc ta hta i1 ha).φ_zero, (Uc ta hta i1 ha).φ_one]; exact he10)).1 q hq
      simpa [show (0, 0) + q = q from Prod.ext (zero_add _) (zero_add _)] using this
    have hsame_w : w1 = w2 := by
      have hw1_le : hexNorm w1 ≤ 3 * t1 + 3 := by have := hexNorm_le_quadZ w1; omega
      have hw2_le : hexNorm w2 ≤ 3 * t2 + 3 := by have := hexNorm_le_quadZ w2; omega
      rcases le_total t1 t2 with hle | hle
      · have h1' := hagree t1 t2 ht1_S ht2_S hi1 hi2 hle w1 hw1_le
        exact (Uc t2 ht2_S i1 hi2).φ_inj w1 w2 (by omega) hw2_le (h1'.symm.trans hφ_eq)
      · have h2' := hagree t2 t1 ht2_S ht1_S hi2 hi1 hle w2 hw2_le
        exact (Uc t1 ht1_S i1 hi1).φ_inj w1 w2 hw1_le (by omega) (hφ_eq.trans h2')
    have ht_eq : t1 = t2 := by rw [← hw1, hsame_w, hw2]
    subst ht_eq; subst hsame_w; rfl
  calc _ = ∑ p ∈ Dom, Real.exp (-v * (H n * chord (x (mapP p).1) (x (mapP p).2)) ^ 2) := by
            rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.sum_product]; refine Finset.sum_congr rfl fun i hi => ?_
            refine Finset.sum_congr rfl fun w _ => ?_
            have htS := (Finset.mem_Icc.mp ht).2
            have hi' := (Finset.mem_filter.mp hi).2
            dsimp only [mapP]
            rw [dite_eq_left htS, dite_eq_left htS, dite_eq_left hi', dite_eq_left hi']
    _ = ∑ ij ∈ Dom.image mapP, Real.exp (-v * (H n * chord (x ij.1) (x ij.2)) ^ 2) :=
            (Finset.sum_image (f := fun ij : Fin n × Fin n => Real.exp (-v * (H n * chord (x ij.1) (x ij.2)) ^ 2))
              (fun p1 h1 p2 h2 heq => hinj h1 h2 heq)).symm
    _ ≤ ∑ ij ∈ Cod, Real.exp (-v * (H n * chord (x ij.1) (x ij.2)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => (Real.exp_pos _).le)
    _ = _ := by
            rw [Finset.sum_filter]
            exact Fintype.sum_prod_type (f := fun ij : Fin n × Fin n =>
              if ij.1 ≠ ij.2 ∧ ¬ edge x ij.1 ij.2 then Real.exp (-v * (H n * chord (x ij.1) (x ij.2)) ^ 2) else 0)

private lemma shell_pointwise_lb {n : ℕ} {x : Fin n → X} {q Q C_13 v : ℝ}
    (hq : 0 < q) (hQ : 1 ≤ Q) (hC_13 : 0 < C_13)
    (hx : net q Q n x) (hn3 : 3 ≤ n) (h2QH : 2 * Q < H n) (hH_200 : 200 ≤ H n) (h4 : noFour x)
    (hlb13 : ∀ (m : ℕ), 3 ≤ m → 2 * Q < H m → ∀ (y : Fin m → X), net q Q m y → noFour y →
      |∑ i, ∑ j, ∑ k, if face y i j k then triTrace y i j k else 0| ≤
        C_13 * (1 + ∑ i, ∑ j, if edge y i j then (edgeLen y i j - 1) ^ 2 else 0))
    (Smax : ℕ) (hR_hi_all : ∀ t : ℕ, t ≤ Smax → 1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4 ≤ H n / 30)
    (j₀ : Fin n → Fin n)
    (hdeg_j0 : ∀ (t : ℕ), t ≤ Smax → ∀ i : Fin n,
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i → edge x i (j₀ i))
    (Uc : ∀ (t : ℕ), t ≤ Smax → ∀ (i : Fin n),
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i →
      LocalUnfold x i (j₀ i) (3 * t + 3))
    (hUcR : ∀ t ht i hnb, (Uc t ht i hnb).R = (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01)
    (hv1 : 1 ≤ v) {t : ℕ} (ht_mem : t ∈ Finset.Icc 3 Smax) :
    let K_r : ℝ := (20 + 8 * Q + q) / q
    let K_deg : ℝ := (4 * Q + q) / q
    let K_m : ℝ := (2 * Q + 1) ^ 2
    let C_bv : ℝ := 1000000 * K_r ^ 2
    let C_bt : ℝ := 6000000 * K_m * K_r ^ 2
    let C_bp : ℝ := 400000 * K_m * K_deg ^ 4 * K_r ^ 2
    let C_tr : ℝ := 10 * C_13
    let S_r : ℝ := ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0;
    -((C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
    C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) ≤
    (∑ i ∈ Finset.univ.filter (fun i => ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i),
      ∑ w ∈ shellSet t,
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0) - (n : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hHp : 0 < H n := H_pos hn_pos
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hQH : Q < H n := by linarith only [h2QH, hQ]
  have hv_pos : 0 < v := by linarith only [hv1]
  let K_r : ℝ := (20 + 8 * Q + q) / q
  let K_deg : ℝ := (4 * Q + q) / q
  let K_m : ℝ := (2 * Q + 1) ^ 2
  have hKr_pos : 0 < K_r := by dsimp [K_r]; positivity
  have hKdeg_pos : 0 < K_deg := by dsimp [K_deg]; positivity
  have hKm_pos : 0 < K_m := by dsimp [K_m]; positivity
  let C_bv : ℝ := 1000000 * K_r ^ 2
  let C_bt : ℝ := 6000000 * K_m * K_r ^ 2
  let C_bp : ℝ := 400000 * K_m * K_deg ^ 4 * K_r ^ 2
  let C_tr : ℝ := 10 * C_13
  let S_r : ℝ := ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0
  have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  let IsSet : ℕ → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun i => ¬ badBall n x (1.01 * (1.07 * ((3 * k + 3 : ℕ) : ℝ)) + 4) i)
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht_mem).1
  have htS : t ≤ Smax := (Finset.mem_Icc.mp ht_mem).2
  have htr_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  let M : ℕ := 3 * t + 3
  let D_t : ℝ := 1.01 * (1.07 * (M : ℝ)) + 4
  let E_t : ℝ := D_t + 1.01 * ((t : ℝ) + 1) + 2 * Q + 1
  let GoodPos : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun T => posFace x T.1 T.2.1 T.2.2 ∧
      ¬ badBall n x E_t T.1 ∧ ¬ badBall n x E_t T.2.1 ∧ ¬ badBall n x E_t T.2.2)
  let GoodTri : Finset (Fin n × (ℤ × ℤ) × (ℤ × ℤ × Bool)) :=
    (IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2)).filter fun awt =>
      0 < segWt awt.2.1 awt.2.2 ∧
      ∃ h : ¬ badBall n x D_t awt.1, triFace (Uc t htS awt.1 h).φ awt.2.2 ∈ GoodPos
  let BadTri : Finset (Fin n × (ℤ × ℤ) × (ℤ × ℤ × Bool)) :=
    (IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2)).filter fun awt =>
      0 < segWt awt.2.1 awt.2.2 ∧
      ¬ (∃ h : ¬ badBall n x D_t awt.1, triFace (Uc t htS awt.1 h).φ awt.2.2 ∈ GoodPos)
  -- 1) Linearize `exp (-v * chord^2) ≥ exp (-v * t) * (1 - v * ∑ segWt * triQuadC)` on `IsSet t`!
  have hlin_good :
      ((IsSet t).card : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) -
      v * Real.exp (-v * (t : ℝ)) *
        (∑ awt ∈ IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2),
          if h : ¬ badBall n x D_t awt.1 then
            segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
          else 0) ≤
      ∑ i ∈ IsSet t, ∑ w ∈ shellSet t,
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x D_t i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0 := by
    have hstep : ∀ i ∈ IsSet t, ∀ w ∈ shellSet t,
        Real.exp (-v * (t : ℝ)) * (1 - v * ∑ t' ∈ triBox (t + 2),
          if h : ¬ badBall n x D_t i then
            segWt w t' * triQuadC x (Uc t htS i h).φ t' w
          else 0) ≤
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x D_t i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0 := by
      intro i hi w hw
      have hi' : ¬ badBall n x D_t i := (Finset.mem_filter.mp hi).2
      rw [dite_eq_left htS, dite_eq_left hi']
      have hwn : w ≠ (0, 0) := fun h0 => by
        have := mem_shellSet_iff.mp hw; rw [h0, (quadZ_zero_iff (0, 0)).mpr rfl] at this; omega
      have hlb14 := seg_chord_sq_le (x := x) hwn (Uc t htS i hi').φ (triBox (t + 2))
        (fun t' hpos => mem_triBox_of_segWt_pos hw hpos)
      rw [(Uc t htS i hi').φ_zero, mem_shellSet_iff.mp hw] at hlb14
      set qs := ∑ t' ∈ triBox (t + 2), segWt w t' * triQuadC x (Uc t htS i hi').φ t' w
      have hsimp_qs : (∑ t' ∈ triBox (t + 2),
          if h : ¬ badBall n x D_t i then segWt w t' * triQuadC x (Uc t htS i h).φ t' w else 0) = qs := by
        refine Finset.sum_congr rfl fun t' _ => dite_eq_left hi'
      rw [hsimp_qs]
      change (H n * chord (x i) (x ((Uc t htS i hi').φ w))) ^ 2 ≤ (t : ℝ) + qs at hlb14
      have h1 : Real.exp (-v * ((t : ℝ) + qs)) ≤
          Real.exp (-v * (H n * chord (x i) (x ((Uc t htS i hi').φ w))) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hlb14, hv_pos])
      have h2 : 1 - v * qs ≤ Real.exp (-v * qs) := by
        linarith only [Real.add_one_le_exp (-v * qs)]
      calc Real.exp (-v * (t : ℝ)) * (1 - v * qs)
          ≤ Real.exp (-v * (t : ℝ)) * Real.exp (-v * qs) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (-v * ((t : ℝ) + qs)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := h1
    have hsum_le := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun w hw => hstep i hi w hw
    have hlhs_eq : (∑ i ∈ IsSet t, ∑ w ∈ shellSet t,
        Real.exp (-v * (t : ℝ)) * (1 - v * ∑ t' ∈ triBox (t + 2),
          if h : ¬ badBall n x D_t i then
            segWt w t' * triQuadC x (Uc t htS i h).φ t' w
          else 0)) =
        ((IsSet t).card : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) -
        v * Real.exp (-v * (t : ℝ)) *
          (∑ awt ∈ IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2),
            if h : ¬ badBall n x D_t awt.1 then
              segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
            else 0) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, mul_comm (Real.exp (-v * (t : ℝ))) v, ← Finset.mul_sum]
      rw [Finset.sum_product]; simp_rw [Finset.sum_product]
    linarith only [hsum_le, hlhs_eq]
  -- 2) Bad vertex count loss!
  have hbad_vert : ((n : ℝ) - ((IsSet t).card : ℝ)) * ((shellSet t).card : ℝ) ≤ C_bv * (t : ℝ) ^ 3 * S_r := by
    have hcompl : (n : ℝ) - ((IsSet t).card : ℝ) = ((Finset.univ.filter (badBall n x D_t)).card : ℝ) := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := badBall n x D_t)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hcr : ((Finset.univ.filter (badBall n x D_t)).card : ℝ) + ((IsSet t).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hc
      linarith only [hcr]
    rw [hcompl]
    have hbd := badBall_card_le hx hn_pos hq (show 0 ≤ D_t by dsimp only [D_t, M]; positivity)
    have hDt_le : 2 * D_t + q ≤ (20 + 8 * Q + q) * (t : ℝ) := by
      dsimp [D_t, M]; push_cast; nlinarith only [htr_ge3, hQ, hq]
    have hrat : (2 * D_t + q) / q ≤ K_r * (t : ℝ) := by
      dsimp [K_r]; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]; exact hDt_le
    have hsq : ((2 * D_t + q) / q) ^ 2 ≤ K_r ^ 2 * (t : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hrat 2; linarith only [this]
    have hsc : ((shellSet t).card : ℝ) ≤ 100 * (t : ℝ) := by exact_mod_cast shellSet_card_tight (by omega)
    calc ((Finset.univ.filter (badBall n x D_t)).card : ℝ) * ((shellSet t).card : ℝ)
        ≤ (10000 * ((2 * D_t + q) / q) ^ 2 * S_r) * (100 * (t : ℝ)) :=
          mul_le_mul hbd hsc (Nat.cast_nonneg _) (by positivity)
      _ ≤ (10000 * (K_r ^ 2 * (t : ℝ) ^ 2) * S_r) * (100 * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by norm_num)) hSr_nn) (by positivity)
      _ = C_bv * (t : ℝ) ^ 3 * S_r := by dsimp [C_bv]; ring
  -- 3) Split `IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2)` into `GoodTri`, `BadTri`, and zero-weight!
  have htri_split : (∑ awt ∈ IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2),
        if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) =
      (∑ awt ∈ GoodTri,
        if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) +
      (∑ awt ∈ BadTri,
        if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) := by
    have hpos_only : (∑ awt ∈ IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2),
          if h : ¬ badBall n x D_t awt.1 then
            segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
          else 0) =
        ∑ awt ∈ (IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2)).filter (fun awt => 0 < segWt awt.2.1 awt.2.2),
          if h : ¬ badBall n x D_t awt.1 then
            segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
          else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun awt hmem hnm => ?_
      have h0 : segWt awt.2.1 awt.2.2 = 0 :=
        le_antisymm (not_lt.mp fun hp => hnm (Finset.mem_filter.mpr ⟨hmem, hp⟩)) (segWt_nonneg _ _)
      simp [h0]
    rw [hpos_only]
    have hu : (IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2)).filter (fun awt => 0 < segWt awt.2.1 awt.2.2) =
        GoodTri ∪ BadTri := by
      ext awt; simp only [GoodTri, BadTri, Finset.mem_filter, Finset.mem_union]; tauto
    have hd : Disjoint GoodTri BadTri :=
      Finset.disjoint_left.mpr fun awt h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hu, Finset.sum_union hd]
  -- 4) Bound `BadTri` sum!
  have hbad_tri : (∑ awt ∈ BadTri,
        if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) ≤ C_bt * (t : ℝ) ^ 4 * S_r := by
    let F_t : ℝ := E_t + 1.01 * ((t : ℝ) + 1)
    let BadA : Finset (Fin n) := Finset.univ.filter (badBall n x F_t)
    have hsub : BadTri ⊆ BadA ×ˢ shellSet t ×ˢ triBox (t + 2) := by
      intro ⟨a, w', t'⟩ hmem
      obtain ⟨hmem_p, hwt, hnotg⟩ := Finset.mem_filter.mp hmem
      obtain ⟨ha_m, hwt_p⟩ := Finset.mem_product.mp hmem_p
      obtain ⟨hw', ht'⟩ := Finset.mem_product.mp hwt_p
      have ha : ¬ badBall n x D_t a := (Finset.mem_filter.mp ha_m).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_product.mpr ⟨hw', ht'⟩⟩
      have hnot : triFace (Uc t htS a ha).φ t' ∉ GoodPos := fun hg => hnotg ⟨ha, hg⟩
      have hsp := segWt_support hwt
      have hwn : hexNorm w' ≤ t := by have := mem_shellSet_iff.mp hw'; rw [← this]; exact hexNorm_le_quadZ w'
      have hst := tri_unit_step t'
      let u_step : ℤ × ℤ := if t'.2.2 then (1, 0) else (-1, 0)
      have hu6 : u_step ∈ U6 := by dsimp [u_step]; cases t'.2.2 <;> simp [U6]
      have hfp := (Uc t htS a ha).φ_face_pos (triVerts t').1 u_step
        (by dsimp only at hsp; omega) (by rw [← hst.1]; dsimp only at hsp; omega) (by rw [← hst.2]; dsimp only at hsp; omega) hu6
      rw [← hst.1, ← hst.2] at hfp
      have hpf : posFace x ((Uc t htS a ha).φ (triVerts t').1) ((Uc t htS a ha).φ (triVerts t').2.1)
          ((Uc t htS a ha).φ (triVerts t').2.2) := hfp
      have hbb3 : badBall n x E_t ((Uc t htS a ha).φ (triVerts t').1) ∨
          badBall n x E_t ((Uc t htS a ha).φ (triVerts t').2.1) ∨
          badBall n x E_t ((Uc t htS a ha).φ (triVerts t').2.2) := by
        by_contra hno; push Not at hno
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf, hno.1, hno.2.1, hno.2.2⟩)
      have hgood_a : ∀ u v : Fin n, edge x u v → H n * chord (x a) (x u) < (Uc t htS a ha).R → ¬ badEdge x u v := by
        intro u v he hch hb; apply ha; refine ⟨u, v, he, ?_, hb⟩
        rw [hUcR t htS a ha] at hch
        have hdiv := div_le_self (by positivity : 0 ≤ 1.07 * (M : ℝ)) (by norm_num : (1 : ℝ) ≤ 1.01)
        have hM_nn : (0 : ℝ) ≤ 1.07 * (M : ℝ) := by positivity
        change H n * chord (x a) (x u) ≤ 1.01 * (1.07 * (M : ℝ)) + 4
        linarith only [hch, hdiv, hM_nn]
      have hch_v : ∀ v : ℤ × ℤ, hexNorm v ≤ t + 1 →
          H n * chord (x a) (x ((Uc t htS a ha).φ v)) ≤ 1.01 * ((t : ℝ) + 1) := fun v hv => by
        have := unfold_chord_le (Uc t htS a ha) hHp hgood_a v (by omega)
        exact this.trans (by gcongr; exact_mod_cast hv)
      rcases hbb3 with ⟨u, v, he, hch, hb⟩ | ⟨u, v, he, hch, hb⟩ | ⟨u, v, he, hch, hb⟩
      · exact ⟨u, v, he, by
          have htr := mul_le_mul_of_nonneg_left (chord_triangle (x a) (x ((Uc t htS a ha).φ (triVerts t').1)) (x u)) hHp.le
          rw [mul_add] at htr; change H n * chord (x a) (x u) ≤ F_t; dsimp only [F_t]
          linarith only [htr, hch_v (triVerts t').1 (by dsimp only at hsp; omega), hch], hb⟩
      · exact ⟨u, v, he, by
          have htr := mul_le_mul_of_nonneg_left (chord_triangle (x a) (x ((Uc t htS a ha).φ (triVerts t').2.1)) (x u)) hHp.le
          rw [mul_add] at htr; change H n * chord (x a) (x u) ≤ F_t; dsimp only [F_t]
          linarith only [htr, hch_v (triVerts t').2.1 (by dsimp only at hsp; omega), hch], hb⟩
      · exact ⟨u, v, he, by
          have htr := mul_le_mul_of_nonneg_left (chord_triangle (x a) (x ((Uc t htS a ha).φ (triVerts t').2.2)) (x u)) hHp.le
          rw [mul_add] at htr; change H n * chord (x a) (x u) ≤ F_t; dsimp only [F_t]
          linarith only [htr, hch_v (triVerts t').2.2 (by dsimp only at hsp; omega), hch], hb⟩
    have hpw_le : ∀ awt ∈ BadTri,
        (if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) ≤ segWt awt.2.1 awt.2.2 * (6 * (t : ℝ) * K_m) := by
      intro ⟨a, w', t'⟩ hmem
      obtain ⟨hmem_p, hwt, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨ha_m, hwt_p⟩ := Finset.mem_product.mp hmem_p
      obtain ⟨hw', _⟩ := Finset.mem_product.mp hwt_p
      have ha : ¬ badBall n x D_t a := (Finset.mem_filter.mp ha_m).2
      rw [dite_eq_left ha]
      have hsp := segWt_support hwt
      have hwn : hexNorm w' ≤ t := by have := mem_shellSet_iff.mp hw'; rw [← this]; exact hexNorm_le_quadZ w'
      have hst := tri_unit_step t'
      let u_step : ℤ × ℤ := if t'.2.2 then (1, 0) else (-1, 0)
      have hu6 : u_step ∈ U6 := by dsimp [u_step]; cases t'.2.2 <;> simp [U6]
      have hfp := (Uc t htS a ha).φ_face_pos (triVerts t').1 u_step
        (by dsimp only at hsp; omega) (by rw [← hst.1]; dsimp only at hsp; omega) (by rw [← hst.2]; dsimp only at hsp; omega) hu6
      rw [← hst.1, ← hst.2] at hfp
      have hqabs : |triQuadC x (Uc t htS a ha).φ t' w'| ≤ 6 * (t : ℝ) * K_m := by
        have := quadC_abs_le x ((Uc t htS a ha).φ (triVerts t').1) ((Uc t htS a ha).φ (triVerts t').2.1)
          ((Uc t htS a ha).φ (triVerts t').2.2) w'
          (edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hfp.1.edge hx hQH h4))
          (edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hfp.1.swap.edge hx hQH h4))
          (edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hfp.1.cycle.edge hx hQH h4))
        rw [mem_shellSet_iff.mp hw'] at this; exact this
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hqabs) (segWt_nonneg _ _)
    have hBadA_le : (BadA.card : ℝ) ≤ 10000 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r := by
      have hbd := badBall_card_le hx hn_pos hq (show 0 ≤ F_t by dsimp only [F_t, E_t, D_t, M]; positivity)
      have hFt : 2 * F_t + q ≤ (20 + 8 * Q + q) * (t : ℝ) := by
        dsimp [F_t, E_t, D_t, M]; push_cast; nlinarith only [htr_ge3, hQ, hq]
      have hrat : (2 * F_t + q) / q ≤ K_r * (t : ℝ) := by
        dsimp [K_r]; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]; exact hFt
      have hsq : ((2 * F_t + q) / q) ^ 2 ≤ K_r ^ 2 * (t : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hrat 2; linarith only [this]
      exact hbd.trans (by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 10000)) hSr_nn
        linarith only [h1])
    calc _ ≤ ∑ awt ∈ BadTri, segWt awt.2.1 awt.2.2 * (6 * (t : ℝ) * K_m) := Finset.sum_le_sum hpw_le
      _ ≤ ∑ awt ∈ BadA ×ˢ shellSet t ×ˢ triBox (t + 2), segWt awt.2.1 awt.2.2 * (6 * (t : ℝ) * K_m) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (segWt_nonneg _ _) (by positivity)
      _ = (BadA.card : ℝ) * ((shellSet t).card : ℝ) * (6 * (t : ℝ) * K_m) := by
            rw [Finset.sum_product]; simp_rw [Finset.sum_product, ← Finset.sum_mul]
            have hw1 : ∀ w' ∈ shellSet t, ∑ t' ∈ triBox (t + 2), segWt w' t' = 1 := fun w' hw' =>
              segWt_sum_eq_one (fun h0 => by
                have := mem_shellSet_iff.mp hw'; rw [h0, (quadZ_zero_iff (0, 0)).mpr rfl] at this; omega)
                (triBox (t + 2)) (fun t' hpos => mem_triBox_of_segWt_pos hw' hpos)
            have hsum_w : ∀ a ∈ BadA, (∑ w' ∈ shellSet t, ∑ t' ∈ triBox (t + 2), segWt w' t') = ((shellSet t).card : ℝ) :=
              fun _ _ => by
                trans (∑ _w' ∈ shellSet t, (1 : ℝ))
                · exact Finset.sum_congr rfl fun w' hw' => hw1 w' hw'
                · simp
            calc (∑ a ∈ BadA, ∑ w' ∈ shellSet t, ∑ t' ∈ triBox (t + 2), segWt w' t') * (6 * (t : ℝ) * K_m)
                = (∑ _a ∈ BadA, ((shellSet t).card : ℝ)) * (6 * (t : ℝ) * K_m) := by
                    congr 1; exact Finset.sum_congr rfl fun a ha => hsum_w a ha
              _ = (BadA.card : ℝ) * ((shellSet t).card : ℝ) * (6 * (t : ℝ) * K_m) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10000 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r) * (100 * (t : ℝ)) * (6 * (t : ℝ) * K_m) := by
            have hsc : ((shellSet t).card : ℝ) ≤ 100 * (t : ℝ) := by exact_mod_cast shellSet_card_tight (by omega)
            exact mul_le_mul_of_nonneg_right (mul_le_mul hBadA_le hsc (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = C_bt * (t : ℝ) ^ 4 * S_r := by dsimp [C_bt]; ring
  -- 5) Good triangles → `GoodPos` trace sum → full trace sum (LB13) + `BadPos` error!
  have hgood_tri : (∑ awt ∈ GoodTri,
        if h : ¬ badBall n x D_t awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
        else 0) ≤ (C_bp * (t : ℝ) ^ 4 * S_r) + (C_tr * (t : ℝ) ^ 4 * (1 + S_r)) := by
    have heq := good_shell_trace_eq hx hn3 hQ0 hQH hH_200 h4 ht3 (hR_hi_all t htS) j₀
      (hdeg_j0 t htS) (Uc t htS) (hUcR t htS)
    set A_t : ℝ := ∑ pw ∈ touchSet t, segWt pw.2 (shiftTri (-pw.1) (0, 0, true))
    have hAt_nn : 0 ≤ A_t := Finset.sum_nonneg fun _ _ => segWt_nonneg _ _
    have hAt_le : A_t ≤ 100 * (t : ℝ) := touchSet_wt_sum_le (by omega)
    have hcoeff_le : (1 / 6 : ℝ) * (t : ℝ) * A_t ≤ 20 * (t : ℝ) ^ 2 := by
      nlinarith only [hAt_le, htr_ge3, Nat.cast_nonneg (α := ℝ) t]
    have hsum_eq : (∑ awt ∈ GoodTri,
          if h : ¬ badBall n x D_t awt.1 then
            segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
          else 0) =
        (1 / 6 : ℝ) * (t : ℝ) * A_t * ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 := by
      have heq' : 3 * ∑ awt ∈ GoodTri,
          (if h : ¬ badBall n x D_t awt.1 then
            segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
          else 0) = (1 / 2 : ℝ) * (t : ℝ) * A_t * ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 := heq
      linarith only [heq']
    rw [hsum_eq]
    let AllPos : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter (fun T => posFace x T.1 T.2.1 T.2.2)
    let BadPos : Finset (Fin n × Fin n × Fin n) := AllPos \ GoodPos
    have hsub_pos : GoodPos ⊆ AllPos := fun T hT =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩
    have htr_split : ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 =
        (∑ T ∈ AllPos, triTrace x T.1 T.2.1 T.2.2) - ∑ T ∈ BadPos, triTrace x T.1 T.2.1 T.2.2 := by
      have := Finset.sum_sdiff hsub_pos (f := fun T : Fin n × Fin n × Fin n => triTrace x T.1 T.2.1 T.2.2)
      dsimp only [BadPos]; linarith only [this]
    have hall_bd : |∑ T ∈ AllPos, triTrace x T.1 T.2.1 T.2.2| ≤ (1 / 2 : ℝ) * C_13 * (1 + S_r) := by
      have hsym := posFace_trace_sum_eq hx hQH
      have h13 := hlb13 n hn3 h2QH x hx h4
      have hf_eq : ∑ T ∈ AllPos, triTrace x T.1 T.2.1 T.2.2 =
          ∑ T : Fin n × Fin n × Fin n, if posFace x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0 := by
        rw [Finset.sum_filter]
      rw [hf_eq]; rw [abs_le] at h13 ⊢
      constructor <;> linarith only [hsym, h13.1, h13.2]
    have hbadpos_bd : |∑ T ∈ BadPos, triTrace x T.1 T.2.1 T.2.2| ≤
        20000 * K_m * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r := by
      let BadI : Finset (Fin n) := Finset.univ.filter (badBall n x (E_t + 2 * Q))
      let BadTup : Finset (Fin n × Fin n × Fin n) :=
        BadI.biUnion (fun i => (Finset.univ.filter (edge x i) ×ˢ Finset.univ.filter (edge x i)).image (fun jk => (i, jk.1, jk.2)))
      have hsub_bp : BadPos ⊆ BadTup := by
        rintro ⟨i, j, k⟩ hT
        have ⟨hpos, hng⟩ := Finset.mem_sdiff.mp hT
        have hpf := (Finset.mem_filter.mp hpos).2
        have heij := hpf.1.edge hx hQH h4
        have heik := hpf.1.swap.edge hx hQH h4
        have hbb : badBall n x E_t i ∨ badBall n x E_t j ∨ badBall n x E_t k := by
          by_contra hno; push Not at hno
          exact hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf, hno.1, hno.2.1, hno.2.2⟩)
        have hi_bad : badBall n x (E_t + 2 * Q) i := by
          rcases hbb with h | ⟨u, v, he, hch, hb⟩ | ⟨u, v, he, hch, hb⟩
          · exact badBall_mono (by linarith only [hQ0]) h
          · exact ⟨u, v, he, by
              have htr := mul_le_mul_of_nonneg_left (chord_triangle (x i) (x j) (x u)) hHp.le
              rw [mul_add] at htr; linarith only [htr, edge_len_le_two_Q hx hn_pos heij, hch], hb⟩
          · exact ⟨u, v, he, by
              have htr := mul_le_mul_of_nonneg_left (chord_triangle (x i) (x k) (x u)) hHp.le
              rw [mul_add] at htr; linarith only [htr, edge_len_le_two_Q hx hn_pos heik, hch], hb⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_bad⟩,
          Finset.mem_image.mpr ⟨(j, k), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heij⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, heik⟩⟩, rfl⟩⟩
      have hcard_bp : (BadPos.card : ℝ) ≤ 10000 * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r := by
        have h1 : (BadPos.card : ℝ) ≤ (BadTup.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_bp
        have h2 : (BadTup.card : ℝ) ≤ (BadI.card : ℝ) * K_deg ^ 4 := by
          calc (BadTup.card : ℝ)
              ≤ ∑ i ∈ BadI, (((Finset.univ.filter (edge x i) ×ˢ Finset.univ.filter (edge x i)).image
                  (fun jk => (i, jk.1, jk.2))).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ i ∈ BadI, K_deg ^ 4 := Finset.sum_le_sum fun i _ => by
                  have hc := Finset.card_image_le (f := fun jk : Fin n × Fin n => (i, jk.1, jk.2))
                    (s := Finset.univ.filter (edge x i) ×ˢ Finset.univ.filter (edge x i))
                  rw [Finset.card_product] at hc
                  have hd := deg_le_Q hx hn_pos hq hQ0 hQH i
                  calc _ ≤ ((Finset.univ.filter (edge x i)).card : ℝ) * ((Finset.univ.filter (edge x i)).card : ℝ) := by exact_mod_cast hc
                    _ ≤ K_deg ^ 2 * K_deg ^ 2 := mul_le_mul hd hd (Nat.cast_nonneg _) (by positivity)
                    _ = K_deg ^ 4 := by ring
            _ = (BadI.card : ℝ) * K_deg ^ 4 := by simp
        have h3 : (BadI.card : ℝ) ≤ 10000 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r := by
          have hbd := badBall_card_le hx hn_pos hq (show 0 ≤ E_t + 2 * Q by dsimp only [E_t, D_t, M]; positivity)
          have hEt : 2 * (E_t + 2 * Q) + q ≤ (20 + 8 * Q + q) * (t : ℝ) := by
            dsimp [E_t, D_t, M]; push_cast; nlinarith only [htr_ge3, hQ, hq]
          have hrat : (2 * (E_t + 2 * Q) + q) / q ≤ K_r * (t : ℝ) := by
            dsimp [K_r]; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]; exact hEt
          have hsq : ((2 * (E_t + 2 * Q) + q) / q) ^ 2 ≤ K_r ^ 2 * (t : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hrat 2; linarith only [this]
          exact hbd.trans (by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 10000)) hSr_nn
        linarith only [h1])
        calc (BadPos.card : ℝ) ≤ (BadI.card : ℝ) * K_deg ^ 4 := h1.trans h2
          _ ≤ (10000 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r) * K_deg ^ 4 :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
      have hpw : ∀ T ∈ BadPos, |triTrace x T.1 T.2.1 T.2.2| ≤ 2 * K_m := fun T hT => by
        have hpf := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).2.1
        have h12 := edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hpf.edge hx hQH h4)
        have h23 := edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hpf.cycle.edge hx hQH h4)
        have h31 := edgeLen_sq_sub_one_abs_le hx hn_pos hQ0 (hpf.cycle.cycle.edge hx hQH h4)
        unfold triTrace; rw [abs_le] at h12 h23 h31 ⊢
        constructor <;> linarith only [h12.1, h12.2, h23.1, h23.2, h31.1, h31.2]
      calc |∑ T ∈ BadPos, triTrace x T.1 T.2.1 T.2.2|
          ≤ ∑ T ∈ BadPos, |triTrace x T.1 T.2.1 T.2.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ BadPos, (2 * K_m) := Finset.sum_le_sum hpw
        _ = (BadPos.card : ℝ) * (2 * K_m) := by simp
        _ ≤ (10000 * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r) * (2 * K_m) :=
            mul_le_mul_of_nonneg_right hcard_bp (by positivity)
        _ = _ := by ring
    rw [htr_split]
    have hsum_abs : (∑ T ∈ AllPos, triTrace x T.1 T.2.1 T.2.2) - ∑ T ∈ BadPos, triTrace x T.1 T.2.1 T.2.2 ≤
        (1 / 2 : ℝ) * C_13 * (1 + S_r) + 20000 * K_m * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r := by
      linarith only [(abs_le.mp hall_bd).2, (abs_le.mp hbadpos_bd).1]
    have hmul := mul_le_mul_of_nonneg_left hsum_abs (show 0 ≤ (1 / 6 : ℝ) * (t : ℝ) * A_t by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hcoeff_le
      (show 0 ≤ (1 / 2 : ℝ) * C_13 * (1 + S_r) + 20000 * K_m * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r by positivity)
    have ht2_le_t4 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 4 := by
      have ht2_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htr_ge3]
      nlinarith only [ht2_ge1, sq_nonneg (t : ℝ)]
    have hcoeff_nn : 0 ≤ (1 / 6 : ℝ) * (t : ℝ) * A_t := by positivity
    have hterm_le : 20 * (t : ℝ) ^ 2 * ((1 / 2 : ℝ) * C_13 * (1 + S_r) + 20000 * K_m * K_deg ^ 4 * K_r ^ 2 * (t : ℝ) ^ 2 * S_r) ≤
        C_bp * (t : ℝ) ^ 4 * S_r + C_tr * (t : ℝ) ^ 4 * (1 + S_r) := by
      have h1 : 10 * C_13 * (t : ℝ) ^ 2 * (1 + S_r) ≤ 10 * C_13 * (t : ℝ) ^ 4 * (1 + S_r) := by
        have := mul_le_mul_of_nonneg_left ht2_le_t4 (show 0 ≤ 10 * C_13 * (1 + S_r) by positivity)
        linarith only [this]
      dsimp [C_bp, C_tr]; linarith only [h1]
    exact (hmul.trans hmul2).trans hterm_le
  -- Combine (1)+(2)+(3)+(4)+(5)!
  have ht3_le_t4 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (t : ℝ) by linarith only [htr_ge3]) (show 0 ≤ (t : ℝ) ^ 3 by positivity)
    linarith only [h1]
  have hbv_ev : ((n : ℝ) - ((IsSet t).card : ℝ)) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) ≤
      C_bv * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r := by
    have h1 := mul_le_mul_of_nonneg_right hbad_vert (Real.exp_pos (-v * (t : ℝ))).le
    have ht3_v : (t : ℝ) ^ 3 ≤ v * (t : ℝ) ^ 4 := by
      have htv := mul_le_mul_of_nonneg_right hv1 (show 0 ≤ (t : ℝ) ^ 4 by positivity)
      linarith only [ht3_le_t4, htv]
    have h2 : C_bv * (t : ℝ) ^ 3 * S_r ≤ C_bv * v * (t : ℝ) ^ 4 * S_r := by
      have hc := mul_le_mul_of_nonneg_left ht3_v (show 0 ≤ C_bv * S_r by dsimp [C_bv]; positivity)
      linarith only [hc]
    nlinarith only [h1, h2, Real.exp_pos (-v * (t : ℝ))]
  have htri_ev := mul_le_mul_of_nonneg_left (show (∑ awt ∈ IsSet t ×ˢ shellSet t ×ˢ triBox (t + 2),
      if h : ¬ badBall n x D_t awt.1 then
        segWt awt.2.1 awt.2.2 * triQuadC x (Uc t htS awt.1 h).φ awt.2.2 awt.2.1
      else 0) ≤ (C_bt + C_bp + C_tr) * (t : ℝ) ^ 4 * S_r + C_tr * (t : ℝ) ^ 4 by
        rw [htri_split]; linarith only [hbad_tri, hgood_tri]) (show 0 ≤ v * Real.exp (-v * (t : ℝ)) by positivity)
  have hcomb : -((C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
      C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) ≤
      (∑ i ∈ IsSet t, ∑ w ∈ shellSet t,
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x D_t i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0) - (n : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) := by
    linarith only [hlin_good, hbv_ev, htri_ev]
  exact hcomb

/-- Main LB9 pointwise lower bound + steep-Gaussian Mellin integral bound on `[V, ∞)`. -/
lemma steep_integral_bound {s q Q : ℝ} (hs1 : -2 < s) (hs2 : s ≤ 2) (hq : 0 < q) (hQ : 1 ≤ Q) :
    ∃ (c V C : ℝ) (N : ℕ), 0 < c ∧ 6 ≤ V ∧ 0 < C ∧
      ∀ {n : ℕ}, n ≥ N → ∀ x : Fin n → X, net q Q n x → noFour x →
        c * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0) - C ≤
          ∫ v in Set.Ici V, difVal x v * v ^ (s / 2 - 1) := by
  obtain ⟨V₀, c₀, C_nn, hV₀6, hc₀, hC_nn, hnear⟩ := steep_nearest_bound hq hQ
  obtain ⟨C_13, hC_13, hlb13⟩ := lb13_trace_sum_bound hq hQ
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  let K_r : ℝ := (20 + 8 * Q + q) / q
  let K_deg : ℝ := (4 * Q + q) / q
  let K_m : ℝ := (2 * Q + 1) ^ 2
  have hKr_pos : 0 < K_r := by dsimp [K_r]; positivity
  have hKdeg_pos : 0 < K_deg := by dsimp [K_deg]; positivity
  have hKm_pos : 0 < K_m := by dsimp [K_m]; positivity
  let C_bv : ℝ := 1000000 * K_r ^ 2
  let C_bt : ℝ := 6000000 * K_m * K_r ^ 2
  let C_bp : ℝ := 400000 * K_m * K_deg ^ 4 * K_r ^ 2
  let C_tr : ℝ := 10 * C_13
  let C_sr : ℝ := 32 * (C_bv + C_bt + C_bp + C_tr)
  let C_const : ℝ := C_nn + 1 + 32 * C_tr
  have hCsr_pos : 0 < C_sr := by dsimp [C_sr, C_bv, C_bt, C_bp, C_tr]; positivity
  have hCconst_pos : 0 < C_const := by dsimp [C_const, C_tr]; positivity
  let V : ℝ := max V₀ (max 6 (Real.log (C_sr / c₀) + 1))
  have hV6 : 6 ≤ V := le_trans (le_max_left _ _) (le_max_right _ _)
  have hV_ge_V0 : V₀ ≤ V := le_max_left _ _
  have hV_abs : ∀ v : ℝ, V ≤ v → C_sr * Real.exp (-v) ≤ c₀ := fun v hv => by
    have hlv : Real.log (C_sr / c₀) ≤ v := by
      have h1 : Real.log (C_sr / c₀) + 1 ≤ V :=
        le_trans (le_max_right (6 : ℝ) (Real.log (C_sr / c₀) + 1)) (le_max_right V₀ _)
      linarith only [h1, hv]
    have h1 : C_sr / c₀ ≤ Real.exp v := by
      rw [← Real.exp_log (show 0 < C_sr / c₀ by positivity)]
      exact Real.exp_le_exp.mpr hlv
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos v)]
    rw [div_le_iff₀ hc₀] at h1; linarith only [h1]
  -- Integral of `v^(s/2) * exp (-v)` on `[V, ∞)` is finite and strictly positive!
  have hpow_int : IntegrableOn (fun v : ℝ => v ^ (s / 2) * Real.exp (-v)) (Ici V) := by
    have hbase : IntegrableOn (fun v : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * v)) (Ioi V) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) V).const_mul 2
    have hexp_int : IntegrableOn (fun v : ℝ => 2 * Real.exp (-v / 2)) (Ici V) :=
      (IntegrableOn.congr_fun hbase (fun v _ => by congr 2; ring) measurableSet_Ioi).congr_set_ae
        Ioi_ae_eq_Ici.symm
    refine hexp_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ici fun v hv => ?_)
    · exact ((continuousOn_id.rpow_const fun v hv => Or.inl (by change V ≤ v at hv; linarith only [hv, hV6] : v ≠ 0)).mul
        (continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ici
    · have hv1 : 1 ≤ v := by change V ≤ v at hv; linarith only [hv, hV6]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hv1]) _) (Real.exp_pos _).le)]
      have hvp : v ^ (s / 2) ≤ v := by
        calc v ^ (s / 2) ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith only [hs2])
          _ = v := Real.rpow_one v
      have hve : v ≤ 2 * Real.exp (v / 2) := by linarith only [Real.add_one_le_exp (v / 2)]
      calc v ^ (s / 2) * Real.exp (-v)
          ≤ v * Real.exp (-v) := mul_le_mul_of_nonneg_right hvp (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (v / 2) * Real.exp (-v) := mul_le_mul_of_nonneg_right hve (Real.exp_pos _).le
        _ = 2 * Real.exp (-v / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set K_int : ℝ := ∫ v in Ici V, v ^ (s / 2) * Real.exp (-v)
  have hKint_pos : 0 < K_int := by
    have hlo : ((V + 1)⁻¹ * Real.exp (-(V + 1))) ≤ K_int := by
      calc (V + 1)⁻¹ * Real.exp (-(V + 1))
          = ∫ _ in Icc V (V + 1), ((V + 1)⁻¹ * Real.exp (-(V + 1))) := by
              simp
        _ ≤ ∫ v in Icc V (V + 1), v ^ (s / 2) * Real.exp (-v) := by
              refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
                (hpow_int.mono_set fun v hv => hv.1) measurableSet_Icc fun v hv => ?_
              have hv_pos : 0 < v := by linarith only [hv.1, hV6]
              have hv_le : v ≤ V + 1 := hv.2
              have h1 : (V + 1)⁻¹ ≤ v ^ (s / 2) := by
                calc (V + 1)⁻¹ = (V + 1) ^ (-1 : ℝ) := (Real.rpow_neg_one (V + 1)).symm
                  _ ≤ v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hv_pos hv_le (by norm_num)
                  _ ≤ v ^ (s / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hv.1, hV6]) (by linarith only [hs1])
              have h2 : Real.exp (-(V + 1)) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith only [hv.2])
              exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hv_pos.le _)
        _ ≤ K_int := setIntegral_mono_set hpow_int
              (ae_restrict_of_forall_mem measurableSet_Ici fun v hv =>
                mul_nonneg (Real.rpow_nonneg (by change V ≤ v at hv; linarith only [hv, hV6]) _) (Real.exp_pos _).le)
              (Filter.Eventually.of_forall fun v hv => hv.1)
    exact lt_of_lt_of_le (by positivity) hlo
  let H_min : ℝ := max (2 * Q + 1) (Real.exp 20)
  let N : ℕ := max 3 (Nat.ceil ((4 * Real.pi / b) * H_min ^ 2) + 1)
  refine ⟨c₀ * K_int, V, C_const * K_int, N, by positivity, hV6, by positivity, ?_⟩
  intro n hn x hx h4
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hHp : 0 < H n := H_pos hn_pos
  have hH_ge : H_min ≤ H n := by
    have h1 : (4 * Real.pi / b) * H_min ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hn))
    have hsq : H_min ^ 2 ≤ H n ^ 2 := by
      rw [H_sq]
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b / (4 * Real.pi) by positivity)
      have hlhs : b / (4 * Real.pi) * ((4 * Real.pi / b) * H_min ^ 2) = H_min ^ 2 := by
        field_simp [b_pos.ne', Real.pi_pos.ne']
      rw [hlhs] at hmul
      rw [show b * (n : ℝ) / (4 * Real.pi) = b / (4 * Real.pi) * (n : ℝ) by ring]
      exact hmul
    nlinarith only [hsq, hHp, show 0 < H_min from lt_of_lt_of_le (Real.exp_pos 20) (le_max_right _ _)]
  have h2QH : 2 * Q < H n := lt_of_lt_of_le (by linarith only [le_max_left (2 * Q + 1) (Real.exp 20)]) hH_ge
  have hQH : Q < H n := by linarith only [h2QH, hQ]
  have hH_exp20 : Real.exp 20 ≤ H n := le_trans (le_max_right _ _) hH_ge
  have hH_200 : 200 ≤ H n := by
    have h10 := exp_ten_gt
    have h20 : Real.exp 20 = Real.exp 10 ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    nlinarith only [h10, h20, hH_exp20, Real.exp_pos 10]
  have hlog_ge20 : 20 ≤ Real.log (H n) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hH_exp20
  let Smax : ℕ := Nat.ceil (20 * Real.log (H n))
  have hS_lo : 20 * Real.log (H n) ≤ (Smax : ℝ) := Nat.le_ceil _
  have hS_hi : (Smax : ℝ) ≤ 20 * Real.log (H n) + 1 := (Nat.ceil_lt_add_one (by linarith only [hlog_ge20])).le
  have hS_100 : 100 ≤ Smax := by
    have : (100 : ℝ) ≤ (Smax : ℝ) := by linarith only [hS_lo, hlog_ge20]
    exact_mod_cast this
  have hR_hi_all : ∀ t : ℕ, t ≤ Smax → 1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4 ≤ H n / 30 := fun t ht => by
    have hlog_sqrt : Real.log (H n) ≤ 2 * Real.sqrt (H n) := by
      have hsq_eq : Real.log (H n) = 2 * Real.log (Real.sqrt (H n)) := by
        rw [Real.log_sqrt hHp.le]; ring
      rw [hsq_eq]; linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hHp)]
    have hsqrt_ge : 15000 ≤ Real.sqrt (H n) := by
      have h10 := exp_ten_gt
      have h20 : Real.exp 10 ^ 2 ≤ H n := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (10 : ℝ) = 20 by norm_num]; exact hH_exp20
      nlinarith only [h10, h20, Real.sq_sqrt hHp.le, Real.sqrt_nonneg (H n)]
    have htr : (t : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast ht
    push_cast
    nlinarith only [htr, hS_hi, hlog_sqrt, hsqrt_ge, Real.sq_sqrt hHp.le]
  have hn_tail : (n : ℝ) * (2500 * Real.exp (-(Smax : ℝ) / 2)) ≤ 1 := by
    have hn_le : (n : ℝ) ≤ 15 * H n ^ 2 := by
      have h1 : (n : ℝ) = (4 * Real.pi / b) * H n ^ 2 := by
        rw [H_sq]; field_simp [b_pos.ne', Real.pi_pos.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_right four_pi_div_b_le (sq_nonneg _)
    have hexp_le : Real.exp (-(Smax : ℝ) / 2) ≤ H n ^ (-10 : ℝ) := by
      calc Real.exp (-(Smax : ℝ) / 2)
          ≤ Real.exp (-10 * Real.log (H n)) := Real.exp_le_exp.mpr (by linarith only [hS_lo])
        _ = H n ^ (-10 : ℝ) := by rw [Real.rpow_def_of_pos hHp]; congr 1; ring
    have hH8 : 37500 ≤ H n ^ 8 := by
      have h1 : (200 : ℝ) ^ 8 ≤ H n ^ 8 := pow_le_pow_left₀ (by norm_num) hH_200 8
      have h2 : (37500 : ℝ) ≤ (200 : ℝ) ^ 8 := by norm_num
      exact h2.trans h1
    calc (n : ℝ) * (2500 * Real.exp (-(Smax : ℝ) / 2))
        ≤ (15 * H n ^ 2) * (2500 * H n ^ (-10 : ℝ)) :=
          mul_le_mul hn_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) (by positivity)
      _ = 37500 / H n ^ 8 := by
          rw [show (15 * H n ^ 2) * (2500 * H n ^ (-10 : ℝ)) = 37500 * (H n ^ (2 : ℝ) * H n ^ (-10 : ℝ)) by
            norm_cast; ring, ← Real.rpow_add hHp, show (2 : ℝ) + -10 = -8 by norm_num,
            Real.rpow_neg hHp.le, ← div_eq_mul_inv]; norm_cast
      _ ≤ 1 := div_le_one_of_le₀ hH8 (by positivity)
  set S_r : ℝ := ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0
  have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- Fixed base edge `j₀ i` independent of shell `s` (gives `s1 ≤ s2` compatibility!).
  let j₀ : Fin n → Fin n := fun i => if h : ∃ j, edge x i j then Classical.choose h else i
  have hdeg_j0 : ∀ (t : ℕ), t ≤ Smax → ∀ i : Fin n,
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i → edge x i (j₀ i) := by
    intro t ht i hnb
    have hdeg : (Finset.univ.filter (edge x i)).card = 6 :=
      good_vertex_deg_six hx hn3 hQH (by linarith only [hH_200]) h4 i fun j k hf => by
        have hnb_ij : ¬ badEdge x i j := fun hb => hnb ⟨i, j, hf.edge hx hQH h4, by simp [chord]; positivity, hb⟩
        have hnb_ik : ¬ badEdge x i k := fun hb => hnb ⟨i, k, hf.swap.edge hx hQH h4, by simp [chord]; positivity, hb⟩
        have hij_le : H n * chord (x i) (x j) ≤ 1.01 := by
          have hl : |edgeLen x i j - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb_ij ⟨hf.edge hx hQH h4, hlt⟩
          dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
        have hnb_jk : ¬ badEdge x j k := fun hb => hnb ⟨j, k, hf.cycle.edge hx hQH h4, by
          linarith only [hij_le, show 0 ≤ 1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) by positivity], hb⟩
        exact ⟨hnb_ij, hnb_ik, hnb_jk⟩
    have hne : (Finset.univ.filter (edge x i)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hex : ∃ j, edge x i j := ⟨j, (Finset.mem_filter.mp hj).2⟩
    dsimp only [j₀]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  -- Canonical unfolding `Uc t i hi` for every shell `t ∈ Icc 3 Smax` and good vertex `i`!
  have hUc_ex : ∀ (t : ℕ), t ≤ Smax → ∀ (i : Fin n),
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i →
      ∃ U : LocalUnfold x i (j₀ i) (3 * t + 3), U.R = (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01 :=
    fun t ht i hnb => exists_unfold_of_not_badBall hx hn3 hQ0 hQH hH_200 h4 (by omega)
      (hR_hi_all t ht) (hdeg_j0 t ht i hnb) hnb
  let Uc : ∀ (t : ℕ), t ≤ Smax → ∀ (i : Fin n),
      ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i →
      LocalUnfold x i (j₀ i) (3 * t + 3) :=
    fun t ht i hnb => Classical.choose (hUc_ex t ht i hnb)
  have hUcR : ∀ t ht i hnb, (Uc t ht i hnb).R = (1.07 * ((3 * t + 3 : ℕ) : ℝ)) / 1.01 :=
    fun t ht i hnb => Classical.choose_spec (hUc_ex t ht i hnb)
  let IsSet : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter (fun i => ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i)
  have hnonedge_ge : ∀ v : ℝ, 0 ≤ v →
      (∑ t ∈ Finset.Icc 3 Smax, ∑ i ∈ IsSet t, ∑ w ∈ shellSet t,
        if ht : t ≤ Smax then
          if hi : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i then
            Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
          else 0
        else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 :=
    fun v _ => nonedge_shell_le hx hn3 hQ0 hQH hH_200 h4 Smax Uc hUcR v
  -- Pointwise lower bound `c₀ * v * exp (-v) * S_r - C_const * v * exp (-v) ≤ difVal x v` for all `v ≥ V`!
  have hpt : ∀ v : ℝ, V ≤ v →
      c₀ * v * Real.exp (-v) * S_r - C_const * v * Real.exp (-v) ≤ difVal x v := by
    intro v hv
    have hv6 : 6 ≤ v := le_trans hV6 hv
    have hv_pos : 0 < v := by linarith only [hv6]
    have hv1 : 1 ≤ v := by linarith only [hv6]
    have hsplit_G : Gsum x v = (n : ℝ) +
        (∑ i : Fin n, ∑ j : Fin n, if edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0) := by
      unfold Gsum
      have hdiag : (n : ℝ) = ∑ i : Fin n, ∑ j : Fin n, if i = j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 := by
        simp [chord]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; have : ¬ edge x i i := fun h => h.1 rfl; simp [this]
      · by_cases he : edge x i j <;> simp [hij, he]
    have hM_le : Mcont n v ≤ (n : ℝ) * Real.pi / (b * v) := by
      unfold Mcont
      have h1 : 1 - Real.exp (-4 * H n ^ 2 * v) ≤ 1 := by linarith only [Real.exp_pos (-4 * H n ^ 2 * v)]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) * Real.pi / (b * v) by positivity)
      simpa using h2
    have hth := theta_split_le hv_pos (by omega : 2 ≤ Smax)
    have htail := theta_tail_le hv1 hS_100 hn_tail
    have hnear_v : 6 * (n : ℝ) * Real.exp (-v) + 2 * c₀ * v * Real.exp (-v) * S_r - C_nn * v * Real.exp (-v) ≤
        ∑ i : Fin n, ∑ j : Fin n, if edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 := by
      have hn' := hnear n hn3 hQH (by linarith only [hH_200]) x hx h4 v (le_trans hV_ge_V0 hv)
      have hm := mul_le_mul_of_nonneg_left hn' (Real.exp_pos (-v)).le
      have hrhs : Real.exp (-v) * ∑ i : Fin n, ∑ j : Fin n,
            (if edge x i j then Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            if edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases he : edge x i j
        · rw [ite_eq_left he, ite_eq_left he, ← Real.exp_add]; congr 1; ring
        · simp [he]
      rw [hrhs] at hm
      change _ ≤ _ at hm
      dsimp only [S_r, edgeLen]
      linarith only [hm]
    -- Per-shell lower bound!
    have hshell_lb : ∀ t ∈ Finset.Icc 3 Smax,
        -((C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
        C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) ≤
        (∑ i ∈ IsSet t, ∑ w ∈ shellSet t,
          if ht : t ≤ Smax then
            if hi : ¬ badBall n x (1.01 * (1.07 * ((3 * t + 3 : ℕ) : ℝ)) + 4) i then
              Real.exp (-v * (H n * chord (x i) (x ((Uc t ht i hi).φ w))) ^ 2)
            else 0
          else 0) - (n : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) :=
      fun _ ht_mem => shell_pointwise_lb hq hQ hC_13 hx hn3 h2QH hH_200 h4 hlb13 Smax hR_hi_all j₀ hdeg_j0 Uc hUcR hv1 ht_mem
    -- Sum shell bounds over `t ∈ Icc 3 Smax` and absorb `C_sr * v * exp (-2*v) * S_r ≤ c₀ * v * exp (-v) * S_r`!
    have hshells_all := Finset.sum_le_sum hshell_lb
    have hnonedge_lb : (∑ t ∈ Finset.Icc 3 Smax,
        (-((C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
          C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)))) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0) -
        ∑ t ∈ Finset.Icc 3 Smax, (n : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) := by
      refine hshells_all.trans ?_
      rw [Finset.sum_sub_distrib]
      exact sub_le_sub_right (hnonedge_ge v hv_pos.le) _
    have hpow4 := sum_pow4_exp_le Smax hv6
    have hloss_sr : ∑ t ∈ Finset.Icc 3 Smax, (C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r ≤
        C_sr * v * Real.exp (-2 * v) * S_r := by
      have heq : (∑ t ∈ Finset.Icc 3 Smax, (C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) =
          (C_bv + C_bt + C_bp + C_tr) * v * S_r * ∑ t ∈ Finset.Icc 3 Smax, (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hpow4 (show 0 ≤ (C_bv + C_bt + C_bp + C_tr) * v * S_r by
        dsimp [C_bv, C_bt, C_bp, C_tr]; positivity)
      dsimp [C_sr]; linarith only [h1]
    have hloss_const : ∑ t ∈ Finset.Icc 3 Smax, C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) ≤
        32 * C_tr * v * Real.exp (-2 * v) := by
      have heq : (∑ t ∈ Finset.Icc 3 Smax, C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ))) =
          C_tr * v * ∑ t ∈ Finset.Icc 3 Smax, (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hpow4 (show 0 ≤ C_tr * v by dsimp [C_tr]; positivity)
      linarith only [h1]
    have hsr_abs : C_sr * v * Real.exp (-2 * v) * S_r ≤ c₀ * v * Real.exp (-v) * S_r := by
      have h1 := hV_abs v hv
      have hexp2 : Real.exp (-2 * v) = Real.exp (-v) * Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v * Real.exp (-v) * S_r by positivity)
      linarith only [hm]
    have he2_le : Real.exp (-2 * v) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith only [hv_pos])
    have he_le_ve : Real.exp (-v) ≤ v * Real.exp (-v) := by nlinarith only [hv1, Real.exp_pos (-v)]
    have hlhs_simp : (∑ t ∈ Finset.Icc 3 Smax,
        (-((C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
          C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)))) =
        -(∑ t ∈ Finset.Icc 3 Smax, (C_bv + C_bt + C_bp + C_tr) * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ)) * S_r) -
        (∑ t ∈ Finset.Icc 3 Smax, C_tr * v * (t : ℝ) ^ 4 * Real.exp (-v * (t : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hdif_eq : difVal x v = Gsum x v - Mcont n v - (n : ℝ) * (Theta v - Real.pi / (b * v)) := by
      unfold difVal; ring
    rw [hdif_eq, hsplit_G, hth]
    have hsum_sh : (∑ t ∈ Finset.Icc 3 Smax, (n : ℝ) * ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ))) =
        (n : ℝ) * ∑ t ∈ Finset.Icc 3 Smax, ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    dsimp [C_const]
    have hcancel_pi : (n : ℝ) * (Real.pi / (b * v)) = (n : ℝ) * Real.pi / (b * v) := by ring
    have hloss_const2 : 32 * C_tr * v * Real.exp (-2 * v) ≤ 32 * C_tr * v * Real.exp (-v) :=
      mul_le_mul_of_nonneg_left he2_le (show 0 ≤ 32 * C_tr * v by dsimp [C_tr]; positivity)
    have hne_eq : (∑ i : Fin n, ∑ j : Fin n,
        if ¬ i = j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ ¬ edge x i j then Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) else 0 := rfl
    have hexp_th : (n : ℝ) * ((1 + 6 * Real.exp (-v) +
        (∑ t ∈ Finset.Icc 3 Smax, ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ))) +
        (∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0)) - Real.pi / (b * v)) =
        (n : ℝ) + 6 * (n : ℝ) * Real.exp (-v) +
        (n : ℝ) * (∑ t ∈ Finset.Icc 3 Smax, ((shellSet t).card : ℝ) * Real.exp (-v * (t : ℝ))) +
        (n : ℝ) * (∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) -
        (n : ℝ) * (Real.pi / (b * v)) := by ring
    rw [hne_eq, hexp_th]
    linarith only [hM_le, hcancel_pi, htail, hnear_v, hnonedge_lb, hsum_sh, hlhs_simp, hloss_sr, hloss_const, hloss_const2, hsr_abs, he_le_ve]
  -- Integrate `hpt` over `Set.Ici V` against `v ^ (s / 2 - 1)`!
  have hdif_int : IntegrableOn (fun v : ℝ => difVal x v * v ^ (s / 2 - 1)) (Ici V) :=
    (difVal_integrableOn hx.1 hn_pos hs1 hs2).mono_set (fun v hv => by change V ≤ v at hv; change 0 < v; linarith only [hv, hV6])
  have hlow_int : IntegrableOn (fun v : ℝ => (c₀ * S_r - C_const) * (v ^ (s / 2) * Real.exp (-v))) (Ici V) :=
    hpow_int.const_mul (c₀ * S_r - C_const)
  have hmono := setIntegral_mono_on hlow_int hdif_int measurableSet_Ici fun v hv => by
    have hv_pos : 0 < v := by change V ≤ v at hv; linarith only [hv, hV6]
    have hm := mul_le_mul_of_nonneg_right (hpt v hv) (Real.rpow_nonneg hv_pos.le (s / 2 - 1))
    have hvp : v * v ^ (s / 2 - 1) = v ^ (s / 2) := by
      rw [show v * v ^ (s / 2 - 1) = v ^ (1 : ℝ) * v ^ (s / 2 - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hv_pos]; congr 1; ring
    have hlhs : (c₀ * v * Real.exp (-v) * S_r - C_const * v * Real.exp (-v)) * v ^ (s / 2 - 1) =
        (c₀ * S_r - C_const) * (v ^ (s / 2) * Real.exp (-v)) := by
      calc _ = (c₀ * S_r - C_const) * (v * v ^ (s / 2 - 1) * Real.exp (-v)) := by ring
        _ = (c₀ * S_r - C_const) * (v ^ (s / 2) * Real.exp (-v)) := by rw [hvp]
    linarith only [hm, hlhs]
  rw [integral_const_mul] at hmono
  change (c₀ * S_r - C_const) * K_int ≤ _ at hmono
  dsimp only [S_r, edgeLen] at hmono
  linarith only [hmono]

end GeoSmoothMellin

