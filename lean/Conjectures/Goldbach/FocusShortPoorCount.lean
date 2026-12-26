import Mathlib
import Conjectures.Goldbach.AtgShortLossLogSaving
import Conjectures.Goldbach.RedWeightedMultiplicity

-- ATG D02: a loss of at least 1/4 costs at least 1/16 of the square sum.
private theorem focus_markov (n : ℕ) (hn : 1 < (n : ℝ)) (L : ℕ → ℝ)
    (B : Finset ℕ) (hs : B ⊆ Finset.range (Nat.sqrt n))
    (hl : ∀ j ∈ B, 1 / 4 ≤ L (n + 2*j))
    (hv : (∑ j ∈ Finset.range (Nat.sqrt n), L (n+2*j)^2) ≤
      (Nat.sqrt n : ℝ) / Real.log n) :
    (B.card : ℝ) * Real.log n ≤ 16 * (Nat.sqrt n : ℝ) := by
  have h : (B.card : ℝ) * (1/16) ≤ (Nat.sqrt n : ℝ) / Real.log n := by
    calc
      _ = ∑ _j ∈ B, (1/16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ B, L (n+2*j)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        nlinarith [hl j hj, sq_nonneg (L (n+2*j) - 1/4)]
      _ ≤ ∑ j ∈ Finset.range (Nat.sqrt n), L (n+2*j)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hv
  linarith only [(le_div_iff₀ (Real.log_pos hn)).mp h]

-- Red team R03: ordered representations, including the possible midpoint.
private theorem focus_reflect (n j : ℕ) :
    ((Finset.Icc 3 (n+2*j-3)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card ≤
    2 * ((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card + 2*j := by
  let m := n+2*j
  let A := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (m-x).Prime
  let D := Finset.Ioc (n/2) (n/2+j)
  let T := A ∪ D
  let S := (Finset.Icc 3 (m-3)).filter fun x => x.Prime ∧ (m-x).Prime
  have left (x : ℕ) (hx : 3 ≤ x) (hx' : x ≤ m/2) (hp : x.Prime) (hq : (m-x).Prime) :
      x ∈ T := by
    apply Finset.mem_union.mpr
    by_cases h : x ≤ n/2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,h⟩,hp,hq⟩)
    · exact Or.inr (Finset.mem_Ioc.mpr ⟨by omega, by dsimp [m] at hx'; omega⟩)
  have hs : S ⊆ T ∪ T.image (fun y => m-y) := by
    intro x hx
    obtain ⟨hI,hp,hq⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3,hm⟩ := Finset.mem_Icc.mp hI
    apply Finset.mem_union.mpr
    by_cases h : x ≤ m/2
    · exact Or.inl (left x h3 h hp hq)
    · have he : m-(m-x) = x := by omega
      have hy := left (m-x) (by omega) (by omega) hq (by rw [he]; exact hp)
      exact Or.inr (Finset.mem_image.mpr ⟨m-x,hy,he⟩)
  have hd : D.card = j := by simp [D, Nat.card_Ioc]
  have ht : T.card ≤ A.card + D.card := Finset.card_union_le _ _
  have hi : (T.image (fun y => m-y)).card ≤ T.card := Finset.card_image_le
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change S.card ≤ 2*A.card + 2*j
  omega

/- Sources at 26e6688ad7eb021b11986cf44a962adadd13daad in goldbach-proofs:
AtgWheelAssembly, especially AtgWheel.quarter, and AtgQuarterWeightedTransfer.
We retain the diagonal term instead of assuming the prime sum vanishes. -/
open Finset Real intervalIntegral

-- Pointwise adaptation of Conjectures.Goldbach.RedWeightedMultiplicity (R03).
-- Keep its three uniform thresholds, but impose the minor bound only at n.
private theorem focus_point : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let G (n : ℕ) := ∑ x ∈ S n, l x * l (n-x)
  exact ∃ N : ℕ, 40003 ≤ N ∧ ∀ n ≥ N, Even n → -(1/4:ℝ)*n ≤ cutArc n →
    (n:ℝ) ≤ 20 * ((S n).card:ℝ) * l n ^ 2) := by
  classical
  intro Ev l pr model err wave J r₀ arc major minor cutArc S G
  obtain ⟨N1, hN1_40, hN1⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgOriginResidualSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := Conjectures.Goldbach.AtgResidualMajor
  refine ⟨max 4000000 (max (max N1 N2) N3), le_trans (by decide : 40003 ≤ 4000000) (le_max_left _ _), ?_⟩
  intro n hbig heven hcut_n
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  have hlarge : (4000000 : ℝ) ≤ n := by
    exact_mod_cast (show 4000000 ≤ n from (le_max_left _ _).trans hbig)
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_r : (40003 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN1 n hn1 heven
  have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN2 n hn2 heven
  have hres_maj : -(8 / 100 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n :=
    hN3 n hn3 heven
  have hfull_mm : (45 / 128 : ℝ) * (n : ℝ) - 32 ≤
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
    have hcounts := (WT.counts n hn40 heven).2
    have hB : (n : ℝ) ≤ 10 * ((WT.B n).card : ℝ) + 90 := by
      exact_mod_cast (show n ≤ 10 * (WT.B n).card + 90 by omega)
    have hF_eq : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), WT.F n t) =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
      apply intervalIntegral.integral_congr
      intro t _
      let P (x : ℕ) (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x * t)
      have hw : AtgWheel.wave n AtgWheel.model t = ∑ x ∈ WT.A n, (15 / 4 : ℂ) * P x t := by
        unfold AtgWheel.wave AtgWheel.model WT.A P
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      change WT.F n t = (AtgWheel.wave n AtgWheel.model t * AtgWheel.wave n AtgWheel.model t *
        Complex.exp (-2 * Real.pi * Complex.I * n * t)).re
      rw [hw, Finset.sum_mul_sum, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro y _
      let u : ℝ := 2 * Real.pi * (x + (y : ℝ) - n) * t
      have eq : (15 / 4 : ℂ) * P x t * (15 / 4 * P y t) * Complex.exp (-2 * Real.pi * Complex.I * n * t) =
          ((225 / 16 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
        unfold P u
        rw [show ∀ a b c : ℂ, 15 / 4 * a * (15 / 4 * b) * c = 225 / 16 * (a * b * c) by intros; ring,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 2 <;> ring
      rw [eq, Complex.re_ofReal_mul]
      simp [WT.K, Complex.exp_re, u]
    have hval := WT.full n heven
    rw [hF_eq] at hval
    rw [hval]
    linarith
  have hfull_split :
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t) +
        2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) +
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t) := by
    have hw (t : ℝ) : AtgWheel.wave n AtgWheel.pr t =
        AtgWheel.wave n AtgWheel.model t + AtgWheel.wave n AtgWheel.err t := by
      unfold AtgWheel.wave AtgWheel.err
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    have heq : AtgWheel.J n AtgWheel.pr AtgWheel.pr = fun t =>
        AtgWheel.J n AtgWheel.model AtgWheel.model t +
          2 * AtgWheel.J n AtgWheel.model AtgWheel.err t +
          AtgWheel.J n AtgWheel.err AtgWheel.err t := by
      ext t
      unfold AtgWheel.J
      rw [hw]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have ha := (AtgWheel.cont n AtgWheel.model AtgWheel.model).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    have hb := (show Continuous (fun t => 2 * AtgWheel.J n AtgWheel.model AtgWheel.err t) from
      continuous_const.mul (AtgWheel.cont n AtgWheel.model AtgWheel.err)).intervalIntegrable
      (0 : ℝ) (1 / 4 : ℝ) (μ := MeasureTheory.volume)
    have hc := (AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    rw [heq, intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul]
  have hee_split :
      (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t) +
        AtgWheel.arc n AtgWheel.err AtgWheel.err =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)

  have hcount : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      G n / 4 := AtgWheel.redWeightedPairCount n (by omega : 6 ≤ n) heven
  have hme_lo := (abs_le.mp hfull_me).1
  have horig_lo := (abs_le.mp horig_ee).1
  have hmass : (n:ℝ) ≤ 20 * G n := by
    linarith only [hlarge, hfull_mm, hme_lo, horig_lo, hres_maj, hcut_n, hfull_split, hee_split, hcount]
  have hUpper : G n ≤ (S n).card * l n ^ 2 := by
    calc
      G n ≤ ∑ _x ∈ S n, l n ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        have hx1 : 1 ≤ x := by omega
        have hy1 : 1 ≤ n - x := by omega
        have hxn : x ≤ n := by omega
        rw [sq]
        exact mul_le_mul
          (Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxn))
          (Real.log_le_log (by exact_mod_cast (show 0 < n-x by omega)) (by exact_mod_cast Nat.sub_le n x))
          (Real.log_nonneg (by exact_mod_cast hy1))
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      _ = (S n).card * l n ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [mul_assoc]
  exact hmass.trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))

-- A single cutoff for all the moving endpoints. Put u = n^(1/8).
private theorem focus_endpoint (n j : ℕ) (hn : 256^8 ≤ n) (hj : j < Nat.sqrt n) :
    160 * (j:ℝ) * Real.log n ^ 2 ≤ (n:ℝ) / 2 := by
  have hn' : (256:ℝ)^8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  let u := Real.exp (Real.log n / 8)
  have hu : 0 < u := Real.exp_pos _
  have he : u^8 = (n:ℝ) := by
    unfold u
    rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ) * (Real.log n / 8) = Real.log n by ring,
      Real.exp_log hn0]
  have hub : 256 ≤ u := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hu.le (by decide : (8:ℕ) ≠ 0)
    linarith only [he, hn', hh]
  have hj2 : (j:ℝ)^2 ≤ (n:ℝ) := by
    have hjj : j * j ≤ n := (Nat.mul_le_mul hj.le hj.le).trans (Nat.sqrt_le n)
    rw [sq]
    exact_mod_cast hjj
  have hju : (j:ℝ) ≤ u^4 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [← pow_mul] at hh
    norm_num at hh
    linarith only [hh, hj2, he]
  have hlog : Real.log n ≤ 8*u := by
    have h : Real.log n / 8 + 1 ≤ u := Real.add_one_le_exp _
    linarith only [h]
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hu2 : 20480 ≤ u^2 := by nlinarith only [hub, sq_nonneg (u-256)]
  calc
    _ ≤ 160 * u^4 * (8*u)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hju (by norm_num))
        (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)
    _ = 20480 * u^6 / 2 := by ring
    _ ≤ u^2 * u^6 / 2 := by gcongr
    _ = (n:ℝ) / 2 := by rw [← he]; ring

private theorem focus_transfer (n j : ℕ) (hn : 256^8 ≤ n) (hj : j < Nat.sqrt n)
    (hcount : ((n+2*j:ℕ):ℝ) ≤ 20 *
      (((Finset.Icc 3 (n+2*j-3)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card:ℝ) *
        Real.log (n+2*j:ℕ)^2) :
    (n:ℝ) ≤ 1000 * (((Finset.Icc 3 (n/2)).filter fun x =>
      x.Prime ∧ (n+2*j-x).Prime).card:ℝ) * Real.log n ^ 2 := by
  let a := ((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card
  let b := ((Finset.Icc 3 (n+2*j-3)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card
  have hb : (b:ℝ) ≤ 2*(a:ℝ) + 2*(j:ℝ) := by exact_mod_cast focus_reflect n j
  have hn3 : 3 ≤ n := by omega
  have hjn : j ≤ n := by
    have hs : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h1 : 1 ≤ Nat.sqrt n := by omega
    have ht := Nat.mul_le_mul_left (Nat.sqrt n) h1
    rw [Nat.mul_one] at ht
    exact hj.le.trans (ht.trans hs)
  have hm : n+2*j ≤ n^2 := by nlinarith
  have hpos : (1:ℝ) ≤ ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+2*j by omega)
  have hlog : Real.log (n+2*j:ℕ) ≤ 2*Real.log n := by
    have h := Real.log_le_log (by linarith : (0:ℝ) < ((n+2*j:ℕ):ℝ))
      (show ((n+2*j:ℕ):ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hm)
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hN : (n:ℝ) ≤ 160 * (a:ℝ) * Real.log n ^ 2 + 160 * (j:ℝ) * Real.log n ^ 2 := by
    calc
      _ ≤ ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show n ≤ n+2*j by omega)
      _ ≤ 20 * (b:ℝ) * Real.log (n+2*j:ℕ)^2 := hcount
      _ ≤ 20 * (2*(a:ℝ) + 2*(j:ℝ)) * (2*Real.log n)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
          (pow_le_pow_left₀ (Real.log_nonneg hpos) hlog 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  change (n:ℝ) ≤ 1000 * (a:ℝ) * Real.log n ^ 2
  have ha : 0 ≤ (a:ℝ) * Real.log n ^ 2 := by positivity
  linarith only [hN, ha, focus_endpoint n j hn hj]

private theorem focus_combine (c : ℕ → ℝ)
    (hp : ∃ N : ℕ, 40003 ≤ N ∧ ∀ m ≥ N, Even m → -(1/4:ℝ)*m ≤ c m →
      (m:ℝ) ≤ 20 * (((Finset.Icc 3 (m-3)).filter fun x => x.Prime ∧ (m-x).Prime).card:ℝ) *
        Real.log m ^ 2)
    (hv : ∃ N : ℕ, 40003 ≤ N ∧ ∀ n ≥ N, Even n →
      (∑ j ∈ Finset.range (Nat.sqrt n), (max (0:ℝ) (-(c (n+2*j))/((n+2*j:ℕ):ℝ)))^2) ≤
        (Nat.sqrt n:ℝ) / Real.log n) :
    ∃ N : ℕ, 40003 ≤ N ∧ ∀ n ≥ N, Even n → ∀ B : Finset ℕ,
      (∀ j ∈ B, j < Nat.sqrt n ∧ ¬ ((n:ℝ) ≤ 1000 *
        (((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card:ℝ) *
          Real.log n ^ 2)) → (B.card:ℝ) * Real.log n ≤ 16 * (Nat.sqrt n:ℝ) := by
  obtain ⟨P,hP,hpoint⟩ := hp
  obtain ⟨V,_,hvar⟩ := hv
  refine ⟨max P (max V (256^8)), hP.trans (le_max_left _ _), ?_⟩
  intro n hn he B hB
  have hn1 : (1:ℝ) < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hsub : B ⊆ Finset.range (Nat.sqrt n) := by
    intro j hj
    exact Finset.mem_range.mpr (hB j hj).1
  refine focus_markov n hn1 (fun m => max (0:ℝ) (-(c m)/(m:ℝ))) B hsub ?_
    (hvar n (by omega) he)
  intro j hj
  obtain ⟨hj',hpoor⟩ := hB j hj
  have hev : Even (n+2*j) := he.add (even_two_mul j)
  have hc : c (n+2*j) < -(1/4:ℝ) * ((n+2*j:ℕ):ℝ) := by
    by_contra! hg
    exact hpoor (focus_transfer n j (by omega) hj' (hpoint _ (by omega) hev hg))
  have hm : (0:ℝ) < ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
  apply le_max_of_le_right
  apply (le_div_iff₀ hm).mpr
  linarith only [hc]

theorem Conjectures.Goldbach.FocusShortPoorCount : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ)) := by
  classical
  intro Ev H l S W A rich
  obtain ⟨N,hN,h⟩ := focus_combine _ focus_point Conjectures.Goldbach.AtgShortLossLogSaving
  refine ⟨N,hN,?_⟩
  intro n hn he
  apply h n hn he ((W n).filter fun j => ¬ rich n j)
  intro j hj
  obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hj
  exact ⟨(Finset.mem_Ico.mp hw).2,hr⟩
