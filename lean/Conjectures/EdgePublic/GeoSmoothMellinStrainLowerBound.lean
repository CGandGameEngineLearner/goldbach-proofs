import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidLambert
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShells

/-!
  Proof of the Mellin-transformed strain lower bound for spherical nets,
  following EDGE-Public papers/spherical-energy-and-magnetic-vortices/D1/paper.md#L237-L435
  (sections LB1 through LB14).
  Splits the Mellin integral over (0, ∞) into (0, 1/log H), [1/log H, V], and [V, ∞),
  applying the low-Gaussian, intermediate Lambert-averaged Beurling, and steep-Gaussian
  multi-shell unfolding lower bounds, then removing the non-cocyclicity hypothesis noFour
  by an arbitrarily small perturbation.
-/

noncomputable section

theorem Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

let b := Real.sqrt 3/2
let L := fun p : ℤ × ℤ => ((p.1:ℂ)+(p.2:ℂ)*((1:ℂ)/2+Complex.I*(b:ℂ)))
let dual := fun p : ℤ × ℤ => (p.1:ℂ)+Complex.I*((((p.2:ℝ)-(p.1:ℝ)/2)/b:ℝ):ℂ)
let aux := ∀ v : ℝ, 0 < v → ∃ f : ℂ → ℝ,
 ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧ (∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1+‖z‖)^k*‖iteratedFDeriv ℝ j f z‖ ≤ C) ∧
 (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
 (∀ z, f z ≤ Real.exp (-v*‖z‖^2)) ∧
 (∀ p, p ≠ (0,0) → f (L p) = Real.exp (-v*‖L p‖^2)) ∧
 let FT := fun w : ℂ => ∫ z : ℂ, f z * Real.cos (2*Real.pi*(z.re*w.re+z.im*w.im))
 (∀ w, 0 ≤ FT w) ∧ (∀ p, p ≠ (0,0) → FT (dual p) = 0)

let H := fun n : ℕ => Real.sqrt ((Real.sqrt 3/2)*(n:ℝ)/(4*Real.pi))
let edge := fun {n : ℕ} (x : Fin n → X) (i j : Fin n) =>
 i ≠ j ∧ ∃ z : X, sphere z ∧ dot z (x i) = dot z (x j) ∧
 ∀ k, k ≠ i → k ≠ j → dot z (x k) < dot z (x i)
let strain := fun (n : ℕ) (x : Fin n → X) (D : X → Prop) =>
 ∑ i, ∑ j, if edge x i j ∧ D (x i) then (H n*chord (x i) (x j)-1)^2 else (0:ℝ)
let net := fun (q Q : ℝ) (n : ℕ) (x : Fin n → X) => good n x ∧
 (∀ i j, i ≠ j → q ≤ H n*chord (x i) (x j)) ∧
 (∀ z, sphere z → ∃ i, H n*chord z (x i) ≤ Q)

let dif := fun (n : ℕ) (x : Fin n → X) (v : ℝ) =>
 (∑ i, ∑ j, Real.exp (-v*(H n*chord (x i) (x j))^2)) -
 (n:ℝ)*Real.pi/(b*v)*(1-Real.exp (-4*H n^2*v)) -
 (n:ℝ)*((∑' p : ℤ × ℤ, Real.exp (-v*‖L p‖^2))-Real.pi/(b*v))
let M := fun (s κ : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∫ v in Set.Ioi (κ^2), dif n x v * v^(s/2-1)

aux → ∀ s q Q : ℝ, -2 < s → s ≤ 2 → 0 < q → 0 < Q →
 ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ n ≥ N, ∀ x, net q Q n x →
 c*strain n x (fun _ => True)-C*H n^((2:ℝ)/3)*(Real.log (H n))^((5:ℝ)/3-s/2) ≤ M s 0 n x)) := by
  classical
  dsimp only
  intro haux s q Q hs1 hs2 hq hQ
  have haux' : GeoSmoothMellin.AuxProp := haux
  set Q' : ℝ := max (2 * Q) 1
  have hQ'1 : 1 ≤ Q' := le_max_right _ _
  have hQ'_pos : 0 < Q' := by linarith only [hQ'1]
  obtain ⟨c, V, C_st, N_st, hc_pos, hV6, hC_st_pos, hsteep⟩ :=
    GeoSmoothMellin.steep_integral_bound hs1 hs2 (show 0 < q / 2 by linarith only [hq]) hQ'1
  obtain ⟨C_lo, hC_lo_pos, hlow⟩ := GeoSmoothMellin.low_integral_bound
  obtain ⟨C_mid, N_mid, hC_mid_pos, hmid⟩ :=
    GeoSmoothMellin.mid_integral_bound haux' hs1 hs2 (show 0 < q / 2 by linarith only [hq]) hQ'_pos (by linarith only [hV6])
  let N_H : ℕ := Nat.ceil ((4 * Real.pi / GeoSmoothMellin.b) * Real.exp (2 * Real.exp 1)) + 1
  let N₀ : ℕ := max (max N_st N_mid) (max N_H 3)
  let C_tot : ℝ := C_mid + C_lo + C_st
  refine ⟨c, C_tot, max N₀ 1, hc_pos, by dsimp [C_tot]; positivity, fun n hn x hx => ?_⟩
  have hmain : ∀ m ≥ N₀, ∀ y : Fin m → GeoCD.X, GeoCD.net (q / 2) (2 * Q) m y → GeoCD.noFour y →
      c * (∑ i, ∑ j, if GeoCD.edge y i j then (GeoCD.H m * GeoCD.chord (y i) (y j) - 1) ^ 2 else 0) -
        C_tot * GeoCD.H m ^ ((2 : ℝ) / 3) * (Real.log (GeoCD.H m)) ^ ((5 : ℝ) / 3 - s / 2) ≤
      GeoSmoothMellin.Mval s 0 y := by
    intro m hm y hy h4
    have hm_st : m ≥ N_st := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
    have hm_mid : m ≥ N_mid := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
    have hm_H : m ≥ N_H := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm_pos : 0 < m := by omega
    have hy' : GeoCD.net (q / 2) Q' m y :=
      ⟨hy.1, hy.2.1, fun z hz => by
        obtain ⟨i, hi⟩ := hy.2.2 z hz
        exact ⟨i, hi.trans (le_max_left _ _)⟩⟩
    have hH_exp : Real.exp (Real.exp 1) ≤ GeoCD.H m := by
      have hm_ge : (4 * Real.pi / GeoSmoothMellin.b) * Real.exp (2 * Real.exp 1) ≤ (m : ℝ) := by
        have := Nat.le_ceil ((4 * Real.pi / GeoSmoothMellin.b) * Real.exp (2 * Real.exp 1))
        exact this.trans (by exact_mod_cast (by omega : _ ≤ m))
      have hsq : Real.exp (2 * Real.exp 1) ≤ GeoCD.H m ^ 2 := by
        rw [GeoSmoothMellin.H_sq]
        have hb : 0 < GeoSmoothMellin.b := GeoSmoothMellin.b_pos
        have hmul := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ GeoSmoothMellin.b / (4 * Real.pi) by positivity)
        have hlhs : GeoSmoothMellin.b / (4 * Real.pi) * ((4 * Real.pi / GeoSmoothMellin.b) * Real.exp (2 * Real.exp 1)) =
            Real.exp (2 * Real.exp 1) := by field_simp [hb.ne', Real.pi_pos.ne']
        have hrhs : GeoSmoothMellin.b / (4 * Real.pi) * (m : ℝ) = GeoSmoothMellin.b * (m : ℝ) / (4 * Real.pi) := by ring
        rw [hlhs, hrhs] at hmul; exact hmul
      have hsq' : Real.exp (Real.exp 1) ^ 2 ≤ GeoCD.H m ^ 2 := by
        rw [← Real.exp_nat_mul]; simpa [Nat.cast_ofNat] using hsq
      have hHm_pos : 0 < GeoCD.H m :=
        Real.sqrt_pos.mpr (show 0 < (Real.sqrt 3 / 2) * (m : ℝ) / (4 * Real.pi) by positivity)
      nlinarith only [hsq', Real.exp_pos (Real.exp 1), hHm_pos]
    have hH_e1 : Real.exp 1 ≤ GeoCD.H m :=
      (Real.exp_le_exp.mpr (by linarith only [Real.add_one_le_exp (1 : ℝ)])).trans hH_exp
    have hlog_ge : Real.exp 1 ≤ Real.log (GeoCD.H m) := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hH_exp
    have hlog_gt1 : 1 < Real.log (GeoCD.H m) := by linarith only [hlog_ge, Real.add_one_le_exp (1 : ℝ)]
    have hu_pos : 0 < 1 / Real.log (GeoCD.H m) := by positivity
    have hu_lt_V : 1 / Real.log (GeoCD.H m) < V :=
      lt_of_lt_of_le (div_lt_one (by linarith only [hlog_gt1]) |>.mpr hlog_gt1) (by linarith only [hV6])
    have hint := GeoSmoothMellin.difVal_integrableOn hy'.1 hm_pos hs1 hs2
    have hsplit : GeoSmoothMellin.Mval s 0 y =
        (∫ v in Set.Ioo (0 : ℝ) (1 / Real.log (GeoCD.H m)), GeoSmoothMellin.difVal y v * v ^ (s / 2 - 1)) +
        (∫ v in Set.Icc (1 / Real.log (GeoCD.H m)) V, GeoSmoothMellin.difVal y v * v ^ (s / 2 - 1)) +
        (∫ v in Set.Ici V, GeoSmoothMellin.difVal y v * v ^ (s / 2 - 1)) := by
      change (∫ v in Set.Ioi ((0 : ℝ) ^ 2), GeoSmoothMellin.difVal y v * v ^ (s / 2 - 1)) = _
      rw [show ((0 : ℝ) ^ 2) = 0 by norm_num]
      have hunion1 : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (1 / Real.log (GeoCD.H m)) ∪ Set.Ici (1 / Real.log (GeoCD.H m)) := by
        ext v; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hv; exact (lt_or_ge v _).imp (fun h => ⟨hv, h⟩) id
        · rintro (⟨hv, _⟩ | hv); exact hv; exact lt_of_lt_of_le hu_pos hv
      have hunion2 : Set.Ici (1 / Real.log (GeoCD.H m)) = Set.Icc (1 / Real.log (GeoCD.H m)) V ∪ Set.Ioi V := by
        ext v; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
        constructor
        · intro hv; exact (le_or_gt v V).imp (fun h => ⟨hv, h⟩) id
        · rintro (⟨hv, _⟩ | hv); exact hv; exact le_trans hu_lt_V.le hv.le
      have hdisj1 : Disjoint (Set.Ioo (0 : ℝ) (1 / Real.log (GeoCD.H m))) (Set.Ici (1 / Real.log (GeoCD.H m))) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.2.not_ge h2
      have hdisj2 : Disjoint (Set.Icc (1 / Real.log (GeoCD.H m)) V) (Set.Ioi V) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.2.not_gt h2
      rw [hunion1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Ici
        (hint.mono_set fun _ hv => hv.1) (hint.mono_set fun _ hv => lt_of_lt_of_le hu_pos hv)]
      rw [hunion2, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
        (hint.mono_set fun _ hv => lt_of_lt_of_le hu_pos hv.1)
        (hint.mono_set fun _ hv => lt_trans hu_pos (lt_trans hu_lt_V hv))]
      rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, add_assoc]
    have h1 := hlow hs1 hs2 hy'.1 hm_pos hH_e1
    have h2 := hmid m hm_mid y hy'
    have h3 := hsteep hm_st y hy' h4
    have hfac_ge1 : (1 : ℝ) ≤ GeoCD.H m ^ ((2 : ℝ) / 3) * (Real.log (GeoCD.H m)) ^ ((5 : ℝ) / 3 - s / 2) := by
      have ha : (1 : ℝ) ≤ GeoCD.H m ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith only [hH_e1, Real.add_one_le_exp (1 : ℝ)]) (by norm_num)
      have hb : (1 : ℝ) ≤ (Real.log (GeoCD.H m)) ^ ((5 : ℝ) / 3 - s / 2) :=
        Real.one_le_rpow hlog_gt1.le (by linarith only [hs2])
      nlinarith only [ha, hb]
    rw [hsplit]
    dsimp [C_tot]
    nlinarith only [h1, h2, h3, hfac_ge1, hC_lo_pos, hC_st_pos]
  have hred := GeoSmoothMellin.reduce_to_noFour hs1 hs2 hq hQ hc_pos hmain hn hx
  convert hred using 1
  · congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [GeoCD.H, GeoCD.chord, GeoCD.edge, GeoCD.dot, GeoCD.sphere, and_true]
    congr 1
  · simp only [GeoSmoothMellin.Mval, GeoSmoothMellin.difVal, GeoSmoothMellin.latL, GeoSmoothMellin.b, GeoCD.H, GeoCD.chord,
      GeoSmoothMellin.Gsum, GeoSmoothMellin.Mcont, GeoSmoothMellin.Theta, show ((0 : ℝ) ^ 2) = 0 by norm_num]
