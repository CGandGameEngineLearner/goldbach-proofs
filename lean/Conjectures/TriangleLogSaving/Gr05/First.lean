import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Dc06.Bulk
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Our DC06 and GV03 estimates, using EstermannAlmostAllPolylog (registry seed)
-- and GRH by Levent Alpöge with Claude with the community GrhProgressionError.
open Finset Filter Real
open scoped Classical Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
noncomputable section
namespace Crown

private theorem firstNN (x : ℕ) : 0 ≤ pw x := by
  unfold pw
  split
  · rename_i h
    exact log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem firstPay (N n z u : ℕ) : 0 ≤ pay N n z u := by
  unfold pay
  split
  · exact mul_nonneg (mul_nonneg (firstNN _) (firstNN _)) (firstNN _)
  · exact le_rfl

private theorem firstAP : ∀ᶠ N : ℕ in atTop, ∀ p ∈ area N,
    (N:ℝ)/2 ≤ ∑ n ∈ targ N, pw (n-p) := by
  obtain ⟨C,hC,h⟩ := CellP.progress
  have ht : Tendsto (fun N : ℕ => ((24*N : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show n ≤ 24*n by omega) tendsto_id)
  have hr := ((isLittleO_log_rpow_rpow_atTop (2:ℕ) (by norm_num : (0:ℝ)<1/2)).comp_tendsto ht).bound
    (show 0 < 1/(48*C) by positivity)
  filter_upwards [hr,eventually_ge_atTop (100:ℕ)] with N hR hN
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  let x := 24*N
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by unfold x; omega)
  have hs := log_nonneg hx
  change ‖(log x)^((2:ℕ):ℝ)‖ ≤ _ * ‖(x:ℝ)^((1:ℝ)/2)‖ at hR
  rw [rpow_natCast, ← sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sqrt_nonneg _)] at hR
  have he : C * CellP.tau x ^ 4 * sqrt x ≤ (N:ℝ)/2 := by
    rw [CellP.tau, show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hs]
    calc
      _ ≤ C * (1/(48*C)*sqrt x) * sqrt x := by gcongr
      _ = (N:ℝ)/2 := by
        rw [mul_assoc C, mul_assoc (1 / (48 * C)), mul_self_sqrt (by positivity)]
        unfold x
        push_cast
        field_simp
        norm_num
  have hh := h x 1 0 (22*N-p) (23*N-p) (by unfold x; omega) one_pos
    (by unfold x; omega) (by simp) (by omega) (by unfold x; omega)
  simp only [Nat.mod_one, filter_true, Nat.totient_one, Nat.cast_one, div_one,
    show 23*N-p-(22*N-p) = N by omega] at hh
  have hh' : (N:ℝ)/2 ≤ ∑ t ∈ Ico (22*N-p) (23*N-p), pw t := by
    change (N:ℝ)/2 ≤ ∑ t ∈ Ico (22*N-p) (23*N-p), CellP.tw t
    linarith only [(abs_le.mp hh).1, he]
  apply hh'.trans
  let S := Ico (22*N-p) (23*N-p)
  calc
    _ = ∑ n ∈ S.image (fun t => t+p), pw (n-p) := by
      rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
      simp [S]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => firstNN _)
      intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      have := mem_Ico.mp ht
      exact mem_Icc.mpr (by omega)

private theorem firstRow {N z : ℕ} (hN : 100 ≤ N) (hz : z ∈ cent N)
    (hg : 2*z ∉ LongE.thin (24*N))
    (hap : ∀ p ∈ area N, (N:ℝ)/2 ≤ ∑ n ∈ targ N, pw (n-p)) :
    (N:ℝ)^2 / 2304 ≤ ∑ n ∈ targ N, ∑ u ∈ off N, pay N n z u := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  have hm : 2*z ∈ target (24*N) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), even_two_mul _, by omega⟩
  have hh : (length (24*N):ℝ)/576 ≤ rep (24*N) (2*z) :=
    le_of_not_gt fun h => hg (mem_filter.mpr ⟨hm,h.le⟩)
  have hd : (N:ℝ) ≤ 2 * (length (24*N):ℝ) := by
    exact_mod_cast (show N ≤ 2 * length (24*N) by unfold length; omega)
  let S := (band (24*N)).filter fun p => 2*z-p ∈ band (24*N) ∧ p ≤ 2*z
  let f := fun p : ℕ => p + 4*N-z
  have hmem (p : ℕ) (hp : p ∈ S) :
      p ∈ area N ∧ 2*z-p ∈ area N ∧ f p ∈ off N ∧ hi N z (f p) = p ∧ lo N z (f p) = 2*z-p := by
    simp only [S, band, mem_filter, mem_range] at hp
    simp only [area, off, mem_Icc, hi, lo, f]
    omega
  have hf : Set.InjOn f ↑S := by
    intro p hp q hq eq
    rw [← (hmem p hp).2.2.2.1, ← (hmem q hq).2.2.2.1, eq]
  rw [sum_comm]
  calc
    _ ≤ rep (24*N) (2*z) * ((N:ℝ)/2) := by
      rw [sq]
      linarith only [mul_le_mul_of_nonneg_right (show (N:ℝ)/1152 ≤ rep (24*N) (2*z) by
        linarith only [hd,hh]) (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ ∑ u ∈ S.image f, ∑ n ∈ targ N, pay N n z u := by
      rw [sum_image hf]
      change (∑ p ∈ S, pw p * pw (2*z-p)) * _ ≤ _
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb,_,hi',lo'⟩ := hmem p hp
      simp only [pay, hi', lo', ha, hb, and_self, ite_true, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hap p ha) (mul_nonneg (firstNN _) (firstNN _))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sum_nonneg fun _ _ => firstPay _ _ _ _)
      intro u hu'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu'
      exact (hmem p hp).2.2.1

private theorem firstSquare {N : ℕ} (hN : 100 ≤ N) (s : ℕ → ℝ)
    (hs : (N:ℝ)^2 / 2304 ≤ ∑ n ∈ targ N, s n) :
    (N:ℝ)^3 / (2*2304^2) ≤ ∑ n ∈ targ N, (s n)^2 := by
  have hc : ((targ N).card:ℝ) ≤ 2 * N := by
    exact_mod_cast (show (targ N).card ≤ 2*N by rw [targ, Nat.card_Icc]; omega)
  have hq := sum_mul_sq_le_sq_mul_sq (targ N) (fun _ => (1:ℝ)) s
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hq
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_left _ hn
  linarith only [(pow_le_pow_left₀ (by positivity) hs 2).trans
    (hq.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _)))]

private theorem firstThin (c₀ : ℝ) (hc : 0 < c₀) :
    ∀ᶠ N : ℕ in atTop,
    (∑ z ∈ (cent N).filter (fun z => 2*z ∈ LongE.thin (24*N)), rough N z) * root N ≤
      c₀ * N / 2 := by
  obtain ⟨C,hC,h⟩ := LongE.band_many 2
  have ht : Tendsto (fun n : ℕ => 24*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 24*n by omega) tendsto_id
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually h, hl.eventually (eventually_ge_atTop (48*C/c₀)),
    hl.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℕ)] with N hn hlc hl1 hn1
  let x := 24*N
  change 48*C/c₀ ≤ log N at hlc
  change 1 ≤ log N at hl1
  have hx : log N ≤ log x := log_le_log (by positivity) (by exact_mod_cast (show N ≤ x by unfold x; omega))
  have hx1 : 1 ≤ log x := hl1.trans hx
  have hrs : root N ≤ log x := by
    unfold root level
    apply le_trans _ hx
    nlinarith only [hl1, sq_sqrt (show 0 ≤ log N by linarith only [hl1])]
  have hr : 0 ≤ root N := sqrt_nonneg _
  let S := (cent N).filter (fun z => 2*z ∈ LongE.thin x)
  have hs : S.card ≤ (LongE.thin x).card := by
    apply card_le_card_of_injOn (fun z => 2*z)
    · exact fun z hz => (mem_filter.mp hz).2
    · intro a _ b _ hab
      change 2*a = 2*b at hab
      omega
  have hm : (∑ z ∈ S, rough N z) ≤ ((LongE.thin x).card:ℝ) := by
    calc
      _ ≤ ∑ _z ∈ S, (1:ℝ) := by
        apply sum_le_sum
        intro z _
        unfold rough
        split <;> norm_num
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hm hr).trans ?_
  refine (mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < log x by linarith only [hx1])
  have hs' : 48*C ≤ log x * c₀ := (div_le_iff₀ hc).mp (hlc.trans hx)
  change ((LongE.thin x).card:ℝ) * log x ^ 2 ≤ C * (x:ℝ) at hn
  have hx' : (x:ℝ) = 24*(N:ℝ) := by unfold x; push_cast; rfl
  linarith only [hn, congrArg (C * ·) hx', mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) N)]

private theorem firstExpand (N : ℕ) :
    (∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, prizes N n u v (rough N)) =
    ∑ z ∈ cent N, rough N z * ∑ n ∈ targ N, (∑ u ∈ off N, pay N n z u)^2 := by
  rw [show (∑ z ∈ cent N, rough N z * ∑ n ∈ targ N, (∑ u ∈ off N, pay N n z u)^2) =
      ∑ n ∈ targ N, ∑ z ∈ cent N, rough N z * (∑ u ∈ off N, pay N n z u)^2 by
    simp_rw [mul_sum]
    rw [sum_comm]]
  apply sum_congr rfl
  intro n _
  simp only [prizes, sq, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

theorem first (c₀ : ℝ) (hc : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c₀ * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N →
    c*(N:ℝ)^4 ≤ (∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, prizes N n u v (rough N)) * root N := by
  refine ⟨c₀/(4*2304^2), by positivity, ?_⟩
  filter_upwards [firstAP, firstThin c₀ hc, eventually_ge_atTop (100:ℕ)] with N hap ht hN
  intro h
  let S := (cent N).filter fun z => 2*z ∉ LongE.thin (24*N)
  have hm : c₀ * N / 2 ≤ (∑ z ∈ S, rough N z) * root N := by
    rw [← sum_filter_add_sum_filter_not (cent N) (fun z => 2*z ∈ LongE.thin (24*N))
      (rough N), add_mul] at h
    unfold S
    linarith only [ht,h]
  have hr (z : ℕ) : 0 ≤ rough N z := by unfold rough; split <;> norm_num
  rw [firstExpand]
  calc
    _ = (c₀ * N / 2) * ((N:ℝ)^3 / (2*2304^2)) := by ring
    _ ≤ ((∑ z ∈ S, rough N z) * root N) * ((N:ℝ)^3 / (2*2304^2)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm, sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ cent N from filter_subset _ _) (fun z _ _ =>
          mul_nonneg (hr z) (sum_nonneg fun _ _ => sq_nonneg _)))
      intro z hz
      obtain ⟨hz',hg⟩ := mem_filter.mp hz
      exact mul_le_mul_of_nonneg_left (firstSquare hN _ (firstRow hN hz' hg hap)) (hr z)

end Crown
