import Conjectures.TriangleLogSaving.Gr05.Final

-- Adapted from our verified GR05 Beats and Abel, with d < N/2 on major arcs.
-- Uses our verified DC04 Fourier phase identities.
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AsymG.WideAux
open Crown

private theorem beatsAway (x : ℝ) :
    4 * |x - round x| ≤ ‖DR.e x - 1‖ := by
  let t := x - round x
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hp := Real.pi_pos
  have he : DR.e x = DR.e t := by
    have hr : DR.e (round x) = 1 := by
      unfold DR.e
      convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
      push_cast
      ring
    rw [← mul_one (DR.e t), ← hr, ← DR.e_add, show t + round x = x by unfold t; ring]
  rw [he, DR.e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.mul_abs_le_abs_sin (x := π * t) (by
    rw [abs_mul, abs_of_pos hp]
    nlinarith)
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h
  change 4 * |t| ≤ _
  linarith

private theorem beatsBound (d n : ℕ) (f : ℕ → ℂ) (w : ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hw : ∀ i, f (d+i) = w * f i) :
    ‖∑ i ∈ range n, f i‖ * ‖w - 1‖ ≤ 2*d := by
  have eq := sum_range_add f d n
  rw [Nat.add_comm d n, sum_range_add f n d] at eq
  simp_rw [hw, ← mul_sum] at eq
  have h (a : ℕ → ℕ) : ‖∑ i ∈ range d, f (a i)‖ ≤ d :=
    (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hf (a i)).trans (by simp))
  rw [← norm_mul, show (∑ i ∈ range n, f i) * (w - 1) =
      (∑ i ∈ range d, f (n+i)) - ∑ i ∈ range d, f i by
        rw [mul_sub, mul_one, mul_comm]; linear_combination -eq]
  exact (norm_sub_le _ _).trans ((add_le_add (h (n+·)) (h id)).trans (by linarith))

theorem beatsWide : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α → ∀ lo hi : ℕ, N ≤ 2*lo → hi ≤ 15*N → ∀ (d b : ℕ), 0 < d → (d:ℝ) ≤ (rack N)^2 →
   ‖∑ z ∈ (Icc lo hi).filter (fun (z : ℕ) => z % d = b % d), wave α z‖ * (rack N)^100 ≤ N := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  intro α ha l u _ _ d b hd hd'
  have ht : 1 ≤ rack N := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  unfold Far at ha
  have hk : 102 ≤ (500:ℕ) := by decide
  generalize (500:ℕ) = k at ha hk
  have hh := ha d (round (α*d)) hd (hd'.trans (pow_le_pow_right₀ ht (by omega)))
  let f (i : ℕ) := if (l+i) % d = b % d then wave α (l+i) else 0
  have hf (i : ℕ) : ‖f i‖ ≤ 1 := by
    unfold f
    split
    · exact (DR.norm_e _).le
    · simp
  have hw (i : ℕ) : f (d+i) = DR.e (α*d) * f i := by
    unfold f
    rw [show l+(d+i) = l+i+d by omega, Nat.add_mod_right]
    split
    · change DR.e (α * ↑(l+i+d)) = DR.e (α*d) * DR.e (α * ↑(l+i))
      rw [Nat.cast_add, mul_add, add_comm, DR.e_add]
    · simp
  rw [sum_filter, show Icc l u = Ico l (u+1) by ext; simp, sum_Ico_eq_sum_range]
  let S := ‖∑ i ∈ range (u+1-l), f i‖
  have h := beatsBound d (u+1-l) f _ hf hw
  have hs : 0 ≤ S := norm_nonneg _
  have h1 : S * (4 * |α*d - round (α*d)|) ≤ 2*d :=
    (mul_le_mul_of_nonneg_left (beatsAway _) hs).trans h
  have h2 : S * (rack N)^k ≤ N * (rack N)^2 :=
    (mul_le_mul_of_nonneg_left hh.le hs).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
  have hp : 0 < rack N := zero_lt_one.trans_le ht
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) hs).trans h2

-- Uses our verified GV03 Progress, based on GRH by Levent Alpöge with Claude
-- and the community proof GrhProgressionError.

private theorem abelBudget {T A B x u : ℝ} {m k r : ℕ} (ht : 300 ≤ T)
    (hp : 0 ≤ A) (hb : A ≤ 2*T^k) (hx : x*|B| ≤ T^m)
    (hu : u ≤ 16*x) (hr : k+m+1 ≤ r) :
    A + u * (8 * |B| * A) ≤ T^r := by
  have ht1 : 1 ≤ T := by linarith
  have hm := one_le_pow₀ ht1 (n:=m)
  have h1 : u * (8*|B| *A) ≤ 128*T^m*A := by
    calc _ ≤ 16*x * (8*|B| *A) := by gcongr
         _ = 128*(x*|B|)*A := by ring
         _ ≤ _ := by gcongr
  calc
    _ ≤ 129 * T^m * A := by nlinarith only [h1, mul_le_mul_of_nonneg_right hm hp]
    _ ≤ 129 * T^m * (2*T^k) := by gcongr
    _ = T^(k+m) * 258 := by rw [pow_add]; ring
    _ ≤ T^(k+m) * T := by gcongr; linarith
    _ = T^(k+m+1) := (pow_succ _ _).symm
    _ ≤ T^r := pow_le_pow_right₀ ht1 hr

private theorem abelLog (C : ℝ) (hc : 0 < C) (r : ℕ) (hr : 6000 ≤ r) :
    ∀ᶠ N : ℕ in atTop, C * CellP.tau (16*N)^4 * √(↑(16*N:ℕ):ℝ) ≤ rack N ^ r := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := ((isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (by norm_num : (0:ℝ)<1/10)).comp_tendsto ht).bound
      (by positivity : (0:ℝ)<1/(16*C))
  filter_upwards [hs, eventually_ge_atTop (16:ℕ)] with N hs hN
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h1 : (1:ℝ) ≤ N := by linarith
  have hl : 0 ≤ log (16*(N:ℝ)) := Real.log_nonneg (by linarith)
  have hm := Real.log_le_log (by positivity : 0 < 16*(N:ℝ))
    (show 16*(N:ℝ) ≤ (N:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hm
  push_cast at hm
  change ‖(log N)^(2:ℝ)‖ ≤ _ * ‖(N:ℝ)^(1/10:ℝ)‖ at hs
  norm_num [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hs
  field_simp at hs
  unfold CellP.tau rack
  push_cast
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hl,
    Real.sqrt_mul (by norm_num), show √(16:ℝ) = 4 by norm_num,
    ← Real.rpow_mul_natCast hp.le]
  calc
    _ ≤ C * (2*log N)^2 * (4*√N) := by gcongr
    _ = (log N)^2 * (16*C) * √N := by ring
    _ ≤ (N:ℝ)^(1/10:ℝ) * √N := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le h1
      linarith [show (6000:ℝ) ≤ r by exact_mod_cast hr]

private theorem abelSize {N : ℕ} (hn : (1:ℝ) ≤ N) {k : ℕ} (hk : k ≤ 10000) :
    rack N ^ k ≤ (N:ℝ) := by
  unfold rack
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply le_trans _ (Real.rpow_one (N:ℝ)).le
  apply Real.rpow_le_rpow_of_exponent_le hn
  linarith [show (k:ℝ) ≤ 10000 by exact_mod_cast hk]

private theorem abelPrime (N l u d b : ℕ) (β : ℝ) (hd : 0 < d)
    (hdn : 2*d < N) (hl : N ≤ 2*l) (h : l ≤ u)
    (A : ℝ) (hp : 0 ≤ A)
    (hs : b.Coprime d → ∀ v : ℕ, l ≤ v → v ≤ u →
      |(∑ z ∈ (Ico l v).filter (fun z => z % d = b % d), CellP.tw z) -
        ((v-l:ℕ):ℝ) / (d.totient:ℝ)| ≤ A) :
    ‖(∑ z ∈ (Ico l u).filter (fun z => z % d = b % d), (pw z:ℂ)*wave β z) -
      (if b.Coprime d then (∑ z ∈ Ico l u, wave β z)/(d.totient:ℂ) else 0)‖ ≤
      A + (u:ℝ) * (8 * |β| * A) := by
  by_cases hc : b.Coprime d
  · rw [ite_eq_left hc]
    have e := AbelAux.partialBound β l u d b pw (1/(d.totient:ℝ)) A h hp
      (fun v hv hv' => by rw [← div_eq_mul_one_div]; exact hs hc v hv hv')
    push_cast at e
    simpa only [div_eq_mul_inv, one_mul] using e
  rw [ite_eq_right hc, sum_eq_zero, sub_zero, norm_zero]
  · positivity
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  have hn : ¬i.Prime := by
    intro hi'
    have hg : Nat.ModEq d i b := hb
    have hic := hi'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd
      (by have := (mem_Ico.mp hi).1; omega))
    exact hc (by rw [Nat.coprime_iff_gcd_eq_one, ← hg.gcd_eq]; exact hic)
  simp [pw, hn]

theorem abelWide : ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, (N:ℝ)*|β| ≤ (rack N)^500 → ∀ lo hi : ℕ, N ≤ 2*lo → hi ≤ 15*N → ∀ (d b : ℕ), 0 < d → (d:ℝ) ≤ (rack N)^505 →
   let Z := ∑ z ∈ Icc lo hi, wave β z
   let I := (Icc lo hi).filter (fun (z : ℕ) => z % d = b % d)
   ‖(∑ z ∈ I, wave β z) - Z/d‖ ≤ (rack N)^1200 ∧
   ‖(∑ z ∈ I, (pw z : ℂ)*wave β z) - (if b.Coprime d then Z/(d.totient:ℂ) else 0)‖ ≤ (rack N)^7000 := by
  obtain ⟨C,hc,H⟩ := CellP.progress
  have ht : Tendsto rack atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 300, eventually_ge_atTop (1024:ℕ),
    abelLog C hc 6000 le_rfl] with N ht hN hA
  intro β hb l u hl hu d b hd hd'
  dsimp only
  have kr : 505 + 500 + 1 ≤ (1200:ℕ) := by decide
  have kr' : 6000 + 500 + 1 ≤ (7000:ℕ) := by decide
  have ks : (505:ℕ)+1 ≤ 10000 := by decide
  generalize (500:ℕ) = m at hb kr kr'
  generalize (505:ℕ) = k at hd' ks kr
  generalize (6000:ℕ) = p at hA kr'
  generalize (1200:ℕ) = r at kr ⊢
  generalize (7000:ℕ) = s at kr' ⊢
  have ht0 : 0 ≤ rack N := by linarith
  by_cases hlu : l ≤ u+1
  · rw [show Icc l u = Ico l (u+1) by ext; simp]
    have hu' : u+1 ≤ 16*N := by omega
    have huR : ((u+1:ℕ):ℝ) ≤ 16*N := by exact_mod_cast hu'
    constructor
    · have e := AbelAux.partialBound β l (u+1) d b (fun _ => 1) (1/(d:ℝ))
        (2*d) hlu (by positivity) (fun v hv _ => AbelAux.discrepancy d b l v hd hv)
      have f := e.trans (abelBudget ht (by positivity)
        (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)) hb huR kr)
      simpa only [Complex.ofReal_inv, Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        div_eq_mul_inv] using f
    · have hdN : 2*d < N := by
        have h : 2*(d:ℝ) < (N:ℝ) := calc
          _ < rack N*d := mul_lt_mul_of_pos_right (by linarith only [ht]) (by positivity)
          _ ≤ rack N^(k+1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hd' ht0
          _ ≤ (N:ℝ) := abelSize (by exact_mod_cast (show 1 ≤ N by omega)) ks
        exact_mod_cast h
      have h0 : 0 ≤ C * CellP.tau (16*N)^4 * √(↑(16*N:ℕ):ℝ) := by positivity
      apply (abelPrime N l (u+1) d b β hd hdN hl hlu _ h0 (fun hc' v hv hv' =>
        H (16*N) d b l v (by omega) hd (by omega) hc' hv (hv'.trans hu'))).trans
      exact abelBudget ht h0 (hA.trans (by linarith [pow_nonneg ht0 p])) hb huR kr'
  · rw [Icc_eq_empty_of_lt (by omega : u < l)]
    simp [pow_nonneg ht0]

end AsymG.WideAux
