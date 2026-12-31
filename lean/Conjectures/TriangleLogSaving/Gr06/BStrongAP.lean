import Conjectures.TriangleLogSaving.Gr05.Transfer

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 StrongAP with its original credits.
-- Adapted from our verified Gr05 Abel Beats Far Transfer.
-- Uses our verified GV03 Progress, based on GRH by Levent Alpöge with Claude
-- and the community proof GrhProgressionError.
-- Uses our verified DC04 Fourier phase identities.
/- Uses the registry seed EstermannAlmostAllPolylog Vaughan estimate (OpenAI,
openai/math EgyptianFractions, Apache 2.0). The denominator argument and
prime-power correction below adapt that seed's minor arc proof. -/
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV.StrongAux
open Crown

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
    (hdn : d ≤ N) (hl : 8*N ≤ l) (h : l ≤ u)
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

private theorem abelWide : ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, (N:ℝ)*|β| ≤ (rack N)^500 → ∀ lo hi : ℕ, 8*N ≤ lo → hi ≤ 15*N → ∀ (d b : ℕ), 0 < d → (d:ℝ) ≤ (rack N)^505 →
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
  have ks : (505:ℕ) ≤ 10000 := by decide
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
    · have hdN : d ≤ N := by
        exact_mod_cast hd'.trans (abelSize (by exact_mod_cast (show 1 ≤ N by omega)) ks)
      have h0 : 0 ≤ C * CellP.tau (16*N)^4 * √(↑(16*N:ℕ):ℝ) := by positivity
      apply (abelPrime N l (u+1) d b β hd hdN hl hlu _ h0 (fun hc' v hv hv' =>
        H (16*N) d b l v (by omega) hd (by omega) hc' hv (hv'.trans hu'))).trans
      exact abelBudget ht h0 (hA.trans (by linarith [pow_nonneg ht0 p])) hb huR kr'
  · rw [Icc_eq_empty_of_lt (by omega : u < l)]
    simp [pow_nonneg ht0]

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

private theorem beatsWide : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α → ∀ lo hi : ℕ, 8*N ≤ lo → hi ≤ 15*N → ∀ (d b : ℕ), 0 < d → (d:ℝ) ≤ (rack N)^2 →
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

section
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337.Vaughan

private theorem farRat {N d : ℕ} {α : ℝ} {k m : ℕ} (hk : m+1 ≤ k)
    (hα : ∀ (q : ℕ) (a : ℤ), 0 < q → (q:ℝ) ≤ (rack N)^k →
      (rack N)^k < (N:ℝ) * |α*q-(a:ℝ)|) (hd : 0 < d)
    (hd' : (d : ℝ) ≤ rack N) (hT : 1 ≤ rack N) (hsize : rack N ^ m ≤ N)
    (j : ℕ) : ∃ s : ℚ, rack N ^ m ≤ s.den ∧
      (s.den : ℝ) ≤ N / rack N ^ m ∧
      |α + j / (d : ℝ) - s.num / (s.den : ℝ)| ≤ 1 / (s.den : ℝ)^2 := by
  let T := rack N
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have dp : (0 : ℝ) < d := by positivity
  let B := ⌊(N : ℝ) / T^m⌋₊
  have hB : 0 < B := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hsize)
  obtain ⟨s, hs, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le (α + j / (d : ℝ)) hB
  have qp : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have qb : (s.den : ℝ) ≤ B := by exact_mod_cast hq
  rw [Rat.cast_def] at hs
  refine ⟨s, ?_, qb.trans (Nat.floor_le (by positivity)), hs.trans
    (one_div_le_one_div_of_le (by positivity) ?_)⟩
  · by_contra! hsmall
    have hh := hα (s.den*d) (s.num*d-(j:ℤ)*s.den) (Nat.mul_pos s.pos hd) (by
      rw [Nat.cast_mul]
      calc (s.den:ℝ) * d ≤ T^m*T := mul_le_mul hsmall.le hd' dp.le (by positivity)
           _ = T^(m+1) := (pow_succ T m).symm
           _ ≤ T^k := pow_le_pow_right₀ hT hk)
    push_cast at hh
    have eq : α * (s.den * (d : ℝ)) - (s.num*d - (j:ℝ)*s.den) =
        (α + j / (d:ℝ) - s.num / (s.den:ℝ)) * (s.den*d) := by field_simp; ring
    rw [eq, abs_mul, abs_of_pos (mul_pos qp dp)] at hh
    have hb : (N:ℝ) ≤ ((B:ℝ)+1)*T^m :=
      ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((N:ℝ)/T^m))).le
    apply hh.not_ge
    calc
      _ ≤ (((B:ℝ)+1)*T^m) * (1 / (((B:ℝ)+1)*s.den) * (s.den*d)) := by gcongr
      _ = T^m*d := by field_simp
      _ ≤ T^m*T := by gcongr
      _ = T^(m+1) := (pow_succ T m).symm
      _ ≤ T^k := pow_le_pow_right₀ hT hk
  · rw [sq]
    gcongr
    linarith

private theorem farNum {x q T L : ℝ} (hx : 0 < x) (ht : 1 ≤ T)
    (hl : 1 ≤ L) (hl' : 2000000 * L^4 ≤ T)
    (hsmall : T^50 ≤ x^(1/5:ℝ)) (hq : T^100 ≤ q) (hu : q ≤ x/T^100) :
    (16200 * L^4 * approximationEnvelope x q + 2 * √x * L) * T^20 ≤ x/30 := by
  have tp : 0 < T := by linarith
  have qp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h1 : x / √q ≤ x / T^50 := by
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    rw [Real.le_sqrt (by positivity) qp.le, ← pow_mul]
    exact hq
  have h2 : x^(4/5:ℝ) ≤ x / T^50 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ ≤ x^(4/5:ℝ) * x^(1/5:ℝ) := by gcongr
         _ = x := by rw [← Real.rpow_add hx]; norm_num
  have h3 : √(x*q) ≤ x / T^50 := by
    rw [Real.sqrt_le_iff, div_pow, ← pow_mul]
    refine ⟨by positivity, ?_⟩
    rw [le_div_iff₀ (by positivity), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hu) hx.le
  have h4 : √x ≤ x / T^50 := by
    apply le_trans _ h2
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le
      ((one_le_pow₀ ht (n := 100)).trans (hq.trans
        (hu.trans (div_le_self hx.le (one_le_pow₀ ht))))) (by norm_num)
  have h5 : L ≤ L^4 := le_self_pow₀ hl (by decide)
  unfold approximationEnvelope
  calc
    _ ≤ (16200 * L^4 * (x/T^50 + x/T^50 + x/T^50) + 2*(x/T^50)*L^4)*T^20 := by gcongr
    _ = x * (48602 * L^4) / T^30 := by field_simp; ring
    _ ≤ x/30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [le_self_pow₀ ht (show 30 ≠ 0 by decide)]) hx.le
private theorem farBridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem farPref : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α →
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ rack N → ∀ j n : ℕ, N ≤ n → n ≤ 15*N →
    ‖∑ z ∈ range (n+1), (pw z : ℂ) * wave (α + j/(d:ℝ)) z‖ * rack N^20 ≤ (N:ℝ)/2 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := ((isLittleO_log_rpow_rpow_atTop (4:ℝ)
    (by norm_num : (0:ℝ)<1/10000)).comp_tendsto ht).bound
      (by norm_num : (0:ℝ)<1/32000000)
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually_vonMangoldt_sum_log_bound
  filter_upwards [hs, eventually_ge_atTop M, eventually_ge_atTop (15:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with N hs hM' hN hlog
  intro α ha d hd hd' j n hn hn'
  change 1 ≤ log N at hlog
  have hn0 : 1 ≤ n := by omega
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have np : (0:ℝ) < n := by positivity
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn15 : (n:ℝ) ≤ 15*N := by exact_mod_cast hn'
  have ht1 : 1 ≤ rack N := Real.one_le_rpow hp (by norm_num)
  have size : rack N^100 ≤ (N:ℝ) := by
    unfold rack
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/10000:ℝ)*(↑(100:ℕ)) ≤ 1)).trans (Real.rpow_one _).le
  have small : rack N^50 ≤ (n:ℝ)^(1/5:ℝ) := by
    unfold rack
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/10000:ℝ)*(↑(50:ℕ)) ≤ 1/5)).trans
      (Real.rpow_le_rpow (by positivity) hnN (by norm_num))
  have hl := hlog.trans (Real.log_le_log (by positivity) hnN)
  have hl' : 2000000 * (log n)^4 ≤ rack N := by
    have hh := Real.log_le_log np (show (n:ℝ) ≤ (N:ℝ)^2 by
      nlinarith only [hn15,show (15:ℝ) ≤ N by exact_mod_cast hN])
    rw [Real.log_pow] at hh
    push_cast at hh
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ log n) hh 4
    change ‖(log N)^(4:ℝ)‖ ≤ _ * ‖rack N‖ at hs
    norm_num [abs_of_nonneg (by linarith : 0 ≤ log N), Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ rack N)] at hs
    linarith only [hpow, hs]
  unfold Far at ha
  have hk : 101 ≤ (500:ℕ) := by decide
  generalize (500:ℕ) = k at ha hk
  obtain ⟨s,hq,hu,happ⟩ := farRat (N:=N) (α:=α) (d:=d) (m:=100) (k:=k) hk ha hd hd' ht1 size j
  have hu' := hu.trans (div_le_div_of_nonneg_right hnN (pow_nonneg (zero_le_one.trans ht1) 100))
  have hqn : s.den ≤ n := by
    exact_mod_cast hu'.trans (div_le_self np.le (one_le_pow₀ ht1))
  let t := α + j/(d:ℝ)
  let f (u : ℕ → ℝ) := ∑ z ∈ range (n+1), (u z : ℂ) * wave t z
  have hv := hM n (hM'.trans hn) t s.num s.den s.pos s.isCoprime_num_den happ hqn
  have eq : f ArithmeticFunction.vonMangoldt = weightedSum (Ioc 0 n)
      (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt := by
    dsimp [f,wave,weightedSum,OAI.Problem337.VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add, Real.fourierChar_apply]
  rw [← eq] at hv
  have err : ‖f ArithmeticFunction.vonMangoldt - f pw‖ ≤ 2 * √n * log n := by
    simpa only [f, pw, wave, ← sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub,
      mul_comm t] using farBridge n hn0 t
  have tri := norm_sub_le (f ArithmeticFunction.vonMangoldt) (f ArithmeticFunction.vonMangoldt - f pw)
  rw [sub_sub_cancel] at tri
  exact (mul_le_mul_of_nonneg_right (tri.trans (add_le_add hv err))
    (pow_nonneg (zero_le_one.trans ht1) 20)).trans
      ((farNum np ht1 hl hl' small hq hu').trans (by linarith only [hn15]))

private def phFar (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * (2 * Real.pi * Complex.I))

private theorem farChar (d : ℕ) (hd : 0 < d) (x : ℤ) :
    ∑ j ∈ range d, phFar (x / (d:ℝ)) ^ j = if (d:ℤ) ∣ x then (d:ℂ) else 0 := by
  have dp : (0:ℝ) < d := by positivity
  have one (t : ℝ) : phFar t = 1 ↔ ∃ k : ℤ, t = k := by
    rw [phFar, Complex.exp_eq_one_iff]
    refine exists_congr fun k => ?_
    have hn : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [mul_left_inj' hn]
    norm_cast
  have iffD : phFar (x / (d:ℝ)) = 1 ↔ (d:ℤ) ∣ x := by
    rw [one, dvd_def]
    refine exists_congr fun k => ?_
    rw [div_eq_iff dp.ne', mul_comm]
    norm_cast
  split_ifs with h
  · simp [iffD.mpr h]
  rw [geom_sum_eq (mt iffD.mp h)]
  have hp : phFar (x / (d:ℝ)) ^ d = phFar x := by
    unfold phFar
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [hp, (one x).mpr ⟨x,rfl⟩, sub_self, zero_div]

private theorem farId (s : Finset ℕ) (α : ℝ) (d : ℕ) (hd : 0 < d) (b : ℤ) :
    (d:ℂ) * (∑ z ∈ s.filter (fun (z : ℕ) => (d:ℤ) ∣ (z:ℤ)+b), (pw z : ℂ) * wave α z) =
    ∑ j ∈ range d, phFar (b / (d:ℝ)) ^ j *
      ∑ z ∈ s, (pw z : ℂ) * wave (α + j/(d:ℝ)) z := by
  rw [sum_filter, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := range d)]
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = (∑ j ∈ range d, phFar (((z:ℤ)+b : ℤ) / (d:ℝ)) ^ j) * ((pw z:ℂ) * wave α z) := by
      rw [farChar d hd]
      split <;> simp
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm _ (pw z : ℂ), mul_left_comm (phFar (b / (d:ℝ)) ^ j) (pw z : ℂ)]
      apply congrArg ((pw z : ℂ) * ·)
      unfold phFar wave
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      apply congrArg Complex.exp
      ring

private theorem farWide : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α → ∀ lo hi : ℕ, 8*N ≤ lo → hi ≤ 15*N → ∀ (d : ℕ) (b : ℤ), 0 < d → (d:ℝ) ≤ rack N →
  ‖∑ z ∈ (Icc lo hi).filter (fun (z : ℕ) => (d:ℤ) ∣ (z:ℤ)+b), (pw z : ℂ) * wave α z‖ * (rack N)^20 ≤ N := by
  filter_upwards [farPref, eventually_ge_atTop (1:ℕ)] with N pref hN
  intro α hα l u hl hu d b hd hd'
  specialize pref α
  generalize Far N α = F at pref hα
  by_cases hlu : l ≤ u
  · have dp : (0:ℝ) < d := by positivity
    have ht : 0 ≤ rack N ^ 20 := by positivity
    have bound (j : ℕ) :
        ‖phFar (b / (d:ℝ)) ^ j *
          ∑ z ∈ Icc l u, (pw z : ℂ) * wave (α + j/(d:ℝ)) z‖ * rack N^20 ≤ N := by
      have he (t : ℝ) : ‖phFar t‖ = 1 := by
        unfold phFar
        rw [← mul_assoc, Complex.norm_exp]
        simp
      rw [norm_mul, norm_pow, he, one_pow, one_mul]
      have eq : Icc l u = Ico l (u+1) := by ext; simp
      rw [eq, sum_Ico_eq_sub _ (by omega)]
      have low := pref hα d hd hd' j (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at low
      apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht).trans
      rw [add_mul]
      exact (add_le_add (pref hα d hd hd' j u (by omega) hu) low).trans (by linarith)
    apply le_of_mul_le_mul_left _ dp
    rw [← mul_assoc, ← Complex.norm_natCast (n:=d), ← norm_mul, farId _ _ d hd b]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht).trans
    rw [sum_mul]
    exact (sum_le_sum (s := range d) (fun j _ => bound j)).trans (by simp)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hlu)]

end

private lemma clear_le (A B x : ℝ) (n : ℕ) (hx : 0 < x) (hh : A*x^n ≤ B*x^n) : A ≤ B :=
  le_of_mul_le_mul_right hh (pow_pos hx n)

theorem transferWide : ∀ᶠ N : ℕ in atTop, ∀ k, Bank N k →
    ∀ l h, 8*N ≤ l → h ≤ 15*N → ∀ (α : ℝ) (d : ℕ), 0 < d → (d:ℝ) ≤ rack N →
       Ticket N l h d α := by
  filter_upwards [abelWide,beatsWide,farWide] with N hab hbt hfar
  intro k g l h hl hh α d hd hd'
  have hr := g.rp
  have hr1 := g.l.trans g.r
  have nn := g.np
  by_cases f : Far N α
  · specialize hbt α
    specialize hfar α
    generalize Far N α = F at f hbt hfar
    refine ⟨1,0,α,(rack N)^9980,0,by decide,?_,by simp,by positivity,by simp,
      by rw [norm_zero];positivity,?_,?_⟩
    · simpa only [Nat.cast_one] using (one_le_pow₀ (n:=500) hr1)
    · intro t b ht ht'
      rw [zero_div,sub_zero]
      have hu : ((d*1*t:ℕ):ℝ) ≤ (rack N)^2 := by
        rw [mul_one,Nat.cast_mul,sq]
        exact mul_le_mul hd' ht' (by positivity) hr.le
      have hb := hbt f l h hl hh (d*1*t) b (by positivity) hu
      have hmul : (N:ℝ) ≤ (rack N)^9980*(rack N)^100 := by
        rw [← pow_add]
        exact g.full.ge.trans (pow_le_pow_right₀ hr1 (by decide))
      exact clear_le _ _ (rack N) 100 hr (hb.trans hmul)
    · intro b
      simp only [zero_div,ite_self,sub_zero,mul_one]
      have he : box l h d b = strip l h d (-(b:ℤ)) := by
        ext z
        rw [inBox,strip,mem_filter,Nat.modEq_iff_dvd,← sub_eq_add_neg,←neg_sub (b:ℤ),dvd_neg]
      rw [he]
      apply le_of_mul_le_mul_right _ (show 0 < (rack N)^20 by positivity)
      rw [← pow_add]
      exact (hfar f l h hl hh d (-(b:ℤ)) hd hd').trans g.full.ge
  unfold Far at f
  push Not at f
  obtain ⟨q,a,hq,hq',hf⟩ := f
  let β := α-(a:ℝ)/q
  have bnd : (N:ℝ)*|β| ≤ (rack N)^500 := by
    have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have he : α*q-(a:ℝ) = β*q := by dsimp [β];field_simp
    rw [he, abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)] at hf
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (abs_nonneg β) h1) (Nat.cast_nonneg N)) hf
  have hm : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  refine ⟨q,a,β,(rack N)^7000, ∑ z ∈ Icc l h, wave β z, hq,hq',
    (sub_add_cancel _ _).symm, by positivity, ?_, room_wave nn hh,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (rack N)^7000)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  · intro t b ht ht'
    have hmt : ((d*q*t:ℕ):ℝ) ≤ (rack N)^505 := by
      rw [Nat.cast_mul]
      refine (mul_le_mul hm ht' (by positivity) (by positivity)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr1 (by decide)
    exact (hab β bnd l h hl hh _ b (by positivity) hmt).1.trans (pow_le_pow_right₀ hr1 (by decide))
  · intro b
    exact (hab β bnd l h hl hh _ b (by positivity)
      (hm.trans (pow_le_pow_right₀ hr1 (by decide)))).2

end EngineV.StrongAux
