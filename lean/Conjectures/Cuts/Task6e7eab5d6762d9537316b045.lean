import Mathlib
/- The Dirichlet lemma is from Conjectures/Goldbach/DeepThreeQuartersFromFareyError.lean.
Discussion 5285 also describes the interval covering argument. -/
namespace SmallDenPacket
theorem dirichlet_nat (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a q : ℕ, 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧ (q : ℝ) ≤ Real.sqrt n ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hnR
  have hsqrtpos : (0 : ℝ) < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt1
  have hBpos : (0 : ℕ) < ⌊Real.sqrt (n : ℝ)⌋₊ := Nat.floor_pos.mpr hsqrt1
  obtain ⟨s, hs, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hBpos
  have hdpos : (0 : ℝ) < (s.den : ℝ) := Nat.cast_pos.mpr s.pos
  have hBposR : (0 : ℝ) < (((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)) := Nat.cast_pos.mpr hBpos
  rw [Rat.cast_def, mul_comm (((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * (s.den : ℝ) - (s.num : ℝ)| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hclose
  have ht0' : 0 ≤ t * (s.den : ℝ) := mul_nonneg ht0 hdpos.le
  have ht1' : t * (s.den : ℝ) ≤ (s.den : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right ht1 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < (s.num : ℝ) by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by
    exact_mod_cast (show (s.num : ℝ) < (s.den : ℝ) + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = (s.num : ℝ) := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
      _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by
    exact_mod_cast (show (s.num.natAbs : ℤ) ≤ (s.den : ℤ) by omega)
  have hdenle : (s.den : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (s.den : ℝ) ≤ (((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)) := by exact_mod_cast hd
      _ ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrtlt : Real.sqrt (n : ℝ) < (((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)) + 1 :=
    Nat.lt_floor_add_one _
  rw [← hcast'] at hs
  refine ⟨s.num.natAbs, s.den, s.pos, hle, s.reduced, hdenle, ?_⟩
  calc |t - (s.num.natAbs : ℝ) / (s.den : ℝ)|
      ≤ 1 / ((s.den : ℝ) * ((((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)) + 1)) := hs
    _ ≤ 1 / ((s.den : ℝ) * Real.sqrt (n : ℝ)) := by
        apply one_div_le_one_div_of_le (mul_pos hdpos hsqrtpos)
        exact mul_le_mul_of_nonneg_left hsqrtlt.le hdpos.le

private theorem width (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 10^12) :
    n ≤ ((Nat.log 2 (n+2)^2)^2)^2 := by
  let k := Nat.log 2 (n+2)
  have hk : 2 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have h40 : k < 40 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
  have tab : ∀ i : Fin 40, 2 ≤ i.val → 2^(i.val+1) ≤ i.val^8 := by decide +kernel
  have h1 := tab ⟨k,h40⟩ hk
  have h2 : n+2 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  change n ≤ ((k^2)^2)^2
  rw [← pow_mul,← pow_mul]
  exact (show n ≤ 2^(k+1) by omega).trans h1
end SmallDenPacket

theorem Conjectures.Cuts.Task6e7eab5d6762d9537316b045 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11}; have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)}; have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ); have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∀ x15 ≤ (10 : ℕ) ^ (12 : ℕ),   Even x15 →     ∀ (x18 : ℕ),       have x19 : ℝ := (2 : ℝ) ^ x18 * x13 x15;       (x19 * x14 ((x10 x15 \ x11 x15 fun (x20 : ℕ) => True) ∩ {x20 : ℝ | x19 < x12 x15 x20 ∧ x12 x15 x20 ≤ (2 : ℝ) * x19}) fun (x20 : ℝ) => (1 : ℝ)) ≤ ↑x15 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x15) ^ (2 : ℕ))
:= by
  intro w E S Q M lo hi L kernel spike arcs energy thresh integ n hn even j h
  by_cases hz : n=0
  · subst n; simp [h,thresh]
  have h2n : 2≤n := by obtain ⟨k,hk⟩ := even; omega
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hwidth : (n:ℝ) ≤ ((Q n:ℝ)^2)^2 := by exact_mod_cast SmallDenPacket.width n h2n hn
  have hsq : Real.sqrt n ≤ (Q n:ℝ)^2 := (Real.sqrt_le_iff).mpr ⟨by positivity,hwidth⟩
  have ht (t : ℝ) (h0 : 0≤t) (h1 : t≤1) : t ∈ arcs n (fun _ => True) := by
    obtain ⟨a,q,hq,ha,hcop,hqs,hd⟩ := SmallDenPacket.dirichlet_nat t h0 h1 n (by omega)
    refine ⟨q,a,hq,by exact_mod_cast hqs.trans hsq,ha,hcop,trivial,hd.trans ?_⟩
    have hqp : (0:ℝ)<q := by exact_mod_cast hq
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hp
    rw [div_le_div_iff₀ (mul_pos hqp hsp) (mul_pos hqp hp),one_mul]
    have h := mul_le_mul_of_nonneg_right hsq hsp.le
    rw [← sq,Real.sq_sqrt hp.le] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hqp.le]
  unfold integ
  have eqI : ∫ t in (0:ℝ)..1, ((spike n \ arcs n (fun _ => True)) ∩ {t | h < energy n t ∧ energy n t ≤ 2*h}).indicator (fun _ => (1:ℝ)) t =
      ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t hmem
    rw [Set.uIcc_of_le (by norm_num)] at hmem
    apply Set.indicator_of_notMem
    exact fun hm => hm.1.2 (ht t hmem.1 hmem.2)
  rw [eqI]
  simp; positivity