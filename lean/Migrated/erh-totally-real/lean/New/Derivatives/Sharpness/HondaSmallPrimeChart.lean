import New.Derivatives.Sharpness.SmallPrimeChartConstructor
import New.Derivatives.Sharpness.LeastValuation
import New.Derivatives.Sharpness.Cases

/-!
# Honda Formal-Group Block-2 Constructor & Unconditional `k = ℚ` Witness of `ActualSmallPrimeChart`

**Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `H1FromCharts`, and
`New.Reduction.EndpointInputs` (`C/END-28`, `lead-c 09:25Z` item 2(c) / `09:56Z`).

## Contents

1. **§1. General-`k` Pure Formal Honda Engine (`ERH.HondaChart`):**
   - For any cyclic Frobenius orbit `ZMod c` (`c ≥ 1`) with gaps `g_gap : ZMod c → ℕ` (`1 ≤ g_gap i`),
     radii `ρ` satisfying `p ^ g_gap (i + 1) * ρ i = ρ (i + 1) + 1`, scales `a_sc` with
     `‖a_sc i‖ = p ^ (-ρ i)`, and unit coefficients `c_unit : ZMod c → ℕ → ℂ_[p]`
     (`c_unit i 0 = 1`, `‖c_unit i k‖ = 1`):
     * `cumGap`, `hondaLog`, `hondaUnit`, `hondaScaledDelta`, `hondaExp`.
     * `hasWeightedDerivs_hondaScaledDelta`: proves
       `HasWeightedDerivs (p ^ (1 / (p - 1))) (p ^ (-(p - 1)) * p ^ (1 / (p - 1))) (hondaScaledDelta ...)`
       unconditionally for every odd prime `p ≥ 3` (since `s_p(p^E) = 1` for every pure `p`-power).
     * `ActualSmallPrimeChart.block2_of_threeCopyUnit_and_hondaExp`: discharges ALL of Block 2
       (`g₂, δ₂, hδ₂, G_blk, hF₂, h_blk`) for arbitrary totally real `kBase` and arbitrary
       `TM : ERH.ThetaModel P D.towerExp` from a 3-copy integral unit
       `∏ i, U₁.rescale (δ₂ i) = A_int(X₁)` and integral realizations `hondaExp ∈ (valRingCp p)[[X₁]]`.
2. **§2. General-`k` Abstract Multivariable Honda's Lemma:**
   - `dwork_pow_sub_pow_dvd`: in any commutative ring `R`, `p ∣ a - b → p ^ (k + 1) ∣ a ^ (p ^ k) - b ^ (p ^ k)`.
   - `exists_integral_honda_comparison` & `hondaExp_eq_subst_of_frobEndo`: proves that the
     comparison `h := hondaExp ∘ L_E` between a Frobenius-equivariant integral `[p]`-endomorphism
     `g_E` and the pure-power Honda logarithm is integral over `R ⊆ valRingCp p`.
-/

noncomputable section

open scoped Classical
open MvPowerSeries Finset Nat

namespace ERH.HondaChart

/-! ## §1. Pure formal Honda logarithm, exponential, and weighted derivative bound -/

section FormalHonda

variable {c : ℕ}

/-- Cumulative Frobenius gap `E(i, k) = g_gap i + g_gap (i - 1) + ⋯ + g_gap (i - (k - 1))`. -/
def cumGap (g_gap : ZMod c → ℕ) (i : ZMod c) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumGap g_gap i k + g_gap (i - (k : ZMod c))

lemma cumGap_zero (g_gap : ZMod c → ℕ) (i : ZMod c) : cumGap g_gap i 0 = 0 := rfl

lemma cumGap_one (g_gap : ZMod c → ℕ) (i : ZMod c) : cumGap g_gap i 1 = g_gap i := by
  simp [cumGap]

lemma cumGap_succ (g_gap : ZMod c → ℕ) (i : ZMod c) (k : ℕ) :
    cumGap g_gap i (k + 1) = cumGap g_gap i k + g_gap (i - (k : ZMod c)) := rfl

lemma cumGap_succ_left (g_gap : ZMod c → ℕ) (i : ZMod c) (k : ℕ) :
    cumGap g_gap i (k + 1) = g_gap i + cumGap g_gap (i - 1) k := by
  induction k with
  | zero => simp [cumGap]
  | succ k ih =>
    rw [cumGap_succ, ih, cumGap_succ, add_assoc]
    congr 2
    push_cast
    abel_nf

lemma le_cumGap {g_gap : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g_gap i) (i : ZMod c) (k : ℕ) :
    k ≤ cumGap g_gap i k := by
  induction k with
  | zero => simp [cumGap]
  | succ k ih =>
    rw [cumGap_succ]
    have := hg (i - (k : ZMod c))
    omega

lemma cumGap_strictMono {g_gap : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g_gap i) (i : ZMod c) :
    StrictMono (cumGap g_gap i) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [cumGap_succ]
  have := hg (i - (k : ZMod c))
  omega

lemma cumGap_const (g : ℕ) (i : ZMod c) (k : ℕ) :
    cumGap (fun _ : ZMod c ↦ g) i k = k * g := by
  induction k with
  | zero => simp [cumGap]
  | succ k ih => rw [cumGap_succ, ih]; ring

/-- Closed-form radius identity along `cumGap`:
`p ^ cumGap g_gap i k * ρ (i - k) - ρ i = ∑_{m=0}^{k-1} p ^ cumGap g_gap i m`. -/
lemma pow_cumGap_mul_radius_sub {p : ℕ} {g_gap : ZMod c → ℕ} {ρ : ZMod c → ℝ}
    (h_rec : ∀ i : ZMod c, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (i : ZMod c) (k : ℕ) :
    ((p ^ cumGap g_gap i k : ℕ) : ℝ) * ρ (i - (k : ZMod c)) - ρ i =
      ∑ m ∈ Finset.range k, ((p ^ cumGap g_gap i m : ℕ) : ℝ) := by
  induction k with
  | zero => simp [cumGap]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, cumGap_succ, pow_add, Nat.cast_mul, mul_assoc]
    have hstep := h_rec (i - ((k + 1 : ℕ) : ZMod c))
    have hidx : i - ((k + 1 : ℕ) : ZMod c) + 1 = i - (k : ZMod c) := by push_cast; ring
    rw [hidx] at hstep
    rw [hstep]
    ring

/-- The degree-`k` pure-power coefficient of the Honda logarithm:
`coeff α (hondaLog g_gap c_unit i)` is `c_unit i k / p ^ k` if
`α = Finsupp.single (i - k) (p ^ cumGap g_gap i k)` and `0` otherwise. -/
def hondaLog {p : ℕ} [Fact p.Prime] (g_gap : ZMod c → ℕ) (c_unit : ZMod c → ℕ → ℂ_[p]) (i : ZMod c) :
    MvPowerSeries (ZMod c) ℂ_[p] :=
  fun α ↦ if h : ∃ k : ℕ, α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
    then c_unit i h.choose / (p : ℂ_[p]) ^ h.choose else 0

lemma coeff_hondaLog_single {p : ℕ} [hp : Fact p.Prime] {g_gap : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g_gap i) (c_unit : ZMod c → ℕ → ℂ_[p]) (i : ZMod c) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k))
      (hondaLog g_gap c_unit i) = c_unit i k / (p : ℂ_[p]) ^ k := by
  have hex : ∃ m : ℕ, Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k) =
      Finsupp.single (i - (m : ZMod c)) (p ^ cumGap g_gap i m) := ⟨k, rfl⟩
  unfold hondaLog
  change (if h : ∃ m : ℕ, Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k) =
      Finsupp.single (i - (m : ZMod c)) (p ^ cumGap g_gap i m)
    then c_unit i h.choose / (p : ℂ_[p]) ^ h.choose else 0) = _
  rw [dite_eq_left hex]
  have hm_eq : hex.choose = k := by
    have hspec := hex.choose_spec
    have hdeg := congrArg Finsupp.degree hspec
    simp only [Finsupp.degree_single] at hdeg
    exact (cumGap_strictMono hg i).injective
      (Nat.pow_right_injective hp.out.one_lt hdeg.symm)
  rw [hm_eq]

lemma coeff_hondaLog_eq_zero_of_not_exists {p : ℕ} [Fact p.Prime] {g_gap : ZMod c → ℕ}
    (c_unit : ZMod c → ℕ → ℂ_[p]) (i : ZMod c) {α : ZMod c →₀ ℕ}
    (h : ¬∃ k : ℕ, α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)) :
    MvPowerSeries.coeff α (hondaLog g_gap c_unit i) = 0 := by
  unfold hondaLog
  change (if h' : ∃ k : ℕ, α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
    then c_unit i h'.choose / (p : ℂ_[p]) ^ h'.choose else 0) = 0
  exact dite_eq_right h

lemma constantCoeff_hondaLog {p : ℕ} [hp : Fact p.Prime] {g_gap : ZMod c → ℕ}
    (c_unit : ZMod c → ℕ → ℂ_[p]) (i : ZMod c) :
    MvPowerSeries.constantCoeff (hondaLog g_gap c_unit i) = 0 := by
  change MvPowerSeries.coeff 0 (hondaLog g_gap c_unit i) = 0
  apply coeff_hondaLog_eq_zero_of_not_exists
  rintro ⟨k, hk⟩
  have hdeg := congrArg Finsupp.degree hk
  simp only [map_zero, Finsupp.degree_single] at hdeg
  exact (pow_pos hp.out.pos _).ne hdeg

/-- Leading unit coefficient `u i` of the rescaled Honda logarithm. -/
def hondaUnit {p : ℕ} [Fact p.Prime] (g_gap : ZMod c → ℕ) (c_unit : ZMod c → ℕ → ℂ_[p])
    (a_sc : ZMod c → ℂ_[p]) (i : ZMod c) : ℂ_[p] :=
  c_unit i 1 * a_sc (i - 1) ^ (p ^ g_gap i) / ((p : ℂ_[p]) * a_sc i)

lemma norm_hondaUnit {p : ℕ} [hp : Fact p.Prime] {g_gap : ZMod c → ℕ}
    {c_unit : ZMod c → ℕ → ℂ_[p]} (hc1 : ∀ i, ‖c_unit i 1‖ = 1)
    {a_sc : ZMod c → ℂ_[p]} {ρ : ZMod c → ℝ}
    (ha_sc : ∀ i, ‖a_sc i‖ = (p : ℝ) ^ (-ρ i))
    (h_rec : ∀ i : ZMod c, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (i : ZMod c) :
    ‖hondaUnit g_gap c_unit a_sc i‖ = 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  rw [hondaUnit, norm_div, norm_mul, norm_mul, norm_pow, hc1 i, one_mul, ha_sc (i - 1), ha_sc i,
    New.norm_p_eq_inv, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
    ← Real.rpow_neg_one, ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
  have hstep := h_rec (i - 1)
  rw [sub_add_cancel] at hstep
  have hexp : -ρ (i - 1) * ((p ^ g_gap i : ℕ) : ℝ) - (-1 + -ρ i) = 0 := by linarith
  rw [hexp, Real.rpow_zero]

/-- Higher-order perturbation `Δ i` (`k ≥ 2`) of the rescaled Honda logarithm. -/
def hondaScaledDelta {p : ℕ} [Fact p.Prime] (g_gap : ZMod c → ℕ) (c_unit : ZMod c → ℕ → ℂ_[p])
    (a_sc : ZMod c → ℂ_[p]) (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
  fun α ↦
    if h : ∃ k : ℕ, 2 ≤ k ∧ α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
    then c_unit i h.choose * a_sc (i - (h.choose : ZMod c)) ^ (p ^ cumGap g_gap i h.choose) /
      ((p : ℂ_[p]) ^ h.choose * a_sc i)
    else 0

lemma coeff_hondaScaledDelta_single {p : ℕ} [hp : Fact p.Prime] {g_gap : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g_gap i) (c_unit : ZMod c → ℕ → ℂ_[p]) (a_sc : ZMod c → ℂ_[p])
    (i : ZMod c) {k : ℕ} (hk2 : 2 ≤ k) :
    MvPowerSeries.coeff (Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k))
      (hondaScaledDelta g_gap c_unit a_sc i) =
      c_unit i k * a_sc (i - (k : ZMod c)) ^ (p ^ cumGap g_gap i k) /
        ((p : ℂ_[p]) ^ k * a_sc i) := by
  have hex2 : ∃ m : ℕ, 2 ≤ m ∧
      Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k) =
        Finsupp.single (i - (m : ZMod c)) (p ^ cumGap g_gap i m) := ⟨k, hk2, rfl⟩
  unfold hondaScaledDelta
  change (if h : ∃ m : ℕ, 2 ≤ m ∧
      Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k) =
        Finsupp.single (i - (m : ZMod c)) (p ^ cumGap g_gap i m)
    then c_unit i h.choose * a_sc (i - (h.choose : ZMod c)) ^ (p ^ cumGap g_gap i h.choose) /
      ((p : ℂ_[p]) ^ h.choose * a_sc i) else 0) = _
  rw [dite_eq_left hex2]
  have hm_eq : hex2.choose = k := by
    have hdeg := congrArg Finsupp.degree hex2.choose_spec.2
    simp only [Finsupp.degree_single] at hdeg
    exact (cumGap_strictMono hg i).injective (Nat.pow_right_injective hp.out.one_lt hdeg.symm)
  rw [hm_eq]

lemma coeff_hondaScaledDelta_eq_zero_of_not_exists {p : ℕ} [Fact p.Prime] {g_gap : ZMod c → ℕ}
    (c_unit : ZMod c → ℕ → ℂ_[p]) (a_sc : ZMod c → ℂ_[p]) (i : ZMod c) {α : ZMod c →₀ ℕ}
    (h : ¬∃ k : ℕ, 2 ≤ k ∧ α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)) :
    MvPowerSeries.coeff α (hondaScaledDelta g_gap c_unit a_sc i) = 0 := by
  unfold hondaScaledDelta
  change (if h' : ∃ k : ℕ, 2 ≤ k ∧ α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
    then _ else 0) = 0
  exact dite_eq_right h

lemma coeff_hondaScaledDelta_eq_zero_of_deg_le_one {p : ℕ} [hp : Fact p.Prime]
    {g_gap : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g_gap i)
    (c_unit : ZMod c → ℕ → ℂ_[p]) (a_sc : ZMod c → ℂ_[p])
    (i : ZMod c) {α : ZMod c →₀ ℕ} (hα : α.degree ≤ 1) :
    MvPowerSeries.coeff α (hondaScaledDelta g_gap c_unit a_sc i) = 0 := by
  apply coeff_hondaScaledDelta_eq_zero_of_not_exists
  rintro ⟨k, hk2, rfl⟩
  rw [Finsupp.degree_single] at hα
  have hcg : 2 ≤ cumGap g_gap i k := hk2.trans (le_cumGap hg i k)
  have hpow : 4 ≤ p ^ cumGap g_gap i k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
      _ ≤ p ^ cumGap g_gap i k := Nat.pow_le_pow_right hp.out.pos hcg
  omega

/-- Exact rescaled identity:
`a_sc i⁻¹ • (hondaLog g_gap c_unit i).rescale a_sc = X i + hondaUnit i • X (i - 1) ^ (p ^ g_gap i) + hondaScaledDelta i`. -/
lemma rescale_hondaLog_eq {p : ℕ} [hp : Fact p.Prime] {g_gap : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g_gap i) {c_unit : ZMod c → ℕ → ℂ_[p]} (hc0 : ∀ i, c_unit i 0 = 1)
    {a_sc : ZMod c → ℂ_[p]} (ha0 : ∀ i, a_sc i ≠ 0) (i : ZMod c) :
    (a_sc i)⁻¹ • (hondaLog g_gap c_unit i).rescale a_sc =
      MvPowerSeries.X i +
        hondaUnit g_gap c_unit a_sc i •
          (MvPowerSeries.X (i - 1) : MvPowerSeries (ZMod c) ℂ_[p]) ^ (p ^ g_gap i) +
        hondaScaledDelta g_gap c_unit a_sc i := by
  ext α
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_rescale, map_add, map_add,
    MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X_pow]
  by_cases hex : ∃ k : ℕ, α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
  · obtain ⟨k, rfl⟩ := hex
    rw [coeff_hondaLog_single hg]
    have hprod_single : ((Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)).prod
        fun s m ↦ a_sc s ^ m) = a_sc (i - (k : ZMod c)) ^ (p ^ cumGap g_gap i k) :=
      Finsupp.prod_single_index (pow_zero _)
    rw [hprod_single]
    rcases k with _ | _ | k
    · -- `k = 0`: `α = single i 1`
      simp only [Nat.cast_zero, sub_zero, cumGap_zero, pow_zero, pow_one, hc0 i, div_one, ↓reduceIte]
      have hne1 : Finsupp.single i 1 ≠ Finsupp.single (i - 1) (p ^ g_gap i) := fun h ↦ by
        have hdeg := congrArg Finsupp.degree h
        simp only [Finsupp.degree_single] at hdeg
        have hlt : 1 < p ^ g_gap i := one_lt_pow₀ hp.out.one_lt (by have := hg i; omega)
        omega
      have hΔ0 : MvPowerSeries.coeff (Finsupp.single i 1)
          (hondaScaledDelta g_gap c_unit a_sc i) = 0 :=
        coeff_hondaScaledDelta_eq_zero_of_deg_le_one hg c_unit a_sc i (by simp)
      rw [ite_eq_right hne1, hΔ0, mul_zero, add_zero, add_zero, mul_one, inv_mul_cancel₀ (ha0 i)]
    · -- `k = 1`: `α = single (i - 1) (p ^ g_gap i)`
      rw [Nat.cast_one, cumGap_one, pow_one, ite_eq_left rfl]
      have hne0 : Finsupp.single (i - 1) (p ^ g_gap i) ≠ Finsupp.single i 1 := fun h ↦ by
        have hdeg := congrArg Finsupp.degree h
        simp only [Finsupp.degree_single] at hdeg
        have hlt : 1 < p ^ g_gap i := one_lt_pow₀ hp.out.one_lt (by have := hg i; omega)
        omega
      have hΔ0 : MvPowerSeries.coeff (Finsupp.single (i - 1) (p ^ g_gap i))
          (hondaScaledDelta g_gap c_unit a_sc i) = 0 := by
        apply coeff_hondaScaledDelta_eq_zero_of_not_exists
        rintro ⟨m, hm2, hm⟩
        have hdeg := congrArg Finsupp.degree hm
        simp only [Finsupp.degree_single] at hdeg
        have h1 : 1 = m := (cumGap_strictMono hg i).injective
          (Nat.pow_right_injective hp.out.one_lt (by simpa [cumGap_one] using hdeg))
        omega
      rw [ite_eq_right hne0, hΔ0, zero_add, add_zero, hondaUnit, mul_one]
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      field_simp [ha0 i, hp_ne]; ring
    · -- `k + 2`: lies in `hondaScaledDelta`
      have hge2 : 2 ≤ k + 2 := by omega
      have hdeg_gt1 : 1 < p ^ cumGap g_gap i (k + 2) :=
        one_lt_pow₀ hp.out.one_lt (by have := le_cumGap hg i (k + 2); omega)
      have hne0 : Finsupp.single (i - ((k + 2 : ℕ) : ZMod c)) (p ^ cumGap g_gap i (k + 2)) ≠
          Finsupp.single i 1 := fun h ↦ by
        have hdeg := congrArg Finsupp.degree h
        simp only [Finsupp.degree_single] at hdeg; omega
      have hne1 : Finsupp.single (i - ((k + 2 : ℕ) : ZMod c)) (p ^ cumGap g_gap i (k + 2)) ≠
          Finsupp.single (i - 1) (p ^ g_gap i) := fun h ↦ by
        have hdeg := congrArg Finsupp.degree h
        simp only [Finsupp.degree_single] at hdeg
        have h1 : k + 2 = 1 := (cumGap_strictMono hg i).injective
          (Nat.pow_right_injective hp.out.one_lt (by simpa [cumGap_one] using hdeg))
        omega
      rw [ite_eq_right hne0, ite_eq_right hne1, coeff_hondaScaledDelta_single hg c_unit a_sc i hge2]
      simp only [mul_zero, zero_add]
      have hp_ne : (p : ℂ_[p]) ^ (k + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
      field_simp [ha0 i, hp_ne]
  · rw [coeff_hondaLog_eq_zero_of_not_exists c_unit i hex, mul_zero, mul_zero]
    have hne0 : α ≠ Finsupp.single i 1 := fun h ↦ hex ⟨0, by simpa [cumGap_zero] using h⟩
    have hne1 : α ≠ Finsupp.single (i - 1) (p ^ g_gap i) :=
      fun h ↦ hex ⟨1, by simpa [cumGap_one] using h⟩
    have hΔ0 : MvPowerSeries.coeff α (hondaScaledDelta g_gap c_unit a_sc i) = 0 :=
      coeff_hondaScaledDelta_eq_zero_of_not_exists c_unit a_sc i (fun ⟨m, _, hm⟩ ↦ hex ⟨m, hm⟩)
    rw [ite_eq_right hne0, ite_eq_right hne1, hΔ0, mul_zero, add_zero, add_zero]

/-- **Unconditional weighted derivative bound on `hondaScaledDelta` for every odd prime `p ≥ 3`:**
because every nonzero monomial of `Δ i` is a pure `p`-power `X_{i-k}^{p^E}` (`k ≥ 2`), Legendre's
formula gives `v_p((p^E)!) = (p^E - 1) / (p - 1)` (digit sum `1`), while the coefficient valuation is
`∑_{m=0}^{k-1} p^{E(i, m)} - k ≥ 1 + p - 2 = p - 1`, giving `ε = p ^ (-(p - 1)) < 1` uniformly! -/
theorem hasWeightedDerivs_hondaScaledDelta {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    [NeZero c]
    {g_gap : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g_gap i)
    {c_unit : ZMod c → ℕ → ℂ_[p]} (hc_unit : ∀ i k, ‖c_unit i k‖ = 1)
    {a_sc : ZMod c → ℂ_[p]} {ρ : ZMod c → ℝ}
    (ha_sc : ∀ i, ‖a_sc i‖ = (p : ℝ) ^ (-ρ i))
    (h_rec : ∀ i : ZMod c, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (i : ZMod c) :
    New.CyclicCarries.HasWeightedDerivs
      ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      ((p : ℝ) ^ (-((p : ℝ) - 1)) * (p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (hondaScaledDelta g_gap c_unit a_sc i) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  intro α
  by_cases h : ∃ k : ℕ, 2 ≤ k ∧ α = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap g_gap i k)
  · obtain ⟨k, hk2, rfl⟩ := h
    set E : ℕ := cumGap g_gap i k
    rw [coeff_hondaScaledDelta_single hg c_unit a_sc i hk2]
    have hprod_fact : (∏ x : ZMod c, ((Finsupp.single (i - (k : ZMod c)) (p ^ E)) x).factorial) =
        (p ^ E).factorial := by
      rw [Finset.prod_eq_single (i - (k : ZMod c))]
      · simp
      · intro x _ hx; rw [Finsupp.single_eq_of_ne hx]; simp
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hdeg : (Finsupp.single (i - (k : ZMod c)) (p ^ E)).degree = p ^ E :=
      Finsupp.degree_single _ _
    have hfact_val : ((p : ℝ) - 1) * (padicValNat p (p ^ E).factorial : ℝ) = (p : ℝ) ^ E - 1 := by
      have hleg : (p - 1) * padicValNat p (p ^ E).factorial + (p.digits (p ^ E)).sum = p ^ E := by
        rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
          Nat.sub_add_cancel (Nat.digit_sum_le p _)]
      have hdig : (p.digits (p ^ E)).sum = 1 := by
        have hd : ∀ e : ℕ, (p.digits (p ^ e)).sum = 1 := fun e ↦ by
          induction e with
          | zero => simp [Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
          | succ e ih =>
            rw [_root_.pow_succ', Nat.digits_base_mul hp.out.one_lt (pow_pos hp.out.pos e)]
            simpa using ih
        exact hd E
      rw [hdig] at hleg
      have hcast : (((p - 1) * padicValNat p (p ^ E).factorial + 1 : ℕ) : ℝ) = ((p ^ E : ℕ) : ℝ) :=
        congrArg (Nat.cast (R := ℝ)) hleg
      push_cast [Nat.cast_sub hp.out.one_le] at hcast
      linarith
    have hfact_norm : ‖(((p ^ E).factorial : ℕ) : ℂ_[p])‖ * ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ (p ^ E) =
        (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
      rw [New.norm_natCast_eq_inv_pow_padicValNat (Nat.factorial_ne_zero _),
        inv_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1
      have h1 : (padicValNat p (p ^ E).factorial : ℝ) = ((p : ℝ) ^ E - 1) / ((p : ℝ) - 1) :=
        eq_div_of_mul_eq hpm1_pos.ne' (by linarith)
      rw [h1, Nat.cast_pow]
      field_simp [hpm1_pos.ne']
      ring
    have hcoeff_norm :
        ‖c_unit i k * a_sc (i - (k : ZMod c)) ^ (p ^ E) / ((p : ℂ_[p]) ^ k * a_sc i)‖ =
          (p : ℝ) ^ (-(∑ m ∈ Finset.range k, ((p ^ cumGap g_gap i m : ℕ) : ℝ) - (k : ℝ))) := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hc_unit i k, one_mul,
        ha_sc (i - (k : ZMod c)), ha_sc i, New.norm_p_eq_inv,
        ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
        inv_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
      congr 1
      have hrad := pow_cumGap_mul_radius_sub h_rec i k
      change ((p ^ E : ℕ) : ℝ) * ρ (i - (k : ZMod c)) - ρ i = _ at hrad
      linarith
    rw [hprod_fact, hdeg, norm_mul, mul_comm ‖(((p ^ E).factorial : ℕ) : ℂ_[p])‖, mul_assoc,
      hfact_norm, hcoeff_norm]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg ?_))
      (Real.rpow_pos_of_pos hp_pos _).le
    have hsum_ge : ∑ m ∈ Finset.range k, ((p ^ cumGap g_gap i m : ℕ) : ℝ) ≥
        (p : ℝ) - 1 + (k : ℝ) := by
      have hterm : ∀ m ∈ Finset.range k,
          (if m = 1 then (p : ℝ) else (1 : ℝ)) ≤ ((p ^ cumGap g_gap i m : ℕ) : ℝ) := by
        intro m _
        split_ifs with hm1
        · subst hm1
          rw [cumGap_one]
          exact_mod_cast Nat.le_self_pow (by have := hg i; omega) p
        · exact_mod_cast Nat.one_le_pow _ _ hp.out.pos
      have h1_mem : 1 ∈ Finset.range k := Finset.mem_range.2 (by omega)
      have hconst : ∑ m ∈ Finset.range k, (if m = 1 then (p : ℝ) else (1 : ℝ)) =
          (p : ℝ) + ∑ m ∈ (Finset.range k).erase 1, (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ h1_mem, ite_eq_left rfl, add_right_inj]
        exact Finset.sum_congr rfl fun m hm ↦ ite_eq_right (Finset.ne_of_mem_erase hm)
      have hsum_ite : ∑ m ∈ Finset.range k, (if m = 1 then (p : ℝ) else (1 : ℝ)) =
          (p : ℝ) - 1 + (k : ℝ) := by
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem h1_mem, Finset.card_range,
          nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      linarith [Finset.sum_le_sum hterm]
    linarith
  · rw [coeff_hondaScaledDelta_eq_zero_of_not_exists c_unit a_sc i h, mul_zero, norm_zero, zero_mul]
    positivity

/-- The Honda formal exponential on `ZMod c`:
`hondaExp g_gap c_unit a_sc i = a_sc i • (formalInverse (u_j X_{j-1}^{p^{g_gap j}} + Δ_j) i).subst (j ↦ a_sc j⁻¹ • X j)`. -/
def hondaExp {p : ℕ} [Fact p.Prime] [NeZero c] (g_gap : ZMod c → ℕ) (c_unit : ZMod c → ℕ → ℂ_[p])
    (a_sc : ZMod c → ℂ_[p]) (i : ZMod c) : MvPowerSeries (ZMod c) ℂ_[p] :=
  a_sc i •
    (New.CyclicCarries.formalInverse
      (fun j ↦ hondaUnit g_gap c_unit a_sc j •
        (MvPowerSeries.X (j - 1) : MvPowerSeries (ZMod c) ℂ_[p]) ^ (p ^ g_gap j) +
        hondaScaledDelta g_gap c_unit a_sc j) i).subst
      (fun j ↦ (a_sc j)⁻¹ • MvPowerSeries.X j)

private lemma constantCoeff_subst_zero_of_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    {F : MvPowerSeries σ R} (hF : MvPowerSeries.constantCoeff F = 0)
    {a : σ → MvPowerSeries τ R} (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) :
    MvPowerSeries.constantCoeff (F.subst a) = 0 := by
  rw [MvPowerSeries.constantCoeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hF]
  · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hd0
    have h0 : MvPowerSeries.constantCoeff (d.prod fun y e ↦ a y ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero hs (by rw [map_pow, ha s, zero_pow (Finsupp.mem_support_iff.1 hs)])
    rw [h0, smul_zero]

lemma constantCoeff_hondaExp {p : ℕ} [hp : Fact p.Prime] [NeZero c] {g_gap : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g_gap i) (c_unit : ZMod c → ℕ → ℂ_[p]) (a_sc : ZMod c → ℂ_[p])
    (i : ZMod c) :
    MvPowerSeries.constantCoeff (hondaExp g_gap c_unit a_sc i) = 0 := by
  have hH_deg : ∀ j (α : ZMod c →₀ ℕ), α.degree ≤ 1 →
      MvPowerSeries.coeff α (hondaUnit g_gap c_unit a_sc j •
        (MvPowerSeries.X (j - 1) : MvPowerSeries (ZMod c) ℂ_[p]) ^ (p ^ g_gap j) +
        hondaScaledDelta g_gap c_unit a_sc j) = 0 := by
    intro j α hα
    rw [map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow,
      coeff_hondaScaledDelta_eq_zero_of_deg_le_one hg c_unit a_sc j hα, add_zero]
    have hne : α ≠ Finsupp.single (j - 1) (p ^ g_gap j) := fun h ↦ by
      rw [h, Finsupp.degree_single] at hα
      have hlt : 1 < p ^ g_gap j := one_lt_pow₀ hp.out.one_lt (by have := hg j; omega)
      omega
    simp [hne]
  rw [hondaExp, MvPowerSeries.constantCoeff_smul,
    constantCoeff_subst_zero_of_zero (New.CyclicCarries.constantCoeff_formalInverse hH_deg i)
      (fun j ↦ by rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]),
    smul_zero]

/-- Right-inverse identity: `(hondaLog g_gap c_unit i).subst (hondaExp g_gap c_unit a_sc) = X i`. -/
theorem subst_hondaLog_hondaExp {p : ℕ} [hp : Fact p.Prime] [NeZero c] {g_gap : ZMod c → ℕ}
    (hg : ∀ i, 1 ≤ g_gap i) {c_unit : ZMod c → ℕ → ℂ_[p]} (hc0 : ∀ i, c_unit i 0 = 1)
    {a_sc : ZMod c → ℂ_[p]} (ha0 : ∀ i, a_sc i ≠ 0) (i : ZMod c) :
    (hondaLog g_gap c_unit i).subst (hondaExp g_gap c_unit a_sc) = MvPowerSeries.X i := by
  let H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦
    hondaUnit g_gap c_unit a_sc j •
      (MvPowerSeries.X (j - 1) : MvPowerSeries (ZMod c) ℂ_[p]) ^ (p ^ g_gap j) +
      hondaScaledDelta g_gap c_unit a_sc j
  have hH_deg : ∀ j (α : ZMod c →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (H j) = 0 := by
    intro j α hα
    rw [map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow,
      coeff_hondaScaledDelta_eq_zero_of_deg_le_one hg c_unit a_sc j hα, add_zero]
    have hne : α ≠ Finsupp.single (j - 1) (p ^ g_gap j) := fun h ↦ by
      rw [h, Finsupp.degree_single] at hα
      have hlt : 1 < p ^ g_gap j := one_lt_pow₀ hp.out.one_lt (by have := hg j; omega)
      omega
    simp [hne]
  let F : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := New.CyclicCarries.formalInverse H
  have hF0 : ∀ j, MvPowerSeries.constantCoeff (F j) = 0 :=
    New.CyclicCarries.constantCoeff_formalInverse hH_deg
  let invA : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (a_sc j)⁻¹ • MvPowerSeries.X j
  have hinvA0 : ∀ j, MvPowerSeries.constantCoeff (invA j) = 0 := fun j ↦ by
    rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hinvA : MvPowerSeries.HasSubst invA := MvPowerSeries.hasSubst_of_constantCoeff_zero hinvA0
  have hF_subst : MvPowerSeries.HasSubst F := MvPowerSeries.hasSubst_of_constantCoeff_zero hF0
  have hFinvA : MvPowerSeries.HasSubst (fun j ↦ (F j).subst invA) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_subst_zero_of_zero (hF0 j) hinvA0
  have haX : MvPowerSeries.HasSubst (fun j ↦ a_sc j • (MvPowerSeries.X j : MvPowerSeries (ZMod c) ℂ_[p])) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hprod_smul : ∀ d : ZMod c →₀ ℕ,
      (d.prod fun j e ↦ (a_sc j • (MvPowerSeries.X j : MvPowerSeries (ZMod c) ℂ_[p])) ^ e) =
        (d.prod fun j e ↦ a_sc j ^ e) • MvPowerSeries.monomial d 1 := fun d ↦ by
    rw [Finsupp.prod, Finsupp.prod]
    simp_rw [smul_pow, Algebra.smul_def, Finset.prod_mul_distrib]
    have hmon : (∏ j ∈ d.support, (MvPowerSeries.X j : MvPowerSeries (ZMod c) ℂ_[p]) ^ d j) =
        MvPowerSeries.monomial d 1 := by
      induction d using Finsupp.induction with
      | zero => simp [MvPowerSeries.monomial_zero_eq_C]
      | single_add j e d' hj he ih =>
        have hdj0 : d' j = 0 := Finsupp.notMem_support_iff.1 hj
        rw [Finsupp.support_single_add hj he, Finset.prod_cons]
        have hcongr : ∏ k ∈ d'.support, (MvPowerSeries.X k : MvPowerSeries (ZMod c) ℂ_[p]) ^
            (Finsupp.single j e + d') k =
            ∏ k ∈ d'.support, (MvPowerSeries.X k : MvPowerSeries (ZMod c) ℂ_[p]) ^ d' k :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
            simp [Finsupp.single_eq_of_ne hkj]
        have hXp : (MvPowerSeries.X j : MvPowerSeries (ZMod c) ℂ_[p]) ^ e =
            MvPowerSeries.monomial (Finsupp.single j e) 1 := by
          ext β; rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_monomial]
        rw [hcongr, ih, Finsupp.add_apply, Finsupp.single_eq_same, hdj0, add_zero,
          hXp, MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [hmon, map_prod]
  have h_resc_eq : (hondaLog g_gap c_unit i).rescale a_sc =
      (hondaLog g_gap c_unit i).subst (fun j ↦ a_sc j • MvPowerSeries.X j) := by
    ext α
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_subst haX, finsum_eq_single _ α]
    · rw [hprod_smul α, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_left rfl,
        smul_eq_mul, mul_one, mul_comm]
    · intro d hd
      rw [hprod_smul d, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_right hd.symm,
        mul_zero, smul_zero]
  have h_comp1 : (hondaLog g_gap c_unit i).subst (hondaExp g_gap c_unit a_sc) =
      ((hondaLog g_gap c_unit i).rescale a_sc).subst (fun j ↦ (F j).subst invA) := by
    rw [h_resc_eq, MvPowerSeries.subst_comp_subst_apply haX hFinvA]
    congr 1
    funext j
    rw [MvPowerSeries.subst_smul hFinvA, MvPowerSeries.subst_X hFinvA]
    rfl
  rw [h_comp1]
  have h_resc2 : (hondaLog g_gap c_unit i).rescale a_sc =
      a_sc i • (MvPowerSeries.X i + H i) := by
    have h1 := rescale_hondaLog_eq hg hc0 ha0 i
    have h2 := congrArg (a_sc i • ·) h1
    rw [smul_inv_smul₀ (ha0 i)] at h2
    rw [h2, add_assoc]
  rw [h_resc2, MvPowerSeries.subst_smul hFinvA, ← MvPowerSeries.subst_comp_subst_apply hF_subst hinvA,
    New.CyclicCarries.subst_formalInverse hH_deg i, MvPowerSeries.subst_X hinvA]
  simp [invA, smul_smul, mul_inv_cancel₀ (ha0 i)]

end FormalHonda

/-! ## §2. General-`k` Multivariable Honda's Lemma -/

section HondaLemma

/-- **Dwork / Dieudonné / Honda congruence:** in any commutative ring `R`, for any prime `p`,
`p ∣ a - b` implies `p ^ (k + 1) ∣ a ^ (p ^ k) - b ^ (p ^ k)`. -/
theorem dwork_pow_sub_pow_dvd {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {a b : R} (hab : (p : R) ∣ a - b) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ a ^ (p ^ k) - b ^ (p ^ k) := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have hpow : a ^ (p ^ (k + 1)) = ((p : R) ^ (k + 1) * t + b ^ (p ^ k)) ^ p := by
      rw [pow_succ, pow_mul, add_comm, ← ht, add_sub_cancel]
    have hbpow : b ^ (p ^ (k + 1)) = (b ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow, hbpow, add_pow, Finset.sum_range_succ', pow_zero, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm_lt : m < p := Finset.mem_range.1 hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, pow_one]
      have hch : ((p.choose 1 : ℕ) : R) = (p : R) := by rw [Nat.choose_one_right]
      rw [hch]
      refine ⟨t * (b ^ (p ^ k)) ^ (p - 1), ?_⟩
      rw [pow_succ]; ring
    · have hm_ge2 : 2 ≤ m + 1 := by omega
      have hge : k + 2 ≤ (k + 1) * (m + 1) := by nlinarith
      have hdvd_pow : (p : R) ^ (k + 2) ∣ ((p : R) ^ (k + 1)) ^ (m + 1) := by
        rw [← pow_mul]; exact pow_dvd_pow (p : R) hge
      rw [mul_pow]
      exact ((hdvd_pow.mul_right _).mul_right _).mul_right _

/-- Corollary for `q = p ^ g` (`1 ≤ g`): `p ∣ a - b → p ^ (k + 1) ∣ a ^ ((p ^ g) ^ k) - b ^ ((p ^ g) ^ k)`. -/
theorem dwork_pow_pow_sub_dvd {R : Type*} [CommRing R] {p g : ℕ} [Fact p.Prime] (hg : 1 ≤ g)
    {a b : R} (hab : (p : R) ∣ a - b) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ a ^ ((p ^ g) ^ k) - b ^ ((p ^ g) ^ k) := by
  have hk_le : k ≤ g * k := Nat.le_mul_of_pos_left k (by omega)
  have h1 := dwork_pow_sub_pow_dvd (p := p) hab (g * k)
  rw [← pow_mul]
  exact (pow_dvd_pow (p : R) (Nat.add_le_add_right hk_le 1)).trans h1

/-- Constant-gap unit sequence `c_unit(b₁, k) = b₁ ^ (∑_{m=0}^{k-1} (p^g)^m)`. -/
def constGapUnit {R : Type*} [CommRing R] (q : ℕ) (b₁ : R) (k : ℕ) : R :=
  b₁ ^ (∑ m ∈ Finset.range k, q ^ m)

lemma constGapUnit_zero {R : Type*} [CommRing R] (q : ℕ) (b₁ : R) : constGapUnit q b₁ 0 = 1 := by
  simp [constGapUnit]

lemma constGapUnit_one {R : Type*} [CommRing R] (q : ℕ) (b₁ : R) : constGapUnit q b₁ 1 = b₁ := by
  simp [constGapUnit]

lemma constGapUnit_succ {R : Type*} [CommRing R] (q : ℕ) (b₁ : R) (k : ℕ) :
    constGapUnit q b₁ (k + 1) = constGapUnit q b₁ k * b₁ ^ (q ^ k) := by
  simp only [constGapUnit, Finset.sum_range_succ, pow_add]

lemma map_constGapUnit {R S : Type*} [CommRing R] [CommRing S] (f_hom : R →+* S)
    (q : ℕ) (b₁ : R) (k : ℕ) :
    f_hom (constGapUnit q b₁ k) = constGapUnit q (f_hom b₁) k := by
  simp [constGapUnit]

/-- Degree-`d` truncation of a multivariate power series (`coeff α = 0` for `α.degree > d`). -/
def truncLe {σ R : Type*} [CommRing R] (d : ℕ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun α ↦ if α.degree ≤ d then MvPowerSeries.coeff α f else 0

lemma coeff_truncLe {σ R : Type*} [CommRing R] (d : ℕ) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (truncLe d f) = if α.degree ≤ d then MvPowerSeries.coeff α f else 0 := rfl

/-- Exact functional equation of `hondaLog` for constant gap `g` and `c_unit = constGapUnit (p^g) b₁`:
`coeff α ((hondaLog (fun _ ↦ g) (fun _ ↦ constGapUnit (p^g) b₁) i).subst W)` equals the finite
sum over `k` with `(p^g)^k ≤ α.degree` of `(constGapUnit (p^g) b₁ k / p^k) * coeff α ((W (i - k)) ^ (p^g)^k)`. -/
lemma coeff_subst_hondaLog_const {c p g : ℕ} [hp : Fact p.Prime] [NeZero c] (hg : 1 ≤ g)
    (b₁ : ℂ_[p]) (W : ZMod c → MvPowerSeries (ZMod c) ℂ_[p])
    (hW0 : ∀ j, MvPowerSeries.constantCoeff (W j) = 0) (i : ZMod c) (α : ZMod c →₀ ℕ) :
    MvPowerSeries.coeff α
      ((hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) b₁ k) i).subst W) =
      ∑ k ∈ Finset.range (α.degree + 1),
        (constGapUnit (p ^ g) b₁ k / (p : ℂ_[p]) ^ k) *
          MvPowerSeries.coeff α (W (i - (k : ZMod c)) ^ ((p ^ g) ^ k)) := by
  have hW : MvPowerSeries.HasSubst W := MvPowerSeries.hasSubst_of_constantCoeff_zero hW0
  rw [MvPowerSeries.coeff_subst hW]
  let idx (k : ℕ) : ZMod c →₀ ℕ := Finsupp.single (i - (k : ZMod c)) ((p ^ g) ^ k)
  have hidx_eq (k : ℕ) : idx k = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap (fun _ : ZMod c ↦ g) i k) := by
    simp [idx, cumGap_const, mul_comm, pow_mul]
  have hpow_ge (k : ℕ) : k ≤ (p ^ g) ^ k := by
    have hq2 : 2 ≤ p ^ g := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
    exact (Nat.lt_pow_self (by omega : 1 < p ^ g)).le
  have hdeg_pow_zero (j : ZMod c) (n : ℕ) (hn : α.degree < n) :
      MvPowerSeries.coeff α (W j ^ n) = 0 := by
    induction n generalizing α with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = α.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hW0 j, mul_zero]
      · have hx2_pos : 0 < x.2.degree := by
          by_contra h0
          have hz : x.2.degree = 0 := by omega
          exact hx2 ((Finsupp.degree_eq_zero_iff x.2).1 hz)
        rw [ih x.1 (by omega), zero_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range (α.degree + 1)).image idx)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hidx_eq k, coeff_hondaLog_single (fun _ ↦ hg),
        Finsupp.prod_single_index (h := fun s e ↦ W s ^ e) (pow_zero _)]
      simp only [cumGap_const, mul_comm k g, pow_mul, smul_eq_mul]
    · intro a _ b _ hab
      have hdeg := congrArg Finsupp.degree hab
      simp only [idx, Finsupp.degree_single] at hdeg
      exact Nat.pow_right_injective (one_lt_pow₀ hp.out.one_lt (by omega)) hdeg
  · intro d hd
    rw [Function.mem_support] at hd
    by_cases hex : ∃ k : ℕ, d = Finsupp.single (i - (k : ZMod c)) (p ^ cumGap (fun _ : ZMod c ↦ g) i k)
    · obtain ⟨k, rfl⟩ := hex
      have h_le : (p ^ g) ^ k ≤ α.degree := by
        by_contra hgt
        push Not at hgt
        have h0 : MvPowerSeries.coeff α
            ((Finsupp.single (i - (k : ZMod c)) (p ^ cumGap (fun _ : ZMod c ↦ g) i k)).prod
              fun s e ↦ W s ^ e) = 0 := by
          rw [Finsupp.prod_single_index (h := fun s e ↦ W s ^ e) (pow_zero _),
            cumGap_const, mul_comm k g, pow_mul]
          exact hdeg_pow_zero _ _ hgt
        exact hd (by rw [h0, smul_zero])
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by have := hpow_ge k; omega),
        by rw [hidx_eq k]⟩)
    · exfalso
      exact hd (by rw [coeff_hondaLog_eq_zero_of_not_exists _ i hex, zero_smul])

/-- **Functional equation of constant-gap `hondaLog`:**
`(L_H i).subst W = W i + p⁻¹ • (L_H (i - 1)).subst (fun j ↦ b₁ • (W j) ^ (p ^ g))`. -/
lemma subst_hondaLog_const_eq {c p g : ℕ} [hp : Fact p.Prime] [NeZero c] (hg : 1 ≤ g)
    (b₁ : ℂ_[p]) (W : ZMod c → MvPowerSeries (ZMod c) ℂ_[p])
    (hW0 : ∀ j, MvPowerSeries.constantCoeff (W j) = 0) (i : ZMod c) :
    (hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) b₁ k) i).subst W =
      W i + (p : ℂ_[p])⁻¹ •
        (hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) b₁ k) (i - 1)).subst
          (fun j ↦ b₁ • W j ^ (p ^ g)) := by
  have hWq0 : ∀ j, MvPowerSeries.constantCoeff (b₁ • W j ^ (p ^ g)) = 0 := fun j ↦ by
    rw [MvPowerSeries.constantCoeff_smul, map_pow, hW0 j,
      zero_pow (pow_ne_zero g hp.out.ne_zero), smul_zero]
  ext α
  rw [map_add, MvPowerSeries.coeff_smul, coeff_subst_hondaLog_const hg b₁ W hW0 i α,
    coeff_subst_hondaLog_const hg b₁ (fun j ↦ b₁ • W j ^ (p ^ g)) hWq0 (i - 1) α,
    Finset.sum_range_succ', Nat.cast_zero, sub_zero, pow_zero, pow_zero, pow_one, constGapUnit_zero,
    div_one, one_mul, add_comm, Finset.mul_sum]
  congr 1
  -- The `k = α.degree` term on RHS vanishes since `(p^g)^(α.degree + 1) > α.degree`.
  have hdeg_zero : ∀ j : ZMod c, ∀ n : ℕ, α.degree < n → MvPowerSeries.coeff α (W j ^ n) = 0 := by
    intro j n hn
    induction n generalizing α with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = α.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hW0 j, mul_zero]
      · have hx2_pos : 0 < x.2.degree := by
          by_contra h0
          exact hx2 ((Finsupp.degree_eq_zero_iff x.2).1 (by omega))
        rw [ih x.1 (by omega), zero_mul]
  rw [Finset.sum_range_succ (n := α.degree)]
  have hlast : (p : ℂ_[p])⁻¹ *
      (constGapUnit (p ^ g) b₁ α.degree / (p : ℂ_[p]) ^ α.degree *
        MvPowerSeries.coeff α ((b₁ • W (i - 1 - (α.degree : ZMod c)) ^ (p ^ g)) ^ (p ^ g) ^ α.degree)) = 0 := by
    rw [smul_pow, MvPowerSeries.coeff_smul,
      show (W (i - 1 - (α.degree : ZMod c)) ^ (p ^ g)) ^ (p ^ g) ^ α.degree =
        W (i - 1 - (α.degree : ZMod c)) ^ ((p ^ g) ^ (α.degree + 1)) by rw [← pow_mul, ← pow_succ']]
    have hgt : α.degree < (p ^ g) ^ (α.degree + 1) :=
      (Nat.lt_pow_self (one_lt_pow₀ hp.out.one_lt (by omega))).trans
        (Nat.pow_lt_pow_right (one_lt_pow₀ hp.out.one_lt (by omega)) (Nat.lt_succ_self _))
    rw [hdeg_zero _ _ hgt, mul_zero, mul_zero, mul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, MvPowerSeries.coeff_smul,
    show (W (i - 1 - (k : ZMod c)) ^ (p ^ g)) ^ (p ^ g) ^ k =
      W (i - 1 - (k : ZMod c)) ^ ((p ^ g) ^ (k + 1)) by rw [← pow_mul, ← _root_.pow_succ'],
    constGapUnit_succ, show i - 1 - (k : ZMod c) = i - ((k + 1 : ℕ) : ZMod c) by push_cast; ring,
    pow_succ]
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  field_simp [hp_ne]

private lemma coeff_pow_eq_zero_of_deg_lt {σ R : Type*} [CommRing R] {F : MvPowerSeries σ R}
    (hF0 : MvPowerSeries.constantCoeff F = 0) {n : ℕ} {α : σ →₀ ℕ} (h : α.degree < n) :
    MvPowerSeries.coeff α (F ^ n) = 0 := by
  induction n generalizing α with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1.degree + x.2.degree = α.degree := by
      rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    by_cases hx2 : x.2 = 0
    · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hF0, mul_zero]
    · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
        hx2 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
      rw [ih (by omega), zero_mul]

private lemma coeff_prod_eq_zero_of_deg_lt {σ R : Type*} [CommRing R]
    {G : σ → MvPowerSeries σ R} (hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0)
    {β α : σ →₀ ℕ} (h : α.degree < β.degree) :
    MvPowerSeries.coeff α (β.prod fun s e ↦ G s ^ e) = 0 := by
  induction β using Finsupp.induction generalizing α with
  | zero => simp at h
  | single_add s e β' hs he ihβ =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s' e' ↦ G s' ^ e') (pow_zero _), MvPowerSeries.coeff_mul]
    have hdeg_add : (Finsupp.single s e + β').degree = e + β'.degree := by
      rw [map_add, Finsupp.degree_single]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxsum : x.1.degree + x.2.degree = α.degree := by
      rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    by_cases hx1 : x.1.degree < e
    · rw [coeff_pow_eq_zero_of_deg_lt (hG0 s) hx1, zero_mul]
    · rw [ihβ (by omega), mul_zero]

private lemma coeff_pow_eq_of_coeff_eq_le {σ R : Type*} [CommRing R]
    {F G : MvPowerSeries σ R} (hF0 : MvPowerSeries.constantCoeff F = 0)
    (hG0 : MvPowerSeries.constantCoeff G = 0) {n : ℕ}
    (hFG : ∀ α : σ →₀ ℕ, α.degree ≤ n → MvPowerSeries.coeff α F = MvPowerSeries.coeff α G)
    {m : ℕ} (hm : 2 ≤ m) {α : σ →₀ ℕ} (hα : α.degree ≤ n + 1) :
    MvPowerSeries.coeff α (F ^ m) = MvPowerSeries.coeff α (G ^ m) := by
  have hsub : F ^ m - G ^ m = (F - G) * ∑ k ∈ Finset.range m, F ^ k * G ^ (m - 1 - k) := by
    have := geom_sum₂_mul F G m
    simpa [mul_comm] using this.symm
  suffices h0 : MvPowerSeries.coeff α (F ^ m - G ^ m) = 0 by
    exact sub_eq_zero.1 (by rwa [← map_sub])
  rw [hsub, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxsum : x.1.degree + x.2.degree = α.degree := by
    rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  by_cases hx1 : x.1.degree ≤ n
  · rw [map_sub, hFG x.1 hx1, sub_self, zero_mul]
  · have hx2_lt : x.2.degree < 1 := by omega
    have hx2_0 : x.2 = 0 := (Finsupp.degree_eq_zero_iff x.2).1 (by omega)
    rw [hx2_0, MvPowerSeries.coeff_zero_eq_constantCoeff, map_sum]
    have hsum0 : ∑ k ∈ Finset.range m, MvPowerSeries.constantCoeff (F ^ k * G ^ (m - 1 - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.1 hk
      rw [map_mul, map_pow, map_pow, hF0, hG0]
      by_cases hk0 : k = 0
      · subst hk0; rw [pow_zero, one_mul, zero_pow (by omega)]
      · rw [zero_pow hk0, zero_mul]
    rw [hsum0, mul_zero]

private lemma coeff_subst_eq_of_coeff_eq_le {σ R : Type*} [Finite σ] [CommRing R]
    {F G : MvPowerSeries σ R} {g : σ → MvPowerSeries σ R}
    (hg0 : ∀ j, MvPowerSeries.constantCoeff (g j) = 0) {n : ℕ}
    (hFG : ∀ α : σ →₀ ℕ, α.degree ≤ n → MvPowerSeries.coeff α F = MvPowerSeries.coeff α G)
    {α : σ →₀ ℕ} (hα : α.degree ≤ n) :
    MvPowerSeries.coeff α (F.subst g) = MvPowerSeries.coeff α (G.subst g) := by
  have hgs : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  rw [MvPowerSeries.coeff_subst hgs, MvPowerSeries.coeff_subst hgs]
  refine finsum_congr fun β ↦ ?_
  by_cases hβ : β.degree ≤ n
  · rw [hFG β hβ]
  · rw [coeff_prod_eq_zero_of_deg_lt hg0 (by omega), smul_zero, smul_zero]

private lemma coeff_subst_homog_lin_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {F : MvPowerSeries σ R} {g : σ → MvPowerSeries σ R} {c0 : R} {d : ℕ}
    (hg0 : ∀ j, MvPowerSeries.constantCoeff (g j) = 0)
    (hg_lin : ∀ j τ, MvPowerSeries.coeff (Finsupp.single τ 1) (g j) = if τ = j then c0 else 0)
    (hF_lt : ∀ β : σ →₀ ℕ, β.degree < d → MvPowerSeries.coeff β F = 0)
    {α : σ →₀ ℕ} (hα : α.degree = d) :
    MvPowerSeries.coeff α (F.subst g) = c0 ^ d * MvPowerSeries.coeff α F := by
  have hgs : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hpow_lin : ∀ (s : σ) (m : ℕ) (γ : σ →₀ ℕ), γ.degree = m →
      MvPowerSeries.coeff γ (g s ^ m) = if γ = Finsupp.single s m then c0 ^ m else 0 := by
    intro s m
    induction m with
    | zero =>
      intro γ hγ
      have hγ0 : γ = 0 := (Finsupp.degree_eq_zero_iff γ).1 hγ
      subst hγ0; simp
    | succ m ihm =>
      intro γ hγ
      rw [pow_succ, MvPowerSeries.coeff_mul]
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal γ,
          MvPowerSeries.coeff x.1 (g s ^ m) * MvPowerSeries.coeff x.2 (g s) =
            if x = (Finsupp.single s m, Finsupp.single s 1) then c0 ^ (m + 1) else 0 := by
        intro x hx
        have hxsum : x.1.degree + x.2.degree = m + 1 := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx, hγ]
        by_cases hx20 : x.2 = 0
        · have hne : x ≠ (Finsupp.single s m, Finsupp.single s 1) := fun h ↦ by
            have := congrArg Prod.snd h
            simp only [hx20] at this
            exact (Finsupp.single_ne_zero.2 one_ne_zero) this.symm
          rw [ite_eq_right hne, hx20, MvPowerSeries.coeff_zero_eq_constantCoeff, hg0 s, mul_zero]
        · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
            hx20 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
          by_cases hx1 : x.1.degree < m
          · have hne : x ≠ (Finsupp.single s m, Finsupp.single s 1) := fun h ↦ by
              have := congrArg (fun z : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ z.1.degree) h
              simp at this; omega
            rw [ite_eq_right hne, coeff_pow_eq_zero_of_deg_lt (hg0 s) hx1, zero_mul]
          · have hx1_eq : x.1.degree = m := by omega
            have hx2_eq : x.2.degree = 1 := by omega
            obtain ⟨τ, hτ⟩ := (Finsupp.sum_eq_one_iff x.2).mp (show x.2.sum (fun _ n ↦ n) = 1 from hx2_eq)
            rw [ihm x.1 hx1_eq, hτ, hg_lin s τ]
            by_cases h1 : x.1 = Finsupp.single s m
            · by_cases h2 : τ = s
              · subst h2
                rw [ite_eq_left (Prod.ext h1 hτ), ite_eq_left h1, ite_eq_left rfl, pow_succ]
              · have hne : x ≠ (Finsupp.single s m, Finsupp.single s 1) := fun h ↦
                  h2 (Finsupp.single_left_injective one_ne_zero (hτ.symm.trans (congrArg Prod.snd h)))
                rw [ite_eq_right hne, ite_eq_right h2, mul_zero]
            · have hne : x ≠ (Finsupp.single s m, Finsupp.single s 1) := fun h ↦
                h1 (congrArg Prod.fst h)
              rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hγ_eq : γ = Finsupp.single s (m + 1)
      · rw [ite_eq_left (by rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add, hγ_eq]),
          ite_eq_left hγ_eq]
      · rw [ite_eq_right (by rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]; exact fun h ↦ hγ_eq h.symm),
          ite_eq_right hγ_eq]
  have hprod_eq : ∀ (β γ : σ →₀ ℕ), β.degree = γ.degree →
      MvPowerSeries.coeff γ (β.prod fun s e ↦ g s ^ e) =
        if β = γ then c0 ^ γ.degree else 0 := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      intro γ hγ
      have hγ0 : γ = 0 := (Finsupp.degree_eq_zero_iff γ).1 (by simpa using hγ.symm)
      subst hγ0; simp
    | single_add s e β' hs he ihβ =>
      intro γ hγ
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun s' e' ↦ g s' ^ e') (pow_zero _), MvPowerSeries.coeff_mul]
      have hdeg_add : e + β'.degree = γ.degree := by
        rw [← hγ, map_add, Finsupp.degree_single]
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal γ,
          MvPowerSeries.coeff x.1 (g s ^ e) * MvPowerSeries.coeff x.2 (β'.prod fun s' e' ↦ g s' ^ e') =
            if x = (Finsupp.single s e, β') then c0 ^ γ.degree else 0 := by
        intro x hx
        have hxsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx1 : x.1.degree < e
        · have hne : x ≠ (Finsupp.single s e, β') := fun h ↦ by
            have := congrArg (fun z : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ z.1.degree) h
            simp at this; omega
          rw [ite_eq_right hne, coeff_pow_eq_zero_of_deg_lt (hg0 s) hx1, zero_mul]
        · by_cases hx2 : x.2.degree < β'.degree
          · have hne : x ≠ (Finsupp.single s e, β') := fun h ↦ by
              have := congrArg (fun z : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ z.2.degree) h
              simp at this; omega
            rw [ite_eq_right hne, coeff_prod_eq_zero_of_deg_lt hg0 hx2, mul_zero]
          · have hx1_eq : x.1.degree = e := by omega
            have hx2_eq : x.2.degree = β'.degree := by omega
            rw [hpow_lin s e x.1 hx1_eq, ihβ x.2 hx2_eq.symm]
            by_cases h1 : x.1 = Finsupp.single s e
            · by_cases h2 : β' = x.2
              · rw [ite_eq_left (Prod.ext h1 h2.symm), ite_eq_left h1, ite_eq_left h2,
                  ← pow_add, hx2_eq, hdeg_add]
              · have hne : x ≠ (Finsupp.single s e, β') := fun h ↦ h2 (congrArg Prod.snd h).symm
                rw [ite_eq_right hne, ite_eq_right h2, mul_zero]
            · have hne : x ≠ (Finsupp.single s e, β') := fun h ↦ h1 (congrArg Prod.fst h)
              rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases heq : Finsupp.single s e + β' = γ
      · rw [ite_eq_left (Finset.HasAntidiagonal.mem_antidiagonal.2 heq), ite_eq_left heq]
      · rw [ite_eq_right (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact heq), ite_eq_right heq]
  rw [MvPowerSeries.coeff_subst hgs, finsum_eq_single _ α]
  · rw [hprod_eq α α rfl, ite_eq_left rfl, hα, smul_eq_mul, mul_comm]
  · intro β hβ
    rcases lt_trichotomy β.degree α.degree with hlt | heq | hgt
    · rw [hF_lt β (by omega), zero_smul]
    · rw [hprod_eq β α heq, ite_eq_right hβ, smul_zero]
    · rw [coeff_prod_eq_zero_of_deg_lt hg0 hgt, smul_zero]

private lemma supp_modEq_pow {σ R : Type*} [CommRing R] {m : ℕ}
    {F : MvPowerSeries σ R} (hF : ∀ α : σ →₀ ℕ, MvPowerSeries.coeff α F ≠ 0 → α.degree ≡ 1 [MOD m])
    (k : ℕ) (α : σ →₀ ℕ) (hα : MvPowerSeries.coeff α (F ^ k) ≠ 0) :
    α.degree ≡ k [MOD m] := by
  induction k generalizing α with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one] at hα
    have h0 : α = 0 := by by_contra hne; exact hα (ite_eq_right hne)
    subst h0; exact Nat.ModEq.refl 0
  | succ k ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul] at hα
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have h1 : x.1.degree ≡ k [MOD m] := ih x.1 (left_ne_zero_of_mul hne)
    have h2 : x.2.degree ≡ 1 [MOD m] := hF x.2 (right_ne_zero_of_mul hne)
    have hsum : x.1.degree + x.2.degree = α.degree := by
      rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    rw [← hsum]
    exact h1.add h2

private lemma supp_modEq_prod {σ R : Type*} [CommRing R] {m : ℕ}
    {G : σ → MvPowerSeries σ R}
    (hG : ∀ j (α : σ →₀ ℕ), MvPowerSeries.coeff α (G j) ≠ 0 → α.degree ≡ 1 [MOD m])
    (β α : σ →₀ ℕ) (hα : MvPowerSeries.coeff α (β.prod fun s e ↦ G s ^ e) ≠ 0) :
    α.degree ≡ β.degree [MOD m] := by
  induction β using Finsupp.induction generalizing α with
  | zero =>
    rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one] at hα
    have h0 : α = 0 := by by_contra hne; exact hα (ite_eq_right hne)
    subst h0; exact Nat.ModEq.refl 0
  | single_add s e β' hs he ihβ =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s' e' ↦ G s' ^ e') (pow_zero _), MvPowerSeries.coeff_mul] at hα
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have h1 : x.1.degree ≡ e [MOD m] := supp_modEq_pow (hG s) e x.1 (left_ne_zero_of_mul hne)
    have h2 : x.2.degree ≡ β'.degree [MOD m] := ihβ x.2 (right_ne_zero_of_mul hne)
    have hsum : x.1.degree + x.2.degree = α.degree := by
      rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    rw [← hsum, map_add, Finsupp.degree_single]
    exact h1.add h2

private lemma supp_modEq_subst {σ R : Type*} [Finite σ] [CommRing R] {m : ℕ}
    {F : MvPowerSeries σ R} {G : σ → MvPowerSeries σ R}
    (hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0)
    (hF : ∀ α : σ →₀ ℕ, MvPowerSeries.coeff α F ≠ 0 → α.degree ≡ 1 [MOD m])
    (hG : ∀ j (α : σ →₀ ℕ), MvPowerSeries.coeff α (G j) ≠ 0 → α.degree ≡ 1 [MOD m])
    (α : σ →₀ ℕ) (hα : MvPowerSeries.coeff α (F.subst G) ≠ 0) :
    α.degree ≡ 1 [MOD m] := by
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hG0)] at hα
  by_contra hnot
  apply hα
  refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
  by_cases h1 : MvPowerSeries.coeff β F = 0
  · rw [h1, zero_smul]
  · by_cases h2 : MvPowerSeries.coeff α (β.prod fun s e ↦ G s ^ e) = 0
    · rw [h2, smul_zero]
    · exact absurd ((supp_modEq_prod hG β α h2).trans (hF β h1)) hnot

/-- **Uniqueness of the formal logarithm of `Y(p Z) = g_E(Y(Z))`:**
if `F₁, F₂ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]` have zero constant term, identical linear
parts `X i`, and both satisfy `F(g_E(t)) = p • F(t)` where `g_E(0) = 0` has linear part `p • X i`,
then `F₁ = F₂`. -/
theorem eq_of_subst_eq_p_smul {c p : ℕ} [hp : Fact p.Prime] [NeZero c]
    {g_E F₁ F₂ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hg0 : ∀ j, MvPowerSeries.constantCoeff (g_E j) = 0)
    (hg_lin : ∀ j τ, MvPowerSeries.coeff (Finsupp.single τ 1) (g_E j) =
      if τ = j then (p : ℂ_[p]) else 0)
    (hF_lin : ∀ j (α : ZMod c →₀ ℕ), α.degree ≤ 1 →
      MvPowerSeries.coeff α (F₁ j) = MvPowerSeries.coeff α (F₂ j))
    (hF₁ : ∀ j, (F₁ j).subst g_E = (p : ℂ_[p]) • F₁ j)
    (hF₂ : ∀ j, (F₂ j).subst g_E = (p : ℂ_[p]) • F₂ j) :
    F₁ = F₂ := by
  have hg_subst : MvPowerSeries.HasSubst g_E := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hdiff : ∀ d : ℕ, ∀ (j : ZMod c) (α : ZMod c →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α (F₁ j - F₂ j) = 0 := by
    intro d
    induction d with
    | zero =>
      intro j α hα
      rw [map_sub, hF_lin j α (by omega), sub_self]
    | succ d ih =>
      intro j α hα
      by_cases hle1 : α.degree ≤ 1
      · rw [map_sub, hF_lin j α hle1, sub_self]
      · by_cases hle : α.degree ≤ d
        · exact ih j α hle
        · have hdeg_eq : α.degree = d + 1 := by omega
          have hge2 : 2 ≤ α.degree := by omega
          have hsub_eq : (F₁ j - F₂ j).subst g_E = (p : ℂ_[p]) • (F₁ j - F₂ j) := by
            rw [← MvPowerSeries.substAlgHom_apply hg_subst, map_sub,
              MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
              hF₁ j, hF₂ j, smul_sub]
          have hcoeff_eq := congrArg (MvPowerSeries.coeff α) hsub_eq
          rw [MvPowerSeries.coeff_smul, coeff_subst_homog_lin_eq hg0 hg_lin
            (fun β hβ ↦ ih j β (by omega)) hdeg_eq] at hcoeff_eq
          have hfac : ((p : ℂ_[p]) ^ (d + 1) - (p : ℂ_[p])) * MvPowerSeries.coeff α (F₁ j - F₂ j) = 0 := by
            linear_combination hcoeff_eq
          have hfac_ne : (p : ℂ_[p]) ^ (d + 1) - (p : ℂ_[p]) ≠ 0 := by
            intro h0
            have heq : (p : ℂ_[p]) ^ (d + 1) = (p : ℂ_[p]) := sub_eq_zero.1 h0
            have hnorm := congrArg norm heq
            rw [norm_pow, New.norm_p_eq_inv] at hnorm
            have hlt : ((p : ℝ)⁻¹) ^ (d + 1) < (p : ℝ)⁻¹ := by
              have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
              have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
              calc ((p : ℝ)⁻¹) ^ (d + 1) ≤ ((p : ℝ)⁻¹) ^ 2 :=
                    pow_le_pow_of_le_one hinv_pos.le hinv_lt.le (by omega)
                _ < ((p : ℝ)⁻¹) ^ 1 := pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt (by omega)
                _ = (p : ℝ)⁻¹ := pow_one _
            linarith
          exact (mul_eq_zero.1 hfac).resolve_left hfac_ne
  funext j
  ext α
  exact sub_eq_zero.1 (hdiff α.degree j α le_rfl)

private lemma coeff_rename_equiv {σ R : Type*} [CommRing R] (e : σ ≃ σ)
    (F : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (F.rename e) = MvPowerSeries.coeff (α.mapDomain e.symm) F := by
  classical
  rw [MvPowerSeries.coeff_rename, Finset.sum_eq_single (α.mapDomain e.symm)]
  · intro d hd hne
    exfalso
    rw [Set.Finite.mem_toFinset] at hd
    have hd' : d.mapDomain e = α := hd
    exact hne (by rw [← hd', ← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id])
  · intro hnot
    exfalso
    apply hnot
    rw [Set.Finite.mem_toFinset]
    change (α.mapDomain e.symm).mapDomain e = α
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]

private lemma degree_mapDomain_equiv {σ : Type*} [Fintype σ] (e : σ ≃ σ) (α : σ →₀ ℕ) :
    (α.mapDomain e).degree = α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]

private lemma honda_mod_prime_step {c p g n : ℕ} [hp : Fact p.Prime] [NeZero c]
    {S : Type*} [CommRing S] (hchar_mod : CharP (S ⧸ Ideal.span {(p : S)}) p)
    (σ : S →+* S) (hσ_frob : ∀ x : S, (p : S) ∣ σ x - x ^ (p ^ g))
    (b₁ : S) (hb₁_pow : ∀ m : ℕ, m ≡ 1 [MOD p ^ g - 1] → (p : S) ∣ b₁ ^ m - b₁)
    (g_E f : ZMod c → MvPowerSeries (ZMod c) S)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g_E i) = 0)
    (hg_mod : ∀ i (α : ZMod c →₀ ℕ),
      (p : S) ∣ MvPowerSeries.coeff α (g_E i - MvPowerSeries.C b₁ * MvPowerSeries.X (i - 1) ^ (p ^ g)))
    (hf_deg : ∀ i (α : ZMod c →₀ ℕ), n < α.degree → MvPowerSeries.coeff α (f i) = 0)
    (hf_supp : ∀ i (α : ZMod c →₀ ℕ), MvPowerSeries.coeff α (f i) ≠ 0 → α.degree ≡ 1 [MOD p ^ g - 1])
    (hf_σ : ∀ i, (f i).map σ = (f (i + 1)).rename (Equiv.subRight (1 : ZMod c)))
    (j : ZMod c) (α : ZMod c →₀ ℕ) :
    (p : S) ∣ MvPowerSeries.coeff α ((f j).subst g_E - MvPowerSeries.C b₁ * (f (j - 1)) ^ (p ^ g)) := by
  let Q := S ⧸ Ideal.span {(p : S)}
  let red : S →+* Q := Ideal.Quotient.mk (Ideal.span {(p : S)})
  have : CharP Q p := hchar_mod
  have : CharP (MvPowerSeries (ZMod c) Q) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := ZMod c)) p
  have : ExpChar (MvPowerSeries (ZMod c) Q) p := ExpChar.prime hp.out
  have hg_subst : MvPowerSeries.HasSubst g_E := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hred_g : (fun k ↦ (g_E k).map red) =
      fun k ↦ MvPowerSeries.C (red b₁) * (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g) := by
    funext k; ext β
    rw [MvPowerSeries.coeff_map]
    have h0 : red (MvPowerSeries.coeff β (g_E k -
        MvPowerSeries.C b₁ * MvPowerSeries.X (k - 1) ^ (p ^ g))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hg_mod k β))
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, ← MvPowerSeries.coeff_map, map_mul, MvPowerSeries.map_C, map_pow, MvPowerSeries.map_X]
  have hred_σ : ∀ x : S, red (σ x) = red x ^ (p ^ g) := fun x ↦ by
    have h0 : red (σ x - x ^ (p ^ g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hσ_frob x))
    rw [map_sub, map_pow, sub_eq_zero] at h0; exact h0
  have hred_b₁_pow : ∀ m : ℕ, m ≡ 1 [MOD p ^ g - 1] → red b₁ ^ m = red b₁ := fun m hm ↦ by
    have h0 : red (b₁ ^ m - b₁) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hb₁_pow m hm))
    rw [map_sub, map_pow, sub_eq_zero] at h0; exact h0
  have hA_map : ((f j).subst g_E).map red =
      ((f j).map red).subst (fun k ↦ MvPowerSeries.C (red b₁) *
        (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) := by
    rw [MvPowerSeries.map_subst hg_subst, hred_g]
  have hB_map : (MvPowerSeries.C b₁ * (f (j - 1)) ^ (p ^ g)).map red =
      MvPowerSeries.C (red b₁) * ((f (j - 1)).map red) ^ (p ^ g) := by
    rw [map_mul, MvPowerSeries.map_C, map_pow]
  have h_pow_f : ((f (j - 1)).map red) ^ (p ^ g) =
      ((f j).map red).subst (fun k ↦
        (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) := by
    have hfin : ∃ T : Finset (ZMod c →₀ ℕ), ∀ a, a ∉ T → MvPowerSeries.coeff a (f (j - 1)) = 0 := by
      let B_fin : Finset (ZMod c →₀ ℕ) :=
        (Fintype.piFinset fun _ : ZMod c ↦ Finset.range (n + 1)).image Finsupp.equivFunOnFinite.symm
      refine ⟨B_fin, fun a ha ↦ ?_⟩
      by_cases hgt : n < a.degree
      · exact hf_deg (j - 1) a hgt
      · exfalso; apply ha
        refine Finset.mem_image.2 ⟨fun x ↦ a x, Fintype.mem_piFinset.2 fun x ↦ ?_, by ext x; simp⟩
        have hle : a x ≤ a.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        exact Finset.mem_range.2 (by omega)
    obtain ⟨T, hT⟩ := hfin
    have hf_eq_sum : (f (j - 1)).map red =
        ∑ a ∈ T, MvPowerSeries.monomial a (red (MvPowerSeries.coeff a (f (j - 1)))) := by
      ext β
      rw [MvPowerSeries.coeff_map, map_sum]
      simp_rw [MvPowerSeries.coeff_monomial]
      rw [Finset.sum_ite_eq]
      by_cases hβ : β ∈ T
      · rw [ite_eq_left hβ]
      · rw [ite_eq_right hβ, hT β hβ, map_zero]
    have h_sum_pow : ∀ (U : Finset (ZMod c →₀ ℕ))
        (u : (ZMod c →₀ ℕ) → MvPowerSeries (ZMod c) Q),
        (∑ a ∈ U, u a) ^ (p ^ g) = ∑ a ∈ U, u a ^ (p ^ g) := by
      intro U u
      induction U using Finset.cons_induction with
      | empty => simp [zero_pow (pow_ne_zero g hp.out.ne_zero)]
      | cons a U ha ih =>
        rw [Finset.sum_cons, add_pow_expChar_pow, ih, Finset.sum_cons]
    have hmon_pow : ∀ (a : ZMod c →₀ ℕ) (r : Q) (m : ℕ),
        (MvPowerSeries.monomial a r) ^ m = MvPowerSeries.monomial (m • a) (r ^ m) := by
      intro a r m
      induction m with
      | zero => simp [MvPowerSeries.monomial_zero_eq_C]
      | succ m ih =>
        rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, succ_nsmul, pow_succ]
    have hprod_Xq : ∀ d : ZMod c →₀ ℕ,
        (d.prod fun k e ↦
          ((MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e) =
        MvPowerSeries.monomial ((p ^ g) • d.mapDomain (Equiv.subRight (1 : ZMod c))) 1 := by
      intro d
      induction d using Finsupp.induction with
      | zero => simp [MvPowerSeries.monomial_zero_eq_C]
      | single_add k e d' hk he ih =>
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun k' e' ↦ ((MvPowerSeries.X (k' - 1) :
            MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e') (pow_zero _),
          ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single, smul_add, ← pow_mul]
        have hXp : (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g * e) =
            MvPowerSeries.monomial ((p ^ g) • Finsupp.single (Equiv.subRight (1 : ZMod c) k) e) 1 := by
          ext β; rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_monomial, Finsupp.smul_single]
          simp [Equiv.subRight_apply]
        rw [hXp, MvPowerSeries.monomial_mul_monomial, one_mul]
    have hsub_Xq : MvPowerSeries.HasSubst (fun k : ZMod c ↦
        (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun k ↦ by
        rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (pow_ne_zero g hp.out.ne_zero)]
    have hcoeff_σ (a : ZMod c →₀ ℕ) :
        red (MvPowerSeries.coeff a (f (j - 1))) ^ (p ^ g) =
          red (MvPowerSeries.coeff (a.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (f j)) := by
      rw [← hred_σ, ← MvPowerSeries.coeff_map, hf_σ (j - 1), sub_add_cancel, coeff_rename_equiv]
    rw [hf_eq_sum, h_sum_pow]
    ext β
    rw [map_sum, MvPowerSeries.coeff_subst hsub_Xq]
    simp_rw [hmon_pow, MvPowerSeries.coeff_monomial, hcoeff_σ]
    by_cases hdiv : ∃ a : ZMod c →₀ ℕ, (p ^ g) • a = β
    · obtain ⟨a, rfl⟩ := hdiv
      have hnsmul_inj : Function.Injective (fun x : ZMod c →₀ ℕ ↦ (p ^ g) • x) := fun a₁ a₂ h ↦ by
        ext x
        have hx := congrFun (congrArg DFunLike.coe h) x
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
        exact mul_left_cancel₀ (pow_ne_zero g hp.out.ne_zero) hx
      let d₀ : ZMod c →₀ ℕ := a.mapDomain (Equiv.subRight (1 : ZMod c)).symm
      have hd₀_map : d₀.mapDomain (Equiv.subRight (1 : ZMod c)) = a := by
        dsimp only [d₀]; rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      have hrhs : (∑ᶠ d : ZMod c →₀ ℕ, MvPowerSeries.coeff d ((f j).map red) •
          MvPowerSeries.coeff ((p ^ g) • a) (d.prod fun k e ↦
            ((MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e)) =
          red (MvPowerSeries.coeff d₀ (f j)) := by
        rw [finsum_eq_single _ d₀]
        · rw [hprod_Xq, hd₀_map, MvPowerSeries.coeff_monomial, ite_eq_left rfl,
            MvPowerSeries.coeff_map, smul_eq_mul, mul_one]
        · intro d hd
          rw [hprod_Xq, MvPowerSeries.coeff_monomial]
          have hne : (p ^ g) • a ≠ (p ^ g) • d.mapDomain (Equiv.subRight (1 : ZMod c)) := fun h ↦ by
            have h1 : d.mapDomain (Equiv.subRight (1 : ZMod c)) = a := hnsmul_inj h.symm
            exact hd (by dsimp only [d₀]; rw [← h1, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id])
          rw [ite_eq_right hne, smul_eq_mul, mul_zero]
      rw [hrhs]
      have hsum_eq : ∑ x ∈ T, (if (p ^ g) • a = (p ^ g) • x then
          red (MvPowerSeries.coeff (x.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (f j)) else 0) =
          if a ∈ T then red (MvPowerSeries.coeff d₀ (f j)) else 0 := by
        have hcongr : ∀ x ∈ T,
            (if (p ^ g) • a = (p ^ g) • x then
              red (MvPowerSeries.coeff (x.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (f j)) else 0) =
            (if a = x then red (MvPowerSeries.coeff d₀ (f j)) else 0) := fun x _ ↦ by
          by_cases hx : a = x
          · subst hx; simp [d₀]
          · rw [ite_eq_right (fun h ↦ hx (hnsmul_inj h)), ite_eq_right hx]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
      rw [hsum_eq]
      by_cases haT : a ∈ T
      · rw [ite_eq_left haT]
      · rw [ite_eq_right haT]
        have h0 : MvPowerSeries.coeff a (f (j - 1)) = 0 := hT a haT
        have h0' := hcoeff_σ a
        rw [h0, map_zero, zero_pow (pow_ne_zero g hp.out.ne_zero)] at h0'
        exact h0'
    · have hlhs0 : ∑ x ∈ T, (if β = (p ^ g) • x then
          red (MvPowerSeries.coeff (x.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (f j)) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hdiv ⟨x, h.symm⟩
      have hrhs0 : (∑ᶠ d : ZMod c →₀ ℕ, MvPowerSeries.coeff d ((f j).map red) •
          MvPowerSeries.coeff β (d.prod fun k e ↦
            ((MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e)) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        rw [hprod_Xq, MvPowerSeries.coeff_monomial, ite_eq_right (fun h ↦ hdiv ⟨_, h.symm⟩),
          smul_eq_mul, mul_zero]
      rw [hlhs0, hrhs0]
  have hred_eq : ((f j).subst g_E).map red = (MvPowerSeries.C b₁ * (f (j - 1)) ^ (p ^ g)).map red := by
    rw [hA_map, hB_map, h_pow_f]
    have hsub1 : MvPowerSeries.HasSubst (fun k : ZMod c ↦
        MvPowerSeries.C (red b₁) *
          (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun k ↦ by
        rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (pow_ne_zero g hp.out.ne_zero), mul_zero]
    have hsub2 : MvPowerSeries.HasSubst (fun k : ZMod c ↦
        (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun k ↦ by
        rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (pow_ne_zero g hp.out.ne_zero)]
    have hprod_C (d : ZMod c →₀ ℕ) :
        (d.prod fun k e ↦ (MvPowerSeries.C (red b₁) *
          (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e) =
        MvPowerSeries.C (red b₁ ^ d.degree) *
          (d.prod fun k e ↦ ((MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) ^ e) := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    have hC_subst : MvPowerSeries.C (red b₁) * ((f j).map red).subst (fun k ↦
          (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) =
        (MvPowerSeries.C (red b₁) * (f j).map red).subst (fun k ↦
          (MvPowerSeries.X (k - 1) : MvPowerSeries (ZMod c) Q) ^ (p ^ g)) := by
      symm
      rw [← MvPowerSeries.substAlgHom_apply hsub2, map_mul, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C]
    rw [hC_subst]
    ext β
    rw [MvPowerSeries.coeff_subst hsub1, MvPowerSeries.coeff_subst hsub2]
    refine finsum_congr fun d ↦ ?_
    rw [hprod_C d, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map,
      smul_eq_mul, smul_eq_mul]
    by_cases hd0 : MvPowerSeries.coeff d (f j) = 0
    · simp [hd0]
    · rw [hred_b₁_pow d.degree (hf_supp j d hd0)]; ring
  have h0 : red (MvPowerSeries.coeff α ((f j).subst g_E - MvPowerSeries.C b₁ * (f (j - 1)) ^ (p ^ g))) = 0 := by
    rw [map_sub, map_sub, ← MvPowerSeries.coeff_map, ← MvPowerSeries.coeff_map, hred_eq, sub_self]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)

/-- **GENERAL-`k` ABSTRACT MULTIVARIABLE HONDA'S LEMMA:**
Let `R : Subring (New.valRingCp p)` be a subring of `valRingCp p` in which `1 - p^m` is a unit for
every `m ≥ 1`, equipped with a ring endomorphism `σ : R →+* R` satisfying `p ∣ σ x - x ^ (p^g)`
for all `x : R`, and a unit `b₁ : Rˣ` fixed by `σ`.
Let `g_E : ZMod c → MvPowerSeries (ZMod c) R` have zero constant term, linear part `p • X_i`,
support on degrees `≡ 1 (mod p^g - 1)`, `p ∣ g_E i - C b₁ * X (i - 1) ^ (p^g)`, and
`σ`-equivariance `(g_E i).map σ = (g_E (i + 1)).rename (Equiv.subRight 1)`.
Then there exists `h : ZMod c → MvPowerSeries (ZMod c) R` with zero constant term and linear part
`X_i` whose pushforward to `ℂ_[p]` satisfies the Honda logarithm intertwining identity
`(hondaLog (fun _ ↦ g) (constGapUnit (p^g) b₁) i).subst (h.subst g_E) = p • (hondaLog ... i).subst h`! -/
theorem exists_integral_honda_comparison {c p g : ℕ} [hp : Fact p.Prime] [NeZero c] (hg : 1 ≤ g)
    (R : Subring (New.valRingCp p))
    (hR_unit : ∀ m : ℕ, 1 ≤ m → IsUnit (1 - (p : R) ^ m))
    (σ : R →+* R) (hσ_frob : ∀ x : R, (p : R) ∣ σ x - x ^ (p ^ g))
    (b₁ : Rˣ) (hσ_b₁ : σ (b₁ : R) = (b₁ : R))
    (g_E : ZMod c → MvPowerSeries (ZMod c) R)
    (hg_supp : ∀ i (α : ZMod c →₀ ℕ), MvPowerSeries.coeff α (g_E i) ≠ 0 → α.degree ≡ 1 [MOD p ^ g - 1])
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g_E i) = 0)
    (hg_lin : ∀ i τ, MvPowerSeries.coeff (Finsupp.single τ 1) (g_E i) = if τ = i then (p : R) else 0)
    (hg_mod : ∀ i (α : ZMod c →₀ ℕ),
      (p : R) ∣ MvPowerSeries.coeff α (g_E i - MvPowerSeries.C (b₁ : R) * MvPowerSeries.X (i - 1) ^ (p ^ g)))
    (hg_σ : ∀ i, (g_E i).map σ = (g_E (i + 1)).rename (Equiv.subRight 1)) :
    ∃ h : ZMod c → MvPowerSeries (ZMod c) R,
      (∀ i, MvPowerSeries.constantCoeff (h i) = 0) ∧
      (∀ i τ, MvPowerSeries.coeff (Finsupp.single τ 1) (h i) = if τ = i then 1 else 0) ∧
      let ι : R →+* ℂ_[p] := (New.valRingCp p).subtype.comp R.subtype
      let hCp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun i ↦ (h i).map ι
      let gCp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun i ↦ (g_E i).map ι
      let L_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] :=
        hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) (ι (b₁ : R)) k)
      ∀ i : ZMod c, (L_H i).subst (fun j ↦ (hCp j).subst gCp) = (p : ℂ_[p]) • (L_H i).subst hCp := by
  -- Helper: `R` embeds injectively into `ℂ_[p]`, so `R` is torsion-free (`p * x = p * y → x = y`).
  let ι : R →+* ℂ_[p] := (New.valRingCp p).subtype.comp R.subtype
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hp_R_ne : (p : R) ≠ 0 := fun h0 ↦ by
    have := congrArg ι h0
    simp only [map_natCast, map_zero] at this
    exact Nat.cast_ne_zero.2 hp.out.ne_zero this
  have hp_mul_inj : ∀ x y : R, (p : R) * x = (p : R) * y → x = y := fun x y h ↦ by
    apply hι_inj
    have h' := congrArg ι h
    simp only [map_mul, map_natCast] at h'
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) h'
  have hq_gt1 : 1 < p ^ g := one_lt_pow₀ hp.out.one_lt (by omega)
  have hqm1_pos : 0 < p ^ g - 1 := by omega
  have hb₁_pow_mod : ∀ m : ℕ, m ≡ 1 [MOD p ^ g - 1] → (p : R) ∣ (b₁ : R) ^ m - (b₁ : R) := by
    have hb₁_q : (p : R) ∣ (b₁ : R) ^ (p ^ g - 1) - 1 := by
      have h1 := hσ_frob (b₁ : R)
      rw [hσ_b₁] at h1
      have h2 : (b₁ : R) - (b₁ : R) ^ (p ^ g) = -((b₁ : R) * ((b₁ : R) ^ (p ^ g - 1) - 1)) := by
        have hpow : (b₁ : R) ^ (p ^ g) = (b₁ : R) * (b₁ : R) ^ (p ^ g - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq_gt1.le, pow_add, pow_one, mul_comm]
        rw [hpow]; ring
      rw [h2, dvd_neg] at h1
      have h3 := dvd_mul_of_dvd_right h1 ((b₁⁻¹ : Rˣ) : R)
      simpa [mul_assoc, mul_left_comm, Units.mul_inv] using h3
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have h_eq := Nat.ModEq.symm hm
      rw [Nat.modEq_zero_iff_dvd] at h_eq
      have hle1 : p ^ g - 1 ≤ 1 := Nat.le_of_dvd one_pos h_eq
      have h1 : p ^ g - 1 = 1 := by omega
      rw [h1, pow_one] at hb₁_q
      rw [pow_zero, ← neg_sub]
      exact dvd_neg.2 hb₁_q
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 1 + t * (p ^ g - 1) := by
        have := (Nat.modEq_iff_exists_eq_add hm1).1 hm.symm
        exact this.imp fun t ht ↦ by linarith
      rw [ht, pow_add, pow_one, mul_comm t, pow_mul, show (b₁ : R) * ((b₁ : R) ^ (p ^ g - 1)) ^ t - (b₁ : R) =
        (b₁ : R) * (((b₁ : R) ^ (p ^ g - 1)) ^ t - 1 ^ t) by simp [mul_sub]]
      exact dvd_mul_of_dvd_right (hb₁_q.trans (sub_dvd_pow_sub_pow _ _ t)) _
  -- Build the degree-`n` truncated comparison `hApprox n` by strong induction on `n`!
  -- State the exact package preserved at every degree `n`.
  let P_step (n : ℕ) :=
    { H : ZMod c → MvPowerSeries (ZMod c) R //
      (∀ i α, n < α.degree → MvPowerSeries.coeff α (H i) = 0) ∧
      (∀ i, MvPowerSeries.constantCoeff (H i) = 0) ∧
      (∀ i τ, 1 ≤ n → MvPowerSeries.coeff (Finsupp.single τ 1) (H i) = if τ = i then 1 else 0) ∧
      (∀ i α, MvPowerSeries.coeff α (H i) ≠ 0 → α.degree ≡ 1 [MOD p ^ g - 1]) ∧
      (∀ i, (H i).map σ = (H (i + 1)).rename (Equiv.subRight 1)) ∧
      (∀ i α, α.degree ≤ n →
        let H_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (H j).map ι
        let g_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (g_E j).map ι
        let L_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] :=
          hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) (ι (b₁ : R)) k)
        MvPowerSeries.coeff α ((L_H i).subst (fun j ↦ (H_cp j).subst g_cp)) =
          (p : ℂ_[p]) * MvPowerSeries.coeff α ((L_H i).subst H_cp)) }
  -- Core step lemma: from `H : P_step n` (`n ≥ 1`), extend to `H' : P_step (n + 1)` agreeing on degrees `≤ n`!
  have h_step : ∀ n : ℕ, 1 ≤ n → ∀ H : P_step n,
      ∃ H' : P_step (n + 1), ∀ i α, α.degree ≤ n → MvPowerSeries.coeff α (H'.1 i) = MvPowerSeries.coeff α (H.1 i) := by
    intro n hn H
    let f : ZMod c → MvPowerSeries (ZMod c) R := H.1
    obtain ⟨hf_deg, hf0, hf_lin, hf_supp, hf_σ, hf_eq⟩ := H.2
    have hg_subst : MvPowerSeries.HasSubst g_E := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
    let A : ZMod c → MvPowerSeries (ZMod c) R := fun j ↦ (f j).subst g_E
    let B : ZMod c → MvPowerSeries (ZMod c) R := fun j ↦ MvPowerSeries.C (b₁ : R) * (f (j - 1)) ^ (p ^ g)
    -- Step 1: prove `p ∣ coeff α (A j - B j)` for EVERY `j` and EVERY `α` via `honda_mod_prime_step`!
    have hchar_mod : CharP (R ⧸ Ideal.span {(p : R)}) p := by
      let red : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk (Ideal.span {(p : R)})
      refine ⟨fun m ↦ ?_⟩
      rw [← map_natCast red, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨t, ht⟩
        have hι_t := congrArg ι ht
        simp only [map_natCast, map_mul] at hι_t
        have hnorm := congrArg norm hι_t
        rw [norm_mul, New.norm_p_eq_inv (p := p)] at hnorm
        have ht_le : ‖ι t‖ ≤ 1 := (R.subtype t).property
        have h_le : ‖(m : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rw [hnorm]; exact mul_le_of_le_one_right (by positivity) ht_le
        by_contra hndvd
        have hcop : p.Coprime m := hp.out.coprime_iff_not_dvd.2 hndvd
        have h1 : ‖(m : ℂ_[p])‖ = 1 := hcop.norm_natCast_eq_one ℂ_[p]
        have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
        linarith
      · rintro ⟨k, rfl⟩
        exact ⟨(k : R), by push_cast; rfl⟩
    have hAB_mod : ∀ j (α : ZMod c →₀ ℕ), (p : R) ∣ MvPowerSeries.coeff α (A j - B j) :=
      honda_mod_prime_step hchar_mod σ hσ_frob (b₁ : R) hb₁_pow_mod g_E f hg0 hg_mod hf_deg hf_supp hf_σ
    -- Step 2: Apply Dwork's congruence in `MvPowerSeries (ZMod c) R` to divide `(L_H i)(A) - p (L_H i)(f)` by `p`!
    have hAB_dvd : ∀ j : ZMod c, (p : MvPowerSeries (ZMod c) R) ∣ A j - B j := fun j ↦ by
      let Wj : MvPowerSeries (ZMod c) R := fun α ↦ (hAB_mod j α).choose
      refine ⟨Wj, ?_⟩
      apply MvPowerSeries.ext; intro α
      rw [show (p : MvPowerSeries (ZMod c) R) = MvPowerSeries.C (p : R) by simp, MvPowerSeries.coeff_C_mul]
      exact (hAB_mod j α).choose_spec
    have hDwork : ∀ (j : ZMod c) (k : ℕ),
        ∃ Q : MvPowerSeries (ZMod c) R,
          A j ^ ((p ^ g) ^ k) - B j ^ ((p ^ g) ^ k) = (p : MvPowerSeries (ZMod c) R) ^ (k + 1) * Q :=
      fun j k ↦ dwork_pow_pow_sub_dvd (R := MvPowerSeries (ZMod c) R) hg (hAB_dvd j) k
    choose Q hQ using hDwork
    let f_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (f j).map ι
    let g_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (g_E j).map ι
    let A_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (A j).map ι
    let B_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (B j).map ι
    let L_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] :=
      hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) (ι (b₁ : R)) k)
    have hf_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (f_cp j) = 0 := by
      rw [MvPowerSeries.constantCoeff_map, hf0 j, map_zero]
    have hg_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (g_cp j) = 0 := by
      rw [MvPowerSeries.constantCoeff_map, hg0 j, map_zero]
    have hA_cp_eq (j : ZMod c) : A_cp j = (f_cp j).subst g_cp :=
      MvPowerSeries.map_subst hg_subst (f j)
    have hA_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (A_cp j) = 0 := by
      rw [hA_cp_eq j]; exact constantCoeff_subst_zero_of_zero (hf_cp0 j) hg_cp0
    have hB_cp_eq (j : ZMod c) : B_cp j = (ι (b₁ : R)) • (f_cp (j - 1)) ^ (p ^ g) := by
      dsimp only [B_cp, B]
      rw [map_mul, MvPowerSeries.map_C, map_pow, MvPowerSeries.smul_eq_C_mul]
    have hB_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (B_cp j) = 0 := by
      rw [hB_cp_eq j, MvPowerSeries.constantCoeff_smul, map_pow, hf_cp0,
        zero_pow (pow_ne_zero g hp.out.ne_zero), smul_zero]
    let r_R (i : ZMod c) (α : ZMod c →₀ ℕ) : R :=
      (∑ k ∈ Finset.range (α.degree + 1), constGapUnit (p ^ g) (b₁ : R) k * MvPowerSeries.coeff α (Q (i - (k : ZMod c)) k)) -
        MvPowerSeries.coeff α (f i)
    have hr_spec (i : ZMod c) (α : ZMod c →₀ ℕ) :
        MvPowerSeries.coeff α ((L_H i).subst A_cp) - (p : ℂ_[p]) * MvPowerSeries.coeff α ((L_H i).subst f_cp) =
          (p : ℂ_[p]) * ι (r_R i α) := by
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      have h_feq := subst_hondaLog_const_eq hg (ι (b₁ : R)) f_cp hf_cp0 i
      have h_feq_B : (L_H (i - 1)).subst (fun j ↦ ι (b₁ : R) • f_cp j ^ (p ^ g)) = (L_H i).subst B_cp := by
        ext β
        rw [coeff_subst_hondaLog_const hg _ _ (fun j ↦ by
              rw [MvPowerSeries.constantCoeff_smul, map_pow, hf_cp0 j,
                zero_pow (pow_ne_zero g hp.out.ne_zero), smul_zero]),
          coeff_subst_hondaLog_const hg _ _ hB_cp0]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hB_cp_eq (i - (k : ZMod c)), show i - (k : ZMod c) - 1 = i - 1 - (k : ZMod c) by ring]
      have h_pL : (p : ℂ_[p]) • (L_H i).subst f_cp = (p : ℂ_[p]) • f_cp i + (L_H i).subst B_cp := by
        rw [h_feq, smul_add, smul_smul, mul_inv_cancel₀ hp_ne, one_smul, h_feq_B]
      have h_pL_c := congrArg (MvPowerSeries.coeff α) h_pL
      rw [MvPowerSeries.coeff_smul, map_add, MvPowerSeries.coeff_smul] at h_pL_c
      rw [h_pL_c, coeff_subst_hondaLog_const hg _ _ hA_cp0, coeff_subst_hondaLog_const hg _ _ hB_cp0]
      have hdiff_sum :
          (∑ k ∈ Finset.range (α.degree + 1),
              constGapUnit (p ^ g) (ι (b₁ : R)) k / (p : ℂ_[p]) ^ k *
                MvPowerSeries.coeff α (A_cp (i - (k : ZMod c)) ^ (p ^ g) ^ k)) -
            (∑ k ∈ Finset.range (α.degree + 1),
              constGapUnit (p ^ g) (ι (b₁ : R)) k / (p : ℂ_[p]) ^ k *
                MvPowerSeries.coeff α (B_cp (i - (k : ZMod c)) ^ (p ^ g) ^ k)) =
          (p : ℂ_[p]) * ∑ k ∈ Finset.range (α.degree + 1),
            ι (constGapUnit (p ^ g) (b₁ : R) k * MvPowerSeries.coeff α (Q (i - (k : ZMod c)) k)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hQk := congrArg (fun S : MvPowerSeries (ZMod c) R ↦ MvPowerSeries.coeff α (S.map ι))
          (hQ (i - (k : ZMod c)) k)
        simp only [map_sub, map_pow, map_mul, map_natCast] at hQk
        rw [show (p : MvPowerSeries (ZMod c) ℂ_[p]) ^ (k + 1) = MvPowerSeries.C ((p : ℂ_[p]) ^ (k + 1)) by simp,
          MvPowerSeries.coeff_C_mul] at hQk
        change MvPowerSeries.coeff α (A_cp (i - (k : ZMod c)) ^ (p ^ g) ^ k) -
          MvPowerSeries.coeff α (B_cp (i - (k : ZMod c)) ^ (p ^ g) ^ k) =
          (p : ℂ_[p]) ^ (k + 1) * ι (MvPowerSeries.coeff α (Q (i - (k : ZMod c)) k)) at hQk
        rw [← mul_sub, hQk, map_mul, map_constGapUnit, pow_succ]
        have hpk : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero k hp_ne
        field_simp [hpk]
      simp only [r_R, map_sub, map_sum, mul_sub]
      rw [← hdiff_sum, MvPowerSeries.coeff_map]
      ring
    -- Properties of `r_R`: support mod `p^g - 1` and `σ`-equivariance!
    have hr_supp (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : ¬α.degree ≡ 1 [MOD p ^ g - 1]) :
        r_R i α = 0 := by
      apply hι_inj
      rw [map_zero]
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      apply mul_left_cancel₀ hp_ne
      rw [mul_zero, ← hr_spec i α]
      have hf_cp_supp : ∀ j (β : ZMod c →₀ ℕ), MvPowerSeries.coeff β (f_cp j) ≠ 0 → β.degree ≡ 1 [MOD p ^ g - 1] :=
        fun j β hβ ↦ hf_supp j β fun h0 ↦ hβ (by rw [MvPowerSeries.coeff_map, h0, map_zero])
      have hg_cp_supp : ∀ j (β : ZMod c →₀ ℕ), MvPowerSeries.coeff β (g_cp j) ≠ 0 → β.degree ≡ 1 [MOD p ^ g - 1] :=
        fun j β hβ ↦ hg_supp j β fun h0 ↦ hβ (by rw [MvPowerSeries.coeff_map, h0, map_zero])
      have hA_cp_supp : ∀ j (β : ZMod c →₀ ℕ), MvPowerSeries.coeff β (A_cp j) ≠ 0 → β.degree ≡ 1 [MOD p ^ g - 1] :=
        fun j β hβ ↦ supp_modEq_subst hg_cp0 (hf_cp_supp j) hg_cp_supp β (hA_cp_eq j ▸ hβ)
      have hpow_mod (k : ℕ) : (p ^ g) ^ k ≡ 1 [MOD p ^ g - 1] := by
        have h1 : p ^ g ≡ 1 [MOD p ^ g - 1] := by
          rw [Nat.modEq_iff_dvd, Nat.cast_sub hq_gt1.le, Nat.cast_one]
          exact ⟨-1, by ring⟩
        simpa [one_pow] using h1.pow k
      have hL_zero : ∀ W : ZMod c → MvPowerSeries (ZMod c) ℂ_[p],
          (∀ j, MvPowerSeries.constantCoeff (W j) = 0) →
          (∀ j (β : ZMod c →₀ ℕ), MvPowerSeries.coeff β (W j) ≠ 0 → β.degree ≡ 1 [MOD p ^ g - 1]) →
          MvPowerSeries.coeff α ((L_H i).subst W) = 0 := fun W hW0 hWs ↦ by
        rw [coeff_subst_hondaLog_const hg _ _ hW0]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have h0 : MvPowerSeries.coeff α (W (i - (k : ZMod c)) ^ (p ^ g) ^ k) = 0 := by
          by_contra hne
          exact hα ((supp_modEq_pow (hWs _) ((p ^ g) ^ k) α hne).trans (hpow_mod k))
        rw [h0, mul_zero]
      rw [hL_zero A_cp hA_cp0 hA_cp_supp, hL_zero f_cp hf_cp0 hf_cp_supp, mul_zero, sub_zero]
    have hQ_σ (j : ZMod c) (k : ℕ) :
        (Q j k).map σ = (Q (j + 1) k).rename (Equiv.subRight (1 : ZMod c)) := by
      have hA_σ (m : ZMod c) : (A m).map σ = (A (m + 1)).rename (Equiv.subRight (1 : ZMod c)) := by
        dsimp only [A]
        rw [MvPowerSeries.map_subst hg_subst, hf_σ m,
          show (fun s ↦ (g_E s).map σ) = fun s ↦ (g_E (s + 1)).rename (Equiv.subRight (1 : ZMod c)) from
            funext hg_σ]
        rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (.X_comp _)
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
              rw [MvPowerSeries.constantCoeff_rename, hg0]),
          MvPowerSeries.subst_comp_subst_apply hg_subst (.X_comp _)]
        congr 1; funext s
        rw [Function.comp_apply,
          MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero fun t ↦ by
            rw [MvPowerSeries.constantCoeff_rename, hg0]),
          Equiv.subRight_apply, sub_add_cancel, MvPowerSeries.rename_eq_subst]
      have hB_σ (m : ZMod c) : (B m).map σ = (B (m + 1)).rename (Equiv.subRight (1 : ZMod c)) := by
        dsimp only [B]
        rw [map_mul, MvPowerSeries.map_C, hσ_b₁, map_pow, hf_σ (m - 1), sub_add_cancel,
          map_mul, MvPowerSeries.rename_C, map_pow, add_sub_cancel_right]
      have h1 := congrArg (MvPowerSeries.map σ) (hQ j k)
      have h2 := congrArg (MvPowerSeries.rename (Equiv.subRight (1 : ZMod c))) (hQ (j + 1) k)
      simp only [map_sub, map_pow, map_mul, map_natCast, hA_σ j, hB_σ j] at h1 h2
      have heq := h1.symm.trans h2
      apply MvPowerSeries.ext; intro α
      have hα := congrArg (MvPowerSeries.coeff α) heq
      rw [show (p : MvPowerSeries (ZMod c) R) ^ (k + 1) = MvPowerSeries.C ((p : R) ^ (k + 1)) by simp,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul] at hα
      have hpk_inj : ∀ x y : R, (p : R) ^ (k + 1) * x = (p : R) ^ (k + 1) * y → x = y := fun x y h ↦ by
        apply hι_inj
        have h' := congrArg ι h
        simp only [map_mul, map_pow, map_natCast] at h'
        exact mul_left_cancel₀ (pow_ne_zero (k + 1) (Nat.cast_ne_zero.2 hp.out.ne_zero)) h'
      exact hpk_inj _ _ hα
    have hr_σ (i : ZMod c) (α : ZMod c →₀ ℕ) :
        σ (r_R i α) = r_R (i + 1) (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm) := by
      have hdeg_map : (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm).degree = α.degree :=
        degree_mapDomain_equiv (Equiv.subRight (1 : ZMod c)).symm α
      have hren_c : ∀ (F : MvPowerSeries (ZMod c) R),
          MvPowerSeries.coeff α (F.rename (Equiv.subRight (1 : ZMod c))) =
            MvPowerSeries.coeff (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm) F := fun F ↦
        coeff_rename_equiv (Equiv.subRight (1 : ZMod c)) F α
      dsimp only [r_R]
      rw [map_sub, map_sum, hdeg_map, ← MvPowerSeries.coeff_map, hf_σ i, hren_c]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_constGapUnit, hσ_b₁, ← MvPowerSeries.coeff_map, hQ_σ, hren_c,
        show i - (k : ZMod c) + 1 = i + 1 - (k : ZMod c) by ring]
    -- Step 3: Build `f' i = f i + δ i` where `δ i α = (1 - p^n)⁻¹ * r_R i α` on `α.degree = n + 1`.
    let u_n : Rˣ := (hR_unit n hn).unit
    have hu_n_val : (u_n : R) = 1 - (p : R) ^ n := IsUnit.unit_spec (hR_unit n hn)
    have hσ_u_inv : σ ((u_n⁻¹ : Rˣ) : R) = ((u_n⁻¹ : Rˣ) : R) := by
      have h1 : σ (u_n : R) = (u_n : R) := by rw [hu_n_val, map_sub, map_one, map_pow, map_natCast]
      have h2 := congrArg σ (Units.mul_inv u_n)
      rw [map_mul, map_one, h1] at h2
      have h3 := congrArg (((u_n⁻¹ : Rˣ) : R) * ·) h2
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using h3
    let δ (i : ZMod c) : MvPowerSeries (ZMod c) R :=
      fun α ↦ if α.degree = n + 1 then ((u_n⁻¹ : Rˣ) : R) * r_R i α else 0
    let f' (i : ZMod c) : MvPowerSeries (ZMod c) R := f i + δ i
    have hδ_lt (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : α.degree ≤ n) : MvPowerSeries.coeff α (δ i) = 0 := by
      change (if α.degree = n + 1 then _ else 0) = 0
      rw [ite_eq_right (by omega)]
    have hδ_eq (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : α.degree = n + 1) :
        MvPowerSeries.coeff α (δ i) = ((u_n⁻¹ : Rˣ) : R) * r_R i α := by
      change (if α.degree = n + 1 then _ else 0) = _
      rw [ite_eq_left hα]
    have hδ_gt (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : n + 1 < α.degree) : MvPowerSeries.coeff α (δ i) = 0 := by
      change (if α.degree = n + 1 then _ else 0) = 0
      rw [ite_eq_right (by omega)]
    refine ⟨⟨f', ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i α hα ↦ by simp only [f', map_add, hδ_lt i α hα, add_zero]; rfl⟩
    · intro i α hα; rw [map_add, hf_deg i α (by omega), hδ_gt i α hα, add_zero]
    · intro i; rw [map_add, hf0 i, show MvPowerSeries.constantCoeff (δ i) = 0 from hδ_lt i 0 (by simp), add_zero]
    · intro i τ _; rw [map_add, hf_lin i τ hn, hδ_lt i _ (by simp; omega), add_zero]
    · intro i α hα
      rw [map_add] at hα
      by_cases h1 : MvPowerSeries.coeff α (f i) ≠ 0
      · exact hf_supp i α h1
      · push Not at h1
        rw [h1, zero_add] at hα
        by_contra hnot
        by_cases hdeg : α.degree = n + 1
        · rw [hδ_eq i α hdeg, hr_supp i α hnot, mul_zero] at hα; exact hα rfl
        · exact hα (by change (if α.degree = n + 1 then _ else 0) = 0; rw [ite_eq_right hdeg])
    · intro i
      dsimp only [f']
      rw [map_add, map_add, hf_σ i]
      congr 1
      apply MvPowerSeries.ext; intro α
      have hdeg_map : (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm).degree = α.degree :=
        degree_mapDomain_equiv (Equiv.subRight (1 : ZMod c)).symm α
      have hren_c : MvPowerSeries.coeff α ((δ (i + 1)).rename (Equiv.subRight (1 : ZMod c))) =
          MvPowerSeries.coeff (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (δ (i + 1)) :=
        coeff_rename_equiv (Equiv.subRight (1 : ZMod c)) (δ (i + 1)) α
      rw [MvPowerSeries.coeff_map, hren_c]
      by_cases hdeg : α.degree = n + 1
      · rw [hδ_eq i α hdeg, hδ_eq (i + 1) _ (by rwa [hdeg_map]), map_mul, hσ_u_inv, hr_σ i α]
      · rw [show MvPowerSeries.coeff α (δ i) = 0 by change (if α.degree = n + 1 then _ else 0) = 0; rw [ite_eq_right hdeg],
          show MvPowerSeries.coeff (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm) (δ (i + 1)) = 0 by
            change (if (α.mapDomain (Equiv.subRight (1 : ZMod c)).symm).degree = n + 1 then _ else 0) = 0
            rw [hdeg_map, ite_eq_right hdeg],
          map_zero]
    · intro i α hα
      dsimp only
      let f'_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (f' j).map ι
      let A'_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (f'_cp j).subst g_cp
      have hf'_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (f'_cp j) = 0 := by
        rw [MvPowerSeries.constantCoeff_map, map_add, hf0 j,
          show MvPowerSeries.constantCoeff (δ j) = 0 from hδ_lt j 0 (by simp), add_zero, map_zero]
      have hA'_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (A'_cp j) = 0 :=
        constantCoeff_subst_zero_of_zero (hf'_cp0 j) hg_cp0
      have hf'_eq_f (j : ZMod c) (β : ZMod c →₀ ℕ) (hβ : β.degree ≤ n) :
          MvPowerSeries.coeff β (f'_cp j) = MvPowerSeries.coeff β (f_cp j) := by
        simp [f'_cp, f_cp, f', hδ_lt j β hβ]
      have hA'_eq_A (j : ZMod c) (β : ZMod c →₀ ℕ) (hβ : β.degree ≤ n) :
          MvPowerSeries.coeff β (A'_cp j) = MvPowerSeries.coeff β (A_cp j) := by
        rw [hA_cp_eq j]
        exact coeff_subst_eq_of_coeff_eq_le hg_cp0 (hf'_eq_f j) hβ
      have hL_diff (W₁ W₂ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p])
          (hW₁0 : ∀ j, MvPowerSeries.constantCoeff (W₁ j) = 0)
          (hW₂0 : ∀ j, MvPowerSeries.constantCoeff (W₂ j) = 0)
          (hW_eq : ∀ j (β : ZMod c →₀ ℕ), β.degree ≤ n → MvPowerSeries.coeff β (W₁ j) = MvPowerSeries.coeff β (W₂ j)) :
          MvPowerSeries.coeff α ((L_H i).subst W₁) - MvPowerSeries.coeff α ((L_H i).subst W₂) =
            MvPowerSeries.coeff α (W₁ i) - MvPowerSeries.coeff α (W₂ i) := by
        rw [coeff_subst_hondaLog_const hg _ _ hW₁0, coeff_subst_hondaLog_const hg _ _ hW₂0,
          Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, sub_zero, pow_zero, pow_one, constGapUnit_zero, div_one, one_mul]
        have htail :
            ∑ k ∈ Finset.range α.degree,
                constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
                  MvPowerSeries.coeff α (W₁ (i - ((k + 1 : ℕ) : ZMod c)) ^ (p ^ g) ^ (k + 1)) =
            ∑ k ∈ Finset.range α.degree,
                constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
                  MvPowerSeries.coeff α (W₂ (i - ((k + 1 : ℕ) : ZMod c)) ^ (p ^ g) ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          have hge2 : 2 ≤ (p ^ g) ^ (k + 1) := by
            have hq2 : 2 ≤ p ^ g := hq_gt1
            calc 2 ≤ p ^ g := hq2
              _ = (p ^ g) ^ 1 := (pow_one _).symm
              _ ≤ (p ^ g) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact coeff_pow_eq_of_coeff_eq_le (hW₁0 _) (hW₂0 _) (hW_eq _) hge2 hα
        rw [htail]; ring
      have hdiff_A := hL_diff A'_cp A_cp hA'_cp0 hA_cp0 hA'_eq_A
      have hdiff_f := hL_diff f'_cp f_cp hf'_cp0 hf_cp0 hf'_eq_f
      by_cases hle : α.degree ≤ n
      · have h1 : MvPowerSeries.coeff α (A'_cp i) = MvPowerSeries.coeff α (A_cp i) := hA'_eq_A i α hle
        have h2 : MvPowerSeries.coeff α (f'_cp i) = MvPowerSeries.coeff α (f_cp i) := hf'_eq_f i α hle
        have h3 : MvPowerSeries.coeff α ((L_H i).subst A_cp) =
            (p : ℂ_[p]) * MvPowerSeries.coeff α ((L_H i).subst f_cp) := by
          have h3' := hf_eq i α hle
          dsimp only at h3'
          rwa [show (fun j ↦ (f_cp j).subst g_cp) = A_cp from funext fun j ↦ (hA_cp_eq j).symm] at h3'
        linear_combination hdiff_A - (p : ℂ_[p]) * hdiff_f + h3 + (h1 - (p : ℂ_[p]) * h2)
      · have hdeg_eq : α.degree = n + 1 := by omega
        have hδ_cp_eq : f'_cp i = f_cp i + (δ i).map ι := by simp [f'_cp, f_cp, f']
        have hA'_sub : A'_cp i = A_cp i + ((δ i).map ι).subst g_cp := by
          dsimp only [A'_cp]
          rw [hδ_cp_eq, ← MvPowerSeries.substAlgHom_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_cp0),
            map_add, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, hA_cp_eq i]
        have hδ_subst_coeff : MvPowerSeries.coeff α (((δ i).map ι).subst g_cp) =
            (p : ℂ_[p]) ^ (n + 1) * MvPowerSeries.coeff α ((δ i).map ι) := by
          refine coeff_subst_homog_lin_eq hg_cp0 (fun j τ ↦ ?_) (fun β hβ ↦ ?_) hdeg_eq
          · rw [MvPowerSeries.coeff_map, hg_lin j τ]; split_ifs <;> simp
          · rw [MvPowerSeries.coeff_map, hδ_lt i β (by omega), map_zero]
        have hA'_diff : MvPowerSeries.coeff α (A'_cp i) - MvPowerSeries.coeff α (A_cp i) =
            (p : ℂ_[p]) ^ (n + 1) * ι (((u_n⁻¹ : Rˣ) : R) * r_R i α) := by
          rw [hA'_sub, map_add, add_sub_cancel_left, hδ_subst_coeff, MvPowerSeries.coeff_map,
            hδ_eq i α hdeg_eq]
        have hf'_diff : MvPowerSeries.coeff α (f'_cp i) - MvPowerSeries.coeff α (f_cp i) =
            ι (((u_n⁻¹ : Rˣ) : R) * r_R i α) := by
          rw [hδ_cp_eq, map_add, add_sub_cancel_left, MvPowerSeries.coeff_map, hδ_eq i α hdeg_eq]
        have hu_cancel : ((p : ℂ_[p]) ^ (n + 1) - (p : ℂ_[p])) * ι (((u_n⁻¹ : Rˣ) : R) * r_R i α) =
            -((p : ℂ_[p]) * ι (r_R i α)) := by
          have h1 : ι ((u_n : R) * ((u_n⁻¹ : Rˣ) : R)) = 1 := by rw [Units.mul_inv, map_one]
          rw [map_mul, hu_n_val, map_sub, map_one, map_pow, map_natCast] at h1
          rw [map_mul, pow_succ]
          linear_combination -(p : ℂ_[p]) * ι (r_R i α) * h1
        have hr := hr_spec i α
        linear_combination hdiff_A - (p : ℂ_[p]) * hdiff_f + hA'_diff - (p : ℂ_[p]) * hf'_diff + hr + hu_cancel
  -- Base case `n = 1`: `H₁ i = X i`.
  have h_base : P_step 1 := by
    refine ⟨fun i ↦ MvPowerSeries.X i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i α hα
      rw [MvPowerSeries.coeff_X, ite_eq_right]
      rintro rfl; simp at hα
    · intro i; exact MvPowerSeries.constantCoeff_X i
    · intro i τ _; rw [MvPowerSeries.coeff_X]; simp only [Finsupp.single_left_inj one_ne_zero, eq_comm]
    · intro i α hα
      rw [MvPowerSeries.coeff_X] at hα
      by_cases heq : α = Finsupp.single i 1
      · subst heq; rw [Finsupp.degree_single]
      · exact absurd (ite_eq_right heq) hα
    · intro i
      rw [MvPowerSeries.map_X, MvPowerSeries.rename_X, Equiv.subRight_apply, add_sub_cancel_right]
    · intro i α hα
      dsimp only
      let g_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (g_E j).map ι
      have hg_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (g_cp j) = 0 := by
        rw [MvPowerSeries.constantCoeff_map, hg0 j, map_zero]
      have hX_map : (fun j : ZMod c ↦ ((MvPowerSeries.X j : MvPowerSeries (ZMod c) R).map ι)) =
          MvPowerSeries.X := funext fun j ↦ MvPowerSeries.map_X ι j
      have hX_sub : (fun j : ZMod c ↦ (((MvPowerSeries.X j : MvPowerSeries (ZMod c) R).map ι).subst g_cp)) =
          g_cp := funext fun j ↦ by
        rw [MvPowerSeries.map_X, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_cp0)]
      rw [hX_sub, hX_map]
      rw [coeff_subst_hondaLog_const hg _ _ hg_cp0,
        coeff_subst_hondaLog_const hg _ _ (fun j ↦ MvPowerSeries.constantCoeff_X j),
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, pow_zero, pow_one, constGapUnit_zero, div_one, one_mul]
      have htail0 : ∀ W : ZMod c → MvPowerSeries (ZMod c) ℂ_[p],
          (∀ j, MvPowerSeries.constantCoeff (W j) = 0) →
          ∑ k ∈ Finset.range α.degree,
            constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
              MvPowerSeries.coeff α (W (i - ((k + 1 : ℕ) : ZMod c)) ^ (p ^ g) ^ (k + 1)) = 0 := by
        intro W hW0
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hlt : α.degree < (p ^ g) ^ (k + 1) := by
          have : 2 ≤ (p ^ g) ^ (k + 1) := hq_gt1.trans_le (by
            simpa using Nat.pow_le_pow_right (by omega : 0 < p ^ g) (by omega : 1 ≤ k + 1))
          omega
        rw [coeff_pow_eq_zero_of_deg_lt (hW0 _) hlt, mul_zero]
      rw [htail0 g_cp hg_cp0, htail0 MvPowerSeries.X (fun j ↦ MvPowerSeries.constantCoeff_X j),
        zero_add, zero_add]
      by_cases hα0 : α = 0
      · subst hα0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hg_cp0 i,
          MvPowerSeries.constantCoeff_X, mul_zero]
      · have hdeg1 : α.degree = 1 := by
          have hpos : 0 < α.degree := Nat.pos_of_ne_zero fun h0 ↦
            hα0 ((Finsupp.degree_eq_zero_iff α).1 h0)
          omega
        obtain ⟨τ, rfl⟩ := (Finsupp.sum_eq_one_iff α).mp (show α.sum (fun _ n ↦ n) = 1 from hdeg1)
        rw [MvPowerSeries.coeff_map, hg_lin i τ, MvPowerSeries.coeff_X]
        simp only [Finsupp.single_left_inj one_ne_zero]
        by_cases hτi : τ = i
        · subst hτi; simp
        · simp [hτi]
  -- Iterate `h_step` via `Nat.rec` to obtain the compatible chain `H_seq : ∀ n, P_step (n + 1)`.
  let H_seq : ∀ n : ℕ, P_step (n + 1) :=
    Nat.rec h_base fun n Hn ↦ (h_step (n + 1) (by omega) Hn).choose
  have hH_succ (n : ℕ) (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : α.degree ≤ n + 1) :
      MvPowerSeries.coeff α ((H_seq (n + 1)).1 i) = MvPowerSeries.coeff α ((H_seq n).1 i) :=
    (h_step (n + 1) (by omega) (H_seq n)).choose_spec i α hα
  have hH_le {n m : ℕ} (hnm : n ≤ m) (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : α.degree ≤ n + 1) :
      MvPowerSeries.coeff α ((H_seq m).1 i) = MvPowerSeries.coeff α ((H_seq n).1 i) := by
    induction hnm with
    | refl => rfl
    | @step m' hnm' ih =>
      rw [hH_succ m' i α (hα.trans (Nat.add_le_add_right hnm' 1)), ih]
  let h : ZMod c → MvPowerSeries (ZMod c) R := fun i α ↦ MvPowerSeries.coeff α ((H_seq α.degree).1 i)
  have hh_eq (n : ℕ) (i : ZMod c) (α : ZMod c →₀ ℕ) (hα : α.degree ≤ n + 1) :
      MvPowerSeries.coeff α (h i) = MvPowerSeries.coeff α ((H_seq n).1 i) := by
    change MvPowerSeries.coeff α ((H_seq α.degree).1 i) = MvPowerSeries.coeff α ((H_seq n).1 i)
    by_cases hle : α.degree ≤ n
    · exact (hH_le hle i α (by omega)).symm
    · have heq : α.degree = n + 1 := by omega
      rw [heq, hH_succ n i α (by omega)]
  have hh0 (i : ZMod c) : MvPowerSeries.constantCoeff (h i) = 0 := by
    change MvPowerSeries.coeff 0 (h i) = 0
    rw [hh_eq 0 i 0 (by simp)]
    exact (H_seq 0).2.2.1 i
  have hh_lin (i τ : ZMod c) : MvPowerSeries.coeff (Finsupp.single τ 1) (h i) = if τ = i then 1 else 0 := by
    rw [hh_eq 0 i _ (by simp)]
    exact (H_seq 0).2.2.2.1 i τ le_rfl
  refine ⟨h, hh0, hh_lin, ?_⟩
  dsimp only
  intro i
  ext α
  rw [MvPowerSeries.coeff_smul]
  let n := α.degree
  let Hn_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ ((H_seq n).1 j).map ι
  let h_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (h j).map ι
  let g_cp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (g_E j).map ι
  let L_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] :=
    hondaLog (fun _ : ZMod c ↦ g) (fun _ k ↦ constGapUnit (p ^ g) (ι (b₁ : R)) k)
  have hg_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (g_cp j) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hg0 j, map_zero]
  have hh_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (h_cp j) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hh0 j, map_zero]
  have hHn_cp0 (j : ZMod c) : MvPowerSeries.constantCoeff (Hn_cp j) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, (H_seq n).2.2.1 j, map_zero]
  have hagree (j : ZMod c) (β : ZMod c →₀ ℕ) (hβ : β.degree ≤ n + 1) :
      MvPowerSeries.coeff β (h_cp j) = MvPowerSeries.coeff β (Hn_cp j) := by
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, hh_eq n j β hβ]
  have hagree_sub (j : ZMod c) (β : ZMod c →₀ ℕ) (hβ : β.degree ≤ n + 1) :
      MvPowerSeries.coeff β ((h_cp j).subst g_cp) = MvPowerSeries.coeff β ((Hn_cp j).subst g_cp) :=
    coeff_subst_eq_of_coeff_eq_le hg_cp0 (hagree j) hβ
  have hL_agree : ∀ (W₁ W₂ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]),
      (∀ j, MvPowerSeries.constantCoeff (W₁ j) = 0) →
      (∀ j, MvPowerSeries.constantCoeff (W₂ j) = 0) →
      (∀ j (β : ZMod c →₀ ℕ), β.degree ≤ n + 1 → MvPowerSeries.coeff β (W₁ j) = MvPowerSeries.coeff β (W₂ j)) →
      MvPowerSeries.coeff α ((L_H i).subst W₁) = MvPowerSeries.coeff α ((L_H i).subst W₂) := by
    intro W₁ W₂ hW₁0 hW₂0 hW
    rw [coeff_subst_hondaLog_const hg _ _ hW₁0, coeff_subst_hondaLog_const hg _ _ hW₂0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rcases k with _ | k
    · simpa using hW _ α (by omega)
    · have hge2 : 2 ≤ (p ^ g) ^ (k + 1) := hq_gt1.trans_le (by
        simpa using Nat.pow_le_pow_right (by omega : 0 < p ^ g) (by omega : 1 ≤ k + 1))
      exact coeff_pow_eq_of_coeff_eq_le (hW₁0 _) (hW₂0 _) (fun β hβ ↦ hW _ β (by omega)) hge2 (by omega)
  rw [hL_agree (fun j ↦ (h_cp j).subst g_cp) (fun j ↦ (Hn_cp j).subst g_cp)
      (fun j ↦ constantCoeff_subst_zero_of_zero (hh_cp0 j) hg_cp0)
      (fun j ↦ constantCoeff_subst_zero_of_zero (hHn_cp0 j) hg_cp0) hagree_sub,
    hL_agree h_cp Hn_cp hh_cp0 hHn_cp0 hagree]
  exact (H_seq n).2.2.2.2.2.2 i α (by omega)

/-- **Corollary of Multivariable Honda's Lemma:** if `E_g : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]`
is the formal exponential of `g_E` (`E_g(0) = 0`, linear part `X_i`, `g_E(E_g(Z)) = E_g(p Z)`),
then the integral comparison `h` of `exists_integral_honda_comparison` satisfies
`(h i).map ι ∘ E_g = hondaExp (fun _ ↦ g) (fun _ k ↦ constGapUnit (p^g) (ι b₁) k) a_sc i`! -/
theorem hondaExp_eq_subst_of_frobEndo {c p g : ℕ} [hp : Fact p.Prime] [NeZero c] (hg : 1 ≤ g)
    (R : Subring (New.valRingCp p))
    (hR_unit : ∀ m : ℕ, 1 ≤ m → IsUnit (1 - (p : R) ^ m))
    (σ : R →+* R) (hσ_frob : ∀ x : R, (p : R) ∣ σ x - x ^ (p ^ g))
    (b₁ : Rˣ) (hσ_b₁ : σ (b₁ : R) = (b₁ : R))
    (g_E : ZMod c → MvPowerSeries (ZMod c) R)
    (hg_supp : ∀ i (α : ZMod c →₀ ℕ), MvPowerSeries.coeff α (g_E i) ≠ 0 → α.degree ≡ 1 [MOD p ^ g - 1])
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g_E i) = 0)
    (hg_lin : ∀ i τ, MvPowerSeries.coeff (Finsupp.single τ 1) (g_E i) = if τ = i then (p : R) else 0)
    (hg_mod : ∀ i (α : ZMod c →₀ ℕ),
      (p : R) ∣ MvPowerSeries.coeff α (g_E i - MvPowerSeries.C (b₁ : R) * MvPowerSeries.X (i - 1) ^ (p ^ g)))
    (hg_σ : ∀ i, (g_E i).map σ = (g_E (i + 1)).rename (Equiv.subRight 1))
    {a_sc : ZMod c → ℂ_[p]} (ha0 : ∀ i, a_sc i ≠ 0)
    {E_g : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hEg0 : ∀ i, MvPowerSeries.constantCoeff (E_g i) = 0)
    (hEg_lin : ∀ i τ, MvPowerSeries.coeff (Finsupp.single τ 1) (E_g i) = if τ = i then 1 else 0)
    (hEg_p : ∀ i, ((g_E i).map ((New.valRingCp p).subtype.comp R.subtype)).subst E_g =
      (E_g i).rescale (fun _ ↦ (p : ℂ_[p]))) :
    ∃ h : ZMod c → MvPowerSeries (ZMod c) R,
      (∀ i, MvPowerSeries.constantCoeff (h i) = 0) ∧
      (∀ i τ, MvPowerSeries.coeff (Finsupp.single τ 1) (h i) = if τ = i then 1 else 0) ∧
      ∀ i : ZMod c,
        ((h i).map ((New.valRingCp p).subtype.comp R.subtype)).subst E_g =
          hondaExp (fun _ : ZMod c ↦ g)
            (fun _ k ↦ constGapUnit (p ^ g) (((New.valRingCp p).subtype.comp R.subtype) (b₁ : R)) k)
            a_sc i := by
  let ι : R →+* ℂ_[p] := (New.valRingCp p).subtype.comp R.subtype
  obtain ⟨h, hh0, hh_lin, hh_eq⟩ :=
    exists_integral_honda_comparison hg R hR_unit σ hσ_frob b₁ hσ_b₁ g_E hg_supp hg0 hg_lin hg_mod hg_σ
  let hCp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun i ↦ (h i).map ι
  let gCp : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun i ↦ (g_E i).map ι
  let c_u : ZMod c → ℕ → ℂ_[p] := fun _ k ↦ constGapUnit (p ^ g) (ι (b₁ : R)) k
  let L_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := hondaLog (fun _ : ZMod c ↦ g) c_u
  let E_H : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := hondaExp (fun _ : ZMod c ↦ g) c_u a_sc
  have hhCp0 (j : ZMod c) : MvPowerSeries.constantCoeff (hCp j) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hh0 j, map_zero]
  have hgCp0 (j : ZMod c) : MvPowerSeries.constantCoeff (gCp j) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hg0 j, map_zero]
  have hEg_s : MvPowerSeries.HasSubst E_g := MvPowerSeries.hasSubst_of_constantCoeff_zero hEg0
  have hhCp_s : MvPowerSeries.HasSubst hCp := MvPowerSeries.hasSubst_of_constantCoeff_zero hhCp0
  have hgCp_s : MvPowerSeries.HasSubst gCp := MvPowerSeries.hasSubst_of_constantCoeff_zero hgCp0
  -- Show `F₁ j := (L_H j).subst (hCp ∘ E_g)` equals `X j` by `eq_of_subst_eq_p_smul` with `g := p • X`!
  let F₁ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p] := fun j ↦ (L_H j).subst (fun s ↦ (hCp s).subst E_g)
  have hF₁_eq : F₁ = MvPowerSeries.X := by
    refine eq_of_subst_eq_p_smul (g_E := fun j ↦ (p : ℂ_[p]) • MvPowerSeries.X j) (p := p)
      (fun j ↦ by simp)
      (fun j τ ↦ by rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]; simp only [Finsupp.single_left_inj one_ne_zero]; split_ifs <;> simp)
      (fun j α hα ↦ ?_)
      (fun j ↦ ?_)
      (fun j ↦ by rw [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)])
    · -- Agreement in degrees `≤ 1`
      rw [coeff_subst_hondaLog_const hg _ _ (fun s ↦ constantCoeff_subst_zero_of_zero (hhCp0 s) hEg0),
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, pow_zero, pow_one, constGapUnit_zero, div_one, one_mul]
      have htail : ∑ k ∈ Finset.range α.degree,
          constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
            MvPowerSeries.coeff α (((hCp (j - ((k + 1 : ℕ) : ZMod c))).subst E_g) ^ (p ^ g) ^ (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hq2 : 2 ≤ (p ^ g) ^ (k + 1) := by
          have hp2 : 2 ≤ p := hp.out.two_le
          calc 2 ≤ p ^ g := hp2.trans (Nat.le_self_pow (by omega) p)
            _ ≤ (p ^ g) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
        rw [coeff_pow_eq_zero_of_deg_lt (constantCoeff_subst_zero_of_zero (hhCp0 _) hEg0) (by omega), mul_zero]
      rw [htail, zero_add]
      by_cases hα0 : α = 0
      · subst hα0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_zero_of_zero (hhCp0 j) hEg0,
          MvPowerSeries.constantCoeff_X]
      · have hdeg1 : α.degree = 1 := by
          have hpos : 0 < α.degree := Nat.pos_of_ne_zero fun h0 ↦
            hα0 ((Finsupp.degree_eq_zero_iff α).1 h0)
          omega
        obtain ⟨τ, rfl⟩ := (Finsupp.sum_eq_one_iff α).mp (show α.sum (fun _ n ↦ n) = 1 from hdeg1)
        rw [coeff_subst_homog_lin_eq (d := 1) hEg0 hEg_lin (fun β hβ ↦ by
              have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
              subst hβ0; exact hhCp0 j) (by simp),
          pow_one, one_mul, MvPowerSeries.coeff_map, hh_lin j τ, MvPowerSeries.coeff_X]
        simp only [Finsupp.single_left_inj one_ne_zero]
        by_cases hτj : τ = j
        · subst hτj; simp
        · simp [hτj]
    · -- Functional equation `(F₁ j).subst (p • X) = p • F₁ j`
      have hpX_s : MvPowerSeries.HasSubst (fun k : ZMod c ↦ (p : ℂ_[p]) • (MvPowerSeries.X k : MvPowerSeries (ZMod c) ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
      have h_resc_eq : ∀ G : MvPowerSeries (ZMod c) ℂ_[p],
          G.subst (fun k ↦ (p : ℂ_[p]) • MvPowerSeries.X k) = G.rescale (fun _ ↦ (p : ℂ_[p])) := fun G ↦ by
        rw [MvPowerSeries.rescale_eq_subst]; rfl
      dsimp only [F₁]
      rw [MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ constantCoeff_subst_zero_of_zero (hhCp0 s) hEg0) hpX_s]
      have h_inner : (fun s ↦ ((hCp s).subst E_g).subst (fun k ↦ (p : ℂ_[p]) • MvPowerSeries.X k)) =
          fun s ↦ ((hCp s).subst gCp).subst E_g := by
        funext s
        rw [MvPowerSeries.subst_comp_subst_apply hEg_s hpX_s,
          MvPowerSeries.subst_comp_subst_apply hgCp_s hEg_s]
        congr 1; funext k
        rw [h_resc_eq (E_g k), hEg_p k]
      rw [h_inner, ← MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ constantCoeff_subst_zero_of_zero (hhCp0 s) hgCp0) hEg_s,
        hh_eq j, MvPowerSeries.subst_smul hEg_s,
        MvPowerSeries.subst_comp_subst_apply hhCp_s hEg_s]
  -- Now compose `L_H(hCp ∘ E_g) = X = L_H(E_H)` with `E_H`? Better: `L_H` is injective on zero-constant-term families!
  refine ⟨h, hh0, hh_lin, fun i ↦ ?_⟩
  have hL_inj : ∀ (U V : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]),
      (∀ j, MvPowerSeries.constantCoeff (U j) = 0) →
      (∀ j, MvPowerSeries.constantCoeff (V j) = 0) →
      (∀ j, (L_H j).subst U = (L_H j).subst V) → U = V := by
    intro U V hU0 hV0 hUV
    have hdeg : ∀ d : ℕ, ∀ (j : ZMod c) (α : ZMod c →₀ ℕ), α.degree ≤ d →
        MvPowerSeries.coeff α (U j) = MvPowerSeries.coeff α (V j) := by
      intro d
      induction d with
      | zero =>
        intro j α hα
        have h0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (by omega)
        subst h0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hU0, hV0]
      | succ d ih =>
        intro j α hα
        have h_eq := congrArg (MvPowerSeries.coeff α) (hUV j)
        rw [coeff_subst_hondaLog_const hg _ _ hU0, coeff_subst_hondaLog_const hg _ _ hV0,
          Finset.sum_range_succ', Finset.sum_range_succ'] at h_eq
        simp only [Nat.cast_zero, sub_zero, pow_zero, pow_one, constGapUnit_zero, div_one, one_mul] at h_eq
        have htail :
            ∑ k ∈ Finset.range α.degree,
                constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
                  MvPowerSeries.coeff α (U (j - ((k + 1 : ℕ) : ZMod c)) ^ (p ^ g) ^ (k + 1)) =
            ∑ k ∈ Finset.range α.degree,
                constGapUnit (p ^ g) (ι (b₁ : R)) (k + 1) / (p : ℂ_[p]) ^ (k + 1) *
                  MvPowerSeries.coeff α (V (j - ((k + 1 : ℕ) : ZMod c)) ^ (p ^ g) ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          have hge2 : 2 ≤ (p ^ g) ^ (k + 1) := by
            have hp2 : 2 ≤ p := hp.out.two_le
            calc 2 ≤ p ^ g := hp2.trans (Nat.le_self_pow (by omega) p)
              _ ≤ (p ^ g) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
          exact coeff_pow_eq_of_coeff_eq_le (hU0 _) (hV0 _) (ih _) hge2 hα
        rw [htail] at h_eq
        exact add_left_cancel h_eq
    funext j; ext α; exact hdeg α.degree j α le_rfl
  have heq := hL_inj (fun j ↦ (hCp j).subst E_g) E_H
    (fun j ↦ constantCoeff_subst_zero_of_zero (hhCp0 j) hEg0)
    (fun j ↦ constantCoeff_hondaExp (fun _ ↦ hg) c_u a_sc j)
    (fun j ↦ by
      have h1 := congrFun hF₁_eq j
      dsimp only [F₁] at h1
      rw [h1, subst_hondaLog_hondaExp (fun _ ↦ hg) (fun _ ↦ constGapUnit_zero _ _) ha0 j])
  exact congrFun heq i

end HondaLemma

end ERH.HondaChart

/-! ## §2. General-`k` Block-2 Constructor of `ActualSmallPrimeChart` via Honda Exponential -/

namespace ERH.GeometricSuppliers

section GeneralBlock2

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **GENERAL-`k` BLOCK-2 CONSTRUCTOR OF `ActualSmallPrimeChart` FROM A 3-COPY CUBICAL UNIT
AND INTEGRAL HONDA EXPONENTIALS:**
for ANY totally real `kBase`, ANY `D : New.Data P`, ANY `TM : ERH.ThetaModel P D.towerExp`, ANY
unramified odd prime `3 ≤ p` (`hcop`, `hp_d`), and ANY `l : D.Φ → ℕ`:
given Block-1 fields `(hU0, g₁, l_c, W_c, U_c, δ₁, ...)`, a 3-copy unit
`∏ i, U₁.rescale (δ₂ i) = (A_int.map coe).subst X₁` (`δ₂ 0 = 1`, `‖δ₂ i‖ ≤ 1`, `IsUnit A_int`),
and for each Frobenius orbit `b` of `actualFrobCycles D p` a choice of `c_unit` and integral
series `H_b i ∈ (valRingCp p)[[D.Φ]]` realizing `hondaExp` on block `b` in `TM.X`,
constructs the complete `ActualSmallPrimeChart D TM p l hcop hp_d`! -/
def ActualSmallPrimeChart.of_hondaBlock2 {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    {l : D.Φ → ℕ} {hcop : p.Coprime (P.q₁ D.towerExp)} {hp_d : p ≠ P.d}
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    -- Block 1 fields
    (g₁ : MvPowerSeries D.Φ (New.valRingCp p))
    (l_c : D.Φ → ℕ → ℕ → New.valRingCp p)
    (W_c U_c : MvPowerSeries (D.Φ × Unit) (New.valRingCp p))
    (δ₁ : Fin 3 → ℂ_[p])
    (hl_c : ∀ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e' → IsUnit (l_c τ e' 0))
    (hW_c : IsUnit W_c) (hU_c : U_c.constantCoeff = 1)
    (hF₁ : (oneCopySeries (D := D) TM g₁).rescale
        (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1) =
      New.seriesToCp W_c *
        New.expSubst (actualKappa p • New.seriesToCp ((New.CouplingPattern.ofSourceExits
          (P.frobExitSet D.towerExp p) (P.partner D.towerExp p)).couplingSum l_c)))
    (hδ₁0 : δ₁ 0 = 1) (hδ₁ : ∀ i, ‖δ₁ i‖ ≤ 1)
    (h_p1 : ∏ i : Fin 3, ((oneCopySeries (D := D) TM g₁).rescale
        (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1)).rescale (fun _ ↦ δ₁ i) =
      New.seriesToCp U_c)
    -- Block 2 inputs: 3-copy cubical unit + integral Honda exponentials on each Frobenius orbit
    (δ₂ : Fin 3 → ℂ_[p]) (hδ₂0 : δ₂ 0 = 1) (hδ₂ : ∀ i, ‖δ₂ i‖ ≤ 1)
    (A_int : (MvPowerSeries D.Φ (New.valRingCp p))ˣ)
    (hA_int :
      let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
      let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)
      ∏ i : Fin 3, U₁.rescale (fun _ ↦ δ₂ i) =
        ((A_int : MvPowerSeries D.Φ (New.valRingCp p)).map
          (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁)
    (c_unit : ∀ b : Fin (actualFrobCycles D p).n, ZMod ((actualFrobCycles D p).c b + 1) → ℕ → ℂ_[p])
    (hc_unit : ∀ b i k, ‖c_unit b i k‖ = 1)
    (H_blk : ∀ b : Fin (actualFrobCycles D p).n,
      ZMod ((actualFrobCycles D p).c b + 1) → MvPowerSeries D.Φ (New.valRingCp p))
    (hH_blk :
      let decomp := actualFrobCycles D p
      let eMark := ERH.cmFieldWord_markEquiv D.E p
      let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)
      ∀ (b : Fin decomp.n) (i : ZMod (decomp.c b + 1)),
        let g_gap : ZMod (decomp.c b + 1) → ℕ :=
          fun j ↦ (ERH.cmFieldWord D.E p).predExp (decomp.equiv b j).1
        let a_sc : ZMod (decomp.c b + 1) → ℂ_[p] :=
          fun j ↦ actualVarpi D p hcop hp_d (eMark (decomp.equiv b j).1)
        ((H_blk b i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
          (ERH.HondaChart.hondaExp g_gap (c_unit b) a_sc i).subst
            (fun j ↦ MvPowerSeries.X (eMark (decomp.equiv b j).1))) :
    ActualSmallPrimeChart D TM p l hcop hp_d := by
  classical
  let W := ERH.cmFieldWord D.E p
  let eMark := ERH.cmFieldWord_markEquiv D.E p
  let decomp := actualFrobCycles D p
  let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
  let S_ex := P.frobExitSet D.towerExp p
  let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
  let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e' : ℕ, D.IsNearPair p S_ex τ e')
    (Classical.decPred _) Finset.univ
  let j_fn (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then lF (τ, ()) / p ^ (D.nearPairExponent p S_ex) τ else 0
  let η : D.Φ × Unit →₀ ℕ :=
    lF - (New.powerDegree p Φ₀ (D.nearPairExponent p S_ex) j_fn +
      New.partnerDegree (P.partner D.towerExp p) Φ₀ (D.nearPairExponent p S_ex) j_fn)
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)
  have hX₁_subst : MvPowerSeries.HasSubst X₁ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by simp [X₁, TM.hX₀]
  let g_gap (b : Fin decomp.n) : ZMod (decomp.c b + 1) → ℕ :=
    fun i ↦ W.predExp (decomp.equiv b i).1
  let a_sc (b : Fin decomp.n) : ZMod (decomp.c b + 1) → ℂ_[p] :=
    fun i ↦ actualVarpi D p hcop hp_d (eMark (decomp.equiv b i).1)
  let rowOf (b : Fin decomp.n) (y : {x : D.Φ × Unit // cls x = b}) : ZMod (decomp.c b + 1) :=
    (decomp.equiv b).symm ⟨eMark.symm y.1.1, y.2⟩
  let ηb (b : Fin decomp.n) : {x : D.Φ × Unit // cls x = b} →₀ ℕ :=
    η.comapDomain Subtype.val Subtype.val_injective.injOn
  let r_exp (b : Fin decomp.n) (i : ZMod (decomp.c b + 1)) : ℕ :=
    if ηb b = 0 then 0
    else New.CyclicCarries.carryRem (fun j ↦ p ^ g_gap b j) ((ηb b).mapDomain (rowOf b)) i
  let H_all : MvPowerSeries D.Φ (New.valRingCp p) :=
    ∏ b : Fin decomp.n, ∏ i : ZMod (decomp.c b + 1), (H_blk b i) ^ r_exp b i
  let A_inv : MvPowerSeries D.Φ (New.valRingCp p) := (A_int⁻¹ : (MvPowerSeries D.Φ (New.valRingCp p))ˣ)
  let g₂ : Fin 3 → MvPowerSeries D.Φ (New.valRingCp p) :=
    fun idx ↦ if idx = 0 then A_inv * H_all else 1
  let G_blk (b : Fin decomp.n) : MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p] :=
    if ηb b = 0 then 1
    else
      ∏ i : ZMod (decomp.c b + 1),
        (a_sc b i • (New.CyclicCarries.formalInverse
          (fun j ↦ ERH.HondaChart.hondaUnit (g_gap b) (c_unit b) (a_sc b) j •
              (MvPowerSeries.X (j - 1) : MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]) ^ (p ^ g_gap b j) +
            ERH.HondaChart.hondaScaledDelta (g_gap b) (c_unit b) (a_sc b) j) i).subst
          (fun j ↦ ∑ x ∈ Finset.univ.filter (fun x : {x : D.Φ × Unit // cls x = b} ↦ rowOf b x = j),
            (a_sc b j)⁻¹ • (MvPowerSeries.X x : MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p]))) ^
        New.CyclicCarries.carryRem (fun j ↦ p ^ g_gap b j) ((ηb b).mapDomain (rowOf b)) i
  -- Check `∑_{rowOf b x = j} (a_sc b j)⁻¹ • X x` renamed into `D.Φ × Unit` equals `(a_sc b j)⁻¹ • X (eMark (decomp.equiv b j), ())`.
  have hrow_unique (b : Fin decomp.n) (j : ZMod (decomp.c b + 1)) :
      Finset.univ.filter (fun x : {x : D.Φ × Unit // cls x = b} ↦ rowOf b x = j) =
        {⟨(eMark (decomp.equiv b j).1, ()), by
          change decomp.cls (eMark.symm (eMark (decomp.equiv b j).1)) = b
          rw [Equiv.symm_apply_apply]; exact (decomp.equiv b j).2⟩} := by
    ext ⟨⟨τ, ⟨⟩⟩, hτ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, and_true, rowOf]
    constructor
    · intro h
      have h1 := congrArg (decomp.equiv b) h
      rw [Equiv.apply_symm_apply] at h1
      have h2 := congrArg (fun z : {m // decomp.cls m = b} ↦ eMark z.1) h1
      simpa using h2
    · rintro rfl
      apply (decomp.equiv b).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact Equiv.symm_apply_apply eMark _
  have hF₂ :
      ∏ i : Fin 3, (oneCopySeries (D := D) TM (g₂ i)).rescale (fun _ ↦ δ₂ i) =
        ∏ b : Fin decomp.n,
          MvPowerSeries.rename (Function.Embedding.subtype fun x : D.Φ × Unit ↦ cls x = b)
            (G_blk b) := by
    -- Expand `∏ i : Fin 3, (oneCopySeries TM (g₂ i)).rescale (fun _ ↦ δ₂ i)` via `δ₂ 0 = 1`, `g₂ 1 = g₂ 2 = 1`.
    have h_oneCopy_resc (idx : Fin 3) :
        (oneCopySeries (D := D) TM (g₂ idx)).rescale (fun _ ↦ δ₂ idx) =
          MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ()))
            (U₁.rescale (fun _ ↦ δ₂ idx) *
              (((g₂ idx).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁).rescale (fun _ ↦ δ₂ idx)) := by
      have hren : ∀ F : MvPowerSeries D.Φ ℂ_[p],
          (MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ())) F).rescale (fun _ : D.Φ × Unit ↦ δ₂ idx) =
            MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ())) (F.rescale (fun _ : D.Φ ↦ δ₂ idx)) := by
        intro F
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (.X_comp _) (.smul_X _),
          MvPowerSeries.rename_eq_subst, MvPowerSeries.rescale_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext τ
        change MvPowerSeries.subst
            ((fun _ : D.Φ × Unit ↦ δ₂ idx) • (MvPowerSeries.X : D.Φ × Unit → MvPowerSeries (D.Φ × Unit) ℂ_[p]))
            (MvPowerSeries.X (τ, ())) =
          MvPowerSeries.subst
            ((MvPowerSeries.X : D.Φ × Unit → MvPowerSeries (D.Φ × Unit) ℂ_[p]) ∘ fun τ : D.Φ ↦ (τ, ()))
            (δ₂ idx • (MvPowerSeries.X τ : MvPowerSeries D.Φ ℂ_[p]))
        rw [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
          MvPowerSeries.subst_X (.X_comp _)]
        rfl
      rw [oneCopySeries, hren, map_mul (MvPowerSeries.rescale (fun _ : D.Φ ↦ δ₂ idx))]
    simp_rw [h_oneCopy_resc, ← map_prod (MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ()))),
      Finset.prod_mul_distrib]
    have h_g_prod :
        ∏ idx : Fin 3,
          (((g₂ idx).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁).rescale (fun _ ↦ δ₂ idx) =
        ((A_inv * H_all).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ := by
      rw [Fin.prod_univ_three]
      have h0 : g₂ 0 = A_inv * H_all := by simp [g₂]
      have h1 : g₂ 1 = 1 := by simp [g₂]
      have h2 : g₂ 2 = 1 := by simp [g₂]
      have h1_sub : (1 : MvPowerSeries D.Φ ℂ_[p]).subst X₁ = 1 := by
        rw [← MvPowerSeries.substAlgHom_apply hX₁_subst, map_one]
      have hresc1 : ∀ G : MvPowerSeries D.Φ ℂ_[p], G.rescale (fun _ : D.Φ ↦ (1 : ℂ_[p])) = G := by
        intro G; ext α; rw [MvPowerSeries.coeff_rescale]; simp
      rw [h0, h1, h2, hδ₂0, map_one, h1_sub, map_one, map_one, mul_one, mul_one, hresc1]
    rw [h_g_prod, hA_int]
    change MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ()))
        ((((A_int : MvPowerSeries D.Φ (New.valRingCp p)).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁) *
          (((A_inv * H_all).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁)) = _
    rw [← MvPowerSeries.substAlgHom_apply hX₁_subst, ← MvPowerSeries.substAlgHom_apply hX₁_subst,
      ← map_mul, ← map_mul, ← mul_assoc,
      show (A_int : MvPowerSeries D.Φ (New.valRingCp p)) * A_inv = 1 from Units.mul_inv A_int,
      one_mul, MvPowerSeries.substAlgHom_apply]
    -- Expand `H_all.subst X₁` and compare with `∏ b, rename _ (G_blk b)`.
    rw [← MvPowerSeries.substAlgHom_apply hX₁_subst]
    simp only [H_all, map_prod, map_pow, MvPowerSeries.substAlgHom_apply]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hη0 : ηb b = 0
    · simp only [G_blk, r_exp, hη0, ↓reduceIte, pow_zero, Finset.prod_const_one, map_one]
    · simp only [G_blk, r_exp, hη0, ↓reduceIte, map_prod, map_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      have hH_bi : ((H_blk b i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
          (ERH.HondaChart.hondaExp (g_gap b) (c_unit b) (a_sc b) i).subst
            (fun j ↦ MvPowerSeries.X (eMark (decomp.equiv b j).1)) := hH_blk b i
      rw [hH_bi]
      -- Show `rename (τ ↦ (τ, ())) ((hondaExp i).subst (j ↦ X (eMark (decomp.equiv b j))))`
      -- equals `rename Subtype.val (...)`.
      let F_inv := New.CyclicCarries.formalInverse
        (fun j ↦ ERH.HondaChart.hondaUnit (g_gap b) (c_unit b) (a_sc b) j •
            (MvPowerSeries.X (j - 1) : MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]) ^ (p ^ g_gap b j) +
          ERH.HondaChart.hondaScaledDelta (g_gap b) (c_unit b) (a_sc b) j) i
      have h_sub1 : MvPowerSeries.HasSubst (fun j : ZMod (decomp.c b + 1) ↦
          (a_sc b j)⁻¹ • (MvPowerSeries.X j : MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
      have h_sub2 : MvPowerSeries.HasSubst (fun j : ZMod (decomp.c b + 1) ↦
          (MvPowerSeries.X (eMark (decomp.equiv b j).1) : MvPowerSeries D.Φ ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
      have h_sub3 : MvPowerSeries.HasSubst (fun j : ZMod (decomp.c b + 1) ↦
          ∑ x ∈ Finset.univ.filter (fun x : {x : D.Φ × Unit // cls x = b} ↦ rowOf b x = j),
            (a_sc b j)⁻¹ • (MvPowerSeries.X x : MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [hrow_unique b j, Finset.sum_singleton]; simp
      have h_sub4 : MvPowerSeries.HasSubst (fun j : ZMod (decomp.c b + 1) ↦
          (a_sc b j)⁻¹ • (MvPowerSeries.X (eMark (decomp.equiv b j).1, ()) :
            MvPowerSeries (D.Φ × Unit) ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
      rw [ERH.HondaChart.hondaExp, MvPowerSeries.subst_smul h_sub2,
        MvPowerSeries.subst_comp_subst_apply h_sub1 h_sub2, map_smul, map_smul]
      congr 1
      have h_lhs_ren : MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ()))
          (F_inv.subst fun s ↦ MvPowerSeries.subst
            (fun j ↦ (MvPowerSeries.X (eMark (decomp.equiv b j).1) : MvPowerSeries D.Φ ℂ_[p]))
            ((a_sc b s)⁻¹ • (MvPowerSeries.X s : MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]))) =
          F_inv.subst (fun j ↦ (a_sc b j)⁻¹ • MvPowerSeries.X (eMark (decomp.equiv b j).1, ())) := by
        have h_inner : (fun s ↦ MvPowerSeries.subst
            (fun j ↦ (MvPowerSeries.X (eMark (decomp.equiv b j).1) : MvPowerSeries D.Φ ℂ_[p]))
            ((a_sc b s)⁻¹ • (MvPowerSeries.X s : MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]))) =
            fun j ↦ (a_sc b j)⁻¹ • MvPowerSeries.X (eMark (decomp.equiv b j).1) := funext fun s ↦ by
          rw [MvPowerSeries.subst_smul h_sub2, MvPowerSeries.subst_X h_sub2]
        rw [h_inner, MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp) (.X_comp _)]
        congr 1; funext j
        rw [MvPowerSeries.subst_smul (.X_comp _), MvPowerSeries.subst_X (.X_comp _)]
        rfl
      have h_rhs_ren : MvPowerSeries.rename (Function.Embedding.subtype fun x : D.Φ × Unit ↦ cls x = b)
          (F_inv.subst fun j ↦ ∑ x ∈ Finset.univ.filter (fun x : {x : D.Φ × Unit // cls x = b} ↦ rowOf b x = j),
            (a_sc b j)⁻¹ • (MvPowerSeries.X x : MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p])) =
          F_inv.subst (fun j ↦ (a_sc b j)⁻¹ • MvPowerSeries.X (eMark (decomp.equiv b j).1, ())) := by
        rw [MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply h_sub3 (.X_comp _)]
        congr 1; funext j
        rw [hrow_unique b j, Finset.sum_singleton, MvPowerSeries.subst_smul (.X_comp _),
          MvPowerSeries.subst_X (.X_comp _)]
        rfl
      rw [h_lhs_ren, h_rhs_ren]
  refine
    { hU0 := hU0
      g₁ := g₁
      l_c := l_c
      W_c := W_c
      U_c := U_c
      δ₁ := δ₁
      hl_c := hl_c
      hW_c := hW_c
      hU_c := hU_c
      hF₁ := hF₁
      hδ₁0 := hδ₁0
      hδ₁ := hδ₁
      h_p1 := h_p1
      g₂ := g₂
      δ₂ := δ₂
      hδ₂ := hδ₂
      G_blk := G_blk
      hF₂ := hF₂
      h_blk := fun b ↦ ?_ }
  refine ⟨fun hη0 ↦ ?_, fun hηne ↦ ?_⟩
  · have hη0' : ηb b = 0 := hη0
    simp only [G_blk, hη0', ↓reduceIte, map_one, norm_one]
  · have hηne' : ηb b ≠ 0 := hηne
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
    have hrec_b : ∀ i : ZMod (decomp.c b + 1),
        ((p ^ g_gap b (i + 1) : ℕ) : ℝ) * W.radius p (decomp.equiv b i).1 =
          W.radius p (decomp.equiv b (i + 1)).1 + 1 := fun i ↦ by
      dsimp only [g_gap]
      rw [decomp.equiv_add_one b i]
      exact W.radius_recurrence (decomp.equiv b i).1
    have ha_b : ∀ i : ZMod (decomp.c b + 1), ‖a_sc b i‖ = (p : ℝ) ^ (-W.radius p (decomp.equiv b i).1) :=
      fun i ↦ by dsimp only [a_sc]; rw [norm_actualVarpi, Equiv.symm_apply_apply]
    refine ⟨ERH.HondaChart.hondaUnit (g_gap b) (c_unit b) (a_sc b),
      ERH.HondaChart.hondaScaledDelta (g_gap b) (c_unit b) (a_sc b),
      (p : ℝ) ^ (-((p : ℝ) - 1)),
      fun i ↦ ERH.HondaChart.norm_hondaUnit (fun j ↦ hc_unit b j 1) ha_b hrec_b i,
      fun i α hα ↦ ERH.HondaChart.coeff_hondaScaledDelta_eq_zero_of_deg_le_one
        (fun j ↦ W.one_le_predExp (decomp.equiv b j).1) (c_unit b) (a_sc b) i hα,
      (Real.rpow_pos_of_pos hp_pos _).le,
      Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by have : (3 : ℝ) ≤ p := mod_cast hp3; linarith),
      fun i ↦ ERH.HondaChart.hasWeightedDerivs_hondaScaledDelta hp3
        (fun j ↦ W.one_le_predExp (decomp.equiv b j).1) (hc_unit b) ha_b hrec_b i,
      by dsimp only [G_blk]; rw [ite_eq_right hηne']⟩

end GeneralBlock2

end ERH.GeometricSuppliers

end
