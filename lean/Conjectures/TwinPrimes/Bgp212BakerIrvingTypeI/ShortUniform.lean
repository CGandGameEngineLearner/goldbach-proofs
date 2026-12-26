import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.ShortGlobal
-- Adapted from Bgp212PolymathTypeIi.Transfer, Apache-2.0.
open PrimeGap186
namespace BI212S
noncomputable section
structure Box where
  M : ℝ
  N : ℝ
  u : ℕ →₀ ℂ
  v : ℕ →₀ ℂ

structure Good (c C W : ℝ) (k : ℕ) (E : ℝ) (x : ℝ) (z : Box) : Prop where
  scales : x / C ≤ z.M * z.N ∧ z.M * z.N ≤ C * x ∧
    x ^ (1/2-1/6:ℝ) ≤ z.N ∧ z.N ≤ x ^ (1/2:ℝ)
  supp : (∀ n ∈ z.u.support, c*z.M ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.M) ∧
         (∀ n ∈ z.v.support, c*z.N ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.N)
  coeff : ∀ n : ℕ,
    ‖z.u n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k ∧
    ‖z.v n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k
  smooth : ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
    Function.support ψ ⊆ Set.Icc c C ∧
    (∀ j : ℕ, j ≤ 2 → ∀ t : ℝ, ‖iteratedDeriv j ψ t‖ ≤ W * (Real.log x)^E) ∧
    ∀ n : ℕ, z.v n = ψ ((n:ℝ)/z.N)

theorem fallback (c C W : ℝ) (k : ℕ) (E : ℝ) (x : ℝ)
    (hC : 1 ≤ C) (hW : 0 ≤ W) (hx : Real.exp 1 ≤ x) :
    Good c C W k E x ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩ := by
  have hx1 := Real.exp_one_gt_two.le.trans hx
  have hx1' : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1'
  constructor
  · dsimp
    rw [← Real.rpow_add hx0, show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact ⟨div_le_self hx0.le hC, le_mul_of_one_le_left hx0.le hC,
      Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num), le_rfl⟩
  · simp
  · intro n
    simp only [Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    constructor <;> positivity
  · refine ⟨fun _ => 0,contDiff_const,by simp,?_,by simp⟩
    intro j _ t
    have : 0 ≤ W * (Real.log x)^E := by positivity
    simpa using this

open scoped Classical in
theorem uniform_large (om ε c C W : ℝ) (k : ℕ) (E : ℝ)
    (hom : 0 < om) (hε : 0 < ε) (hm : 4 * om + 1000 * ε ≤ 1 / 6)
    (hc : 0 < c) (hcC : c ≤ C) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
    ∀ x : ℝ, X ≤ x → ∀ z, Good c C W k E x z → ∀ δ : ℝ, 0 < δ →
    1/3 + 4*om + δ + 102*ε ≤ Real.log z.N / Real.log x →
    ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) → ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * om)⌋₊).filter (fun q =>
      q ∣ (∏ p ∈ I, p) ∧ b212_window (x ^ (-5 * ε) * z.N) (max 1 (x ^ δ)) q),
      ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤ K*x/(Real.log x)^A := by
  classical
  let Z (x : ℝ) (z : Box) : Box :=
    if Good c C W k E x z then z else ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩
  have hg (x : ℝ) (hx : Real.exp 1 ≤ x) (z : Box) : Good c C W k E x (Z x z) := by
    unfold Z
    split
    · assumption
    · exact fallback c C W k E x hC hW hx
  have hsw : ∀ B : ℝ, 0 < B →
      ∃ V Y : ℝ, 0 < V ∧ Real.exp 1 ≤ Y ∧
      ∀ x : ℝ, Y ≤ x → ∀ z : Box, ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
      ‖fullDiscrepancy (((Z x z).v).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
          V * ((q*r).divisors.card : ℝ)^1 * (Z x z).N / (Real.log x)^B := by
    intro B hB
    obtain ⟨V,Y,hV,hY,h⟩ := positiveCompactProfile_fixedMask_uniform_log_saving
      B (1/2-1/6) c C W E hB (by norm_num) hc hcC hW
    refine ⟨V,Y,hV,hY,?_⟩
    intro x hx z q r a hq hr ha
    have hh := hg x (hY.trans hx) z
    obtain ⟨ψ,hψ,hs,hD,hv⟩ := hh.smooth
    have hx0 := (Real.exp_pos 1).trans_le (hY.trans hx)
    have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hh.scales.2.2.1
    have heq : positiveCompactProfileSequence ψ C (Z x z).N 0 = (Z x z).v := by
      ext n
      exact (positiveCompactProfileSequence_apply c C _ hc hN ψ hs n).trans (hv n).symm
    have hraw := h x hx (Z x z).N hh.scales.2.2.1 ψ hψ hs
      (fun t => ⟨by simpa only [iteratedDeriv_zero] using hD 0 (by decide) t,
        hD 2 le_rfl t⟩) q hq r hr a ha
    simpa only [heq, pow_one] using hraw
  have hsm (x : ℝ) (hx : Real.exp 1 ≤ x) (z : Box) :
      ∃ ψ : ℝ → ℂ, ContDiff ℝ 1 ψ ∧ Function.support ψ ⊆ Set.Icc c C ∧
      (∀ t : ℝ, ‖ψ t‖ ≤ W * (Real.log x)^E ∧ ‖deriv ψ t‖ ≤ W * (Real.log x)^E) ∧
      ∀ n : ℕ, (Z x z).v n = ψ ((n : ℝ) / (Z x z).N) := by
    obtain ⟨ψ,hψ,hs,hD,hv⟩ := (hg x hx z).smooth
    exact ⟨ψ,hψ.of_le (by simp),hs,fun t => ⟨by simpa using hD 0 (by decide) t,
      by simpa only [iteratedDeriv_one] using hD 1 (by decide) t⟩,hv⟩
  obtain ⟨K,X,hK,hX,h⟩ := globalShort om ε hom hε hm
    (fun x z => (Z x z).M) (fun x z => (Z x z).N)
    (fun x z => (Z x z).u) (fun x z => (Z x z).v) c C W (Real.exp 1) k 1
    hc hC hW le_rfl (fun x hx z => (hg x hx z).scales) (fun x hx z => (hg x hx z).supp)
    (fun x hx z => (hg x hx z).coeff) E hsm hsw A hA
  refine ⟨K,X,hK,hX,?_⟩
  intro x hx z hz
  have hh := h x hx z
  rw [show Z x z = z by exact ite_eq_left hz] at hh
  exact hh

theorem uniform (om ε c C W : ℝ) (k : ℕ) (E : ℝ)
    (hom : 0 < om) (hε : 0 < ε) (hm : 4 * om + 1000 * ε ≤ 1 / 6)
    (hc : 0 < c) (hcC : c ≤ C) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x ≥ (3:ℝ), ∀ z, Good c C W k E x z → ∀ δ : ℝ, 0 < δ →
    1/3 + 4*om + δ + 102*ε ≤ Real.log z.N / Real.log x →
    ∀ D : Finset ℕ, (∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*om)⌋₊ ∧
      b212_window (x ^ (-5*ε)*z.N) (max 1 (x^δ)) q) →
    ∀ a : ℕ, (∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → a.Coprime p) →
      (∑ q ∈ D with Squarefree q, ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤
        K * x / (Real.log x)^A := by
  classical
  obtain ⟨K,X,hK,hX,h⟩ := uniform_large om ε c C W k E hom hε hm hc hcC hC hW A hA
  have hθ : 1/2+2*om < 1 := by linarith
  obtain ⟨P,J,hJ,hj⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    (1/2+2*om) (by positivity) hθ (2*k+1) 0 (↑(2*k:ℕ)) (C^3) (one_le_pow₀ hC)
  let L := J * W^2 * (Real.log X)^P * (Real.log X)^A
  refine ⟨max K L, ?_⟩
  intro x hx z hz δ hd h₁ D hD a ha
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxE : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans hx
  have hlog := Real.log_nonneg hx1
  let I := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hI (p : ℕ) (hp : p ∈ I) := (Finset.mem_filter.mp hp).2
  have haI : a.Coprime (∏ p ∈ I, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ha p (hI p hp) ((Nat.le_floor_iff hx0.le).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  have hdvd (q : ℕ) (hq : q ∈ D.filter Squarefree) : q ∣ (∏ p ∈ I, p) := by
    obtain ⟨hq1,hqs⟩ := Finset.mem_filter.mp hq
    have hq2 := (Finset.mem_Icc.mp (hD q hq1).1).2
    have hq3 : (q:ℝ) ≤ x := ((Nat.le_floor_iff (by positivity)).mp hq2).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ.le)
    have hs : q.primeFactors ⊆ I := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor
        ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hqs.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp))).trans hq3)⟩, hpp⟩
    exact (Nat.prod_primeFactors_of_squarefree hqs) ▸
      (Finset.prod_dvd_prod_of_subset q.primeFactors I (fun p => p) hs)
  by_cases hxX : X ≤ x
  · refine le_trans ?_ (le_trans (h x hxX z hz δ hd h₁ I hI a haI) ?_)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have ht := hD q (Finset.mem_filter.mp hq).1
        exact Finset.mem_filter.mpr ⟨ht.1,hdvd q hq,ht.2⟩
      · exact fun _ _ _ => norm_nonneg _
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (by positivity)
  · have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hz.scales.2.2.1
    have hM := pos_of_mul_pos_left ((div_pos hx0 (zero_lt_one.trans_le hC)).trans_le hz.scales.1) hN.le
    obtain ⟨hs,hb⟩ := finiteConvolution_support_and_divisor_bound z.u z.v x z.M z.N c C W k
      hx1 hM hN hc hC hW hz.scales.2.1 hz.supp.1 hz.supp.2
      (fun n _ => (hz.coeff n).1) (fun n _ => (hz.coeff n).2)
    have ht := hj x hxE (W^2) (sq_nonneg W) (D.filter Squarefree)
      (fun q hq => (hD q (Finset.mem_filter.mp hq).1).1)
      (fun _ => a) (fun q hq => haI.of_dvd_right (hdvd q hq)) _ hs
      (fun n _ => by simpa only [Real.rpow_natCast] using hb n)
    simp only [pow_zero,one_mul] at ht
    apply ht.trans
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos (by linarith : 1 < x)) A)).mpr
    have hxl := Real.log_le_log hx0 (le_of_not_ge hxX)
    have hlogX := hlog.trans hxl
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K L) hx0.le)
    unfold L
    rw [show J * W^2 * x * Real.log x ^ P * Real.log x ^ A =
      J * W^2 * Real.log x ^ P * Real.log x ^ A * x by ring]
    gcongr
end
end BI212S
