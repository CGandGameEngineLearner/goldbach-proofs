import Mathlib

/-! A conditional bridge from the one-form Chen weight in Bienvenu, Shao and
Teräväinen, Theorem 1.1, to two blocks of different sizes. For the identity
form and the closed interval [12t,13t], the published theorem supplies
`IdentityWeightLower`. The analytic theorem is an explicit parameter here. -/

namespace GoldbachResearch.ChenBlockInputs

open Finset
open scoped BigOperators Classical

/-- Integer formulation of the support of the published Chen weight. -/
def strongChen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2 ∧
    ∀ l : ℕ, l.Prime → l ∣ p * (p + 2) → p ≤ l ^ 10

noncomputable def identityBlock (t : ℕ) :=
  (Icc (12 * t) (13 * t)).filter strongChen

/-- One fixed shape in the identity-form specialization; the scale is arbitrary. -/
def IdentityWeightLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
    c * t ≤ ∑ p ∈ identityBlock t, (Real.log (p : ℝ)) ^ 2

/-- Unweighted local counting data, normalized with the logarithm of the scale. -/
def IdentityCountLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
    c * t ≤ ((identityBlock t).card : ℝ) * (Real.log (t : ℝ)) ^ 2

theorem countLower_of_weightLower (h : IdentityWeightLower) : IdentityCountLower := by
  obtain ⟨c, hc, t₀, hweight⟩ := h
  refine ⟨c / 4, by positivity, max 13 t₀, ?_⟩
  intro t ht
  have ht₁ : 13 ≤ t := (le_max_left ..).trans ht
  have h₁ := hweight t ((le_max_right ..).trans ht)
  have h₂ : ∑ p ∈ identityBlock t, (Real.log (p : ℝ))^2 ≤
      ((identityBlock t).card : ℝ) * (4 * (Real.log (t : ℝ))^2) := by
    calc
      _ ≤ ∑ _p ∈ identityBlock t, 4 * (Real.log (t : ℝ))^2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hb, hs⟩ := mem_filter.mp hp
        have hpt := (mem_Icc.mp hb).2
        have hpp : 0 < (p : ℝ) := by exact_mod_cast hs.1.pos
        have hp2 : (p : ℝ) ≤ (t : ℝ)^2 := by
          exact_mod_cast hpt.trans (show 13*t ≤ t^2 by nlinarith)
        have hlog := Real.log_le_log hpp hp2
        rw [Real.log_pow] at hlog
        have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg p) hlog 2
        norm_num at hsq
        nlinarith
      _ = _ := by simp
  linarith

/-- Sieve condition shared by the short and long blocks. -/
def siftedChen (Y p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2 ∧ p % 6 = 5 ∧
    ∀ l : ℕ, l.Prime → l ≤ Nat.nthRoot 4000 Y → ¬l ∣ p ∧ ¬l ∣ p + 2

theorem minFac_shift_gt {Y p : ℕ} (h : siftedChen Y p) :
    Nat.nthRoot 4000 Y < (p+2).minFac := by
  by_contra! hle
  exact (h.2.2.2 _ (Nat.minFac_prime (by omega)) hle).2 (Nat.minFac_dvd _)

theorem sifted_of_strong {Y p : ℕ} (h : strongChen p) (hY : Y ≤ 2*p)
    (hp : 3^10 < p) : siftedChen Y p := by
  have hdiv (l : ℕ) (hl : l.Prime) (hd : l ∣ p*(p+2)) : Nat.nthRoot 4000 Y < l := by
    apply (Nat.nthRoot_lt_iff (by decide)).mpr
    calc
      Y ≤ 2 * p := hY
      _ ≤ l * l^10 := Nat.mul_le_mul hl.two_le (h.2.2 l hl hd)
      _ = l^11 := by ring
      _ < l^4000 := Nat.pow_lt_pow_right hl.one_lt (by decide)
  have hthree : ¬ 3 ∣ p*(p+2) := fun hd => hp.not_ge (h.2.2 3 Nat.prime_three hd)
  have htwo : ¬ 2 ∣ p := fun hd => by
    have hh := h.2.2 2 Nat.prime_two (dvd_mul_of_dvd_left hd _)
    omega
  have h3a : ¬ 3 ∣ p := fun hd => hthree (dvd_mul_of_dvd_left hd _)
  have h3b : ¬ 3 ∣ p+2 := fun hd => hthree (dvd_mul_of_dvd_right hd _)
  have hsplit := Nat.div_add_mod p 6
  have hr : p % 6 = 5 := by
    have hm := Nat.mod_lt p (by decide : 0 < 6)
    interval_cases e : p % 6
    · exact (htwo ⟨3*(p/6), by omega⟩).elim
    · exact (h3b ⟨2*(p/6)+1, by omega⟩).elim
    · exact (htwo ⟨3*(p/6)+1, by omega⟩).elim
    · exact (h3a ⟨2*(p/6)+1, by omega⟩).elim
    · exact (htwo ⟨3*(p/6)+2, by omega⟩).elim
    · rfl
  refine ⟨h.1, h.2.1, hr, ?_⟩
  intro l hl hle
  exact ⟨fun hd => (hdiv l hl (dvd_mul_of_dvd_left hd _)).not_ge hle,
    fun hd => (hdiv l hl (dvd_mul_of_dvd_right hd _)).not_ge hle⟩

noncomputable def shortBlock (Y : ℕ) :=
  (Ioc (Y/2) Y).filter (siftedChen Y)

noncomputable def longBlock (X Y : ℕ) :=
  (Icc ((3*X+1)/2) (7*X/4)).filter (siftedChen Y)

/-- The same constant and scale threshold work in both blocks for every Y ≤ X.
Only one localized one-dimensional lower bound is assumed. -/
theorem blocks_of_countLower (h : IdentityCountLower) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ X Y : ℕ, N₀ ≤ Y → Y ≤ X →
      c * Y ≤ ((shortBlock Y).card : ℝ) * (Real.log (Y : ℝ))^2 ∧
      c * X ≤ ((longBlock X Y).card : ℝ) * (Real.log (X : ℝ))^2 := by
  obtain ⟨c, hc, t₀, hcount⟩ := h
  refine ⟨c/16, by positivity, 16 * (t₀ + 3^10 + 20), ?_⟩
  intro X Y hY hYX
  have transfer (V t : ℕ) (S : Finset ℕ) (ht₀ : t₀ ≤ t) (ht : 0 < t)
      (htV : t ≤ V) (hVt : V ≤ 16 * t) (hsub : identityBlock t ⊆ S) :
      c/16 * V ≤ (S.card : ℝ) * (Real.log (V : ℝ))^2 := by
    have hlog := Real.log_le_log (by exact_mod_cast ht : 0 < (t : ℝ))
      (by exact_mod_cast htV : (t : ℝ) ≤ V)
    have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg t) hlog 2
    calc
      c/16 * V ≤ c * t := by
        have hv : (V : ℝ) ≤ 16 * (t : ℝ) := by exact_mod_cast hVt
        nlinarith [mul_le_mul_of_nonneg_left hv hc.le]
      _ ≤ _ := hcount t ht₀
      _ ≤ _ := mul_le_mul (by exact_mod_cast card_le_card hsub) hsq (sq_nonneg _) (Nat.cast_nonneg _)
  constructor
  · apply transfer Y (Y/16+1) _ (by omega) (by omega) (by omega) (by omega)
    intro p hp
    obtain ⟨hb, hs⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hb
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, sifted_of_strong hs (by omega) (by omega)⟩
  · apply transfer X (X/8+1) _ (by omega) (by omega) (by omega) (by omega)
    intro p hp
    obtain ⟨hb, hs⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hb
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, sifted_of_strong hs (by omega) (by omega)⟩

theorem blocks_of_weightLower (h : IdentityWeightLower) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ X Y : ℕ, N₀ ≤ Y → Y ≤ X →
      c * Y ≤ ((shortBlock Y).card : ℝ) * (Real.log (Y : ℝ))^2 ∧
      c * X ≤ ((longBlock X Y).card : ℝ) * (Real.log (X : ℝ))^2 :=
  blocks_of_countLower (countLower_of_weightLower h)

/-- A single interval that works at both public convolution scales. -/
def core (N : ℕ) := Ioc (72*N/100) N

def CoreCountLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c*N ≤ (((core N).filter strongChen).card : ℝ) * (Real.log N)^2

/-- Transfers the localized count at N=Y and N=⌊15X/8⌋ to the two
sifted blocks. This wider long block leaves room for a summand of size X/8. -/
theorem blocks_of_coreCount (h : CoreCountLower) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X Y : ℕ, T ≤ Y → Y ≤ X →
      c*Y ≤ ((shortBlock Y).card : ℝ) * (Real.log Y)^2 ∧
      c*X ≤ (((Ioc (4*X/3) (15*X/8)).filter (siftedChen Y)).card : ℝ) *
        (Real.log X)^2 := by
  obtain ⟨c,hc,T,hcount⟩ := h
  refine ⟨c/4, by positivity, T+2*3^10+100, ?_⟩
  intro X Y hY hYX
  constructor
  · have hs : (core Y).filter strongChen ⊆ shortBlock Y := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,
        sifted_of_strong hp (by omega) (by omega)⟩
    have hmass := (hcount Y (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg _))
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) Y)]
  · let N := 15*X/8
    have hXN : X ≤ N := by dsimp [N]; omega
    have hs : (core N).filter strongChen ⊆ (Ioc (4*X/3) N).filter (siftedChen Y) := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      change 72*(15*X/8)/100 < p at hl
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,
        sifted_of_strong hp (by omega) (by omega)⟩
    have hN2 : N ≤ X^2 := by
      have hx : 2 ≤ X := by omega
      have hn : N ≤ 2*X := by dsimp [N]; omega
      exact hn.trans (by nlinarith)
    have hlog := Real.log_le_log (by exact_mod_cast (show 0<N by omega) : 0 < (N:ℝ))
      (by exact_mod_cast hN2 : (N:ℝ) ≤ (X:ℝ)^2)
    rw [Real.log_pow] at hlog
    have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlog 2
    have hmass := (hcount N (by omega)).trans
      (mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) hsq (sq_nonneg _) (Nat.cast_nonneg _))
    have hX := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hXN : (X:ℝ) ≤ N) hc.le
    norm_num at hmass
    dsimp [N] at hmass
    nlinarith only [hmass,hX]

#print axioms blocks_of_coreCount
#print axioms blocks_of_weightLower

end GoldbachResearch.ChenBlockInputs
