import BlockDensity
import BlockInputs

/-! Positive density and multiplicity in the desk task's summand band.
The general implication accepts block counts. Its final specialization uses
the one-dimensional Chen-weight estimate of Bienvenu, Shao and Teräväinen
as an explicit hypothesis. -/

open Finset Conjectures.Cuts.ChenFourResidues
open GoldbachResearch.ChenBlockInputs
open scoped Classical

namespace GoldbachResearch.ChenDensity

/-- Exact integer value of the short scale, the floor of the cube root of X². -/
def shortScale (X : ℕ) := Nat.nthRoot 3 (X^2)

theorem shortScale_eq_floor (X : ℕ) : shortScale X = ⌊(X:ℝ)^(2/3:ℝ)⌋₊ := by
  have hnon : 0 ≤ (X:ℝ)^(2/3:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : ((X:ℝ)^(2/3:ℝ))^3 = (X:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  symm
  apply (Nat.floor_eq_iff hnon).mpr
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hnon (by decide : 3 ≠ 0)).mp
    rw [hpow]
    exact_mod_cast (show (shortScale X)^3 ≤ X^2 from
      (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl)
  · apply (pow_lt_pow_iff_left₀ hnon (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hpow]
    exact_mod_cast Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (X^2)

noncomputable def wideBlock (X Y : ℕ) :=
  (Ioc (4*X/3) (15*X/8)).filter (siftedChen Y)

/-- Each short prime is counted once, with the other summand determined by n. -/
noncomputable def bandWitnesses (n : ℕ) := (range (n+1)).filter fun p =>
  (p.Prime ∧ (p+2).primeFactorsList.length ≤ 2) ∧
  ((n-p).Prime ∧ (n-p+2).primeFactorsList.length ≤ 2) ∧ p^3 ≤ n^2 ∧ n ≤ p^2

/-- The witnesses supplied by the construction can all be required to lie
in this one short interval, chosen before the target n. -/
noncomputable def shortBandWitnesses (X n : ℕ) :=
  bandWitnesses n ∩ Ioc (shortScale X/2) (shortScale X)

def targetWindow (X : ℕ) := (Ioc (4*X/3) (2*X)).filter (fun n => n%6=4)

theorem targetWindow_eq_desk (X : ℕ) :
    targetWindow X = (Icc (X+X/3+1) (2*X)).filter (fun n => n%6=4) := by
  ext n
  simp only [targetWindow, mem_filter, mem_Ioc, mem_Icc]
  omega

private theorem scale_bounds {X : ℕ} (hY : 64 ≤ shortScale X) :
    8 * shortScale X ≤ X ∧ X ≤ (shortScale X)^2 := by
  let Y := shortScale X
  have hlo : Y^3 ≤ X^2 := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl
  have hhi : X^2 < (Y+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _
  change 64 ≤ Y at hY
  constructor
  · by_contra! h
    change X < 8*Y at h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [hlo, hh, Nat.mul_le_mul_right (Y^2) hY]
  · change X ≤ Y^2
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hh := Nat.pow_le_pow_left (show Y+1 ≤ 2*Y by omega) 3
    nlinarith only [hhi, hh, Nat.mul_le_mul_right (Y^3) (show 8 ≤ Y by omega)]

private theorem band_inclusion {X Y p n : ℕ} (hY : Y = shortScale X) (h64 : 64 ≤ Y)
    (hp : p ∈ Ioc (Y/2) Y) (hXn : X ≤ n) (hnX : n ≤ 2*X) :
    p^3 ≤ n^2 ∧ n ≤ p^2 := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
  have hfloor : Y^3 ≤ X^2 := hY ▸ (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl
  have hnext : X^2 < (Y+1)^3 := hY ▸ Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _
  refine ⟨(Nat.pow_le_pow_left hu 3).trans (hfloor.trans (Nat.pow_le_pow_left hXn 2)), hnX.trans ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have hh := Nat.pow_le_pow_left (show Y+1 ≤ 2*p by omega) 3
  nlinarith only [hnext, hh, Nat.mul_le_mul_right (p^3) (show 32 ≤ p by omega)]

private theorem count_witnesses {X Y n : ℕ} (hY : Y = shortScale X) (h64 : 64 ≤ Y)
    (hn : n ∈ targetWindow X) :
    representations (shortBlock Y) (wideBlock X Y) n ≤ (shortBandWitnesses X n).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p,q⟩ h
    obtain ⟨hpq, he⟩ := mem_filter.mp h
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨hb, hs⟩ := mem_filter.mp hp
    have ht := (mem_filter.mp hq).2
    have hw := mem_Ioc.mp (mem_filter.mp hn).1
    change p + q = n at he
    have heq : n - p = q := by omega
    apply mem_inter.mpr
    refine ⟨?_, hY ▸ hb⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp; omega), ?_⟩
    change (p.Prime ∧ _) ∧ ((n-p).Prime ∧ _) ∧ _
    rw [heq]
    exact ⟨⟨hs.1,hs.2.1⟩, ⟨ht.1,ht.2.1⟩, band_inclusion hY h64 hb (by omega) hw.2⟩
  · rintro ⟨p,q⟩ h ⟨r,s⟩ h' e
    have i := (mem_filter.mp h).2
    have j := (mem_filter.mp h').2
    change p + q = n at i
    change r + s = n at j
    change p = r at e
    exact Prod.ext e (by dsimp; omega)

/-- Block mass sufficient for the positive-density conclusion, at the two
actual scales. Both lower bounds are normalized with their own logarithm. -/
def DyadicBlockCounts : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, let Y := shortScale X
    c * Y ≤ ((shortBlock Y).card : ℝ) * (Real.log Y)^2 ∧
    c * X ≤ ((wideBlock X Y).card : ℝ) * (Real.log X)^2

def PopularBand : Prop :=
  ∃ d k : ℝ, 0 < d ∧ 0 < k ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    d * X ≤ (((targetWindow X).filter fun n =>
      k * (shortScale X : ℝ) / (Real.log X)^4 < ((shortBandWitnesses X n).card : ℝ)).card : ℝ)

private theorem scale_eventually {X M : ℕ} (h : M^3 ≤ X) : M ≤ shortScale X := by
  apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
  exact h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) X)

theorem popular_band_of_block_counts (h : DyadicBlockCounts) : PopularBand := by
  classical
  obtain ⟨c, hc, X₀, hcounts⟩ := h
  obtain ⟨b, hb, hpop⟩ := popular_of_block_mass
  let a := c^2/8
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a^2/(4*b), a/2, by positivity, by positivity, max X₀ ((max 64 (3^4000))^3), ?_⟩
  intro X hX
  let Y := shortScale X
  have hbig : max 64 (3^4000) ≤ Y := scale_eventually ((le_max_right ..).trans hX)
  have h64 : 64 ≤ Y := (le_max_left ..).trans hbig
  have hlevel : 3^4000 ≤ Y := (le_max_right ..).trans hbig
  obtain ⟨h8, hsq⟩ := scale_bounds h64
  change 8*Y ≤ X at h8
  change X ≤ Y^2 at hsq
  have hYX : Y ≤ X := by omega
  have hx : 0 < X := by omega
  have hylog : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog := Real.log_le_log (by exact_mod_cast hx : 0 < (X:ℝ))
    (by exact_mod_cast hsq : (X:ℝ) ≤ (Y:ℝ)^2)
  rw [Real.log_pow] at hlog
  have hlog' := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlog 2
  norm_num at hlog'
  obtain ⟨hA,hB⟩ := hcounts X ((le_max_left ..).trans hX)
  change c * Y ≤ ((shortBlock Y).card : ℝ) * (Real.log Y)^2 at hA
  change c * X ≤ ((wideBlock X Y).card : ℝ) * (Real.log X)^2 at hB
  have hprod := mul_le_mul hA hB (by positivity) (by positivity)
  have hmass : a * ((2*X : ℕ) : ℝ) * ((Y:ℝ)/(Real.log Y)^4) ≤
      ((shortBlock Y).card : ℝ) * (wideBlock X Y).card := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hylog 4)]
    push_cast
    dsimp [a]
    have hmul := mul_le_mul_of_nonneg_left hlog'
      (show 0 ≤ ((shortBlock Y).card:ℝ) * (wideBlock X Y).card * (Real.log Y)^2 by positivity)
    nlinarith only [hprod, hmul]
  have rough {p l : ℕ} (hp : siftedChen Y p) (hl : l ∈ sievePrimes (Nat.nthRoot 4000 Y)) :=
    hp.2.2.2 l (mem_filter.mp hl).2 (mem_Icc.mp (mem_filter.mp hl).1).2
  have H := hpop (shortBlock Y) (wideBlock X Y) (targetWindow X) Y (2*X) a
    hlevel (by omega) ha (fun p hp => by
      have hh := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega, hh.2⟩)
    (fun p hp _ hl => rough (mem_filter.mp hp).2 hl)
    (fun p hp _ hl => rough (mem_filter.mp hp).2 hl)
    (fun n hn => by
      have hh := mem_Ioc.mp (mem_filter.mp hn).1
      exact mem_Ioc.mpr ⟨by omega, hh.2⟩)
    (fun _ hn => (mem_filter.mp hn).2)
    (fun p hp q hq => by
      obtain ⟨pb,ps⟩ := mem_filter.mp hp
      obtain ⟨qb,qs⟩ := mem_filter.mp hq
      have pp := mem_Ioc.mp pb
      have qq := mem_Ioc.mp qb
      apply mem_filter.mpr
      exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, by
        rw [Nat.add_mod, ps.2.2.1, qs.2.2.1]⟩) hmass
  have hmono := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (by exact_mod_cast hYX : (Y:ℝ) ≤ X)
  have hpow := pow_le_pow_left₀ hylog.le hmono 4
  have hthreshold : (a/2)*(Y:ℝ)/(Real.log X)^4 ≤ a*((Y:ℝ)/(Real.log Y)^4)/2 := by
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) Y) (pow_pos hylog 4) hpow
    calc
      _ = a * ((Y:ℝ)/(Real.log X)^4) / 2 := by ring
      _ ≤ _ := by gcongr
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (s := (targetWindow X).filter (fun n =>
    a * ((Y:ℝ)/(Real.log Y)^4) / 2 < (representations (shortBlock Y) (wideBlock X Y) n : ℝ))) ?_))
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (show X ≤ 2*X by omega))
      (by positivity : 0 ≤ a^2/(4*b))).trans H
  · intro n hn
    obtain ⟨hn,hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, (hthreshold.trans_lt hm).trans_le
      (Nat.cast_le.mpr (count_witnesses rfl h64 hn))⟩

private theorem dyadic_counts_of_uniform (h :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ X Y : ℕ, N₀ ≤ Y → Y ≤ X →
      c*Y ≤ ((shortBlock Y).card : ℝ) * (Real.log Y)^2 ∧
      c*X ≤ ((wideBlock X Y).card : ℝ) * (Real.log X)^2) : DyadicBlockCounts := by
  obtain ⟨c,hc,N₀,hblocks⟩ := h
  refine ⟨c,hc,(max 64 N₀)^3, ?_⟩
  intro X hX
  let Y := shortScale X
  have hY : max 64 N₀ ≤ Y := scale_eventually hX
  have hh := (scale_bounds ((le_max_left ..).trans hY)).1
  change 8*Y ≤ X at hh
  exact hblocks X Y ((le_max_right ..).trans hY) (by omega)

theorem popular_band_of_core_count (h : CoreCountLower) : PopularBand :=
  popular_band_of_block_counts (dyadic_counts_of_uniform (blocks_of_coreCount h))

theorem dyadic_counts_of_identity (h : IdentityWeightLower) : DyadicBlockCounts := by
  obtain ⟨c,hc,N₀,hblocks⟩ := blocks_of_weightLower h
  apply dyadic_counts_of_uniform
  refine ⟨c,hc,max 64 N₀, ?_⟩
  intro X Y hY hYX
  have h64 : 64 ≤ Y := (le_max_left ..).trans hY
  obtain ⟨hA,hB⟩ := hblocks X Y ((le_max_right ..).trans hY) hYX
  refine ⟨hA, hB.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _))⟩
  intro p hp
  obtain ⟨hb, hs⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hb
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, hs⟩

theorem popular_band_of_identity (h : IdentityWeightLower) : PopularBand :=
  popular_band_of_block_counts (dyadic_counts_of_identity h)

#print axioms popular_band_of_identity

end GoldbachResearch.ChenDensity
