import Mathlib
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment.Transfer

/-!
# Reduction of the short prime first moment to the three-power first moment

The frozen target `Target` of L-goldbach-linnik-three-carry-short-prime-first-moment
asks for a first moment lower bound for the weighted prime pair count

```
R m = ∑ p ∈ range (m + 1), w p * w (m - p),   w p = log p if p is prime else 0
```

over the three-carry shifts `d e = 2^(e 0 + 1) + 2^e 1 + 2^e 2`, `e ∈ [1, L]^3`,
`L = Nat.log 2 N / 4`.

The verified three-power chain of the repository proves
`R124.Paper.Quantitative N L` for the parameter `L = R124.Paper.cutoff N`, which is
roughly three and a half times larger than `Nat.log 2 N / 4`.  It does not prove
the corresponding statement at the exponent scale required here.  This module
proves the complete reduction

```
target_of_quantitative :
  (∀ᶠ N in atTop, Even N → Quantitative N (Nat.log 2 N / 4))
  → (two explicit elementary real estimates on N)
  → Target
```

so that the only remaining content is the circle method first moment at the
smaller scale, together with two elementary estimates about `log`.

## Structure

* `triple_to_d` embeds `R124.Triple L h` into the three-carry index box by
  `e = ![j - 1, i, k]`.  The first coordinate is shifted by one, so the three
  exponents `i < j < k` with `1 ≤ i` become `e 1 = i`, `e 0 = j - 1`, `e 2 = k`,
  all inside `[1, L]`.
* `primePairs` to `R`: the first projection is injective on `primePairs N h`, and
  every element of `primePairs N h` contributes `log p * log q` to `R (N - h)`.
* A pigeonhole step removes the pairs with a small coordinate.  At most
  `2 * Y` of the first projections are below `Y` or have a complement below `Y`.
  For the remaining ones both coordinates are at least `Y`, so the contribution
  is at least `(log Y)^2`.
* The nonempty `primePairs N h` gives `h + 4 ≤ N` without any estimate on `2^L`,
  so the index selected by the embedding always lies in the filtered index set
  of the frozen statement.
-/

namespace Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

open Finset Filter Topology

/-! ## Elementary facts about the weight -/

theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs with h
  · have h2 : 2 ≤ p := Nat.Prime.two_le h
    have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact Real.log_nonneg h1
  · exact le_rfl

theorem w_mul_nonneg (m p : ℕ) : 0 ≤ w p * w (m - p) :=
  mul_nonneg (w_nonneg p) (w_nonneg (m - p))

theorem two_mul_two_pow (n : ℕ) : 2 * 2 ^ n = 2 ^ (n + 1) := by ring

theorem d_eq (e : Fin 3 → ℕ) : d e = 2 ^ (e 0 + 1) + 2 ^ (e 1) + 2 ^ (e 2) := by
  unfold d
  rw [two_mul_two_pow]

/-! ## Embedding the three-power shifts into the three-carry index box -/

theorem triple_to_d {L h : ℕ} (hT : R124.Triple L h) :
    ∃ e : Fin 3 → ℕ, (∀ i, 1 ≤ e i ∧ e i ≤ L) ∧ h = d e := by
  obtain ⟨i, j, k, lo, ij, jk, up, eq⟩ := hT
  refine ⟨![j - 1, i, k], ?_, ?_⟩
  · intro idx
    fin_cases idx
    · simp; omega
    · simp; omega
    · simp; omega
  · rw [d_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub, eq]
    ring

/-! ## The prime pair set and its first projections -/

/-- The set of first coordinates of `primePairs N h`. -/
noncomputable def S (N h : ℕ) : Finset ℕ :=
  (R124.Paper.primePairs N h).image Prod.fst

theorem card_S (N h : ℕ) : (S N h).card = (R124.Paper.primePairs N h).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ea : a.1 + a.2 + h = N := (mem_filter.mp (mem_filter.mp ha).1).2
  have eb : b.1 + b.2 + h = N := (mem_filter.mp (mem_filter.mp hb).1).2
  exact Prod.ext hab (by omega)

theorem S_subset (N h : ℕ) : S N h ⊆ Finset.range (N - h + 1) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  have mem := mem_filter.mp ha
  have onl := mem_filter.mp mem.1
  have sq := mem_product.mp onl.1
  have l2 := (mem_Icc.mp sq.2).1
  have e : a.1 + a.2 + h = N := onl.2
  rw [mem_range]
  omega

theorem mem_S_prime {N h p : ℕ} (hp : p ∈ S N h) :
    p.Prime ∧ (N - h - p).Prime := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  have mem := mem_filter.mp ha
  have onl := mem_filter.mp mem.1
  have e : a.1 + a.2 + h = N := onl.2
  have g := mem.2
  refine ⟨g.1, ?_⟩
  have hsub : a.2 = N - h - a.1 := by omega
  rw [← hsub]
  exact g.2.1

theorem R_ge_sum_S (N h : ℕ) :
    ∑ p ∈ S N h, w p * w (N - h - p) ≤ R (N - h) := by
  unfold R
  exact Finset.sum_le_sum_of_subset_of_nonneg (S_subset N h)
    (fun p _ _ => w_mul_nonneg (N - h) p)

theorem w_eq_of_mem_S {N h p : ℕ} (hp : p ∈ S N h) :
    w p * w (N - h - p) = Real.log (p : ℝ) * Real.log ((N - h - p : ℕ) : ℝ) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  have mem := mem_filter.mp ha
  have onl := mem_filter.mp mem.1
  have e : a.1 + a.2 + h = N := onl.2
  have g := mem.2
  have hsub : a.2 = N - h - a.1 := by omega
  have hq : (N - h - a.1).Prime := by rw [← hsub]; exact g.2.1
  unfold w
  simp only [g.1, hq, ↓reduceIte]


/-! ## Pigeonhole: remove the pairs with a small coordinate -/

/-- The pigeonhole threshold, chosen at the scale of the exponent range. -/
noncomputable def Y (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 4)

/-- First projections whose two coordinates both reach the threshold. -/
noncomputable def Sgood (N h : ℕ) : Finset ℕ :=
  (S N h).filter (fun p => Y N ≤ p ∧ Y N ≤ N - h - p)

theorem one_le_Y (N : ℕ) : 1 ≤ Y N := Nat.one_le_two_pow

theorem card_bad_le (N h : ℕ) :
    ((S N h).filter (fun p => ¬(Y N ≤ p ∧ Y N ≤ N - h - p))).card ≤ 2 * Y N := by
  let b := (S N h).filter (fun p => ¬(Y N ≤ p ∧ Y N ≤ N - h - p))
  let b1 := (S N h).filter (fun p => p < Y N)
  let b2 := (S N h).filter (fun p => N - h - p < Y N)
  have hsub : b ⊆ b1 ∪ b2 := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hneg := hp'.2
    rw [mem_union]
    by_cases h1 : Y N ≤ p
    · right
      refine mem_filter.mpr ⟨hp'.1, ?_⟩
      omega
    · left
      exact mem_filter.mpr ⟨hp'.1, by omega⟩
  have hb1 : b1.card ≤ Y N := by
    calc b1.card ≤ (Finset.range (Y N)).card := by
          apply Finset.card_le_card
          intro p hp
          exact mem_range.mpr (mem_filter.mp hp).2
      _ = Y N := Finset.card_range (Y N)
  have hb2 : b2.card ≤ Y N := by
    calc b2.card ≤ ((Finset.range (Y N)).image (fun y => N - h - y)).card := by
          apply Finset.card_le_card
          intro p hp
          have hp' := mem_filter.mp hp
          have hle : p ≤ N - h := by
            have := mem_range.mp (S_subset N h hp'.1)
            omega
          refine mem_image.mpr ⟨N - h - p, mem_range.mpr hp'.2, ?_⟩
          omega
      _ ≤ (Finset.range (Y N)).card := Finset.card_image_le
      _ = Y N := Finset.card_range (Y N)
  calc b.card ≤ (b1 ∪ b2).card := Finset.card_le_card hsub
    _ ≤ b1.card + b2.card := Finset.card_union_le b1 b2
    _ ≤ Y N + Y N := Nat.add_le_add hb1 hb2
    _ = 2 * Y N := by ring

theorem card_Sgood (N h : ℕ) : (S N h).card ≤ (Sgood N h).card + 2 * Y N := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (p := fun p => Y N ≤ p ∧ Y N ≤ N - h - p) (s := S N h)
  have hbad := card_bad_le N h
  have hgood : (Sgood N h).card = ((S N h).filter (fun p => Y N ≤ p ∧ Y N ≤ N - h - p)).card := rfl
  omega

/-! ## Pointwise lower bound on the surviving terms -/

theorem term_ge {N h p : ℕ} (hp : p ∈ Sgood N h) :
    (Real.log (Y N : ℝ)) ^ 2 ≤ w p * w (N - h - p) := by
  have hmem := mem_filter.mp hp
  have hY1 : Y N ≤ p := hmem.2.1
  have hY2 : Y N ≤ N - h - p := hmem.2.2
  have hpr := mem_S_prime hmem.1
  rw [w_eq_of_mem_S hmem.1]
  have hYpos : (0 : ℝ) < (Y N : ℝ) := by
    have : 1 ≤ Y N := one_le_Y N
    exact_mod_cast (show 0 < Y N by omega)
  have hYnn : 0 ≤ Real.log (Y N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_Y N)
  have hlogp : Real.log (Y N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hY1)
  have hlogq : Real.log (Y N : ℝ) ≤ Real.log ((N - h - p : ℕ) : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hY2)
  have hnnp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by have := Nat.Prime.two_le hpr.1; exact_mod_cast (show 1 ≤ p by omega))
  have hmul : Real.log (Y N : ℝ) * Real.log (Y N : ℝ)
      ≤ Real.log (p : ℝ) * Real.log ((N - h - p : ℕ) : ℝ) :=
    mul_le_mul hlogp hlogq hYnn hnnp
  nlinarith

/-! ## One shift carries a linear weight -/

theorem R_nonneg (m : ℕ) : 0 ≤ R m :=
  Finset.sum_nonneg (fun p _ => w_mul_nonneg m p)

theorem R_lower {N h : ℕ} (hN : 65536 ≤ N)
    (hcard : (N : ℝ) / (625000 * (Real.log N) ^ 2) ≤ ((S N h).card : ℝ))
    (hsize : 2 * (Y N : ℝ) ≤ (N : ℝ) / (1250000 * (Real.log N) ^ 2))
    (hlog : (Real.log N) ^ 2 / 64 ≤ (Real.log (Y N : ℝ)) ^ 2) :
    (N : ℝ) / 80000000 ≤ R (N - h) := by
  have h1 := R_ge_sum_S N h
  have h2 : ∑ p ∈ Sgood N h, w p * w (N - h - p) ≤ ∑ p ∈ S N h, w p * w (N - h - p) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => w_mul_nonneg (N - h) p)
  have h3 : (Sgood N h).card * (Real.log (Y N : ℝ)) ^ 2
      ≤ ∑ p ∈ Sgood N h, w p * w (N - h - p) := by
    calc (Sgood N h).card * (Real.log (Y N : ℝ)) ^ 2
        = ∑ _p ∈ Sgood N h, (Real.log (Y N : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Sgood N h, w p * w (N - h - p) :=
          Finset.sum_le_sum (fun p hp => term_ge hp)
  have hlogNpos : 0 < (Real.log N) ^ 2 := by
    have h1' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have := Real.log_pos h1'
    positivity
  have hYnn : 0 ≤ (Y N : ℝ) := by exact_mod_cast (Nat.zero_le _)
  have hx : (N : ℝ) / (1250000 * (Real.log N) ^ 2) ≤ (Sgood N h).card := by
    have hnat : (S N h).card ≤ (Sgood N h).card + 2 * Y N := card_Sgood N h
    have hcast : ((S N h).card : ℝ) ≤ (Sgood N h).card + 2 * (Y N : ℝ) := by
      exact_mod_cast hnat
    have hdiff : (N : ℝ) / (625000 * (Real.log N) ^ 2)
        - (N : ℝ) / (1250000 * (Real.log N) ^ 2)
        = (N : ℝ) / (1250000 * (Real.log N) ^ 2) := by
      have hne : (Real.log N) ^ 2 ≠ 0 := hlogNpos.ne'
      field_simp
      ring
    linarith
  have hmul : (N : ℝ) / (1250000 * (Real.log N) ^ 2) * ((Real.log N) ^ 2 / 64)
      ≤ (Sgood N h).card * (Real.log (Y N : ℝ)) ^ 2 :=
    mul_le_mul hx hlog (by positivity) (by positivity)
  have hsimp : (N : ℝ) / (1250000 * (Real.log N) ^ 2) * ((Real.log N) ^ 2 / 64)
      = (N : ℝ) / 80000000 := by
    have hne : Real.log (N : ℝ) ≠ 0 := by
      intro h0
      have hz : (Real.log (N : ℝ)) ^ 2 = 0 := by rw [h0]; ring
      linarith
    field_simp
    ring
  linarith



/-! ## The logarithmic estimate is unconditional -/

/-- The threshold `Y N = 2 ^ (Nat.log 2 N / 4)` has logarithm at least
`Real.log N / 8`, so its square is at least `Real.log N ^ 2 / 64`. -/
theorem hlog_bound : ∀ᶠ N : ℕ in atTop,
    (Real.log (N : ℝ)) ^ 2 / 64 ≤ (Real.log (Y N : ℝ)) ^ 2 := by
  have h1 : ∀ᶠ N : ℕ in atTop, 256 ≤ N := eventually_ge_atTop 256
  filter_upwards [h1] with N hN
  let L := Nat.log 2 N / 4
  have hdiv : Nat.log 2 N ≤ 4 * L + 3 := by omega
  have hdivR : (Nat.log 2 N : ℝ) ≤ 4 * (L : ℝ) + 3 := by exact_mod_cast hdiv
  have hfloor : Real.logb 2 (N : ℝ) - 1 ≤ (Nat.log 2 N : ℝ) := by
    have h1' : (Nat.log 2 N : ℝ) = (⌊Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (Real.natFloor_logb_natCast 2 N).symm
    rw [h1']
    have h2 := Nat.lt_floor_add_one (Real.logb 2 (N : ℝ))
    linarith
  have hL : (Real.logb 2 (N : ℝ) - 4) / 4 ≤ (L : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (Real.logb 2 (N : ℝ) - 4) / 4 * Real.log 2 ≤ (L : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hL hlog2.le
  have hlogb : Real.logb 2 (N : ℝ) * Real.log 2 = Real.log (N : ℝ) := by
    rw [Real.logb]
    exact div_mul_cancel₀ (Real.log (N : ℝ)) hlog2.ne'
  have hkey : (Real.log (N : ℝ) - 4 * Real.log 2) / 4 ≤ (L : ℝ) * Real.log 2 := by
    have : (Real.logb 2 (N : ℝ) - 4) / 4 * Real.log 2
        = (Real.logb 2 (N : ℝ) * Real.log 2 - 4 * Real.log 2) / 4 := by ring
    linarith
  have hlog256 : Real.log 256 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog256' : 8 * Real.log 2 = Real.log 256 := by
    have : (256 : ℝ) = 2 ^ 8 := by norm_num
    rw [this, Real.log_pow]
    ring
  have h8 : 8 * Real.log 2 ≤ Real.log (N : ℝ) := by linarith
  have hfinal : Real.log (N : ℝ) / 8 ≤ (L : ℝ) * Real.log 2 := by linarith
  have hYlog : Real.log (Y N : ℝ) = (L : ℝ) * Real.log 2 := by
    unfold Y
    push_cast
    rw [Real.log_pow]
  rw [hYlog]
  have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsq : (Real.log (N : ℝ) / 8) ^ 2 ≤ ((L : ℝ) * Real.log 2) ^ 2 := by
    have h0 : 0 ≤ Real.log (N : ℝ) / 8 := by linarith
    exact pow_le_pow_left₀ h0 hfinal 2
  have hcalc : (Real.log (N : ℝ)) ^ 2 / 64 = (Real.log (N : ℝ) / 8) ^ 2 := by ring
  linarith

/-! ## Main reduction -/

/-- A nonempty `primePairs N h` forces `h + 4 <= N`, so the index selected by
`triple_to_d` always satisfies the filter condition of the frozen statement.
No estimate comparing `2 ^ L` with `N` is needed. -/
theorem shift_le_of_primePairs_pos {N h : ℕ}
    (hpos : 0 < (R124.Paper.primePairs N h).card) : h + 4 ≤ N := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have mem := mem_filter.mp ha
  have e : a.1 + a.2 + h = N := (mem_filter.mp mem.1).2
  have g := mem.2
  have hp2 : 2 ≤ a.1 := Nat.Prime.two_le g.1
  have hq2 : 2 ≤ a.2 := Nat.Prime.two_le g.2.1
  omega

/-- The reduction.  The frozen target follows from the three-power first moment
of the repository at the exponent scale `Nat.log 2 N / 4`, together with two
elementary estimates on `Real.log`. -/
theorem target_of_quantitative
    (hQ : ∀ᶠ N : ℕ in atTop, Even N →
      R124.Paper.Quantitative N (Nat.log 2 N / 4))
    (hsize : ∀ᶠ N : ℕ in atTop,
      2 * (Y N : ℝ) ≤ (N : ℝ) / (1250000 * (Real.log N) ^ 2))
    (hlog : ∀ᶠ N : ℕ in atTop,
      (Real.log N) ^ 2 / 64 ≤ (Real.log (Y N : ℝ)) ^ 2) :
    Target := by
  obtain ⟨NQ, hQ'⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨Ns, hs'⟩ := Filter.eventually_atTop.mp hsize
  obtain ⟨Nl, hl'⟩ := Filter.eventually_atTop.mp hlog
  let N₀ := max 65536 (max NQ (max Ns Nl))
  refine ⟨1 / 40000000000000000000000, by norm_num, N₀, by omega, fun N hN he => ?_⟩
  have hN1 : NQ ≤ N := by omega
  have hN2 : Ns ≤ N := by omega
  have hN3 : Nl ≤ N := by omega
  have hNbig : 65536 ≤ N := by omega
  dsimp only
  let L := Nat.log 2 N / 4
  let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 L)
  let A' := A.filter (fun e => d e + 4 ≤ N)
  obtain ⟨H, hHcard, hHprop⟩ := hQ' N hN1 he
  have hlogNpos : 0 < (Real.log N) ^ 2 := by
    have h1' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have := Real.log_pos h1'
    positivity
  have hR : ∀ h ∈ H, (N : ℝ) / 80000000 ≤ R (N - h) := by
    intro h hh
    have hp := hHprop h hh
    have hcardS : (N : ℝ) / (625000 * (Real.log N) ^ 2) ≤ ((S N h).card : ℝ) := by
      rw [card_S]
      have hle : (N : ℝ) / (625000 * (Real.log N) ^ 2)
          ≤ ((R124.Paper.primePairs N h).card : ℝ) := le_of_lt hp.2
      exact hle
    exact R_lower hNbig hcardS (hs' N hN2) (hl' N hN3)
  have hshift : ∀ h ∈ H, h + 4 ≤ N := by
    intro h hh
    have hp := (hHprop h hh).2
    have hnn : (0 : ℝ) ≤ (N : ℝ) / (625000 * (Real.log N) ^ 2) := by positivity
    have hpos : 0 < (R124.Paper.primePairs N h).card := by
      have : (0 : ℝ) < ((R124.Paper.primePairs N h).card : ℝ) := lt_of_le_of_lt hnn hp
      exact_mod_cast this
    exact shift_le_of_primePairs_pos hpos
  have hEx : ∀ h ∈ H, ∃ e : Fin 3 → ℕ, (∀ i, 1 ≤ e i ∧ e i ≤ L) ∧ h = d e :=
    fun h hh => triple_to_d (hHprop h hh).1
  let eOf : ℕ → (Fin 3 → ℕ) := fun h =>
    if hh : h ∈ H then Classical.choose (hEx h hh) else fun _ => 1
  have heOf : ∀ h (hh : h ∈ H), (∀ i, 1 ≤ eOf h i ∧ eOf h i ≤ L) ∧ h = d (eOf h) := by
    intro h hh
    have hspec := Classical.choose_spec (hEx h hh)
    simp only [eOf, hh, ↓reduceDIte]
    exact hspec
  have hinj : Set.InjOn eOf ↑H := by
    intro a ha b hb hab
    have ha' := (heOf a ha).2
    have hb' := (heOf b hb).2
    rw [hab] at ha'
    omega
  have himg : H.image eOf ⊆ A' := by
    intro e he
    obtain ⟨h, hh, rfl⟩ := mem_image.mp he
    have hb := heOf h hh
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (hb.1 i))
    · show d (eOf h) + 4 ≤ N
      rw [← hb.2]
      exact hshift h hh
  have hsum : ∑ h ∈ H, R (N - h) ≤ ∑ e ∈ A', R (N - d e) := by
    calc ∑ h ∈ H, R (N - h)
        = ∑ h ∈ H, R (N - d (eOf h)) := by
            refine Finset.sum_congr rfl (fun h hh => ?_)
            rw [← (heOf h hh).2]
      _ = ∑ e ∈ H.image eOf, R (N - d e) := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ e ∈ A', R (N - d e) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => R_nonneg (N - d e))
  have hlow : (H.card : ℝ) * ((N : ℝ) / 80000000) ≤ ∑ h ∈ H, R (N - h) := by
    calc (H.card : ℝ) * ((N : ℝ) / 80000000)
        = ∑ _h ∈ H, (N : ℝ) / 80000000 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ H, R (N - h) := Finset.sum_le_sum (fun h hh => hR h hh)
  have hHcard' : (2 : ℝ) * (L : ℝ) ^ 3 / 10 ^ 15 ≤ (H.card : ℝ) := by
    have hcast : (2 : ℝ) * (L : ℝ) ^ 3 ≤ 10 ^ 15 * (H.card : ℝ) := by exact_mod_cast hHcard
    linarith
  have hfinal : (N : ℝ) * (L : ℝ) ^ 3 / 40000000000000000000000
      ≤ ∑ e ∈ A', R (N - d e) := by
    have hmul : (2 : ℝ) * (L : ℝ) ^ 3 / 10 ^ 15 * ((N : ℝ) / 80000000)
        ≤ (H.card : ℝ) * ((N : ℝ) / 80000000) :=
      mul_le_mul_of_nonneg_right hHcard' (by positivity)
    have heq : (2 : ℝ) * (L : ℝ) ^ 3 / 10 ^ 15 * ((N : ℝ) / 80000000)
        = (N : ℝ) * (L : ℝ) ^ 3 / 40000000000000000000000 := by ring
    linarith
  have hgoal : (1 : ℝ) / 40000000000000000000000 * (N : ℝ) * (L : ℝ) ^ 3
      = (N : ℝ) * (L : ℝ) ^ 3 / 40000000000000000000000 := by ring
  linarith


/-- The reduction with the logarithmic estimate discharged. -/
theorem target_of_quantitative'
    (hQ : ∀ᶠ N : ℕ in atTop, Even N →
      R124.Paper.Quantitative N (Nat.log 2 N / 4))
    (hsize : ∀ᶠ N : ℕ in atTop,
      2 * (Y N : ℝ) ≤ (N : ℝ) / (1250000 * (Real.log N) ^ 2)) :
    Target :=
  target_of_quantitative hQ hsize hlog_bound


/-! ## The size estimate is unconditional -/

/-- The threshold `Y N = 2 ^ (Nat.log 2 N / 4)` satisfies `2 * Y N <= N / (1250000 * log N ^ 2)`.
The proof uses `(Y N) ^ 4 <= N` together with `log = o(x ^ (1/4))`. -/
theorem hsize_bound : ∀ᶠ N : ℕ in atTop,
    2 * (Y N : ℝ) ≤ (N : ℝ) / (1250000 * (Real.log N) ^ 2) := by
  have hbig : ∀ᶠ N : ℕ in atTop, 2 ^ 100 ≤ N := eventually_ge_atTop (2 ^ 100)
  have hlo := isLittleO_log_rpow_atTop (r := (1/4 : ℝ)) (by norm_num)
  have hb := hlo.bound (c := 1) (by norm_num)
  have hbN : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) := by
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
    have hge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    filter_upwards [hc, hge1] with N hN hN1
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg hN1R),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
    exact hN
  filter_upwards [hbig, hbN] with N hN hlog
  let L := Nat.log 2 N / 4
  have h4L : 4 * L ≤ Nat.log 2 N := by omega
  have hY4 : (Y N) ^ 4 ≤ N := by
    calc (Y N) ^ 4 = 2 ^ (4 * L) := by unfold Y; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by omega) h4L
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hY4R : (Y N : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hY4
  have hYnn : (0 : ℝ) ≤ (Y N : ℝ) := Nat.cast_nonneg _
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hYrp : (Y N : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hY4R (by norm_num : (0 : ℝ) ≤ 1/4)
    have hcast : ((Y N : ℝ) ^ 4) = (Y N : ℝ) ^ (4 : ℝ) :=
      (Real.rpow_natCast (Y N : ℝ) 4).symm
    rw [hcast, ← Real.rpow_mul hYnn, show (4 : ℝ) * (1/4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1/2 : ℝ) := by
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ (1/4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) hlog 2
    have heq : ((N : ℝ) ^ (1/4 : ℝ)) ^ 2 = (N : ℝ) ^ (1/2 : ℝ) := by
      have hcast : ((N : ℝ) ^ (1/4 : ℝ)) ^ 2 = ((N : ℝ) ^ (1/4 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      rw [hcast, ← Real.rpow_mul hNnn,
        show (1/4 : ℝ) * (2 : ℝ) = 1/2 by norm_num]
    linarith
  have hq : (2500000 : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) := by
    have hq4 : ((2500000 : ℝ) ^ 4) ≤ (N : ℝ) := by
      have : (2500000 : ℕ) ^ 4 ≤ N := by
        calc (2500000 : ℕ) ^ 4 ≤ 2 ^ 100 := by norm_num
          _ ≤ N := hN
      exact_mod_cast this
    have h := Real.rpow_le_rpow (by positivity) hq4 (by norm_num : (0 : ℝ) ≤ 1/4)
    have hcast : ((2500000 : ℝ) ^ 4) = (2500000 : ℝ) ^ (4 : ℝ) :=
      (Real.rpow_natCast 2500000 4).symm
    rw [hcast, ← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1/4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hprod34 : (N : ℝ) ^ (1/4 : ℝ) * (N : ℝ) ^ (1/2 : ℝ) = (N : ℝ) ^ (3/4 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (1/4 : ℝ) + 1/2 = 3/4 by norm_num]
  have hm : (Y N : ℝ) * (Real.log (N : ℝ)) ^ 2
      ≤ (N : ℝ) ^ (1/4 : ℝ) * (N : ℝ) ^ (1/2 : ℝ) :=
    mul_le_mul hYrp hlog2 (sq_nonneg _) (Real.rpow_nonneg hNnn _)
  have hkey : 2 * (Y N : ℝ) * (1250000 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) := by
    calc 2 * (Y N : ℝ) * (1250000 * (Real.log (N : ℝ)) ^ 2)
        = 2500000 * ((Y N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ 2500000 * ((N : ℝ) ^ (1/4 : ℝ) * (N : ℝ) ^ (1/2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 2500000 * (N : ℝ) ^ (3/4 : ℝ) := by rw [hprod34]
      _ ≤ (N : ℝ) ^ (1/4 : ℝ) * (N : ℝ) ^ (3/4 : ℝ) := by
          have h3nn : (0 : ℝ) ≤ (N : ℝ) ^ (3/4 : ℝ) := Real.rpow_nonneg hNnn _
          nlinarith
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  have hlogpos : 0 < (Real.log (N : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) < (N : ℝ) := by
      have : 1 < N := by omega
      exact_mod_cast this
    have := Real.log_pos h1
    positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The complete reduction.  The frozen target follows from the three-power
first moment of the repository at the exponent scale `Nat.log 2 N / 4`.  Both
elementary estimates are discharged here, so the only remaining input is the
circle method first moment at that scale. -/
theorem target_of_first_moment
    (hQ : ∀ᶠ N : ℕ in atTop, Even N →
      R124.Paper.Quantitative N (Nat.log 2 N / 4)) :
    Target :=
  target_of_quantitative' hQ hsize_bound

end Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment
