import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4

open Classical Finset MeasureTheory
open DyadicMixedB4Geometric DyadicMixedB4ArcCenters DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition

namespace Conjectures.Goldbach.Type2SignedPrimeArcs_aux

noncomputable section

def arcs (B : ℕ) (width : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ width / q}

def lift (p : ℕ) (u : ℝ) (j : ℕ) : ℝ := (u + (j : ℝ)) / p

/-- A hit at a fraction with denominator divisible by the dilation forces every
lift to hit. Reducing the translated numerator can only increase the radius. -/
theorem fullLifts {p B r a j : ℕ} (hp : p.Prime) (hr : 0 < r) (hB : p * r ≤ B)
    (hcop : a.Coprime (p * r)) {width u : ℝ} (hw : 0 ≤ width) (hwlt : width < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hHit : |lift p u j - (a : ℝ) / (p * r)| ≤ width / (p * r)) :
    ∀ k ∈ range p, lift p u k ∈ arcs B width := by
  intro k hk
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqR : 0 < (p : ℝ) * r := mul_pos hpR hrR
  have hkR : (k : ℝ) + 1 ≤ p := by exact_mod_cast (mem_range.mp hk)
  have hTk : lift p u k ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (add_nonneg hu.1 (Nat.cast_nonneg k)) hpR.le
    · exact (div_le_iff₀ hpR).mpr (by linarith [hu.2])
  let A : ℤ := (a : ℤ) + ((k : ℤ) - (j : ℤ)) * (r : ℤ)
  have hMove : lift p u k - (A : ℝ) / (p * r) = lift p u j - (a : ℝ) / (p * r) := by
    unfold lift A
    push_cast
    field_simp
    ring
  have hClose : |lift p u k - (A : ℝ) / (p * r)| ≤ width / (p * r) := by rw [hMove]; exact hHit
  have hAreal : |((p : ℝ) * r) * lift p u k - (A : ℝ)| ≤ width := by
    have hScale := (le_div_iff₀ hqR).mp hClose
    have heq : |(p : ℝ) * r * lift p u k - (A : ℝ)| =
        |lift p u k - (A : ℝ) / (p * r)| * ((p : ℝ) * r) := by
      calc
        _ = |(lift p u k - (A : ℝ) / (p * r)) * ((p : ℝ) * r)| := by
          congr 1
          rw [sub_mul, div_mul_cancel₀ _ hqR.ne', mul_comm (lift p u k)]
        _ = _ := by rw [abs_mul, abs_of_pos hqR]
    exact heq.trans_le hScale
  obtain ⟨hlo, hhi⟩ := abs_le.mp hAreal
  have hqnat : ((p * r : ℕ) : ℝ) = (p : ℝ) * r := by push_cast; rfl
  have hAL : (0 : ℤ) ≤ A := by
    have hmul := mul_nonneg hqR.le hTk.1
    have hA : (-1 : ℝ) < (A : ℝ) := by linarith
    have hZ : (-1 : ℤ) < A := by exact_mod_cast hA
    omega
  have hAU : A ≤ (p * r : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_left hTk.2 hqR.le
    have hA : (A : ℝ) < ((p * r : ℕ) : ℝ) + 1 := by rw [hqnat]; linarith
    have hZ : A < (p * r : ℕ) + (1 : ℤ) := by exact_mod_cast hA
    omega
  let a' := A.toNat
  have hcast : (a' : ℤ) = A := Int.toNat_of_nonneg hAL
  have ha' : a' ≤ p * r := by exact_mod_cast hcast ▸ hAU
  have hcastR : (a' : ℝ) = (A : ℝ) := by exact_mod_cast hcast
  have hcopR : a'.Coprime r := by
    change Nat.gcd a' r = 1
    rw [← Int.gcd_natCast_natCast, hcast, show A = (a : ℤ) +
      ((k : ℤ) - (j : ℤ)) * (r : ℤ) from rfl, Int.gcd_add_mul_right_left, Int.gcd_natCast_natCast]
    exact hcop.coprime_mul_left_right
  rw [← hcastR] at hClose
  by_cases hpd : p ∣ a'
  · obtain ⟨b, hb⟩ := hpd
    have hbR : b ≤ r := Nat.le_of_mul_le_mul_left (by simpa only [hb] using ha') hp.pos
    have hbr : b.Coprime r := by
      rw [hb] at hcopR
      exact (Nat.Coprime.coprime_mul_left_right hcopR.symm).symm
    refine ⟨r, b, hr, (Nat.le_mul_of_pos_left _ hp.pos).trans hB, hbR, hbr, ?_⟩
    have hfrac : (a' : ℝ) / (p * r) = (b : ℝ) / r := by
      rw [hb, Nat.cast_mul]
      field_simp
    rw [hfrac] at hClose
    exact hClose.trans (div_le_div_of_nonneg_left hw hrR (by nlinarith [hpR, show (1 : ℝ) ≤ p by exact_mod_cast hp.pos]))
  · have hcp := (hp.coprime_iff_not_dvd.mpr hpd).symm
    exact ⟨p * r, a', Nat.mul_pos hp.pos hr, hB, ha', hcp.mul_right hcopR, by
      simpa only [Nat.cast_mul] using hClose⟩

def centre (p q a j : ℕ) : ℝ := (p : ℝ) * (a : ℝ) / q - (j : ℝ)

/-- In the coprime-denominator case, different lifts have different centers.
Cross-multiplication also gives an explicit spacing between their centers. -/
theorem centreSpacing {p q r a b j k : ℕ} (hp : p.Prime)
    (hj : j < p) (hk : k < p) (hjk : j ≠ k)
    (hq : 0 < q) (hr : 0 < r) (hcq : ¬ p ∣ q) (hcr : ¬ p ∣ r) :
    1 / ((q : ℝ) * r) ≤ |centre p q a j - centre p r b k| := by
  let z : ℤ := (p : ℤ) * ((a : ℤ) * r - (b : ℤ) * q) -
    ((j : ℤ) - (k : ℤ)) * ((q : ℤ) * r)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hz : z ≠ 0 := by
    intro he
    have hd : (p : ℤ) ∣ ((j : ℤ) - (k : ℤ)) * ((q : ℤ) * r) := by
      refine ⟨(a : ℤ) * r - (b : ℤ) * q, ?_⟩
      dsimp only [z] at he
      linarith only [he, mul_comm (p : ℤ) ((a : ℤ) * r - (b : ℤ) * q)]
    have hc : p.Coprime (q * r) :=
      (hp.coprime_iff_not_dvd.mpr hcq).mul_right (hp.coprime_iff_not_dvd.mpr hcr)
    have hg : Int.gcd (p : ℤ) ((q : ℤ) * r) = 1 := by
      rw [← Int.natCast_mul, Int.gcd_natCast_natCast]
      exact hc
    have hdiff := Int.dvd_of_dvd_mul_left_of_gcd_one hd hg
    have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    have habs := Int.natAbs_le_of_dvd_ne_zero hdiff hne
    rw [Int.natAbs_natCast] at habs
    have hsmall : |(j : ℤ) - (k : ℤ)| < (p : ℤ) := by rw [abs_lt]; omega
    omega
  have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have hEq : centre p q a j - centre p r b k = (z : ℝ) / ((q : ℝ) * r) := by
    unfold centre z
    push_cast
    field_simp
    ring
  rw [hEq, abs_div, abs_of_pos (mul_pos hqR hrR)]
  apply div_le_div_of_nonneg_right _ (mul_pos hqR hrR).le
  exact_mod_cast hz1

/-- A set of values separated by at least one fits into at most the interval
length plus two points. The bound is uniform in both endpoints. -/
theorem separatedCard {s : Finset ℕ} (v : ℕ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hrange : ∀ j ∈ s, v j ∈ Set.Icc l r)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 1 ≤ |v j - v k|) :
    (s.card : ℝ) ≤ r - l + 2 := by
  have hcode (j : ℕ) (hj : j ∈ s) : ⌊v j⌋ ∈ Icc ⌊l⌋ ⌊r⌋ :=
    mem_Icc.mpr ⟨Int.floor_mono (hrange j hj).1, Int.floor_mono (hrange j hj).2⟩
  have hinj : Set.InjOn (fun j => ⌊v j⌋) (↑s : Set ℕ) := by
    intro j hj k hk he
    by_contra hne
    have h := hsep j hj k hk hne
    have h1 := Int.floor_le (v j)
    have h2 := Int.lt_floor_add_one (v j)
    have h3 := Int.floor_le (v k)
    have h4 := Int.lt_floor_add_one (v k)
    have heR : (⌊v j⌋ : ℝ) = (⌊v k⌋ : ℝ) := by exact_mod_cast he
    have hs : |v j - v k| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcard := card_le_card_of_injOn (fun j => ⌊v j⌋) hcode hinj
  have hc : (((Icc ⌊l⌋ ⌊r⌋).card : ℕ) : ℤ) = ⌊r⌋ + 1 - ⌊l⌋ :=
    Int.card_Icc_of_le _ _ ((Int.floor_mono hlr).trans (by omega))
  have hcR : ((Icc ⌊l⌋ ⌊r⌋).card : ℝ) = (⌊r⌋ : ℝ) + 1 - (⌊l⌋ : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ((Icc ⌊l⌋ ⌊r⌋).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by rw [hcR]; linarith [Int.floor_le r, Int.lt_floor_add_one l]

/-- If the divisibility case does not occur, a two-range separation bound
counts the hits with no lower restriction on the prime dilation. -/
theorem liftCount {p B Q : ℕ} (hp : p.Prime) (hQ : 0 < Q) (hQB : Q ≤ B)
    {width u : ℝ} (hw : 0 ≤ width)
    (hnodiv : ∀ j ∈ range p, ∀ q a : ℕ, 1 ≤ q → q ≤ B → a ≤ q → a.Coprime q →
      |lift p u j - (a : ℝ) / q| ≤ width / q → ¬ p ∣ q) :
    (((range p).filter (fun j => lift p u j ∈ arcs B width)).card : ℝ) ≤
      4 + 2 * (p : ℝ) * width * ((Q : ℝ) ^ 2 + (B : ℝ) ^ 2 / Q) := by
  let hits := (range p).filter (fun j => lift p u j ∈ arcs B width)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hBR : (0 : ℝ) < B := by exact_mod_cast (hQ.trans_le hQB)
  have hit (j : ℕ) (hj : j ∈ hits) :
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
        |lift p u j - (a : ℝ) / q| ≤ width / q := (mem_filter.mp hj).2
  let q (j : ℕ) := if hj : j ∈ hits then (hit j hj).choose else 1
  have haEx (j : ℕ) (hj : j ∈ hits) : ∃ a : ℕ, 1 ≤ q j ∧ q j ≤ B ∧ a ≤ q j ∧
      a.Coprime (q j) ∧ |lift p u j - (a : ℝ) / (q j : ℕ)| ≤ width / (q j : ℕ) := by
    simpa only [q, dite_eq_left hj] using (hit j hj).choose_spec
  let a (j : ℕ) := if hj : j ∈ hits then (haEx j hj).choose else 0
  have props (j : ℕ) (hj : j ∈ hits) : 1 ≤ q j ∧ q j ≤ B ∧ ¬ p ∣ q j ∧
      |u - centre p (q j) (a j) j| ≤ (p : ℝ) * width / (q j : ℕ) := by
    obtain ⟨hlo, hhi, hA, hcop, herr⟩ := (haEx j hj).choose_spec
    have hpd := hnodiv j (mem_filter.mp hj).1 _ _ hlo hhi hA hcop herr
    rw [show (haEx j hj).choose = a j by simp [a, hj]] at herr
    have scaled := mul_le_mul_of_nonneg_left herr hpR.le
    have hEq : (p : ℝ) * (lift p u j - (a j : ℝ) / (q j : ℕ)) =
        u - centre p (q j) (a j) j := by
      unfold lift centre
      field_simp
      ring
    refine ⟨hlo, hhi, hpd, ?_⟩
    rw [← hEq, abs_mul, abs_of_pos hpR, mul_div_assoc]
    exact scaled
  have splitBound (s : Finset ℕ) (hs : s ⊆ hits) {L D : ℕ} (hL : 0 < L) (hD : 0 < D)
      (hLD : ∀ j ∈ s, L ≤ q j ∧ q j ≤ D) :
      (s.card : ℝ) ≤ 2 * ((D : ℝ) ^ 2 * ((p : ℝ) * width / L)) + 2 := by
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    let C := (D : ℝ) ^ 2
    let R := (p : ℝ) * width / (L : ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hrange (j : ℕ) (hj : j ∈ s) :
        C * centre p (q j) (a j) j ∈ Set.Icc (C * (u - R)) (C * (u + R)) := by
      have h := (props j (hs hj)).2.2.2.trans
        (div_le_div_of_nonneg_left (mul_nonneg hpR.le hw) hLR
          (by exact_mod_cast (hLD j hj).1))
      obtain ⟨hl, hh⟩ := abs_le.mp h
      exact ⟨mul_le_mul_of_nonneg_left (by linarith) hC.le,
        mul_le_mul_of_nonneg_left (by linarith) hC.le⟩
    have hsep (j : ℕ) (hj : j ∈ s) (k : ℕ) (hk : k ∈ s) (hne : j ≠ k) :
        1 ≤ |C * centre p (q j) (a j) j - C * centre p (q k) (a k) k| := by
      obtain ⟨hqj, _, hnj, _⟩ := props j (hs hj)
      obtain ⟨hqk, _, hnk, _⟩ := props k (hs hk)
      have hdj : (q j : ℝ) ≤ D := by exact_mod_cast (hLD j hj).2
      have hdk : (q k : ℝ) ≤ D := by exact_mod_cast (hLD k hk).2
      have hqjR : (0 : ℝ) < q j := by exact_mod_cast hqj
      have hqkR : (0 : ℝ) < q k := by exact_mod_cast hqk
      have hdist := centreSpacing hp (mem_range.mp (mem_filter.mp (hs hj)).1)
        (mem_range.mp (mem_filter.mp (hs hk)).1) hne hqj hqk hnj hnk (a := a j) (b := a k)
      have hProd : (q j : ℝ) * (q k : ℝ) ≤ C := by
        dsimp [C]
        rw [pow_two]
        exact mul_le_mul hdj hdk hqkR.le hDR.le
      have h1 : 1 / C ≤ |centre p (q j) (a j) j - centre p (q k) (a k) k| :=
        (div_le_div_of_nonneg_left zero_le_one (mul_pos hqjR hqkR) hProd).trans hdist
      rw [← mul_sub, abs_mul, abs_of_pos hC]
      convert mul_le_mul_of_nonneg_left h1 hC.le using 1
      field_simp
    have hEnds : C * (u - R) ≤ C * (u + R) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    have h := separatedCard (fun j => C * centre p (q j) (a j) j) hEnds hrange hsep
    convert h using 1
    dsimp [C, R]
    ring
  let lo := hits.filter (fun j => q j ≤ Q)
  let hi := hits.filter (fun j => ¬ q j ≤ Q)
  have hlo := splitBound lo (filter_subset _ _) (L := 1) (D := Q) (by omega) hQ
    (fun j hj => ⟨(props j (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩)
  have hhi := splitBound hi (filter_subset _ _) (L := Q) (D := B) hQ (hQ.trans_le hQB)
    (fun j hj => ⟨(Nat.lt_of_not_ge (mem_filter.mp hj).2).le, (props j (mem_filter.mp hj).1).2.1⟩)
  have hCards : lo.card + hi.card = hits.card := card_filter_add_card_filter_not _
  have hCardsR : (lo.card : ℝ) + (hi.card : ℝ) = (hits.card : ℝ) := by exact_mod_cast hCards
  change (hits.card : ℝ) ≤ _
  rw [← hCardsR]
  rw [Nat.cast_one, div_one] at hlo
  linarith only [hlo, hhi, show 2 * ((Q : ℝ) ^ 2 * ((p : ℝ) * width)) + 2 +
    (2 * ((B : ℝ) ^ 2 * ((p : ℝ) * width / Q)) + 2) =
      4 + 2 * (p : ℝ) * width * ((Q : ℝ) ^ 2 + (B : ℝ) ^ 2 / Q) by ring]

/-- Partition the unit interval into the `d` affine lifts of the unit interval. -/
theorem integralLifts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (g : ℝ → E)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    (∫ t in (0 : ℝ)..1, g t) = (d : ℝ)⁻¹ •
      ∑ j ∈ range d, ∫ u in (0 : ℝ)..1, g ((u + (j : ℝ)) / d) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / d) (n := d) (f := g) (μ := volume)
    (fun j _ => hg _ _)
  simp only [Nat.cast_zero, zero_div, div_self hdR] at hsplit
  rw [← hsplit, smul_sum]
  apply sum_congr rfl
  intro j _
  have hlift := intervalIntegral.inv_smul_integral_comp_add_div
    (a := (0 : ℝ) + j) (b := (1 : ℝ) + j) (f := g) (d : ℝ) 0
  rw [← intervalIntegral.integral_comp_add_right] at hlift
  simpa only [zero_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using hlift.symm


theorem phasePow (x : ℝ) (j : ℕ) : phase (x * (j : ℝ)) = phase x ^ j := by
  induction j with
  | zero => simpa using phase_nat 0
  | succ j ih => simp only [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

theorem phaseSumZero {p n : ℕ} (hp : 0 < p) (hn : ¬ p ∣ n) :
    (∑ j ∈ range p, phase ((-(n : ℝ) / p) * (j : ℝ))) = 0 := by
  let x := -(n : ℝ) / p
  let z := phase x
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have harg : x + (n : ℝ) / p = 0 := by simp [x, neg_div]
  have hunit : (1 : ℂ) = z * phase ((n : ℝ) / p) := by
    change 1 = phase x * phase ((n : ℝ) / p)
    rw [← phase_add, harg]
    simpa using (phase_nat 0).symm
  have hzne : z ≠ 1 := by
    intro hz
    rw [hz, one_mul] at hunit
    apply hn
    apply (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp.ne').mp
    convert hunit.symm using 1
    unfold phase
    congr 1
    push_cast
    ring
  have hzpow : z ^ p = 1 := by
    dsimp only [z]
    rw [← phasePow, show x * (p : ℝ) = -(n : ℝ) by dsimp [x]; field_simp]
    have h := phase_add (-(n : ℝ)) n
    rw [neg_add_cancel, show phase (0 : ℝ) = 1 by simpa using phase_nat 0, phase_nat, mul_one] at h
    exact h.symm
  change (∑ j ∈ range p, phase (x * (j : ℝ))) = 0
  simp only [phasePow, ← show z = phase x from rfl]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hzpow, sub_self])).resolve_right (sub_ne_zero.mpr hzne)

def liftWeight (p n B : ℕ) (width u : ℝ) (j : ℕ) : ℂ :=
  (arcs B width)ᶜ.indicator (fun _ => phase ((-(n : ℝ) / p) * (j : ℝ))) (lift p u j)

/-- A full set of lifts cancels as a geometric sum. Otherwise all hits have
denominators coprime to the dilation, and the separated-center bound applies. -/
theorem signedLiftBound {p n B Q : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ n)
    (hQ : 0 < Q) (hQB : Q ≤ B) {width u : ℝ} (hw : 0 ≤ width) (hwlt : width < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑ j ∈ range p, liftWeight p n B width u j‖ ≤
      4 + 2 * (p : ℝ) * width * ((Q : ℝ) ^ 2 + (B : ℝ) ^ 2 / Q) := by
  let w (j : ℕ) := phase ((-(n : ℝ) / p) * (j : ℝ))
  by_cases hd : ∃ (j q a : ℕ), j ∈ range p ∧ 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧
      a.Coprime q ∧ |lift p u j - (a : ℝ) / q| ≤ width / q ∧ p ∣ q
  · obtain ⟨j, q, a, _, hq, hB, _, ha, herr, r, rfl⟩ := hd
    have hr : 0 < r := by by_contra h; interval_cases r; simp at hq
    have hall := fullLifts hp hr hB ha hw hwlt hu (by simpa only [Nat.cast_mul] using herr)
    have hzero : (∑ j ∈ range p, liftWeight p n B width u j) = 0 := by
      apply sum_eq_zero
      intro k hk
      exact Set.indicator_of_notMem (by simpa using hall k hk) _
    rw [hzero, norm_zero]
    positivity
  · have hcount := liftCount hp hQ hQB hw (u := u) (fun j hj q a hq hb ha hc hw' hdiv =>
      hd ⟨j, q, a, hj, hq, hb, ha, hc, hw', hdiv⟩)
    let hits := (range p).filter (fun j => lift p u j ∈ arcs B width)
    have hSum : (∑ j ∈ range p, liftWeight p n B width u j) + ∑ j ∈ hits, w j = 0 := by
      rw [show (∑ j ∈ range p, liftWeight p n B width u j) =
        ∑ j ∈ (range p).filter (fun j => ¬ lift p u j ∈ arcs B width), w j by
          rw [sum_filter]
          exact sum_congr rfl fun j _ => by
            by_cases hj : lift p u j ∈ arcs B width <;> simp [liftWeight, w, hj]]
      rw [add_comm]
      unfold hits
      rw [sum_filter_add_sum_filter_not]
      exact phaseSumZero hp.pos hnd
    rw [eq_neg_of_add_eq_zero_left hSum, norm_neg]
    exact (norm_sum_le _ _).trans (by simpa [w] using hcount)

theorem wide_eq_arcs (n B H : ℕ) : wide n B H = arcs B ((H : ℝ) / n) := by
  unfold wide arcs
  simp only [div_div, mul_comm (n : ℝ)]

end

end Conjectures.Goldbach.Type2SignedPrimeArcs_aux

namespace Conjectures.Goldbach

open Type2SignedPrimeArcs_aux

set_option maxHeartbeats 1500000 in
/-- A signed estimate for every prime dilation that does not divide the target,
including primes below the wide-arc denominator cutoff. -/
theorem Type2SignedPrimeArcs {n B H p Q : ℕ} (hn : 0 < n) (hH : H < n)
    (hp : p.Prime) (hnd : ¬ p ∣ n) (hQ : 0 < Q) (hQB : Q ≤ B)
    (f : ℝ → ℂ) (hf : Continuous f) (hper : Function.Periodic f 1) :
    ‖∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
      (fun x => f ((p : ℝ) * x) * phase (-(n : ℝ) * x)) t‖ ≤
      (4 / (p : ℝ) + 2 * ((H : ℝ) / n) * ((Q : ℝ) ^ 2 + (B : ℝ) ^ 2 / Q)) *
        (∫ u in (0 : ℝ)..1, ‖f u‖) := by
  let width : ℝ := (H : ℝ) / n
  let C : ℝ := 4 + 2 * (p : ℝ) * width * ((Q : ℝ) ^ 2 + (B : ℝ) ^ 2 / Q)
  let g (t : ℝ) := (wide n B H)ᶜ.indicator
    (fun x => f ((p : ℝ) * x) * phase (-(n : ℝ) * x)) t
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 ≤ width := by dsimp [width]; positivity
  have hwlt : width < 1 := (div_lt_one hnR).mpr (by exact_mod_cast hH)
  have hMeas : MeasurableSet (wide n B H)ᶜ := (wide_measurable n B H).compl
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hcont : Continuous (fun x : ℝ => f ((p : ℝ) * x) * phase (-(n : ℝ) * x)) := by
      unfold phase
      fun_prop
    have hI := hcont.intervalIntegrable (μ := volume) a b
    exact ⟨hI.1.indicator hMeas, hI.2.indicator hMeas⟩
  let term (j : ℕ) (u : ℝ) := g (lift p u j)
  have hterm (j : ℕ) : IntervalIntegrable (term j) volume 0 1 := by
    have hLift : Continuous (fun u => lift p u j) := by unfold lift; fun_prop
    have hcont : Continuous (fun u => f ((p : ℝ) * lift p u j) *
        phase (-(n : ℝ) * lift p u j)) := by unfold phase; fun_prop
    have hI := hcont.intervalIntegrable (μ := volume) 0 1
    have hs : MeasurableSet ((fun u => lift p u j) ⁻¹' (wide n B H)ᶜ) :=
      hLift.measurable hMeas
    have heq : term j = ((fun u => lift p u j) ⁻¹' (wide n B H)ᶜ).indicator
        (fun u => f ((p : ℝ) * lift p u j) * phase (-(n : ℝ) * lift p u j)) := by
      funext u
      change g (lift p u j) = _
      unfold g
      by_cases hm : lift p u j ∈ (wide n B H)ᶜ
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem
          (show u ∈ (fun x => lift p x j) ⁻¹' (wide n B H)ᶜ from hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem
          (show u ∉ (fun x => lift p x j) ⁻¹' (wide n B H)ᶜ from hm)]
    rw [heq]
    exact ⟨hI.1.indicator hs, hI.2.indicator hs⟩
  have hPoint (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
      ‖∑ j ∈ range p, term j u‖ ≤ C * ‖f u‖ := by
    have hEntry (j : ℕ) : term j u =
        (f u * phase ((-(n : ℝ) / p) * u)) * liftWeight p n B width u j := by
      have hEq : (p : ℝ) * lift p u j = u + (j : ℝ) := by unfold lift; field_simp
      have hpj : f ((p : ℝ) * lift p u j) = f u := by rw [hEq]; simpa using hper.nsmul j u
      have hArg : -(n : ℝ) * lift p u j =
          (-(n : ℝ) / p) * u + (-(n : ℝ) / p) * (j : ℝ) := by
        unfold lift
        ring
      unfold term g liftWeight
      rw [wide_eq_arcs]
      by_cases hm : lift p u j ∈ (arcs B width)ᶜ
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hpj, hArg, phase_add, mul_assoc]
      · have hm' : lift p u j ∉ (arcs B ((H : ℝ) / n))ᶜ := hm
        simp only [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm', mul_zero]
    simp only [hEntry, ← mul_sum, norm_mul, norm_phase', mul_one]
    exact (mul_le_mul_of_nonneg_left (signedLiftBound hp hnd hQ hQB hw hwlt hu)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsumInt : IntervalIntegrable (fun u => ∑ j ∈ range p, term j u) volume 0 1 := by
    have hsum : (fun u => ∑ j ∈ range p, term j u) = ∑ j ∈ range p, term j := by
      funext u
      rw [Finset.sum_apply]
    rw [hsum]
    exact IntervalIntegrable.sum (range p) (fun j _ => hterm j)
  have hEst : ‖∫ u in (0 : ℝ)..1, ∑ j ∈ range p, term j u‖ ≤
      C * ∫ u in (0 : ℝ)..1, ‖f u‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one hsumInt.norm
      ((hf.norm.intervalIntegrable 0 1).const_mul C) hPoint
  change ‖∫ t in (0 : ℝ)..1, g t‖ ≤ _
  rw [integralLifts hp.pos g hg]
  change ‖(p : ℝ)⁻¹ • (∑ j ∈ range p, ∫ u in (0 : ℝ)..1, term j u)‖ ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hterm j), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpR.le)]
  refine (mul_le_mul_of_nonneg_left hEst (inv_nonneg.mpr hpR.le)).trans_eq ?_
  dsimp only [C, width]
  field_simp

end Conjectures.Goldbach
