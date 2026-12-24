import Conjectures.Kourovka.OddClassSpectrum.Core
import Conjectures.Kourovka.OddClassSpectrum.Upper.Analytic
import Conjectures.Kourovka.OddClassSpectrum.Upper.Block11D
import Conjectures.Kourovka.OddClassSpectrum.Upper.Lib01
import Conjectures.Kourovka.OddClassSpectrum.Upper.Lib02
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain01
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain02
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain03
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain04
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain05
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain06
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain07
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain08
import Conjectures.Kourovka.OddClassSpectrum.Upper.Chain09

namespace OddSpectrum.Upper

section PrimalityWheel

theorem goodPrime_prime {q : ℕ} (h : goodPrime primeBase q = true) : q.Prime := by
  unfold goodPrime at h
  simp only [Bool.and_eq_true] at h
  have hlo : 25001 ≤ q := Nat.le_of_ble_eq_true h.1.1
  have hhi : q ≤ 624999999 := Nat.le_of_ble_eq_true h.1.2
  have hgcd : Nat.gcd q (primeBase % q) = 1 := Nat.eq_of_beq_eq_true h.2
  exact OddSpectrum.prime_of_gcd_ge_two (B := 25000) (G := primeBase)
    (by omega) (by omega) primeBase_covers hgcd

end PrimalityWheel

section WordLossBounds

private def checkWordLossBLe (L : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    Nat.ble (16 * wordLossB (wordLossEntry (wordLossTable L) k)) (baseB0 L) &&
      checkWordLossBLe L k

private lemma checkWordLossBLe_spec {L n : ℕ} (h : checkWordLossBLe L n = true) :
    ∀ wid : ℕ, wid < n →
      16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ baseB0 L := by
  induction n with
  | zero => intro wid hw; omega
  | succ k ih =>
    simp only [checkWordLossBLe, Bool.and_eq_true] at h
    intro wid hw
    by_cases heq : wid = k
    · subst heq
      exact Nat.le_of_ble_eq_true h.1
    · exact ih h.2 wid (by omega)

private theorem wordLossB_le_baseB0_all :
    checkWordLossBLe 5 49 = true ∧ checkWordLossBLe 6 148 = true ∧
    checkWordLossBLe 7 72 = true ∧ checkWordLossBLe 8 166 = true ∧
    checkWordLossBLe 9 45 = true ∧ checkWordLossBLe 10 12 = true := by
  decide +kernel

private lemma wordLossB_le_closedAB {L mode wid : ℕ}
    (hL5 : 5 ≤ L) (hL10 : L ≤ 10) (hwid : wid < wordCount L) :
    16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 := by
  have hbase : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ baseB0 L := by
    have hall := wordLossB_le_baseB0_all
    match L with
    | 5 => exact checkWordLossBLe_spec hall.1 wid hwid
    | 6 => exact checkWordLossBLe_spec hall.2.1 wid hwid
    | 7 => exact checkWordLossBLe_spec hall.2.2.1 wid hwid
    | 8 => exact checkWordLossBLe_spec hall.2.2.2.1 wid hwid
    | 9 => exact checkWordLossBLe_spec hall.2.2.2.2.1 wid hwid
    | 10 => exact checkWordLossBLe_spec hall.2.2.2.2.2 wid hwid
    | 0 | 1 | 2 | 3 | 4 | _ + 11 => omega
  have hcl : baseB0 L ≤ (closedAB L mode).2.1 := by
    unfold closedAB
    dsimp only
    omega
  exact le_trans hbase hcl

end WordLossBounds

section BoxSoundness

private def stepGap (a b x y i j m e : ℤ) : ℤ :=
  (m - e) * a + e * b + 32 * (m - e) * m -
    ((m - e) * x + e * y + 16 * (m * i + (m - e) * j))

private lemma stepOk_ratio_interp {a b x y I j l h hi m d e : ℕ}
    (hlh : l ≤ h) (hh : h ≤ 999) (hm_hi : m ≤ hi)
    (hlo_e : l * m ≤ 1000 * e) (hhi_e : 1000 * e ≤ h * m)
    (he_m : e ≤ m) (hd : d = m - e)
    (hs1 : stepOk a b x y I j 1000 l hi = true)
    (hs2 : stepOk a b x y I j 1000 h hi = true) :
    d * a + e * b + 32 * d * m ≤ d * x + e * y + 16 * (m * I + d * j) := by
  have h1 : (1000 - l) * a + l * b + 32 * (1000 - l) * hi ≤
      (1000 - l) * x + l * y + 16 * (1000 * I + (1000 - l) * j) :=
    Nat.le_of_ble_eq_true hs1
  have h2 : (1000 - h) * a + h * b + 32 * (1000 - h) * hi ≤
      (1000 - h) * x + h * y + 16 * (1000 * I + (1000 - h) * j) :=
    Nat.le_of_ble_eq_true hs2
  have hdm : 32 * d * m ≤ 32 * d * hi := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left d hm_hi)
  suffices hmain : d * a + e * b + 32 * d * hi ≤ d * x + e * y + 16 * (m * I + d * j) by
    omega
  have hl1000 : l ≤ 1000 := by omega
  have hh1000 : h ≤ 1000 := by omega
  have hz1 : ((1000 : ℤ) - l) * a + l * b + 32 * (1000 - l) * hi -
      ((1000 - l) * x + l * y + 16 * (1000 * I + (1000 - l) * j)) ≤ 0 := by
    zify [hl1000] at h1
    linarith
  have hz2 : ((1000 : ℤ) - h) * a + h * b + 32 * (1000 - h) * hi -
      ((1000 - h) * x + h * y + 16 * (1000 * I + (1000 - h) * j)) ≤ 0 := by
    zify [hh1000] at h2
    linarith
  suffices hzm : ((m : ℤ) - e) * a + e * b + 32 * (m - e) * hi -
      ((m - e) * x + e * y + 16 * (m * I + (m - e) * j)) ≤ 0 by
    have hdz : (d : ℤ) = (m : ℤ) - (e : ℤ) := by
      rw [hd]
      exact Nat.cast_sub he_m
    zify
    rw [hdz]
    linarith
  set E1 : ℤ := ((1000 : ℤ) - l) * a + l * b + 32 * (1000 - l) * hi -
      ((1000 - l) * x + l * y + 16 * (1000 * I + (1000 - l) * j))
  set E2 : ℤ := ((1000 : ℤ) - h) * a + h * b + 32 * (1000 - h) * hi -
      ((1000 - h) * x + h * y + 16 * (1000 * I + (1000 - h) * j))
  set Em : ℤ := ((m : ℤ) - e) * a + e * b + 32 * (m - e) * hi -
      ((m - e) * x + e * y + 16 * (m * I + (m - e) * j))
  by_cases heq : l = h
  · subst heq
    have h1000e : 1000 * (e : ℤ) = (l : ℤ) * m := by
      have : 1000 * e = l * m := by omega
      exact_mod_cast this
    have hid : 1000 * Em = (m : ℤ) * E1 := by
      dsimp only [Em, E1]
      linear_combination (-(a : ℤ) + b - 32 * hi + x - y + 16 * j) * h1000e
    have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · have hlt : (l : ℤ) < (h : ℤ) := by exact_mod_cast (show l < h by omega)
    have hα : (0 : ℤ) ≤ 1000 * (e : ℤ) - (l : ℤ) * m := by
      have : l * m ≤ 1000 * e := hlo_e
      zify at this
      linarith
    have hβ : (0 : ℤ) ≤ (h : ℤ) * m - 1000 * (e : ℤ) := by
      have : 1000 * e ≤ h * m := hhi_e
      zify at this
      linarith
    have hid : 1000 * ((h : ℤ) - l) * Em =
        ((h : ℤ) * m - 1000 * e) * E1 + (1000 * e - l * m) * E2 := by
      dsimp only [Em, E1, E2]
      ring
    nlinarith

private lemma stepGap_of_stepOk_diag {a b x y I j m e : ℕ} (he : e ≤ m)
    (hs : stepOk a b x y I j m e m = true) :
    stepGap a b x y I j m e ≤ 0 := by
  have h := Nat.le_of_ble_eq_true hs
  zify [he] at h
  unfold stepGap
  linarith

private lemma stepGap_quad_m {a b x y i j lo hi m e : ℤ}
    (hlo : lo ≤ m) (hhi : m ≤ hi)
    (h1 : stepGap a b x y i j lo e ≤ 0) (h2 : stepGap a b x y i j hi e ≤ 0) :
    stepGap a b x y i j m e ≤ 0 := by
  by_cases heq : lo = hi
  · have hm : m = lo := by linarith
    rw [hm]
    exact h1
  · have hlt : 0 < hi - lo := by omega
    have hid : (hi - lo) * stepGap a b x y i j m e + 32 * (hi - lo) * (m - lo) * (hi - m) =
        (hi - m) * stepGap a b x y i j lo e + (m - lo) * stepGap a b x y i j hi e := by
      unfold stepGap
      ring
    have hquad : 0 ≤ 32 * (hi - lo) * (m - lo) * (hi - m) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hrhs : (hi - m) * stepGap a b x y i j lo e + (m - lo) * stepGap a b x y i j hi e ≤ 0 := by
      nlinarith
    nlinarith

private lemma stepGap_lin_e {a b x y i j m e0 e1 e : ℤ}
    (hlo : e0 ≤ e) (hhi : e ≤ e1)
    (h1 : stepGap a b x y i j m e0 ≤ 0) (h2 : stepGap a b x y i j m e1 ≤ 0) :
    stepGap a b x y i j m e ≤ 0 := by
  by_cases heq : e0 = e1
  · have he : e = e0 := by linarith
    rw [he]
    exact h1
  · have hlt : 0 < e1 - e0 := by omega
    have hid : (e1 - e0) * stepGap a b x y i j m e =
        (e1 - e) * stepGap a b x y i j m e0 + (e - e0) * stepGap a b x y i j m e1 := by
      unfold stepGap
      ring
    nlinarith

private lemma stepOk_band_interp {a b x y I j lo hi l m d e f : ℕ}
    (hlo_m : lo ≤ m) (hm_hi : m ≤ hi)
    (h9l : 9 * l + 1 ≤ lo) (hf1 : 1 ≤ f) (hfl : f ≤ l)
    (he : e = 8 * f) (hd : d = m - e)
    (h00 : stepOk a b x y I j lo 8 lo = true)
    (h01 : stepOk a b x y I j lo (8 * l) lo = true)
    (h10 : stepOk a b x y I j hi 8 hi = true)
    (h11 : stepOk a b x y I j hi (8 * l) hi = true) :
    d * a + e * b + 32 * d * m ≤ d * x + e * y + 16 * (m * I + d * j) := by
  have h8lo : 8 ≤ lo := by omega
  have h8llo : 8 * l ≤ lo := by omega
  have h8hi : 8 ≤ hi := by omega
  have h8lhi : 8 * l ≤ hi := by omega
  have g00 : stepGap a b x y I j lo 8 ≤ 0 := by
    simpa using stepGap_of_stepOk_diag h8lo h00
  have g01 : stepGap a b x y I j lo (8 * l) ≤ 0 := by
    simpa using stepGap_of_stepOk_diag h8llo h01
  have g10 : stepGap a b x y I j hi 8 ≤ 0 := by
    simpa using stepGap_of_stepOk_diag h8hi h10
  have g11 : stepGap a b x y I j hi (8 * l) ≤ 0 := by
    simpa using stepGap_of_stepOk_diag h8lhi h11
  have gm0 : stepGap a b x y I j m 8 ≤ 0 :=
    stepGap_quad_m (by exact_mod_cast hlo_m) (by exact_mod_cast hm_hi) g00 g10
  have gm1 : stepGap a b x y I j m (8 * l) ≤ 0 :=
    stepGap_quad_m (by exact_mod_cast hlo_m) (by exact_mod_cast hm_hi) g01 g11
  have gme : stepGap a b x y I j m e ≤ 0 :=
    stepGap_lin_e (by omega) (by omega) gm0 gm1
  have hem : e ≤ m := by omega
  have hdz : (d : ℤ) = (m : ℤ) - (e : ℤ) := by
    rw [hd]
    exact Nat.cast_sub hem
  zify
  rw [hdz]
  unfold stepGap at gme
  linarith

private lemma rect_interval_of_row {Q : ℕ → Prop} {m d e A B I J : ℕ}
    (hm_pos : 0 < m) (hd_pos : 0 < d) (hcop : Nat.Coprime m d)
    (hdI : d ≤ I) (hmJ : m ≤ J)
    (hrow : ∀ i ≤ I, ∀ j ≤ J, Q (d * A + e * B + 16 * (m * i + d * j))) :
    ∀ u : ℕ, d * A + e * B + 16 * (m * d) ≤ u →
      u + 16 * (m * d) ≤ d * A + e * B + 16 * (m * I + d * J) →
      u % 16 = (d * A + e * B) % 16 → Q u := by
  intro u hlo hhi hmod
  set base := d * A + e * B
  have h16 : (u - base) % 16 = 0 := by omega
  set v := (u - base) / 16
  have hu : u = base + 16 * v := by omega
  have hv_lo : m * d ≤ v := by omega
  have hv_hi : v + m * d ≤ m * I + d * J := by omega
  obtain ⟨i, j, hi, hj, heq⟩ :=
    OddSpectrum.rect_cover_closed hm_pos hd_pos hcop hdI hmJ hv_lo hv_hi
  rw [hu, ← heq]
  exact hrow i hi j hj

private lemma row_mod16_eq {seg d e x y z t : ℕ}
    (hxz : x % 16 = z % 16)
    (hyt : if seg = 0 then x % 16 = y % 16 ∧ z % 16 = t % 16
           else y % 2 = 1 ∧ t % 2 = 1 ∧ e % 8 = 0) :
    (d * x + e * y) % 16 = (d * z + e * t) % 16 := by
  by_cases hs : seg = 0
  · rw [ite_eq_left hs] at hyt
    have hyz : y % 16 = t % 16 := by omega
    rw [Nat.add_mod, Nat.add_mod (d * z), Nat.mul_mod d x, Nat.mul_mod d z,
      Nat.mul_mod e y, Nat.mul_mod e t, hxz, hyz]
  · rw [ite_eq_right hs] at hyt
    rcases hyt with ⟨hy, ht, he8⟩
    have hey : (e * y) % 16 = (e * t) % 16 := by
      have heq : e = 8 * (e / 8) := by omega
      have hyq : y = 2 * (y / 2) + 1 := by omega
      have htq : t = 2 * (t / 2) + 1 := by omega
      have h1 : e * y = 16 * ((e / 8) * (y / 2)) + 8 * (e / 8) := by
        conv_lhs => rw [heq, hyq]
        ring
      have h2 : e * t = 16 * ((e / 8) * (t / 2)) + 8 * (e / 8) := by
        conv_lhs => rw [heq, htq]
        ring
      omega
    have hdx : (d * x) % 16 = (d * z) % 16 := by
      rw [Nat.mul_mod d x, Nat.mul_mod d z, hxz]
    rw [Nat.add_mod, Nat.add_mod (d * z), hdx, hey]

private lemma checkBoxInterior_end {seg L lo hi l h I z t a b wordSeq n : ℕ}
    (hc : checkBoxInterior seg L lo hi l h I z t a b wordSeq n = true) (hn : 1 ≤ n) :
    t % 2 = 1 ∧ (seg = 0 → z % 16 = t % 16) := by
  induction n generalizing a b wordSeq with
  | zero => omega
  | succ k ih =>
    unfold checkBoxInterior at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hy2⟩, hseg0⟩, _⟩, hnext⟩
    cases k with
    | zero =>
      unfold checkBoxInterior at hnext
      simp only [Bool.and_eq_true] at hnext
      have hx : (rowFromWord seg L (Nat.land wordSeq 65535)).1 = z :=
        Nat.eq_of_beq_eq_true hnext.1.2
      have hy : (rowFromWord seg L (Nat.land wordSeq 65535)).2.1 = t :=
        Nat.eq_of_beq_eq_true hnext.2
      refine ⟨?_, ?_⟩
      · rw [← hy]
        exact Nat.eq_of_beq_eq_true hy2
      · intro hs
        subst hs
        change Nat.beq ((rowFromWord 0 L (Nat.land wordSeq 65535)).1 % 16)
          ((rowFromWord 0 L (Nat.land wordSeq 65535)).2.1 % 16) = true at hseg0
        rw [← hx, ← hy]
        exact Nat.eq_of_beq_eq_true hseg0
    | succ m =>
      exact ih hnext (by omega)

private lemma checkBoxInterior_first {seg L lo hi l h I z t a b wordSeq n : ℕ}
    (hc : checkBoxInterior seg L lo hi l h I z t a b wordSeq n = true) (hn : 1 ≤ n) :
    let r0 := rowFromWord seg L (Nat.land wordSeq 65535)
    hi ≤ r0.2.2.1 ∧ r0.1 % 16 = z % 16 ∧ r0.2.1 % 2 = 1 ∧
      (seg = 0 → r0.1 % 16 = r0.2.1 % 16) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold checkBoxInterior at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hhj⟩, hxz⟩, hy2⟩, hseg0⟩, _⟩, _⟩
    refine ⟨Nat.le_of_ble_eq_true hhj, Nat.eq_of_beq_eq_true hxz,
      Nat.eq_of_beq_eq_true hy2, ?_⟩
    intro hs
    subst hs
    change Nat.beq ((rowFromWord 0 L (Nat.land wordSeq 65535)).1 % 16)
      ((rowFromWord 0 L (Nat.land wordSeq 65535)).2.1 % 16) = true at hseg0
    exact Nat.eq_of_beq_eq_true hseg0

private lemma checkBoxInterior_cover {Q : ℕ → Prop}
    {seg L lo hi l h I z t a b wordSeq n m d e : ℕ}
    (hc : checkBoxInterior seg L lo hi l h I z t a b wordSeq n = true)
    (hend : t % 2 = 1 ∧ (seg = 0 → z % 16 = t % 16))
    (he8 : seg ≠ 0 → e % 8 = 0)
    (hstep : ∀ a' b' x y j : ℕ,
      (if Nat.beq seg 3 then
        stepOk a' b' x y I j lo 8 lo && stepOk a' b' x y I j lo (8 * l) lo &&
        stepOk a' b' x y I j hi 8 hi && stepOk a' b' x y I j hi (8 * l) hi
       else
        stepOk a' b' x y I j 1000 l hi && stepOk a' b' x y I j 1000 h hi) = true →
      d * a' + e * b' + 32 * d * m ≤ d * x + e * y + 16 * (m * I + d * j))
    (hrow : ∀ entry : ℕ,
      let r := rowFromWord seg L entry
      r.2.2.2 = true → hi ≤ r.2.2.1 →
      ∀ u : ℕ, d * r.1 + e * r.2.1 + 16 * (m * d) ≤ u →
        u + 16 * (m * d) ≤ d * r.1 + e * r.2.1 + 16 * (m * I + d * r.2.2.1) →
        u % 16 = (d * r.1 + e * r.2.1) % 16 → Q u) :
    ∀ u : ℕ, d * z + e * t + 16 * (m * d) ≤ u → u < d * a + e * b + 16 * (m * d) →
      u % 16 = (d * z + e * t) % 16 → Q u := by
  induction n generalizing a b wordSeq with
  | zero =>
    unfold checkBoxInterior at hc
    simp only [Bool.and_eq_true] at hc
    have ha : a = z := Nat.eq_of_beq_eq_true hc.1.2
    have hb : b = t := Nat.eq_of_beq_eq_true hc.2
    subst ha; subst hb
    intro u hlo hhi _
    omega
  | succ k ih =>
    unfold checkBoxInterior at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hokW, _⟩, _⟩, hhj⟩, hxz⟩, hy2⟩, hseg0⟩, hokStep⟩, hnext⟩
    let entry := Nat.land wordSeq 65535
    have hhj' : hi ≤ (rowFromWord seg L entry).2.2.1 := Nat.le_of_ble_eq_true hhj
    have hxz' : (rowFromWord seg L entry).1 % 16 = z % 16 := Nat.eq_of_beq_eq_true hxz
    have hy2' : (rowFromWord seg L entry).2.1 % 2 = 1 := Nat.eq_of_beq_eq_true hy2
    have hgap : d * a + e * b + 32 * d * m ≤
        d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1 +
          16 * (m * I + d * (rowFromWord seg L entry).2.2.1) :=
      hstep a b (rowFromWord seg L entry).1 (rowFromWord seg L entry).2.1
        (rowFromWord seg L entry).2.2.1 hokStep
    have hmod_r : (d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1) % 16 =
        (d * z + e * t) % 16 := by
      refine row_mod16_eq (seg := seg) hxz' ?_
      by_cases hs : seg = 0
      · rw [ite_eq_left hs]
        subst hs
        change Nat.beq ((rowFromWord 0 L entry).1 % 16) ((rowFromWord 0 L entry).2.1 % 16) = true at hseg0
        exact ⟨Nat.eq_of_beq_eq_true hseg0, hend.2 rfl⟩
      · rw [ite_eq_right hs]
        exact ⟨hy2', hend.1, he8 hs⟩
    intro u hlo hhi hmod
    by_cases hlt : u < d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1 + 16 * (m * d)
    · exact ih hnext u hlo hlt hmod
    · have hmul : 32 * d * m = 16 * (m * d) + 16 * (m * d) := by ring
      have hu_lo : d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1 + 16 * (m * d) ≤ u := by
        omega
      have hu_hi : u + 16 * (m * d) ≤
          d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1 +
            16 * (m * I + d * (rowFromWord seg L entry).2.2.1) := by
        omega
      have hu_mod : u % 16 = (d * (rowFromWord seg L entry).1 + e * (rowFromWord seg L entry).2.1) % 16 := by
        omega
      exact hrow entry hokW hhj' u hu_lo hu_hi hu_mod

private lemma checkBox_cover {Q : ℕ → Prop}
    {seg bankTbl tblIdx L nrows wordSeq m d e : ℕ}
    (hbox : checkBox seg bankTbl tblIdx L nrows wordSeq = true)
    (hde : d + e = m)
    (he8 : seg ≠ 0 → e % 8 = 0)
    (hstep : ∀ a' b' x y j : ℕ,
      let spec := getRow bankTbl tblIdx
      let lo := Nat.land spec 16777215
      let hi := getN spec 24 16777215
      let l := getN spec 48 4095
      let h := getN spec 60 4095
      let I := 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L
      (if Nat.beq seg 3 then
        stepOk a' b' x y I j lo 8 lo && stepOk a' b' x y I j lo (8 * l) lo &&
        stepOk a' b' x y I j hi 8 hi && stepOk a' b' x y I j hi (8 * l) hi
       else
        stepOk a' b' x y I j 1000 l hi && stepOk a' b' x y I j 1000 h hi) = true →
      d * a' + e * b' + 32 * d * m ≤ d * x + e * y + 16 * (m * I + d * j))
    (hrow : ∀ entry : ℕ,
      let r := rowFromWord seg L entry
      let hi := getN (getRow bankTbl tblIdx) 24 16777215
      let I := 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L
      r.2.2.2 = true → hi ≤ r.2.2.1 →
      ∀ u : ℕ, d * r.1 + e * r.2.1 + 16 * (m * d) ≤ u →
        u + 16 * (m * d) ≤ d * r.1 + e * r.2.1 + 16 * (m * I + d * r.2.2.1) →
        u % 16 = (d * r.1 + e * r.2.1) % 16 → Q u) :
    ∀ u : ℕ, zMin (getRow bankTbl tblIdx) m d e ≤ u →
      u ≤ zMax (getRow bankTbl tblIdx) m d e →
      u % 16 = zMin (getRow bankTbl tblIdx) m d e % 16 → Q u := by
  unfold checkBox at hbox
  simp only [Bool.and_eq_true] at hbox
  rcases hbox with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnr⟩, hok0⟩, _⟩, hp_eq⟩, hq_eq⟩, _⟩, hint⟩
  let spec := getRow bankTbl tblIdx
  let p := getN spec 72 mask48
  let q := getN spec 120 mask48
  let z := getN spec 168 mask48
  let t := getN spec 216 mask48
  let I := 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L
  let entry0 := Nat.land wordSeq 65535
  let r0 := rowFromWord seg L entry0
  have hnr' : 1 ≤ nrows := Nat.le_of_ble_eq_true hnr
  have hp' : p = r0.1 + 16 * (I + r0.2.2.1) := Nat.eq_of_beq_eq_true hp_eq
  have hq' : q = r0.2.1 + 16 * I := Nat.eq_of_beq_eq_true hq_eq
  have hend := checkBoxInterior_end hint hnr'
  have hfirst := checkBoxInterior_first hint hnr'
  have hmod0 : (d * r0.1 + e * r0.2.1) % 16 = (d * z + e * t) % 16 := by
    refine row_mod16_eq (seg := seg) hfirst.2.1 ?_
    by_cases hs : seg = 0
    · rw [ite_eq_left hs]
      exact ⟨hfirst.2.2.2 hs, hend.2 hs⟩
    · rw [ite_eq_right hs]
      exact ⟨hfirst.2.2.1, hend.1, he8 hs⟩
  have hcov := checkBoxInterior_cover hint hend he8 hstep hrow
  intro u hlo hhi hmod
  have hzMin_eq : zMin spec m d e = d * z + e * t + 16 * (m * d) := by
    unfold zMin
    rw [shiftLeft_4_eq]
    rfl
  have hzMax_eq : zMax spec m d e = (d * r0.1 + e * r0.2.1 + 16 * (m * I + d * r0.2.2.1)) - 16 * (m * d) := by
    unfold zMax
    rw [shiftLeft_4_eq]
    change (d * p + e * q) - 16 * (m * d) = _
    rw [hp', hq']
    congr 1
    have : d * (r0.1 + 16 * (I + r0.2.2.1)) + e * (r0.2.1 + 16 * I) =
        d * r0.1 + e * r0.2.1 + 16 * ((d + e) * I + d * r0.2.2.1) := by ring
    rw [this, hde]
  change zMin spec m d e ≤ u at hlo
  change u ≤ zMax spec m d e at hhi
  change u % 16 = zMin spec m d e % 16 at hmod
  rw [hzMin_eq] at hlo hmod
  rw [hzMax_eq] at hhi
  have hmod' : u % 16 = (d * z + e * t) % 16 := by omega
  by_cases hlt : u < d * r0.1 + e * r0.2.1 + 16 * (m * d)
  · exact hcov u hlo hlt hmod'
  · have hstep0 : d * r0.1 + e * r0.2.1 + 32 * d * m ≤
        d * r0.1 + e * r0.2.1 + 16 * (m * I + d * r0.2.2.1) := by
      cases hn : nrows with
      | zero => omega
      | succ k =>
        rw [hn] at hint
        unfold checkBoxInterior at hint
        simp only [Bool.and_eq_true] at hint
        exact hstep r0.1 r0.2.1 r0.1 r0.2.1 r0.2.2.1 hint.1.2
    have hmul : 32 * d * m = 16 * (m * d) + 16 * (m * d) := by ring
    have hsub_ok : 16 * (m * d) ≤ d * r0.1 + e * r0.2.1 + 16 * (m * I + d * r0.2.2.1) := by
      omega
    have hu_lo : d * r0.1 + e * r0.2.1 + 16 * (m * d) ≤ u := by omega
    have hu_hi : u + 16 * (m * d) ≤ d * r0.1 + e * r0.2.1 + 16 * (m * I + d * r0.2.2.1) := by omega
    have hu_mod : u % 16 = (d * r0.1 + e * r0.2.1) % 16 := by omega
    exact hrow entry0 hok0 hfirst.1 u hu_lo hu_hi hu_mod

end BoxSoundness

section RealizationInterface

structure UpperProviders where
  word_central_prime :
    ∀ {L mode wid : ℕ}, 5 ≤ L → L ≤ 10 → mode < 20 → wid < wordCount L →
      16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 →
      16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 →
      16 * closedK L mode ≤ (closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid) →
      ∀ (m f : ℕ), Odd m → Odd f → 3 * f < m →
        (1 + 3 * f * (m - 3 * f)).Prime →
        ∀ (i j : ℕ), i ≤ (closedAB L mode).2.2.1 → j ≤ (closedAB L mode).2.2.2 →
          let entry := wordLossEntry (wordLossTable L) wid
          let X := (closedAB L mode).1 - 16 * wordLossA entry
          let Yp := X - 16 * closedK L mode
          HasCount ((m - 3 * f) * X + 3 * f * Yp + 16 * (m * i + (m - 3 * f) * j))
  word_extra_prime :
    ∀ {L mode wid : ℕ}, 5 ≤ L → L ≤ 10 → mode < 20 → wid < wordCount L →
      16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 →
      16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 →
      ∀ (r f : ℕ), r % 6 = 3 → Odd f → 9 * f < r →
        (1 + f * (r - 9 * f)).Prime →
        ∀ (i j : ℕ), i ≤ (closedAB L mode).2.2.1 → j ≤ (closedAB L mode).2.2.2 →
          let entry := wordLossEntry (wordLossTable L) wid
          let X := (closedAB L mode).1 - 16 * wordLossA entry
          let Y := (closedAB L mode).2.1 - 16 * wordLossB entry
          HasCount ((r - 8 * f) * X + 8 * f * Y + 16 * (r * i + (r - 8 * f) * j))
  word_extra_norm :
    ∀ {L mode wid : ℕ}, 5 ≤ L → L ≤ 10 → mode < 20 → wid < wordCount L →
      16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 →
      16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 →
      ∀ (U V0 : ℕ), 1 < U * U + 3 * V0 * V0 →
        Nat.Coprime (U * U + 3 * V0 * V0) 6 →
        ∀ (i j : ℕ), i ≤ (closedAB L mode).2.2.1 → j ≤ (closedAB L mode).2.2.2 →
          let entry := wordLossEntry (wordLossTable L) wid
          let X := (closedAB L mode).1 - 16 * wordLossA entry
          let Y := (closedAB L mode).2.1 - 16 * wordLossB entry
          let s := U * U + 3 * V0 * V0
          HasCount (s * X + 8 * Y + 16 * ((s + 8) * i + s * j))
  tailX : ℕ → ℕ
  tailY : ℕ → ℕ
  tailX_odd : ∀ L : ℕ, 11 ≤ L → Odd (tailX L)
  tailX_ge : ∀ L : ℕ, 11 ≤ L → 9 ^ 7 * 9 ^ L ≤ tailX L
  tailY_le : ∀ L : ℕ, 11 ≤ L → tailY L ≤ tailX L
  tailX_lower : ∀ L : ℕ, 11 ≤ L →
    3 * (4700000 * 9 ^ L) + 20177 * 11 ^ (L + 1) ≤ 3 * tailX L
  tailX_upper : ∀ L : ℕ, 11 ≤ L →
    3 * tailX L ≤ 3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1)
  allzero_norm :
    ∀ {L : ℕ}, 11 ≤ L →
      ∀ (U V0 : ℕ), 1 < U * U + 3 * V0 * V0 →
        Nat.Coprime (U * U + 3 * V0 * V0) 6 →
        ∀ (i j : ℕ), i ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L →
          j ≤ 3 * ((9 ^ L - 1) / 8) + 5 * 9 ^ L →
          let s := U * U + 3 * V0 * V0
          HasCount (s * tailX L + 8 * tailY L + 16 * ((s + 8) * i + s * j))

end RealizationInterface

section FiniteBanks

private lemma closedAB_I_eq (L mode : ℕ) :
    (closedAB L mode).2.2.1 = 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L := rfl

private lemma edgeStepOK_bank0 (P : UpperProviders) :
    EdgeStepOK primeBase bank0 true HasCount := by
  intro id m f
  dsimp only
  simp only [↓reduceIte]
  intro hfodd _ hhi hw0 hw1 hdm hgcd hmpar hgp
  have hid : id < 38 := edge_id_lt_of_bound bank0_bound hdm hhi
  obtain ⟨L, nrows, seq, hbox⟩ := bank0_valid id hid
  have hbox_copy := hbox
  unfold checkBox at hbox_copy
  simp only [Bool.and_eq_true] at hbox_copy
  rcases hbox_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL5, hL7⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdom⟩, _⟩
  have h03 : Nat.beq 0 3 = false := rfl
  simp only [h03, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdom
  have hL5' : 5 ≤ L := Nat.le_of_ble_eq_true hL5
  have hL7' : L ≤ 7 := Nat.le_of_ble_eq_true hL7
  have hlh : getN (getRow bank0 id) 48 4095 ≤ getN (getRow bank0 id) 60 4095 :=
    Nat.le_of_ble_eq_true hdom.1.1.1
  have hh999 : getN (getRow bank0 id) 60 4095 ≤ 999 := Nat.le_of_ble_eq_true hdom.1.1.2
  have hdomI : (1000 - getN (getRow bank0 id) 48 4095) * getN (getRow bank0 id) 24 16777215 ≤
      1000 * (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L) := Nat.le_of_ble_eq_true hdom.1.2
  have hm_hi : m ≤ getN (getRow bank0 id) 24 16777215 := Nat.le_of_ble_eq_true hhi
  have hw0' : getN (getRow bank0 id) 48 4095 * m ≤ 1000 * (3 * f) := Nat.le_of_ble_eq_true hw0
  have hw1' : 1000 * (3 * f) ≤ getN (getRow bank0 id) 60 4095 * m := Nat.le_of_ble_eq_true hw1
  have h3f_lt : 3 * f < m := by
    have h1 : 3 * f + 1 ≤ m := Nat.le_of_ble_eq_true hdm
    omega
  have hde : m.sub (Nat.mul 3 f) + Nat.mul 3 f = m := by
    change (m - 3 * f) + 3 * f = m
    omega
  have hdI : m - 3 * f ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L := by
    have h1 : 1000 * (m - 3 * f) ≤ (1000 - getN (getRow bank0 id) 48 4095) * m := by
      have hl1000 : getN (getRow bank0 id) 48 4095 ≤ 1000 := by omega
      zify [show 3 * f ≤ m by omega, hl1000]
      have hw0z : (getN (getRow bank0 id) 48 4095 : ℤ) * m ≤ 1000 * (3 * f) := by
        exact_mod_cast hw0'
      linarith
    have h2 : (1000 - getN (getRow bank0 id) 48 4095) * m ≤
        (1000 - getN (getRow bank0 id) 48 4095) * getN (getRow bank0 id) 24 16777215 :=
      Nat.mul_le_mul_left _ hm_hi
    omega
  have hprime : (1 + 3 * f * (m - 3 * f)).Prime := goodPrime_prime hgp
  have hmodd : Odd m := Nat.odd_iff.mpr hmpar
  have hfodd' : Odd f := Nat.odd_iff.mpr hfodd
  refine checkBox_cover hbox hde (fun h => absurd rfl h) ?_ ?_
  · intro a' b' x y j
    dsimp only
    intro hst
    simp only [h03, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
    exact stepOk_ratio_interp hlh hh999 hm_hi hw0' hw1' (by omega) rfl hst.1 hst.2
  · intro entry
    dsimp only
    intro hokW hhj
    unfold rowFromWord at hokW hhj ⊢
    change (Nat.ble (Nat.land entry 31 + 1) 20 &&
        Nat.ble (Nat.land (Nat.shiftRight entry 5) 2047 + 1) (wordCount L) &&
        Nat.ble (16 * wordLossA (wordLossEntry (wordLossTable L) (Nat.land (Nat.shiftRight entry 5) 2047)) + 1)
          (closedAB L (Nat.land entry 31)).1 &&
        Nat.ble (16 * closedK L (Nat.land entry 31) + 1)
          ((closedAB L (Nat.land entry 31)).1 -
            16 * wordLossA (wordLossEntry (wordLossTable L) (Nat.land (Nat.shiftRight entry 5) 2047)))) = true at hokW
    simp only [Bool.and_eq_true] at hokW
    set mode := Nat.land entry 31
    set wid := Nat.land (Nat.shiftRight entry 5) 2047
    have hmode : mode < 20 := by have := Nat.le_of_ble_eq_true hokW.1.1.1; omega
    have hwid : wid < wordCount L := by have := Nat.le_of_ble_eq_true hokW.1.1.2; omega
    have haOk : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 := by
      have := Nat.le_of_ble_eq_true hokW.1.2; omega
    have hbOk : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 :=
      wordLossB_le_closedAB hL5' (by omega) hwid
    have hkOk : 16 * closedK L mode ≤
        (closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid) := by
      have := Nat.le_of_ble_eq_true hokW.2; omega
    have hhj' : getN (getRow bank0 id) 24 16777215 ≤ (closedAB L mode).2.2.2 := by
      simpa only [show Nat.beq 0 0 = true from rfl, ↓reduceIte] using hhj
    have hgcd' : Nat.Coprime m (m - 3 * f) := hgcd
    change ∀ u : ℕ,
      (m - 3 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        3 * f * (((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) - 16 * closedK L mode) +
        16 * (m * (m - 3 * f)) ≤ u →
      u + 16 * (m * (m - 3 * f)) ≤
        (m - 3 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        3 * f * (((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) - 16 * closedK L mode) +
        16 * (m * (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L) + (m - 3 * f) * (closedAB L mode).2.2.2) →
      u % 16 = ((m - 3 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        3 * f * (((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) - 16 * closedK L mode)) % 16 →
      HasCount u
    refine rect_interval_of_row (by omega) (by omega) hgcd' hdI (by omega) ?_
    intro i hi j hj
    have hIeq : i ≤ (closedAB L mode).2.2.1 := by simpa [closedAB_I_eq] using hi
    exact P.word_central_prime hL5' (by omega) hmode hwid haOk hbOk hkOk
      m f hmodd hfodd' h3f_lt hprime i j hIeq hj

private lemma edgeStepOK_extra (P : UpperProviders) {seg bank num : ℕ}
    (hseg0 : seg ≠ 0) (hseg3 : seg ≠ 3)
    (hbound : Nat.shiftRight bank (272 * num) = 0)
    (hvalid : ∀ j < num, ∃ L nrows seq, checkBox seg bank j L nrows seq = true) :
    EdgeStepOK primeBase bank false HasCount := by
  intro id m f
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro hfodd _ hhi hw0 hw1 hdm hgcd hmpar hgp
  have hid : id < num := edge_id_lt_of_bound hbound hdm hhi
  obtain ⟨L, nrows, seq, hbox⟩ := hvalid id hid
  have hbox_copy := hbox
  unfold checkBox at hbox_copy
  simp only [Bool.and_eq_true] at hbox_copy
  rcases hbox_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL5, hL7⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdom⟩, _⟩
  have hseg3b : Nat.beq seg 3 = false := by
    cases h : Nat.beq seg 3 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hseg3
  have hseg0b : Nat.beq seg 0 = false := by
    cases h : Nat.beq seg 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hseg0
  simp only [hseg3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdom
  have hL5' : 5 ≤ L := Nat.le_of_ble_eq_true hL5
  have hL7' : L ≤ 7 := Nat.le_of_ble_eq_true hL7
  have hlh : getN (getRow bank id) 48 4095 ≤ getN (getRow bank id) 60 4095 :=
    Nat.le_of_ble_eq_true hdom.1.1.1
  have hh999 : getN (getRow bank id) 60 4095 ≤ 999 := Nat.le_of_ble_eq_true hdom.1.1.2
  have hdomI : (1000 - getN (getRow bank id) 48 4095) * getN (getRow bank id) 24 16777215 ≤
      1000 * (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L) := Nat.le_of_ble_eq_true hdom.1.2
  have hm_hi : m ≤ getN (getRow bank id) 24 16777215 := Nat.le_of_ble_eq_true hhi
  have he_eq : Nat.shiftLeft f 3 = 8 * f := shiftLeft_3_eq f
  rw [he_eq] at hw0 hw1 hdm hgcd ⊢
  have hw0' : getN (getRow bank id) 48 4095 * m ≤ 1000 * (8 * f) := Nat.le_of_ble_eq_true hw0
  have hw1' : 1000 * (8 * f) ≤ getN (getRow bank id) 60 4095 * m := Nat.le_of_ble_eq_true hw1
  have h9f : 9 * f + 1 ≤ m := hmpar.2
  have hde : (m - 8 * f) + 8 * f = m := by omega
  have hdI : m - 8 * f ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L := by
    have h1 : 1000 * (m - 8 * f) ≤ (1000 - getN (getRow bank id) 48 4095) * m := by
      have hl1000 : getN (getRow bank id) 48 4095 ≤ 1000 := by omega
      zify [show 8 * f ≤ m by omega, hl1000]
      have hw0z : (getN (getRow bank id) 48 4095 : ℤ) * m ≤ 1000 * (8 * f) := by
        exact_mod_cast hw0'
      linarith
    have h2 : (1000 - getN (getRow bank id) 48 4095) * m ≤
        (1000 - getN (getRow bank id) 48 4095) * getN (getRow bank id) 24 16777215 :=
      Nat.mul_le_mul_left _ hm_hi
    omega
  have hfodd' : Odd f := Nat.odd_iff.mpr hfodd
  have hprime : (1 + f * (m - 9 * f)).Prime := goodPrime_prime hgp
  refine checkBox_cover hbox hde (fun _ => by omega) ?_ ?_
  · intro a' b' x y j
    dsimp only
    intro hst
    simp only [hseg3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
    exact stepOk_ratio_interp hlh hh999 hm_hi hw0' hw1' (by omega) rfl hst.1 hst.2
  · intro entry
    dsimp only
    intro hokW hhj
    unfold rowFromWord at hokW hhj ⊢
    simp only [hseg0b, hseg3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hokW hhj ⊢
    set mode := Nat.land entry 31
    set wid := Nat.land (Nat.shiftRight entry 5) 2047
    have hmode : mode < 20 := by have := Nat.le_of_ble_eq_true hokW.1.1.1; omega
    have hwid : wid < wordCount L := by have := Nat.le_of_ble_eq_true hokW.1.1.2; omega
    have haOk : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 := by
      have := Nat.le_of_ble_eq_true hokW.1.2; omega
    have hbOk : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 := by
      have := Nat.le_of_ble_eq_true hokW.2; omega
    have hgcd' : Nat.Coprime m (m - 8 * f) := hgcd
    change ∀ u : ℕ,
      (m - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
        16 * (m * (m - 8 * f)) ≤ u →
      u + 16 * (m * (m - 8 * f)) ≤
        (m - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
        16 * (m * (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L) + (m - 8 * f) * (closedAB L mode).2.2.2) →
      u % 16 = ((m - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid))) % 16 →
      HasCount u
    refine rect_interval_of_row (by omega) (by omega) hgcd' hdI (by omega) ?_
    intro i hi j hj
    have hIeq : i ≤ (closedAB L mode).2.2.1 := by simpa [closedAB_I_eq] using hi
    exact P.word_extra_prime hL5' (by omega) hmode hwid haOk hbOk
      m f hmpar.1 hfodd' (by omega) hprime i j hIeq hj

private lemma edgeStepOK_bank1 (P : UpperProviders) :
    EdgeStepOK primeBase bank1 false HasCount :=
  edgeStepOK_extra P (by decide) (by decide) bank1_bound bank1_valid

private lemma edgeStepOK_bank2 (P : UpperProviders) :
    EdgeStepOK primeBase bank2 false HasCount :=
  edgeStepOK_extra P (by decide) (by decide) bank2_bound bank2_valid

private lemma bandStepOK_bank3 (P : UpperProviders) :
    ∀ idx : ℕ, idx < 4 → BandStepOK primeBase (getRow bank3 idx) HasCount := by
  intro idx hidx isNorm u v r f
  dsimp only
  intro haux hlo hhi hfb hrm6 h9f hgcd
  obtain ⟨L, nrows, seq, hbox⟩ := bank3_valid idx hidx
  have hbox_copy := hbox
  unfold checkBox at hbox_copy
  simp only [Bool.and_eq_true] at hbox_copy
  rcases hbox_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL5, hL7⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdom⟩, _⟩
  change (Nat.ble (9 * getN (getRow bank3 idx) 48 4095 + 1) (Nat.land (getRow bank3 idx) 16777215) &&
    Nat.ble (getN (getRow bank3 idx) 24 16777215) (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L + 8)) = true at hdom
  simp only [Bool.and_eq_true] at hdom
  have hL5' : 5 ≤ L := Nat.le_of_ble_eq_true hL5
  have hL7' : L ≤ 7 := Nat.le_of_ble_eq_true hL7
  have h9l : 9 * getN (getRow bank3 idx) 48 4095 + 1 ≤ Nat.land (getRow bank3 idx) 16777215 :=
    Nat.le_of_ble_eq_true hdom.1
  have hhiI8 : getN (getRow bank3 idx) 24 16777215 ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L + 8 :=
    Nat.le_of_ble_eq_true hdom.2
  have hlo' : Nat.land (getRow bank3 idx) 16777215 ≤ r := Nat.le_of_ble_eq_true hlo
  have hhi' : r ≤ getN (getRow bank3 idx) 24 16777215 := Nat.le_of_ble_eq_true hhi
  have hfb' : f ≤ getN (getRow bank3 idx) 48 4095 := Nat.le_of_ble_eq_true hfb
  have hf1 : 1 ≤ f := by
    cases isNorm
    · simp only [Bool.false_eq_true, ↓reduceIte] at haux
      omega
    · simp only [↓reduceIte] at haux
      omega
  have he_eq : Nat.shiftLeft f 3 = 8 * f := shiftLeft_3_eq f
  rw [he_eq] at haux hgcd ⊢
  have hde : (r - 8 * f) + 8 * f = r := by omega
  have hsI : r - 8 * f ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L := by omega
  refine checkBox_cover hbox hde (fun _ => by omega) ?_ ?_
  · intro a' b' x y j
    dsimp only
    intro hst
    have h3 : Nat.beq 3 3 = true := rfl
    simp only [h3, ↓reduceIte, Bool.and_eq_true] at hst
    exact stepOk_band_interp hlo' hhi' h9l hf1 hfb' rfl rfl hst.1.1.1 hst.1.1.2 hst.1.2 hst.2
  · intro entry
    dsimp only
    intro hokW hhj
    unfold rowFromWord at hokW hhj ⊢
    have h30 : Nat.beq 3 0 = false := rfl
    have h33 : Nat.beq 3 3 = true := rfl
    simp only [h30, h33, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hokW hhj ⊢
    set mode := Nat.land entry 31
    set wid := Nat.land (Nat.shiftRight entry 5) 2047
    have hmode0 : mode = 0 := Nat.eq_of_beq_eq_true hokW.1.1.1
    have hmode : mode < 20 := by omega
    have hwid : wid < wordCount L := by have := Nat.le_of_ble_eq_true hokW.1.1.2; omega
    have haOk : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1 := by
      have := Nat.le_of_ble_eq_true hokW.1.2; omega
    have hbOk : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1 := by
      have := Nat.le_of_ble_eq_true hokW.2; omega
    have hgcd' : Nat.Coprime r (r - 8 * f) := hgcd
    change ∀ u : ℕ,
      (r - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
        16 * (r * (r - 8 * f)) ≤ u →
      u + 16 * (r * (r - 8 * f)) ≤
        (r - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
        16 * (r * (9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L) + (r - 8 * f) * (closedAB L mode).2.2.2) →
      u % 16 = ((r - 8 * f) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
        8 * f * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid))) % 16 →
      HasCount u
    refine rect_interval_of_row (by omega) (by omega) hgcd' hsI (by omega) ?_
    intro i hi j hj
    have hIeq : i ≤ (closedAB L mode).2.2.1 := by simpa [closedAB_I_eq] using hi
    cases isNorm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at haux
      have hfodd : Odd f := Nat.odd_iff.mpr haux.1
      have hprime : (1 + f * (r - 9 * f)).Prime := goodPrime_prime haux.2
      exact P.word_extra_prime hL5' (by omega) hmode hwid haOk hbOk
        r f hrm6 hfodd (by omega) hprime i j hIeq hj
    | true =>
      simp only [↓reduceIte] at haux
      rcases haux with ⟨hr_eq, hf_eq, hcop6⟩
      subst hf_eq
      have hs_eq : r - 8 * 1 = u * u + 3 * v * v := by
        rw [hr_eq, mul_one, Nat.add_sub_cancel_left, mul_assoc]
      have hs1 : 1 < u * u + 3 * v * v := by omega
      have hcop6' : Nat.Coprime (u * u + 3 * v * v) 6 := by
        simpa [hs_eq] using hcop6
      have hres := P.word_extra_norm hL5' (by omega) hmode hwid haOk hbOk
        u v hs1 hcop6' i j hIeq hj
      have hr_s : r = u * u + 3 * v * v + 8 := by rw [hr_eq]; ring
      have heq_t : (r - 8 * 1) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
          8 * 1 * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
          16 * (r * i + (r - 8 * 1) * j) =
          (u * u + 3 * v * v) * ((closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid)) +
          8 * ((closedAB L mode).2.1 - 16 * wordLossB (wordLossEntry (wordLossTable L) wid)) +
          16 * ((u * u + 3 * v * v + 8) * i + (u * u + 3 * v * v) * j) := by
        rw [hs_eq, hr_s, mul_one]
      rwa [heq_t]

theorem finite_upper_covered_of_providers (P : UpperProviders) :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → t < 137420000000000000000 → OddSpectrum.HasCount t := by
  have hC := edgeStepOK_bank0 P
  have hF := edgeStepOK_bank1 P
  have hE := edgeStepOK_bank2 P
  have hU := bandStepOK_bank3 P
  have h1 := seg_trans (seg_trans (seg_trans (seg0_rem1 hC) (seg1_rem1 hF) rfl) (seg2_rem1 hE) rfl) (seg3_rem1 hU) rfl
  have h3 := seg_trans (seg_trans (seg_trans (seg0_rem3 hC) (seg1_rem3 hF) rfl) (seg2_rem3 hE) rfl) (seg3_rem3 hU) rfl
  have h5 := seg_trans (seg_trans (seg_trans (seg0_rem5 hC) (seg1_rem5 hF) rfl) (seg2_rem5 hE) rfl) (seg3_rem5 hU) rfl
  have h7 := seg_trans (seg_trans (seg_trans (seg0_rem7 hC) (seg1_rem7 hF) rfl) (seg2_rem7 hE) rfl) (seg3_rem7 hU) rfl
  have h9 := seg_trans (seg_trans (seg_trans (seg0_rem9 hC) (seg1_rem9 hF) rfl) (seg2_rem9 hE) rfl) (seg3_rem9 hU) rfl
  have h11 := seg_trans (seg_trans (seg_trans (seg0_rem11 hC) (seg1_rem11 hF) rfl) (seg2_rem11 hE) rfl) (seg3_rem11 hU) rfl
  have h13 := seg_trans (seg_trans (seg_trans (seg0_rem13 hC) (seg1_rem13 hF) rfl) (seg2_rem13 hE) rfl) (seg3_rem13 hU) rfl
  have h15 := seg_trans (seg_trans (seg_trans (seg0_rem15 hC) (seg1_rem15 hF) rfl) (seg2_rem15 hE) rfl) (seg3_rem15 hU) rfl
  intro t hodd hlo hhi
  have ht2 : t % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod16 : t % 16 = 1 ∨ t % 16 = 3 ∨ t % 16 = 5 ∨ t % 16 = 7 ∨
      t % 16 = 9 ∨ t % 16 = 11 ∨ t % 16 = 13 ∨ t % 16 = 15 := by omega
  rcases hmod16 with hm | hm | hm | hm | hm | hm | hm | hm
  · exact h1 t (by omega) hhi (by omega)
  · exact h3 t (by omega) hhi (by omega)
  · exact h5 t (by omega) hhi (by omega)
  · exact h7 t (by omega) hhi (by omega)
  · exact h9 t (by omega) hhi (by omega)
  · exact h11 t (by omega) hhi (by omega)
  · exact h13 t (by omega) hhi (by omega)
  · exact h15 t (by omega) hhi (by omega)

end FiniteBanks

section AnalyticSeam

private def hiRowList (L aBase bBase : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | widSeq, n + 1 =>
    let r := hiRowFromWid L aBase bBase (Nat.land widSeq 65535)
    (r.1, r.2.1) :: hiRowList L aBase bBase (Nat.shiftRight widSeq 16) n

private lemma hiChainFromLoss_spec {L aBase bBase lo hi I J t z a b widSeq n : ℕ}
    (hc : hiChainFromLoss L aBase bBase lo hi I J t z a b widSeq n = true)
    (ha16 : a % 16 = t % 16) (hb16 : b % 16 = z % 16) :
    ((a, b) :: hiRowList L aBase bBase widSeq n).getLast? = some (t, z) ∧
    Analytic.AdjAll (Analytic.StepCond I J lo hi) ((a, b) :: hiRowList L aBase bBase widSeq n) ∧
    ∀ p ∈ hiRowList L aBase bBase widSeq n,
      ∃ wid : ℕ, wid < wordCount L ∧
        let e := wordLossEntry (wordLossTable L) wid
        16 * wordLossA e ≤ aBase ∧ 16 * wordLossB e ≤ bBase ∧
        p = (aBase - 16 * wordLossA e, bBase - 16 * wordLossB e) := by
  induction n generalizing a b widSeq with
  | zero =>
    unfold hiChainFromLoss at hc
    simp only [Bool.and_eq_true] at hc
    have ha : a = t := Nat.eq_of_beq_eq_true hc.1.2
    have hb : b = z := Nat.eq_of_beq_eq_true hc.2
    subst ha; subst hb
    refine ⟨rfl, trivial, ?_⟩
    intro p hp
    simp [hiRowList] at hp
  | succ k ih =>
    unfold hiChainFromLoss at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨hokW, hx16⟩, hy16⟩, hrl⟩, hstep⟩, hnext⟩
    let wid := Nat.land widSeq 65535
    let r := hiRowFromWid L aBase bBase wid
    have hx16' : r.1 % 16 = t % 16 := Nat.eq_of_beq_eq_true hx16
    have hy16' : r.2.1 % 16 = z % 16 := Nat.eq_of_beq_eq_true hy16
    have hrl' : 16 * (2 * hi + 8) + a ≤ 16 * (I + J) + r.1 := Nat.le_of_ble_eq_true hrl
    have hstep' : 199 * lo * (16 * (2 * hi + 8) + a) + 1600 * b ≤
        199 * lo * (16 * (I + J) + r.1) + 1600 * r.2.1 := Nat.le_of_ble_eq_true hstep
    have hrec := ih hnext hx16' hy16'
    have hsc : Analytic.StepCond I J lo hi (a, b) (r.1, r.2.1) :=
      ⟨by omega, by omega, hrl', hstep'⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [hiRowList, List.getLast?_cons_cons]
      exact hrec.1
    · simp only [hiRowList]
      exact ⟨hsc, hrec.2.1⟩
    · intro p hp
      simp only [hiRowList, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · dsimp only [hiRowFromWid] at hokW
        simp only [Bool.and_eq_true] at hokW
        refine ⟨wid, by have := Nat.le_of_ble_eq_true hokW.1.1; dsimp only [wid]; omega,
          by have := Nat.le_of_ble_eq_true hokW.1.2; dsimp only [wid]; omega,
          by have := Nat.le_of_ble_eq_true hokW.2; dsimp only [wid]; omega, rfl⟩
      · exact hrec.2.2 p hp'

private lemma hiBlockFromLoss_cover (P : UpperProviders)
    {L lo hi t z first last widSeq n : ℕ}
    (hb : hiBlockFromLoss L lo hi t z first last widSeq n = true) :
    ∀ u : ℕ, Odd u → first ≤ u → u ≤ last → HasCount u := by
  unfold hiBlockFromLoss at hb
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL8, hL10⟩, hn1⟩, hok0⟩, hlo⟩, _⟩, hhiN⟩,
    hhiI⟩, hhiJ⟩, hTge⟩, hTleA⟩, _⟩, hZleB⟩, hTodd⟩, _⟩, hfirst⟩, _⟩, hlast⟩,
    hsPos⟩, hquart⟩, hchain⟩
  have hL8' : 8 ≤ L := Nat.le_of_ble_eq_true hL8
  have hL10' : L ≤ 10 := Nat.le_of_ble_eq_true hL10
  have hn1' : 1 ≤ n := Nat.le_of_ble_eq_true hn1
  let ab := closedAB L 0
  let aBase := ab.1
  let bBase := ab.2.1
  let I := ab.2.2.1
  let J := ab.2.2.2
  let wid0 := Nat.land widSeq 65535
  let r0 := hiRowFromWid L aBase bBase wid0
  have ha16_b16 : r0.1 % 16 = t % 16 ∧ r0.2.1 % 16 = z % 16 := by
    cases n with
    | zero => omega
    | succ k =>
      unfold hiChainFromLoss at hchain
      simp only [Bool.and_eq_true] at hchain
      exact ⟨Nat.eq_of_beq_eq_true hchain.1.1.1.1.2, Nat.eq_of_beq_eq_true hchain.1.1.1.2⟩
  have hcs := hiChainFromLoss_spec hchain ha16_b16.1 ha16_b16.2
  have hreal : ∀ p ∈ ((r0.1, r0.2.1) :: hiRowList L aBase bBase widSeq n), ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ I, ∀ j ≤ J,
        HasCount ((U * U + 3 * V0 * V0) * p.1 + 8 * p.2 +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j)) := by
    intro p hp U V0 hs1 hcop i hi' j hj'
    have hwid_ex : ∃ wid : ℕ, wid < wordCount L ∧
        let e := wordLossEntry (wordLossTable L) wid
        16 * wordLossA e ≤ aBase ∧ 16 * wordLossB e ≤ bBase ∧
        p = (aBase - 16 * wordLossA e, bBase - 16 * wordLossB e) := by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · dsimp only [hiRowFromWid] at hok0
        simp only [Bool.and_eq_true] at hok0
        refine ⟨wid0, by have := Nat.le_of_ble_eq_true hok0.1.1; dsimp only [wid0]; omega,
          by have := Nat.le_of_ble_eq_true hok0.1.2; dsimp only [wid0, aBase, ab]; omega,
          by have := Nat.le_of_ble_eq_true hok0.2; dsimp only [wid0, bBase, ab]; omega, rfl⟩
      · exact hcs.2.2 p hp'
    rcases hwid_ex with ⟨wid, hwid, haOk, hbOk, rfl⟩
    exact P.word_extra_norm (by omega) hL10' (by omega) hwid haOk hbOk
      U V0 hs1 hcop i j hi' hj'
  have hSpos : 825 * hi < 398 * (I + J + (r0.1 - t) / 16) := by
    have := Nat.le_of_ble_eq_true hsPos
    dsimp only [I, J, r0, wid0, aBase, bBase, ab]
    omega
  have hcov := Analytic.word_table_cover
    (rows := (r0.1, r0.2.1) :: hiRowList L aBase bBase widSeq n)
    (X0 := r0.1) (Y0 := r0.2.1) (T := t) (Y1 := z) (N := 9 ^ L) (I := I) (J := J)
    (lo := lo) (hi := hi)
    rfl hcs.1 hreal (Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true hTodd))
    (Nat.le_of_ble_eq_true hTge) (Nat.le_of_ble_eq_true hZleB) (Nat.le_of_ble_eq_true hTleA)
    (Nat.le_of_ble_eq_true hlo) (Nat.le_of_ble_eq_true hhiN)
    (Nat.le_of_ble_eq_true hhiI) (Nat.le_of_ble_eq_true hhiJ)
    hSpos (Nat.le_of_ble_eq_true hquart) hcs.2.1
  have hfirst' : lo * t + 8 * z ≤ first := by
    have := Nat.le_of_ble_eq_true hfirst
    rw [mul_comm]
    exact this
  have hlast' : hi * t + 8 * z = last := by
    have := Nat.eq_of_beq_eq_true hlast
    rw [mul_comm]
    exact this
  intro u hodd h1 h2
  exact hcov u hodd (by omega) (by omega)

theorem seam_upper_covered_of_providers (P : UpperProviders) :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → t ≤ 218843694826740723600767320 → OddSpectrum.HasCount t := by
  have hfin := finite_upper_covered_of_providers P
  have hb0 := hiBlockFromLoss_cover P hiBlock0_ok
  have hb1 := hiBlockFromLoss_cover P hiBlock1_ok
  have hb2 := hiBlockFromLoss_cover P hiBlock2_ok
  have hb3 := hiBlockFromLoss_cover P hiBlock3_ok
  intro t hodd hlo hhi
  by_cases h0 : t < 137420000000000000000
  · exact hfin t hodd hlo h0
  by_cases h1 : t ≤ 5319396286384348495768
  · exact hb0 t hodd (by omega) h1
  by_cases h2 : t ≤ 25500793398520305989208
  · exact hb1 t hodd (by omega) h2
  by_cases h3 : t ≤ 2409413024202508746924296
  · exact hb2 t hodd (by omega) h3
  exact hb3 t hodd (by omega) hhi

end AnalyticSeam

section InfiniteTail

theorem tail_upper_covered_of_providers (P : UpperProviders) :
    ∀ t : ℕ, Odd t → 170877318093435562898103872 ≤ t → OddSpectrum.HasCount t :=
  Analytic.infinite_tail_cover
    (T_L := P.tailX)
    (Y_L := P.tailY)
    P.tailX_odd
    P.tailX_ge
    P.tailY_le
    P.tailX_lower
    P.tailX_upper
    (fun _ hL U V0 hs1 hcop i hi j hj => P.allzero_norm hL U V0 hs1 hcop i j hi hj)

theorem upper_covered_of_providers (P : UpperProviders) :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → OddSpectrum.HasCount t := by
  have hseam := seam_upper_covered_of_providers P
  have htail := tail_upper_covered_of_providers P
  intro t hodd hlo
  by_cases hcmp : t ≤ 218843694826740723600767320
  · exact hseam t hodd hlo hcmp
  · exact htail t hodd (by omega)

end InfiniteTail

section FinalExport

private def block11DProviders : UpperProviders where
  word_central_prime := fun hL hL' hm hwid ha hb hK m f hmOdd hf hlt hq i j hi hj =>
    Block11D.hasCount_upper_word_central_prime hL hL' hm hwid ha hb hK m f hmOdd hf hlt hq i j hi hj
  word_extra_prime := fun hL hL' hm hwid ha hb r f hr6 hf h9f hq i j hi hj =>
    Block11D.hasCount_upper_word_extra_prime hL hL' hm hwid ha hb r f hr6 hf h9f hq i j hi hj
  word_extra_norm := fun hL hL' hm hwid ha hb U V0 hs1 hcop i j hi hj =>
    Block11D.hasCount_upper_word_extra_norm hL hL' hm hwid ha hb U V0 hs1 hcop i j hi hj
  tailX := Block11D.allZeroX
  tailY := Block11D.allZeroY
  tailX_odd := fun L _ => Block11D.allzero_X_odd L
  tailX_ge := fun L _ => Block11D.allzero_X_ge L
  tailY_le := fun L _ => Block11D.allzero_Y_le_X L
  tailX_lower := fun L _ => Block11D.allzero_X_lower L
  tailX_upper := fun L _ => Block11D.allzero_X_upper L
  allzero_norm := fun hL U V0 hs1 hcop i j hi hj =>
    Block11D.hasCount_upper_allzero_norm (by omega) U V0 hs1 hcop i j hi hj

theorem finite_upper_covered :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → t < 137420000000000000000 → OddSpectrum.HasCount t :=
  finite_upper_covered_of_providers block11DProviders

theorem seam_upper_covered :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → t ≤ 218843694826740723600767320 → OddSpectrum.HasCount t :=
  seam_upper_covered_of_providers block11DProviders

theorem tail_upper_covered :
    ∀ t : ℕ, Odd t → 170877318093435562898103872 ≤ t → OddSpectrum.HasCount t :=
  tail_upper_covered_of_providers block11DProviders

theorem upper_covered :
    ∀ t : ℕ, Odd t → 10 ^ 15 ≤ t → OddSpectrum.HasCount t :=
  upper_covered_of_providers block11DProviders

end FinalExport

end OddSpectrum.Upper
