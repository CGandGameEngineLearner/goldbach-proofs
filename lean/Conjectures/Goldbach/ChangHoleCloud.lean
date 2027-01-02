import Mathlib
open Finset
open scoped ComplexConjugate
namespace Cloud
variable {n : ℕ} [NeZero n]

noncomputable def ch (r x : ZMod n) : ℂ := ZMod.stdAddChar (r*x)
noncomputable def spec (A : Finset (ZMod n)) (r : ZMod n) : ℂ := ∑ x ∈ A, ch r x

noncomputable def coeff (P : ZMod n → ℝ) (s : ZMod n) : ℂ := ∑ x, (P x : ℂ) * ch s x

noncomputable def modulate (r : ZMod n) (u : ℂ) (x : ZMod n) : ℝ := (u * ch r x).re

noncomputable def nextP (P : ZMod n → ℝ) (r : ZMod n) (u : ℂ) (ρ : ℝ) (x : ZMod n) : ℝ :=
  P x * (1 + ρ / 4 * modulate r u x)

lemma cAdd (a b h : ZMod n) : ch (a+b) h = ch a h * ch b h := by
  simp [ch, add_mul, AddChar.map_add_eq_mul]

lemma cNeg (r h : ZMod n) : ch (-r) h = conj (ch r h) := by
  rw [ch, neg_mul, AddChar.map_neg_eq_conj, ch]

lemma cNorm (r h : ZMod n) : ‖ch r h‖ = 1 := by
  exact AddChar.norm_apply _ _

lemma cStep (P : ZMod n → ℝ) (r : ZMod n) (u : ℂ) (ρ : ℝ) (s : ZMod n) :
    coeff (nextP P r u ρ) s = coeff P s +
      (ρ : ℂ) / 8 * (u * coeff P (s+r) + conj u * coeff P (s-r)) := by
  unfold coeff
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hre : 2 * ((u * ch r x).re : ℂ) = u * ch r x + conj (u * ch r x) := by
    rw [Complex.add_conj]
    push_cast
    rfl
  simp only [nextP, modulate, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat, sub_eq_add_neg, cAdd, cNeg]
  rw [map_mul] at hre
  linear_combination (norm := ring) (P x : ℂ) * ρ * ch s x / 8 * hre

lemma cMass (P : ZMod n → ℝ) (r : ZMod n) (u : ℂ) (ρ : ℝ) (hr : coeff P r = 0) :
    ∑ x, nextP P r u ρ x = ∑ x, P x := by
  have h : ∑ x, P x * modulate r u x = 0 := by
    have e := congrArg Complex.re (show u * coeff P r = 0 by rw [hr, mul_zero])
    simp only [coeff, mul_sum, Complex.re_sum, Complex.zero_re] at e
    rw [← e]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm, Complex.mul_re]
    simp [modulate]
  simp only [nextP, mul_add, mul_one, sum_add_distrib, mul_left_comm (P _) (ρ / 4),
    ← mul_sum, h, mul_zero, add_zero]

lemma cloud_bin (B : Finset (ZMod n)) (r : ZMod n) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : Finset (ZMod n), C ⊆ B ∧ (B.card : ℝ) * (δ / 16) ≤ C.card ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖ch r (x - y) - 1‖ ≤ δ := by
  let a (x : ZMod n) := Complex.arg (ch r x)
  let f (x : ZMod n) := ⌊(a x + 4) / δ⌋₊
  let m := ⌊8 / δ⌋₊ + 1
  have ha (x : ZMod n) : 0 ≤ a x + 4 ∧ a x + 4 ≤ 8 := by
    unfold a
    constructor <;> linarith [Complex.neg_pi_lt_arg (ch r x), Complex.arg_le_pi (ch r x),
      Real.pi_lt_four]
  have hr : ∀ x ∈ B, f x ∈ range m := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (ha x).2 hd.le)))
  have hm : (m : ℝ) * δ ≤ 16 := by
    have h := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ (8:ℝ) / δ by positivity))
    unfold m
    push_cast
    linarith
  have hs : (range m).card • ((B.card : ℝ) * (δ / 16)) ≤ B.card := by
    rw [card_range, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) B.card)]
  obtain ⟨i, _, hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hr
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) hs
  refine ⟨B.filter (fun x => f x = i), filter_subset _ _, hi, ?_⟩
  intro x hx y hy
  have hbin (z : ZMod n) (hz : f z = i) :
      i * δ ≤ a z + 4 ∧ a z + 4 < ((i:ℝ) + 1) * δ := by
    rw [← hz]
    exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (ha z).1 hd.le)),
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  have hab : ‖a x - a y‖ ≤ δ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hbin x (mem_filter.mp hx).2, hbin y (mem_filter.mp hy).2]
  have hex (z : ZMod n) : Complex.exp (Complex.I * a z) = ch r z := by
    have hn : ‖ch r z‖ = 1 := by simp [ch, ZMod.stdAddChar_apply]
    have h := Complex.norm_mul_exp_arg_mul_I (ch r z)
    rw [hn, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have heq : Complex.exp (Complex.I * ↑(a x - a y)) = ch r (x - y) := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hex, hex]
    unfold ch
    rw [mul_sub, AddChar.map_sub_eq_div]
  rw [← heq]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans hab



lemma cTriangle (r s h : ZMod n) :
    ‖ch (s+r) h - 1‖ ≤ ‖ch s h - 1‖ + ‖ch r h - 1‖ := by
  rw [cAdd, show ch s h * ch r h - 1 =
    (ch s h - 1) * ch r h + (ch r h - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, cNorm, mul_one]

lemma cNegNorm (r h : ZMod n) : ‖ch (-r) h - 1‖ = ‖ch r h - 1‖ := by
  rw [cNeg, ← map_one (conj : ℂ →+* ℂ), ← map_sub, Complex.norm_conj, map_one]

lemma cSupport (P : ZMod n → ℝ) (r : ZMod n) (u : ℂ) (ρ : ℝ)
    (h : ZMod n) (δ L : ℝ) (hr : ‖ch r h - 1‖ ≤ δ)
    (hs : ∀ s, coeff P s ≠ 0 → ‖ch s h - 1‖ ≤ L) :
    ∀ s, coeff (nextP P r u ρ) s ≠ 0 → ‖ch s h - 1‖ ≤ L + δ := by
  intro s hn
  by_cases h0 : coeff P s = 0
  · by_cases h1 : coeff P (s+r) = 0
    · have h2 : coeff P (s-r) ≠ 0 := by
        intro e
        apply hn
        simp [cStep, h0, h1, e]
      simpa only [sub_add_cancel] using (cTriangle r (s-r) h).trans (add_le_add (hs _ h2) hr)
    · have e := cTriangle (-r) (s+r) h
      rw [add_neg_cancel_right, cNegNorm] at e
      exact e.trans (add_le_add (hs _ h1) hr)
  · exact (hs _ h0).trans (le_add_of_nonneg_right ((norm_nonneg _).trans hr))

lemma cInitial (s : ZMod n) (hs : coeff (fun _ => 1) s ≠ 0) : s = 0 := by
  by_contra e
  apply hs
  simp only [coeff, Complex.ofReal_one, one_mul, ch]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n e)

lemma cLog (ρ z : ℝ) (hp : 0 < ρ) (hl : ρ ≤ 1) (hz : |z| ≤ 1) :
    0 < 1 + ρ / 4 * z ∧ ρ / 4 * z - ρ^2 / 8 ≤ Real.log (1 + ρ / 4 * z) := by
  let a := ρ / 4 * z
  have ha : |a| ≤ ρ / 4 := by
    unfold a
    rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 4)]
    simpa using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ρ / 4)
  obtain ⟨hb,hc⟩ := abs_le.mp ha
  have hd : 0 < 1 + a := by linarith
  refine ⟨hd, ?_⟩
  change a - ρ^2 / 8 ≤ Real.log (1 + a)
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one (ne_of_gt hd), le_div_iff₀ hd] at he
  have hf := mul_nonneg (sq_nonneg ρ) (show 0 ≤ a + 1/2 by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hb)]

lemma cChoice (A : Finset (ZMod n)) (r : ZMod n) (hs : 0 < ‖spec A r‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∑ x ∈ A, modulate r u x = ‖spec A r‖ := by
  let z := spec A r
  let u := conj z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hs.ne']
  have e : u * z = (‖z‖ : ℂ) := by
    unfold u
    rw [div_mul_eq_mul_div, mul_comm _ z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
    exact_mod_cast hs.ne'
  refine ⟨u,hu,?_⟩
  change ∑ x ∈ A, (u * ch r x).re = ‖z‖
  rw [← Complex.re_sum, ← mul_sum]
  exact congrArg Complex.re e

lemma cBound (r : ZMod n) (u : ℂ) (hu : ‖u‖ = 1) (x : ZMod n) :
    |modulate r u x| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, hu, cNorm, one_mul]

lemma cGain (P : ZMod n → ℝ) (hP : ∀ x, 0 < P x) (A : Finset (ZMod n))
    (ρ : ℝ) (hp : 0 < ρ) (hl : ρ ≤ 1) (r : ZMod n) (u : ℂ) (hu : ‖u‖ = 1)
    (hs : ρ * A.card ≤ ∑ x ∈ A, modulate r u x) :
    (∀ x, 0 < nextP P r u ρ x) ∧
    ∑ x ∈ A, Real.log (P x) + (A.card : ℝ) * ρ^2 / 8 ≤
      ∑ x ∈ A, Real.log (nextP P r u ρ x) := by
  have e (x : ZMod n) := cLog ρ _ hp hl (cBound r u hu x)
  refine ⟨fun x => mul_pos (hP x) (e x).1, ?_⟩
  have he := sum_le_sum (s := A) (fun x _ => add_le_add (le_refl (Real.log (P x))) (e x).2)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at he
  simp only [nextP, Real.log_mul (hP _).ne' (e _).1.ne', sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left hs hp.le]

lemma cRun (A : Finset (ZMod n)) (ha : 0 < (A.card : ℝ)) (ρ δ : ℝ)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (d : ℕ)
    (fail : ∀ (k : ℕ), k ≤ d → ∀ B : Finset (ZMod n), (n:ℝ) * (δ / 16)^k ≤ B.card →
      ∃ x ∈ B, ∃ y ∈ B, ∃ r, ρ * A.card ≤ ‖spec A r‖ ∧ (k:ℝ) * δ < ‖ch r (x-y) - 1‖) :
    ∀ k : ℕ, k ≤ d → ∃ (B : Finset (ZMod n)) (P : ZMod n → ℝ),
      (n:ℝ) * (δ / 16)^k ≤ B.card ∧ (∀ x, 0 < P x) ∧ (∑ x, P x) = n ∧
      (k:ℝ) * A.card * ρ^2 / 8 ≤ ∑ x ∈ A, Real.log (P x) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ s, coeff P s ≠ 0 → ‖ch s (x-y) - 1‖ ≤ (k:ℝ) * δ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨univ, fun _ => 1, ?_, fun _ => one_pos, ?_, ?_, ?_⟩
    · simp [ZMod.card]
    · simp [ZMod.card]
    · simp
    · intro x _ y _ s hs
      rw [cInitial s hs]
      simp [ch]
  | succ k ih =>
    intro hk
    have hk' : k ≤ d := Nat.le_of_succ_le hk
    obtain ⟨B,P,hB,hP,hm,he,hs⟩ := ih hk'
    obtain ⟨x,hx,y,hy,r,hr,hbad⟩ := fail k hk' B hB
    have hzero : coeff P r = 0 := by
      by_contra e
      exact hbad.not_ge (hs x hx y hy r e)
    obtain ⟨u,hu,heq⟩ := cChoice A r ((mul_pos hp ha).trans_le hr)
    obtain ⟨hpos,hgain⟩ := cGain P hP A ρ hp hl r u hu (hr.trans_eq heq.symm)
    obtain ⟨C,hCB,hC,hsmall⟩ := cloud_bin B r δ hd hd'
    refine ⟨C,nextP P r u ρ,?_,hpos,(cMass P r u ρ hzero).trans hm,?_,?_⟩
    · rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ δ / 16)).trans hC
    · rw [Nat.cast_succ]
      linarith only [he,hgain]
    · intro a ha' b hb'
      rw [Nat.cast_succ, add_mul, one_mul]
      exact cSupport P r u ρ _ δ _ (hsmall a ha' b hb') (hs a (hCB ha') b (hCB hb'))

lemma cLogBound (P : ZMod n → ℝ) (hP : ∀ x, 0 < P x) (hm : ∑ x, P x = n)
    (A : Finset (ZMod n)) (ha : 0 < (A.card : ℝ)) :
    ∑ x ∈ A, Real.log (P x) < (A.card : ℝ) * Real.log (2 * (n:ℝ) / A.card) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let c : ℝ := 2 * n / A.card
  have hc : 0 < c := by unfold c; positivity
  have he (x : ZMod n) : Real.log (P x) - Real.log c ≤ P x / c - 1 := by
    rw [← Real.log_div (hP x).ne' hc.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hP x) hc)
  have hl := sum_le_sum (s := A) (fun x _ => he x)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div] at hl
  have hs : ∑ x ∈ A, P x ≤ (n:ℝ) := by
    rw [← hm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => (hP x).le)
  have ht : (∑ x ∈ A, P x) / c < A.card := by
    rw [div_lt_iff₀ hc]
    unfold c
    rw [mul_div_cancel₀ _ ha.ne']
    linarith
  change _ < _ * Real.log c
  linarith only [hl,ht]

lemma cResult (A : Finset (ZMod n)) (ha : 0 < (A.card : ℝ)) (ρ ε : ℝ)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/8)
    (d : ℕ) (hd : 8 * Real.log (2 * (n:ℝ) / A.card) / ρ^2 ≤ d) :
    ∃ H : Finset (ZMod n), (n:ℝ) * (ε / (16 * (d+1:ℝ)))^d ≤ H.card ∧
      ∀ h ∈ H, ∀ r : ZMod n, ρ * A.card ≤ ‖spec A r‖ → ‖ch r h - 1‖ ≤ ε := by
  let δ : ℝ := ε / (d+1:ℝ)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hd0 : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  by_contra hnone
  have fail : ∀ (k : ℕ), k ≤ d → ∀ B : Finset (ZMod n), (n:ℝ) * (δ / 16)^k ≤ B.card →
      ∃ x ∈ B, ∃ y ∈ B, ∃ r, ρ * A.card ≤ ‖spec A r‖ ∧ (k:ℝ) * δ < ‖ch r (x-y) - 1‖ := by
    intro k hk B hB
    by_contra! hgood
    have hBpos : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast hBpos)
    apply hnone
    refine ⟨B.image (fun x => x-y),?_,?_⟩
    · rw [card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
      have heq : ε / (16 * (d+1:ℝ)) = δ / 16 := by unfold δ; field_simp
      rw [heq]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (by positivity : 0 ≤ δ / 16) (by linarith) hk) hn.le) hB
    · intro h hh r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      have hu : (k:ℝ) ≤ d + 1 := by
        have e : (k:ℝ) ≤ d := by exact_mod_cast hk
        linarith
      apply (hgood x hx y hy r hr).trans
      apply (mul_le_mul_of_nonneg_right hu hd0.le).trans
      unfold δ
      rw [mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)]
  obtain ⟨_,P,_,hP,hm,he,_⟩ := cRun A ha ρ δ hp hl hd0 hd1 d fail d le_rfl
  have hb := cLogBound P hP hm A ha
  rw [div_le_iff₀ (by positivity)] at hd
  linarith only [he,hb,mul_le_mul_of_nonneg_left hd ha.le]

private lemma ce_orth (b : ZMod n) : ∑ j, ch j b = if b = 0 then (n : ℂ) else 0 := by
  by_cases hb : b = 0
  · simp [hb, ZMod.card, ch]
  rw [if_neg hb]
  unfold ch
  simp_rw [mul_comm _ b]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hb)
private lemma ce_unit (r x : ZMod n) : ‖ch r x‖ = 1 := by simp [ch,ZMod.stdAddChar_apply]
private lemma ce_add (r x y : ZMod n) : ch r (x+y) = ch r x * ch r y := by
  simp [ch,mul_add,AddChar.map_add_eq_mul]
private lemma ce_sub (r x y : ZMod n) : ch r (x-y) = ch r x * star (ch r y) := by
  have h : ch r y * star (ch r y) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ce_unit]
    simp
  calc
    _ = ch r (x-y) * (ch r y * star (ch r y)) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc, ← ce_add, sub_add_cancel]

private lemma ce_parseval (A : Finset (ZMod n)) :
    ∑ r, ‖spec A r‖ ^ 2 = (n : ℝ) * A.card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have eq (r : ZMod n) : ((‖spec A r‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, ch r (x-y) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
    simp only [spec,star_sum,Finset.sum_mul,Finset.mul_sum,ce_sub]
    rw [Finset.sum_comm]
  simp_rw [eq]
  rw [sum_comm]
  trans ∑ _x ∈ A, (n:ℂ)
  · apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    simp [ce_orth,sub_eq_zero,hx]
  · simp [mul_comm]

private lemma ce_inv (A : Finset (ZMod n)) (t : ZMod n) :
    ∑ r, (spec A r)^2 * ch r (-t) = (n:ℂ) * ((A.filter fun x => t-x ∈ A).card : ℂ) := by
  have eq (r : ZMod n) : (spec A r)^2 * ch r (-t) =
      ∑ x ∈ A, ∑ y ∈ A, ch r (x+y + -t) := by
    simp only [spec,sq,Finset.sum_mul,Finset.mul_sum,ce_add]
    rw [Finset.sum_comm]
  simp_rw [eq]
  rw [sum_comm]
  trans ∑ x ∈ A, if t-x ∈ A then (n:ℂ) else 0
  · apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    have ee (y : ZMod n) : x + y + -t = 0 ↔ y = t-x := by
      rw [← sub_eq_add_neg, sub_eq_zero, eq_sub_iff_add_eq,add_comm x y]
    simp_rw [ce_orth,ee]
    simp
  · rw [← Finset.sum_filter];simp [mul_comm]

lemma cloud_end (A : Finset (ZMod n)) (ρ ε : ℝ) (hε : 0 < ε)
    (ht : (∑ r : ZMod n with ‖spec A r‖ < ρ * A.card, ‖spec A r‖^2) ≤ ε * n * A.card)
    (h : ZMod n) (hh : ∀ r : ZMod n, ρ * A.card ≤ ‖spec A r‖ → ‖ch r h - 1‖ ≤ ε) (t : ZMod n) :
    |(((A.filter fun x => t+h-x ∈ A).card : ℝ) - ((A.filter fun x => t-x ∈ A).card : ℝ))| ≤ 3 * ε * A.card := by
  let D (r : ZMod n) := spec A r ^ 2 * ch r (-(t+h)) - spec A r ^ 2 * ch r (-t)
  have bound (r : ZMod n) :
      ‖D r‖ ≤ ε * ‖spec A r‖ ^ 2 +
        (if ‖spec A r‖ < ρ * A.card then 2 * ‖spec A r‖ ^ 2 else 0) := by
    have e : D r = (spec A r ^ 2 * ch r (-(t+h))) * (1 - ch r h) := by
      dsimp [D]
      rw [mul_sub,mul_one,mul_assoc,←ce_add,show -(t+h)+h = -t by abel]
    rw [e,norm_mul,norm_mul,norm_pow,ce_unit,mul_one,norm_sub_rev]
    split_ifs with hs
    · have lt := norm_sub_le (ch r h) 1
      rw [ce_unit,norm_one] at lt
      nlinarith [mul_le_mul_of_nonneg_left lt (sq_nonneg ‖spec A r‖),mul_nonneg hε.le (sq_nonneg ‖spec A r‖)]
    · rw [add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (hh r (not_lt.mp hs)) (sq_nonneg _)
  have le := (norm_sum_le _ D).trans (Finset.sum_le_sum (s := univ) (fun r _ => bound r))
  rw [sum_add_distrib,←sum_filter,←mul_sum,←mul_sum,ce_parseval] at le
  dsimp only [D] at le
  rw [sum_sub_distrib,ce_inv,ce_inv,←mul_sub,norm_mul,Complex.norm_natCast] at le
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at le
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn
  linarith only [le,ht]

end Cloud

theorem Conjectures.Goldbach.ChangHoleCloud : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)), A.Nonempty →
    ∀ (ρ ε : ℝ), 0 < ρ → ρ ≤ 1 → 0 < ε → ε ≤ 1/8 →
    let F := fun r : ZMod n => ∑ x ∈ A, (ZMod.stdAddChar (r*x) : ℂ)
    let R := fun t : ZMod n => ((A.filter fun x => t-x ∈ A).card : ℝ)
    let d := ⌈8 * Real.log (2 * (n:ℝ) / A.card) / ρ^2⌉₊
    (∑ r : ZMod n with ‖F r‖ < ρ * A.card, ‖F r‖^2) ≤ ε * n * A.card →
    ∃ H : Finset (ZMod n), (n:ℝ) * (ε / (16 * (d+1:ℝ)))^d ≤ H.card ∧
      ∀ h ∈ H, ∀ t : ZMod n, |R (t+h) - R t| ≤ 3 * ε * A.card) := by
  classical
  intro n inst A ha ρ ε hp hl hε hε'
  dsimp only
  intro ht
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  obtain ⟨H,hH,hgood⟩ := Cloud.cResult A ha' ρ ε hp hl hε hε' _ (Nat.le_ceil _)
  exact ⟨H,hH,fun h hh => Cloud.cloud_end A ρ ε hε ht h (hgood h hh)⟩
