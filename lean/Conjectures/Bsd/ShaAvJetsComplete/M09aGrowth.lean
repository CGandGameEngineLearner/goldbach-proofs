import Conjectures.Bsd.ClosureShaAvArenaV2

/-!
Pure-germ transport helpers and `Growth`/`HasSt`/`sts` lemmas for
`Conjectures.Bsd.ShaAvArenaV2`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/NSA/StdPart.lean
  OAI/NumberTheory/ShaFiniteness/Op/PortCoeff.lean (`map_inverse`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Filter Classical

/-! ## Generic `map_inverse` and pure-germ transport helpers -/

lemma map_inverse {R T : Type*} [MonoidWithZero R] [MonoidWithZero T]
    {F : Type*} [FunLike F R T] [MonoidHomClass F R T] (f : F) {r : R} (h : IsUnit r) :
    f (Ring.inverse r) = Ring.inverse (f r) := by
  apply (h.map f).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, Ring.mul_inverse_cancel _ (h.map f)]

lemma payload_fromPayload {I : Obj.{0}} (d : GermKit.G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

lemma eventually_reidx_iff {j : Stage} (r : Reidx j) (Q : Sample → Prop) :
    (∀ᶠ k in base r.stage, Q (r k)) ↔ ∀ᶠ k in base j, Q k := by
  change (∀ᶠ k in full, Q (r (trim r.stage k))) ↔ ∀ᶠ k in full, Q (trim j k)
  exact Filter.eventually_congr (r.eqv.mono fun k hk => by
    simp only [Function.comp_apply] at hk; rw [hk])

lemma germ_reidx {j : Stage} {α : Type} (r : Reidx j) (x : Sample → α) :
    germ r.stage (fun k => x (r k)) = germ j x := by
  apply (germEquiv α).injective
  simp only [germ, Equiv.apply_symm_apply]
  exact g_reidx r x

lemma germ_eq_iff {j : Stage} {α : Type} {x y : Sample → α} :
    germ j x = germ j y ↔ ∀ᶠ k in base j, x k = y k := by
  constructor
  · intro h
    have := congrArg (germEquiv α) h
    simp only [germ, Equiv.apply_symm_apply] at this
    exact geq.mp this
  · intro h
    apply (germEquiv α).injective
    simp only [germ, Equiv.apply_symm_apply]
    exact geq.mpr h

lemma germ_le_iff {j : Stage} {α : Type} [Preorder α] {x y : Sample → α} :
    (germ j x ≤ germ j y) ↔ ∀ᶠ k in base j, x k ≤ y k :=
  hyPred₂_iff (· ≤ ·)

lemma germ_lt_iff {j : Stage} {α : Type} [Preorder α] {x y : Sample → α} :
    (germ j x < germ j y) ↔ ∀ᶠ k in base j, x k < y k :=
  hyPred₂_iff (· < ·)

lemma germ_add {j : Stage} {α : Type} [Add α] (x y : Sample → α) :
    germ j x + germ j y = germ j (fun k => x k + y k) :=
  hyMap₂_germ (· + ·) j x y

lemma germ_mul {j : Stage} {α : Type} [Mul α] (x y : Sample → α) :
    germ j x * germ j y = germ j (fun k => x k * y k) :=
  hyMap₂_germ (· * ·) j x y

lemma germ_div {j : Stage} {α : Type} [Div α] (x y : Sample → α) :
    germ j x / germ j y = germ j (fun k => x k / y k) :=
  hyMap₂_germ (· / ·) j x y

lemma germ_sub {j : Stage} {α : Type} [Sub α] (x y : Sample → α) :
    germ j x - germ j y = germ j (fun k => x k - y k) :=
  hyMap₂_germ (· - ·) j x y

lemma germ_neg {j : Stage} {α : Type} [Neg α] (x : Sample → α) :
    -germ j x = germ j (fun k => -x k) :=
  hyMap_germ Neg.neg j x

lemma g_type_eq {j₁ j₂ : Stage} {α₁ α₂ : Sample → Type} (h : g j₁ α₁ = g j₂ α₂) :
    let j := j₁.joint j₂
    let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
    let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
    ∀ᶠ k in base j, α₁ (r₁ k) = α₂ (r₂ k) := by
  intro j r₁ r₂
  exact geq.mp ((g_reidx r₁ α₁).trans (h.trans (g_reidx r₂ α₂).symm))

lemma g_val_eq {α : Type} {j₁ j₂ : Stage} {x₁ x₂ : Sample → α} (h : g j₁ x₁ = g j₂ x₂) :
    let j := j₁.joint j₂
    let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
    let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
    ∀ᶠ k in base j, x₁ (r₁ k) = x₂ (r₂ k) := by
  intro j r₁ r₂
  exact geq.mp ((g_reidx r₁ x₁).trans (h.trans (g_reidx r₂ x₂).symm))

lemma pay_heq_of_eq {j₁ j₂ : Stage} {α₁ α₂ : Sample → Type}
    {f₁ : ∀ k, α₁ k} {f₂ : ∀ k, α₂ k}
    (h : pay j₁ f₁ = pay j₂ f₂) :
    let j := j₁.joint j₂
    let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
    let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
    ∀ᶠ k in base j, α₁ (r₁ k) = α₂ (r₂ k) ∧ HEq (f₁ (r₁ k)) (f₂ (r₂ k)) := by
  intro j r₁ r₂
  have he : pay j (fun k => f₁ (r₁ k)) = pay j (fun k => f₂ (r₂ k)) :=
    (pay_reidx r₁ f₁).trans (h.trans (pay_reidx r₂ f₂).symm)
  exact (geq.mp he).mono fun k hk => D.mk.inj hk

/-! ## `std`, `Growth`, `HasSt`, and `sts` algebra -/

lemma std_zero : std (0 : ℝ) = 0 := rfl
lemma std_one : std (1 : ℝ) = 1 := rfl
lemma std_two : std (2 : ℝ) = 2 := rfl

lemma std_neg (a : ℝ) : std (-a) = -std a :=
  eq_neg_of_add_eq_zero_left (by rw [← std_add, neg_add_cancel]; rfl)

lemma std_sub (a b : ℝ) : std (a - b) = std a - std b := by
  rw [sub_eq_add_neg, std_add, std_neg, sub_eq_add_neg]

lemma std_pow (a : ℝ) (n : ℕ) : std (a ^ n) = std a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, std_one]
  | succ n ih => rw [pow_succ, pow_succ, std_mul, ih]

lemma std_abs (a : ℝ) : std |a| = |std a| := by
  cases le_total 0 a with
  | inl h =>
    rw [abs_of_nonneg h, abs_of_nonneg (std_strictMono.monotone h)]
  | inr h =>
    rw [abs_of_nonpos h, abs_of_nonpos (std_strictMono.monotone h), std_neg]

private lemma hy_max_two : max (2 : Hy ℝ) |2| = 2 := by
  have h2 : (0 : Hy ℝ) < 2 := std_strictMono (by norm_num : (0 : ℝ) < 2)
  rw [abs_of_pos h2, max_self]

private lemma hy_two_nonneg : (0 : Hy ℝ) ≤ 2 :=
  std_strictMono.monotone (by norm_num : (0 : ℝ) ≤ 2)

private lemma hy_one_le_two : (1 : Hy ℝ) ≤ 2 :=
  std_strictMono.monotone (by norm_num : (1 : ℝ) ≤ 2)

private lemma hy_zero_lt_one : (0 : Hy ℝ) < 1 :=
  std_strictMono (by norm_num : (0 : ℝ) < 1)

lemma HasSt.of_std (a : ℝ) : HasSt (std a) a := by
  change Much 2 (std a - std a) 1
  rw [sub_self]
  intro ⟨n, hn⟩
  simp only [abs_zero, abs_one, mul_zero] at hn
  linarith [hy_zero_lt_one]

lemma HasSt.zero : HasSt (0 : Hy ℝ) 0 := HasSt.of_std 0
lemma HasSt.one : HasSt (1 : Hy ℝ) 1 := HasSt.of_std 1

lemma Much.of_le_pow {g x y : Hy ℝ} (h : Much g x y) {k : ℕ} {z : Hy ℝ}
    (hz : |z| ≤ max 2 |g| ^ k * |x|) : Much g z y := by
  intro ⟨n, hn⟩
  have hnn : 0 ≤ max 2 |g| := le_trans hy_two_nonneg (le_max_left ..)
  exact h ⟨n + k, by
    calc |y| ≤ max 2 |g| ^ n * |z| := hn
      _ ≤ max 2 |g| ^ n * (max 2 |g| ^ k * |x|) :=
          mul_le_mul_of_nonneg_left hz (pow_nonneg hnn _)
      _ = max 2 |g| ^ (n + k) * |x| := by rw [pow_add, mul_assoc]⟩

lemma Much.add {g x y z : Hy ℝ} (hx : Much g x z) (hy : Much g y z) : Much g (x + y) z := by
  intro ⟨n, hn⟩
  have hnn : 0 ≤ max 2 |g| := le_trans hy_two_nonneg (le_max_left ..)
  have hstep : ∀ {a b : Hy ℝ}, |a| ≤ |b| → |x + y| ≤ |a| + |b| →
      |z| ≤ max 2 |g| ^ (n + 1) * |b| := fun {a b} hab hxy => by
    calc |z| ≤ max 2 |g| ^ n * |x + y| := hn
      _ ≤ max 2 |g| ^ n * (|a| + |b|) := mul_le_mul_of_nonneg_left hxy (pow_nonneg hnn _)
      _ ≤ max 2 |g| ^ n * (2 * |b|) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hnn _)
      _ ≤ max 2 |g| ^ n * (max 2 |g| * |b|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
            (pow_nonneg hnn _)
      _ = max 2 |g| ^ (n + 1) * |b| := by rw [pow_succ, mul_assoc]
  by_cases hxy : |x| ≤ |y|
  · exact hy ⟨n + 1, hstep hxy (abs_add_le x y)⟩
  · push Not at hxy
    exact hx ⟨n + 1, hstep hxy.le (by rw [add_comm]; exact abs_add_le y x)⟩

lemma Much.lt_std {g x : Hy ℝ} (h : Much g x 1) {ε : ℝ} (hε : 0 < ε) : |x| < std ε := by
  by_contra hge
  push Not at hge
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm' : 1 ≤ (m : ℝ) * ε := by linarith [(div_lt_iff₀ hε).mp hm]
  have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hnn : 0 ≤ max 2 |g| := le_trans hy_two_nonneg (le_max_left ..)
  have hpow : std (1 : ℝ) ≤ max 2 |g| ^ m * std ε := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * ε := hm'.trans (mul_le_mul_of_nonneg_right h2m hε.le)
    calc std (1 : ℝ) ≤ std ((2 : ℝ) ^ m * ε) := std_strictMono.monotone h1
      _ = std 2 ^ m * std ε := by rw [std_mul, std_pow]
      _ ≤ max 2 |g| ^ m * std ε :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy_two_nonneg (le_max_left ..) _)
            (std_strictMono.monotone hε.le)
  exact h ⟨m, by
    rw [std_one] at hpow
    simpa [abs_one] using hpow.trans (mul_le_mul_of_nonneg_left hge (pow_nonneg hnn _))⟩

lemma HasSt.add {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) := by
  change Much 2 ((x + y) - std (a + b)) 1
  rw [std_add, show x + y - (std a + std b) = (x - std a) + (y - std b) by ring]
  exact Much.add hx hy

lemma HasSt.le {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    a ≤ b ↔ AlmostLE 2 x y := by
  constructor
  · intro hab
    change Much 2 (max (x - y) 0) 1
    have hdiff : max (x - y) 0 ≤ max (x - std a) 0 + max (std b - y) 0 := by
      have h1 : x - y ≤ (x - std a) + (std b - y) := by linarith [std_strictMono.monotone hab]
      exact max_le (h1.trans (add_le_add (le_max_left ..) (le_max_left ..)))
        (add_nonneg (le_max_right ..) (le_max_right ..))
    have hsum : Much 2 (max (x - std a) 0 + max (std b - y) 0) 1 := by
      apply Much.add
      · exact Much.of_le_pow hx (k := 0) (by
          rw [pow_zero, one_mul, abs_of_nonneg (le_max_right ..)]
          exact max_le (le_abs_self _) (abs_nonneg _))
      · have hy' : Much 2 (std b - y) 1 := fun ⟨n, hn⟩ => hy ⟨n, by rwa [abs_sub_comm]⟩
        exact Much.of_le_pow hy' (k := 0) (by
          rw [pow_zero, one_mul, abs_of_nonneg (le_max_right ..)]
          exact max_le (le_abs_self _) (abs_nonneg _))
    exact Much.of_le_pow hsum (k := 0) (by
      rw [pow_zero, one_mul, abs_of_nonneg (le_max_right ..),
        abs_of_nonneg (add_nonneg (le_max_right ..) (le_max_right ..))]
      exact hdiff)
  · intro hle
    by_contra hab; push Not at hab
    let ε := (a - b) / 3
    have hε : 0 < ε := by change 0 < (a - b) / 3; linarith
    have h1 : -std ε < x - std a ∧ x - std a < std ε := abs_lt.mp (Much.lt_std hx hε)
    have h2 : -std ε < y - std b ∧ y - std b < std ε := abs_lt.mp (Much.lt_std hy hε)
    have h3 : -std ε < max (x - y) 0 ∧ max (x - y) 0 < std ε := abs_lt.mp (Much.lt_std hle hε)
    have hmax : x - y ≤ max (x - y) 0 := le_max_left ..
    have heq : std a - std b = std ε + std ε + std ε := by
      rw [← std_sub, ← std_add, ← std_add]; congr 1; change a - b = _; ring
    linarith

lemma HasSt.unique {x : Hy ℝ} {a b : ℝ} (ha : HasSt x a) (hb : HasSt x b) : a = b := by
  have hle : AlmostLE 2 x x := by
    change Much 2 (max (x - x) 0) 1
    rw [sub_self, max_self]
    intro ⟨n, hn⟩
    simp only [abs_zero, mul_zero, abs_one] at hn
    linarith [hy_zero_lt_one]
  exact le_antisymm ((HasSt.le ha hb).mpr hle) ((HasSt.le hb ha).mpr hle)

lemma HasSt.max_eq {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (Max.max x y) (Max.max a b) := by
  change Much 2 (Max.max x y - std (Max.max a b)) 1
  rw [std_strictMono.monotone.map_max]
  have hbd : |Max.max x y - Max.max (std a) (std b)| ≤ |x - std a| + |y - std b| := by
    have h1 := max_le_max (show x ≤ std a + |x - std a| by linarith [le_abs_self (x - std a)])
      (show y ≤ std b + |y - std b| by linarith [le_abs_self (y - std b)])
    have h2 : Max.max (std a + |x - std a|) (std b + |y - std b|) ≤
        Max.max (std a) (std b) + (|x - std a| + |y - std b|) :=
      max_le (add_le_add (le_max_left ..) (le_add_of_nonneg_right (abs_nonneg _)))
        (add_le_add (le_max_right ..) (le_add_of_nonneg_left (abs_nonneg _)))
    have h3 := max_le_max (show std a ≤ x + |x - std a| by linarith [neg_le_abs (x - std a)])
      (show std b ≤ y + |y - std b| by linarith [neg_le_abs (y - std b)])
    have h4 : Max.max (x + |x - std a|) (y + |y - std b|) ≤
        Max.max x y + (|x - std a| + |y - std b|) :=
      max_le (add_le_add (le_max_left ..) (le_add_of_nonneg_right (abs_nonneg _)))
        (add_le_add (le_max_right ..) (le_add_of_nonneg_left (abs_nonneg _)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxa : Much 2 |x - std a| 1 :=
    Much.of_le_pow hx (k := 0) (by rw [pow_zero, one_mul, abs_abs]; exact le_rfl)
  have hyb : Much 2 |y - std b| 1 :=
    Much.of_le_pow hy (k := 0) (by rw [pow_zero, one_mul, abs_abs]; exact le_rfl)
  exact Much.of_le_pow (Much.add hxa hyb) (k := 0) (by
    rw [pow_zero, one_mul]; exact hbd.trans (le_abs_self _))

lemma HasSt.mul {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x * y) (a * b) := by
  change Much 2 (x * y - std (a * b)) 1
  rw [std_mul, show x * y - std a * std b = x * (y - std b) + (x - std a) * std b by ring]
  have hx_bd : |x| ≤ std (|a| + 1) := by
    have h1 : |x - std a| < std 1 := Much.lt_std hx one_pos
    have h2 : |x| ≤ |std a| + |x - std a| := by simpa using abs_add_le (std a) (x - std a)
    rw [std_add, std_abs]; linarith
  have h1 : Much 2 (x * (y - std b)) 1 := by
    intro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (|a| + 1)
    have h2m : std (|a| + 1) ≤ (2 : Hy ℝ) ^ m := by
      have : |a| + 1 ≤ (2 : ℝ) ^ m := hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
      calc std (|a| + 1) ≤ std ((2 : ℝ) ^ m) := std_strictMono.monotone this
        _ = (2 : Hy ℝ) ^ m := by rw [std_pow, std_two]
    exact hy ⟨n + m, by
      rw [hy_max_two] at hn ⊢
      calc |1| ≤ 2 ^ n * |x * (y - std b)| := hn
        _ = 2 ^ n * (|x| * |y - std b|) := by rw [abs_mul]
        _ ≤ 2 ^ n * (2 ^ m * |y - std b|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hx_bd.trans h2m) (abs_nonneg _))
              (pow_nonneg hy_two_nonneg _)
        _ = 2 ^ (n + m) * |y - std b| := by rw [pow_add, mul_assoc]⟩
  have h2 : Much 2 ((x - std a) * std b) 1 := by
    intro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := exists_nat_gt |b|
    have hbm : |std b| ≤ (2 : Hy ℝ) ^ m := by
      have : |b| ≤ (2 : ℝ) ^ m := hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
      rw [← std_abs]
      calc std |b| ≤ std ((2 : ℝ) ^ m) := std_strictMono.monotone this
        _ = (2 : Hy ℝ) ^ m := by rw [std_pow, std_two]
    exact hx ⟨n + m, by
      rw [hy_max_two] at hn ⊢
      calc |1| ≤ 2 ^ n * |(x - std a) * std b| := hn
        _ = 2 ^ n * (|x - std a| * |std b|) := by rw [abs_mul]
        _ ≤ 2 ^ n * (|x - std a| * 2 ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm (abs_nonneg _))
              (pow_nonneg hy_two_nonneg _)
        _ = 2 ^ (n + m) * |x - std a| := by rw [pow_add]; ring⟩
  exact Much.add h1 h2

lemma has_sts {x : Hy ℝ} (h0 : 0 ≤ x) (h1 : ∃ c : ℝ, x ≤ std c) : HasSt x (sts x) := by
  have hne : {a : ℝ | std a ≤ x}.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove {a : ℝ | std a ≤ x} := by
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, fun a ha => std_strictMono.le_iff_le.mp (ha.trans hc)⟩
  change Much 2 (x - std (sSup {a : ℝ | std a ≤ x})) 1
  intro ⟨n, hn⟩
  let s := sSup {a : ℝ | std a ≤ x}
  let ε : ℝ := 1 / (2 : ℝ) ^ (n + 1)
  have hε : 0 < ε := by positivity
  have hhi : x < std (s + ε) := by
    by_contra hge; push Not at hge
    linarith [le_csSup hbdd hge]
  have hlo : std (s - ε) < x := by
    obtain ⟨a, ha, has⟩ := exists_lt_of_lt_csSup hne (show s - ε < s by linarith)
    exact (std_strictMono has).trans_le ha
  have hdiff : |x - std s| < std ε := by
    have hs1 : std (s + ε) = std s + std ε := std_add s ε
    have hs2 : std (s - ε) = std s - std ε := std_sub s ε
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [hy_max_two, abs_one] at hn
  have hmul : (2 : Hy ℝ) ^ n * std ε = std (1 / 2) := by
    have : (2 : ℝ) ^ n * ε = 1 / 2 := by unfold ε; field_simp; ring
    rw [← std_two, ← std_pow, ← std_mul, this]
  have hlt : std (1 : ℝ) < std (1 / 2) := by
    calc (1 : Hy ℝ) ≤ (2 : Hy ℝ) ^ n * |x - std s| := hn
      _ < (2 : Hy ℝ) ^ n * std ε := mul_lt_mul_of_pos_left hdiff (pow_pos (std_strictMono (by norm_num : (0 : ℝ) < 2)) _)
      _ = std (1 / 2) := hmul
  have : (1 : ℝ) < 1 / 2 := std_strictMono.lt_iff_lt.mp hlt
  norm_num at this

lemma HasSt.sts_eq {x : Hy ℝ} {a : ℝ} (h : HasSt x a) : sts x = a := by
  have hup : x ≤ std (a + 1) := by
    have hlt : -std 1 < x - std a ∧ x - std a < std 1 := abs_lt.mp (Much.lt_std h one_pos)
    rw [std_add]; linarith
  have hbdd : BddAbove {c : ℝ | std c ≤ x} :=
    ⟨a + 1, fun c hc => std_strictMono.le_iff_le.mp (hc.trans hup)⟩
  have hlo : ∀ b < a, b ≤ sts x := fun b hb => by
    have hlt : -std (a - b) < x - std a ∧ x - std a < std (a - b) :=
      abs_lt.mp (Much.lt_std h (sub_pos.mpr hb))
    have : std a - std (a - b) = std b := by rw [← std_sub]; congr 1; ring
    exact le_csSup hbdd (show EmbedStd.up b ≤ x by change std b ≤ x; linarith)
  have hmem0 : a - 1 ∈ {c : ℝ | EmbedStd.up c ≤ x} := by
    have hlt : -std 1 < x - std a ∧ x - std a < std 1 := abs_lt.mp (Much.lt_std h one_pos)
    have : std (a - 1) = std a - std 1 := std_sub a 1
    change std (a - 1) ≤ x; linarith
  have hhi : sts x ≤ a := csSup_le ⟨a - 1, hmem0⟩ fun c hc => by
    change std c ≤ x at hc
    by_contra hca; push Not at hca
    have hlt : -std (c - a) < x - std a ∧ x - std a < std (c - a) :=
      abs_lt.mp (Much.lt_std h (sub_pos.mpr hca))
    have : std c - std a = std (c - a) := (std_sub c a).symm
    linarith
  exact le_antisymm hhi (le_of_forall_lt_imp_le_of_dense hlo)

lemma HasSt.of_grow {x : Hy ℝ} (h0 : 0 ≤ x) (hb : Grow 2 x 1) : HasSt x (sts x) := by
  obtain ⟨n, hn⟩ := hb
  rw [hy_max_two, abs_of_nonneg h0, abs_one, mul_one] at hn
  exact has_sts h0 ⟨(2 : ℝ) ^ n, by rw [std_pow, std_two]; exact hn⟩

lemma cast_pos {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) : 0 < hnatToReal n := by
  by_contra hle; push Not at hle
  have h0 : 0 ≤ hnatToReal n := by
    obtain ⟨j, nv, hnv⟩ := g_surj ℕ (germEquiv ℕ n)
    have : n = germ j nv := (germEquiv ℕ).injective (by simp [germ, hnv])
    rw [this, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const j 0).symm]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have heq : hnatToReal n = 0 := le_antisymm hle h0
  exact hn ⟨0, by simp [heq]⟩

end Conjectures.Bsd.ShaAvJetsComplete
