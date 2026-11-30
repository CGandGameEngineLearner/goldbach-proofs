import Mathlib

/-!
# Window-interface: how the certificate rows plug into a Lean proof

This file is the **interface** between the enclosure tables
(`cert_a.txt`, `cert_b.txt`; format `q a l r L U`, scale `10⁶`) and the window
statement

    |ψ(n;q,a) − n/φ(q)| ≤ 4√n + log n        (8·10⁹ ≤ n ≤ 10¹², 3 ≤ q ≤ 105).

It is deliberately stated for an abstract monotone `f` and modulus `B`; the
concrete instantiation in the proof development is

    f = psiAP q a        (the von Mangoldt sum over one residue class)
    B = φ(q)

with `f` monotone (adding more terms only increases the sum).

**This is not a proof of the window segment.** `Encl` is a hypothesis: the
numbers come from an external computation. What is proved here is the reduction

    (every row satisfies Encl and the corridor) ⟹ (the window statement),

so that the *only* remaining obligation is the data itself (or, equivalently,
BMOR Theorem 1.9, which `window_of_thm19` consumes directly).
-/

namespace WindowInterface

/-- One certificate row: `L ≤ f l` and `f r ≤ U`. -/
def Encl (f : ℕ → ℝ) (l r : ℕ) (L U : ℝ) : Prop := L ≤ f l ∧ f r ≤ U

/-- The corridor condition evaluated at the left endpoint. -/
def Corridor (B l r L U : ℝ) : Prop :=
  max (r / B - L) (U - l / B) ≤ 4 * Real.sqrt l + Real.log l

/-- A single row gives the bound on its whole interval, using monotonicity. -/
theorem row_gives_window {f : ℕ → ℝ} (hf : Monotone f) {B : ℝ} (hB : 0 < B)
    {l r n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (hnr : n ≤ r)
    {L U : ℝ} (hrow : Encl f l r L U) (hcorr : Corridor B l r L U) :
    |f n - (n : ℝ) / B| ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ) := by
  have h1 : L ≤ f n := hrow.1.trans (hf hln)
  have h2 : f n ≤ U := (hf hnr).trans hrow.2
  have hnl : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnr' : (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
  have hsqrt : Real.sqrt (l : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnl
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlog : Real.log (l : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hlR hnl
  have hlnB : (l : ℝ) / B ≤ (n : ℝ) / B := div_le_div_of_nonneg_right hnl (le_of_lt hB)
  have hnrB : (n : ℝ) / B ≤ (r : ℝ) / B := div_le_div_of_nonneg_right hnr' (le_of_lt hB)
  have hkey : |f n - (n : ℝ) / B| ≤ max ((r : ℝ) / B - L) (U - (l : ℝ) / B) := by
    rw [abs_le]
    constructor
    · have hmax : -(max ((r : ℝ) / B - L) (U - (l : ℝ) / B)) ≤ L - (r : ℝ) / B := by
        have := le_max_left ((r : ℝ) / B - L) (U - (l : ℝ) / B)
        linarith
      linarith [hmax, h1, hnrB]
    · have hmax : U - (l : ℝ) / B ≤ max ((r : ℝ) / B - L) (U - (l : ℝ) / B) :=
        le_max_right _ _
      linarith [hmax, h2, hlnB]
  calc |f n - (n : ℝ) / B|
      ≤ max ((r : ℝ) / B - L) (U - (l : ℝ) / B) := hkey
    _ ≤ 4 * Real.sqrt (l : ℝ) + Real.log (l : ℝ) := hcorr
    _ ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ) := by linarith

/-- Rows covering `[lo, hi]` give the window statement on the whole range. -/
theorem window_of_rows {f : ℕ → ℝ} (hf : Monotone f) {B : ℝ} (hB : 0 < B)
    {lo hi : ℕ}
    (cover : ∀ n : ℕ, lo ≤ n → n ≤ hi →
      ∃ (l r : ℕ) (L U : ℝ), 1 ≤ l ∧ l ≤ n ∧ n ≤ r ∧ Encl f l r L U ∧ Corridor B l r L U) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi →
      |f n - (n : ℝ) / B| ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ) := by
  intro n hn hn'
  obtain ⟨l, r, L, U, hl, hln, hnr, hrow, hcorr⟩ := cover n hn hn'
  exact row_gives_window hf hB hl hln hnr hrow hcorr

end WindowInterface
