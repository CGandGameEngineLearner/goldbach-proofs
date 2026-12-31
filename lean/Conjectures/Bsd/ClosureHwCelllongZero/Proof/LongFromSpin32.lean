import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

namespace LongFromSpin32
open Filter Conjectures.Bsd.SeedEc Conjectures.Bsd.SeedTests.Window

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
  {P : Palette} {X U D D' c ζ : ℝ}

/-- A larger diagonal allowance preserves every witness and every return. -/
lemma weaken {spin : Bool} (h : CellBound S θ χ spin P X U D c ζ) (hd : D ≤ D') :
    CellBound S θ χ spin P X U D' c ζ := by
  obtain ⟨T,δ,hδ,ret⟩ := h
  refine ⟨T,δ,hδ,?_⟩
  intro p hp ht k hk he
  obtain ⟨R,layout⟩ := ret p hp ht k hk he
  refine ⟨R,?_⟩
  intro n s x m σ hx hs hm t a
  exact (layout n s x m σ hx hs hm t a).trans
    (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A constant labeling makes the signed inequality an unsigned one. -/
lemma forget (h : CellBound S θ χ true P X U D c ζ) :
    CellBound S θ χ false P X U D c ζ := by
  obtain ⟨T,δ,hδ,ret⟩ := h
  refine ⟨T,δ,hδ,?_⟩
  intro p hp ht k hk he
  obtain ⟨R,layout⟩ := ret p hp ht k hk he
  refine ⟨R,?_⟩
  intro n s x m σ hx hs hm t a
  simpa [mark] using layout n s x m (fun _ => false) hx hs hm t a

def Spin (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 →
    (∀ a : ℝ, 2*X^4 ≤ P.c a) → P.n = 1 →
    CellBound S θ χ true P X (X^27) (X^10 / 2) 0 1

def Debit (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → c < (r : ℝ) →
    ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 →
      (∀ a : ℝ, 2*X^4 ≤ P.c a) → P.n = 1 →
      CellBound S θ χ false P X (X^27) (X^24 / 2) c 1

lemma long_zero (spin : Spin S θ χ) : CellLong S θ χ 0 := by
  intro c hc
  have hc' : c ≤ 0 := by simpa using hc.le
  refine ⟨0,hc',24,by decide,?_⟩
  unfold Spin at spin
  filter_upwards [eventually_ge_atTop (1 : ℝ),spin] with X hx h P hp hl hn
  have h10 : CellBound S θ χ true P X (X^27) (X^10) 0 1 :=
    weaken (h P hp hl hn) (half_le_self (by positivity))
  exact ⟨h10,weaken (forget h10) (pow_le_pow_right₀ hx (by decide : 10 ≤ 24))⟩

lemma long_rank {r : ℕ} (spin : Spin S θ χ) (debit : Debit S θ χ r) :
    CellLong S θ χ r := by
  by_cases hr : r = 0
  · subst r
    exact long_zero spin
  intro c hc
  have hpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  let d := max c ((r : ℝ) / 2)
  have hd : 0 < d := lt_of_lt_of_le (half_pos hpos) (le_max_right _ _)
  have hlt : d < (r : ℝ) := max_lt hc (half_lt_self hpos)
  refine ⟨d,le_max_left _ _,24,by decide,?_⟩
  unfold Spin at spin
  filter_upwards [eventually_ge_atTop (1 : ℝ),spin,debit d hd hlt] with X hx h h' P hp hl hn
  exact ⟨weaken (h P hp hl hn) (half_le_self (by positivity)),
    weaken (h' P hp hl hn) (half_le_self (by positivity))⟩

theorem celllong_zero
    (spin : ∀ (e : Env) (S : Set Nat.Primes), (∀ p ∈ S, p ∉ e.bad) → Spin S e.θ e.flip)
    (e : Env) (S : Set Nat.Primes) (hg : ∀ p ∈ S, p ∉ e.bad) (_hf : Sᶜ.Finite) :
    CellLong S e.θ e.flip 0 :=
  long_zero (spin e S hg)

theorem celllong_rank
    (spin : ∀ (e : Env) (S : Set Nat.Primes), (∀ p ∈ S, p ∉ e.bad) → Spin S e.θ e.flip)
    (debit : ∀ (e : Env) (S : Set Nat.Primes), e.Untwisted →
      (∀ p ∈ S, p ∉ e.bad) → Debit S e.θ e.flip e.r)
    (e : Env) (S : Set Nat.Primes) (hu : e.Untwisted) (hg : ∀ p ∈ S, p ∉ e.bad)
    (_hf : Sᶜ.Finite) : CellLong S e.θ e.flip e.r :=
  long_rank (spin e S hg) (debit e S hu hg)
end LongFromSpin32
