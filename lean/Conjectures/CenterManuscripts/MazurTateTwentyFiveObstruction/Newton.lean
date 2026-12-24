import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NewtonUnits

namespace M25

open PadicInt

variable {p : ℕ} [Fact p.Prime] {g z : ℤ_[p]}

theorem residue_dvd {a : ℤ_[p]} : toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem residue_unit {a : ℤ_[p]} (ha : toZMod a ≠ 0) : IsUnit a := by
  by_contra hn
  apply ha
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact hn

private theorem residue_val {a : ℤ_[p]} (ha : a ≠ 0) :
    toZMod a = 0 ↔ 1 ≤ a.valuation := by
  rw [residue_dvd, ← mem_span_pow_iff_le_valuation a ha, Ideal.mem_span_singleton, pow_one]

private noncomputable def term (g z : ℤ_[p]) (i j : ℕ) (a : ℤ_[p]) : ℤ_[p] := g^i*z^j*a

private theorem weight (hg : g ≠ 0) (hz : z ≠ 0) (n i j : ℕ) (a : ℤ_[p])
    (h : n ≤ i*g.valuation + j*z.valuation) : (p : ℤ_[p])^n ∣ term g z i j a := by
  apply dvd_mul_of_dvd_left
  rw [← Ideal.mem_span_singleton,
    mem_span_pow_iff_le_valuation _ (mul_ne_zero (pow_ne_zero i hg) (pow_ne_zero j hz)),
    valuation_mul (pow_ne_zero i hg) (pow_ne_zero j hz), valuation_pow, valuation_pow]
  exact h

private theorem vertex (hg : g ≠ 0) (hz : z ≠ 0) (n i j : ℕ) {a : ℤ_[p]}
    (ha : toZMod a ≠ 0) (h : i*g.valuation + j*z.valuation < n) :
    ¬(p : ℤ_[p])^n ∣ term g z i j a := by
  unfold term
  rw [(residue_unit ha).dvd_mul_right, ← Ideal.mem_span_singleton,
    mem_span_pow_iff_le_valuation _ (mul_ne_zero (pow_ne_zero i hg) (pow_ne_zero j hz)),
    valuation_mul (pow_ne_zero i hg) (pow_ne_zero j hz), valuation_pow, valuation_pow]
  exact h.not_ge

private theorem polygon (hg : g ≠ 0) (hg' : toZMod g = 0) (hz' : toZMod z = 0)
    {a b c d e f h : ℤ_[p]} (ha : toZMod a ≠ 0) (he : toZMod e ≠ 0) (hh : toZMod h ≠ 0)
    (hs : term g z 6 0 a + term g z 5 3 b + term g z 4 5 c + term g z 3 8 d +
      term g z 2 10 e + term g z 1 15 f + term g z 0 20 h = 0) :
    5 ∣ g.valuation := by
  have hz : z ≠ 0 := by
    intro h0
    simp [term,h0,hg] at hs
    exact ha (by rw [hs,map_zero])
  have gv := (residue_val hg).mp hg'
  have zv := (residue_val hz).mp hz'
  rcases lt_trichotomy (5*z.valuation) g.valuation with h1 | h1 | h1
  · exfalso
    let n := 20*z.valuation+1
    apply vertex hg hz n 0 20 hh (by unfold n; omega)
    rw [eq_neg_of_add_eq_zero_right hs, dvd_neg]
    repeat' first | apply dvd_add | (apply weight hg hz; unfold n; omega)
  · exact ⟨z.valuation,h1.symm⟩
  rcases lt_trichotomy (5*z.valuation) (2*g.valuation) with h2 | h2 | h2
  · exfalso
    let n := 2*g.valuation+10*z.valuation+1
    apply vertex hg hz n 2 10 he (by unfold n; omega)
    have hr : term g z 2 10 e = -(term g z 6 0 a + term g z 5 3 b +
        term g z 4 5 c + term g z 3 8 d + term g z 1 15 f + term g z 0 20 h) := by
      linear_combination hs
    rw [hr,dvd_neg]
    repeat' first | apply dvd_add | (apply weight hg hz; unfold n; omega)
  · omega
  · exfalso
    let n := 6*g.valuation+1
    apply vertex hg hz n 6 0 ha (by unfold n; omega)
    have hr : term g z 6 0 a = -(term g z 5 3 b + term g z 4 5 c +
        term g z 3 8 d + term g z 2 10 e + term g z 1 15 f + term g z 0 20 h) := by
      linear_combination hs
    rw [hr,dvd_neg]
    repeat' first | apply dvd_add | (apply weight hg hz; unfold n; omega)

theorem node_divides (c x : ℤ_[p]) (h5 : (5:ZMod p) ≠ 0) (h : phi c x = 0)
    (hg : c^2-11*c-1 ≠ 0) (hg' : (toZMod c)^2-11*toZMod c-1 = 0)
    (hz' : toZMod (5*x+3*c+1) = 0) : 5 ∣ (c^2-11*c-1).valuation := by
  let z := 5*x+3*c+1
  have h0 := block0_unit toZMod c z (pow_ne_zero _ h5) hg' hz'
  have h2 := block2_unit toZMod c z (pow_ne_zero _ h5) hg' hz'
  have h6 := block6_unit toZMod c z (pow_ne_zero _ h5) hg' hz'
  have ht := transformed c x
  dsimp only at ht
  rw [h,mul_zero] at ht
  apply polygon hg _ hz' h6 h2 h0 (b := block5 c z) (c := block4 c z)
      (d := block3 c z) (f := block1 c z)
  · simpa only [term, pow_zero, pow_one, one_mul, mul_one] using ht
  · simpa only [map_sub,map_pow,map_mul,map_one,map_ofNat] using hg'

end M25
