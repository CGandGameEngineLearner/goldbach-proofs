import Conjectures.TriangleLogSaving.Gq10.BFee
import Conjectures.TriangleLogSaving.Gq10.BLineCRT
import Conjectures.TriangleLogSaving.Gq10.BLineDensity
import Conjectures.TriangleLogSaving.Gq10.BStrongSieve
import Conjectures.TriangleLogSaving.Gq10.BWeighted

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 LineSieve with its original credits.
-- Uses our Gr05 sieve estimates and the real weighted form above.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD
open Crown

namespace LineAux

theorem ready : ∀ᶠ N : ℕ in atTop, ∃ k, Bank N k ∧ (level N)^4102 ≤ (2:ℝ)^k := by
  filter_upwards [bank,StrongAux.ratesStrong] with N hN hS
  obtain ⟨_,g⟩ := hN
  obtain ⟨_,hn,k,hk,hcut,hpay⟩ := hS
  exact ⟨k,⟨g.lg, g.room, g.full, g.sq, hn, hk,
    (pow_le_pow_right₀ g.l (by decide)).trans hcut, hpay, g.price, g.cost⟩, hcut⟩

private theorem err {N k n m : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k)
    (hn : n ≤ N) (hm : m ≤ 130) :
    (2*(n:ℝ)/2^k*(level N)^260 + rack N*rack N) * cash N^m ≤ 3*N/level N := by
  have hl := g.lp
  have hr := g.rp
  have hc := g.price.1
  have hp : cash N ^ m ≤ level N ^ 130 :=
    (pow_le_pow_left₀ hc.le g.price.2 m).trans (pow_le_pow_right₀ g.l hm)
  rw [le_div_iff₀ hl, mul_assoc]
  have hx : cash N ^ m * level N ≤ level N ^ 131 := by
    rw [show (131:ℕ) = 130 + 1 by decide,pow_succ]
    gcongr
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [add_mul]
  have ha : 2*(n:ℝ)/2^k*(level N)^260*level N^131 ≤ 2*N := by
    rw [mul_assoc,← pow_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul (by gcongr) ((pow_le_pow_right₀ g.l (by decide)).trans cut)
      (by positivity) (by positivity)
  have hb : rack N*rack N*level N^131 ≤ N := by
    have hh : level N^131 ≤ rack N := (pow_le_pow_right₀ g.l (by decide)).trans g.room
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← sq, ← pow_succ]
    exact g.budget (by decide)
  linarith only [ha,hb]

theorem sift {N k n m : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k)
    (hn : n ≤ N) (hm : m ≤ 130)
    (P : Finset ℕ) (hp : P ⊆ (Y N).primesLE) (hb : ∀ p ∈ P, 300 < p)
    (B : ∀ p : ℕ, Finset (ZMod p)) (hc : ∀ p ∈ P, (B p).card ≤ m) :
    (n:ℝ)/penalty ≤ (((range n).filter (fun z => ∀ p ∈ P, (z:ZMod p) ∉ B p)).card:ℝ) *
      cash N^m + 3*N/level N := by
  let r := fun p : ℕ => (B p).card/(p:ℝ)
  have hr (p : ℕ) (_ : p ∈ P) : 0 ≤ r p := by unfold r; positivity
  have hm' (p : ℕ) (h : p ∈ P) : r p ≤ m/(p:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc p h) (by positivity)
  have hw := weighted (range n) P (fun z p => (z:ZMod p) ∈ B p) k g.pos
    (fun _ => 1) n n 0 (rack N) (abs_of_nonneg (by positivity)).le le_rfl g.rp.le r hr
    (by
      intro s hs J
      obtain ⟨_,hqr,hpr⟩ := g.shrunk hp hs
      have ht := (crt s (fun p h => Nat.prime_of_mem_primesLE (hpr h)) B n).trans hqr
      have hj : J = (range n).filter (fun z => ∀ p ∈ s, (z:ZMod p) ∈ B p) := by
        ext; simp [J]
      rw [zero_mul,zero_add,hj]
      unfold r
      exact ⟨ht,by simp only [abs_one]; linarith only [(abs_le.mp ht).2]⟩)
  simp only [sum_const,nsmul_eq_mul,mul_one,zero_add] at hw
  have hcost : (∏ p ∈ P, (1+2*r p)) ≤ level N ^ 260 := by
    refine le_trans ?_ (fee g P hp)
    refine prod_le_prod₀ (fun p h => by have := hr p h; positivity) fun p h => ?_
    have : r p ≤ 130/(p:ℝ) := (hm' p h).trans (by gcongr; exact_mod_cast hm)
    linarith only [this]
  have he := (abs_le.mp hw).1
  have hh := add_le_add (mul_le_mul_of_nonneg_left hcost
    (show (0:ℝ) ≤ 2*n/2^k by positivity)) (mul_le_mul_of_nonneg_right (g.bill hp) g.rp.le)
  have hx := density P hp hb hm r hm'
  have hpen : 0 < penalty := exp_pos _
  have hc0 := pow_nonneg g.price.1.le m
  refine le_trans (b := (n:ℝ)*(∏ p ∈ P, (1-r p))*cash N^m) ?_ ?_
  · rw [div_le_iff₀ hpen]
    calc
      _ ≤ (n:ℝ)*(penalty * (∏ p ∈ P, (1-r p)) * cash N ^ m) :=
        le_mul_of_one_le_right (by positivity) hx
      _ = _ := by ring
  · have h := err g cut hn hm
    have hh' := (neg_le_sub_iff_le_add.mp he)
    have hu := mul_le_mul_of_nonneg_right hh' hc0
    rw [add_mul] at hu
    refine hu.trans ?_
    have hv := (mul_le_mul_of_nonneg_right hh hc0).trans h
    refine add_le_add (mul_le_mul_of_nonneg_right (le_of_eq ?_) hc0) hv
    congr 2
    ext
    simp only [mem_filter]

end LineAux
end EngineD
