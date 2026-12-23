import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book011
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book013
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset

variable {F : Type} [Field F] {x y : Wire} {a b : ℕ}

def Expansion (f : Val x → Val y → F) (n : ℕ) (P : Board F x y a → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Board F x y a) (c : I → F),
    Fintype.card I ≤ 2 ^ n ∧ (∀ x y, ∑ i, c i * (q i).diagram.eval x y = f x y) ∧ ∀ i, P (q i)

variable {f : Val x → Val y → F} {P P' : Board F x y a → Prop} {Q : Board F x y b → Prop}
  {n m : ℕ}

theorem Expansion.single (q : Board F x y a) (hq : P q) : Expansion q.diagram.eval n P :=
  ⟨Unit, inferInstance, fun _ => q, fun _ => 1, Nat.one_le_pow _ _ (by decide),
    fun _ _ => by simp, fun _ => hq⟩

theorem Expansion.mono (hf : Expansion f n P) (h : n ≤ m) (hp : ∀ q, P q → P' q) :
    Expansion f m P' := by
  obtain ⟨I, _, q, c, hi, he, hq⟩ := hf
  exact ⟨I, inferInstance, q, c, hi.trans (Nat.pow_le_pow_right (by decide) h), he, fun i => hp _ (hq i)⟩

theorem Expansion.bind (hf : Expansion f n P) (hg : ∀ q, P q → Expansion q.diagram.eval m Q) :
    Expansion f (n + m) Q := by
  obtain ⟨I, _, q, c, hi, he, hp⟩ := hf
  choose J hJ t d ht he' hp' using fun i => hg (q i) (hp i)
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun p => t p.1 p.2, fun p => c p.1 * d p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, pow_add]
    refine le_trans (sum_le_sum (s := univ) fun i _ => ht i) ?_
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ m) hi
  · intro x y
    rw [Fintype.sum_sigma, ← he x y]
    apply sum_congr rfl
    intro i _
    rw [← he' i x y, mul_sum]
    exact sum_congr rfl (fun j _ => mul_assoc _ _ _)
  · exact fun p => hp' p.1 p.2

omit [Field F] in
theorem Board.Ready.relax {P : Board F x y a} {g g' D T : ℕ} {L L' θ θ' : ℝ}
    (h : P.Ready g D T L θ) (hg : g ≤ g') (hL : L ≤ L') (hθ : θ' ≤ θ) :
    P.Ready g' D T L' θ' := by
  refine ⟨fun v => (h.1 v).trans hg, h.2.1.trans hL,
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)), fun v => ?_⟩
  exact ⟨(h.2.2.2 v).1, (h.2.2.2 v).2.imp_right fun ht =>
    (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)).trans ht⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

structure Design (δ : ℝ) where
  D : ℕ
  steps : ℕ
  gain : ℕ
  growth : ℕ
  overhead : ℕ
  floor : ℝ
  large : 8 ≤ D
  steps_pos : 0 < steps
  gain_pos : 0 < gain
  growth_pos : 0 < growth
  overhead_large : 2 ≤ overhead
  floor_pos : 0 < floor
  floor_le : floor ≤ 4
  ratio : (growth : ℝ) ≤ gain * (1 + δ / 3)

namespace Design

variable {δ : ℝ} (p : Design δ)

def width (T i : ℕ) := 2 ^ (p.growth * i) * T

def budget (L : ℝ) (i : ℕ) := L / (2 : ℝ) ^ (p.gain * i)

def bits (T : ℕ) (L : ℝ) := p.overhead * (1 + Nat.clog 2 (T + 1)) * ⌈L / (T : ℝ)⌉₊

def Works (F : Type) [Field F] (T : ℕ) : Prop :=
  ∀ {x y : Wire} {h : ℕ} (P : Board F x y h) (r a : ℕ) (L : ℝ),
    P.Ready 5 p.D T L p.floor → a + p.steps * r ≤ h → p.overhead ≤ 2 ^ r →
    ((wd x + wd y : ℕ) : ℝ) * p.D ≤ L → (p.overhead : ℝ) * T * P.seats ≤ L * (2 : ℝ) ^ r →
    Expansion P.diagram.eval (p.bits T L) (fun Q : Board F x y a =>
      Q.Ready 5 p.D (2 ^ p.growth * T) (L / 2 ^ p.gain) p.floor ∧ Q.seats ≤ p.overhead * P.seats)

theorem width_succ (T i : ℕ) : p.width T (i + 1) = 2 ^ p.growth * p.width T i := by
  simp only [width, mul_add, mul_one, pow_add]
  ring

theorem budget_succ (L : ℝ) (i : ℕ) : p.budget L (i + 1) = p.budget L i / 2 ^ p.gain := by
  simp only [budget, mul_add, mul_one, pow_add, div_div]

theorem iterate {F : Type} [Field F] {x y : Wire} {h : ℕ} (P : Board F x y h)
    (T j a r : ℕ) (L : ℝ) (initial : P.Ready 5 p.D T L p.floor)
    (steps : a + p.steps * j * r = h) (size : p.overhead ≤ 2 ^ r)
    (ok : ∀ i < j, p.Works F (p.width T i))
    (exposed : ∀ i < j, ((wd x + wd y : ℕ) : ℝ) * p.D ≤ p.budget L i)
    (slack : ∀ i < j, (p.overhead : ℝ) * p.width T i * (p.overhead ^ i * P.seats : ℕ) ≤
      p.budget L i * (2 : ℝ) ^ r) :
    Expansion P.diagram.eval (∑ i ∈ Finset.range j, p.bits (p.width T i) (p.budget L i))
      (fun Q : Board F x y a => Q.Ready 5 p.D (p.width T j) (p.budget L j) p.floor ∧
        Q.seats ≤ p.overhead ^ j * P.seats) := by
  induction j generalizing a with
  | zero =>
    have : a = h := by simpa using steps
    subst a
    refine Expansion.single P ?_
    simpa only [width, budget, pow_zero, mul_zero, div_one, one_mul, le_refl, and_true]
  | succ j ih =>
    have he := ih (a + p.steps * r) (by rw [← steps]; ring)
      (fun i hi => ok i (by omega)) (fun i hi => exposed i (by omega))
      (fun i hi => slack i (by omega))
    rw [Finset.sum_range_succ]
    apply he.bind
    rintro q ⟨hr, hb⟩
    have hm := ok j (by omega) q r a (p.budget L j) hr le_rfl size (exposed j (by omega))
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity)).trans (slack j (by omega)))
    refine hm.mono le_rfl (fun t ht => ?_)
    rw [p.width_succ, p.budget_succ, pow_succ', mul_assoc]
    exact ⟨ht.1, ht.2.trans (Nat.mul_le_mul_left _ hb)⟩

end Design
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

private theorem tether_steps (l j : ℕ) :
    Detour.steps (Tether.width (2 ^ l) (2 ^ j) (2 ^ j)) ≤ 2 * (l + 2 * j + 2) + 3 := by
  have h : Nat.clog 2 (Tether.width (2 ^ l) (2 ^ j) (2 ^ j)) ≤ l + 2 * j + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [Tether.width, Nat.clog_pow _ _ (by decide)]
    have hs : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by rw [pow_succ]; have := Nat.one_le_pow j 2 (by decide); omega
    calc
      _ ≤ 2 ^ l * 2 ^ (j + 1) * 2 ^ (j + 1) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  unfold Detour.steps
  omega

theorem choose_restart (c e b H d₀ : ℕ) (A B δ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d v p : ℕ,
      let D : ℕ := 2 ^ d
      let t := 2 * v
      let s := D ^ (c + 15)
      let a : ℝ := Nat.clog 2 s
      let m : ℝ := Detour.steps (Tether.width (D ^ (c * e ^ t)) s s)
      d₀ ≤ d ∧ 0 < v ∧ 0 < p ∧ (p : ℝ) ≤ v * (1 + δ / 3) ∧ b ^ t ≤ D ∧ H ^ t ≤ D ∧
      2 * ((1 / 2) ^ t * A * (1 + (d : ℝ)) ^ 2 + B * ((A + 1) / Real.sqrt D)) +
        (1 + 2 * (m + a)) * (A / Real.sqrt D) ≤ 1 / (2 : ℝ) ^ v ∧
      3 * (1 + 4 * a) * A + 9 ≤ (2 : ℝ) ^ p / (2 : ℝ) ^ v ∧
      3 * (1 + A * (D : ℝ)) ≤ (D : ℝ) * (2 : ℝ) ^ p / 2 := by
  let k := 29 * A + 2 * B * (A + 1) + 9
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨d, v, p, hd, hv, hvd, hscale, hvp, hp, hsmall, hgain⟩ :=
    Shaving.choose_round hδ hδ' (e + b + H) (k * (c + 15)) (by positivity) 2 d₀
  let D : ℕ := 2 ^ d
  let t := 2 * v
  let s := D ^ (c + 15)
  let a : ℝ := Nat.clog 2 s
  let m : ℝ := Detour.steps (Tether.width (D ^ (c * e ^ t)) s s)
  let G := (2 : ℝ) ^ v
  let E := (D : ℝ) ^ (1 / 100 : ℝ)
  have hD : 1 ≤ (D : ℝ) := by simp only [D, Nat.cast_pow, Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hGE : G ≤ E := by
    have ht : (100 : ℝ) * v ≤ d := by exact_mod_cast hvd
    unfold G E D
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 v]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE : 1 ≤ E := hG.trans hGE
  have hED : E ≤ (D : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1 / 100 : ℝ) ≤ 1)
  have hroot : G ^ 2 * E ≤ Real.sqrt D := calc
    _ ≤ E ^ 2 * E := by gcongr
    _ = (D : ℝ) ^ ((1 / 100 : ℝ) * 3) := by
      rw [← pow_succ, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have grow (x : ℕ) (hx : x ≤ e + b + H) : (x : ℝ) ^ t ≤ E := calc
    _ ≤ ((e : ℝ) + b + H) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hx) _
    _ ≤ _ := by simpa only [E, D, Nat.cast_pow, Nat.cast_ofNat] using hscale
  have bound (x : ℕ) (hx : x ≤ e + b + H) : x ^ t ≤ D := by
    exact_mod_cast (grow x hx).trans hED
  have hp' : 0 < p := by
    have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hvp
    exact_mod_cast this
  let f := (1 + (d : ℝ)) ^ 2 * ((c : ℝ) + 15)
  have hdf : (1 + (d : ℝ)) ^ 2 ≤ f := le_mul_of_one_le_right (by positivity) (by linarith)
  have hf : 1 ≤ f := le_trans (one_le_pow₀ (by linarith)) hdf
  have hfE : f ≤ f * E := le_mul_of_one_le_right (by positivity) hE
  have hf₂ : (d : ℝ) * (c + 15) ≤ f :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have ha : a ≤ f := by
    simpa only [a, s, D, ← pow_mul, Nat.clog_pow 2 _ (by decide), Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat] using hf₂
  have hm : m ≤ 13 * f * E := by
    have hm' : Detour.steps (Tether.width (D ^ (c * e ^ t)) s s) ≤
        2 * (d * (c * e ^ t) + 2 * (d * (c + 15)) + 2) + 3 := by
      simpa only [D, s, pow_mul] using tether_steps (d * (c * e ^ t)) (d * (c + 15))
    have h : m ≤ 2 * ((d : ℝ) * (c * (e : ℝ) ^ t) + 2 * (d * (c + 15)) + 2) + 3 := by
      unfold m
      exact_mod_cast hm'
    have hi : (d : ℝ) * c * (e : ℝ) ^ t ≤ f * E := mul_le_mul
      (le_trans (by gcongr; linarith) hf₂) (grow e (by omega)) (by positivity) (by positivity)
    linarith only [h, hi, hf₂, hfE, hf]
  have hfirst : k * f ≤ G / 2 := by unfold f G; linarith only [hsmall]
  have hsecond : 2 * k * f ≤ (2 : ℝ) ^ p / G := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold G f
    linarith only [hgain]
  have hbase : 29 * A + 9 ≤ k := by unfold k; nlinarith [mul_nonneg hB hA]
  refine ⟨d, v, p, hd, hv, hp', hp, bound b (by omega), bound H (by omega), ?_, ?_, ?_⟩
  · have hcore : 2 * A * (1 + d) ^ 2 ≤ G / 2 :=
      (mul_le_mul (by linarith : 2 * A ≤ k) hdf (by positivity) hk).trans hfirst
    have htail : 2 * B * (A + 1) + (1 + 2 * (m + a)) * A ≤ G / 2 * E := by
      have h₁ := mul_le_mul_of_nonneg_right (show 1 + 2 * (m + a) ≤ 29 * f * E by linarith only [hm, ha, hf, hfE]) hA
      have h₂ := le_mul_of_one_le_right (show 0 ≤ 2 * B * (A + 1) by positivity) (hf.trans hfE)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ E))
      unfold k
      linarith only [h₁, h₂, hf, hfE]
    have hpow : (1 / 2 : ℝ) ^ t = 1 / G ^ 2 := by simp only [t, G, one_div_pow, pow_mul']
    change 2 * ((1 / 2 : ℝ) ^ t * A * (1 + d) ^ 2 + B * ((A + 1) / Real.sqrt D)) + (1 + 2 * (m + a)) * (A / Real.sqrt D) ≤ 1 / G
    calc
      _ = (2 * A * (1 + d) ^ 2) / G ^ 2 + (2 * B * (A + 1) + (1 + 2 * (m + a)) * A) / Real.sqrt D := by rw [hpow]; ring
      _ ≤ (G / 2) / G ^ 2 + (G / 2 * E) / (G ^ 2 * E) := by gcongr
      _ = _ := by field_simp; ring
  · have hi := mul_le_mul_of_nonneg_right (show 3 * (1 + 4 * a) ≤ 15 * f by linarith only [ha, hf]) hA
    have := mul_le_mul_of_nonneg_right hbase (show 0 ≤ f by positivity)
    change 3 * (1 + 4 * a) * A + 9 ≤ (2 : ℝ) ^ p / G
    linarith only [hi, this, hf, hsecond, mul_nonneg hA (show 0 ≤ f by positivity)]
  · have hi : 6 * (1 + A) ≤ (2 : ℝ) ^ p := calc
      _ ≤ 2 * k := by linarith
      _ ≤ 2 * k * f := le_mul_of_one_le_right (by positivity) hf
      _ ≤ (2 : ℝ) ^ p / G := hsecond
      _ ≤ _ := div_le_self (by positivity) hG
    have := mul_le_mul_of_nonneg_left hi (show 0 ≤ (D : ℝ) by positivity)
    change 3 * (1 + A * (D : ℝ)) ≤ (D : ℝ) * (2 : ℝ) ^ p / 2
    linarith only [hD, this]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Design

open Finset
variable {δ : ℝ} (p : Design δ)

private theorem width_pow (t i : ℕ) : p.width (2 ^ t) i = 2 ^ (t + p.growth * i) := by
  rw [width, pow_add, mul_comm]

private theorem bits_le (t i j S : ℕ) (hi : i ≤ j) :
    p.bits (p.width (2 ^ t) i) (p.budget ((S : ℝ) * 2 ^ t) i) ≤
      p.overhead * (2 + t + p.growth * j) * S := by
  have hw : 0 < p.width (2 ^ t) i := by rw [width_pow]; positivity
  have hlog : Nat.clog 2 (p.width (2 ^ t) i + 1) ≤ 1 + t + p.growth * j := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [p.width_pow, show 1 + t + p.growth * j = (t + p.growth * j) + 1 by omega, pow_succ]
    have a : 2 ^ (t + p.growth * i) ≤ (2 : ℕ) ^ (t + p.growth * j) := by gcongr
    have b : 0 < (2 : ℕ) ^ (t + p.growth * j) := by positivity
    omega
  have hs : ⌈p.budget ((S : ℝ) * 2 ^ t) i / p.width (2 ^ t) i⌉₊ ≤ S := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (Nat.cast_pos.mpr hw)]
    refine le_trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) ?_
    rw [width_pow, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    · norm_num
    · omega
  unfold bits
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hs

theorem run {F : Type} [Field F] {x y : Wire} (G : Diagram F x y) (t j a r m : ℕ)
    (size : G.cost ≤ m) (arity : ∀ v, G.arity v ≤ 2 ^ t)
    (ok : ∀ i < j, p.Works F (p.width (2 ^ t) i))
    (ext : (wd x + wd y) * p.D * 2 ^ (p.gain * j) ≤ m)
    (room : p.overhead ^ (j + 1) * 2 ^ ((p.gain + p.growth) * j) ≤ 2 ^ r) :
    let h := a + p.steps * j * r
    let d := 2 ^ t * 2 ^ h
    let S := 32 * m * (t + 1) * 2 ^ h
    Expansion (power G.eval d) (j * (p.overhead * (2 + t + p.growth * j) * S))
      (fun Q : Board F _ _ a =>
        Q.Ready 5 p.D (2 ^ (t + p.growth * j)) (((S : ℝ) * 2 ^ t) / (2 : ℝ) ^ (p.gain * j)) p.floor ∧
        Q.seats ≤ p.overhead ^ j * S) := by
  intro h d S
  obtain ⟨P, he, hp, initial⟩ := Stack.initial G t h p.D p.floor arity p.large p.floor_le
  have total : 16 * P.seats ≤ S := calc
    _ ≤ 16 * (2 * m * (t + 1) * 2 ^ h) := by
      unfold Board.seats
      gcongr
      exact hp.trans (by gcongr)
    _ = _ := by unfold S; ring
  have hseat : P.seats ≤ S := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans total
  let L := (S : ℝ) * 2 ^ t
  have start : P.Ready 5 p.D (2 ^ t) L p.floor := by
    refine initial.relax le_rfl ?_ le_rfl
    have hx : 16 * (P.seats : ℝ) ≤ S := by exact_mod_cast total
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have limit i (hi : i ≤ j) : p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i) ≤ 2 ^ r := by
    have := p.overhead_large
    refine le_trans ?_ room
    gcongr
  have hsize : p.overhead ≤ 2 ^ r := by simpa using limit 0 (Nat.zero_le j)
  have exposed i (hi : i < j) :
      ((wd (copies x d) + wd (copies y d) : ℕ) : ℝ) * p.D ≤ p.budget L i := by
    have hx : (wd x + wd y) * p.D * 2 ^ (p.gain * i) ≤ m := by
      apply le_trans _ ext
      gcongr
    rw [budget, le_div_iff₀ (by positivity), wd_copies, wd_copies, ← Nat.mul_add]
    have hm : m * 2 ^ h ≤ S := by
      unfold S
      exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    have he : d * (wd x + wd y) * p.D * 2 ^ (p.gain * i) ≤ S * 2 ^ t := calc
      _ = ((wd x + wd y) * p.D * 2 ^ (p.gain * i)) * 2 ^ h * 2 ^ t := by unfold d; ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hx).trans hm)
    unfold L
    exact_mod_cast he
  have slack i (hi : i < j) :
      (p.overhead : ℝ) * p.width (2 ^ t) i * (p.overhead ^ i * P.seats : ℕ) ≤ p.budget L i * 2 ^ r := by
    have hh : p.overhead * p.width (2 ^ t) i * (p.overhead ^ i * P.seats) * 2 ^ (p.gain * i) ≤
        S * 2 ^ t * 2 ^ r := calc
      _ = (P.seats * 2 ^ t) * (p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i)) := by
        rw [width, add_mul, pow_add 2 (p.gain * i) (p.growth * i), pow_succ p.overhead]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hseat) (limit i hi.le)
    rw [budget, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold L
    exact_mod_cast hh
  have ht := p.iterate P (2 ^ t) j a r L start rfl hsize ok exposed slack
  have hb : (∑ i ∈ range j, p.bits (p.width (2 ^ t) i) (p.budget L i)) ≤
      j * (p.overhead * (2 + t + p.growth * j) * S) := by
    simpa using sum_le_sum (s := range j) (fun i hi => p.bits_le t i j S (mem_range.mp hi).le)
  rw [he, width_pow] at ht
  exact ht.mono hb (fun _ hq => ⟨hq.1, hq.2.trans (Nat.mul_le_mul_left _ hseat)⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Design
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

variable {δ : ℝ} (p : Design δ)

structure Levels (p : Design δ) (M : ℕ) where
  j : ℕ
  stack : ℕ
  height : ℕ

def Design.groupRate := p.overhead + (p.gain + p.growth)

namespace Levels

variable {p} {M : ℕ} (v : Levels p M)

def group := p.groupRate * (v.j + 1)
def remaining := M * v.height
def blocks := v.remaining + p.steps * v.j * v.group
def batch := 2 ^ v.stack * 2 ^ v.blocks
def finalWidth := 2 ^ (v.stack + p.growth * v.j)
def allocation (m : ℕ) := 32 * m * (v.stack + 1) * 2 ^ v.blocks
def finalBudget (m : ℕ) := (v.allocation m : ℝ) * 2 ^ v.stack / (2 : ℝ) ^ (p.gain * v.j)
def selector (m : ℕ) := v.j * (p.overhead * (2 + v.stack + p.growth * v.j) * v.allocation m)

theorem room : p.overhead ^ (v.j + 1) * 2 ^ ((p.gain + p.growth) * v.j) ≤ 2 ^ v.group := by
  unfold group Design.groupRate
  rw [add_mul p.overhead, pow_add 2, pow_mul 2 p.overhead]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ v.j)))

def Suits (n T₀ : ℕ) (a b ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  0 < v.j ∧ 1 < h ∧ h ≤ (2 : ℝ) ^ v.height ∧ (2 : ℝ) ^ v.height ≤ 2 * h ∧
  h ^ b ≤ (2 : ℝ) ^ v.stack ∧ (2 : ℝ) ^ v.stack ≤ 2 * h ^ b ∧ T₀ ≤ 2 ^ v.stack ∧
  h ^ a ≤ (2 : ℝ) ^ (p.gain * v.j) ∧ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) ≤ h ^ (2 * a) ∧
  (v.finalWidth : ℝ) ≤ (2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a) ∧
  v.finalWidth ≤ (Nat.clog 2 n) ^ 4 ∧
  (2 : ℝ) ^ v.group ≤ (2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a) ∧
  (v.batch : ℝ) ≤ (n : ℝ) ^ ξ

end Levels

theorem Design.levels (hδ : δ ≤ 1) (T₀ M : ℕ) {a b ξ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ := by
  have ht := Shaving.tendsto_height
  filter_upwards [Shaving.stage_parameters p.gain p.growth p.groupRate p.steps M
    p.gain_pos a b δ ξ ha ha' hb hb' p.ratio hξ, ht.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop hb).comp ht).eventually_ge_atTop (T₀ : ℝ),
    ((tendsto_rpow_atTop ha).comp ht).eventually_ge_atTop ((p.D : ℝ) * (2 : ℝ) ^ p.gain),
    ht.eventually_ge_atTop ((2 : ℝ) ^ (p.growth + 1))] with n scales hh hlow hgain hmax
  let h : ℝ := Nat.clog 2 n
  have hpos : 0 < h := zero_lt_one.trans hh
  obtain ⟨j, t, l, hj, hl, hl', hw, hw', hg, hg', hq, hr, hd⟩ := scales
  let v : Levels p M := ⟨j, t, l⟩
  have hbig : (v.finalWidth : ℝ) ≤ (2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a) := by
    calc
      _ = (2 : ℝ) ^ t * 2 ^ (p.growth * j) := by
        change ((2 ^ (t + p.growth * j) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
      _ ≤ (2 * h ^ b) * ((2 : ℝ) ^ p.growth * h ^ ((1 + δ / 3) * a)) :=
        mul_le_mul hw' hq (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add hpos, pow_succ]; ring
  refine ⟨v, hj, hh, hl, hl', hw, hw', ?_, hg, ?_, hbig, ?_, hr, ?_⟩
  · have : (T₀ : ℝ) ≤ (2 : ℝ) ^ t := hlow.trans hw
    exact_mod_cast this
  · calc
      _ ≤ (p.D : ℝ) * ((2 : ℝ) ^ p.gain * h ^ a) := mul_le_mul_of_nonneg_left hg' (by positivity)
      _ ≤ h ^ a * h ^ a := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgain (by positivity)
      _ = _ := by rw [← Real.rpow_add hpos, two_mul]
  · have hbound : b + (1 + δ / 3) * a ≤ 3 := by nlinarith
    have hh' : (v.finalWidth : ℝ) ≤ h ^ 4 := calc
      _ ≤ _ := hbig
      _ ≤ h * h ^ (3 : ℝ) := mul_le_mul hmax (Real.rpow_le_rpow_of_exponent_le hh.le hbound)
        (by positivity) hpos.le
      _ = h ^ (4 : ℕ) := by norm_num; ring
    unfold h at hh'
    exact_mod_cast hh'
  · unfold Levels.batch Levels.blocks Levels.remaining Levels.group
    simp only [v, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [show t + (M * l + p.steps * j * (p.groupRate * (j + 1))) =
        t + M * l + p.groupRate * (j + 1) * (p.steps * j) by ring]
    exact hd

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

structure Plan where
  C : ℕ
  d : ℕ
  v : ℕ
  p : ℕ
  b : ℕ
  n : ℕ
  e : ℕ
  K : ℕ
  loss : ℝ

namespace Plan
variable (s : Plan)

def D := 2 ^ s.d
def c := s.C + 12
def A := 10000 * (s.C + 1)
def ρ : ℝ := (1 / 2) ^ (2 * s.v)
def full := s.D ^ (s.c * s.e)
def slots := s.D ^ (s.c + 15)
def w := Tether.width s.full s.slots s.slots
def M := s.D ^ (s.c + 2)
def floor : ℝ := 1 / ((s.M : ℝ) * (2 : ℝ) ^ s.p)
def seats := (1 + s.slots * 2 ^ (Nat.clog 2 s.slots + 1)) * (1 + 2 ^ (Nat.clog 2 s.w + 1)) * s.K * s.D ^ s.C
def cover := (s.A * (1 + s.d) ^ 2 + s.A + 1) * s.M

structure Fits : Prop where
  degree : s.c ≤ s.D
  overhead : s.K ≤ s.D
  unit : s.b ≤ s.D
  mass : 2 * (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) +
    (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots)) * (s.A / Real.sqrt s.D) ≤ 1 / (2 : ℝ) ^ s.v
  squares : 3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * s.A + 9 ≤ (2 : ℝ) ^ s.p / (2 : ℝ) ^ s.v
  max : 3 * (1 + (s.A : ℝ) * s.D) ≤ (s.D : ℝ) * (2 : ℝ) ^ s.p / 2

theorem small : s.C ≤ s.c := Nat.le_add_right _ _
theorem two (hs : s.Fits) : 2 ≤ s.D := (show 2 ≤ s.c by unfold c; omega).trans hs.degree
theorem cost_le : (s.C : ℝ) * 10000 ≤ s.A := by simp [A]; linarith

theorem units (hs : s.Fits) (hb : 0 < s.b) (T : ℕ) (ht : s.b * s.D ^ s.c ≤ T) :
    ∃ z : ℕ, 0 < z ∧ (s.b * z) * s.D ^ s.c ≤ T ∧ T ≤ z * s.M := by
  let n := s.b * s.D ^ s.c
  have hd := s.two hs
  have hn : 0 < n := by unfold n; positivity
  let z := T / n
  have hz : 0 < z := Nat.div_pos ht hn
  refine ⟨z, hz, ?_, ?_⟩
  · rw [mul_comm s.b, mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hcap : 2 * n ≤ s.M := by
    unfold M n
    rw [pow_add, pow_two]
    calc
      _ = s.D ^ s.c * (2 * s.b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hs.unit)
  calc
    T ≤ z * n + n := (Nat.lt_div_mul_add hn).le
    _ ≤ z * (2 * n) := by have := Nat.le_mul_of_pos_left n hz; nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ hcap

theorem slots_cover (hs : s.Fits) (T z : ℕ) (hz : T ≤ z * s.M) :
    (s.D : ℝ) ^ 4 * T ≤ (s.slots : ℝ) * z := by
  have hd : 0 < s.D := by have := s.two hs; omega
  have bound : s.D ^ 4 * T ≤ s.slots * z := calc
    _ ≤ s.D ^ 4 * (z * s.M) := Nat.mul_le_mul_left _ hz
    _ = s.D ^ (s.c + 6) * z := by unfold M; rw [pow_add, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd (by omega))
  exact_mod_cast bound

theorem floor_le (T z : ℕ) (hz : T ≤ z * s.M) :
    s.floor * (2 ^ s.p * T : ℕ) ≤ z := by
  have hd : 0 < s.D := by unfold D; positivity
  have hm : (0 : ℝ) < s.M := by unfold M; positivity
  have ht : (T : ℝ) / s.M ≤ z := (div_le_iff₀ hm).mpr (by exact_mod_cast hz)
  refine le_trans ?_ ht
  unfold floor
  push_cast
  field_simp
  exact le_rfl

end Plan
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u : ℕ}
  (Q : LocalTerm F x y h u) (hD : 2 ≤ D) (hu : 0 < u)

namespace LocalTerm

def fringe := Q.freeze.fringe (fun t => Q.charge t.val) (fun t => Q.cover t.val)
  (1 / (D : ℝ) ^ 4) (by positivity)
  (by exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))))

theorem divisible : Q.freeze.Divisible u := fun v w _ _ => Q.width v w

abbrev host := Q.frame.host hu Q.divisible (Q.fringe hD) rfl

theorem parallel (i : slots Q.freeze.x ⊕ slots Q.freeze.y) :
    u ≤ (Q.host hD hu).parallelBits i := Q.frame.host_parallel hu Q.divisible _ rfl Q.width i

end LocalTerm

namespace Concentrated
variable {Q hD hu} {C d : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  (hq : Concentrated P Q C d 10)
include hq

theorem frozen_mass (hD : 2 ≤ D) (hT : 0 < T) :
    (Q.fringe hD).Z ≤ (C : ℝ) * W / Real.sqrt D := by
  have hz : (Q.fringe hD).reserve = 0 := by simp [Fringe.reserve, LocalTerm.fringe, Freeze.fringe]
  rw [Fringe.Z, hz, add_zero]
  have hsq : (Real.sqrt D) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have each (i : Q.freeze.Fixed) :
      Q.charge i.val * Real.sqrt D * (2 * (T : ℝ)) ≤ (D : ℝ) * T * T + (Q.charge i.val) ^ 2 := by
    nlinarith only [sq_nonneg (Q.charge i.val - Real.sqrt D * (T : ℝ)),
      congrArg (fun x => x * (T : ℝ) ^ 2) hsq]
  have hs := sum_le_sum (fun i (_ : i ∈ univ) => each i)
  simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) * T by positivity)
  change (∑ i : Q.freeze.Fixed, Q.charge i.val) * Real.sqrt D * (2 * (T : ℝ)) ≤ _
  have hc := mul_le_mul_of_nonneg_right hq.frozenCount (Nat.cast_nonneg (α := ℝ) T)
  linarith [hq.frozenSquare]

theorem core_mass (hD : 2 ≤ D) (hu : 0 < u) :
    ((Q.host hD hu).X : ℝ) ≤ C * W * (1 + (d : ℝ)) ^ 2 := by
  let A := Q.host hD hu
  have size : Fintype.card Q.freeze.core.E = A.X := by
    change Fintype.card A.diagram.E = _
    simp [HostNet.X, Fintype.card_congr A.units.bits]
  have hb : A.X ≤ ∑ i, Q.freeze.core.arity i := by
    rw [Diagram.sum_arity, size]
    omega
  refine (Nat.cast_le.mpr hb).trans (le_trans ?_ hq.coreSum)
  rw [Nat.cast_sum]
  exact sum_le_sum fun i _ => Q.cover i.val

omit hq in
private theorem max_at {A B : Type} [Fintype A] (f : A → B) (hf : Function.Injective f)
    (x : A → ℝ) (n : ℝ) (hn : 0 ≤ n) (hx : ∀ i, x i ≤ n) (b : B) :
    push f x b ≤ n :=
  push_max f (fun _ => True) x n hn hx (fun _ h => (h trivial).elim) hf.injOn b

theorem bounded (hD : 2 ≤ D) (hu : 0 < u) (hC : C ≤ D) :
    (Q.host hD hu).Bounded C (D ^ C) ((T : ℝ) / D) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : (0 : ℝ) < D := by positivity
  refine ⟨hq.coreDegree, hq.fullDegree, fun v i => ?_⟩
  rw [show (Q.host hD hu).load v i = _ from Q.frame.host_load hu Q.divisible _ rfl (v, i)]
  have hcore : push (fun t : Q.freeze.Core => Q.frame.place t.val)
      (fun t => (Q.diagram.arity t.val : ℝ)) (v, i) ≤ (T : ℝ) / D ^ 2 := by
    apply max_at _ (Q.one.comp Subtype.val_injective) _ _ (by positivity)
    intro t
    apply (Q.cover _).trans
    refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ (hq.coreMax t))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide))
      ((Nat.cast_nonneg _).trans (Q.cover _))
  have hf : push (fun t : Q.freeze.Fixed => Q.frame.place t.val)
      (Q.fringe hD).charge (v, i) ≤ (D : ℝ) ^ 2 * T := by
    apply max_at _ (Q.one.comp Subtype.val_injective) _ _ (by positivity)
    intro t
    refine (hq.frozenMax t).trans ?_
    rw [pow_two]
    gcongr
  calc
    _ ≤ (T : ℝ) / D ^ 2 + 1 / (D : ℝ) ^ 4 * (D ^ 2 * T) := add_le_add hcore (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1 / (D : ℝ) ^ 4))
    _ = 2 * ((T : ℝ) / D) / D := by field_simp; ring
    _ ≤ (T : ℝ) / D := by
      rw [div_le_iff₀ hd, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hD' (by positivity)

end Concentrated
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

theorem Plan.restored {F V : Type} [Fintype V] {x y : Wire} {h z T : ℕ} {L : ℝ}
    {R : Fringe x y V} {G : HostNet F R h z} {s : Plan} (hs : s.Fits)
    (A : G.Restore s.full s.slots s.slots) (hL : 0 ≤ L)
    (bound : G.Bounded 3 s.full T)
    (hw : (G.X : ℝ) ≤ (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L)
    (hf : R.Z ≤ s.A / Real.sqrt s.D * L)
    (hsq : (∑ i, R.charge i ^ 2) ≤ (s.A : ℝ) * L * T)
    (hmax : ∀ i, R.charge i ≤ (s.A : ℝ) * s.D * T) :
    (∑ p, A.charge p) ≤ L / (2 : ℝ) ^ s.v ∧
      (∑ p, A.charge p ^ 2) ≤ L / (2 : ℝ) ^ s.v * (2 ^ s.p * T : ℕ) ∧
      ∀ p, A.charge p ≤ (s.D : ℝ) * (2 ^ s.p * T : ℕ) / 2 := by
  have mass : (∑ p, A.charge p) ≤ L / (2 : ℝ) ^ s.v := calc
    _ ≤ _ := A.mass
    _ ≤ (2 * (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) +
      (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots)) * (s.A / Real.sqrt s.D)) * L := by
        conv_rhs => rw [add_mul, mul_assoc 2, mul_assoc (1 + 2 * ((Detour.steps s.w : ℝ) + Nat.clog 2 s.slots))]
        exact add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num))
          (mul_le_mul_of_nonneg_left hf (by positivity))
    _ ≤ _ := by simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hs.mass hL
  refine ⟨mass, ?_, ?_⟩
  · have hm : (∑ p, A.charge p) ≤ L := mass.trans (div_le_self hL (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ _ := A.squares T (Nat.cast_nonneg _) bound
      _ ≤ 3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * (s.A * L * T) + 9 * T * L := by gcongr
      _ = (3 * (1 + 4 * (Nat.clog 2 s.slots : ℝ)) * s.A + 9) * (L * T) := by ring
      _ ≤ ((2 : ℝ) ^ s.p / (2 : ℝ) ^ s.v) * (L * T) := mul_le_mul_of_nonneg_right hs.squares (by positivity)
      _ = _ := by push_cast; ring
  · intro v
    calc
      _ ≤ _ := A.maximum T _ (Nat.cast_nonneg _) (by positivity) bound hmax v
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hs.max (Nat.cast_nonneg (α := ℝ) T)
        push_cast
        linarith

variable {F : Type} [Field F] {x y : Wire} {h a u z D : ℕ} (Q : LocalTerm F x y h u)

private abbrev recovered {hD : 2 ≤ D} {G : HostNet F (Q.fringe hD) a z}
    {N r : ℕ} (A : G.Restore N r r) : Board F x y a where
  V := A.Space
  diagram := A.graph Q.freeze.border rfl
  place := Prod.swap
  one := Prod.swap_injective
  adj := A.adj
  sym := Tether.adj_symm A.sw G.C G.cs
  edge e := ⟨(A.supported _ _ e).1.symm, (A.supported _ _ e).2⟩
  charge := A.charge
  cover := A.charge_covers Q.freeze.border rfl (fun t => Q.cover t.val)

variable {Q} {s : Plan} (hs : s.Fits) {L : ℝ} {T R g : ℕ}
  {P : Input F x y h s.D T R g (10000 * L)}
  (hq : Concentrated P Q s.C s.d 10)
include hq

omit [Field F] in
theorem Concentrated.raw (hL : 0 ≤ L) (hT : 0 < T) (hu : 0 < u) :
    (Q.fringe (s.two hs)).Z ≤ (s.A / Real.sqrt s.D) * L ∧
      ((Q.host (s.two hs) hu).X : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 * L := by
  have hc : (s.C : ℝ) * (10000 * L) ≤ s.A * L := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.cost_le hL
  constructor
  · refine (hq.frozen_mass _ hT).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _)
  · refine (hq.core_mass _ hu).trans ?_
    rw [mul_right_comm (s.A : ℝ)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Concentrated.recover (hL : 0 ≤ L) (hT : 0 < T) (hu : 0 < u) (hz : 0 < z)
    (hzu : z ≤ u) (hunit : T ≤ z * s.M) (hc : 0 ≤ s.loss)
    (G : HostNet F (Q.fringe (s.two hs)) a z)
    (same : (Q.host (s.two hs) hu).Preserves G)
    (sites : G.seats ≤ s.K * (Q.host (s.two hs) hu).seats)
    (bound : G.Bounded 3 s.full T)
    (width : (G.X : ℝ) ≤ s.ρ * (Q.host (s.two hs) hu).X +
      s.loss * ((Q.fringe (s.two hs)).Z + L / s.D)) :
    ∃ B : Board F x y a,
      B.diagram.eval = (Q.freeze.border.attach G.diagram).eval ∧
      B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
      B.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h) := by
  have hd := s.two hs
  have hd' : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by omega)
  have hcap : (s.D : ℝ) ^ 4 * T ≤ (s.slots : ℝ) * z := s.slots_cover hs T z hunit
  have lower (i : Q.freeze.Fixed) : (z : ℝ) ≤ (Q.fringe hd).charge i :=
    (Nat.cast_le.mpr hzu).trans (Q.floor _)
  have upper (i : Q.freeze.Fixed) : (Q.fringe hd).charge i ≤ (s.slots : ℝ) * z := calc
    _ ≤ (s.C : ℝ) * s.D * T := hq.frozenMax i
    _ ≤ (s.D : ℝ) ^ 2 * T := by
      rw [pow_two]
      gcongr
      exact s.small.trans hs.degree
    _ ≤ (s.D : ℝ) ^ 4 * T := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd' (by decide)) (Nat.cast_nonneg _)
    _ ≤ _ := hcap
  have contact i : (z : ℝ) ≤ G.parallelBits i :=
    Nat.cast_le.mpr (hzu.trans ((Q.parallel hd hu i).trans (same.parallelBits _ i)))
  have allocated : (T : ℝ) ≤ (Q.fringe hd).scale * (s.slots * (z : ℝ)) := by
    change _ ≤ 1 / (s.D : ℝ) ^ 4 * _
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact hcap
  obtain ⟨A⟩ := G.restore s.full s.slots s.slots T z (Nat.cast_pos.mpr hz) bound allocated
    (fun i => ⟨lower i, upper i⟩) contact
  obtain ⟨hf, hx⟩ := hq.raw hs hL hT hu
  have slack : L / (s.D : ℝ) ≤ L / Real.sqrt s.D :=
    div_le_div_of_nonneg_left hL (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hd'))
  have hw : (G.X : ℝ) ≤ (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L := calc
    _ ≤ _ := width
    _ ≤ s.ρ * (s.A * (1 + (s.d : ℝ)) ^ 2 * L) + s.loss * (s.A / Real.sqrt s.D * L + L / Real.sqrt s.D) := add_le_add (mul_le_mul_of_nonneg_left hx (by unfold Plan.ρ; positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hf slack) hc)
    _ = _ := by ring
  have hsq : (∑ i, (Q.fringe hd).charge i ^ 2) ≤ (s.A : ℝ) * L * T :=
    hq.frozenSquare.trans (mul_le_mul_of_nonneg_right (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s.cost_le hL) (Nat.cast_nonneg T))
  have hmax (i : Q.freeze.Fixed) : (Q.fringe hd).charge i ≤ (s.A : ℝ) * s.D * T := by
    refine (hq.frozenMax i).trans ?_
    gcongr
    unfold Plan.A
    omega
  obtain ⟨mass, square, mx⟩ := Plan.restored hs A hL bound hw hf hsq hmax
  refine ⟨recovered Q A, A.eval Q.freeze.border rfl, ⟨Tether.adj_degree _ _ bound.1, mass, square, ?_⟩, ?_⟩
  · intro v
    exact ⟨mx v, (A.floor z le_rfl contact lower v).imp_right ((s.floor_le T z hunit).trans ·)⟩
  · let N := (1 + s.slots * 2 ^ (Nat.clog 2 s.slots + 1)) * (1 + 2 ^ (Nat.clog 2 s.w + 1))
    have hb : G.seats ≤ s.K * s.D ^ s.C * (Fintype.card P.V * 2 ^ h) := calc
      _ ≤ s.K * (Fintype.card Q.V * 2 ^ h) := sites
      _ ≤ s.K * ((s.D ^ s.C * Fintype.card P.V) * 2 ^ h) := by gcongr; exact hq.cells
      _ = _ := by ring
    calc
      _ = N * G.seats := by
        change Fintype.card (Tether.Host G.V _ _ _) * 2 ^ a = _
        rw [Tether.size]
        unfold N Plan.w HostNet.seats
        ring
      _ ≤ N * (s.K * s.D ^ s.C * (Fintype.card P.V * 2 ^ h)) := Nat.mul_le_mul_left N hb
      _ = _ := by unfold N Plan.seats; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a r u z : ℕ}
  {Q : LocalTerm F x y h u} {s : Plan} (hs : s.Fits)
  (p : Reduction F s.c 3 s.b s.n s.e s.K s.ρ s.loss)
  {L : ℝ} {T R g : ℕ} {P : Input F x y h s.D T R g (10000 * L)}
  (hq : Concentrated P Q s.C s.d 10)
include hs p hq

theorem Concentrated.process (hL : 0 ≤ L) (hT : 0 < T) (hz : 0 < z)
    (hu : u = s.b * z) (hunit : u * s.D ^ s.c ≤ T) (hunit' : T ≤ z * s.M)
    (ha : a + s.n * r ≤ h) (hr : s.K ≤ 2 ^ r)
    (slack : (s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r) :
    Expansion Q.diagram.eval (s.K * (s.cover * ⌈L / (T : ℝ)⌉₊))
      (fun B : Board F x y a => B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
        B.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h)) := by
  have hd := s.two hs
  have hd' : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by omega)
  have hd₀ : (0 : ℝ) < s.D := zero_lt_one.trans_le hd'
  have hzu : z ≤ u := by rw [hu]; exact Nat.le_mul_of_pos_left _ p.unit
  have hu₀ := hz.trans_le hzu
  have hc : 0 < s.c := by unfold Plan.c; omega
  have hdeg := Nat.le_self_pow hc.ne' s.D
  let G := Q.host hd hu₀
  let B := (T : ℝ) / s.D
  have hB : (u : ℝ) ≤ B := (le_div_iff₀ hd₀).mpr (by
    exact_mod_cast (Nat.mul_le_mul_left u hdeg).trans hunit)
  have hG : G.Bounded s.c (s.D ^ s.c) B :=
    (hq.bounded hd hu₀ (s.small.trans hs.degree)).mono s.small
      (Nat.pow_le_pow_right (by omega) s.small) le_rfl
  have hseat : G.seats ≤ s.D ^ s.C * (Fintype.card P.V * 2 ^ h) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hq.cells
  have hslack : (s.K : ℝ) * B * G.seats ≤ (L / s.D) * (2 : ℝ) ^ r := calc
    _ ≤ (s.K : ℝ) * B * (s.D ^ s.C * (Fintype.card P.V * 2 ^ h) : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hseat) (by unfold B; positivity)
    _ = ((s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ)) / s.D := by
      unfold B; push_cast; ring
    _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right slack hd₀.le
  have hcover : (G.X : ℝ) + ((Q.fringe hd).Z + L / s.D) ≤ (s.cover * ⌈L / (T : ℝ)⌉₊ : ℕ) * (z : ℝ) := by
    obtain ⟨hf, hx⟩ := hq.raw hs hL hT hu₀
    have hf' := hf.trans (mul_le_mul_of_nonneg_right
      (div_le_self (Nat.cast_nonneg s.A) (Real.one_le_sqrt.mpr hd')) hL)
    have hround : L ≤ (⌈L / (T : ℝ)⌉₊:ℝ) * (z * s.M) := calc
      _ ≤ (⌈L / (T : ℝ)⌉₊:ℝ) * T := (div_le_iff₀ (Nat.cast_pos.mpr hT)).mp (Nat.le_ceil _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hunit') (by positivity)
    have hh := mul_le_mul_of_nonneg_left hround (by positivity : (0 : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 + s.A + 1)
    have := div_le_self hL hd'
    unfold Plan.cover G
    push_cast
    linarith
  obtain ⟨I, _, Q', num, eval, ok⟩ := p.run G z r a (s.D ^ s.c) _ B (L / s.D) hz hu hB
    (hs.degree.trans hdeg) hG (by positivity) ha hr hslack hcover
  have hload : s.K * B ≤ (T : ℝ) := by
    unfold B
    rw [← mul_div_assoc, div_le_iff₀ hd₀, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.overhead) (Nat.cast_nonneg _)
  have term (i : I) : ∃ Z : Board F x y a,
      Z.diagram.eval = (Q.freeze.border.attach (Q' i).diagram).eval ∧
      Z.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
      Z.seats ≤ s.seats * (Fintype.card P.V * 2 ^ h) := by
    obtain ⟨same, size, hbd, wd, _⟩ := ok i
    refine hq.recover hs hL hT hu₀ hz hzu hunit' p.loss _ same size ?_ wd
    simpa only [Plan.full, pow_mul] using hbd.mono le_rfl le_rfl hload
  choose Z he hZ using term
  refine ⟨I, inferInstance, Z, fun _ => 1, num, fun x y => ?_, hZ⟩
  simp only [one_mul, he]
  exact (Q.freeze.border.attach_sum Q.freeze.core _ eval x y).trans (Q.freeze.reconstruct x y)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Mixer
open Packing Finset

variable {K : Type} [CommRing K] {h : ℕ}

def slice (i : ZMod 2) (f : Cell (h + 1) → K) (x : Cell h) := f (Fin.cons i x)

omit [CommRing K] in
theorem slice_ext {f g : Cell (h + 1) → K} (h₀ : slice 0 f = slice 0 g)
    (h₁ : slice 1 f = slice 1 g) : f = g := by
  funext x
  rw [← Fin.cons_self_tail x]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit (x 0) with h | h
  · rw [h]; exact congrFun h₀ _
  · rw [h]; exact congrFun h₁ _

@[simp] theorem slice_add (i) (f g : Cell (h + 1) → K) :
    slice i (f + g) = slice i f + slice i g := rfl

@[simp] theorem slice_sub (i) (f g : Cell (h + 1) → K) :
    slice i (f - g) = slice i f - slice i g := rfl

@[simp] theorem slice_mul (i) (f g : Cell (h + 1) → K) :
    slice i (f * g) = slice i f * slice i g := rfl

omit [CommRing K] in
@[simp] theorem slice_const (i) (z : K) :
    slice (h := h) i (fun _ => z) = fun _ => z := rfl

def walsh : {h : ℕ} → (Cell h → K) → Cell h → K
  | 0, f, x => f x
  | _ + 1, f, x =>
    let a := walsh (slice 0 f) (Fin.tail x)
    let b := walsh (slice 1 f) (Fin.tail x)
    if x 0 = 0 then a + b else a - b

@[simp] theorem slice₀ (f : Cell (h + 1) → K) :
    slice 0 (walsh f) = walsh (slice 0 f) + walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem slice₁ (f : Cell (h + 1) → K) :
    slice 1 (walsh f) = walsh (slice 0 f) - walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem walsh_add (f g : Cell h → K) : walsh (f + g) = walsh f + walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

@[simp] theorem walsh_sub (f g : Cell h → K) : walsh (f - g) = walsh f - walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

theorem twice (f : Cell h → K) : walsh (walsh f) = (fun _ => (2 : K) ^ h) * f := by
  induction h with
  | zero => funext x; simp [walsh]
  | succ h ih =>
    apply slice_ext <;>
      simp only [slice₀, slice₁, slice_mul, slice_const, walsh_add, walsh_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_succ] <;> ring

def conv (f g : Cell h → K) (z : Cell h) := ∑ x, f x * g (x + z)

private theorem cons_add (i j : ZMod 2) (x y : Cell h) :
    (Fin.cons i x : Cell (h + 1)) + Fin.cons j y = Fin.cons (i + j) (x + y) := by
  funext r
  induction r using Fin.cases <;> simp

theorem split_conv (f g : Cell (h + 1) → K) (i : ZMod 2) :
    slice i (conv f g) = conv (slice 0 f) (slice i g) + conv (slice 1 f) (slice (1 + i) g) := by
  funext z
  let e : ZMod 2 × Cell h ≃ Cell (h + 1) := Fin.consEquiv (fun _ => ZMod 2)
  change (∑ x : Cell (h + 1), f x * g (x + Fin.cons i z)) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ j : ZMod 2, ∑ x : Cell h, f (Fin.cons j x) * g (Fin.cons j x + Fin.cons i z)) = _
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [cons_add, zero_add, Pi.add_apply, conv, slice]

theorem walsh_conv (f g : Cell h → K) : walsh (conv f g) = walsh f * walsh g := by
  induction h with
  | zero =>
    funext x
    unfold walsh conv
    rw [Fintype.sum_eq_single x (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
    rw [show x + x = x from Subsingleton.elim _ _]
    rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_mul, split_conv, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide, walsh_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring

theorem autocorrelation (f : Cell h → K) :
    walsh (walsh f * walsh f) = (fun _ => (2 : K) ^ h) * conv f f := by
  rw [← walsh_conv, twice]

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer
open Packing Finset
open scoped Classical

abbrev Perm (h : ℕ) := Cell h ≃ₗ[ZMod 2] Cell h
abbrev Coeff (h : ℕ) := Fin (h + 1) → Cell h → ℝ

variable {h : ℕ} (p : Perm h)

def eval : Coeff h →ₗ[ℝ] ℝ where
  toFun f := ∑ i : Fin (h + 1), ∑ z, if ancestor i.is_le (p z) = 0 then f i z else 0
  map_add' f g := by
    simp only [Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, RingHom.id_apply]

def atDepth (l : Cell h → ℝ) (i : ℕ) : Coeff h :=
  fun j z => if j.val = i then conv l l z else 0

private theorem moment (l : Cell h → ℝ) {i : ℕ} (hi : i ≤ h) :
    (∑ z, (load l p.toEquiv i z) ^ 2) =
      ∑ z, if ancestor hi (p z) = 0 then conv l l z else 0 := by
  rw [square_load _ _ _ hi]
  have he (z : Cell h) : (if ancestor hi (p z) = 0 then conv l l z else 0) =
      ∑ x, if ancestor hi (p z) = 0 then l x * l (x + z) else 0 := by
    split_ifs <;> simp [conv]
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro z _
  change (if ancestor hi (p x) = ancestor hi (p (x + z)) then l x * l (x + z) else 0) = _
  rw [map_add, show ancestor hi (p x + p z) = ancestor hi (p x) + ancestor hi (p z) from rfl]
  simp

theorem eval_atDepth (l : Cell h → ℝ) (i : ℕ) :
    eval p (atDepth l i) = ∑ z, (load l p.toEquiv i z) ^ 2 := by
  change (∑ j : Fin (h + 1), ∑ z, if ancestor j.is_le (p z) = 0 then atDepth l i j z else 0) = _
  by_cases hi : i ≤ h
  · rw [Fintype.sum_eq_single (⟨i, by omega⟩ : Fin (h + 1))]
    · simpa only [atDepth, ite_true] using (moment p l hi).symm
    · intro j hj
      have : j.val ≠ i := fun he => hj (Fin.ext he)
      simp [atDepth, this]
  · have hn (j : Fin (h + 1)) : j.val ≠ i := by have := j.isLt; omega
    simp [atDepth, hn, load, hi]

private theorem estimate_diff (q : Perm h) (l : Cell h → ℝ) (k b j : ℕ) :
    estimate l p.toEquiv k b j - estimate l q.toEquiv k b j =
      2 * (eval p - eval q) (atDepth l (b + j)) := by
  rw [LinearMap.sub_apply, eval_atDepth, eval_atDepth]
  unfold estimate
  split_ifs with hi hk
  · rw [variance_eq _ _ _ hi, variance_eq _ _ _ hi]
    ring
  · rw [sum_cross _ _ _ hi, sum_cross _ _ _ hi]
    ring
  · simp [load, hi]

variable {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (depth : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def coefficients : Coeff h :=
  3 • (∑ v, ∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) +
    4 • ∑ c, g ^ 2 • atDepth (y c) (depth c)

theorem score_diff (q : Perm h) (hd : ∀ c, depth c ≤ h) (k : ℕ) :
    score base depth l y g p.toEquiv k - score base depth l y g q.toEquiv k =
      (eval p - eval q) (coefficients base depth l y g) := by
  let f := eval p - eval q
  have h₁ (v : V) : f (∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) =
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) p.toEquiv k (base v) j) -
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) q.toEquiv k (base v) j) := by
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_sub, estimate_diff]
    unfold f
    ring
  have h₂ c : f (g ^ 2 • atDepth (y c) (depth c)) =
      g ^ 2 * variance (y c) p.toEquiv (depth c) - g ^ 2 * variance (y c) q.toEquiv (depth c) := by
    unfold f
    rw [map_smul, smul_eq_mul, LinearMap.sub_apply, eval_atDepth, eval_atDepth,
      variance_eq _ _ _ (hd c), variance_eq _ _ _ (hd c)]
    ring
  change _ = f _
  rw [coefficients, map_add, map_nsmul, map_nsmul, map_sum, map_sum]
  simp only [h₁, h₂, sum_sub_distrib, score, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer

open Packing
open scoped Classical

variable {a : Wire}

def read : (h : ℕ) → Val (tree h a) → Cell h → Val a
  | 0, x, _ => x
  | h + 1, x, j => if j 0 = 0 then read h x.1 (Fin.tail j) else read h x.2 (Fin.tail j)

private def rows (s : Val a → Val a) : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => s x
  | h + 1, x => (rows s h x.1, rows s h x.2)

private def both (g : Val (.pair a a) → Val (.pair a a)) :
    (h : ℕ) → Val (tree (h + 1) a) → Val (tree (h + 1) a)
  | 0, x => g x
  | h + 1, x =>
    let u := both g h (x.1.1, x.2.1)
    let v := both g h (x.1.2, x.2.2)
    ((u.1, v.1), (u.2, v.2))

private theorem read_rows (s : Val a → Val a) (h : ℕ) (x : Val (tree h a)) (j : Cell h) :
    read h (rows s h x) j = s (read h x j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, rows]; split_ifs <;> exact ih _ _

private theorem read_both (g : Val (.pair a a) → Val (.pair a a)) (h : ℕ)
    (x : Val (tree (h + 1) a)) (j : Cell h) :
    (read h (both g h x).1 j, read h (both g h x).2 j) = g (read h x.1 j, read h x.2 j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, both]; split_ifs <;> exact ih _ _

variable {K F : Type} [CommRing K] [Field F] (e : Val a ≃ K)

def step (p : Val (.pair a a)) : Val (.pair a a) :=
  (e.symm (e p.1 + e p.2), e.symm (e p.1 - e p.2))

def square (x : Val a) : Val a := e.symm (e x * e x)

def butterfly : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => x
  | h + 1, x => both (step e) h (butterfly h x.1, butterfly h x.2)

def correlation (h : ℕ) (x : Val (tree h a)) :=
  butterfly e h (rows (square e) h (butterfly e h x))

def view (h : ℕ) (x : Val (tree h a)) (j : Cell h) := e (read h x j)

theorem view_butterfly (h : ℕ) (x : Val (tree h a)) :
    view e h (butterfly e h x) = walsh (view e h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have h₀ : slice 0 (view e (h + 1) x) = view e h x.1 := by funext j; simp [view, read, slice]
    have h₁ : slice 1 (view e (h + 1) x) = view e h x.2 := by funext j; simp [view, read, slice]
    funext j
    rw [walsh, h₀, h₁, ← ih, ← ih]
    have hp := read_both (step e) h (butterfly e h x.1, butterfly e h x.2) (Fin.tail j)
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    simp only [view, read, butterfly]
    split_ifs <;> simp only [hl, hr, Equiv.apply_symm_apply]

theorem view_correlation (h : ℕ) (x : Val (tree h a)) :
    view e h (correlation e h x) = (fun _ => (2 : K) ^ h) * conv (view e h x) (view e h x) := by
  have sq y : view e h (rows (square e) h y) = view e h y * view e h y := by
    funext j
    simp [view, read_rows, square]
  rw [correlation, view_butterfly, sq, view_butterfly, autocorrelation]

variable {u m : ℕ} {L : Set (Table F)}

private theorem net_rows {s : Val a → Val a} (hs : DWide F u L a a s m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (rows s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [rows] using hs
  | succ h ih => rw [pow_succ', mul_assoc, two_mul]; exact ih.par ih

private theorem net_both {s : Val (.pair a a) → Val (.pair a a)}
    (hs : DWide F u L (.pair a a) (.pair a a) s m) (h : ℕ) :
    DWide F u L (tree (h + 1) a) (tree (h + 1) a) (both s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [both] using hs
  | succ h ih =>
    rw [pow_succ', mul_assoc, two_mul]
    exact ((ih.par ih).pre (.middle _ _ _ _)).post (.middle _ _ _ _)

private theorem net_butterfly (hu : 3 ≤ u) (hm : 4 * wd a ≤ m)
    (hs : DWide F u L (.pair a a) (.pair a a) (step e) m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (butterfly e h) (2 ^ h * (h + 1) * m) := by
  induction h with
  | zero =>
    exact (DWide.of_dnet hu (DNet.id F a)).mono (by simpa using hm)
  | succ h ih =>
    refine ((ih.par ih).comp (net_both hs h)).mono ?_
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2 ^ h * m)]

private def operation (F : Type) [Field F] (b : Wire) (s : Val b → Val b) : Table F :=
  ⟨b, b, fun x y => if s x = y then 1 else 0⟩

def dictionary (F : Type) [Field F] : Finset (Table F) :=
  {operation F (.pair a a) (step e), operation F a (square e)}

theorem dictionary_size : (dictionary e F).card ≤ 2 := Finset.card_le_two

theorem dictionary_arity {t : Table F} (ht : t ∈ dictionary e F) :
    wd t.1 + wd t.2.1 ≤ 4 * wd a := by
  simp only [dictionary, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp only [operation, wd] <;> omega

theorem correlation_net (h : ℕ) (hu : 3 ≤ u) (hw : 4 * wd a ≤ u) :
    DWide F u (dictionary e F) (tree h a) (tree h a) (correlation e h)
      (2 ^ h * (2 * h + 3) * (1 + 4 * wd a)) := by
  let m := 1 + 4 * wd a
  have table (b : Wire) (s : Val b → Val b) (hb : wd b + wd b ≤ 4 * wd a)
      (ht : operation F b s ∈ dictionary e F) : DWide F u (dictionary e F) b b s m :=
    ⟨_, Nat.add_le_add_left hb _, .table _ _ _ (hb.trans hw) (.inr ht)⟩
  have t := net_butterfly e hu (by unfold m; omega)
    (table (.pair a a) (step e) (by simp only [wd]; omega) (by simp [dictionary])) h
  have b := net_rows (table a (square e) (by omega) (by simp [dictionary])) h
  exact ((t.comp b).comp t).mono (by unfold m; exact le_of_eq (by ring))

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer

open Packing Finset

def wordCode (n : ℕ) : Val (word n) ≃ ZMod (2 ^ n) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (bits (word n)), Fintype.card_fun, card_slots, wd_word,
      Fintype.card_bool, ZMod.card])

def write {a : Wire} : (h : ℕ) → (Cell h → Val a) → Val (tree h a)
  | 0, f => f 0
  | h + 1, f => (write h (slice 0 f), write h (slice 1 f))

theorem read_write {a : Wire} (h : ℕ) (f : Cell h → Val a) : read h (write h f) = f := by
  induction h with
  | zero => funext x; exact congrArg f (Subsingleton.elim _ _)
  | succ h ih =>
    apply slice_ext <;> funext x <;> simp [slice, read, write, ih]

def encode (h n : ℕ) (u : Cell h → ℕ) :=
  write h (fun x => (wordCode n).symm (u x : ZMod (2 ^ n)))

theorem exact_correlation (h d : ℕ) (u : Cell h → ℕ) (hu : ∀ x, u x ≤ 2 ^ d) (z : Cell h) :
    let n := 2 * (h + d) + 1
    let e := wordCode n
    (view e h (correlation e h (encode h n u)) z).val = 2 ^ h * ∑ x, u x * u (x + z) := by
  intro n e
  have he : view e h (encode h n u) = fun x => (u x : ZMod (2 ^ n)) := by
    funext x
    simp only [encode, view, read_write, e, Equiv.apply_symm_apply]
  have hlim : 2 ^ h * (∑ x, u x * u (x + z)) < 2 ^ n := calc
    _ ≤ 2 ^ h * ∑ _x : Cell h, 2 ^ d * 2 ^ d :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => Nat.mul_le_mul (hu x) (hu (x + z)))
    _ = 2 ^ (2 * (h + d)) := by
      rw [sum_const, card_univ, card_cell, Nat.nsmul_eq_mul, two_mul]
      simp only [pow_add]
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
  rw [view_correlation, he]
  change ((2 : ZMod (2 ^ n)) ^ h * ∑ x, (u x : ZMod (2 ^ n)) * u (x + z)).val = _
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast_of_lt hlim

end OAI.LinearAlgebra.MatrixExponent.Mixer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Finset
open scoped Classical

variable {F X Y Z : Type} [Field F]

def Low (M : Matrix X Y F) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ b ∧
    ∃ P : Matrix X I F, ∃ Q : Matrix I Y F, M = P * Q

theorem Low.zero : Low (0 : Matrix X Y F) 0 :=
  ⟨Empty, inferInstance, by simp, 0, 0, by simp⟩

theorem Low.mono {M : Matrix X Y F} {b c : ℝ} (h : Low M b) (he : b ≤ c) : Low M c := by
  obtain ⟨I, _, hb, H⟩ := h
  exact ⟨I, inferInstance, hb.trans he, H⟩

theorem Low.add {M N : Matrix X Y F} {b c : ℝ} (h : Low M b) (h' : Low N c) :
    Low (M + N) (b + c) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  obtain ⟨J, _, hj, R, S, rfl⟩ := h'
  refine ⟨I ⊕ J, inferInstance, by simpa using add_le_add hi hj,
    fun x => Sum.elim (P x) (R x), Sum.elim Q S, ?_⟩
  ext x y
  change (∑ i, P x i * Q i y) + (∑ j, R x j * S j y) =
    ∑ k, Sum.elim (P x) (R x) k * (Sum.elim Q S k) y
  rw [Fintype.sum_sum_type]
  rfl

theorem Low.left [Fintype X] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Z X F) :
    Low (N * M) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, N * P, Q, (Matrix.mul_assoc _ _ _).symm⟩

theorem Low.right [Fintype Y] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Y Z F) :
    Low (M * N) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, P, Q * N, Matrix.mul_assoc _ _ _⟩

theorem Low.full [Fintype Y] (M : Matrix X Y F) : Low M (Fintype.card Y) :=
  ⟨Y, inferInstance, le_rfl, M, 1, by simp⟩

theorem Low.sub {M N : Matrix X Y F} {r s : ℝ} (h : Low M r) (h' : Low N s) :
    Low (M - N) (r + s) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h'
  rw [sub_eq_add_neg]
  exact h.add ⟨I, inferInstance, hi, -P, Q, by simp⟩

theorem approx_mul [Fintype X] {M N P Q : Matrix X X F} {r s : ℝ}
    (hp : Low (M - P) r) (hq : Low (N - Q) s) : Low (M * N - P * Q) (r + s) := by
  rw [show M * N - P * Q = (M - P) * N + P * (N - Q) by rw [sub_mul, mul_sub]; abel]
  exact (hp.right _).add (hq.left _)

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Registers (n m : ℕ) := Fin (n + 1) → Bits m

variable {n m : ℕ}

def Near (M : Matrix (Registers n m) (Registers n m) F) (t b : ℝ) : Prop :=
  ∃ N, Low (M - N) b ∧ ∀ x y, N x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ t

variable {M N : Matrix (Registers n m) (Registers n m) F} {a b c d : ℝ}

theorem Near.exact (hM : ∀ x y, M x y ≠ 0 → ∀ j ≠ 0, x j = y j) : Near M 0 0 :=
  ⟨M, by rw [sub_self]; exact Low.zero, fun x y h j hj => by simp [hM x y h j hj]⟩

theorem Near.mul (h : Near M a b) (h' : Near N c d) : Near (M * N) (a + c) (b + d) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  refine ⟨P * Q, ?_, fun x y hxy j hj => ?_⟩
  · exact approx_mul hp hq
  · obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, P x z * Q z y) ≠ 0 from hxy)
    calc
      _ ≤ (hammingDist (x j) (z j) : ℝ) + hammingDist (z j) (y j) := by
        exact_mod_cast hammingDist_triangle (x j) (z j) (y j)
      _ ≤ _ := add_le_add (hp' _ _ (left_ne_zero_of_mul hz) j hj)
        (hq' _ _ (right_ne_zero_of_mul hz) j hj)

theorem Near.mono (h : Near M a b) (h₁ : a ≤ c) (h₂ : b ≤ d) : Near M c d := by
  obtain ⟨P, hp, hp'⟩ := h
  exact ⟨P, hp.mono h₂, fun x y h j hj => (hp' x y h j hj).trans h₁⟩

theorem diag_low [DecidableEq X] (u : Finset X) :
    Low (Matrix.diagonal (fun x : X => if x ∈ u then (1 : F) else 0)) u.card := by
  refine ⟨↥u, inferInstance, by simp, fun x j => if x = j.val then 1 else 0,
    fun j y => if y = j.val then 1 else 0, ?_⟩
  ext x y
  change _ = ∑ j : u, (if x = j.val then (1 : F) else 0) * (if y = j.val then 1 else 0)
  rw [sum_coe_sort u (fun j => (if x = j then (1 : F) else 0) * (if y = j then 1 else 0))]
  by_cases h : x = y <;> simp [h]

theorem Near.crop (u : Finset (Registers n m))
    (h : ∀ x ∉ u, ∀ y ∉ u, M x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ a) :
    Near M a (2 * u.card) := by
  let P := Matrix.diagonal (fun x => if x ∈ u then (1 : F) else 0)
  let Q := Matrix.diagonal (fun x => if x ∈ u then (0 : F) else 1)
  have hq : P = 1 - Q := by
    ext x y
    by_cases he : x = y <;> by_cases hx : y ∈ u <;> simp [P, Q, he, hx]
  refine ⟨Q * M * Q, ?_, fun x y hxy => ?_⟩
  · have hp : Low P u.card := diag_low u
    rw [show M - Q * M * Q = P * M + Q * M * P by rw [hq, sub_mul, mul_sub, one_mul, mul_one]; abel, two_mul]
    exact (hp.right M).add (hp.left _)
  · simp [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul] at hxy
    exact h x hxy.2.1 y hxy.1 hxy.2.2

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Finset Real

private theorem mass {m : ℕ} (x : Fin m → Bool) (r : ℝ) :
    ∑ y, r ^ hammingDist x y = (1 + r) ^ m := by
  let f (i : Fin m) (b : Bool) := if x i ≠ b then r else 1
  have hy (y : Fin m → Bool) : r ^ hammingDist x y = ∏ i, f i (y i) := by
    simp only [f, prod_ite, prod_const, one_pow, mul_one, hammingDist]
  have hi (i : Fin m) : ∑ b, f i b = 1 + r := by
    unfold f
    cases x i <;> simp [add_comm]
  simp_rw [hy]
  rw [← Fintype.prod_sum f]
  simp only [hi, prod_const, card_univ, Fintype.card_fin]

private theorem weighted_ball {m : ℕ} (x : Fin m → Bool) {r a d : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hd : log (1 + r) - a * log r ≤ d * log 2) :
    (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ (d * m) := by
  let S := (univ : Finset (Fin m → Bool)).filter fun y => (hammingDist x y : ℝ) ≤ a * m
  apply (mul_le_mul_iff_left₀ (exp_pos (log r * (a * m)))).mp
  calc
    _ = ∑ _ ∈ S, exp (log r * (a * m)) := by simp [S]
    _ ≤ ∑ y ∈ S, r ^ hammingDist x y := by
      apply sum_le_sum
      intro y hy
      rw [← rpow_natCast, rpow_def_of_pos hr]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_filter.mp hy).2 (log_nonpos hr.le hr'))
    _ ≤ ∑ y, r ^ hammingDist x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (1 + r) ^ m := mass x r
    _ ≤ _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity), rpow_def_of_pos (by norm_num), ← exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]

theorem ball_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ t * m} : ℝ) ≤ (2 : ℝ) ^ (δ * m) := by
  let b := δ * log 2 / 2
  have hb : 0 < b := by unfold b; positivity
  let r := min b (1 / 2)
  have hr : 0 < r := lt_min hb (by norm_num)
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hk : log r < 0 := log_neg hr hr'
  refine ⟨-b / log r, div_pos_of_neg_of_neg (neg_neg_of_pos hb) hk, fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [div_mul_cancel₀ _ hk.ne]
  have he := log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
  have hl : r ≤ b := min_le_left _ _
  unfold b at hl ⊢
  linarith

private theorem below_half {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * m) := by
  let r := a + 1 / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < (1 + r) / 2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at h₂
  have h₃ := mul_lt_mul_of_neg_right (show a < r / 2 by unfold r; linarith) (log_neg hr hr')
  have hl : log (1 + r) - a * log r < log 2 := by linarith
  have hp : 0 < log 2 := by positivity
  refine ⟨1 - (log (1 + r) - a * log r) / log 2,
    sub_pos.mpr ((div_lt_one hp).mpr hl), fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']

private theorem opposite {m : ℕ} (x : Fin m → Bool) :
    hammingDist (fun _ => false) x + hammingDist (fun _ => true) x = m := by
  have he : (univ.filter (fun i => true ≠ x i)) = univ.filter (fun i => ¬false ≠ x i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    cases x i <;> simp
  rw [hammingDist, hammingDist, he, card_filter_add_card_filter_not]
  simp

theorem tail_bound {t : ℝ} (ht : 0 < t) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
    (#{x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) ≤
      2 * (2 : ℝ) ^ ((1 - δ) * m) := by
  let a := max 0 (1 / 2 - t)
  obtain ⟨δ, hd, hb⟩ := below_half (le_max_left _ _) (show a < 1 / 2 from max_lt (by norm_num) (by linarith))
  refine ⟨δ, hd, fun m => ?_⟩
  let S (b : Bool) := (univ : Finset (Fin m → Bool)).filter
    fun x => (hammingDist (fun _ => b) x : ℝ) ≤ a * m
  have h : ({x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : Finset _) ⊆
      S false ∪ S true := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, lt_abs] at hx
    simp only [S, mem_union, mem_filter, mem_univ, true_and]
    have he : (hammingDist (fun _ => false) x : ℝ) + hammingDist (fun _ => true) x = m :=
      by exact_mod_cast opposite x
    have ha := mul_le_mul_of_nonneg_right (show 1 / 2 - t ≤ a from le_max_right _ _) (Nat.cast_nonneg m)
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  have hh := (card_le_card h).trans (card_union_le _ _)
  calc
    _ ≤ ((S false).card : ℝ) + (S true).card := by exact_mod_cast hh
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hb m _) (hb m _)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

def seriesField (E : Type*) [Field E] : Subfield (HahnSeries ℚ E) :=
  Subfield.closure {x | ∃ r : ℚ, ∃ a : E, HahnSeries.single r a = x}

abbrev K0 (E : Type*) [Field E] := ↥(seriesField E)

namespace K0

variable {E L : Type*} [Field E] [Field L]

private theorem single_mem (r : ℚ) (a : E) : HahnSeries.single r a ∈ seriesField E :=
  Subfield.subset_closure ⟨r, a, rfl⟩

def C : E →+* K0 E := HahnSeries.C.codRestrict (seriesField E) (single_mem 0)

instance : Algebra E (K0 E) := C.toAlgebra

def t (r : ℚ) : K0 E := ⟨HahnSeries.single r 1, single_mem _ _⟩

@[simp] theorem t_zero : (t 0 : K0 E) = 1 := rfl

@[simp] theorem t_ne_zero (r : ℚ) : (t r : K0 E) ≠ 0 :=
  fun he => HahnSeries.single_ne_zero one_ne_zero (congrArg Subtype.val he)

theorem t_add (r s : ℚ) : (t (r + s) : K0 E) = t r * t s := by
  apply Subtype.ext
  change HahnSeries.single (r + s) 1 = HahnSeries.single r (1 : E) * HahnSeries.single s 1
  rw [HahnSeries.single_mul_single, mul_one]

@[simp] theorem t_neg (r : ℚ) : (t (-r) : K0 E) = (t r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← t_add, neg_add_cancel, t_zero]

theorem t_pow (r : ℚ) (n : ℕ) : (t r : K0 E) ^ n = t (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, t_add, pow_succ, ih]

theorem t_zpow (r : ℚ) (n : ℤ) : (t r : K0 E) ^ n = t (n * r) := by
  cases n with
  | ofNat n => simpa using t_pow (E := E) r n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, Int.cast_neg, neg_mul, t_neg]
    rw [show (n : ℤ) + 1 = ↑(n + 1) by rfl, zpow_natCast]
    simpa using congrArg Inv.inv (t_pow (E := E) r (n + 1))

def val (E : Type*) [Field E] : AddValuation (K0 E) (WithTop ℚ) :=
  (HahnSeries.addVal ℚ E).comap (seriesField E).subtype

theorem val_def (x : K0 E) : val E x = (Subtype.val x).orderTop := HahnSeries.addVal_apply

@[simp] theorem val_t (r : ℚ) : val E (t r) = ↑r :=
  (val_def _).trans (HahnSeries.orderTop_single one_ne_zero)

@[simp] theorem val_C {a : E} (ha : a ≠ 0) : val E (C a) = 0 :=
  (val_def _).trans (HahnSeries.orderTop_single ha)

theorem induction_on {P : K0 E → Prop} (x : K0 E)
    (hc : ∀ a, P (C a)) (ht : ∀ r, P (t r))
    (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x))
    (hi : ∀ x, P x → P x⁻¹) (hm : ∀ x y, P x → P y → P (x * y)) : P x := by
  obtain ⟨x, hx⟩ := x
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨r, a, rfl⟩ := hx
    have he : (⟨HahnSeries.single r a, single_mem r a⟩ : K0 E) = t r * C a := by
      apply Subtype.ext
      change _ = HahnSeries.single r (1 : E) * HahnSeries.single 0 a
      rw [HahnSeries.single_mul_single, one_mul, add_zero]
    rw [he]
    exact hm _ _ (ht r) (hc a)
  | one => exact ht 0
  | add x y hx hy h k => exact ha ⟨x, hx⟩ ⟨y, hy⟩ h k
  | neg x hx h => exact hn ⟨x, hx⟩ h
  | inv x hx h => exact hi ⟨x, hx⟩ h
  | mul x y hx hy h k => exact hm ⟨x, hx⟩ ⟨y, hy⟩ h k

theorem hom_ext {f g : K0 E →+* L} (hC : ∀ a, f (C a) = g (C a))
    (ht : ∀ r, f (t r) = g (t r)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using induction_on with
  | hc a => exact hC a
  | ht r => exact ht r
  | ha _ _ h k => rw [map_add, map_add, h, k]
  | hn _ h => rw [map_neg, map_neg, h]
  | hi _ h => rw [map_inv₀, map_inv₀, h]
  | hm _ _ h k => rw [map_mul, map_mul, h, k]

end K0
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {E : Type*} [Field E]

abbrev Depth := {l : ℚ // l ≤ 1}

abbrev diskPoint (E : Type*) [Field E] := K0 E × Depth

def leaf (z : K0 E) : diskPoint E := (z, ⟨1, le_rfl⟩)

def diskGap (x y : K0 E) (a b : ℚ) : ℚ :=
  a + b - 2 * min (min a b) ((val E (x - y)).untopD 1)

def diskDist (x y : diskPoint E) : ℚ := diskGap x.1 y.1 x.2.val y.2.val

theorem diskDist_comm (x y : diskPoint E) : diskDist x y = diskDist y x := by
  unfold diskDist diskGap
  rw [add_comm, min_comm x.2.val, AddValuation.map_sub_swap]

@[simp] theorem diskDist_self (x : diskPoint E) : diskDist x x = 0 := by
  simp [diskDist, diskGap, min_eq_left x.2.property, two_mul]

theorem leaf_dist {x y : K0 E} {r : ℚ} (h : val E (x - y) = ↑r) :
    diskDist (leaf x) (leaf y) = 2 * max (1 - r) 0 := by
  simp only [diskDist, diskGap, leaf, min_self, h, WithTop.untopD_coe]
  rcases le_total 1 r with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {E L : Type*} [Field E] [Field L]

private def restrictSeries (f : HahnSeries ℚ E →+* HahnSeries ℚ L)
    (h : ∀ r a, f (HahnSeries.single r a) ∈ seriesField L) : K0 E →+* K0 L :=
  (f.comp (seriesField E).subtype).codRestrict (seriesField L) fun x => by
    have H : seriesField E ≤ (seriesField L).comap f :=
      Subfield.closure_le.mpr (by rintro _ ⟨r, a, rfl⟩; exact h r a)
    exact H x.property

private def mapSeries (φ : E →+* L) : HahnSeries ℚ E →+* HahnSeries ℚ L where
  toFun x := x.map φ
  map_add' x y := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_one' := by ext i; simp [HahnSeries.coeff_one, apply_ite]

private theorem mapSeries_single (φ : E →+* L) (r : ℚ) (a : E) :
    mapSeries φ (HahnSeries.single r a) = HahnSeries.single r (φ a) := by
  ext i
  change φ ((HahnSeries.single r a).coeff i) = _
  by_cases h : i = r <;> simp [h]

def map (φ : E →+* L) : K0 E →+* K0 L :=
  restrictSeries (mapSeries φ) fun r a => by
    rw [mapSeries_single]
    exact Subfield.subset_closure ⟨r, φ a, rfl⟩

@[simp] theorem map_C (φ : E →+* L) (a : E) : map φ (C a) = C (φ a) :=
  Subtype.ext (mapSeries_single φ 0 a)

@[simp] theorem map_t (φ : E →+* L) (r : ℚ) : map φ (t r) = t r :=
  Subtype.ext ((mapSeries_single φ r 1).trans (congrArg _ φ.map_one))

@[simp] theorem val_map (φ : E →+* L) (x : K0 E) : val L (map φ x) = val E x := by
  have e : (Subtype.val (map φ x)).support = (Subtype.val x).support := by
    ext i
    change φ ((Subtype.val x).coeff i) ≠ 0 ↔ (Subtype.val x).coeff i ≠ 0
    exact map_ne_zero φ
  rw [val_def, val_def]
  by_cases h : x = 0
  · simp [h]
  have hu : Subtype.val x ≠ 0 := fun he => h (Subtype.ext he)
  have hv : Subtype.val (map φ x) ≠ 0 := fun he => (map_ne_zero (map φ)).mpr h (Subtype.ext he)
  simp only [HahnSeries.orderTop_of_ne_zero hu, HahnSeries.orderTop_of_ne_zero hv, e]

private def expand (d : ℚ) (hd : 0 < d) : HahnSeries ℚ E →+* HahnSeries ℚ E :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft d) (fun _ _ => mul_left_cancel₀ hd.ne')
    (fun _ _ => mul_le_mul_iff_right₀ hd)

private theorem expand_single (d : ℚ) (hd : 0 < d) (r : ℚ) (a : E) :
    expand d hd (HahnSeries.single r a) = HahnSeries.single (d * r) a :=
  HahnSeries.embDomain_single

def dilate (d : ℚ) (hd : 0 < d) : K0 E →+* K0 E :=
  restrictSeries (expand d hd) fun r a => by
    rw [expand_single]
    exact Subfield.subset_closure ⟨d * r, a, rfl⟩

@[simp] theorem dilate_C (d : ℚ) (hd : 0 < d) (a : E) : dilate d hd (C a) = C a := by
  apply Subtype.ext
  change expand d hd (HahnSeries.single 0 a) = HahnSeries.single 0 a
  rw [expand_single, mul_zero]

@[simp] theorem dilate_t (d : ℚ) (hd : 0 < d) (r : ℚ) :
    dilate d hd (t r : K0 E) = t (d * r) :=
  Subtype.ext (expand_single d hd r 1)

theorem val_dilate (d : ℚ) (hd : 0 < d) (x : K0 E) :
    val E (dilate d hd x) = WithTop.map (fun r => d * r) (val E x) := by
  rw [val_def, val_def]
  exact HahnSeries.orderTop_embDomain

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F X I : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype X]

def matPower (M : I → Matrix X X F) : Matrix (I → X) (I → X) F :=
  fun x y => ∏ i, M i (x i) (y i)

theorem matPower_mul (M N : I → Matrix X X F) :
    matPower (fun i => M i * N i) = matPower M * matPower N := by
  ext x y
  simp only [matPower, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

variable {n m : ℕ}

abbrev Col (n : ℕ) := Fin (n + 1) → Bool
abbrev Op (F : Type) (n m : ℕ) := Matrix (Registers n m) (Registers n m) F

def swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) := x ∘ Equiv.swap 0 i

omit [Fintype X] in
@[simp] theorem swap_swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) : swap i (swap i x) = x :=
  funext fun _ => congrArg x (Equiv.swap_apply_self _ _ _)

def exchange (F X : Type) [Field F] [DecidableEq X] (i : Fin (n + 1)) :
    Matrix (Fin (n + 1) → X) (Fin (n + 1) → X) F := fun x y => if y = swap i x then 1 else 0

def column (x : Registers n m) (b : Fin m) : Col n := fun i => x i b

def parallel (m : ℕ) (A : Matrix (Col n) (Col n) F) : Op F n m :=
  fun x y => ∏ b, A (column x b) (column y b)

theorem parallel_mul (A B : Matrix (Col n) (Col n) F) :
    parallel m (A * B) = parallel m A * parallel m B := by
  ext x y
  simp only [parallel, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
  let e := Equiv.piComm (fun (_ : Fin (n + 1)) (_ : Fin m) => Bool)
  exact (e.sum_comp _).symm

theorem parallel_exchange (i : Fin (n + 1)) :
    parallel m (exchange F Bool i) = exchange F (Bits m) i := by
  ext x y
  change (∏ b, if column y b = swap i (column x b) then (1 : F) else 0) =
    if y = swap i x then 1 else 0
  by_cases h : y = swap i x
  · rw [ite_eq_left h]
    exact prod_eq_one (fun _ _ => ite_eq_left (by rw [h]; rfl))
  · rw [ite_eq_right h]
    obtain ⟨a, b, he⟩ : ∃ a b, y a b ≠ swap i x a b := by simpa [funext_iff] using h
    exact prod_eq_zero (mem_univ b) (ite_eq_right fun e => he (congrFun e a))

def starts (i : Fin (n + 1)) (b : Bool) (x : Col n) : Prop := x 0 = b ∧ x i ≠ b

def shear (i : Fin (n + 1)) (b : Bool) (v : F) : Matrix (Col n) (Col n) F :=
  fun x y => (if y = x then 1 else 0) +
    if starts i b x then (if y = swap i x then v else 0) else 0

private theorem shear_mul (i : Fin (n + 1)) (b : Bool) (v : F)
    (A : Matrix (Col n) (Col n) F) (x y : Col n) :
    (shear i b v * A) x y = A x y + if starts i b x then v * A (swap i x) y else 0 := by
  by_cases h : starts i b x <;> simp [Matrix.mul_apply, shear, h, add_mul, sum_add_distrib, ite_mul]

def signs (F : Type) [Field F] (i : Fin (n + 1)) : Matrix (Col n) (Col n) F :=
  Matrix.diagonal fun x => if starts i false x then -1 else 1

theorem exchange_shears (i : Fin (n + 1)) :
    exchange F Bool i = shear i false 1 * (shear i true (-1) * (shear i false 1 * signs F i)) := by
  ext x y
  simp only [shear_mul, swap_swap, one_mul, neg_one_mul, exchange]
  have h₁ : swap i x 0 = x i := by simp [swap]
  have h₂ : swap i x i = x 0 := by simp [swap]
  have hsame (h : x 0 = x i) : swap i x = x := by
    funext a
    simp only [swap, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hd (a : Col n) : signs F i a y =
      if y = a then (if starts i false a then -1 else 1) else 0 := by
    simp only [signs, Matrix.diagonal_apply, eq_comm (a := a)]
  simp only [hd, starts, h₁, h₂]
  rcases Bool.dichotomy (x 0) with h₀|h₀ <;> rcases Bool.dichotomy (x i) with hi|hi <;> simp [h₀, hi] at hsame ⊢ <;>
    first | rw [hsame] | split_ifs <;> ring

theorem near_signs (i : Fin (n + 1)) : Near (parallel m (signs F i)) 0 0 := by
  apply Near.exact
  intro x y h j _
  funext b
  have hb := prod_ne_zero_iff.mp h b (mem_univ b)
  by_contra he
  exact hb (Matrix.diagonal_apply_ne _ (fun he' => he (congrFun he' j)))

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def weight (x : Registers n m) : ℝ := hammingDist (fun _ => false) (x 0)

private theorem count_dist (x y : Bits m) :
    (hammingDist x y : ℝ) = ∑ b, if x b = y b then 0 else 1 := by
  simp [hammingDist, sum_ite]

private theorem shear_dist (i : Fin (n + 1)) (b : Bool) (v : F) (x y : Registers n m)
    (h : parallel m (shear i b v) x y ≠ 0) (j : Fin (n + 1)) :
    (hammingDist (x j) (y j) : ℝ) ≤ |weight y - weight x| := by
  let s : ℝ := if b then -1 else 1
  have step (u w : Col n) (h : shear i b v u w ≠ 0) :
      (if u j = w j then (0 : ℝ) else 1) ≤
        s * ((if false = w 0 then 0 else 1) - (if false = u 0 then 0 else 1)) := by
    by_cases he : w = u
    · simp [he]
    have hh : starts i b u ∧ w = swap i u := by
      by_contra hh
      by_cases h' : starts i b u <;> simp_all [shear]
    have h₀ : u 0 = b := hh.1.1
    have h₁ : w 0 ≠ b := by simpa [hh.2, swap] using hh.1.2
    cases b <;> simp [s, h₀, h₁] <;> split_ifs <;> norm_num
  have hs : (hammingDist (x j) (y j) : ℝ) ≤ s * (weight y - weight x) := by
    simp only [weight, count_dist, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun k hk => step _ _ (prod_ne_zero_iff.mp h k hk)
  cases b
  · exact hs.trans (by simpa [s] using le_abs_self (weight y - weight x))
  · exact hs.trans (by simpa [s] using neg_le_abs (weight y - weight x))

private def bad (n m : ℕ) (t : ℝ) : Finset (Registers n m) :=
  {x | t * m < |weight x - (m : ℝ) / 2|}

private theorem near_shear (i : Fin (n + 1)) (t : ℝ) (b : Bool) (v : F) :
    Near (parallel m (shear i b v)) (2 * (t * m)) (2 * (bad n m t).card) := by
  apply Near.crop
  intro x hx y hy h j _
  simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hx hy
  refine (shear_dist i b v x y h j).trans ?_
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

private theorem bad_count (n m : ℕ) (t : ℝ) :
    (bad n m t).card ≤
      #{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} * 2 ^ (m * n) := by
  let S : Finset (Bits m) :=
    {x | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|}
  let e := (Fin.consEquiv (fun _ : Fin (n + 1) => Bits m)).symm
  have h : (bad n m t).image e ⊆ S ×ˢ univ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, mem_univ _⟩
  simpa [card_image_of_injective _ e.injective, Bits, S, pow_mul] using card_le_card h

theorem near_exchange (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) (i : Fin (n + 1)),
      Near (exchange F (Bits m) i) (6 * (t * m)) (12 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) := by
  obtain ⟨δ, hδ, h⟩ := tail_bound ht
  let c := min 1 δ
  refine ⟨c, lt_min zero_lt_one hδ, min_le_left _ _, fun m i => ?_⟩
  have he : ((bad n m t).card : ℝ) ≤ 2 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m) := calc
    _ ≤ (#{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) *
      (2 : ℝ) ^ (m * n) := by exact_mod_cast bad_count n m t
    _ ≤ 2 * (2 : ℝ) ^ ((1 - δ) * m) * (2 : ℝ) ^ (m * n) := mul_le_mul_of_nonneg_right (h m) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right (show c ≤ δ from min_le_right _ _) (Nat.cast_nonneg m)]
  rw [← parallel_exchange, exchange_shears, parallel_mul, parallel_mul, parallel_mul]
  have hf := near_shear (m := m) i t false (1 : F)
  have hg := near_shear (m := m) i t true (-1 : F)
  exact (hf.mul (hg.mul (hf.mul (near_signs i)))).mono (by linarith) (by linarith)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def applyAt (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) : Op F n m :=
  matPower (fun j => if j = i then B else 1)

private theorem conjugate (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) :
    applyAt B i = exchange F (Bits m) i * applyAt B 0 * exchange F (Bits m) i := by
  ext x y
  have h (z : Registers n m) : y = swap i z ↔ z = swap i y := by
    constructor <;> rintro rfl <;> simp
  simp only [Matrix.mul_apply, exchange, h, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  simp only [sum_ite_eq', mem_univ, ite_true]
  unfold applyAt matPower
  rw [← Equiv.prod_comp (Equiv.swap 0 i)]
  refine prod_congr rfl fun j _ => ?_
  have hj : Equiv.swap 0 i j = i ↔ j = 0 := by
    rw [← (Equiv.swap 0 i).injective.eq_iff (a := j), Equiv.swap_apply_left]
  simp [swap, hj]

private theorem local_exact (B : Matrix (Bits m) (Bits m) F) :
    Near (applyAt B (0 : Fin (n + 1))) 0 0 := by
  apply Near.exact
  intro x y h j hj
  unfold applyAt matPower at h
  have hn := prod_ne_zero_iff.mp h j (mem_univ _)
  simpa [hj, Matrix.one_apply] using hn

private theorem parallel_near (B : Matrix (Bits m) (Bits m) F) {a b : ℝ}
    (h : ∀ i : Fin (n + 1), Near (exchange F (Bits m) i) a b) :
    Near (matPower (fun _ : Fin (n + 1) => B)) (2 * (n + 1) * a) (2 * (n + 1) * b) := by
  let T (s : Finset (Fin (n + 1))) := matPower (fun i => if i ∈ s then B else 1)
  have go (s : Finset (Fin (n + 1))) : Near (T s) (2 * s.card * a) (2 * s.card * b) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]
      apply Near.exact
      intro x y h j _
      have hn := prod_ne_zero_iff.mp h j (mem_univ _)
      simpa [Matrix.one_apply] using hn
    | @insert i s hi ih =>
      have eq : T (insert i s) = applyAt B i * T s := by
        unfold T applyAt
        rw [← matPower_mul]
        congr 1
        funext j
        by_cases he : j = i <;> simp [he, hi]
      rw [eq, conjugate, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact ((((h i).mul (local_exact B)).mul (h i)).mul ih).mono (by linarith) (by linarith)
  simpa [T] using go univ

private theorem row_size (n m : ℕ) (x : Registers n m) (t : ℝ)
    (S : Finset (Registers n m))
    (h : ∀ y ∈ S, ∀ i ≠ 0, (hammingDist (x i) (y i) : ℝ) ≤ t * m)
    (hb : ∀ u : Bits m, (#{v | (hammingDist u v : ℝ) ≤ t * m} : ℝ) ≤
      (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m)) : S.card ≤ 2 ^ (2 * m) := by
  let B (i : Fin (n + 1)) : Finset (Bits m) :=
    if i = 0 then univ else univ.filter fun v => (hammingDist (x i) v : ℝ) ≤ t * m
  have hsub : S ⊆ Fintype.piFinset B := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = 0
    · simp [B, hi]
    · simpa [B, hi] using h y hy i hi
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset, Fin.prod_univ_succ] at hcard
  have hz : (B 0).card = 2 ^ m := by simp [B, Bits]
  have htail : (∏ i : Fin n, ((B i.succ).card : ℝ)) ≤ (2 : ℝ) ^ m := calc
    _ ≤ ∏ _i : Fin n, (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m) := by
      refine prod_le_prod₀ (by intros; positivity) fun i _ => ?_
      simpa [B] using hb (x i.succ)
    _ ≤ _ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [show 1 / ((n : ℝ) + 1) * m * n = (m * n) / ((n : ℝ) + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have ht : ∏ i : Fin n, (B i.succ).card ≤ 2 ^ m := by exact_mod_cast htail
  rw [hz] at hcard
  rw [two_mul, pow_add]
  exact hcard.trans (Nat.mul_le_mul_left _ ht)

theorem sparse_power (n : ℕ) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
    ∀ m (B : Matrix (Bits m) (Bits m) F), ∃ D : Op F n m,
      Low (matPower (fun _ : Fin (n + 1) => B) - D) (C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) ∧
      ∀ x, #{y | D x y ≠ 0} ≤ 2 ^ (2 * m) := by
  obtain ⟨t, ht, hb⟩ := ball_bound (by positivity : 0 < 1 / ((n : ℝ) + 1))
  let u := t / (12 * ((n : ℝ) + 1))
  obtain ⟨c, hc, hc', he⟩ := near_exchange (F := F) n (show 0 < u by positivity)
  refine ⟨c, 24 * ((n : ℝ) + 1), hc, hc', by positivity, fun m B => ?_⟩
  obtain ⟨D, hd, hD⟩ := parallel_near B (he m)
  refine ⟨D, hd.mono (by linarith), fun x => row_size n m x t _ ?_ (hb m)⟩
  intro y hy i hi
  refine (hD x y (mem_filter.mp hy).2 i hi).trans_eq ?_
  unfold u
  field_simp
  ring

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Spectral

variable {E : Type*} [Field E]

abbrev Four (α : Type*) := Fin 4 → α

def diskAffine (a b : Four (K0 E)) (u : K0 E) : Four (K0 E) := fun i => a i + b i * u

def armEnd {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ) (u : K0 E) :
    Option (Fin n) → K0 E
  | none => t (-r none) * u
  | some j => c j + t (r (some j)) * u

structure MotionTree (F : Type) [Field F] (E : Type*) [Field E] where
  rate : Four (K0 E) → Four ℚ → ℝ
  realized (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    ∃ D : ℝ, ∃ P ∈ Tensor.ordinary F (Fin 4) D, P 2 = rate x l ∧
      ∀ i j, P (Tensor.wire F i j 2) = (diskGap (x i) (x j) (l i) (l j) : ℝ)
  chord (x y z : Four (K0 E)) (l m k : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hm : ∀ i, m i ≤ 1) (hk : ∀ i, k i ≤ 1)
    (θ : ℚ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (left : ∀ i, diskGap (x i) (z i) (l i) (k i) = θ * diskGap (x i) (y i) (l i) (m i))
    (right : ∀ i, diskGap (z i) (y i) (k i) (m i) = (1 - θ) * diskGap (x i) (y i) (l i) (m i)) :
    rate z k ≤ (1 - (θ : ℝ)) * rate x l + θ * rate y m
  star {n : ℕ} (a b : Four (K0 E)) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (rate (diskAffine a b (armEnd c r (u j) j)) (k j) -
        rate (diskAffine a b v) l) / (r j : ℝ)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Spectral Finset

variable {F : Type} [Field F] {E : Type*} [Field E]

private theorem path_cost {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (h : P ∈ Tensor.ordinary F (Fin 4) D) (a b c d : Fin 4)
    (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    P 2 ≤ P (Tensor.wire F a b 2) + P (Tensor.wire F b c 2) + P (Tensor.wire F c d 2) := by
  let W (a b : Fin 4) := Tensor.wire F a b 2
  have h₁ := Tensor.shared_join F (U := {a, b}) (V := {b, c, d}) (c := b) (by simp) (by simp) 2
  have h₂ := Tensor.shared_join F (U := {b, c}) (V := {c, d}) (c := c) (by simp) (by simp) 2
  rw [show ({a, b} : Finset (Fin 4)) ∪ {b, c, d} = univ by rw [← ha]; ext; simp; tauto, Tensor.shared_all] at h₁
  rw [show ({b, c} : Finset (Fin 4)) ∪ {c, d} = {b, c, d} by simp] at h₂
  have h₃ : (2 : Tensor F (Fin 4)) ≤ W a b * (W b c * W c d) :=
    h₁.trans (Tensor.mul_le_mul_left _ _ _ h₂)
  obtain ⟨s, hs, f, hf, rfl⟩ := h
  have hpos (i j : Fin 4) : 0 < f (W i j) := by
    rw [show f (W i j) = _ from Tensor.price_wire f hf _ _ (by decide : 0 < 2)]
    positivity
  have he := Real.log_le_log (show 0 < f 2 by rw [map_ofNat]; norm_num) (hf h₃)
  rw [f.map_mul, f.map_mul, Real.log_mul (hpos _ _).ne' (mul_ne_zero (hpos _ _).ne' (hpos _ _).ne'),
    Real.log_mul (hpos _ _).ne' (hpos _ _).ne'] at he
  have he' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hs.1
  simpa only [Tensor.values, W, add_div, mul_add, add_assoc] using he'

namespace MotionTree
variable (H : MotionTree F E)

theorem path (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1)
    (a b c d : Fin 4) (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    H.rate x l ≤ (diskGap (x a) (x b) (l a) (l b) + diskGap (x b) (x c) (l b) (l c) +
      diskGap (x c) (x d) (l c) (l d) : ℚ) := by
  obtain ⟨D, P, hP, he, hw⟩ := H.realized x l hl
  simpa only [he, hw, Rat.cast_add] using path_cost hP a b c d ha

theorem nonneg (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) : 0 ≤ H.rate x l := by
  obtain ⟨D, P, ⟨d, hd, f, hf, rfl⟩, he, _⟩ := H.realized x l hl
  rw [← he]
  exact Tensor.values_nonneg hd.1 hf _

end MotionTree

theorem gap_bound {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (hr : r ≤ 1) (h : (r : WithTop ℚ) ≤ val E (x - y)) : diskGap x y a b ≤ a + b - 2 * r := by
  have hm : r ≤ (val E (x - y)).untopD 1 := by
    generalize val E (x - y) = t at *
    cases t <;> simp_all
  unfold diskGap
  linarith only [le_min (le_min ha hb) hm]

theorem gap_of_le {x y : K0 E} {a b : ℚ} (ha : a ≤ b)
    (h : (a : WithTop ℚ) ≤ val E (x - y)) (ha' : a ≤ 1) : diskGap x y a b = b - a := by
  have hu := gap_bound le_rfl ha ha' h
  unfold diskGap at *
  linarith [min_le_left (min a b) ((val E (x - y)).untopD 1), min_le_left a b]

theorem gap_symm (x y : K0 E) (a b : ℚ) : diskGap x y a b = diskGap y x b a := by
  rw [diskGap, diskGap, add_comm, min_comm a b, AddValuation.map_sub_swap]

theorem gap_same (x : K0 E) {a b : ℚ} (hab : a ≤ b) (ha : a ≤ 1) :
    diskGap x x a b = b - a := gap_of_le hab (by simp) ha

theorem gap_branch {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (h : val E (x - y) = ↑r) : diskGap x y a b = a + b - 2 * r := by
  rw [diskGap, h, WithTop.untopD_coe, min_eq_right (le_min ha hb)]

theorem MotionTree.same (H : MotionTree F E) (x y : Four (K0 E)) (l : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hh : ∀ i, (l i : WithTop ℚ) ≤ val E (x i - y i)) :
    H.rate x l ≤ H.rate y l := by
  have h i : diskGap (x i) (y i) (l i) (l i) = 0 := by rw [gap_of_le le_rfl (hh i) (hl i), sub_self]
  have h' i : diskGap (x i) (x i) (l i) (l i) = 0 := by rw [gap_same _ le_rfl (hl i), sub_self]
  simpa using H.chord x y x l l l hl hl hl 1 zero_le_one le_rfl (by simp [h, h']) (by simp [h])

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Threshold
open Real

variable {b C u : ℝ}

private theorem upper {v : ℝ} (hp : 0 ≤ b + C * v) (hf : b + C * u ≤ (b + C * v) * (1 + (u - v) / 2)) :
    gain b C u ≤ gain b C v := by
  have h : max (b + C * u) 0 ≤ (b + C * v) * exp ((u - v) / 2) :=
    max_le (hf.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((u - v) / 2)]) hp))
      (by positivity)
  unfold gain
  rw [max_eq_left hp]
  calc
    _ ≤ exp (-u) * ((b + C * v) * exp ((u - v) / 2)) ^ 2 / 4 := by gcongr
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, show (2 : ℕ) * ((u - v) / 2) = u - v by ring,
        mul_left_comm, ← exp_add, show -u + (u - v) = -v by ring]
      ring

theorem maximum (b : ℝ) (hC : 0 < C) :
    let v := max 0 (2 - b / C)
    gain b C v = optimum b C ∧ IsGreatest {s | ∃ u : ℝ, 0 ≤ u ∧ gain b C u = s} (optimum b C) := by
  let v := max 0 (2 - b / C)
  have he : gain b C v = optimum b C ∧ ∀ u : ℝ, 0 ≤ u → gain b C u ≤ gain b C v := by
    by_cases h : b ≤ 2 * C
    · have hv : v = 2 - b / C := max_eq_right (sub_nonneg.mpr ((div_le_iff₀ hC).mpr h))
      have hp : b + C * v = 2 * C := by rw [hv]; field_simp; ring
      refine ⟨?_, fun u _ => upper (by linarith) ?_⟩
      · rw [optimum, ite_eq_left h, gain, hp, max_eq_left (by positivity), hv, neg_sub]
        ring
      · rw [hp]
        linarith
    · have hv : v = 0 := max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hC).mpr (le_of_not_ge h)))
      rw [hv]
      refine ⟨by simp [optimum, h, gain, show 0 ≤ b by linarith], fun u hu => upper (by linarith) ?_⟩
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) hu]
  exact ⟨he.1, ⟨v, le_max_left _ _, he.1⟩, fun _ ⟨u, hu, heq⟩ => heq ▸ (he.2 u hu).trans_eq he.1⟩

theorem square_optimum {a : ℝ} (ha : 0 < a) (he : a ≤ Real.sqrt (exp 1)) :
    optimum (4 * log a) 1 = exp (-2) * a ^ 4 := by
  have h := log_le_log ha he
  rw [log_sqrt (by positivity), log_exp] at h
  rw [optimum, ite_eq_left (by linarith), one_pow, one_mul, div_one]
  rw [show 4 * log a - 2 = -2 + (4 : ℕ) * log a by ring, exp_add, exp_nat_mul, exp_log ha]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Threshold
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter
open scoped Topology

variable {x y s t b : ℝ} {k X Y Z : ℕ → ℝ}

private theorem side_ratio (hk : Tendsto k atTop atTop)
    (hX : Tendsto (fun n => X n - x * k n) atTop (𝓝 s)) :
    Tendsto (fun n => X n / k n) atTop (𝓝 x) := by
  have h := (hX.div_atTop hk).add_const x
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hk.eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem shifted_threshold_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hk : Tendsto k atTop atTop)
    (hX : Tendsto (fun n => X n - x * k n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * k n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * k n) atTop (𝓝 (b * (x * y)))) :
    Tendsto (fun n => k n * (U (X n) (Y n) (Z n) - X n - Y n)) atTop
      (𝓝 ((max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4)) := by
  have h₁ := side_ratio hk hX
  have h₂ := side_ratio hk hY
  have h₃ := side_ratio hk hZ
  have hy' : y = 1 - x := by linarith
  let p n := (X n + Y n) * Z n - X n * Y n
  have hp : Tendsto (fun n => p n / k n) atTop (𝓝 ((x * y) * (b + (y / x) * s + (x / y) * t))) := by
    have h := (((h₁.add h₂).mul hZ).add ((h₂.const_sub (x * y)).mul hX)).add
      (hY.const_mul (x * y - x))
    rw [show (x + y) * (b * (x * y)) + (x * y - y) * (-s) + (x * y - x) * (-t) = (x * y) * (b + (y / x) * s + (x / y) * t) by
      field_simp; rw [hy']; ring] at h
    apply h.congr'
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    unfold p
    rw [hy']
    field_simp
    ring
  have h := ((hp.max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2).div
    (((h₁.const_mul 4).mul h₂).mul h₃) (by positivity)
  let u := b + (y / x) * s + (x / y) * t
  have he : max ((x * y) * u) 0 = (x * y) * max u 0 := by
    rw [mul_max_of_nonneg _ _ (mul_pos hx hy).le, mul_zero]
  rw [he, show ((x * y) * max u 0) ^ 2 / (4 * x * y * (x * y)) = (max u 0) ^ 2 / 4 by field_simp] at h
  apply h.congr'
  have hzx : x * y < x := mul_lt_of_lt_one_right hx (by linarith)
  have hzy : x * y < y := mul_lt_of_lt_one_left hy (by linarith)
  filter_upwards [hk.eventually_gt_atTop 0, h₃.eventually_const_lt (mul_pos hx hy),
    h₃.eventually_lt h₁ hzx, h₃.eventually_lt h₂ hzy] with n hn hz hx' hy''
  have hZ₀ : 0 < Z n := (div_pos_iff_of_pos_right hn).mp hz
  have hZX := (div_lt_div_iff_of_pos_right hn).mp hx'
  have hZY := (div_lt_div_iff_of_pos_right hn).mp hy''
  have hX₀ := hZ₀.trans hZX
  have hY₀ := hZ₀.trans hZY
  have hmax : max (p n / k n) 0 = max (p n) 0 / k n := by
    simpa only [zero_div] using max_div_div_right hn.le (p n) 0
  dsimp only [Pi.div_apply]
  rw [hmax, U, ite_eq_left (le_min hZX.le hZY.le), benchmark]
  change _ = k n * (X n + Y n + (max (p n) 0) ^ 2 / (4 * X n * Y n * Z n) - X n - Y n)
  field_simp
  ring

theorem exp_shifted_threshold_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hk : Tendsto k atTop atTop)
    (hX : Tendsto (fun n => X n - x * k n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * k n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * k n) atTop (𝓝 (b * (x * y)))) :
    Tendsto (fun n => k n * (Real.exp (U (X n) (Y n) (Z n) - X n - Y n) - 1)) atTop
      (𝓝 ((max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4)) := by
  let f n := U (X n) (Y n) (Z n) - X n - Y n
  have h := shifted_threshold_limit hx hy hxy hk hX hY hZ
  have hf : Tendsto f atTop (𝓝 0) := by
    apply (h.div_atTop hk).congr'
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ (f n) hn.ne'
  have hd := (continuousAt_dslope_same.mpr (Real.hasDerivAt_exp 0).differentiableAt).tendsto.comp hf
  have he (u : ℝ) : u * dslope Real.exp 0 u = Real.exp u - 1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using sub_smul_dslope Real.exp 0 u
  simpa only [dslope_same, (Real.hasDerivAt_exp 0).deriv, Real.exp_zero, mul_one,
    Function.comp_apply, f, mul_assoc, he] using h.mul hd

noncomputable def trimmed (n : ℕ) (x s : ℝ) : ℕ := ⌈Real.exp (-s) * (n : ℝ) ^ x⌉₊

@[simp] theorem trimmed_zero (n : ℕ) (x : ℝ) : trimmed n x 0 = side n x := by
  simp [trimmed, side]

theorem trimmed_pos {n : ℕ} (hn : 0 < n) (x s : ℝ) : 0 < trimmed n x s :=
  Nat.ceil_pos.mpr (by positivity)

theorem trimmed_le (n : ℕ) (x : ℝ) (hs : 0 ≤ s) : trimmed n x s ≤ side n x := by
  apply Nat.ceil_mono
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem log_trimmed (hx : 0 < x) (s : ℝ) :
    Tendsto (fun n : ℕ => Real.log (trimmed n x s) - x * Real.log n) atTop (𝓝 (-s)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_nat_ceil_mul_div_atTop (Real.exp_pos (-s)).le).comp hn).log
    (Real.exp_ne_zero _)
  rw [Real.log_exp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  change Real.log ((trimmed n x s : ℝ) / (n : ℝ) ^ x) = _
  have hp := trimmed_pos hn' x s
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by positivity)]

theorem log_side (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.log (side n x) - x * Real.log n) atTop (𝓝 0) := by
  simpa only [trimmed_zero, neg_zero] using log_trimmed hx 0

theorem log_area (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1) :
    Tendsto (fun n : ℕ => Real.log ((side n x : ℝ) * side n y) - Real.log n) atTop (𝓝 0) := by
  have h := (log_side hx).add (log_side hy)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ := trimmed_pos hn x 0
  have h₂ := trimmed_pos hn y 0
  rw [trimmed_zero] at h₁ h₂
  rw [Real.log_mul (by positivity) (by positivity)]
  linear_combination -(Real.log n) * hxy

theorem shifted_surplus_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hX : Tendsto (fun n => X n - x * Real.log n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * Real.log n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * Real.log n) atTop (𝓝 (b * (x * y)))) :
    Tendsto (fun n => (Real.exp (U (X n) (Y n) (Z n)) - Real.exp (X n + Y n)) *
      Real.log ((side n x : ℝ) * side n y) / ((side n x : ℝ) * side n y)) atTop
      (𝓝 (Real.exp (-s - t) * (max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4)) := by
  let D n := (side n x : ℝ) * side n y
  have hk : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := log_area hx hy hxy
  have hlog : Tendsto (fun n => Real.log (D n) / Real.log n) atTop (𝓝 1) :=
    side_ratio (x := 1) hk (by simpa only [one_mul] using hd)
  have he : Tendsto (fun n => X n + Y n - Real.log (D n)) atTop (𝓝 (-s - t)) := by
    have he' := (hX.add hY).sub hd
    rw [sub_zero, ← sub_eq_add_neg] at he'
    apply he'.congr'
    filter_upwards [] with n
    unfold D
    linear_combination -(Real.log n) * hxy
  have h := (he.rexp.mul (exp_shifted_threshold_limit hx hy hxy hk hX hY hZ)).mul hlog
  rw [mul_one, ← mul_div_assoc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hk₀ : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hD : 0 < D n := by
    have hn' : 0 < n := by omega
    have h₁ := trimmed_pos hn' x 0
    have h₂ := trimmed_pos hn' y 0
    rw [trimmed_zero] at h₁ h₂
    unfold D
    positivity
  change _ = (Real.exp _ - Real.exp _) * Real.log (D n) / D n
  rw [Real.exp_sub, Real.exp_log hD, Real.exp_sub, Real.exp_sub, Real.exp_add]
  field_simp

theorem trimmed_shifted_surplus_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    {inner : ℕ → ℕ} (hinner : Tendsto (fun n => Real.log (inner n) - x * y * Real.log n) atTop
      (𝓝 (b * (x * y)))) (s t : ℝ) :
    Tendsto (fun n : ℕ =>
      (Real.exp (U (Real.log (trimmed n x s)) (Real.log (trimmed n y t)) (Real.log (inner n))) -
        (trimmed n x s : ℝ) * trimmed n y t) *
      Real.log ((side n x : ℝ) * side n y) / ((side n x : ℝ) * side n y)) atTop
      (𝓝 (Real.exp (-s - t) * (max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4)) := by
  apply (shifted_surplus_limit hx hy hxy (log_trimmed hx s) (log_trimmed hy t) hinner).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ := trimmed_pos hn x s
  have h₂ := trimmed_pos hn y t
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]

theorem Threshold.log_width (hx : 0 < x) (hy : 0 < y) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.log (Threshold.width n x y a) - x * y * Real.log n) atTop
      (𝓝 ((Real.log a / (x * y)) * (x * y))) := by
  rw [div_mul_cancel₀ _ (by positivity)]
  simpa only [trimmed, Threshold.width, neg_neg, Real.exp_log ha] using
    log_trimmed (mul_pos hx hy) (-Real.log a)

theorem threshold_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : Tendsto k atTop atTop)
    (hX : Tendsto (fun n => X n - x * k n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * k n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * k n) atTop (𝓝 0)) :
    Tendsto (fun n => k n * (U (X n) (Y n) (Z n) - X n - Y n)) atTop
      (𝓝 (((y / x) * s + (x / y) * t) ^ 2 / 4)) := by
  simpa only [zero_add, max_eq_left (by positivity : 0 ≤ (y / x) * s + (x / y) * t)] using
    shifted_threshold_limit (b := 0) hx hy hxy hk hX hY (by simpa using hZ)

theorem exp_threshold_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : Tendsto k atTop atTop)
    (hX : Tendsto (fun n => X n - x * k n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * k n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * k n) atTop (𝓝 0)) :
    Tendsto (fun n => k n * (Real.exp (U (X n) (Y n) (Z n) - X n - Y n) - 1)) atTop
      (𝓝 (((y / x) * s + (x / y) * t) ^ 2 / 4)) := by
  simpa only [zero_add, max_eq_left (by positivity : 0 ≤ (y / x) * s + (x / y) * t)] using
    exp_shifted_threshold_limit (b := 0) hx hy hxy hk hX hY (by simpa using hZ)

theorem surplus_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hX : Tendsto (fun n => X n - x * Real.log n) atTop (𝓝 (-s)))
    (hY : Tendsto (fun n => Y n - y * Real.log n) atTop (𝓝 (-t)))
    (hZ : Tendsto (fun n => Z n - x * y * Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n => (Real.exp (U (X n) (Y n) (Z n)) - Real.exp (X n + Y n)) *
      Real.log ((side n x : ℝ) * side n y) / ((side n x : ℝ) * side n y)) atTop
      (𝓝 (Real.exp (-s - t) * ((y / x) * s + (x / y) * t) ^ 2 / 4)) := by
  simpa only [zero_add, max_eq_left (by positivity : 0 ≤ (y / x) * s + (x / y) * t)] using
    shifted_surplus_limit (b := 0) hx hy hxy hX hY (by simpa using hZ)

theorem trimmed_surplus_limit (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ =>
      (Real.exp (U (Real.log (trimmed n x s)) (Real.log (trimmed n y t)) (Real.log (side n (x * y)))) -
        (trimmed n x s : ℝ) * trimmed n y t) *
      Real.log ((side n x : ℝ) * side n y) / ((side n x : ℝ) * side n y)) atTop
      (𝓝 (Real.exp (-s - t) * ((y / x) * s + (x / y) * t) ^ 2 / 4)) := by
  simpa only [zero_add, max_eq_left (by positivity : 0 ≤ (y / x) * s + (x / y) * t)] using
    trimmed_shifted_surplus_limit (b := 0) hx hy hxy (inner := fun n => side n (x * y)) (by simpa using log_side (mul_pos hx hy)) s t

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
