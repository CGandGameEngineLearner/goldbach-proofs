import Conjectures.Erdos.P388.Part036
import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part049

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DecodeFibres
section FileDecodeFibres
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open Consecutive.Label Real

variable {τ Z : Type} {a b l j A : ℕ}

theorem pow_asc (n d : ℕ) : n^d ≤ n.ascFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (Nat.le_add_right ..) ih

def toll (τ Z : Type) (a b A : ℕ) : ℕ :=
  Nat.card τ * a * b * A^(Nat.card Z) * (Nat.card Z).factorial

theorem fibre_card (τ Z : Type) [Finite Z] (a b : ℕ)
    (hl : l ≤ A*(j/2+1)) :
    Nat.card (Fibres τ Z a b l) ≤ Nat.card (Rest Z j) * toll τ Z a b A := by
  let _ := Fintype.ofFinite Z
  have hpow : l^(Nat.card Z) ≤ A^(Nat.card Z) *
      ((Nat.card Z).factorial * Nat.card (Rest Z j)) := by
    have hrest : Nat.card (Rest Z j) = (j/2+Nat.card Z).choose (Nat.card Z) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_rest]
    rw [hrest, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left hl _).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (pow_asc ..))
  rw [Fibres, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_fin, Nat.card_fin, toll]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hpow))).trans_eq (by ring)

theorem fibre_log (τ Z : Type) [Finite Z] (a b : ℕ)
    (hl : l ≤ A*(j/2+1)) :
    log (Nat.card (Fibres τ Z a b l)) ≤
      log (Nat.card (Rest Z j)) + log (toll τ Z a b A) := by
  have h := fibre_card τ Z a b hl
  by_cases h₀ : Nat.card (Fibres τ Z a b l) = 0
  · rw [h₀, Nat.cast_zero, log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hr := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀)) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Real.log_mul _ _] at hr
  · exact hr
  · exact_mod_cast left_ne_zero_of_mul (Nat.ne_of_gt ((Nat.pos_of_ne_zero h₀).trans_le h))
  · exact_mod_cast right_ne_zero_of_mul (Nat.ne_of_gt ((Nat.pos_of_ne_zero h₀).trans_le h))

variable {Γ g c h b' ρ : ℝ} {T n : ℕ}

theorem rate_le {L : ℝ} (hl : (l : ℝ) ≤ L*T) (hL : 0 ≤ L) (hr : 0 < ρ)
    (hj : j = ⌊ρ*T⌋₊ / 2) : l ≤ ⌈4*L/ρ⌉₊*(j/2+1) := by
  have hc : ⌊ρ*T⌋₊ + 1 ≤ 4*(j/2+1) := by omega
  have hc' : (⌊ρ*T⌋₊ : ℝ) + 1 ≤ 4*((j/2 : ℕ)+1 : ℝ) := by exact_mod_cast hc
  have hh := (Nat.lt_floor_add_one (ρ*T)).le.trans hc'
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine hl.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.le_ceil _) (Nat.cast_nonneg _))))
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, Nat.cast_add, Nat.cast_one]
  linear_combination L*hh

theorem fibre_log_rate (τ Z : Type) [Finite Z] (a b : ℕ)
    {L : ℝ} (hl : (l : ℝ) ≤ L*T) (hL : 0 ≤ L) (hr : 0 < ρ)
    (hj : j = ⌊ρ*T⌋₊ / 2) :
    log (Nat.card (Fibres τ Z a b l)) ≤ log (Nat.card (Rest Z j)) +
      log (toll τ Z a b ⌈4*L/ρ⌉₊) :=
  fibre_log τ Z a b (rate_le hl hL hr hj)

def width (c ρ h : ℝ) : ℕ := ⌈2*(c+2)/ρ/h⌉₊

variable {σ : Type*} [Finite σ] {v : σ → ℝ} {m : σ →₀ ℕ}

theorem Plan.exponent_lt (plan : Plan Γ g c b' ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hh : 0 < h)
    (hj : j = ⌊ρ*T⌋₊ / 2) {e : Bool} (hm : m ∈ sets hv Γ g c T e)
    (i : σ) (hi : h ≤ n * v i) :
    m i < width c ρ h * (n*(j+1)) := by
  have hr := plan.rho_pos
  have hc := plan.cost_nn
  have hn := (nsmul_le_weight (fun k => (hv k).le) m i).trans
    (((mem_rowset hv).mp hm).trans (plan.budget_le hΓ T e))
  rw [nsmul_eq_mul] at hn
  have hl : ⌊ρ*T⌋₊ + 1 ≤ 2*(j+1) := by omega
  have hl' : (⌊ρ*T⌋₊ : ℝ) + 1 ≤ 2*(j+1 : ℝ) := by exact_mod_cast hl
  have ht := (Nat.lt_floor_add_one (ρ*T)).trans_le hl'
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (mul_lt_mul_iff_left₀ (hv i)).mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hu : (c+2)*T < (j+1 : ℝ)*(2*(c+2)/ρ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hr]
    linear_combination (c+2)*ht
  refine (hn.trans_lt hu).trans_le ?_
  have ha : 2*(c+2)/ρ ≤ width c ρ h * (n*v i) :=
    ((div_le_iff₀ hh).mp (Nat.le_ceil _)).trans
      (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (j+1 : ℝ))).trans_eq (by ring)

end Consecutive.Decode
end
end
end FileDecodeFibres

-- Runs.LabelPack
section FileLabelPack
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Decode

variable {σ Z V K V' N C F U O R R' : Type} [Field K]
  {q j k : ℕ}

structure Tested [Fintype C] [Fintype F] [Fintype O] [Fintype V] [Fintype R]
    (W : Supply C F V R K) (Q U : Type) (z : Probe N O V R K) : Prop where
  span : W.spans z
  read : ∃ S : Reader N Q U O V R K, S.good z

variable [Fintype C] [Fintype F] [Fintype V] [Fintype R] [Finite σ]
  {w : V → MvPolynomial σ K} {d : C → V → K} {h : C → MvPolynomial σ K}
  {x : N → σ → K} {r : N → R → MvPolynomial σ K}
  {b : F → R → V → K}

theorem tested [CharZero K] (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) :
    Tested (supply d b) (Fin q) U (jetProbe j x w r) :=
  ⟨ht.span hr j x,build_reader s hw hord⟩

theorem lower_more [CharZero K] (s : Scheme σ U q j)
    (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) := by
  obtain ⟨S,hS⟩ := build_reader s hw hord
  let g : Mon σ j → Mon σ k := fun o => ⟨o.val,o.le.trans hj⟩
  exact ⟨S.lift g,hS.lift g (fun _ _ _ _ _ => rfl)⟩

theorem tested_more [CharZero K] (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    Tested (supply d b) (Fin q) U (jetProbe k x w r) :=
  ⟨ht.span hr k x, lower_more s hw hord hj⟩

omit [Finite σ] in
theorem invert_basis [Fintype V'] [DecidableEq V]
    {E : Matrix V' V K} {D : Matrix V V' K} (hi : D * E = 1) (w : V → MvPolynomial σ K) :
    w = extend D (extend E w) := by
  funext i
  change w i = lin (D i) (fun v => lin (E v) w)
  rw [← lin_lin (D i) E w]
  have he : (fun l => ∑ v, D i v * E v l) = (fun l => if i = l then (1:K) else 0) := by
    funext l
    rw [← Matrix.mul_apply,hi,Matrix.one_apply]
  rw [he]
  simp [lin, apply_ite]

def basisRows (D : Matrix V V' K)
    (G : Matrix R' R K) (b : F → R → V → K) : F → R' → V' → K :=
  fun u t v' => ∑ v, (∑ i, G t i * b u i v) * D v v'

theorem tested_basis [CharZero K] [Fintype V'] [Fintype R']
    [DecidableEq V] [DecidableEq R]
    {E : Matrix V' V K} {D : Matrix V V' K} {G : Matrix R' R K} {G' : Matrix R R' K}
    (hi : D * E = 1) (hg : G' * G = 1)
    (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    Tested (supply (evalExt E d) (basisRows D G b)) (Fin q) U
      (jetProbe k x (extend E w) (fun n => change G (r n))) := by
  have hE := invert_basis hi w
  exact tested_more s (ht.extend_basis E) ((hr.rows G).basis _ D hE)
    (hw.basis D (fun _ => hE)) (change_full hg hord) hj

omit [Finite σ] in
lemma Triple.axis (X : MvPolynomial σ K)
    {c : Fin (3*q) → K} (hc : Function.Injective c) :
    Triple (fun v : Fin q => X ^ v.val) (fun j v => c j ^ v.val)
      (interpolant c (fun i => X ^ i.val)) := by
  constructor
  intro i j l
  have he : i.val + j.val + l.val < 3*q := by omega
  simpa only [← pow_add] using
    (interpolate hc (fun i => X ^ i.val) ⟨_,he⟩).symm

theorem Tested.padded {W : Supply C F V R K}
    (hs : Tested W (Fin q) U (jetProbe j x w r)) (hj : j ≤ k) :
    Tested W (Fin q) U (pad j (jetProbe k x w r)) := by
  obtain ⟨S,hS⟩ := hs.read
  exact ⟨padded_span hs.span,padded_reader hS hj⟩

end Consecutive.Label
end
end
end FileLabelPack
