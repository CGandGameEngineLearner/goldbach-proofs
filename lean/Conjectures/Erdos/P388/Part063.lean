import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part062
import Mathlib.RingTheory.Ideal.Quotient.Operations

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

-- Runs.CRTQuotient
section FileCRTQuotient
section
noncomputable section
namespace Consecutive.Decode
open Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {z : σ → W p s K} {μ : W p s K} {d radius : ℝ}

def lift (μ : W p s K) (z : σ → W p s K) : Option σ → W p s K
  | none => μ
  | some i => μ * z i

namespace Projective

private def tail (w : σ → W p s K) (r : ℝ) : Ideal (WP σ s K) :=
  { carrier := {f | Jet w r f 0}, zero_mem' := Jet.refl _, add_mem' := fun {_ _} hf hg => by
      simpa only [Set.mem_setOf_eq, add_zero] using Jet.add hf hg
    smul_mem' := fun a _ hf => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, mul_zero] using Jet.mul_left hf a }

variable [CharP K p]

omit [NeZero s] in
theorem jet_test {f g : WP σ s K}
    (h : ∀ (A : Type) [CommRing A] [CharP A p] [Algebra K A] (x : σ → W p s A),
      (∀ f' g' : WP σ s K, Jet z radius f' g' → waeval x f' = waeval x g') →
      waeval x f = waeval x g) : Jet z radius f g := by
  let A := (WP σ s K) ⧸ tail z radius
  let q : WP σ s K →ₐ[K] A := Ideal.Quotient.mkₐ K _
  have hq {f' g'} : q f' = q g' ↔ Jet z radius f' g' :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hq.mp
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap K A) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p q, algHom_eq_waeval p q g]
  exact h A _ fun a b hab => by
    rw [← algHom_eq_waeval, ← algHom_eq_waeval]
    exact hq.mpr hab

def inverseAt (ν : W p s K) (n : ℕ) : MvPolynomial (Option σ) (W p s K) :=
  C ν * ∑ j ∈ Finset.range (n*s), (1 - X none * C ν) ^ j

omit [NeZero s] [CharP K p] in
theorem inverseAt_mul (ν : W p s K) (n : ℕ) :
    X none * (inverseAt (σ := σ) ν n) = 1 - (1 - X none * C ν)^(n*s) := by
  rw [inverseAt, ← mul_assoc]
  have h := mul_neg_geom_sum (1 - (X none : MvPolynomial (Option σ) (W p s K)) * C ν) (n*s)
  rw [sub_sub_cancel] at h
  exact h

omit [CharP K p] in
theorem inverseAt_center {ν : W p s K} (hν : μ * ν = 1) (z : σ → W p s K)
    {n : ℕ} (hn : 0 < n) :
    μ * eval (lift μ z) (inverseAt ν n) = 1 := by
  have hh := congrArg (eval (lift μ z)) (inverseAt_mul ν n)
  simpa [lift, hν, zero_pow (Nat.mul_pos hn (NeZero.pos s)).ne'] using hh

omit [CharP K p] in

theorem inverseAt_test {ν : W p s K} (hν : μ * ν = 1) {n : ℕ} (hn : radius < n)
    {A : Type} [CommRing A] [CharP A p] [Algebra K A] {x : Option σ → W p s A}
    (h : ∀ f g : WP (Option σ) s K, Jet (lift μ z) radius f g → waeval x f = waeval x g) :
    x none * W.map (waeval x) (expandW (inverseAt ν n)) = 1 := by
  let F : MvPolynomial (Option σ) (W p s K) := 1 - X none * C ν
  have hF : waeval (lift μ z) (W.base (expandW F)) = 0 := by
    rw [← W.base_map, map_waeval_expandW_self]
    simp [F, lift, hν]
  have hN : W.base ((W.map (waeval x) (expandW F)) ^ n) = 0 := by
    rw [map_pow, W.base_map, ← map_pow]
    exact (h _ _ (jet_pow_zero hF hn)).trans (map_zero _)
  have h0 := W.pow_s_eq_zero hN
  rw [← pow_mul] at h0
  have hh := congrArg (W.map (waeval x) ∘ expandW) (inverseAt_mul (σ := σ) ν n)
  simp only [Function.comp_apply, map_mul, expandW_X, map_waeval_wx] at hh
  rw [hh]
  change W.map (waeval x) (expandW (1 - F ^ (n*s))) = 1
  rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, h0, sub_zero]

def quotientAt (ν : W p s K) (n : ℕ) (i : σ) : MvPolynomial (Option σ) (W p s K) :=
  inverseAt ν n * X (some i)

omit [CharP K p] in
theorem jet_quotientAt {ν : W p s K} (hν : μ * ν = 1) {n : ℕ} (hn : 0 < n)
    {f g : WP σ s K} (h : Jet z radius f g) :
    Jet (lift μ z) radius
      (waeval (fun i => expandW (quotientAt ν n i)) f)
      (waeval (fun i => expandW (quotientAt ν n i)) g) := by
  refine Jet.expandW (F := quotientAt ν n) ?_
  have he : (fun i => eval (lift μ z) (quotientAt ν n i)) = z := by
    funext i
    rw [quotientAt, map_mul, eval_X, lift, mul_left_comm, ← mul_assoc,
      inverseAt_center hν z hn, one_mul]
  rw [he]
  exact h

end Projective
end Consecutive.Decode
end
end
end FileCRTQuotient

-- Runs.CRTProbeParameters
section FileCRTProbeParameters
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
variable {b : ℝ} {ℓ : ℕ}
open Prices
variable {axis : Bool → σ} {S : Bool → Finset ℤ} {Γ g c ρ M E ζ : ℝ}

structure Parameters (Γ g c b ρ M E H ζ : ℝ) (T J : ℕ) : Prop where
  plan : Plan Γ g c b ρ
  price_le : Γ ≤ c
  main_pos : 0 < M
  err_nonneg : 0 ≤ E
  err_main : 5 * E ≤ M
  err_budget : c * E ≤ g*M/4
  observer : (3*c + 4)*M ≤ H
  gap_pos : 0 < ζ
  gap : ζ * H ≤ g*M
  large : 8 ≤ ρ*T
  order : J = ⌊ρ*T⌋₊

namespace Parameters

variable (h : Parameters Γ g c b ρ M E H ζ T J)
include h

theorem order_large : 8 ≤ J := h.order ▸ Nat.le_floor (by exact_mod_cast h.large)
theorem order_pos : 1 ≤ ρ*T := le_trans (by norm_num) h.large
theorem order_le : (J:ℝ) ≤ ρ*T := (h.plan.sizes h.order_pos h.order).2.2.2

theorem trunc_budget : 3 * (J:ℝ) * c ≤ g * T := by
  have hJ := mul_le_mul_of_nonneg_right h.order_le h.plan.cost_nn
  have hT := mul_le_mul_of_nonneg_right h.plan.amp (Nat.cast_nonneg (α := ℝ) T)
  linarith only [hJ, hT]

theorem tag_budget (hw : ∀ i, 0 ≤ w i) (hc : spanCost w axis S ≤ b) :
    2 * J * spanCost w axis S ≤ g*T := by
  have hx : 0 ≤ spanCost w axis S := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  have h1 := mul_le_mul_of_nonneg_right h.order_le hx
  have h2 := mul_le_mul_of_nonneg_left
    (hc.trans (le_add_of_nonneg_right zero_le_one)) (mul_nonneg h.plan.rho_pos.le
      (Nat.cast_nonneg (α := ℝ) T))
  have h3 := mul_le_mul_of_nonneg_right h.plan.sel (Nat.cast_nonneg (α := ℝ) T)
  linarith only [h1,h2,h3]

def prices : Prices T J where
  M := M
  H := H
  tilt := E
  Γ := Γ
  g := g
  D := c
  R := c+2
  ζ := ζ
  main_pos := h.main_pos
  tilt_nonneg := h.err_nonneg
  tilt_small := by linarith only [h.err_main, h.err_nonneg]
  tilt_budget := h.err_budget
  slack_pos := h.plan.gap
  slack_le := sub_nonneg.mp h.plan.low_nn
  price_le := h.price_le
  rows_pos := by linarith only [h.plan.cost_nn]
  observer := by linarith only [h.observer]
  truncation := h.trunc_budget
  gap_pos := h.gap_pos
  gap_le := h.gap

theorem budget_eq : h.prices.budget = Decode.budget Γ g c T := by
  funext i; cases i <;> rfl

variable [Finite σ] (hw : ∀ i, 0 < w i)

theorem input (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i * (M+E)))
    (hd : Deg w c f) (hn : ‖f‖ ≤ exp M)
    (hB : B ≠ 0) (hdiv : ∀ l, B ∣ eval (x l) f)
    (hb : (Γ - g)*M ≤ log (B:ℝ)) :
    Input h.prices (sets hw Γ g c T) w f x |B| := by
  refine ⟨?_,hx,hd,hn,abs_pos.mpr hB,?_,?_⟩
  · rw [h.budget_eq]
    exact rowset_budget hw _
  · intro l
    exact (abs_dvd _ _).mpr (hdiv l)
  · change (Γ - g)*M ≤ log |((|B|:ℤ):ℝ)|
    simpa only [Int.cast_abs, abs_abs, log_abs] using hb

theorem saving
    (hP : Input h.prices (sets hw Γ g c T) w f x B)
    (hc : spanCost w axis S ≤ b) (hj : 2*j ≤ J) :
    Saving (coupledGrid (sets hw Γ g c T) f T J j x (axis false) (axis true)
      (S false).card (S true).card) h.prices (divisor B T J j) :=
  hP.coordinate_saving (fun i => (hw i).le) h.order_large hj h.err_main
    (h.tag_budget (fun i => (hw i).le) hc)

theorem helper
    (hP : Input h.prices (sets hw Γ g c T) w f x B)
    (hc : spanCost w axis S ≤ b) (hj : 2*j ≤ J)
    {H' : ℝ} (hH : 0 ≤ H') (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i * H'))
    (hf : ‖f‖ ≤ exp H') (l : Λ)
    (k : Mon σ j × Label.Box ((S false).card*(j+1)) ((S true).card*(j+1)) ×
      Label.Box ((S false).card*(j+1)) ((S true).card*(j+1)) × Row (sets hw Γ g c T)) :
    let U := coupledGrid (sets hw Γ g c T) f T J j y (axis false) (axis true)
      (S false).card (S true).card
    |(↑(U false l k - U true l k) : ℝ)| ≤ exp ((g + (1+c) + (c + (c+2))) * T * H') :=
  hP.helper (fun i => (hw i).le) h.order_large hj
    (h.tag_budget (fun i => (hw i).le) hc) hH hy hf l k

end Parameters

end Consecutive.IntegerProbe
end
end
end FileCRTProbeParameters

-- Runs.CRTScale
section FileCRTScale
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym Five
variable (I : Bool → Finset ℤ) (a : Bool → ℤ)

def depleted (i : Bool) : W p s (WP Five s K) :=
  block ((I i).erase (a i)) (wx (coord i))

def pairProd : W p s (WP Five s K) :=
  depleted I a false * depleted I a true

def adjoint (i : Bool) : W p s (WP Five s K) :=
  inverseNumerator (pairProd I a) * depleted I a (!i)

def scaleFactor : WP Five s K :=
  W.base (pairProd (p := p) I a) ^ s

def mark (i : Bool) : W p s (WP Five s K) :=
  wx (coord i) + (a i : W p s (WP Five s K))

def defect (i : Bool) : W p s (WP Five s K) :=
  block (I i) (wx (coord i)) - wx common * wx (aux i)

def arg : CSym → W p s (WP Five s K)
  | divisor => wx common
  | quotient i => adjoint I a i * wx (aux i)
  | remainder i => adjoint I a i * defect I i

def centered (z : Five → W p s K) : Prop :=
  ∀ i, block (I i) (z (coord i)) = z common * z (aux i)

def sides (v : Five → ℝ) : ℝ :=
  (I false).card * v (coord false) + (I true).card * v (coord true)

def rest (v : Five → ℝ) : ℝ := v common + v (aux false) + v (aux true)

def price (s : ℕ) (v : Five → ℝ) : ℝ := ((s:ℝ) + 2) * sides I v + rest v

omit [NeZero s] in
theorem mark_depleted (ha : ∀ i, a i ∈ I i) (i : Bool) :
    depleted (p := p) (s := s) (K := K) I a i * mark a i =
      block (I i) (wx (coord i)) :=
  prod_erase_mul (I i) (fun j => wx (p := p) (s := s) (R := K) (coord i) +
    (j : W p s (WP Five s K))) (ha i)

theorem adjoint_depleted [CharP K p] (i : Bool) :
    adjoint (p := p) (s := s) (K := K) I a i * depleted I a i =
      W.teich (scaleFactor (p := p) I a) := by
  have he : depleted I a (!i) * depleted I a i =
      pairProd (p := p) (s := s) (K := K) I a := by
    cases i
    · exact mul_comm _ _
    · rfl
  rw [adjoint, mul_assoc, he, inverse_mul, scaleFactor]

theorem arg_identity [CharP K p] (ha : ∀ i, a i ∈ I i) (i : Bool) :
    arg (p := p) (s := s) (K := K) I a divisor * arg I a (quotient i) +
      arg I a (remainder i) = W.teich (scaleFactor (p := p) I a) * mark a i := by
  change wx common * (adjoint I a i * wx (aux i)) + adjoint I a i *
    (block (I i) (wx (coord i)) - wx common * wx (aux i)) = _
  rw [mul_left_comm (wx common), ← mul_add, add_sub_cancel, ← mark_depleted I a ha,
    ← mul_assoc, adjoint_depleted]

theorem arg_vanishing {z : Five → W p s K} (hz : centered I z) (i : Bool) :
    WLow (wt p) 1 (W.map (shift z) (arg (p := p) (s := s) (K := K) I a (remainder i))) := by
  rw [arg, map_mul]
  rw [← zero_add (1 : ℝ)]
  exact (WLow.any (wt_nonneg p)).mul (block_center (I i) i z (hz i))

variable {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i)

include hv
theorem sides_nn : 0 ≤ sides I v := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv _)) (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem rest_nn : 0 ≤ rest v := add_nonneg (add_nonneg (hv _) (hv _)) (hv _)

omit [NeZero s] in
theorem price_nn : 0 ≤ price I s v := add_nonneg (mul_nonneg (by positivity) (sides_nn I hv)) (rest_nn hv)

theorem side_le (i : Bool) : (I i).card * v (coord i) ≤ sides I v := by
  unfold sides
  cases i
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hv _))
  · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem rest_le (i : Bool) : v common + v (aux i) ≤ rest v := by
  unfold rest
  cases i
  · exact le_add_of_nonneg_right (hv _)
  · exact add_le_add_left (le_add_of_nonneg_right (hv _)) _

omit [NeZero s] in
theorem depleted_degree (i : Bool) :
    WDeg (scaledWt p v) ((I i).card * v (coord i))
      (depleted (p := p) (s := s) (K := K) I a i) :=
  (block_degree WDeg.wx_scaled (hv _) _).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_erase_le ..)) (hv _))

omit [NeZero s] in
theorem pairProd_degree :
    WDeg (scaledWt p v) (sides I v) (pairProd (p := p) (s := s) (K := K) I a) :=
  (depleted_degree I a hv false).mul (depleted_degree I a hv true)

theorem scaleFactor_degree :
    Deg (scaledWt p v) (price I s v) (scaleFactor (p := p) (s := s) (K := K) I a) := by
  refine (((pairProd_degree I a hv).slot_zero).pow s).mono ?_
  unfold price
  linarith only [sides_nn I hv, rest_nn hv]

theorem adjoint_degree (i : Bool) :
    WDeg (scaledWt p v) (((s:ℝ)+1)*sides I v)
      (adjoint (p := p) (s := s) (K := K) I a i) := by
  refine ((inverse_degree (pairProd_degree I a hv) (sides_nn I hv)).mul
    (depleted_degree I a hv (!i))).mono ?_
  rw [add_mul, one_mul]
  exact add_le_add_right (side_le I hv _) _

omit [NeZero s] in
theorem defect_degree (i : Bool) :
    WDeg (scaledWt p v) (sides I v + rest v)
      (defect (p := p) (s := s) (K := K) I i) := by
  refine WDeg.sub ((block_degree WDeg.wx_scaled (hv _) _).mono ?_)
    ((WDeg.wx_scaled.mul WDeg.wx_scaled).mono ?_)
  · exact (side_le I hv i).trans (le_add_of_nonneg_right (rest_nn hv))
  · exact (rest_le hv i).trans (le_add_of_nonneg_left (sides_nn I hv))

theorem arg_degree (i : CSym) :
    WDeg (scaledWt p v) (price I s v) (arg (p := p) (s := s) (K := K) I a i) := by
  unfold price
  cases i with
  | divisor =>
    refine WDeg.wx_scaled.mono ?_
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sides_nn I hv)) ?_
    exact (le_add_of_nonneg_right (hv (aux false))).trans (rest_le hv false)
  | quotient j =>
    refine ((adjoint_degree I a hv j).mul WDeg.wx_scaled).mono ?_
    linarith only [sides_nn I hv, rest_le hv j, hv common]
  | remainder j =>
    refine ((adjoint_degree I a hv j).mul (defect_degree I hv j)).mono ?_
    exact le_of_eq (by ring)

omit hv

variable [CharP K p]

omit [NeZero s] in
theorem depleted_energy (i : Bool) :
    WEnergy (energy p) (depleted (p := p) (s := s) (K := K) I a i) :=
  block_energy WEnergy.wx _

omit [NeZero s] in
theorem pairProd_energy :
    WEnergy (energy p) (pairProd (p := p) (s := s) (K := K) I a) :=
  (depleted_energy I a false).mul (depleted_energy I a true)

theorem scaleFactor_energy :
    Deg (energy p) 0 (scaleFactor (p := p) (s := s) (K := K) I a) := by
  rw [scaleFactor, W.base_apply]
  simpa only [mul_zero] using
    (energy_base (pairProd_energy (p := p) (s := s) (K := K) I a)).pow s

theorem adjoint_energy (i : Bool) :
    WEnergy (energy p) (adjoint (p := p) (s := s) (K := K) I a i) :=
  (inverse_energy (pairProd_energy I a)).mul (depleted_energy I a (!i))

theorem arg_energy (i : CSym) :
    WEnergy (energy p) (arg (p := p) (s := s) (K := K) I a i) := by
  cases i with
  | divisor => exact WEnergy.wx
  | quotient j => exact (adjoint_energy I a j).mul WEnergy.wx
  | remainder j =>
    exact (adjoint_energy I a j).mul
      ((block_energy WEnergy.wx _).sub (WEnergy.wx.mul WEnergy.wx))

def setup (ha : ∀ i, a i ∈ I i) : Setup p s K where
  u := mark a
  scale := scaleFactor (p := p) I a
  r := arg I a
  center := centered I
  budget := price I s
  budget_nonneg _ hv := price_nn I hv
  scale_degree _ hv := scaleFactor_degree I a hv
  scale_energy := scaleFactor_energy I a
  u_degree _ hv i := shifted_degree WDeg.wx_scaled (hv (coord i)) (a i)
  u_energy i := shifted_energy WEnergy.wx (a i)
  r_degree _ hv := arg_degree I a hv
  r_energy := arg_energy I a
  r_divisor := rfl
  identity := arg_identity I a ha
  vanishing _ hz := arg_vanishing I a hz

end Consecutive.WittGrid.CRT
end
end
end FileCRTScale
