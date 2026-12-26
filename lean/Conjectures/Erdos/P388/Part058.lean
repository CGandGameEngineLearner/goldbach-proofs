import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Bounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Expand
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.JetBasic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Translate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.TranslateBounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsCoeffL
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsSupport
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
import Conjectures.Erdos.P388.Part002
import Conjectures.Erdos.P388.Part003
import Conjectures.Erdos.P388.Part044
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.DeriveFintype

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

-- Runs.WittBoxes
section FileWittBoxes
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {m p u v : ℕ}

def row (p : ℕ) (i : Bool) {s : ℕ} : Bool × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)

theorem row_weight (e : Exps Bool (m+1)) (i : Bool) :
    weight (row p i) e = e (i,0) + rowWt p i (above e) := by
  simp [row, scaledWt_above, ite_mul]

theorem energy_bound (e : Exps Bool (m+1)) :
    weight (energy p) e ≤ m * (rowWt p false (above e) + rowWt p true (above e)) := by
  have aux :
      weight (energy p) e ≤ weight (fun a => (m : ℝ) * (if a.2 = (0 : Fin (m+1))
        then 0 else wt p a)) e := by
    apply weight_mono
    rintro ⟨i,j⟩
    change j.val * wt p (i,j) ≤ m * (if j = 0 then 0 else wt p (i,j))
    split
    · subst j
      simp
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))
        (wt_nonneg _ _)
  refine aux.trans_eq ?_
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, rowWt, above, wt, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private def pairSlots (x : Exps Bool m × Fin u × Fin v) : Exps Bool (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (if a.1 then x.2.2.val else x.2.1.val) (fun j => x.1 (a.1,j)) a.2

private lemma pairSlots_inj :
    Function.Injective (pairSlots (u := u) (v := v) (m := m)) := by
  intro x y h
  have hpos (z : Exps Bool m × Fin u × Fin v) : above (pairSlots z) = z.1 := by
    ext ⟨i,j⟩
    simp [pairSlots, above]
  refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · rw [← hpos x, ← hpos y, h]
  · simpa [pairSlots] using DFunLike.congr_fun h (false,0)
  · simpa [pairSlots] using DFunLike.congr_fun h (true,0)

theorem rectangle (s : Finset (Exps Bool m)) (u v : ℕ) :
    ∃ t : Finset (Exps Bool (m+1)), t.card = s.card * (u * v) ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ e (false,0) < u ∧ e (true,0) < v := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (pairSlots (u:=u) (v:=v)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ pairSlots_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpos : above (pairSlots x) = x.1 := by
      ext ⟨i,j⟩
      simp [pairSlots, above]
    rw [hpos]
    exact ⟨(Finset.mem_product.mp hx).1, by simp [pairSlots], by simp [pairSlots]⟩
  · rintro ⟨he, hx, hy⟩
    refine ⟨(above e, ⟨_, hx⟩, ⟨_, hy⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases
    · cases i <;> simp [pairSlots]
    · simp [pairSlots, above]

end Consecutive.WittGrid
end
end
end FileWittBoxes

-- Runs.WittCut
section FileWittCut
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m B : ℕ} {K : Type} [Field K]

def small (B : ℕ) (e : Exps Bool (m+1)) : Prop :=
  e (false,0) + e (true,0) < 200 * B

def regular (p B : ℕ) (e : Exps Bool (m+1)) : Prop :=
  ∀ i : Bool, |rowWt p i (above e) - 100 * B| ≤ B

variable [Fact p.Prime] {f : WP Bool (m+1) K}

theorem shift_en [CharP K p] {d : ℝ} (hf : Deg (en p) d f) (z : Bool → W p (m+1) K) :
    Deg (en p) d (shift z f) := by
  refine F_waeval hf fun i => F.add ?_ (F_wx i)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))

def shared (p : ℕ) [Fact p.Prime] :
    WP Bool (m+1) K →ₐ[K] WP Bool (m+1) K :=
  share p false (fun _ => 1)

theorem shared_high (hf : OnSupp (fun e => ¬small B e) f) :
    Low (baseWt false) (200*B) (shared p f) := by
  let base : Bool × Fin (m+1) → ℝ := fun a => if a.2 = 0 then 1 else 0
  have h : Low base (200*B) f := by
    intro e he
    have h' : 200 * B ≤ e (false,0) + e (true,0) := le_of_not_gt (hf e he)
    simp [base, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type]
    rw [add_comm]
    exact_mod_cast h'
  unfold shared share
  refine h.waeval fun i j => ?_
  by_cases hj : j = 0
  · subst j
    rw [show base (i,0) = 1 by simp [base], ← W.base_apply]
    rw [map_mul, pow_one, base_wx]
    apply Low.mul_right
    · exact Low.X (by simp [baseWt])
    · intro a
      unfold baseWt
      split <;> simp
  · rw [show base (i,j) = 0 by simp [base,hj]]
    exact Low.any (fun a => by unfold baseWt; split <;> simp)

theorem shared_y {d : ℝ} (hf : Deg (row p true) d f) :
    Deg (row p true) d (shared p f) := by
  let v : Bool → ℝ := fun i => if i = true then 1 else 0
  unfold shared share
  unfold row at *
  refine hf.waeval_scaled fun i => ?_
  change WDeg (scaledWt p v) (v i)
    (wx (p:=p) (s:=m+1) (R:=K) false ^ 1 * (if i = false then 1 else wx i))
  rw [pow_one, ← zero_add (v i)]
  apply WDeg.mul
  · exact WDeg.wx_scaled (v := v) (i:=false)
  · cases i
    · exact WDeg.one
    · exact WDeg.wx_scaled (v := v) (i:=true)

omit [Fact p.Prime] in

theorem small_y (hf : OnSupp (small B) f) (hr : OnSupp (regular p B) f) :
    Deg (row p true) (301*B) f := by
  intro e he
  rw [row_weight]
  have hh : (e (false,0) : ℝ) + e (true,0) < 200 * (B:ℝ) := by
    exact_mod_cast (hf _ he : e (false,0) + e (true,0) < 200 * B)
  linarith only [hh, (abs_le.mp (hr e he true)).2, Nat.cast_nonneg (α:=ℝ) (e (false,0))]

theorem shared_row (hr : OnSupp (regular p B) f) :
    Low (row p false) (198*B) (shared p f) := by
  refine low_share false ?_
  intro e he
  rw [scaledWt_above]
  simp
  linarith only [(abs_le.mp (hr e he true)).1, (abs_le.mp (hr e he false)).1,
    Nat.cast_nonneg (α:=ℝ) (e (false,0)), Nat.cast_nonneg (α:=ℝ) (e (true,0))]

def test (p B : ℕ) [Fact p.Prime] (z : Bool → W p (m+1) K) :
    Bool → WP Bool (m+1) K →ₗ[K] WP Bool (m+1) K
  | false => (shift z).toLinearMap
  | true => (shared p).toLinearMap.comp ((keep (small B)).comp (shift z).toLinearMap)

theorem low_of_tests [CharP K p] (hB : 0 < B)
    {cut : ℝ} {V : Finset (Exps Bool (m+1))}
    (hV : ∀ e : Exps Bool (m+1), weight (en p) e ≤ cut →
      e (false,0) < 400*B → e (true,0) < 400*B → e ∈ V ∨ regular p B e)
    (z : Bool → W p (m+1) K) (hf : Deg (en p) cut f)
    (hkill : ∀ i : Bool, ∀ e ∈ V, (test p B z i f).coeff e = 0) :
    Low (baseWt false) (97*B) (shared p (shift z f)) := by
  let F := shift z f
  let L := keep (small B) F
  have hFen : Deg (en p) cut F := shift_en hf z
  have hLen : Deg (en p) cut L := OnSupp.keep hFen _
  have hsmall : OnSupp (small B) L := onSupp_keep _ _
  have hreg : OnSupp (regular p B) L := by
    intro e he
    have hc := hsmall _ he
    unfold small at hc
    apply (hV e (hLen _ he) (by omega) (by omega)).resolve_left
    exact fun h => mem_support_iff.mp (mem_support_keep.mp he).1 (hkill false e h)
  have hLo : Low (baseWt false) (97*B) (shared p L) := by
    have hy := shared_y (small_y hsmall hreg)
    have hrow := shared_row hreg
    have hen : Deg (en p) cut (shared p L) := en_share false _ hLen
    intro e he
    have hx : 198 * (B:ℝ) ≤ weight (row p false) e := hrow e he
    rw [row_weight] at hx
    have hw : (e (true,0) : ℝ) < 400 * B := by
      have h0 := nsmul_le_weight
        (scaledWt_nonneg (σ:=Bool) (s:=m+1) p
          (v:=fun j => if j = true then 1 else 0) (fun _ => by split <;> simp)) e (true,0)
      simp only [scaledWt, ↓reduceIte, wt, Fin.val_zero, pow_zero,
        nsmul_eq_mul, mul_one] at h0
      have hpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      exact h0.trans_lt ((hy _ he).trans_lt (by linarith))
    simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
    by_contra! h
    have hd : (e (false,0) : ℝ) < 400 * B := by linarith
    have hr := (hV e (hen _ he) (by exact_mod_cast hd) (by exact_mod_cast hw)).resolve_left
      (fun h' => mem_support_iff.mp he (hkill true e h'))
    linarith only [hx, h, (abs_le.mp (hr false)).2]
  have hHi := shared_high (p:=p) (onSupp_sub_keep (small B) F)
  have hsum := (hHi.mono (show (97:ℝ)*B ≤ 200*B by gcongr; norm_num)).add hLo
  simpa only [L, F, map_sub, sub_add_cancel] using hsum

end Consecutive.WittGrid
end
end
end FileWittCut

-- Runs.WittCount
section FileWittCount
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {ι K : Type} [Fintype ι] [Field K] {m p Q B u v : ℕ}

private theorem dimension {e d n : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hB : 0 < B)
    (he : Q * e < d) (hn : n * (2 * 400^2) ≤ Q * (u*v)) :
    n * (2 * (e * ((400 * B) * (400 * B)))) < d * ((u * B) * (v * B)) := by
  calc
    _ = (n * (2 * 400^2)) * e * (B * B) := by ring
    _ ≤ (Q * (u*v)) * e * (B*B) := by gcongr
    _ = (Q * e) * ((u * B) * (v * B)) := by ring
    _ < d * ((u * B) * (v * B)) := Nat.mul_lt_mul_of_pos_right he (by positivity)

private theorem energy_of_good (e : Exps Bool (m+1)) (h : regular p B e) :
    weight (energy p) e ≤ 202 * m * B := by
  calc
    _ ≤ _ := energy_bound _
    _ ≤ m * (202 * (B:ℝ)) := by
      gcongr
      linarith only [(abs_le.mp (h false)).2, (abs_le.mp (h true)).2]
    _ = _ := by ring

private theorem row_of_good (e : Exps Bool (m+1)) (h : regular p B e) (i : Bool)
    {t : ℕ} (ht : e (i,0) < t * B) :
    weight (row p i) e ≤ (t + 101) * B := by
  rw [row_weight]
  have ht' : (e (i,0) : ℝ) < t * (B:ℝ) := by exact_mod_cast ht
  linarith only [ht', (abs_le.mp (h i)).2]

variable [Fact p.Prime] [CharP K p]

theorem simultaneous
    (hm : m = slots 2 100 Q)
    (hu : 0 < u) (hv : 0 < v) (hB : 0 < B)
    (hM : m ^ 3 * p ^ m ≤ B)
    (hcard : Fintype.card ι * (2 * 400^2) ≤ Q * (u*v))
    (z : ι → Bool → W p (m+1) K) :
    ∃ f : WP Bool (m+1) K, f ≠ 0 ∧
      Deg (row p false) ((u + 101) * B) f ∧
      Deg (row p true) ((v + 101) * B) f ∧
      Deg (energy p) (202 * m * B) f ∧
      ∀ i, Low (baseWt false) (97*B) (shared p (shift (z i) f)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨cut, ok, bad, hsize, hE, hrow⟩ :=
    grid (α:=Bool) (Q:=Q) hp (by decide : 0 < 100) hm hM
  obtain ⟨U, hU, hinput⟩ := rectangle ok (u*B) (v*B)
  obtain ⟨V, hV, houtput⟩ := rectangle bad (400*B) (400*B)
  have hdim : Fintype.card (ι × Bool × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hU, hV]
    exact dimension hu hv hB hsize hcard
  let ℓ : ι × Bool × V → WP Bool (m+1) K →ₗ[K] K :=
    fun (i,j,e) => (lcoeff K e.val).comp (test p B (z i) j)
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hdim ℓ
  have hg : OnSupp (regular p B) f := by
    intro e he
    simpa only [regular,Nat.cast_ofNat] using hrow _ ((hinput _).mp (hsupp he)).1
  have hen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hE]
    exact Or.inl ((hinput _).mp (hsupp he)).1
  have hbox : ∀ e : Exps Bool (m+1), weight (en p) e ≤ cut →
      e (false,0) < 400*B → e (true,0) < 400*B → e ∈ V ∨ regular p B e := by
    intro e he hx hy
    rw [en_above, hE] at he
    rcases he with h|h
    · right
      simpa only [regular,Nat.cast_ofNat] using hrow _ h
    · left
      exact (houtput _).mpr ⟨h,hx,hy⟩
  refine ⟨f,hf,?_,?_,?_,fun i => low_of_tests hB hbox (z i) hen ?_⟩
  · exact fun e he => row_of_good e (hg _ he) false ((hinput e).mp (hsupp he)).2.1
  · exact fun e he => row_of_good e (hg _ he) true ((hinput e).mp (hsupp he)).2.2
  · exact fun e he => energy_of_good e (hg _ he)
  · exact fun j e he => hkill (i,j,⟨e,he⟩)

end Consecutive.WittGrid
end
end
end FileWittCount

-- Runs.WittLocal
section FileWittLocal
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open OAI.NumberTheory.ABC.Vanishing

variable {p s B : ℕ} [Fact p.Prime] [NeZero s]
  {K σ : Type} [Field K] [CharP K p] {w : σ → ℝ}
  {f : WP Bool s K} {d : ℝ}

omit [NeZero s] [CharP K p] in
theorem inv_as_extract (α : Bool × Fin s →₀ ℕ) (f : WP Bool s K) :
    invDeriv p α f = extract 1 (wx (p:=p)) α f := by
  simp [extract, invDeriv, coadd]

theorem derivative_order (hf : Low (baseWt false) d (share p false (fun _ => 1) f))
    (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ K)} {Y Δ : Bool → W p s (MvPolynomial σ K)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w (s + 2) (Δ j))
    (α : Bool × Fin s →₀ ℕ) :
    Low w (d - (s + 2) * weight (wt p) α)
      (waeval (fun j => G * Y j + Δ j) (invDeriv p α f)) := by
  let v : Bool × Fin s → ℝ := ((s:ℝ) + 2) • wt p
  have nn : ∀ a, 0 ≤ Sum.elim v w a := by
    rintro (i|i)
    · exact mul_nonneg (by positivity : 0 ≤ (s:ℝ) + 2) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p:=p) (s:=s) (rename (R:=K) (Sum.inl (α:=Bool × Fin s) (β:=σ)))
  let N := W.map (p:=p) (s:=s) (rename (R:=K) (Sum.inr (α:=Bool × Fin s) (β:=σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) := hG.rename fun _ => le_rfl
  have hpert (j : Bool) :
      WLow (Sum.elim v w) (↑(s + 2 : ℕ)) (N (Δ j) + L (wx j)) := by
    push_cast
    exact WLow.add (fun l => (hΔ j l).rename fun _ => le_rfl)
      (fun l => by rw [W.slot_map, slot_wx, rename_X]; exact Low.X le_rfl)
  have hstep := stability (k:=s+2) (r:=fun _ : Bool => 1) (i:=false)
    (show ¬ p ∣ (1 : ℕ) from (Fact.out : p.Prime).not_dvd_one)
    hf (fun _ => by omega) nn (Y:=fun i => N (Y i)) hNG hpert
  rw [inv_as_extract, waeval_extract_poly]
  simp only [map_one, one_mul, map_add, map_mul, add_assoc]
  simp only [pow_one] at hstep
  have hh := hstep.coeffL α
  unfold v at hh
  rw [weight_smul] at hh
  exact hh

def Local (p : ℕ) [Fact p.Prime] (b : ℕ) (z : Bool → W p s K) (f : WP Bool s K) : Prop :=
  ∀ α : Bool × Fin s →₀ ℕ, weight (wt p) α ≤ 4 * s * (p:ℝ)^(s-1) →
    ∀ {σ : Type} {w : σ → ℝ}, (∀ a, 0 ≤ w a) →
    ∀ {G : W p s (MvPolynomial σ K)} {Y Δ : Bool → W p s (MvPolynomial σ K)},
    Low w 1 (W.base G) → (∀ j, WLow w (s + 2) (Δ j)) →
    Low w ((b + (s + 2) + 1) * (p:ℝ)^(s-1))
      (waeval (fun j => G * Y j + Δ j) (shift z (invDeriv p α f)))

theorem local_of_order {b : ℕ} {z : Bool → W p s K}
    (hf : Low (baseWt false) d (share p false (fun _ => 1) (shift z f)))
    (hd : (b + (s + 2) * (4 * s + 1) + 1) * (p:ℝ)^(s-1) ≤ d) :
    Local p b z f := by
  intro α hα σ w hw G Y Δ hG hΔ
  rw [shift_invDeriv]
  refine (derivative_order hf hw (Y:=Y) hG hΔ α).mono ?_
  linarith only [hd, mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ (s:ℝ) + 2)]

end Consecutive.WittGrid
end
end
end FileWittLocal

-- Runs.WittGrid
section FileWittGrid
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m b C : ℕ} {ι K : Type} [Field K] [Fact p.Prime]

structure Witness (b C : ℕ) (dx dy : ℝ) (z : ι → Bool → W p (m+1) K)
    (f : WP Bool (m+1) K) : Prop where
  ne : f ≠ 0
  degX : Deg (row p false) (dx * (p:ℝ)^m) f
  degY : Deg (row p true) (dy * (p:ℝ)^m) f
  en : Deg (energy p) (C * (p:ℝ)^m) f
  localOrder : ∀ i, Local p b (z i) f

theorem Witness.weaken {dx dy dx' dy' : ℝ} {z : ι → Bool → W p (m+1) K}
    {f : WP Bool (m+1) K} (hf : Witness b C dx dy z f)
    (hx : dx ≤ dx') (hy : dy ≤ dy') :
    Witness b C dx' dy' z f :=
  ⟨hf.ne, hf.degX.mono (mul_le_mul_of_nonneg_right hx (by positivity)),
    hf.degY.mono (mul_le_mul_of_nonneg_right hy (by positivity)), hf.en, hf.localOrder⟩

theorem scales_large (Q : ℕ) :
    ∃ m n C : ℕ, 10^6 ≤ m ∧ 0 < n ∧ 0 < C ∧
      (m+1+2) * (4*(m+1)+1) < n ∧
      ∀ {u v b : ℕ}, 0 < u → 0 < v → b ≤ 90*n →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι * (2 * 400^2) ≤ Q * (u*v) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C ((u+101)*n) ((v+101)*n) z f := by
  obtain ⟨m, hm⟩ : ∃ m, m = slots 2 100 Q := ⟨_, rfl⟩
  have hmpos : 0 < m := (show 0 < 10^6 by norm_num).trans_le (hm ▸ slots_ge _ _ _)
  obtain ⟨n, hn⟩ : ∃ n, n = m^3 + (m+1+2) * (4*(m+1)+1) + 1 := ⟨_,rfl⟩
  have hnpos : 0 < n := by omega
  have hnloss : (m+1+2) * (4*(m+1)+1) < n := by omega
  refine ⟨m,n,202*m*n,(hm ▸ slots_ge _ _ _),hnpos,Nat.mul_pos (Nat.mul_pos (by decide) hmpos) hnpos,hnloss,?_⟩
  intro u v b hu hv hb ι _ hcard p _ K _ _ z
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨f,hf,hx,hy,he,hg⟩ := simultaneous hm hu hv
    (Nat.mul_pos hnpos (pow_pos hp m)) (Nat.mul_le_mul_right _ (by omega)) hcard z
  refine ⟨f,hf,?_,?_,?_,fun i => local_of_order (hg i) ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hx
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hy
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using he
  · have hbound : b + (m+1+2)*(4*(m+1)+1) + 1 ≤ 97*n := by omega
    have hR : (b : ℝ) + (↑(m+1 : ℕ)+2)*(4*↑(m+1 : ℕ)+1)+1 ≤ 97*n := by
      exact_mod_cast hbound
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (pow_nonneg (Nat.cast_nonneg _) _)

theorem fixed_grid_large (l : ℕ) :
    ∃ m A b C : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 21*k*l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (0.03*k*A) (1.20*A) z f := by
  obtain ⟨m,n,C,hm,hn,hC,hloss,h⟩ := scales_large (21*l*(2*400^2))
  refine ⟨m,100*n,90*n,C,hm,by omega,by ring,hC,by omega,?_⟩
  intro k hk ι _ hcard p _ K _ _ z
  have hd : Fintype.card ι * (2 * 400^2) ≤ 21*l*(2*400^2) * (k*10) := by
    calc
      _ ≤ (21*k*l) * (2 * 400^2) := Nat.mul_le_mul_right _ hcard
      _ = 21*l*(2*400^2) * (k*1) := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨f,hf⟩ := h (by omega : 0 < k) (by decide : 0 < 10) le_rfl hd z
  refine ⟨f,hf.weaken ?_ ?_⟩
  · have hk' : (51 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  · push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]

private theorem coarse_side {δ : ℝ} {q k : ℕ} (hq : 0 < q)
    (hδq : 1 ≤ δ * q) (hk : 102*q ≤ k) :
    (↑(k/q+1 : ℕ) + 101 : ℝ) ≤ 100 * δ * k := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : (↑(k/q : ℕ) : ℝ) * q ≤ k := by exact_mod_cast Nat.div_mul_le_self k q
  have hk' : (102 : ℝ) * q ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ hq'
  push_cast
  linarith only [hd, hk', Nat.cast_nonneg (α:=ℝ) k,
    mul_le_mul_of_nonneg_right hδq (Nat.cast_nonneg (α:=ℝ) k)]

theorem growing_grid_large (C₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C k₀ : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ (C₀*k)*(C₀*l) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (δ*k*A) (δ*l*A) z f := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/δ)
  have hq0 : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 < (1:ℝ)/δ).trans hq)
  have hδq : 1 ≤ δ * q := (div_lt_iff₀ hδ).mp hq |>.le.trans_eq (mul_comm ..)
  obtain ⟨m,n,C,hm,hn,hC,hloss,h⟩ := scales_large (C₀^2 * q^2 * (2*400^2))
  refine ⟨m,100*n,50*n,C,102*q,hm,by omega,by ring,hC,by omega,?_⟩
  intro k l hk hl ι _ hcard p _ K _ _ z
  have hd : Fintype.card ι * (2 * 400^2) ≤
      C₀^2 * q^2 * (2*400^2) * ((k/q+1)*(l/q+1)) := by
    calc
      _ ≤ ((C₀*k)*(C₀*l)) * (2 * 400^2) := Nat.mul_le_mul_right _ hcard
      _ ≤ ((C₀*((k/q+1)*q))*(C₀*((l/q+1)*q))) * (2 * 400^2) := by
        gcongr <;> rw [add_mul,one_mul] <;> exact (Nat.lt_div_mul_add hq0).le
      _ = _ := by ring
  obtain ⟨f,hf⟩ := h (Nat.succ_pos _) (Nat.succ_pos _) (by omega : 50*n ≤ 90*n) hd z
  refine ⟨f,hf.weaken ?_ ?_⟩
  · apply (mul_le_mul_of_nonneg_right (coarse_side hq0 hδq hk) (Nat.cast_nonneg n)).trans_eq
    push_cast
    ring
  · apply (mul_le_mul_of_nonneg_right (coarse_side hq0 hδq hl) (Nat.cast_nonneg n)).trans_eq
    push_cast
    ring

theorem scales (Q : ℕ) :
    ∃ m n C : ℕ, 0 < m ∧ 0 < n ∧ 0 < C ∧
      (m+1+2) * (4*(m+1)+1) < n ∧
      ∀ {u v b : ℕ}, 0 < u → 0 < v → b ≤ 90*n →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι * (2 * 400^2) ≤ Q * (u*v) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C ((u+101)*n) ((v+101)*n) z f := by
  obtain ⟨m,n,C,hm,h⟩ := scales_large Q
  exact ⟨m,n,C,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem fixed_grid (l : ℕ) :
    ∃ m A b C : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 21*k*l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (0.03*k*A) (1.20*A) z f := by
  obtain ⟨m,A,b,C,hm,h⟩ := fixed_grid_large l
  exact ⟨m,A,b,C,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem growing_grid (C₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C k₀ : ℕ, 0 < m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ (C₀*k)*(C₀*l) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (δ*k*A) (δ*l*A) z f := by
  obtain ⟨m,A,b,C,k₀,hm,h⟩ := growing_grid_large C₀ hδ
  exact ⟨m,A,b,C,k₀,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

end Consecutive.WittGrid
end
end
end FileWittGrid

-- Runs.WittContact
section FileWittContact
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

inductive Five
  | coord (i : Bool)
  | common
  | aux (i : Bool)
  deriving DecidableEq, Fintype

def block {R : Type} [CommRing R] (I : Finset ℤ) (x : R) : R :=
  ∏ i ∈ I, (x + i)

def point (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (i j : ℤ) (t : Bool) : W p s K :=
  if t then -(j : W p s K) else -(i : W p s K)

open Five
variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]

structure Contact (b C : ℕ) (dx dy : ℝ) (I J : Finset ℤ) (f : WP Bool (m+1) K)
    (a : Bool × Fin (m+1) →₀ ℕ) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v : Five → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      (((dx + C*I.card) * v (coord false) + (dy + C*J.card) * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Five → W p (m+1) K,
    block I (z (coord false)) = z common * z (aux false) →
    block J (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) (invDeriv p a f))
      (X (common,0)^(b*p^m) * L)

end Consecutive.WittGrid
end
end
end FileWittContact

-- Runs.WittTranslate
section FileWittTranslate
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five
variable {p m s b C₀ : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem block_translate {R : Type} [CommRing R] (x : R) {I H : Finset ℤ} {i : ℤ}
    (hc : H ⊆ I.image (i + ·)) :
    block I (x + i) = block H x * block ((I.image (i + ·)) \ H) x := by
  unfold block
  rw [mul_comm, Finset.prod_sdiff hc, Finset.prod_image]
  · simp [add_assoc]
  · exact fun _ _ _ _ h => add_left_cancel h

theorem eval_block {R σ : Type} [CommRing R] (z : σ → R)
    (I : Finset ℤ) (x : MvPolynomial σ R) :
    eval z (block I x) = block I (eval z x) := by
  simp [block]

theorem deg_block {R σ : Type} [CommRing R] (I : Finset ℤ)
    (v : σ → ℝ) (i : σ) (hi : 0 ≤ v i) :
    Deg v (I.card * v i) (block I (X i : MvPolynomial σ R)) := by
  have h (a : ℤ) : Deg v (v i) (X i + (a : MvPolynomial σ R)) := by
    have ha : (a : MvPolynomial σ R) = C (a : R) := (map_intCast _ _).symm
    rw [ha]
    exact (Deg.X le_rfl).add (Deg.C hi)
  simpa only [block, Finset.sum_const, nsmul_eq_mul] using
    (Deg.prod (s:=I) (d:=fun _ => v i) (fun a _ => h a))

def adjust {R : Type} [CommRing R] (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    Five → MvPolynomial Five R
  | coord i => C (r i : R) + X (coord i)
  | common => X common
  | aux i => X (aux i) * block (E i) (X (coord i))

def adjustedWeight (v : Five → ℝ) (E : Bool → Finset ℤ) : Five → ℝ
  | coord i => v (coord i)
  | common => v common
  | aux i => v (aux i) + (E i).card * v (coord i)

theorem adjusted_nonneg {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) (E : Bool → Finset ℤ) :
    ∀ i, 0 ≤ adjustedWeight v E i := by
  rintro (_|_|i)
  · exact hv _
  · exact hv _
  · exact add_nonneg (hv _) (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem adjust_deg {R : Type} [CommRing R] {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i)
    (r : Bool → ℤ) (E : Bool → Finset ℤ) (i : Five) :
    Deg v (adjustedWeight v E i) (adjust (R:=R) r E i) := by
  cases i with
  | coord j => exact (Deg.C (hv _)).add (Deg.X le_rfl)
  | common => exact Deg.X le_rfl
  | aux j => exact (Deg.X le_rfl).mul (deg_block _ _ _ (hv _))

def pullAdjust (p : ℕ) [Fact p.Prime] (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    WP Five s K →ₐ[K] WP Five s K :=
  waeval (fun j => expandW (adjust (R:=W p s K) r E j))

theorem pullAdjust_coord (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (g : WP Bool s K) :
    pullAdjust (K:=K) p r E (waeval (p:=p) (fun j => wx (coord j)) g) =
      waeval (p:=p) (fun j => wx (coord j))
        (shift (fun j => (r j : W p s K)) g) := by
  rw [pullAdjust, algHom_waeval, waeval_shift]
  exact waeval_congr (fun j => by simp [adjust]) g

theorem pullAdjust_common (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    pullAdjust p r E (X (common,0) : WP Five (m+1) K) = X (common,0) := by
  simp [pullAdjust, adjust]

theorem adjust_center {R : Type} [CommRing R] (z : Five → R)
    (r : Bool → ℤ) (E : Bool → Finset ℤ) (j : Bool) {I H : Finset ℤ}
    (hc : H ⊆ I.image (r j + ·)) (he : E j = I.image (r j + ·) \ H)
    (hz : block H (z (coord j)) = z common * z (aux j)) :
    block I (eval z (adjust r E (coord j))) =
      eval z (adjust r E common) * eval z (adjust r E (aux j)) := by
  simp only [adjust, map_add, eval_C, eval_X, map_mul, eval_block]
  rw [add_comm, block_translate _ hc, hz, he, mul_assoc]

end Consecutive.WittGrid
end
end
end FileWittTranslate

-- Runs.WittCentered
section FileWittCentered
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five
variable {p m s b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {I J H T : Finset ℤ} {f : WP Bool (m+1) K}
  {a : Bool × Fin (m+1) →₀ ℕ} {L : WP Five (m+1) K}

def atShift (p : ℕ) [Fact p.Prime] (r : Bool → ℤ) (g : WP Bool s K) : WP Bool s K :=
  shift (fun j => (r j : W p s K)) g

structure Centered (b C : ℕ) (lx ly : ℝ) (H T : Finset ℤ)
    (g : WP Bool (m+1) K) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v : Five → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      ((lx * v (coord false) + ly * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Five → W p (m+1) K,
    block H (z (coord false)) = z common * z (aux false) →
    block T (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) g)
      (X (common,0)^(b*p^m) * L)

theorem Contact.pull_degree (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (hE : (E false).card ≤ I.card) (hF : (E true).card ≤ J.card)
    (v : Five → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v)
      (((dx + 2*C*I.card) * v (coord false) + (dy + 2*C*J.card) * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) (pullAdjust p r E L) := by
  have hd := hc.deg (adjustedWeight v E) (adjusted_nonneg hv E)
  unfold pullAdjust
  apply (hd.waeval_scaled fun i => (adjust_deg hv r E i).expandW_scaled).mono
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  have hx : (C : ℝ) * (E false).card * v (coord false) ≤ C * I.card * v (coord false) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hE) (Nat.cast_nonneg _)) (hv _)
  have hy : (C : ℝ) * (E true).card * v (coord true) ≤ C * J.card * v (coord true) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hF) (Nat.cast_nonneg _)) (hv _)
  simp only [adjustedWeight]
  linarith only [hx,hy]

theorem Contact.pull_jet (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (hE : E false = I.image (r false + ·) \ H) (hF : E true = J.image (r true + ·) \ T)
    (z : Five → W p (m+1) K)
    (hz : block H (z (coord false)) = z common * z (aux false))
    (hw : block T (z (coord true)) = z common * z (aux true)) :
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) (atShift p r (invDeriv p a f)))
      (X (common,0)^(b*p^m) * pullAdjust p r E L) := by
  have h := hc.jet (fun i => eval z (adjust r E i))
    (adjust_center z r E false hH hE hz) (adjust_center z r E true hT hF hw)
  have h' := Jet.expandW (F:=adjust r E) (z:=z) h
  change Jet z _ (pullAdjust (K:=K) p r E _) (pullAdjust (K:=K) p r E _) at h'
  rw [pullAdjust_coord, map_mul, map_pow, pullAdjust_common] at h'
  exact h'

theorem Contact.center [CharP K p] (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·)) :
    ∃ L', Centered (p:=p) b C (dx+2*C*I.card) (dy+2*C*J.card)
      H T (atShift p r (invDeriv p a f)) L' := by
  let E : Bool → Finset ℤ :=
    fun j => if j then J.image (r true + ·) \ T else I.image (r false + ·) \ H
  have hx : (E false).card ≤ I.card :=
    (Finset.card_le_card (Finset.sdiff_subset)).trans Finset.card_image_le
  have hy : (E true).card ≤ J.card :=
    (Finset.card_le_card (Finset.sdiff_subset)).trans Finset.card_image_le
  refine ⟨pullAdjust p r E L, hc.pull_degree r E hx hy, ?_, hc.pull_jet r E hH hT rfl rfl⟩
  unfold pullAdjust
  exact hc.en.waeval_energy (fun _ => WEnergy.expandW _)

end Consecutive.WittGrid
end
end
end FileWittCentered

-- Runs.WittSix
section FileWittSix
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five

inductive Six
  | five (i : Five)
  | unit
  deriving DecidableEq, Fintype

variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]

def Normalized (H T : Finset ℤ) (κ : Bool → W p (m+1) K)
    (z : Six → W p (m+1) K) : Prop :=
  W.base (z .unit) ≠ 0 ∧
  z .unit * block H (z (.five (.coord false))) =
    z (.five .common) * (κ false * z (.five (.aux false))) ∧
  z .unit * block T (z (.five (.coord true))) =
    z (.five .common) * (κ true * z (.five (.aux true)))

def denExp (m C : ℕ) : ℕ := (m+1) * (2*C)

structure SixContact (b C : ℕ) (lx ly : ℝ) (H T : Finset ℤ)
    (κ : Bool → W p (m+1) K) (g : WP Bool (m+1) K) (L : WP Six (m+1) K) : Prop where
  deg : ∀ v : Six → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      ((lx * v (.five (.coord false)) + ly * v (.five (.coord true)) +
        C * (v (.five .common) + v (.five (.aux false)) + v (.five (.aux true))) +
        denExp m C * v .unit) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Six → W p (m+1) K, Normalized H T κ z →
    Jet z ((p:ℝ)^m/2)
      (X (.unit,0) ^ (denExp m C * p^m) *
        waeval (p:=p) (fun j => wx (Six.five (coord j))) g)
      (X (.five .common,0) ^ (b*p^m) * L)

end Consecutive.WittGrid
end
end
end FileWittSix

-- Runs.WittAdj
section FileWittAdj
section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
  {R K : Type} [CommRing R] [Field K]

def adj (Z : W p s R) : W p s R :=
  ∑ i ∈ Finset.range s, W.teich (W.base Z)^i * (W.teich (W.base Z)-Z)^(s-1-i)

theorem adj_mul [CharP R p] (Z : W p s R) :
    adj Z * Z = W.teich (W.base Z)^s := by
  let T : W p s R := W.teich (W.base Z)
  have h := geom_sum₂_mul T (T-Z) s
  have hn : (T-Z)^s = 0 := W.pow_s_eq_zero (by simp [T])
  rwa [sub_sub_cancel, hn, sub_zero] at h

theorem adj_deg (v : Six → ℝ) :
    WDeg (scaledWt p v) (((s:ℝ)-1) * v unit)
      (adj (wx (p:=p) (s:=s) (R:=K) unit)) := by
  have hb : WDeg (scaledWt p v) (v unit)
      (W.teich (W.base (wx (p:=p) (s:=s) (R:=K) unit)) : W p s (WP Six s K)) :=
    WDeg.teich WDeg.wx_scaled.slot_zero
  refine WDeg.sum fun i hi => ?_
  have he : (i : ℝ) + ↑(s-1-i : ℕ) = (s : ℝ) - 1 := by
    rw [← Nat.cast_add]
    have h := Finset.mem_range.mp hi
    rw [show i+(s-1-i)=s-1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← he, add_mul]
  exact (hb.pow _).mul ((hb.sub WDeg.wx_scaled).pow _)

theorem adj_energy [CharP K p] :
    WEnergy (energy p) (adj (wx (p:=p) (s:=s) (R:=K) unit)) := by
  have hb : WEnergy (energy p)
      (W.teich (W.base (wx (p:=p) (s:=s) (R:=K) unit)) : W p s (WP Six s K)) := by
    apply WEnergy.of_deg_zero
    apply WDeg.teich
    rw [base_wx]
    exact Deg.X (by simp [energy])
  exact WEnergy.sum fun _ _ => (hb.pow _).mul ((hb.sub WEnergy.wx).pow _)

def replace (κ : Bool → W p s K) (V : W p s (WP Six s K)) :
    Five → W p s (WP Six s K)
  | coord i => wx (five (coord i))
  | common => wx (five common)
  | aux i => V * (W.map C (κ i) * wx (five (aux i)))

def scaledCost (v : Six → ℝ) (s : ℕ) (i : Five) : ℝ :=
  v (five i) + ((s:ℝ) * v unit) * (match i with | aux _ => 1 | _ => 0)

theorem replace_deg (κ : Bool → W p s K) (v : Six → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Five) :
    WDeg (scaledWt p v) (scaledCost v s i)
      (replace κ (adj (wx unit)) i) := by
  cases i with
  | coord j =>
    simp only [replace,scaledCost,mul_zero,add_zero]
    exact WDeg.wx_scaled
  | common =>
    simp only [replace,scaledCost,mul_zero,add_zero]
    exact WDeg.wx_scaled
  | aux j =>
    simp only [replace,scaledCost,mul_one]
    rw [add_comm, ← zero_add (v (five (aux j)))]
    refine WDeg.mul ((adj_deg v).mono ?_) (WDeg.map_C.mul WDeg.wx_scaled)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hv _)

theorem replace_energy [CharP K p] (κ : Bool → W p s K) (i : Five) :
    WEnergy (energy p) (replace κ (adj (wx unit)) i) := by
  cases i with
  | coord _ | common => exact WEnergy.wx
  | aux _ => exact adj_energy.mul (WEnergy.map_C.mul WEnergy.wx)

end Consecutive.WittGrid.Clearing
end
end
end FileWittAdj

-- Runs.WittPrice
section FileWittPrice
section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six
open Finsupp (weight)

variable {p s m b C : ℕ} {K : Type} [Field K]

def indicator : Five → ℝ
  | aux _ => 1
  | _ => 0

def fee (p : ℕ) (a : Five × Fin s) : ℕ :=
  match a.1 with
  | aux _ => p^a.2.val
  | _ => 0

def cost (p : ℕ) (e : Five × Fin s →₀ ℕ) : ℕ := weight (fee p) e

theorem cost_cast (e : Five × Fin s →₀ ℕ) :
    (cost p e : ℝ) = weight (scaledWt p indicator) e := by
  rw [cost, ← weight_natCast]
  congr 2
  funext ⟨i,j⟩
  cases i <;> simp [fee,scaledWt,wt,indicator]

theorem scaledCost_weight (e : Five × Fin s →₀ ℕ) (v : Six → ℝ) :
    weight (scaledWt p (scaledCost v s)) e =
      weight (scaledWt p (v ∘ five)) e + (s * v unit) * (cost p e : ℝ) := by
  rw [cost_cast, ← weight_smul, ← weight_add]
  congr 2
  funext ⟨i,j⟩
  cases i <;> simp [scaledWt,scaledCost,indicator,add_mul,mul_assoc]

variable [Fact p.Prime] {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K}
  {L : WP Five (m+1) K}

theorem affordable (h : Centered (p:=p) b C lx ly H T g L)
    (e : Five × Fin (m+1) →₀ ℕ) (he : e ∈ L.support) :
    (m+1) * cost p e ≤ denExp m C * p^m := by
  have h' := h.deg indicator (by rintro (_|_|_); all_goals simp [indicator]) e he
  change weight (scaledWt p indicator) e ≤ _ at h'
  rw [← cost_cast] at h'
  simp only [indicator, mul_zero, zero_add, add_zero, one_add_one_eq_two] at h'
  have h'' : cost p e ≤ 2*C * p^m := by
    rw [mul_comm 2]
    exact_mod_cast h'
  rw [denExp, mul_assoc]
  exact Nat.mul_le_mul_left _ h''

def numerator (C : ℕ) (κ : Bool → W p (m+1) K) (L : WP Five (m+1) K) : WP Six (m+1) K :=
  ∑ e ∈ L.support, X (unit,0) ^ (denExp m C * p^m - (m+1) * cost p e) *
    waeval (replace κ (adj (wx unit))) (monomial e (L.coeff e))

theorem numerator_energy [CharP K p] (h : Centered (p:=p) b C lx ly H T g L)
    (κ : Bool → W p (m+1) K) :
    Deg (energy p) (C * (p:ℝ)^m) (numerator C κ L) := by
  refine Deg.sum fun e he => ?_
  have h0 : Deg (energy p) 0 (X (unit,0) : WP Six (m+1) K) := Deg.X (by simp [energy])
  have hm : Deg (energy p) (C * (p:ℝ)^m) (monomial e (L.coeff e)) :=
    Deg.monomial (h.en e he)
  rw [← zero_add (C * (p:ℝ)^m)]
  refine Deg.mul ?_ (hm.waeval_energy (replace_energy κ))
  simpa only [mul_zero] using h0.pow (denExp m C * p^m - (m+1) * cost p e)

theorem numerator_degree (h : Centered (p:=p) b C lx ly H T g L)
    (κ : Bool → W p (m+1) K) (v : Six → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v)
      ((lx * v (.five (.coord false)) + ly * v (.five (.coord true)) +
        C * (v (.five .common) + v (.five (.aux false)) + v (.five (.aux true))) +
        denExp m C * v .unit) * (p:ℝ)^m) (numerator C κ L) := by
  refine Deg.sum fun e he => ?_
  have h0 : Deg (scaledWt p v) (v unit) (X (unit,0) : WP Six (m+1) K) :=
    Deg.X (by simp [scaledWt,wt])
  have hm : Deg (scaledWt p (scaledCost v (m+1)))
      (weight (scaledWt p (scaledCost v (m+1))) e) (monomial e (L.coeff e)) :=
    Deg.monomial le_rfl
  refine ((h0.pow _).mul (hm.waeval_scaled (replace_deg κ v hv))).mono ?_
  rw [scaledCost_weight, Nat.cast_sub (affordable h _ he)]
  push_cast
  have hdeg := h.deg (v ∘ five) (fun _ => hv _) e he
  simp only [Function.comp_apply] at hdeg
  linarith only [hdeg]

end Consecutive.WittGrid.Clearing
end
end
end FileWittPrice

-- Runs.WittJetRing
section FileWittJetRing
section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m : ℕ} [Fact p.Prime] {σ K : Type} [Field K]

def vanish (z : σ → W p s K) (d : ℝ) : Ideal (WP σ s K) :=
  { carrier := {f | Jet z d f 0}, zero_mem' := Jet.refl _, add_mem' := fun {_ _} hf hg => by simpa using Jet.add hf hg
    smul_mem' := fun c _ hf => by simpa using Jet.mul_left hf c }

def reduce (z : σ → W p s K) (d : ℝ) :
    WP σ s K →+* (WP σ s K ⧸ vanish z d) := Ideal.Quotient.mk _

theorem reduce_eq {z : σ → W p s K} {d : ℝ} {f g : WP σ s K} :
    reduce z d f = reduce z d g ↔ Jet z d f g :=
  (Ideal.Quotient.eq (I:=vanish z d)).trans Jet.sub_zero_iff

theorem reduce_witt_zero {z : σ → W p s K} {d E : ℝ}
    {A : W p s (WP σ s K)} (h : WLow (wt p) E (W.map (shift z) A))
    (hd : d < E) (he : 0 ≤ E) :
    W.map (reduce z d) A = 0 := by
  refine W.ext fun j => ?_
  rw [W.slot_map, W.slot_zero, ← map_zero (reduce z d), reduce_eq, Jet, sub_zero]
  have hj := h j
  rw [W.slot_map] at hj
  exact hj.high (hd.trans_le (le_mul_of_one_le_right he
    (one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_lt.le))))

def geometric (a : W p s K) (N : ℕ) : MvPolynomial Six (W p s K) :=
  C a * ∑ i ∈ Finset.range N, (1 - X unit * C a)^i

theorem eval_geometric {z : Six → W p s K} {a : W p s K}
    (ha : z unit * a = 1) {N : ℕ} (hN : 0 < N) :
    z unit * eval z (geometric a N) = 1 := by
  rw [geometric, map_mul, eval_C, ← mul_assoc, ha, one_mul, map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
  · simp
  · intro i _ hi
    simp [ha, zero_pow hi]

theorem reduce_geometric {z : Six → W p s K} {a : W p s K}
    (ha : z unit * a = 1) {N : ℕ} {d : ℝ} (hd : d < N) :
    W.map (reduce z d) (wx unit) * W.map (reduce z d) (expandW (geometric a N)) = 1 := by
  let R : MvPolynomial Six (W p s K) := 1 - X unit * C a
  have hz : eval z R = 0 := by simp [R,ha]
  have hp := (WLow.expandW_shift hz).pow N
  rw [mul_one, ← map_pow, ← map_pow] at hp
  have hzero := reduce_witt_zero hp hd (Nat.cast_nonneg _)
  have hgeom : X unit * geometric a N = 1 - R^N := by
    rw [geometric, ← mul_assoc]
    conv_lhs =>
      lhs
      rw [show X unit * C a = 1-R by unfold R; rw [sub_sub_cancel]]
    exact mul_neg_geom_sum R N
  rw [← map_mul, ← expandW_X, ← map_mul, hgeom, map_sub, map_one, map_sub,
    map_one, hzero, sub_zero]

end Consecutive.WittGrid.Clearing
end
end
end FileWittJetRing

-- Runs.WittAgree
section FileWittAgree
section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m b C : ℕ} [Fact p.Prime] [NeZero s]
  {R K : Type} [CommRing R] [Field K] [CharP K p]

theorem adj_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1) :
    W.map q (adj (wx unit)) =
      W.teich (q (X (unit,0)) ^ s) * W.map q A := by
  have h := congrArg (W.map q) (adj_mul (wx (p:=p) (s:=s) (R:=K) unit))
  rw [map_mul, base_wx, map_pow, W.map_teich, ← map_pow] at h
  rw [← h, mul_assoc, hA, mul_one]

theorem slot_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1)
    (κ : Bool → W p s K) (i : Five × Fin s) :
    q ((replace κ (adj (wx unit)) i.1).slot i.2) =
      (q (X (unit,0)) ^ s)^fee p i * q ((replace κ A i.1).slot i.2) := by
  rcases i with ⟨i,j⟩
  cases i with
  | coord _ | common => simp [replace,fee]
  | aux i =>
    simp only [replace,fee, ← W.slot_map, map_mul, adj_image q A hA,
      mul_assoc, W.slot_teich_mul]

theorem monomial_image (q : WP Six s K →+* R) (A : W p s (WP Six s K))
    (hA : W.map q (wx unit) * W.map q A = 1)
    (κ : Bool → W p s K) (e : Five × Fin s →₀ ℕ) (c : K) :
    q (waeval (replace κ (adj (wx unit))) (monomial e c)) =
      q (X (unit,0)) ^ (s * cost p e) * q (waeval (replace κ A) (monomial e c)) := by
  rw [waeval_monomial, waeval_monomial, map_mul, map_mul]
  simp only [Finsupp.prod, map_prod, map_pow, slot_image q A hA, mul_pow,
    Finset.prod_mul_distrib]
  have hpow : (∏ i ∈ e.support, ((q (X (unit,0)) ^ s)^fee p i) ^ e i) =
      q (X (unit,0)) ^ (s * cost p e) := by
    rw [pow_mul]
    simp only [cost, Finsupp.weight_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum,
      smul_eq_mul, ← pow_mul, mul_comm]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  rw [hpow, mul_left_comm]

variable {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K} {L : WP Five (m+1) K}

theorem numerator_image (h : Centered (p:=p) b C lx ly H T g L)
    (q : WP Six (m+1) K →+* R) (A : W p (m+1) (WP Six (m+1) K))
    (hA : W.map q (wx unit) * W.map q A = 1) (κ : Bool → W p (m+1) K) :
    q (numerator C κ L) = q (X (unit,0) ^ (denExp m C * p^m) *
      waeval (replace κ A) L) := by
  rw [numerator, map_sum, map_mul]
  conv_rhs =>
    rhs
    rw [L.as_sum, map_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_mul, monomial_image q A hA, map_pow, map_pow,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel (affordable h e he)]

end Consecutive.WittGrid.Clearing
end
end
end FileWittAgree

-- Runs.WittNormalize
section FileWittNormalize
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m b C₀ : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K} {L : WP Five (m+1) K}

namespace Clearing

def polyReplace (κ : Bool → W p s K) (A : MvPolynomial Six (W p s K)) :
    Five → MvPolynomial Six (W p s K)
  | coord i => X (five (coord i))
  | common => X (five common)
  | aux i => A * (C (κ i) * X (five (aux i)))

theorem poly_expand (κ : Bool → W p s K) (A : MvPolynomial Six (W p s K)) :
    (fun i => expandW (polyReplace κ A i)) = replace κ (expandW A) := by
  funext i
  cases i <;> simp [polyReplace,replace]

theorem unit_jet (h : Centered (p:=p) b C₀ lx ly H T g L)
    (κ : Bool → W p (m+1) K) (z : Six → W p (m+1) K) (hz : Normalized H T κ z)
    (A : MvPolynomial Six (W p (m+1) K)) (hA : z unit * eval z A = 1) :
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (five (coord j))) g)
      (X (five common,0) ^ (b*p^m) * waeval (replace κ (expandW A)) L) := by
  let y := fun i => eval z (polyReplace κ A i)
  have hx : block H (y (coord false)) = y common * y (aux false) := by
    simpa only [y,polyReplace,eval_X,map_mul,eval_C] using
      calc
        block H (z (five (coord false))) =
            z unit * eval z A * block H (z (five (coord false))) := by rw [hA, one_mul]
        _ = eval z A * (z unit * block H (z (five (coord false)))) := by ring
        _ = _ := by rw [hz.2.1]; ring
  have hy : block T (y (coord true)) = y common * y (aux true) := by
    simpa only [y,polyReplace,eval_X,map_mul,eval_C] using
      calc
        block T (z (five (coord true))) =
            z unit * eval z A * block T (z (five (coord true))) := by rw [hA, one_mul]
        _ = eval z A * (z unit * block T (z (five (coord true)))) := by ring
        _ = _ := by rw [hz.2.2]; ring
  have h' := Jet.expandW (F:=polyReplace κ A) (z:=z) (h.jet y hx hy)
  rw [poly_expand, map_mul, map_pow, waeval_X, algHom_waeval] at h'
  simpa only [map_waeval_wx,replace,slot_wx] using h'

end Clearing

open Clearing

theorem Centered.normalize [CharP K p] (h : Centered (p:=p) b C₀ lx ly H T g L)
    (κ : Bool → W p (m+1) K) :
    SixContact b C₀ lx ly H T κ g (numerator C₀ κ L) := by
  refine ⟨numerator_degree h κ, numerator_energy h κ, fun z hz => ?_⟩
  let d := (p:ℝ)^m / 2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : d < (p:ℝ)^m := half_lt_self (by positivity)
  have hd' : d < ↑(p^m : ℕ) := by simpa using hd
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff (z unit)).mpr (isUnit_iff_ne_zero.mpr hz.1))
  let A := geometric a (p^m)
  have hA : z unit * eval z A = 1 := eval_geometric ha (pow_pos hp m)
  have hjet := (unit_jet h κ z hz A hA).mono hd.le
  have hq : Jet z d (numerator C₀ κ L)
      (X (unit,0)^(denExp m C₀ * p^m) * waeval (replace κ (expandW A)) L) :=
    reduce_eq.mp (numerator_image h (reduce z d) (expandW A) (reduce_geometric ha hd') κ)
  refine (hjet.mul_left _).trans ?_
  rw [mul_left_comm]
  exact hq.symm.mul_left _

end Consecutive.WittGrid
end
end
end FileWittNormalize
