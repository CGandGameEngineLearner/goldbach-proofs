import Conjectures.Erdos.P388.Part030
import Conjectures.Erdos.P388.Part058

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

-- Runs.CRTHomogeneous
section FileCRTHomogeneous
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

inductive CSym
  | divisor
  | quotient (i : Bool)
  | remainder (i : Bool)
  deriving DecidableEq
open CSym

def charge (p : ℕ) : CSym × Fin s → ℝ
  | (divisor, j) => if j.val = 0 then 1 else 0
  | (quotient _, _) => 0
  | (remainder _, j) => ((s:ℝ) + 2) * (p:ℝ) ^ j.val

def balance (p : ℕ) : CSym × Fin s → ℝ :=
  scaledWt p (fun i => match i with
    | divisor => 0
    | _ => 1)

def remWeight (p : ℕ) : CSym × Fin s → ℝ :=
  scaledWt p (fun i => match i with
    | remainder _ => 1
    | _ => 0)

def raw (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP CSym s K :=
  waeval (p := p) fun j => wx divisor * wx (quotient j) + wx (remainder j)

omit [NeZero s] [Fact p.Prime] in
theorem charge_nonneg (x : CSym × Fin s) : 0 ≤ charge p x := by
  rcases x with ⟨_|i|i, j⟩ <;> simp [charge] <;> positivity

theorem charge_base : Low (charge p) 1 (W.base (wx (p := p) (s := s) (R := K) divisor)) :=
  by rw [base_wx]; exact Low.X (by simp [charge])

omit [NeZero s] [Fact p.Prime] in
theorem charge_remainder (i : Bool) :
    WLow (charge p) ((s:ℝ) + 2) (wx (p := p) (s := s) (R := K) (remainder i)) :=
  fun _ => Low.X le_rfl

theorem raw_low [CharP K p] {b : ℕ} {z : Bool → W p s K} {f : WP Bool s K}
    (hl : Local p b z f) {a : Bool × Fin s →₀ ℕ}
    (ha : weight (wt p) a ≤ 4 * s * (p:ℝ)^(s-1)) :
    Low (charge p) ((b + (s + 2) + 1) * (p:ℝ)^(s-1))
      (raw p (shift z (invDeriv p a f))) :=
  hl a ha charge_nonneg charge_base charge_remainder

omit [NeZero s] in
theorem raw_homog {f : WP Bool s K} {d : ℝ} (h : Homog (wt p) d f) :
    Homog (balance p) d (raw p f) := by
  let v : CSym → ℝ := fun i => match i with
    | divisor => 0
    | _ => 1
  refine h.waeval_wt fun i => WHomog.add ?_ (WHomog.wx_scaled (v := v))
  have hmul := (WHomog.wx_scaled (p := p) (s := s) (R := K) (v := v) (i := divisor)).mul
    (WHomog.wx_scaled (i := quotient i))
  exact WHomog.of (hmul.deg.mono (by simp [v])) (hmul.low.mono (by simp [v]))

omit [NeZero s] in
theorem raw_degree {f : WP Bool s K} {d : ℝ} (h : Deg (wt p) d f) :
    Deg (wt p) (2 * d) (raw p f) := by
  refine (h.scaled (c := 2) (by norm_num)).waeval fun i j => ?_
  have hx : WDeg (wt p) 2 (wx (p := p) (s := s) (R := K) divisor *
      wx (quotient i) + wx (remainder i)) :=
    WDeg.add ((WDeg.wx.mul WDeg.wx).mono (by norm_num)) (WDeg.wx.mono (by norm_num))
  exact hx j

section Keep
variable {σ : Type} {g : MvPolynomial σ K} {w : σ → ℝ} {b d : ℝ}

theorem filter_homog (h : Homog w d g) :
    keep (fun m => weight w m = b) g = if d = b then g else 0 := by
  ext m
  rw [coeff_keep]
  by_cases hm : m ∈ g.support
  · rw [h m hm]
    by_cases he : d = b <;> simp [he]
  · rw [notMem_support_iff.mp hm]
    by_cases he : d = b <;> simp [he, notMem_support_iff.mp hm]

omit [NeZero s] in
theorem raw_keep (f : WP Bool s K) (d : ℝ) :
    raw p (keep (fun m => weight (wt p) m = d) f) =
      keep (fun m => weight (balance p) m = d) (raw p f) := by
  classical
  rw [f.as_sum]
  simp only [map_sum]
  refine sum_congr rfl fun m _ => ?_
  have h : Homog (wt p) (weight (wt p) m) (monomial m (f.coeff m)) :=
    Homog.monomial rfl
  rw [filter_homog h, filter_homog (raw_homog h)]
  split <;> simp

end Keep

def order (p : ℕ) {σ : Type} (m : σ × Fin s →₀ ℕ) : ℕ :=
  weight (fun i => p^i.2.val) m

omit [NeZero s] [Fact p.Prime] in
theorem order_cast {σ : Type} (m : σ × Fin s →₀ ℕ) :
    (order p m : ℝ) = weight (wt p) m := by
  simp only [order, ← weight_natCast, Nat.cast_pow]
  rfl

omit [NeZero s] in
theorem aeval_teich {σ R : Type} [CommRing R] [Algebra K R]
    {f : WP σ s K} {d : ℕ} (h : Homog (wt p) d f) (t : R) (u : σ → W p s R) :
    waeval (fun i => W.teich t * u i) f = t ^ d * waeval u f := by
  classical
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have he : order p m = d := Nat.cast_injective (R := ℝ) ((order_cast m).trans (h m hm))
  rw [waeval_monomial, waeval_monomial]
  simp_rw [W.slot_teich_mul, mul_pow, Finsupp.prod_mul]
  have hpow : (m.prod fun i k => (t ^ p ^ i.2.val) ^ k) = t ^ d := by
    simp only [← he, order, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finset.prod_pow_eq_pow_sum, smul_eq_mul, ← pow_mul, mul_comm]
  rw [hpow, mul_left_comm]

end Consecutive.WittGrid.CRT
end
end
end FileCRTHomogeneous

-- Runs.CRTLowSplit
section FileCRTLowSplit
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open CSym
variable {p s B : ℕ} [NeZero s] {K : Type} [Field K]

theorem charge_weight (m : CSym × Fin s →₀ ℕ) :
    weight (charge p) m = m (divisor, 0) + ((s:ℝ) + 2) * weight (remWeight p) m := by
  have hw : (charge p : CSym × Fin s → ℝ) =
      Pi.single (divisor, 0) 1 + ((s:ℝ) + 2) • remWeight p := by
    ext ⟨i,j⟩
    have he : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
    cases i <;> simp [charge, Pi.single_apply, remWeight, scaledWt, wt, he]
  rw [hw, weight_add, weight_smul, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]

section Monomial
variable {σ : Type} {x : σ} {g : MvPolynomial σ K} {w : σ → ℝ} {d : ℝ}

theorem slot_pow_dvd (h : ∀ m ∈ g.support, B ≤ m x) : X x ^ B ∣ g := by
  rw [g.as_sum]
  refine dvd_sum fun m hm => ⟨monomial (m - Finsupp.single x B) (g.coeff m), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h m hm))]

theorem deg_remove_power (h : Deg w d (X x ^ B * g)) (hw : 0 ≤ w x) : Deg w d g := by
  intro m hm
  rw [X_pow_eq_monomial] at h
  have hs : Finsupp.single x B + m ∈ (monomial (Finsupp.single x B) 1 * g).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hm
  have hl : weight w (Finsupp.single x B + m) ≤ d := h _ hs
  rw [map_add, Finsupp.weight_single] at hl
  exact (le_add_of_nonneg_left (nsmul_nonneg hw B)).trans hl

end Monomial

theorem split_divisor {F : WP CSym s K} {P D : ℝ}
    (hF : Low (charge p) (B + ((s:ℝ) + 2) * P) F)
    (hD : Deg (wt p) D F) :
    ∃ L : WP CSym s K, Deg (wt p) D L ∧
      High (remWeight p) P (F - X (divisor, 0) ^ B * L) := by
  let c := fun m : CSym × Fin s →₀ ℕ => B ≤ m (divisor, 0)
  obtain ⟨L,hL⟩ := slot_pow_dvd (g := keep c F) (B := B) (x := (divisor,0)) (onSupp_keep _ _)
  refine ⟨L, deg_remove_power (x := (divisor,0)) (B := B) (hL ▸ hD.keep c)
    (wt_nonneg p _), ?_⟩
  rw [← hL]
  intro m hm
  have he : m (divisor,0) < B := lt_of_not_ge (onSupp_sub_keep c F _ hm)
  have hlow : (B : ℝ) + ((s:ℝ) + 2) * P ≤ weight (charge p) m := (hF.sub (hF.keep c)) m hm
  rw [charge_weight] at hlow
  have hdeg : (m (divisor,0) : ℝ) < B := Nat.cast_lt.mpr he
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (s:ℝ) + 2)
  linarith

end Consecutive.WittGrid.CRT
end
end
end FileCRTLowSplit
