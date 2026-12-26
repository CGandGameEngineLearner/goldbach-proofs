import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part058
import Conjectures.Erdos.P388.Part060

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

-- Runs.CRTSubst
section FileCRTSubst
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym Five
variable {n B Q t : ℕ} {P dx dy E : ℝ}

structure Setup (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] where
  u : Bool → W p s (WP Five s K)
  scale : WP Five s K
  r : CSym → W p s (WP Five s K)
  center : (Five → W p s K) → Prop
  budget : (Five → ℝ) → ℝ
  budget_nonneg : ∀ v, (∀ i, 0 ≤ v i) → 0 ≤ budget v
  scale_degree : ∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v) (budget v) scale
  scale_energy : Deg (energy p) 0 scale
  u_degree : ∀ v, (∀ i, 0 ≤ v i) → ∀ i, WDeg (scaledWt p v) (v (coord i)) (u i)
  u_energy : ∀ i, WEnergy (energy p) (u i)
  r_degree : ∀ v, (∀ i, 0 ≤ v i) → ∀ i, WDeg (scaledWt p v) (budget v) (r i)
  r_energy : ∀ i, WEnergy (energy p) (r i)
  r_divisor : r divisor = wx common
  identity : ∀ i, r divisor * r (quotient i) + r (remainder i) = W.teich scale * u i
  vanishing : ∀ z, center z → ∀ i,
    WLow (wt p) 1 (W.map (shift z) (r (remainder i)))

variable (a : Setup p s K)

omit [NeZero s] in
theorem eval_raw {f : WP Bool s K} (h : Homog (wt p) n f) :
    waeval a.r (raw p f) = a.scale^n * waeval a.u f := by
  rw [raw, algHom_waeval, ← aeval_teich h]
  exact waeval_congr (fun i => by
    rw [map_add, map_mul, map_waeval_wx, map_waeval_wx, map_waeval_wx]
    exact a.identity i) f

omit [NeZero s] in
theorem high_jet {F : WP CSym s K} (h : High (remWeight p) P F)
    {z : Five → W p s K} (hz : a.center z) :
    High (wt p) P (shift z (waeval a.r F)) := by
  rw [algHom_waeval]
  refine h.waeval fun i j => ?_
  cases i with
  | remainder i => exact a.vanishing z hz i j
  | _ => simp only [remWeight, scaledWt, zero_mul]; exact Low.any (wt_nonneg p)

omit [NeZero s] in
theorem transfer_degree {F : WP CSym s K} {d : ℝ} (hF : Deg (wt p) d F)
    {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) (a.budget v * d) (waeval a.r F) :=
  (hF.scaled (a.budget_nonneg v hv)).waeval fun i j => a.r_degree v hv i j

theorem homogeneous_transfer {f : WP Bool s K}
    (h : Homog (wt p) n f) (hn : n ≤ Q)
    (hl : Low (charge p) (B + ((s:ℝ) + 2) * P) (raw p f)) :
    ∃ L : WP Five s K,
      (∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v) (3 * Q * a.budget v) L) ∧
      Deg (energy p) (2 * s * Q) L ∧
      ∀ z, a.center z → Jet z P (a.scale^Q * waeval a.u f) (X (common, 0)^B * L) := by
  have hF : Deg (wt p) (2 * Q) (raw p f) :=
    raw_degree (h.deg.mono (Nat.cast_le.mpr hn))
  obtain ⟨L, hL, hj⟩ := split_divisor hl hF
  refine ⟨a.scale^(Q-n) * waeval a.r L, ?_, ?_, ?_⟩
  · intro v hv
    refine (((a.scale_degree v hv).pow (Q-n)).mul (transfer_degree a hL hv)).mono ?_
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (Nat.sub_le Q n)) (a.budget_nonneg v hv)
    linarith only [h1]
  · refine ((a.scale_energy.pow (Q-n)).mul (hL.to_energy.waeval_energy a.r_energy)).mono ?_
    linarith only [Nat.cast_nonneg (α := ℝ) Q]
  · intro z hz
    have hp := high_jet a hj hz
    rw [map_sub, map_mul, map_pow, waeval_X, a.r_divisor, slot_wx, eval_raw a h] at hp
    have hj' : Jet z P (a.scale^n * waeval a.u f) (X (common,0)^B * waeval a.r L) := hp
    apply (Jet.of_eq (g := a.scale^(Q-n) * (a.scale^n * waeval a.u f)) ?_).trans
    · exact ((hj'.mul_left _).trans (Jet.of_eq (mul_left_comm _ _ _)))
    · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

omit [NeZero s] in
theorem degree_eval_u {g : WP Bool s K} (hg : Bounds p dx dy E g)
    {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) (dx * v (coord false) + dy * v (coord true)) (waeval a.u g) := by
  rw [mul_comm dx, mul_comm dy]
  refine ((hg.x.scaled (hv (coord false))).add_weight (hg.y.scaled
    (hv (coord true)))).waeval fun i j => ?_
  have hh := a.u_degree v hv i j
  cases i <;> simpa [row, scaledWt, wt] using hh

def Good (Q B : ℕ) (P dx dy E : ℝ) (f : WP Bool s K) : Prop :=
  ∃ L : WP Five s K,
    (∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v)
      (dx * v (coord false) + dy * v (coord true) + 3 * Q * a.budget v) L) ∧
    Deg (energy p) (E + 2 * s * Q) L ∧
    ∀ z, a.center z → Jet z P (a.scale^Q * waeval a.u f) (X (common, 0)^B * L)

theorem transfer {f : WP Bool s K} (hf : Bounds p dx dy E f)
    (hT : (t:ℝ) = B + ((s:ℝ) + 2) * P)
    (ht : t + E ≤ (Q:ℝ)) (hx : 0 ≤ dx) (hy : 0 ≤ dy) (he : 0 ≤ E)
    (hl : Low (charge p) t (raw p f)) : Good a Q B P dx dy E f := by
  refine pieces_induction hf ht hx hy he hl (Good a Q B P dx dy E) ?_ ?_ ?_
  · refine ⟨0, fun _ _ => Deg.zero, Deg.zero, fun z _ => ?_⟩
    simp
  · rintro f g ⟨L,hL,heL,hjL⟩ ⟨M,hM,heM,hjM⟩
    refine ⟨L+M, fun v hv => (hL v hv).add (hM v hv), heL.add heM, fun z hz => ?_⟩
    rw [map_add, mul_add, mul_add]
    exact (hjL z hz).add (hjM z hz)
  · intro u v n hn hu hv hv'
    rw [hT] at hv'
    obtain ⟨L,hL,heL,hjL⟩ := homogeneous_transfer a hv hn hv'
    refine ⟨waeval a.u u * L, fun w hw => (degree_eval_u a hu hw).mul (hL w hw),
      (hu.en.waeval_energy a.u_energy).mul heL, fun z hz => ?_⟩
    rw [map_mul, mul_left_comm, mul_left_comm (X (common,0)^B)]
    exact (hjL z hz).mul_left _

end Consecutive.WittGrid.CRT
end
end
end FileCRTSubst

-- Runs.CRTTaylor
section FileCRTTaylor
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ R : Type} [CommRing R] {j J b : ℕ}
variable {x y : σ → R} {ℓ : R}

def columnShift (J j : ℕ) (x y : σ → R) : Matrix (Mon σ J) (Mon σ j) R :=
  Matrix.of fun r m => coeff m.val (translate (x-y) (monomial r.val 1))

theorem shift_term_dvd {δ : σ → R} (hd : ∀ i, ℓ ∣ δ i)
    {r m : σ →₀ ℕ} (ht : m.degree + b ≤ r.degree) (a : R) :
    ℓ^b ∣ coeff m (translate δ (monomial r a)) := by
  rw [coeff_translate_monomial]
  by_cases hm : m ≤ r
  · have hw : (r-m).degree + m.degree = r.degree := by
      rw [← map_add, tsub_add_cancel_of_le hm]
    apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow ℓ (show b ≤ (r-m).degree by omega)).trans
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hd i) _)
  · simp [Finsupp.choose_eq_zero_iff.mpr hm]

theorem shift_tail_dvd {δ : σ → R} (hd : ∀ i, ℓ ∣ δ i)
    {P : MvPolynomial σ R} (hP : ∀ r, r.degree ≤ J → P.coeff r = 0)
    (ht : j+b ≤ J+1) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate δ P) := by
  rw [P.as_sum, map_sum, coeff_sum_apply]
  refine dvd_sum fun r hr => shift_term_dvd hd ?_ _
  have hbig : J < r.degree :=
    lt_of_not_ge fun h => mem_support_iff.mp hr (hP r h)
  have hm := m.le
  omega

variable [Fintype σ]

def keepThrough (J : ℕ) (P : MvPolynomial σ R) :=
  ∑ r : Mon σ J, C (P.coeff r.val) * monomial r.val 1

theorem keepThrough_coeff (J : ℕ) (P : MvPolynomial σ R)
    (r : σ →₀ ℕ) (hr : r.degree ≤ J) : coeff r (P - keepThrough J P) = 0 := by
  classical
  rw [coeff_sub_apply, keepThrough, coeff_sum_apply, Finset.sum_eq_single (⟨r,hr⟩ : Mon σ J)]
  · simp
  · intro q _ hq
    have hne : q.val ≠ r := fun e => hq (Mon.ext e)
    simp [hne]
  · simp

theorem shift_dvd (hx : ∀ i, ℓ ∣ x i - y i) (ht : j+b ≤ J+1)
    (P : MvPolynomial σ R) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate x P) -
      ∑ r : Mon σ J, coeff r.val (translate y P) * columnShift J j x y r m := by
  have h := shift_tail_dvd (δ := x-y) hx (keepThrough_coeff J (translate y P)) ht m
  simpa only [map_sub, MvPolynomial.translate_translate, sub_add_cancel, coeff_sub_apply,
    keepThrough, map_sum, map_mul, translate_C, coeff_sum_apply, coeff_C_mul_apply,
    columnShift, Matrix.of_apply] using h

theorem shift_matrix_dvd {ι : Type} (hx : ∀ i, ℓ ∣ x i - y i)
    (ht : j+b ≤ J+1) (P : ι → MvPolynomial σ R) (r : ι) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate x (P r)) -
      (Matrix.of (fun q (n : Mon σ J) => coeff n.val (translate y (P q))) *
        columnShift J j x y) r m := by
  rw [Matrix.mul_apply]
  exact shift_dvd hx ht _ _

end Consecutive.IntegerProbe
end
end
end FileCRTTaylor

-- Runs.CRTRank
section FileCRTRank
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

theorem lift_inverse {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    {A : Matrix R C ℤ} [Fact ℓ.Prime]
    (h : ∃ W : Matrix C R (ZMod ℓ), W * A.map (Int.castRingHom (ZMod ℓ)) = 1)
    (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix C R K, W * A.map (Int.castRingHom K) = 1 := by
  obtain ⟨W,hW⟩ := h
  let B := W.map (fun n => (n.val : ℤ))
  let q := Int.castRingHom (ZMod ℓ)
  have hB : B.map q = W := by
    ext i j
    simp [B,q]
  have hm : q.mapMatrix (B * A) = 1 := by
    change (B*A).map q = 1
    rw [Matrix.map_mul, hB]
    exact hW
  have hdet : (B*A).det ≠ 0 := by
    intro he
    have h1 : q (B*A).det = 1 := by rw [RingHom.map_det, hm, Matrix.det_one]
    rw [he, map_zero] at h1
    exact zero_ne_one h1
  let k := Int.castRingHom K
  let D := k.mapMatrix (B*A)
  have hu : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    change (k.mapMatrix (B*A)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  refine ⟨D⁻¹ * B.map k, ?_⟩
  rw [Matrix.mul_assoc]
  change D⁻¹ * (B.map k * A.map k) = 1
  rw [← Matrix.map_mul]
  exact Matrix.nonsing_inv_mul D hu

theorem map_probe {R : Type} [CommRing R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (z : σ → ℤ) (a : Bool) :
    (probe j I h z a).map q =
      probe j I (fun i => MvPolynomial.map q (h i)) (q ∘ z) a := by
  ext r k
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map_apply, map_translate, map_mul, map_monomial, map_one]
  · rw [map_zero]

def difference (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) : Matrix (Row I) (Λ × Mon σ j) ℤ :=
  Matrix.of fun r c => (probe j I h (x c.1) false - probe j I h (x c.1) true) r c.2

def full (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) : Matrix (Row I) (Bool × Λ × Mon σ j) ℤ :=
  Matrix.of fun r c => probe j I h (x c.2.1) c.1 r c.2.2

theorem map_diff {R : Type} [Field R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) :
    (difference j I h x).map q =
      diffProbe j I (fun i => MvPolynomial.map q (h i)) (fun l => q ∘ x l) false true := by
  ext r ⟨l,k⟩
  simp only [Matrix.map_apply, difference, diffProbe, Matrix.of_apply, Matrix.sub_apply,
    map_sub, ← map_probe]

theorem map_full {R : Type} [Field R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) :
    (full j I h x).map q =
      fullProbe j I (fun i => MvPolynomial.map q (h i)) (fun l => q ∘ x l) := by
  ext r ⟨a,l,k⟩
  simp only [Matrix.map_apply, full, fullProbe, Matrix.of_apply, ← map_probe]

section Independence
variable [DecidableEq σ] [DecidableEq Λ]

theorem mod_difference_inverse [Fact ℓ.Prime]
    (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (hx : Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : Covers (I false) w (selectorCost b j))
    (f : MvPolynomial σ ℤ) (T J : ℕ) :
    ∃ W : Matrix (Λ × Mon σ j) (Row I) (ZMod ℓ),
      W * (difference j I (factor f T J) y).map (Int.castRingHom (ZMod ℓ)) = 1 := by
  have he : (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) =
      fun l => Int.castRingHom (ZMod ℓ) ∘ y l := by
    funext l i
    exact (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr (hxy l i)
  rw [map_diff, ← he]
  exact hx.diff_left hv Bool.false_ne_true hcov (fun _ => by simp [factor])

theorem helper_difference_inverse [Fact ℓ.Prime] [Fintype Λ] [Fintype σ]
    (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (hx : Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : Covers (I false) w (selectorCost b j))
    (f : MvPolynomial σ ℤ) (T J : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon σ j) (Row I) K,
      W * (difference j I (factor f T J) y).map (Int.castRingHom K) = 1 :=
  lift_inverse (mod_difference_inverse hxy hx hv hcov f T J) K

theorem target_inverse (K : Type) [Field K] [CharZero K]
    (hx : Separated (fun l => Int.castRingHom K ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : ∀ a, Covers (I a) w (selectorCost b j))
    (hf : ∀ l, eval (x l) f ≠ 0) (T J : ℕ) :
    ∃ W : Matrix (Bool × Λ × Mon σ j) (Row I) K,
      W * (full j I (factor f T J) x).map (Int.castRingHom K) = 1 := by
  rw [map_full]
  refine hx.full_left hv hcov ?_
  rintro (_|_) l
  · simp [factor]
  · simp only [factor, ite_true, map_pow]
    exact pow_ne_zero _ (by
      rw [← map_eval]
      exact Int.cast_ne_zero.mpr (hf _))

end Independence

end Consecutive.IntegerProbe
end
end
end FileCRTRank
