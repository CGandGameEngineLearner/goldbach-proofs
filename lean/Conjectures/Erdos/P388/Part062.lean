import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part050
import Conjectures.Erdos.P388.Part060
import Conjectures.Erdos.P388.Part061
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

-- Runs.CRTComplements
section FileCRTComplements
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable {σ : Type} {w : σ → ℝ} {d : ℝ}
open Five

def inverseNumerator {R : Type} [CommRing R] (A : W p s R) : W p s R :=
  let t := W.teich (p := p) (s := s) (W.base A)
  ∑ i ∈ range s, t ^ i * (t - A) ^ (s - 1 - i)

theorem inverse_mul {R : Type} [CommRing R] [CharP R p] (A : W p s R) :
    inverseNumerator A * A = W.teich (W.base A ^ s) := by
  let t := W.teich (p := p) (s := s) (W.base A)
  have hz : (t - A)^s = 0 := W.pow_s_eq_zero (by simp [t])
  have h := geom_sum₂_mul t (t - A) s
  rw [sub_sub_cancel, hz, sub_zero] at h
  rw [map_pow]
  exact h

theorem inverse_degree {A : W p s (MvPolynomial σ K)} (h : WDeg w d A) (hd : 0 ≤ d) :
    WDeg w (s * d) (inverseNumerator A) := by
  have ht : WDeg w d (W.teich (p := p) (s := s) (W.base A)) :=
    WDeg.teich h.slot_zero
  refine WDeg.sum fun i hi => ((ht.pow i).mul ((ht.sub h).pow _)).mono ?_
  rw [← add_mul, ← Nat.cast_add]
  apply mul_le_mul_of_nonneg_right _ hd
  have := mem_range.mp hi
  exact Nat.cast_le.mpr (by omega)

omit [Fact p.Prime] in
theorem energy_base {A : W p s (MvPolynomial σ K)} (h : WEnergy w A) :
    Deg w 0 (A.slot 0) := by simpa using h 0

theorem inverse_energy [CharP K p] {A : W p s (MvPolynomial σ K)} (h : WEnergy w A) :
    WEnergy w (inverseNumerator A) := by
  have ht : WEnergy w (W.teich (p := p) (s := s) (W.base A)) :=
    WEnergy.of_deg_zero (WDeg.teich (energy_base h))
  exact WEnergy.sum fun i _ => (ht.pow i).mul ((ht.sub h).pow _)

omit [NeZero s] in
theorem shifted_degree {x : W p s (MvPolynomial σ K)}
    (hx : WDeg w d x) (hd : 0 ≤ d) (i : ℤ) : WDeg w d (x + (i : W p s (MvPolynomial σ K))) := by
  have h : WDeg w 0 ((i : W p s (MvPolynomial σ K))) := by
    simpa only [map_intCast] using (WDeg.map_C (x := (i : W p s K)) (w := w))
  exact hx.add (h.mono hd)

omit [NeZero s] in
theorem shifted_energy {x : W p s (MvPolynomial σ K)}
    (hx : WEnergy w x) (i : ℤ) : WEnergy w (x + (i : W p s (MvPolynomial σ K))) := by
  have h : WEnergy w ((i : W p s (MvPolynomial σ K))) := by
    simpa only [map_intCast] using (WEnergy.map_C (x := (i : W p s K)) (w := w))
  exact hx.add h

omit [NeZero s] in
theorem block_degree {x : W p s (MvPolynomial σ K)}
    (hx : WDeg w d x) (hd : 0 ≤ d) (I : Finset ℤ) :
    WDeg w (I.card * d) (block I x) := by
  simpa only [block, sum_const, nsmul_eq_mul] using
    (WDeg.prod (t := I) (c := fun _ => d) (z := fun i => x + (i : W p s (MvPolynomial σ K)))
      (fun i _ => shifted_degree hx hd i))

omit [NeZero s] in
theorem block_energy [CharP K p] {x : W p s (MvPolynomial σ K)}
    (hx : WEnergy w x) (I : Finset ℤ) :
    WEnergy w (block I x) := WEnergy.prod fun i _ => shifted_energy hx i

theorem cofactor_base {x : W p s (MvPolynomial σ K)} (I : Finset ℤ) (i : ℤ) :
    W.base (block (I.erase i) x) =
      Polynomial.aeval (W.base x) (cofactor I (Int.cast : ℤ → K) i) := by
  simp only [block, cofactor, map_prod, map_add, map_intCast, Polynomial.aeval_X]

omit [NeZero s] in
theorem block_center (I : Finset ℤ) (i : Bool) (z : Five → W p s K)
    (h : block I (z (coord i)) = z common * z (aux i)) :
    WLow (wt p) 1 (W.map (shift z)
      (block I (wx (R := K) (p := p) (s := s) (coord i)) - wx common * wx (aux i))) := by
  let P : MvPolynomial Five (W p s K) :=
    block I (X (coord i)) - X common * X (aux i)
  have hP : eval z P = 0 := by
    simp only [P, block, map_sub, map_prod, map_add, eval_X, map_intCast, map_mul]
    exact sub_eq_zero.mpr h
  simpa only [P, block, map_sub, map_prod, map_add, expandW_X, map_intCast, map_mul]
    using WLow.expandW_shift hP

end Consecutive.WittGrid.CRT
end
end
end FileCRTComplements

-- Runs.CRTAxes
section FileCRTAxes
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
variable {axis : Bool → σ} {S : Bool → Finset ℤ} {Γ g c ρ : ℝ}

structure Axes (x : Λ → σ → ℤ) (axis : Bool → σ) (S : Bool → Finset ℤ) : Prop where
  range : ∀ l i, x l (axis i) ∈ S i
  unique : Function.Injective (fun l i => x l (axis i))

def spanCost (w : σ → ℝ) (axis : Bool → σ) (S : Bool → Finset ℤ) :=
  (S false).card * w (axis false) + (S true).card * w (axis true)

def Small (S : Bool → Finset ℤ) (ℓ : ℕ) : Prop :=
  ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, (a-b).natAbs < ℓ

theorem Axes.separated (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (K : Type) [Field K] (hi : ∀ i, Set.InjOn (Int.cast : ℤ → K) ↑(S i)) :
    Separated (fun l => Int.castRingHom K ∘ x l) w (spanCost w axis S) := by
  classical
  let q := Int.castRingHom K
  let A := fun i => (S i).image q
  let h := fun i => w (axis i)
  have hu : Function.Injective (fun l i => eval (q ∘ x l) (X (axis i))) := by
    intro l l' he
    apply hx.unique
    funext i
    apply hi i (hx.range l i) (hx.range l' i)
    simpa [q] using congrFun he i
  have he := separated_grid (x := fun l => q ∘ x l) (fun i => X (axis i)) A h
    (fun i => hw _) (fun i => Deg.X le_rfl) (by
      intro i l
      rw [eval_X]
      exact Finset.mem_image_of_mem _ (hx.range l i)) hu
  refine he.mono ?_
  rw [Fintype.sum_bool, add_comm]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (hw _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (hw _))

theorem Small.inj (h : Small S ℓ) (i : Bool) : Set.InjOn (Int.cast : ℤ → ZMod ℓ) ↑(S i) := by
  intro a ha b hb hab
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b ℓ).mp hab)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using h i b hb a ha))).symm

theorem Axes.characteristic_zero (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (K : Type) [Field K] [CharZero K] :
    Separated (fun l => Int.castRingHom K ∘ x l) w (spanCost w axis S) :=
  hx.separated hw K (fun _ => Int.cast_injective.injOn)

theorem Axes.residue [Fact ℓ.Prime] (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (hs : Small S ℓ) :
    Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w (spanCost w axis S) :=
  hx.separated hw _ hs.inj

theorem covers_order {J j : ℕ} (hb : 0 ≤ b) (hj : j ≤ J)
    {I : Finset (σ →₀ ℕ)} (hc : Covers I w (selectorCost b J)) :
    Covers I w (selectorCost b j) := by
  apply hc.mono
  unfold selectorCost
  gcongr

variable [DecidableEq σ] [DecidableEq Λ] [Finite σ] (hw : ∀ i, 0 < w i)

theorem Axes.full_rank (hx : Axes x axis S) (hu : ∀ i, w i ≤ 1)
    (hs : spanCost w axis S ≤ b) (hp : Plan Γ g c b ρ)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
    (hf : ∀ l, eval (x l) f ≠ 0) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Bool × Λ × Mon σ j) (Row (sets hw Γ g c T)) K,
      W * (full j (sets hw Γ g c T) (factor f T J) x).map (Int.castRingHom K) = 1 :=
  target_inverse K ((hx.characteristic_zero (fun i => (hw i).le) K).mono hs) hu
    (fun i => covers_order hp.sep_nn hj (hp.select hw hT hJ i)) hf T J

theorem Axes.difference_rank [Fintype Λ] [Fintype σ] [Fact ℓ.Prime]
    (hx : Axes x axis S) (hu : ∀ i, w i ≤ 1) (hs : spanCost w axis S ≤ b)
    (hp : Plan Γ g c b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
    (hsℓ : Small S ℓ) (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (f : MvPolynomial σ ℤ) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon σ j) (Row (sets hw Γ g c T)) K,
      W * (difference j (sets hw Γ g c T) (factor f T J) y).map (Int.castRingHom K) = 1 :=
  helper_difference_inverse hxy ((hx.residue (fun i => (hw i).le) hsℓ).mono hs) hu
    (covers_order hp.sep_nn hj (hp.select hw hT hJ false)) f T J K

end Consecutive.IntegerProbe
end
end
end FileCRTAxes

-- Runs.HighLabelsMax
section FileHighLabelsMax
section
noncomputable section
namespace Consecutive.Final.PairShape

open Real Filter

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (h : PairShape x k y l M)
include h

theorem mass_per_step :
    Tendsto (fun n => M n / (max (k n) (l n) : ℕ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.small_const b 1 zero_lt_one] with n hn he
  rw [one_mul,mul_comm] at he
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr he.le

theorem mass_large : Tendsto M atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.max_tendsto.eventually (eventually_ge_atTop 1),
    h.small_const (max b 0) 1 zero_lt_one] with n hn he
  rw [one_mul] at he
  exact (le_max_left b 0).trans
    ((le_mul_of_one_le_left (le_max_right _ _) (Nat.one_le_cast.mpr hn)).trans he.le)

theorem log_mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * log (M n) ≤ ε * M n := by
  filter_upwards [h.small (ε/2) (by positivity),h.mass_pos,
    h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.mass_per_step.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε/2 by positivity))]
    with n hs hm hk hq
  let K : ℝ := (max (k n) (l n) : ℕ)
  have hK : 0 < K := Nat.cast_pos.mpr hk
  change ‖log (M n / K)‖ ≤ ε/2*‖M n/K‖ at hq
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos hm hK)] at hq
  have ht := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq) hK.le
  rw [log_div hm.ne' hK.ne', mul_left_comm K, mul_div_cancel₀ _ hK.ne'] at ht
  change K * log K < _ at hs
  change K * log (M n) ≤ _
  linarith

theorem log_dyadic {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * log (A * M n) ≤ ε * M n := by
  filter_upwards [h.mass_pos, h.log_mass_small (show 0 < ε/2 by positivity),
    h.small_const (log A) (ε/2) (by positivity)] with n hm ht hs
  rw [log_mul hA.ne' hm.ne',mul_add]
  linarith

theorem prime_log_small {A ε : ℝ} (s : ℕ) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ A * M n →
      (max (k n) (l n) : ℕ) * (3*log (↑(p^s:ℕ) : ℝ)) ≤ ε*M n := by
  let C := 3*(s:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [h.log_dyadic hA (div_pos hε hc)] with n hn
  intro p hp hh
  rw [Nat.cast_pow,log_pow]
  have hn' := mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hp) hh)
    (Nat.cast_nonneg (α:=ℝ) (max (k n) (l n)))
  have h1 := mul_le_mul_of_nonneg_right (hn'.trans hn) hc.le
  rw [mul_comm (ε / C * M n),← mul_assoc,mul_div_cancel₀ _ hc.ne'] at h1
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (max (k n) (l n)))
    (log_nonneg (Nat.one_le_cast.mpr hp))
  unfold C at h1
  linarith

end Consecutive.Final.PairShape
end
end
end FileHighLabelsMax

-- Runs.CRTMultiorder
section FileCRTMultiorder
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Label
variable {σ R V Λ U : Type} [CommRing R] [Fintype σ] {j J b : ℕ}
variable {x y : Λ → σ → R} {ℓ : R}

theorem jetProbe_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : U) :
    ℓ^b ∣ jetProbe j x w r l m v v' i -
      ∑ a : Mon σ J, jetProbe J y w r l a v v' i * columnShift J j (x l) (y l) a m :=
  shift_dvd (hxy l) ht _ m

theorem jetProbe_diff_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r q : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : U) :
    ℓ^b ∣ (jetProbe j x w r l m v v' i - jetProbe j x w q l m v v' i) -
      ∑ a : Mon σ J, (jetProbe J y w r l a v v' i - jetProbe J y w q l a v v' i) *
        columnShift J j (x l) (y l) a m := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact dvd_sub (jetProbe_shift_dvd hxy ht w r l m v v' i)
    (jetProbe_shift_dvd hxy ht w q l m v v' i)

def pad (J : ℕ) (P : Probe Λ (Mon σ j) V U R) : Probe Λ (Mon σ J) V U R :=
  fun l m v v' i =>
    if h : m.val.degree ≤ j then P l ⟨m.val,h⟩ v v' i else 0

def paddedShift (J j : ℕ) (x y : σ → R) : Matrix (Mon σ J) (Mon σ J) R :=
  Matrix.of fun a m =>
    if h : m.val.degree ≤ j then columnShift J j x y a ⟨m.val,h⟩ else 0

theorem pad_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r q : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ J) (v v' : V) (i : U) :
    ℓ^b ∣ (pad J (jetProbe j x w r) l m v v' i - pad J (jetProbe j x w q) l m v v' i) -
      ∑ a : Mon σ J, (jetProbe J y w r l a v v' i - jetProbe J y w q l a v v' i) *
        paddedShift J j (x l) (y l) a m := by
  by_cases h : m.val.degree ≤ j
  · simpa only [pad, paddedShift, Matrix.of_apply, dite_true, h] using
      jetProbe_diff_shift_dvd hxy ht w r q l ⟨m.val,h⟩ v v' i
  · simp [pad, paddedShift, h]

section Integer
variable {x y : Λ → σ → ℤ} {ℓ : ℕ}
variable {I : Bool → Finset (σ →₀ ℕ)}

theorem coupled_shift_congr (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ]) (ht : j+b ≤ J+1)
    (f : MvPolynomial σ ℤ) (T J₀ : ℕ) (w : V → MvPolynomial σ ℤ)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : Row I) :
    (coupled I f T J₀ j x w false l m v v' i - coupled I f T J₀ j x w true l m v v' i) ≡
      (∑ a : Mon σ J, (coupled I f T J₀ J y w false l a v v' i -
        coupled I f T J₀ J y w true l a v v' i) * columnShift J j (x l) (y l) a m)
          [ZMOD ((ℓ:ℤ)^b)] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact jetProbe_diff_shift_dvd
    (fun l i => Int.modEq_iff_dvd.mp (hxy l i).symm) ht w
    (fun _ => row I f T J₀ false) (fun _ => row I f T J₀ true) l m v v' i

theorem probe_shift_congr (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ]) (ht : j+b ≤ J+1)
    (f : MvPolynomial σ ℤ) (T J₀ : ℕ) (l : Λ) (m : Mon σ j) (i : Row I) :
    (probe j I (factor f T J₀) (x l) false i m - probe j I (factor f T J₀) (x l) true i m) ≡
      (∑ a : Mon σ J, (probe J I (factor f T J₀) (y l) false i a -
        probe J I (factor f T J₀) (y l) true i a) * columnShift J j (x l) (y l) a m)
          [ZMOD ((ℓ:ℤ)^b)] := by
  simpa only [ordinary] using coupled_shift_congr hxy ht f T J₀
    (fun _ : Unit => 1) l m () () i

end Integer

end Consecutive.IntegerProbe
end
end
end FileCRTMultiorder

-- Runs.CRTMatching
section FileCRTMatching
section
noncomputable section
namespace Consecutive.IntegerProbe
open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {P : ProbeParameters} {K : Type} [Field K] {T J j : ℕ}
variable {σ V H O : Type}
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}

section IntegralMap
variable [NumberField K] [Fintype O]
variable {G : Readout.Tags P O V (𝓞 K)} {S : Readout.Rows P H O (𝓞 K)}

theorem abv_dvd (w : FinPlace K) {ℓ b : ℕ} {x : 𝓞 K} (h : (ℓ : 𝓞 K)^b ∣ x) :
    w.abv (x : K) ≤ w.abv ((ℓ:K)^b) := by
  obtain ⟨a, rfl⟩ := h
  change w.abv (Readout.coefficient ((ℓ:𝓞 K)^b * a)) ≤ _
  rw [map_mul, map_pow, map_natCast, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one a)

theorem matches_integral
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∃ A : P.Target → O → O → 𝓞 K, ∀ l o v v' r, (ℓ : 𝓞 K)^(P.prec T) ∣
        (Readout.delta G S P.star l o v v' r -
          ∑ n, Readout.delta G S i.val l n v v' r * A l o n)) :
    Readout.Matches P T E primes G S := by
  intro ℓ hℓ w
  obtain ⟨i,he,A,ha⟩ := h ℓ hℓ w
  refine ⟨i,he,fun l o n => (A l o n:K),fun l o v v' r => ?_⟩
  have hh := abv_dvd w.val (ha l o v v' r)
  change w.val.abv (Readout.coefficient (_ - ∑ n,
    Readout.delta G S i.val l n v v' r * A l o n)) ≤ _ at hh
  rw [map_sub, map_sum] at hh
  simp only [map_mul] at hh
  exact hh

end IntegralMap

section Moving
variable [Fintype σ]
variable {x : P.I × P.Target → σ → ℤ}
variable {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {tag : V → MvPolynomial σ ℤ}
variable {G : Readout.Tags P (Mon σ J) V (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}

def OnGrid (j : ℕ) (G : Readout.Tags P (Mon σ J) V (𝓞 K))
    (S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K))
    (f : MvPolynomial σ ℤ) (T : ℕ)
    (x : P.I × P.Target → σ → ℤ) (tag : V → MvPolynomial σ ℤ) : Prop :=
  ∀ i a l o u v r, Readout.probe G S i a l o u v r =
    if i = P.star ∧ j < o.val.degree then 0
    else (coupled I f T J J (fun t => x (i,t)) tag a l o u v r : 𝓞 K)

theorem OnGrid.target (hg : OnGrid j G S f T x tag) (a : Bool)
    (l : P.Target) (o : Mon σ J) (u v : V) (r : Row I) :
    Readout.probe G S P.star a l o u v r =
      (↑(pad J (coupled I f T J j (fun t => x (P.star,t)) tag a) l o u v r) : 𝓞 K) := by
  rw [hg, pad]
  by_cases h : o.val.degree ≤ j
  · rw [dite_eq_left h, ite_eq_right (fun e => h.not_gt e.2)]
    rfl
  · rw [dite_eq_right h, ite_eq_left ⟨rfl,lt_of_not_ge h⟩, Int.cast_zero]

theorem OnGrid.helper (hg : OnGrid j G S f T x tag) (i : Readout.Helpers P) (a : Bool)
    (l : P.Target) (o : Mon σ J) (u v : V) (r : Row I) :
    Readout.probe G S i.val a l o u v r =
      (coupled I f T J J (fun t => x (i.val,t)) tag a l o u v r : 𝓞 K) := by
  rw [hg, ite_eq_right (fun e => i.property e.1)]

theorem OnGrid.matches [NumberField K] (hg : OnGrid j G S f T x tag)
    (ht : j + P.prec T ≤ J+1)
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∀ l k, x (P.star,l) k ≡ x (i.val,l) k [ZMOD ℓ]) :
    Readout.Matches P T E primes G S := by
  refine matches_integral ?_
  intro ℓ hℓ w
  obtain ⟨i,he,hx⟩ := h ℓ hℓ w
  refine ⟨i, he, fun l o n => (↑(paddedShift J j (x (P.star,l)) (x (i.val,l)) n o) : 𝓞 K),
    fun l o u v r => ?_⟩
  have hd := pad_shift_dvd (x := fun t => x (P.star,t)) (y := fun t => x (i.val,t))
    (fun t k => Int.modEq_iff_dvd.mp (hx t k).symm) ht tag
    (fun _ => row I f T J false) (fun _ => row I f T J true) l o u v r
  have hmap := map_dvd (Int.castRingHom (𝓞 K)) hd
  simp only [Readout.delta, Pi.sub_apply, hg.target, hg.helper i, coupled]
  simpa only [map_pow, map_sub, map_sum, map_mul, map_natCast, Int.coe_castRingHom] using hmap

end Moving

end Consecutive.IntegerProbe
end
end
end FileCRTMatching
