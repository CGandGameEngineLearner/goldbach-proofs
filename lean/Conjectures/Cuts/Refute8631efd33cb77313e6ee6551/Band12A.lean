import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band11
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section SieveDecay. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveRadical

namespace FiveCycle.SieveDecay

set_option maxHeartbeats 600000 in
theorem local_le (p : ℕ) (hp : 17 ≤ p) :
    SieveScreen.density p + (p : ℝ) ^ (-89/100 : ℝ) ≤ (p : ℝ) ^ (-1/4 : ℝ) := by
  let x : ℝ := p
  have hx : 17 ≤ x := by
    change (17 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h16 : (16 : ℝ) ≤ x := by linarith
  have hQuarter : (2 : ℝ) ≤ x ^ (1/4 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ)^4) ^ (1/4 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ = (16 : ℝ) ^ (1/4 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hHalf : (4 : ℝ) ≤ x ^ (1/2 : ℝ) := by
    calc
      (4 : ℝ) = ((4 : ℝ)^2) ^ (1/2 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      _ = (16 : ℝ) ^ (1/2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hDensity : SieveScreen.density p ≤ (3/4 : ℝ) * x ^ (-1/2 : ℝ) := by
    calc
      SieveScreen.density p ≤ 3 / x := by
        change 2 / (x - 1) ≤ 3 / x
        apply (div_le_div_iff₀ (by linarith : 0 < x - 1) hx0).2
        linarith
      _ = (3/4 : ℝ) * (4 * x ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
      _ ≤ (3/4 : ℝ) * (x ^ (1/2 : ℝ) * x ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hx0.le _)) (by norm_num)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hProb : x ^ (-89/100 : ℝ) ≤ x ^ (-1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  change SieveScreen.density p + x ^ (-89/100 : ℝ) ≤ x ^ (-1/4 : ℝ)
  calc
    _ ≤ (3/4 : ℝ) * x ^ (-1/2 : ℝ) + x ^ (-1/2 : ℝ) := add_le_add hDensity hProb
    _ ≤ 2 * x ^ (-1/2 : ℝ) := by linarith [Real.rpow_nonneg hx0.le (-1/2 : ℝ)]
    _ ≤ x ^ (1/4 : ℝ) * x ^ (-1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right hQuarter (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

set_option maxHeartbeats 600000 in
theorem modulus_le (D n : ℕ) (hD : 0 < D) (hn : 0 < n)
    (h : n ≤ D * modulus (required D n)^2) :
    (modulus (required D n) : ℝ) ^ (-1/4 : ℝ) ≤ ((D : ℝ) / n) ^ (1/8 : ℝ) := by
  let m := modulus (required D n)
  have hm : 0 < m := Finset.prod_pos fun p hp => (prime D n p hp).pos
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDiv : (n : ℝ) / D ≤ (m : ℝ)^2 := by
    apply (div_le_iff₀ hD').2
    rw [mul_comm]
    exact_mod_cast h
  change (m : ℝ) ^ (-1/4 : ℝ) ≤ ((D : ℝ) / n) ^ (1/8 : ℝ)
  calc
    _ = ((m : ℝ)^2) ^ (-1/8 : ℝ) := by
      rw [← Real.rpow_natCast_mul hm']
      norm_num
    _ ≤ ((n : ℝ) / D) ^ (-1/8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hn' hD') hDiv (by norm_num)
    _ = _ := by
      rw [show (-1/8 : ℝ) = -(1/8) by norm_num,
        Real.rpow_neg_eq_inv_rpow, inv_div]

set_option maxHeartbeats 600000 in
theorem product_le (D n : ℕ) (hD : 0 < D) (hn : 0 < n)
    (hd : SievePaid.small ∣ D) (h : n ≤ D * modulus (required D n)^2) :
    (∏ p ∈ required D n, (SieveScreen.density p + (p : ℝ) ^ (-89/100 : ℝ))) ≤
      ((D : ℝ) / n) ^ (1/8 : ℝ) := by
  calc
    _ ≤ ∏ p ∈ required D n, (p : ℝ) ^ (-1/4 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have h17 : (17 : ℝ) ≤ p := by exact_mod_cast large hd hp
        exact add_nonneg (div_nonneg (by norm_num) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact fun p hp => local_le p (large hd hp)
    _ = (modulus (required D n) : ℝ) ^ (-1/4 : ℝ) := by
      rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), modulus, Nat.cast_prod]
    _ ≤ _ := modulus_le D n hD hn h

end FiveCycle.SieveDecay
end

/- Upstream section SieveAverage. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveRadical FiveCycle.SieveEnvelope FiveCycle.MasterBernoulli
open FiveCycle.MasterAverage FiveCycle.HitDesign

namespace FiveCycle.SieveAverage

set_option maxHeartbeats 600000 in
def feasible (D n : ℕ) := 0 < n ∧ n ≤ D * modulus (required D n)^2

variable {ι β : Type*} [Fintype ι] {d D n : ℕ} (G : Pool ι d)

set_option maxHeartbeats 600000 in
theorem expected (hd : SievePaid.small ∣ D) (hD : 0 < D) (hn : feasible D n) :
    expectation G.S G.p (cost D n) ≤ ((D:ℝ)/n)^(1/8:ℝ) := by
  let R := required D n
  have hp (W) (hw : W ∈ R.powerset) : 0 < modulus W :=
    Finset.prod_pos fun p h => (prime D n p (Finset.mem_powerset.mp hw h)).pos
  have hu (W) (_ : W ∈ R.powerset) : 0 ≤ g (R \ W) := pos D n W
  have hh := SieveRisk.expected G R.powerset modulus (fun W => g (R \ W)) hp hu
  rw [SieveReach.mean_eq] at hh
  refine le_trans ?_ (hh.trans (SieveDecay.product_le D n hD hn.1 hd hn.2))
  refine Finset.sum_le_sum fun S hs => ?_
  exact mul_le_mul_of_nonneg_left (SieveReach.dominate D n S) (positive G.prob S hs)

set_option maxHeartbeats 600000 in
noncomputable def totalCost (D : ℕ) (I : Finset β) (f : β → ℕ)
    (u : β → ℝ) (S : Finset ℕ) :=
  ∑ i ∈ I, cost D (f i) S * u i

set_option maxHeartbeats 600000 in
noncomputable def budget (D : ℕ) (I : Finset β) (f : β → ℕ) (u : β → ℝ) :=
  ∑ i ∈ I, ((D:ℝ)/(f i))^(1/8:ℝ) * u i

variable (I : Finset β) (f : β → ℕ) (u : β → ℝ)

set_option maxHeartbeats 600000 in
theorem average (hd : SievePaid.small ∣ D) (hD : 0 < D)
    (hf : ∀ i ∈ I, feasible D (f i)) (hu : ∀ i ∈ I, 0 ≤ u i) :
    expectation G.S G.p (totalCost D I f u) ≤ budget D I f u := by
  unfold expectation totalCost budget
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (expected G hd hD (hf i hi)) (hu i hi))
  rw [expectation,Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm)

set_option maxHeartbeats 600000 in
theorem simultaneous {γ : Type*} (B : Finset γ) (v : γ → ℕ) (Z : ℝ)
    (hd : SievePaid.small ∣ D) (hD : 0 < D)
    (hf : ∀ i ∈ I, feasible D (f i)) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hv : ∀ j ∈ B, feasible D (v j)) (hz : 0 ≤ Z)
    (hm : budget D I f u + budget D B v (fun _ => Z) ≤ 1/100)
    (keep : Finset ℕ → Prop)
    (h : ∀ S ⊆ G.S, totalCost D I f u S < 1 →
      (∀ j ∈ B, Z * cost D (v j) S < 1) → keep S) :
    99/100 ≤ chance G.S G.p keep := by
  let a := totalCost D I f u
  let b := totalCost D B v (fun _ => Z)
  have hp (S) : 0 ≤ a S :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pos _ _ _) (hu i hi)
  have hn (S) (j) (_ : j ∈ B) : 0 ≤ cost D (v j) S * Z := mul_nonneg (pos _ _ _) hz
  have hb (S) : 0 ≤ b S := Finset.sum_nonneg (hn S)
  have hmean : expectation G.S G.p (fun S => a S + b S) ≤ 1 / 100 := by
    refine le_trans ?_ ((add_le_add (average G I f u hd hD hf hu)
      (average G B v (fun _ => Z) hd hD hv (fun _ _ => hz))).trans hm)
    simp only [expectation,mul_add,Finset.sum_add_distrib,a,b,le_refl]
  have hu' : chance G.S G.p (fun _ => True) = 1 := by
    simpa [chance] using total G.S G.p
  have hh (S) (hs : S ∈ G.S.powerset) (he : a S + b S < 1) : keep S := by
    refine h S (Finset.mem_powerset.mp hs) ((le_add_of_nonneg_right (hb S)).trans_lt he) ?_
    intro j hj
    rw [mul_comm]
    exact (Finset.single_le_sum (hn S) hj).trans_lt ((le_add_of_nonneg_left (hp S)).trans_lt he)
  have hres := HitRisk.restrict G.prob (fun _ => True) keep (fun S => a S + b S)
    (fun S _ => add_nonneg (hp S) (hb S)) zero_lt_one hh
  rw [hu',div_one,show (fun S => True ∧ keep S) = keep by funext; simp] at hres
  linarith only [hmean,hres]

end FiveCycle.SieveAverage
end

/- Upstream section SieveSpectral. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveMain FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveRadical FiveCycle.SieveEnvelope FiveCycle.SievePrimitive FiveCycle.SieveAverage

namespace FiveCycle.SieveSpectral

variable {Q S T B : Finset ℕ} {D d P z M : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {e : ℝ} {except : Packet → Prop}

set_option maxHeartbeats 600000 in
def Upper (T : Finset ℕ) (w : ℕ → ℝ) (M : ℕ) (I : Finset Packet) (u : Packet → ℝ)
    (e : ℝ) (except : Packet → Prop) :=
  ∀ i : Packet, 1 < i.1 → i.1 ∣ M → i.2.IsPrimitive → ¬except i →
    ‖SievePrimitive.sum T w i‖ ≤ SieveBound.charge I u i + e

set_option maxHeartbeats 600000 in
def RawBound (T : Finset ℕ) (w : ℕ → ℝ) (D N : ℕ) (I : Finset Packet)
    (u : Packet → ℝ) (B : Finset ℕ) (e : ℝ) (except : Packet → Prop) :=
  ∀ i : Packet, 1 < i.1 → feasible D i.1 → i.1 ≤ N → i.2.IsPrimitive → ¬except i →
    i.1 ∉ B → ‖SievePrimitive.sum T w i‖ ≤ SieveBound.charge I u i + e

set_option maxHeartbeats 600000 in
theorem upper {W : Finset ℕ} {N : ℕ}
    (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (hd : ∀ p ∈ Q, ¬p ∣ D) (hw : ∀ p ∈ W, ¬p ∣ D)
    (hD : 0 < D) (hN : D * modulus Q * modulus W ≤ N)
    (hm : modulus W ≤ M ∨ W ⊆ S) (hM : 1 ≤ M)
    (hb : ∀ n ∈ B, M * cost D n S < 1)
    (h : RawBound T w D N I u B e except) :
    Upper T w (D * modulus Q * modulus W) I u e except := by
  intro i hi hdiv hp he
  have hn := lt_trans Nat.zero_lt_one hi
  have hl := size hQ hW hd hw hn hD hdiv
  have hh := Nat.le_of_dvd (mul_pos (mul_pos hD
    (Finset.prod_pos fun p hv => (hQ p hv).pos))
    (Finset.prod_pos fun p hv => (hW p hv).pos)) hdiv
  refine h i hi ⟨hn,hl⟩ (hh.trans hN) hp he ?_
  intro hbad
  apply not_le.mpr (hb _ hbad)
  rcases hm with hm | hm
  · exact SieveReach.charge hQ hW hs hdiv hm
  · have hh' : required D i.fst \ S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp' => ?_
      exact (Finset.mem_sdiff.mp hp').2 (hm (missing hQ hW hs hdiv hp'))
    simpa [cost,g,hh'] using (show (1:ℝ) ≤ M by exact_mod_cast hM)

set_option maxHeartbeats 600000 in
theorem tail_le (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D : ℕ) (hu : ∀ i ∈ I, 0 ≤ u i) :
    tail (indices (primes d P z Q) z) Q D I u ≤
      (factor z + S.card) * totalCost D I Sigma.fst u S := by
  rw [expand,totalCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,mul_comm (factor z + _)]
  exact mul_le_mul_of_nonneg_right (envelope hQ hs hd hz P D i.1) (hu i hi)

set_option maxHeartbeats 600000 in
theorem tail_scale (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D : ℕ) (hu : ∀ i ∈ I, 0 ≤ u i) {K : ℕ} (hk : S.card ≤ K)
    {t : ℝ} (ht : 0 < t)
    (hc : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S < 1) :
    tail (indices (primes d P z Q) z) Q D I u ≤ t := by
  refine (tail_le hQ hs hd hz P D hu).trans ?_
  have hn : 0 ≤ totalCost D I Sigma.fst u S :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pos _ _ _) (hu i hi)
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hk)) hn).trans ?_
  have he : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S =
      ((factor z + K) * totalCost D I Sigma.fst u S) / t := by
    simp only [totalCost,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,div_lt_iff₀ ht,one_mul] at hc
  exact hc.le

end FiveCycle.SieveSpectral
end

/- Upstream section SieveProject. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveSpectral FiveCycle.SievePrimitive FiveCycle.SieveFourier FiveCycle.SieveBound

namespace FiveCycle.SieveProject

set_option maxHeartbeats 560000 in
def Projects (T : Finset ℕ) (w : ℕ → ℝ) (M h : ℕ) (except : Packet → Prop)
    (δ v : ℝ) : Prop :=
  ∃ (V : Type) (_ : CommGroup V) (_ : Fintype V)
      (π : (ZMod M)ˣ →* V) (b : ℕ → V) (C : Finset V),
    Function.Surjective π ∧
    (∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a) ∧
    (∀ χ, except (key π χ) → target C χ = 0) ∧ C.card = h ∧
    Fintype.card V * δ = (C.card : ℝ) ∧ count T w b C = v

variable {T : Finset ℕ} {w : ℕ → ℝ} {M h : ℕ} {except : Packet → Prop} {δ v e : ℝ}
    {I : Finset Packet} {u : Packet → ℝ}

set_option maxHeartbeats 560000 in
theorem error [NeZero M] (hp : Projects T w M h except δ v)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (hf : Upper T w M I u e except) :
    |v - δ * (∑ i ∈ T, w i)| ≤ δ * fee I u M + h * e := by
  obtain ⟨V,hV,hfV,π,b,C,hs,hb,hz,rfl,hd,rfl⟩ := hp
  exact estimate π I u hs hu he T w b C hb except hz hf hd

set_option maxHeartbeats 560000 in
theorem upper [NeZero M] (hw : ∀ a ∈ T, 0 ≤ w a) (hd : 0 ≤ δ)
    (hp : v = 0 ∨ ∃ α, α ≤ δ ∧ Projects T w M h except α v)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (hf : Upper T w M I u e except) :
    v ≤ δ * ((∑ i ∈ T, w i) + fee I u M) + h * e := by
  have hn := add_nonneg (Finset.sum_nonneg hw) (show 0 ≤ fee I u M from
    Finset.sum_nonneg fun _ hi => hu _ (Finset.mem_filter.mp hi).1)
  rcases hp with rfl | ⟨α,ha,hp⟩
  · exact add_nonneg (mul_nonneg hd hn) (by positivity)
  have hh := (abs_le.mp (error hp hu he hf)).2
  exact le_trans (by linarith only [hh] :
    v ≤ α * ((∑ i ∈ T, w i) + fee I u M) + h * e)
    (add_le_add (mul_le_mul_of_nonneg_right ha hn) le_rfl)

end FiveCycle.SieveProject
end

/- Upstream section SieveTransition. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveSubtract FiveCycle.SieveMain FiveCycle.SieveEnvelope FiveCycle.ShortCount
open FiveCycle.SieveSpectral FiveCycle.SievePrimitive FiveCycle.SieveAverage FiveCycle.SieveProject

namespace FiveCycle.SieveTransition

variable {Q S T B : Finset ℕ} {D d P z N h K : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w v : ℕ → ℝ} {e c t : ℝ} {except : Packet → Prop}

set_option maxHeartbeats 650000 in
structure Shape (T Q : Finset ℕ) (D d P z h : ℕ) (w v : ℕ → ℝ)
    (except : Packet → Prop) (c : ℝ) : Prop where
  pos : 0 ≤ c
  main : ∀ W ∈ indices (primes d P z Q) z,
    Projects T w (D * modulus Q * modulus W) h except (c * g W) (price T v hits W)
  lift : ∀ r ∈ Q, liftPrice T v r = 0 ∨
    ∃ α, α ≤ c * (1/(r:ℝ)) ∧ Projects T w (D * modulus Q * r) h except α (liftPrice T v r)

set_option maxHeartbeats 650000 in
structure Frame (Q : Finset ℕ) (D d P z N : ℕ) : Prop where
  pos : 0 < D
  prime : Primes Q
  paid : ∀ p ∈ Q, ¬p ∣ D
  off : ∀ p ∈ primes d P z Q, ¬p ∣ D
  size : D * modulus Q * z^441 ≤ N
  small : ∀ r ∈ Q, D * modulus Q * r ≤ N

set_option maxHeartbeats 650000 in
theorem loss_le (hf : Frame Q D d P z N) (hs : Q ⊆ S) (hk : S.card ≤ K)
    (hd : SievePaid.small ∣ d) (hz : 1 < z) (hw : ∀ a ∈ T, 0 ≤ w a)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e)
    (hp : Shape T Q D d P z h w v except c) (hr : RawBound T w D N I u B e except)
    (ht : 0 < t)
    (hc : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S < 1)
    (hb : ∀ n ∈ B, (↑(z^441 : ℕ) : ℝ) * cost D n S < 1) :
    loss T Q d P z v (c * ∑ a ∈ T, w a) ≤
      c * (t + (∑ a ∈ T, w a) * invSum Q) +
        ((indices (primes d P z Q) z).card + (Q.card:ℝ)) * (h * e) := by
  have hq : 0 < D * modulus Q :=
    mul_pos hf.pos (Finset.prod_pos fun i hi => (hf.prime i hi).pos)
  have hZ : 1 ≤ z^441 := by
    have : 0 < z := by omega
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ this.ne')
  refine le_trans (bound _ rfl ?_ ?_) (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (tail_scale hf.prime hs hd hz P D hu hk ht hc) le_rfl) hp.pos) le_rfl)
  · intro W hW
    obtain ⟨hw',hl⟩ := Finset.mem_filter.mp hW
    have hsub := Finset.mem_powerset.mp hw'
    have hpr : Primes W := fun i hi => (Finset.mem_filter.mp (hsub hi)).2.1
    letI : NeZero (D * modulus Q * modulus W) :=
      ⟨(mul_pos hq (Finset.prod_pos fun i hi => (hpr i hi).pos)).ne'⟩
    exact error (hp.main W hW) hu he (SieveSpectral.upper hf.prime hpr hs hf.paid
      (fun p h => hf.off p (hsub h)) hf.pos
      ((Nat.mul_le_mul_left _ hl).trans hf.size) (Or.inl hl) hZ hb hr)
  · intro r hr'
    letI : NeZero (D * modulus Q * r) := ⟨(mul_pos hq (hf.prime r hr').pos).ne'⟩
    apply SieveProject.upper hw (mul_nonneg hp.pos (by positivity)) (hp.lift r hr') hu he
    have hpr : Primes {r} := by simpa [Primes] using hf.prime r hr'
    have hsub : ({r} : Finset ℕ) ⊆ Q := Finset.singleton_subset_iff.mpr hr'
    have hN : D * modulus Q * modulus {r} ≤ N := by simpa [modulus] using hf.small r hr'
    simpa [modulus] using SieveSpectral.upper hf.prime hpr hs hf.paid
      (fun p h => hf.paid p (hsub h)) hf.pos hN (Or.inr (hsub.trans hs)) hZ hb hr

end FiveCycle.SieveTransition
end

/- Upstream section SieveSupply. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveMain FiveCycle.SieveEnvelope FiveCycle.SieveSample FiveCycle.HitDesign
open FiveCycle.SieveSpectral FiveCycle.SievePrimitive FiveCycle.SieveAverage FiveCycle.SieveTransition
open FiveCycle.NeighbourFullNeighbours FiveCycle.SieveCoset FiveCycle.SieveLift FiveCycle.MasterAverage

namespace FiveCycle.SieveSupply

set_option maxHeartbeats 650000 in
def Geometry (T Q : Finset ℕ) (D d P z N h E A L n Y : ℕ) (w v : ℕ → ℝ)
    (except : Packet → Prop) (t e K : ℝ) :=
  Frame Q D d P z N ∧
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod (modulus Q))ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} →
    ∀ x : (ZMod (modulus Q))ˣ, ∃ c : ℝ,
      Shape T Q D d P z h w (weight v b d A H x) except c ∧
      K * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ (c * ∑ a ∈ T, w a) / (4 * factor z) ∧
      c * (t + (∑ a ∈ T, w a) * invSum Q) +
        ((indices (primes d P z Q) z).card + (Q.card:ℝ)) * (h * e) ≤
          (c * ∑ a ∈ T, w a) / (4 * factor z)

variable {ι : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)
    {T B : Finset ℕ} {D P z N h E A L n Y : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w v : ℕ → ℝ} {e t K : ℝ} {except : Packet → Prop}

set_option maxHeartbeats 650000 in
theorem supply (hd : SievePaid.small ∣ d) (hz : 1 < z)
    (hD : 0 < D) (hdiv : SievePaid.small ∣ D)
    (hw : ∀ a ∈ T, 0 ≤ w a) (hv : Raw T P v K)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (ht : 0 < t)
    (hi : ∀ i ∈ I, feasible D i.1) (hb : ∀ j ∈ B, feasible D j)
    (hr : RawBound T w D N I u B e except)
    (hm : budget D I Sigma.fst (fun i => (factor z + G.K) / t * u i) +
      budget D B id (fun _ => (↑(z^441 : ℕ) : ℝ)) ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Geometry T Q D d P z N h E A L n Y w v except t e K) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine simultaneous G I Sigma.fst (fun i => (factor z + G.K) / t * u i)
    B id (↑(z^441 : ℕ) : ℝ) hdiv hD hi ?_ hb (by positivity) hm _ ?_
  · intro i h
    exact mul_nonneg (div_nonneg (add_nonneg (factor_pos hz).le
      (Nat.cast_nonneg _)) ht.le) (hu i h)
  intro S hs hc hbad hk Q hq
  obtain ⟨hf,hh⟩ := hg Q (hq.trans hs) ((Finset.card_le_card hq).trans hk)
  refine SieveLower.lists hv hf.prime hd hz ?_
  intro b hcop hres hsafe H hp hidx x
  obtain ⟨c,hshape,hsize,herr⟩ := hh b hcop hres hsafe H hp hidx x
  exact ⟨_,mul_nonneg hshape.pos (Finset.sum_nonneg hw),hsize,
    (loss_le hf hq hk hd hz hw hu he hshape hr ht hc hbad).trans herr⟩

end FiveCycle.SieveSupply
end

/- Upstream section SieveCrt. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveCrt

set_option maxHeartbeats 560000 in
abbrev U (m : ℕ) := (ZMod m)ˣ

variable {m n : ℕ} {V W : Type} [CommGroup V] [CommGroup W]

set_option maxHeartbeats 560000 in
theorem reduce {a : ℕ} (h : m ∣ n) (x : U n) (hx : (x : ZMod n) = a) :
    (ZMod.unitsMap h x : ZMod m) = a := by
  rw [ZMod.unitsMap_val,hx,ZMod.cast_natCast h]

set_option maxHeartbeats 560000 in
theorem combine [NeZero m] [NeZero n] (h : m.Coprime n) (x : U m) (y : U n) :
    ∃ z : U (m*n), ZMod.unitsMap (dvd_mul_right m n) z = x ∧
      ZMod.unitsMap (dvd_mul_left n m) z = y := by
  let a := Nat.chineseRemainder h (x : ZMod m).val (y : ZMod n).val
  have ha : ((a.val : ℕ) : ZMod m) = x :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.1).trans (ZMod.natCast_zmod_val _)
  have hb : ((a.val : ℕ) : ZMod n) = y :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.2).trans (ZMod.natCast_zmod_val _)
  have hm := (ZMod.isUnit_iff_coprime _ _).mp (ha.symm ▸ x.isUnit : IsUnit (a.val : ZMod m))
  have hn := (ZMod.isUnit_iff_coprime _ _).mp (hb.symm ▸ y.isUnit : IsUnit (a.val : ZMod n))
  let z := ZMod.unitOfCoprime a.val (hm.mul_right hn)
  have hz : (z : ZMod (m*n)) = a.val := ZMod.coe_unitOfCoprime _ _
  exact ⟨z,Units.ext ((reduce _ z hz).trans ha),Units.ext ((reduce _ z hz).trans hb)⟩

set_option maxHeartbeats 560000 in
def join (f : U m →* V) (g : U n →* W) : U (m*n) →* V × W :=
  (f.comp (ZMod.unitsMap (dvd_mul_right m n))).prod
    (g.comp (ZMod.unitsMap (dvd_mul_left n m)))

set_option maxHeartbeats 560000 in
theorem onto [NeZero m] [NeZero n] (h : m.Coprime n)
    {f : U m →* V} {g : U n →* W} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (join f g) := by
  rintro ⟨v,w⟩
  obtain ⟨x,rfl⟩ := hf v
  obtain ⟨y,rfl⟩ := hg w
  obtain ⟨z,hx,hy⟩ := combine h x y
  exact ⟨z,Prod.ext (congrArg f hx) (congrArg g hy)⟩

set_option maxHeartbeats 560000 in
def Class (m j : ℕ) (F : ℕ → Prop) : Prop :=
  ∃ (V : Type) (_ : CommGroup V) (_ : Fintype V)
      (f : U m →* V) (x : V), Function.Surjective f ∧ Fintype.card V = j ∧
    ∀ a : ℕ, 1 < a → ∀ u : U m, (u : ZMod m) = a → (f u = x ↔ F a)

set_option maxHeartbeats 560000 in
theorem product [NeZero m] [NeZero n] {F G : ℕ → Prop} {j k : ℕ}
    (h : m.Coprime n) (hf : Class m j F) (hg : Class n k G) :
    Class (m*n) (j*k) (fun a => F a ∧ G a) := by
  obtain ⟨V,hV,hv,f,x,hs,rfl,hx⟩ := hf
  obtain ⟨W,hW,hw,g,y,ht,rfl,hy⟩ := hg
  refine ⟨V × W, inferInstance, inferInstance, join f g, (x,y), onto h hs ht,
    Fintype.card_prod V W, ?_⟩
  intro a ha u hu
  rw [Prod.ext_iff]
  exact and_congr (hx a ha _ (reduce (dvd_mul_right m n) u hu))
    (hy a ha _ (reduce (dvd_mul_left n m) u hu))

set_option maxHeartbeats 560000 in
theorem paid [NeZero m] (b : ℕ) (hb : b.Coprime m) :
    Class m (Nat.totient m) (fun a => a ≡ b [MOD m]) := by
  refine ⟨U m,inferInstance,inferInstance,MonoidHom.id _,ZMod.unitOfCoprime b hb,
    Function.surjective_id, ZMod.card_units_eq_totient m, ?_⟩
  intro a _ u hu
  change u = _ ↔ _
  rw [← Units.val_inj,hu,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff]

end FiveCycle.SieveCrt
end

/- Upstream section CutoffFiber. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveCrt

namespace FiveCycle.CutoffFiber

set_option maxHeartbeats 650000 in
abbrev Grid (D L : ℕ) := Fin D → U L

variable {D L Q m : ℕ}

set_option maxHeartbeats 650000 in
theorem reduce_trans {a b c : ℕ} (h : a ∣ b) (k : b ∣ c) (x : U c) :
    ZMod.unitsMap h (ZMod.unitsMap k x) = ZMod.unitsMap (h.trans k) x :=
  DFunLike.congr_fun (ZMod.unitsMap_comp h k) _

set_option maxHeartbeats 650000 in
theorem lift [NeZero L] (hQ : Q ∣ L) (hm : m ∣ L) (hc : Q.Coprime m)
    (u : U m) : ∃ t : U L, ZMod.unitsMap hQ t = 1 ∧ ZMod.unitsMap hm t = u := by
  haveI : NeZero Q := ⟨(Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)).ne'⟩
  haveI : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos L)).ne'⟩
  obtain ⟨z,hz,hu⟩ := combine hc 1 u
  have hk := hc.mul_dvd_of_dvd_of_dvd hQ hm
  obtain ⟨t,rfl⟩ := ZMod.unitsMap_surjective hk z
  rw [reduce_trans] at hz hu
  exact ⟨t,hz,hu⟩

set_option maxHeartbeats 650000 in
def res (x : U L) := (x : ZMod L).val - 1

set_option maxHeartbeats 650000 in
theorem iff_one [NeZero L] (hl : 1 < L) (hm : m ∣ L) (x : U L) :
    m ∣ res x ↔ ZMod.unitsMap hm x = 1 := by
  haveI : Fact (1 < L) := ⟨hl⟩
  have h : 1 ≤ (x : ZMod L).val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (Units.ne_zero x))
  rw [res,← Nat.modEq_iff_dvd' h,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,
    ZMod.natCast_val,← ZMod.unitsMap_val hm x,← Units.val_inj,Units.val_one,eq_comm]

set_option maxHeartbeats 650000 in
def Local (Q : ℕ) (S : Finset (Grid D L)) (i : Fin D) : Prop :=
  ∀ x ∈ S, ∀ y : Grid D L, (∀ j, j ≠ i → y j = x j) →
    (∀ m, m ∣ Q → (m ∣ res (x i) ↔ m ∣ res (y i))) → y ∈ S

set_option maxHeartbeats 650000 in
def Stable (Q : ℕ) (S : Finset (Grid D L)) : Prop := ∀ i, Local Q S i

variable {S : Finset (Grid D L)} {i : Fin D}

set_option maxHeartbeats 650000 in
theorem Local.weaken {R : ℕ} (s : Local Q S i) (h : Q ∣ R) : Local R S i :=
  fun x hx y hy he => s x hx y hy fun m hm => he m (hm.trans h)

set_option maxHeartbeats 650000 in
private theorem fiber_le [NeZero L] (hl : 1 < L) (hQ : Q ∣ L) (hm : m ∣ L)
    (hc : Q.Coprime m) (hs : Local Q S i) (a b : U m) :
    (S.filter fun x => ZMod.unitsMap hm (x i) = a).card ≤
    (S.filter fun x => ZMod.unitsMap hm (x i) = b).card := by
  obtain ⟨t,hq,ht⟩ := lift hQ hm hc (b * a⁻¹)
  let f (x : Grid D L) := Function.update x i (t * x i)
  have he (x : Grid D L) : f x i = t * x i := Function.update_self ..
  have hn (x : Grid D L) (j) (hj : j ≠ i) : f x j = x j := Function.update_of_ne hj ..
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hs x hx _ (hn x) ?_,?_⟩
    · intro d hd
      rw [iff_one hl (hd.trans hQ),iff_one hl (hd.trans hQ),he,map_mul,
        ← reduce_trans hd hQ t,hq,map_one,one_mul]
    rw [he,map_mul,ht,ha,inv_mul_cancel_right]
  intro x _ y _ h
  funext j
  have e := congrFun h j
  by_cases hj : j = i
  · subst j
    rw [he,he] at e
    exact mul_left_cancel e
  rw [hn _ _ hj,hn _ _ hj] at e
  exact e

set_option maxHeartbeats 650000 in
theorem ratio [NeZero L] (hl : 1 < L) (hQ : Q ∣ L) (hm : m ∣ L)
    (hc : Q.Coprime m) (hs : Local Q S i) :
    ((S.filter fun x => m ∣ res (x i)).card:ℝ) = S.card / (m.totient:ℝ) := by
  haveI : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos L)).ne'⟩
  have hf (x) (_ : x ∈ S) : ZMod.unitsMap hm (x i) ∈ Finset.univ := Finset.mem_univ _
  have hn : S.card = m.totient * (S.filter fun x => m ∣ res (x i)).card := by
    conv_lhs => rw [Finset.card_eq_sum_card_fiberwise hf]
    have he (b : U m) :
        (S.filter fun x => ZMod.unitsMap hm (x i) = b).card =
        (S.filter fun x => m ∣ res (x i)).card := by
      simp_rw [iff_one hl hm]
      exact le_antisymm (fiber_le hl hQ hm hc hs b 1) (fiber_le hl hQ hm hc hs 1 b)
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,smul_eq_mul]
  have hp := Nat.totient_pos.mpr (NeZero.pos m)
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast hn.symm

end FiveCycle.CutoffFiber
end

/- Upstream section CutoffPrice. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.CutoffPrice

set_option maxHeartbeats 600000 in
private theorem half_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ)^k) = 2 * (1 - (1 / 2 : ℝ)^N) := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

set_option maxHeartbeats 600000 in
private theorem prime_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ k ∈ Finset.range N, vonMangoldt (p^(k+1)) / ((p^(k+1)).totient : ℝ)) ≤
      4 * (Real.log p / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hgeo : (∑ k ∈ Finset.range N, 1 / (p : ℝ)^k) ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ)^k := by
        apply Finset.sum_le_sum
        intro k _
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _
      _ ≤ 2 := by
        rw [half_sum]
        have : 0 ≤ (1 / 2 : ℝ)^N := by positivity
        linarith
  calc
    _ = (Real.log p / ((p : ℝ) - 1)) * ∑ k ∈ Finset.range N, 1 / (p : ℝ)^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime hp,
        Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
        Nat.cast_one, div_mul_div_comm, mul_one, mul_comm ((p : ℝ) - 1)]
    _ ≤ (Real.log p / ((p : ℝ) - 1)) * 2 :=
      mul_le_mul_of_nonneg_left hgeo (div_nonneg hlog hsub.le)
    _ ≤ 4 * (Real.log p / (p : ℝ)) := by
      have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        apply (div_le_div_iff₀ hsub hpos).2
        linarith
      have hmul := mul_le_mul_of_nonneg_left (a := 2 * Real.log (p : ℝ)) hinv
        (mul_nonneg (by norm_num) hlog)
      calc
        _ = (2 * Real.log (p : ℝ)) * (1 / ((p : ℝ) - 1)) := by ring
        _ ≤ (2 * Real.log (p : ℝ)) * (2 / (p : ℝ)) := hmul
        _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem bound {Q n : ℕ} (hQ : 0 < Q) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n) :
    (∑ m ∈ Q.divisors, vonMangoldt m / (Nat.totient m : ℝ)) ≤ 48 * (n : ℝ) := by
  let value := fun m : ℕ => vonMangoldt m / (m.totient : ℝ)
  let pairs := Q.primeFactors ×ˢ Finset.range Q
  let power := fun t : ℕ × ℕ => t.1 ^ (t.2+1)
  have hNonneg (m : ℕ) : 0 ≤ value m :=
    div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hSub : Q.divisors.filter IsPrimePow ⊆ pairs.image power := by
    intro m hm
    obtain ⟨hm, hmPow⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff m).mp hmPow
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hdiv := (Nat.mem_divisors.mp hm).1
    have hk : k < Q :=
      (Nat.lt_succ_self k).trans_le <|
        (Nat.le_of_lt (Nat.lt_pow_self (n := k+1) hp.one_lt)).trans (Nat.le_of_dvd hQ hdiv)
    apply Finset.mem_image.mpr
    refine ⟨⟨p, k⟩, Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hk⟩, rfl⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hdiv, hQ.ne'⟩
  have hInj : Set.InjOn power (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨p, k⟩ ht ⟨r, l⟩ hu heq
    have hp := (Nat.mem_primeFactors.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht)).1).1
    have hr := (Nat.mem_primeFactors.mp (Finset.mem_product.mp (Finset.mem_coe.mp hu)).1).1
    obtain ⟨ha, he⟩ := hp.pow_inj' hr (Nat.succ_ne_zero k) (Nat.succ_ne_zero l) heq
    exact Prod.ext ha (Nat.succ.inj he)
  change (∑ m ∈ Q.divisors, value m) ≤ _
  calc
    _ = ∑ m ∈ Q.divisors.filter IsPrimePow, value m := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : IsPrimePow m
      · rw [if_pos hm]
      · rw [if_neg hm]
        exact div_eq_zero_iff.mpr (Or.inl (vonMangoldt_eq_zero_iff.mpr hm))
    _ ≤ ∑ m ∈ pairs.image power, value m :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun m _ _ => hNonneg m)
    _ = ∑ p ∈ Q.primeFactors, ∑ k ∈ Finset.range Q, value (p^(k+1)) := by
      rw [Finset.sum_image hInj, Finset.sum_product]
    _ ≤ ∑ p ∈ Q.primeFactors, 4 * (vonMangoldt p / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      rw [vonMangoldt_apply_prime hp']
      exact prime_sum hp' Q
    _ ≤ 4 * ∑ m ∈ Finset.Icc 1 (2^n), vonMangoldt m / (m : ℝ) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_le, h p hp⟩
      · intro m _ _
        exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ 48 * (n : ℝ) := by
      have hdyadic := PoolDyadic.first n
      linarith

end FiveCycle.CutoffPrice
end

/- Upstream section CutoffAverage. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber ArithmeticFunction

namespace FiveCycle.CutoffAverage

variable {D L Q n : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def cost (Q : ℕ) (x : Grid D L) :=
  ∑ i, Real.log (Nat.gcd (res (x i)) Q)

set_option maxHeartbeats 650000 in
theorem nonneg (hQ : 0 < Q) (x : Grid D L) : 0 ≤ cost Q x := by
  refine Finset.sum_nonneg fun i _ => Real.log_nonneg ?_
  exact_mod_cast (Nat.gcd_pos_of_pos_right (res (x i)) hQ : 1 ≤ _)

set_option maxHeartbeats 650000 in
theorem local_sum (hQ : 0 < Q) (a : ℕ) :
    Real.log (Nat.gcd a Q) =
      ∑ m ∈ Q.divisors, if m ∣ a then vonMangoldt m else 0 := by
  have he : Q.divisors.filter (fun m => m ∣ a) = (Nat.gcd a Q).divisors := by
    ext m
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,
      hQ.ne',(Nat.gcd_pos_of_pos_right a hQ).ne',ne_eq,not_false_eq_true,and_true]
    exact and_comm
  rw [← Finset.sum_filter,he,vonMangoldt_sum]

variable [NeZero L]

set_option maxHeartbeats 650000 in
theorem mean (hl : 1 < L) (hQ : Q ∣ L) (i : Fin D) :
    (∑ x : Grid D L, Real.log (Nat.gcd (res (x i)) Q)) =
      (Fintype.card (Grid D L):ℝ) * (∑ m ∈ Q.divisors, vonMangoldt m / m.totient) := by
  have hp := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  simp_rw [local_sum hp]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := (Nat.dvd_of_mem_divisors hm).trans hQ
  have hs : Local 1 (Finset.univ : Finset (Grid D L)) i := fun _ _ _ _ _ => Finset.mem_univ _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,ratio hl (one_dvd L) hd
    (Nat.coprime_one_left m) hs,Finset.card_univ]
  ring

set_option maxHeartbeats 650000 in
theorem upper (hl : 1 < L) (hQ : Q ∣ L) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n) :
    (∑ x : Grid D L, cost Q x) ≤
      (Fintype.card (Grid D L):ℝ) * (48 * D * (n:ℝ)) := by
  unfold cost
  rw [Finset.sum_comm]
  simp_rw [mean hl hQ, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ := CutoffPrice.bound (Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)) h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg (Fintype.card (Grid D L)))) (Nat.cast_nonneg D)).trans_eq ?_
  ring

end FiveCycle.CutoffAverage
end

/- Upstream section CutoffMarkov. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber FiveCycle.CutoffAverage

namespace FiveCycle.CutoffMarkov

variable {D L Q R n A : ℕ} {S : Finset (Grid D L)}

set_option maxHeartbeats 650000 in
def cheap (A Q n : ℕ) (x : Grid D L) : Prop :=
  (A:ℝ) * cost Q x ≤ n * Real.log 2

set_option maxHeartbeats 650000 in
theorem cost_eq {x y : Grid D L} {i : Fin D} (hy : ∀ j, j ≠ i → y j = x j)
    (he : ∀ m, m ∣ Q → (m ∣ res (x i) ↔ m ∣ res (y i))) :
    cost Q y = cost Q x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    have hh : Nat.gcd (res (y i)) Q = Nat.gcd (res (x i)) Q := by
      apply Nat.dvd_antisymm
      · have hd := Nat.gcd_dvd_right (res (y i)) Q
        exact Nat.dvd_gcd ((he _ hd).mpr (Nat.gcd_dvd_left _ _)) hd
      have hd := Nat.gcd_dvd_right (res (x i)) Q
      exact Nat.dvd_gcd ((he _ hd).mp (Nat.gcd_dvd_left _ _)) hd
    rw [hh]
  rw [hy _ hj]

set_option maxHeartbeats 650000 in
theorem stable (hs : Stable Q S) (A n : ℕ) :
    Stable Q (S.filter (cheap A Q n)) := by
  intro i x hx y hy he
  obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs i x hx y hy he, ?_⟩
  rw [cheap,cost_eq hy he]
  exact hh

set_option maxHeartbeats 650000 in
theorem integer (hq : 0 < Q) {x : Grid D L} (h : cheap A Q n x) :
    (∏ i, Nat.gcd (res (x i)) Q)^A ≤ 2^n := by
  have hp (i : Fin D) : 0 < Nat.gcd (res (x i)) Q := Nat.gcd_pos_of_pos_right _ hq
  have hh : 0 < ∏ i, (Nat.gcd (res (x i)) Q:ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hp i)
  have he : (∏ i, (Nat.gcd (res (x i)) Q:ℝ))^A ≤ (2:ℝ)^n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hp i)).ne')]
    exact h
  exact_mod_cast he

set_option maxHeartbeats 650000 in
theorem half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

variable [NeZero L]

set_option maxHeartbeats 650000 in
theorem keep (hl : 1 < L) (hQ : Q ∣ L) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n)
    (hn : 0 < n) (hr : 0 < R) (S : Finset (Grid D L)) {τ : ℝ}
    (hs : 96 * (A:ℝ) * D ≤ τ * R) :
    (S.card:ℝ) - Fintype.card (Grid D L) * τ ≤
      ((S.filter (cheap A Q (n*R))).card:ℝ) := by
  let T := S.filter fun x => ¬ cheap A Q (n*R) x
  let F : ℝ := Fintype.card (Grid D L)
  have hp := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  have hsum : (T.card:ℝ) * ((n:ℝ)*R/2) ≤ F*τ*((n:ℝ)*R/2) := by
    calc
      _ = ∑ _x ∈ T, (n:ℝ)*R/2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, (A:ℝ)*cost Q x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hb := (Finset.mem_filter.mp hx).2
        unfold cheap at hb
        have hbad := not_le.mp hb
        rw [Nat.cast_mul] at hbad
        exact le_trans (by linarith only [mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ (n:ℝ)*R)] : (n:ℝ)*R/2 ≤ n*R*Real.log 2) hbad.le
      _ ≤ ∑ x : Grid D L, (A:ℝ)*cost Q x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg hp x))
      _ ≤ (A:ℝ)*(F*(48*D*(n:ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (upper hl hQ h) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hf : 0 ≤ F := Nat.cast_nonneg _
        linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ F*n)]
  have he := le_of_mul_le_mul_right hsum (by positivity)
  have hc : ((S.filter (cheap A Q (n*R))).card:ℝ) + T.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (cheap A Q (n*R))
  change (S.card:ℝ) - F*τ ≤ _
  linarith only [he,hc]

end FiveCycle.CutoffMarkov
end

/- Upstream section CutoffFresh. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber

namespace FiveCycle.CutoffFresh

variable {L Q D : ℕ} {S : Finset (Grid D L)}

set_option maxHeartbeats 650000 in
def clear (p : ℕ) (I : Finset (Fin D)) (S : Finset (Grid D L)) :=
  S.filter fun x => ∀ j ∈ I, ¬p ∣ res (x j)

set_option maxHeartbeats 650000 in
def front (P : Finset ℕ) (S : Finset (Grid D L)) :=
  S.filter fun x => ∀ p ∈ P, ∀ i, ¬p ∣ res (x i)

set_option maxHeartbeats 650000 in
theorem local_clear {p : ℕ} {I : Finset (Fin D)} {i : Fin D}
    (hs : Stable Q S) (hi : i ∉ I) : Local Q (clear p I S) i := by
  intro x hx y hy he
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs i x hx y hy he, fun j hj => ?_⟩
  rw [hy j (by rintro rfl; exact hi hj)]
  exact hp j hj

set_option maxHeartbeats 650000 in
theorem stable_front {P : Finset ℕ} (hs : Stable Q S) :
    Stable (Q * ∏ p ∈ P, p) (front P S) := by
  intro i x hx y hy he
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨(hs i).weaken (dvd_mul_right _ _) x hx y hy he, ?_⟩
  intro p h j
  by_cases hj : j = i
  · subst j
    have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) h) Q
    exact mt (he p hd).mpr (hp p h i)
  rw [hy _ hj]
  exact hp p h j

variable [NeZero L]

set_option maxHeartbeats 650000 in
theorem single (hl : 1 < L) (hQ : Q ∣ L) {p : ℕ} (hp : p ∣ L)
    (hc : Q.Coprime p) (hs : Stable Q S) (I : Finset (Fin D)) :
    ((clear p I S).card:ℝ) = S.card * (1 - 1/(p.totient:ℝ))^I.card := by
  induction I using Finset.induction_on with
  | empty => simp [clear]
  | @insert i I hi ih =>
    have he : clear p (insert i I) S = (clear p I S).filter fun x => ¬p ∣ res (x i) := by
      ext x
      simp only [clear,Finset.mem_filter,Finset.forall_mem_insert]
      tauto
    have h := Finset.card_filter_add_card_filter_not (s := clear p I S)
      (fun x => p ∣ res (x i))
    have hh := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_add,ratio hl hQ hp hc (local_clear hs hi),ih] at hh
    rw [he,Finset.card_insert_of_notMem hi,pow_succ]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 650000 in
theorem many (hl : 1 < L) (P : Finset ℕ) (hd : (Q * ∏ p ∈ P, p) ∣ L)
    (hp : ∀ p ∈ P, p.Prime ∧ Q.Coprime p) (hs : Stable Q S) :
    ((front P S).card:ℝ) = S.card * ∏ p ∈ P, (1 - 1/(p.totient:ℝ))^D := by
  induction P using Finset.induction_on with
  | empty => simp [front]
  | @insert p P h ih =>
    have he : front (insert p P) S = clear p Finset.univ (front P S) := by
      ext x
      simp only [clear,front,Finset.mem_filter,Finset.forall_mem_insert,Finset.mem_univ,
        forall_const]
      tauto
    have hh := hp p (Finset.mem_insert_self _ _)
    have ht (r) (hr : r ∈ P) := hp r (Finset.mem_insert_of_mem hr)
    have hc : (Q * ∏ r ∈ P, r).Coprime p := by
      refine hh.2.mul_left (Nat.coprime_prod_left_iff.mpr fun r hr => ?_)
      exact (Nat.coprime_primes (ht r hr).1 hh.1).mpr (by rintro rfl; exact h hr)
    rw [Finset.prod_insert h,mul_left_comm] at hd
    have hm := (dvd_mul_left _ p).trans hd
    rw [he,single hl hm ((dvd_mul_right _ _).trans hd) hc (stable_front hs),
      Finset.card_univ,Fintype.card_fin,ih hm ht,Finset.prod_insert h]
    ring

end FiveCycle.CutoffFresh
end

/- Upstream section CutoffStep. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber FiveCycle.CutoffFresh FiveCycle.CutoffMarkov FiveCycle.CutoffAverage

namespace FiveCycle.CutoffStep

variable {L Q D E A n R : ℕ} {S : Finset (Grid D L)}

set_option maxHeartbeats 650000 in
theorem exact_cost (Q E : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {x : Grid D L} (h : ∀ p ∈ P, ∀ i, ¬p ∣ res (x i)) :
    cost (Q * (∏ p ∈ P, p)^E) x = cost Q x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (res (x i)).Coprime ((∏ p ∈ P, p)^E) := by
    refine Nat.Coprime.pow_right E (Nat.coprime_prod_right_iff.mpr fun p hh => ?_)
    exact ((hp p hh).coprime_iff_not_dvd.mpr (h p hh i)).symm
  have he : Nat.gcd (res (x i)) (Q * (∏ p ∈ P, p)^E) = Nat.gcd (res (x i)) Q := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((hc.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  rw [he]

set_option maxHeartbeats 650000 in
noncomputable def gain (D R : ℕ) := Real.exp (-(96 * (D:ℝ) * R))

set_option maxHeartbeats 650000 in
theorem gain_pos (D R : ℕ) : 0 < gain D R := Real.exp_pos _

set_option maxHeartbeats 650000 in
theorem gain_le (D R : ℕ) : gain D R ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

variable [NeZero L]

set_option maxHeartbeats 650000 in
theorem step (hl : 1 < L) (P : Finset ℕ) (hd : (Q * (∏ p ∈ P, p)^E) ∣ L)
    (he : 0 < E) (hq : ∀ p ∈ Q.primeFactors, p ≤ 2^n)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n*R)) (hn : 2 ≤ n) (hr : 0 < R)
    {τ : ℝ} (ht : 96 * (A:ℝ) * D ≤ τ * R) (hs : Stable Q S) :
    ((S.filter fun x => ¬ cheap A (Q * (∏ p ∈ P, p)^E) (n*R) x).card:ℝ) ≤
      (1-gain D R)*S.card + gain D R * (Fintype.card (Grid D L)*τ) := by
  have hQ := (dvd_mul_right _ _).trans hd
  have hq' := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  have hc (p) (h : p ∈ P) : p.Prime ∧ Q.Coprime p := by
    obtain ⟨ha,hb,_⟩ := hp p h
    exact ⟨ha,(ha.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr hb) (hq p (Nat.mem_primeFactors.mpr ⟨ha,hd,hq'.ne'⟩))).symm⟩
  let T := S.filter (cheap A Q (n*R))
  let C := cheap A (Q * (∏ p ∈ P, p)^E) (n*R) (D := D) (L := L)
  have hsub : front P T ⊆ S.filter C := by
    intro x hx
    obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,ht'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    unfold C cheap
    rw [exact_cost Q E (fun p hh => (hp p hh).1) hh]
    exact ht'
  have hdiv : (Q * ∏ p ∈ P, p) ∣ L :=
    (Nat.mul_dvd_mul_left Q (dvd_pow_self _ he.ne')).trans hd
  have hkeep : (S.card:ℝ) - Fintype.card (Grid D L) * τ ≤ T.card :=
    keep hl hQ hq (by omega) hr S ht
  have htot : ((S.filter C).card:ℝ) + (S.filter fun x => ¬ C x).card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) C
  have hmass : ((S.card:ℝ) - Fintype.card (Grid D L) * τ) * gain D R ≤ (S.filter C).card := by
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
    rw [many hl P hdiv hc (stable hs A (n*R))]
    exact mul_le_mul hkeep (CutoffDiscount.lower hn P hp) (gain_pos D R).le (Nat.cast_nonneg _)
  change ((S.filter fun x => ¬ C x).card:ℝ) ≤ _
  linarith only [hmass,htot]

end FiveCycle.CutoffStep
end

/- Upstream section CutoffRec. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber FiveCycle.CutoffMarkov FiveCycle.CutoffModulus FiveCycle.CutoffStep

namespace FiveCycle.CutoffRec

set_option maxHeartbeats 850000 in
def level (b R j : ℕ) := b*R^j

variable {b R j k D A E L : ℕ}

set_option maxHeartbeats 850000 in
theorem mono (hr : 0 < R) (h : j ≤ k) : level b R j ≤ level b R k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr h)

set_option maxHeartbeats 850000 in
theorem base (hr : 0 < R) (j : ℕ) : b ≤ level b R j := by
  simpa [level] using mono (b := b) hr (Nat.zero_le j)

set_option maxHeartbeats 850000 in
theorem next_level (b R j : ℕ) : level b R (j+1) = level b R j * R := by
  rw [level,level,pow_succ,mul_assoc]

variable [NeZero L]

set_option maxHeartbeats 850000 in
noncomputable def left (D L E b R A : ℕ) [NeZero L] : ℕ → Finset (Grid D L)
  | 0 => Finset.univ
  | j+1 => (left D L E b R A j).filter fun x =>
    ¬ cheap A (modulus E (level b R (j+1))) (level b R (j+1)) x

set_option maxHeartbeats 850000 in
theorem mem_left {x : Grid D L} :
    x ∈ left D L E b R A j ↔
      ∀ k < j, ¬cheap A (modulus E (level b R (k+1))) (level b R (k+1)) x := by
  induction j with
  | zero => simp [left]
  | succ j ih =>
    rw [left,Finset.mem_filter,ih,Nat.forall_lt_succ_right]

set_option maxHeartbeats 850000 in
theorem invariant (hr : 0 < R) :
    Stable (modulus E (level b R j)) (left D L E b R A j) := by
  intro i x hx y hy he
  rw [mem_left] at hx ⊢
  intro k hk h
  have hd := divides E (mono (b := b) hr (show k+1 ≤ j from hk))
  apply hx k hk
  unfold cheap at h
  rw [cost_eq hy (fun m hm => he m (hm.trans hd))] at h
  exact h

set_option maxHeartbeats 850000 in
theorem estimate (hl : 1 < L) (hb : 2 ≤ b) (hr : 0 < R) (he : 0 < E)
    {τ : ℝ} (ht : 0 ≤ τ) (hs : 96 * (A:ℝ) * D ≤ τ * R)
    (hd : modulus E (level b R j) ∣ L) :
    ((left D L E b R A j).card:ℝ) ≤
      Fintype.card (Grid D L) * (τ + (1 - gain D R)^j) := by
  induction j with
  | zero =>
    rw [left,Finset.card_univ,pow_zero]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  | succ j ih =>
    let n := level b R j
    have hn : 2 ≤ n := hb.trans (base hr j)
    have hu : n ≤ n*R := Nat.le_mul_of_pos_right _ hr
    rw [next_level,split E hu] at hd
    rw [left,next_level,split E hu]
    have h := step hl (block n (n*R)) hd he (factors he) at_block hn hr hs
      (invariant (D := D) (A := A) (L := L) (j := j) hr)
    have hprev := ih ((dvd_mul_right _ _).trans hd)
    refine h.trans ?_
    have ht' := mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr (gain_le D R))
    rw [pow_succ]
    linarith only [ht']

end FiveCycle.CutoffRec
end

/- Upstream section CutoffMenu. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffFiber FiveCycle.CutoffMarkov FiveCycle.CutoffModulus FiveCycle.CutoffStep
open FiveCycle.CutoffRec

namespace FiveCycle.CutoffMenu

set_option maxHeartbeats 850000 in
structure Menu (J : ℕ) where
  L : ℕ
  hl : 1 < L
  n : Fin J → ℕ
  E : Fin J → ℕ
  pos : ∀ i, 0 < n i
  dvd : ∀ i, E i ∣ L
  small : ∀ i, ∀ a : ℕ, 0 < a → a ≤ 2^(n i) → a ∣ E i

variable {J D R A b : ℕ}

set_option maxHeartbeats 850000 in
instance (s : Menu J) : NeZero s.L := ⟨(show 0 < s.L by have := s.hl; omega).ne'⟩

set_option maxHeartbeats 850000 in
def bad (s : Menu J) (A : ℕ) (x : Fin D → ℕ) :=
  ∀ i, 2^(s.n i) < (∏ k, Nat.gcd (x k) (s.E i))^A

set_option maxHeartbeats 850000 in
noncomputable def exceptional (s : Menu J) (A D : ℕ) :=
  (Finset.univ : Finset (Grid D s.L)).filter fun x => bad s A (res ∘ x)

set_option maxHeartbeats 850000 in
def build (J : ℕ) (hb : 2 ≤ b) (hr : 0 < R) : Menu J where
  L := modulus (level b R J) (level b R J)
  hl := big le_rfl ((by omega : 1 ≤ b).trans (base hr J))
  n := fun i => level b R (i.val+1)
  E := fun i => modulus (level b R J) (level b R (i.val+1))
  pos := fun i => (by omega : 0 < b).trans_le (base hr _)
  dvd := fun i => divides _ (CutoffRec.mono hr i.isLt)
  small := fun i _ => covers (CutoffRec.mono hr i.isLt)

set_option maxHeartbeats 850000 in
theorem bound (J : ℕ) (hb : 2 ≤ b) (hr : 0 < R) {τ : ℝ} (ht : 0 ≤ τ)
    (hs : 96 * (A:ℝ) * D ≤ τ * R) :
    let s := build J hb hr
    ((exceptional s A D).card:ℝ) ≤
      Fintype.card (Grid D s.L) * (τ + (1 - gain D R)^J) := by
  let s := build J hb hr
  let E := level b R J
  have he : 0 < E := (by omega : 0 < b).trans_le (base hr J)
  have hd : modulus E (level b R J) ∣ s.L := dvd_rfl
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (estimate s.hl hb hr he ht hs hd)
  intro x hx
  rw [mem_left]
  intro k hk h
  exact not_lt.mpr (integer (CutoffModulus.pos _ _) h)
    ((Finset.mem_filter.mp hx).2 ⟨k,hk⟩)

set_option maxHeartbeats 850000 in
theorem exists_menu (A D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∀ u : ℕ, ∃ s : Menu J, (∀ i, u ≤ s.n i) ∧
      ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε := by
  let τ := ε/2
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (96*(A:ℝ)*D/τ)
  have hr : 0 < R := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hR)
  have hs : 96*(A:ℝ)*D ≤ τ*R := by
    rw [mul_comm τ]
    exact ((div_lt_iff₀ ht).mp hR).le
  have hg := gain_pos D R
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one ht (sub_lt_self (1:ℝ) hg)
  have hh : τ + (1-gain D R)^(j+1) ≤ ε := by
    have hu := pow_le_pow_of_le_one (sub_nonneg.mpr (gain_le D R))
      (sub_le_self 1 hg.le) (Nat.le_succ j)
    change (1-gain D R)^(j+1) ≤ _ at hu
    unfold τ at *
    linarith only [hu,hj]
  refine ⟨j+1,Nat.succ_pos _,fun u => ?_⟩
  have hb : 2 ≤ u+2 := by omega
  exact ⟨build (j+1) hb hr,fun i => (Nat.le_add_right u 2).trans (base hr (i.val+1)),
    (bound (j+1) hb hr ht.le hs).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))⟩

end FiveCycle.CutoffMenu
end

/- Upstream section CutoffKernel. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.SieveCrt FiveCycle.CutoffFiber

namespace FiveCycle.CutoffKernel

variable {J Z j : ℕ} (s : Menu J) {H : Finset ℕ}

set_option maxHeartbeats 650000 in
noncomputable def K : Option (↥H) → U s.L → ℝ
  | none, _ => 1/(s.L.totient:ℝ)
  | some r, u => if (r.val : ZMod s.L) = u then 1/(r.val:ℝ) else 0

set_option maxHeartbeats 650000 in
theorem pos (a : Option (↥H)) (u : U s.L) : 0 ≤ K s a u := by
  cases a <;> rw [K]
  · positivity
  split <;> positivity

set_option maxHeartbeats 650000 in
theorem row (h : ∀ r ∈ H, r.Prime ∧ s.L < r) (a : Option (↥H)) :
    (∑ u, K s a u) = 1/(a.elim 1 (fun r => r.val):ℕ) := by
  cases a with
  | none =>
    have ht := Nat.totient_pos.mpr (NeZero.pos s.L)
    simp only [K,Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,
      nsmul_eq_mul,Option.elim_none,Nat.cast_one]
    field_simp
  | some r =>
    obtain ⟨hp,hl⟩ := h r.val r.property
    have hc := hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr hl) (Nat.le_of_dvd (NeZero.pos s.L) hd)
    let w := ZMod.unitOfCoprime r.val hc
    have he (u : U s.L) : (r.val : ZMod s.L) = u ↔ w = u := by
      unfold w
      rw [← Units.val_inj,ZMod.coe_unitOfCoprime]
    simp [K,he]

set_option maxHeartbeats 650000 in
theorem column (hz : 1 < Z) (hl : s.L^2 ≤ Z) (j : ℕ)
    (h : ∀ r ∈ H, r.Prime ∧ Z < r ∧ r ≤ Z*2^j) (u : U s.L) :
    (∑ a : Option (↥H), K s a u) ≤
      (1 + j * (3528 / Real.log Z)) / (s.L.totient:ℝ) := by
  rw [Fintype.sum_option]
  simp only [K]
  rw [Finset.sum_coe_sort H (fun r => if (r : ZMod s.L) = u then 1/(r:ℝ) else 0),
    ← Finset.sum_filter]
  have hh (r : ℕ) (hr : r ∈ H.filter fun r : ℕ => (r : ZMod s.L) = u) :
      r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq s.L r (u : ZMod s.L).val := by
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp,hd,hu⟩ := h r hr
    exact ⟨hp,hd,hu,(ZMod.natCast_eq_natCast_iff _ _ _).mp
      (he.trans (ZMod.natCast_zmod_val _).symm)⟩
  refine le_trans (add_le_add le_rfl (PrimeBand.upper _ hz (NeZero.pos s.L) hl j hh)) ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)

set_option maxHeartbeats 650000 in
theorem compare (h : ∀ r ∈ H, r.Prime ∧ s.L < r) (a : Option (↥H)) (u : U s.L)
    (hu : K s a u ≠ 0) (i : Fin J) :
    a.elim 1 (fun r => Nat.gcd (r.val-1) (s.E i)) ≤ Nat.gcd (res u) (s.E i) := by
  have hp := Nat.pos_of_dvd_of_pos (s.dvd i) (NeZero.pos s.L)
  cases a with
  | none => exact Nat.gcd_pos_of_pos_right _ hp
  | some r =>
    rw [K] at hu
    split at hu
    · rename_i he
      have hh := (h r.val r.property).1
      have hm (m) (hd : m ∣ s.E i) (hm : m ∣ r.val-1) : m ∣ res u := by
        rw [iff_one s.hl (hd.trans (s.dvd i)),← Units.val_inj,
          reduce _ _ he.symm,Units.val_one]
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
          ((Nat.modEq_iff_dvd' hh.one_lt.le).mpr hm).symm).trans Nat.cast_one
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp)
        (Nat.dvd_gcd (hm _ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_dvd_right _ _))
    exact (hu rfl).elim

end FiveCycle.CutoffKernel
end

/- Upstream section CutoffMass. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.SieveCrt FiveCycle.CutoffFiber FiveCycle.CutoffKernel

namespace FiveCycle.CutoffMass

variable {J Z j D A : ℕ} {s : Menu J} {H V : Finset ℕ} {ε : ℝ}

set_option maxHeartbeats 850000 in
def fails (s : Menu J) (A : ℕ) (F : Finset ℕ) : Prop :=
  ∀ i, 2^(s.n i) < (∏ r ∈ F, Nat.gcd (r-1) (s.E i))^A

set_option maxHeartbeats 850000 in
theorem bound (hz : 1 < Z) (hl : s.L^2 ≤ Z) (j : ℕ)
    (h : ∀ r ∈ H, r.Prime ∧ Z < r ∧ r ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hv : ∀ v ∈ V, ∃ F ⊆ H, F.card ≤ D ∧ (∏ r ∈ F, r) = v ∧ fails s A F) :
    (∑ v ∈ V, 1/(v:ℝ)) ≤ ε * (1 + j * (3528 / Real.log Z))^D := by
  have hp (r) (hr : r ∈ H) : r.Prime ∧ s.L < r := by
    have := s.hl
    exact ⟨(h r hr).1,lt_of_le_of_lt (by nlinarith) (h r hr).2.1⟩
  have make (v : ↥V) : ∃ t : Fin D → Option (↥H),
      (∏ i, (t i).elim 1 (fun r => r.val)) = v.val ∧
      ∀ k, 2^(s.n k) < (∏ i, (t i).elim 1 (fun r => Nat.gcd (r.val-1) (s.E k)))^A := by
    obtain ⟨F,hF,hd,hv',hb⟩ := hv _ v.property
    obtain ⟨t,ht⟩ := CutoffPad.pad hF hd
    refine ⟨t,(ht id).trans hv',fun k => ?_⟩
    rw [ht (fun r => Nat.gcd (r-1) (s.E k))]
    exact hb k
  choose t ht hb using make
  have hinj : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    rw [← ht x,he,ht]
  have hbad (x : ↥V) (y : Grid D s.L) (hk : ∀ i, K s (t x i) (y i) ≠ 0) :
      y ∈ exceptional s A D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (hb x k).trans_le ?_⟩
    exact Nat.pow_le_pow_left (Finset.prod_le_prod' fun i _ =>
      CutoffKernel.compare s hp (t x i) (y i) (hk i) k) _
  have hrow (x : ↥V) : (∏ i, ∑ u, K s (t x i) u) = 1/(x.val:ℝ) := by
    simp_rw [row s hp]
    rw [Finset.prod_div_distrib,Finset.prod_const_one,← Nat.cast_prod,ht]
  have htr := CutoffTensor.transfer (K s) (CutoffKernel.pos s) t hinj
    (exceptional s A D) hbad (column s hz hl j h)
  simp_rw [hrow] at htr
  rw [Finset.sum_coe_sort V (fun v => 1/(v:ℝ))] at htr
  have ht' := Nat.totient_pos.mpr (NeZero.pos s.L)
  have hy : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz)
  refine htr.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  unfold Grid U
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card_units_eq_totient,Nat.cast_pow,div_pow]
  field_simp

end FiveCycle.CutoffMass
end
