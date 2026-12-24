import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part011
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.SieveDecay in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveRadical

namespace BPSW.SieveDecay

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

end BPSW.SieveDecay
end

/- Adapted from BPSW.SieveAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.HitDesign

namespace BPSW.SieveAverage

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

end BPSW.SieveAverage
end

/- Adapted from BPSW.SieveSpectral in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveMain BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope BPSW.SievePrimitive BPSW.SieveAverage

namespace BPSW.SieveSpectral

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

end BPSW.SieveSpectral
end

/- Adapted from BPSW.SieveProject in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveFourier BPSW.SieveBound

namespace BPSW.SieveProject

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

end BPSW.SieveProject
end

/- Adapted from BPSW.SieveTransition in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveSubtract BPSW.SieveMain BPSW.SieveEnvelope BPSW.ShortCount
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveAverage BPSW.SieveProject

namespace BPSW.SieveTransition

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

end BPSW.SieveTransition
end

/- Adapted from BPSW.SieveSupply in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.SieveEnvelope BPSW.SieveSample BPSW.HitDesign
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveAverage BPSW.SieveTransition
open BPSW.NegFifteenFullNeighbours BPSW.SieveCoset BPSW.SieveLift BPSW.MasterAverage

namespace BPSW.SieveSupply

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

end BPSW.SieveSupply
end

/- Adapted from BPSW.SieveCrt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveCrt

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

end BPSW.SieveCrt
end

/- Adapted from BPSW.CutoffFiber in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt

namespace BPSW.CutoffFiber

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

end BPSW.CutoffFiber
end

/- Adapted from BPSW.CutoffPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.CutoffPrice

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

end BPSW.CutoffPrice
end

/- Adapted from BPSW.CutoffAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber ArithmeticFunction

namespace BPSW.CutoffAverage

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

end BPSW.CutoffAverage
end

/- Adapted from BPSW.CutoffMarkov in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffAverage

namespace BPSW.CutoffMarkov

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

end BPSW.CutoffMarkov
end

/- Adapted from BPSW.CutoffFresh in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber

namespace BPSW.CutoffFresh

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

end BPSW.CutoffFresh
end

/- Adapted from BPSW.CutoffStep in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffFresh BPSW.CutoffMarkov BPSW.CutoffAverage

namespace BPSW.CutoffStep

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

end BPSW.CutoffStep
end

/- Adapted from BPSW.CutoffRec in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffMarkov BPSW.CutoffModulus BPSW.CutoffStep

namespace BPSW.CutoffRec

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

end BPSW.CutoffRec
end

/- Adapted from BPSW.CutoffMenu in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffMarkov BPSW.CutoffModulus BPSW.CutoffStep
open BPSW.CutoffRec

namespace BPSW.CutoffMenu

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

end BPSW.CutoffMenu
end

/- Adapted from BPSW.CutoffKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.SieveCrt BPSW.CutoffFiber

namespace BPSW.CutoffKernel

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

end BPSW.CutoffKernel
end

/- Adapted from BPSW.CutoffMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.SieveCrt BPSW.CutoffFiber BPSW.CutoffKernel

namespace BPSW.CutoffMass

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

end BPSW.CutoffMass
end

/- Adapted from BPSW.CutoffCarrier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffMass
open BPSW.PrimeInput BPSW.PrimeProduct BPSW.PrimeCharge BPSW.MasterCrt

namespace BPSW.CutoffCarrier

variable {J Z j D A X T B H : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
theorem tot {F : Finset ℕ} (h : Primes F) :
    modulus F ≤ 2^F.card * (modulus F).totient := by
  induction F using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p F hpf ih =>
    have hp := h _ (Finset.mem_insert_self _ _)
    have hF : Primes F := fun _ hq => h _ (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus F) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hF q hq)).mpr (by rintro rfl; exact hpf hq)
    have he : modulus (insert p F) = p * modulus F := Finset.prod_insert hpf
    rw [he,Finset.card_insert_of_notMem hpf,pow_succ',Nat.totient_mul hc,mul_mul_mul_comm]
    exact Nat.mul_le_mul (PrimeTotient.power hp.isPrimePow) (ih hF)

set_option maxHeartbeats 850000 in
def prod (Z X i : ℕ) := modulus (large Z X i)

set_option maxHeartbeats 850000 in
theorem width (h : Window u B H) (hd : H < Z^(D+1)) {i} (hi : i ∈ u.I) :
    (large Z X i).card ≤ D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z X i).card ≤ prod Z X i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h'
  exact (not_le.mpr hd) ((Nat.pow_le_pow_right hz h').trans (he.trans (cap h hi)))

set_option maxHeartbeats 850000 in
theorem fibre (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) {I : Finset ℕ} (hi : I ⊆ u.I)
    (v : ℕ) (hv : v ∈ I.image (prod Z X)) :
    ((I.filter fun i => prod Z X i = v).card:ℝ) ≤
      (fee X Y * (2:ℝ)^D) * (1/v) := by
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  let m := prod Z X i
  have hm : 0 < m := PrimeProduct.pos Z X i
  have ht := Nat.totient_pos.mpr hm
  have hu : Y ≤ (X:ℝ)/m := hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (Nat.cast_le.mpr (cap h (hi hi'))))
  refine le_trans (single (m-1) hm hy hu ?_) ?_
  · intro l hl
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
    have hh := (u.interval _ (hi hl)).1
    refine ⟨u.prime _ (hi hl),by omega,Nat.ModEq.add_right_cancel' 1 ?_⟩
    have hm' : m ∣ l+1 := by
      rw [show m = prod Z X l from he.symm]
      exact (dvd_mul_left _ _).trans (PrimeProduct.divides T Z X l)
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr hm').trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have hpr : Primes (large Z X i) := fun _ hr => (mem_high.mp (Finset.mem_inter.mp hr).2).1
  have he : (m:ℝ) ≤ (2:ℝ)^D * m.totient := by
    exact_mod_cast (tot hpr).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (width h hd (hi hi'))))
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  change fee X Y / (m.totient:ℝ) ≤ (fee X Y * (2:ℝ)^D) * (1/m)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left he hf

set_option maxHeartbeats 850000 in
noncomputable def feeAll (X D Z j : ℕ) (Y ε : ℝ) :=
  (fee X Y * (2:ℝ)^D) * (ε * (1 + j * (3528 / Real.log Z))^D)

set_option maxHeartbeats 850000 in
theorem loss (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε) :
    ((u.I.filter fun i => fails s A (large Z X i)).card:ℝ) ≤ feeAll X D Z j Y ε := by
  let I := u.I.filter fun i => fails s A (large Z X i)
  have hi : I ⊆ u.I := Finset.filter_subset _ _
  have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
  have hp (r) (hr : r ∈ high Z X) : r.Prime ∧ Z < r ∧ r ≤ Z*2^j := by
    obtain ⟨ha,hb,hc⟩ := mem_high.mp hr
    exact ⟨ha,hb,hc.trans hj⟩
  have he (i) (hh : i ∈ I) : prod Z X i ∈ I.image (prod Z X) := Finset.mem_image_of_mem _ hh
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rw [Finset.card_eq_sum_card_fiberwise he,Nat.cast_sum,feeAll]
  refine (Finset.sum_le_sum (fibre h hd hy hx hi)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (CutoffMass.bound hz hl j hp hs ?_) (by positivity)
  intro v hv
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  exact ⟨large Z X i,Finset.inter_subset_right,width h hd (hi hi'),rfl,
    (Finset.mem_filter.mp hi').2⟩

end BPSW.CutoffCarrier
end

/- Adapted from BPSW.CutoffGood in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffMass BPSW.CutoffCarrier
open BPSW.PrimeInput BPSW.PrimeProduct BPSW.MasterCrt

namespace BPSW.CutoffGood

variable {J Z j D A X T B H N : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
def good (s : Menu J) (A Z X : ℕ) (k : Fin J) (i : ℕ) : Prop :=
  (∏ r ∈ large Z X i, Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k)

set_option maxHeartbeats 850000 in
theorem best (I : Finset ℕ) (hJ : 0 < J)
    (hc : (I.filter fun i => fails s A (large Z X i)).card + J*N ≤ I.card) :
    ∃ k : Fin J, N ≤ (I.filter (good s A Z X k)).card := by
  let G (k : Fin J) := I.filter (good s A Z X k)
  let F := I.filter fun i => fails s A (large Z X i)
  have he : I ⊆ F ∪ Finset.univ.biUnion G := by
    intro i hi
    by_cases h : fails s A (large Z X i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    unfold fails at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hk⟩⟩)
  have hn : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0,hJ⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => (G j).card) hn
  have hh : J*N ≤ J*(G k).card := by
    refine Nat.le_of_add_le_add_left (hc.trans ((Finset.card_le_card he).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))))
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hk).trans_eq ?_)
    simp
  exact ⟨k,Nat.le_of_mul_le_mul_left hh hJ⟩

set_option maxHeartbeats 850000 in
theorem select (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hJ : 0 < J) (hN : 0 < N)
    (hc : feeAll X D Z j Y ε + (J:ℝ)*N ≤ u.I.card) :
    ∃ (k : Fin J) (v : Supply X T Z X), v.I ⊆ u.I ∧ N ≤ v.I.card ∧
      Window v B H ∧ ∀ i ∈ v.I, good s A Z X k i := by
  have he := (add_le_add (loss h hd hy hx hl hj hs) le_rfl).trans hc
  obtain ⟨k,hk⟩ := best (s := s) (Z := Z) (X := X) (A := A) (N := N) u.I hJ
    (by exact_mod_cast he)
  let W := u.I.filter (good s A Z X k)
  have hw : W ⊆ u.I := Finset.filter_subset _ _
  have hn : W.Nonempty := Finset.card_pos.mp (hN.trans_le hk)
  have ht (i) (hi : i ∈ W) : modulus (large Z X i) ≤ X :=
    (Nat.le_of_dvd (Nat.succ_pos i) ((dvd_mul_left _ _).trans
      (PrimeProduct.divides T Z X i))).trans (u.interval i (hw hi)).1
  exact ⟨k,restrict u hw hn ht,hw,hk,
    ⟨fun i hi => h.single i (hw hi),fun i hi => h.joint i (hw hi)⟩,
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

end BPSW.CutoffGood
end

/- Adapted from BPSW.CutoffOrder in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeInput BPSW.CutoffGood

namespace BPSW.CutoffOrder

variable {J Z X A r i : ℕ} {s : Menu J} {k : Fin J}

set_option maxHeartbeats 650000 in
theorem point (h : good s A Z X k i) (hr : r ∈ large Z X i) :
    (Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k) := by
  have he := Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L)
  have hp : 0 < ∏ q ∈ large Z X i, Nat.gcd (q-1) (s.E k) :=
    Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ he
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hp
    (Finset.dvd_prod_of_mem (fun q => Nat.gcd (q-1) (s.E k)) hr)) A).trans h

set_option maxHeartbeats 650000 in
theorem two (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    2^(r-1).factorization 2 ∣ s.E k := by
  have hn := s.pos k
  have ht := s.small k (2^(s.n k)) (by positivity) le_rfl
  by_cases hh : (r-1).factorization 2 ≤ s.n k
  · exact (pow_dvd_pow _ hh).trans ht
  have hd := (pow_dvd_pow 2 (le_of_not_ge hh)).trans (Nat.ordProj_dvd (r-1) 2)
  have hp : 0 < Nat.gcd (r-1) (s.E k) := Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L))
  have hl := (Nat.pow_le_pow_left (Nat.le_of_dvd hp (Nat.dvd_gcd hd ht)) A).trans h
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hl
  have := Nat.mul_le_mul_left (s.n k) ha
  omega

set_option maxHeartbeats 650000 in
theorem cap (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    Nat.gcd (r-1) (s.E k) ≤ 2^(s.n k / A + 1) := by
  apply le_of_not_gt
  intro hh
  have hu := (Nat.pow_lt_pow_left hh (by omega : A ≠ 0)).trans_le h
  rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hu
  exact (not_le.mpr hu) (by
    rw [add_mul,one_mul,mul_comm (s.n k / A)]
    have := Nat.div_add_mod (s.n k) A
    have := Nat.mod_lt (s.n k) (by omega : 0 < A)
    omega)

end BPSW.CutoffOrder
end

/- Adapted from BPSW.PrimeStratum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PrimeStratum

theorem select {I : Finset ℕ} (f : ℕ → ℕ) {B n R : ℕ} (hi : I.Nonempty) (hb : 1 < B)
    (hr : R < B^n) (hf : ∀ i ∈ I, 1 ≤ f i ∧ f i ≤ R) :
    ∃ U ⊆ I, U.Nonempty ∧ I.card ≤ n*U.card ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∀ i ∈ U, f i ≤ r ∧ r ≤ B*f i := by
  let A := Finset.range n
  let g (i : ℕ) := Nat.log B (f i)
  have hMaps (i : ℕ) (hiI : i ∈ I) : g i ∈ A :=
    Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow hb (Nat.ne_of_gt (hf i hiI).1)).mpr
      ((hf i hiI).2.trans_lt hr))
  obtain ⟨i₀,hi₀⟩ := hi
  have hA : A.Nonempty := ⟨g i₀, hMaps i₀ hi₀⟩
  let fibre (j : ℕ) := I.filter fun i => g i = j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image A (fun j => (fibre j).card) hA
  let U := fibre j
  have hSub : U ⊆ I := Finset.filter_subset _ _
  have hSum : (∑ k ∈ A, (fibre k).card) = I.card := by
    simpa [fibre] using
      Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))
  have hCard : I.card ≤ n*U.card := by
    calc
      _ = ∑ k ∈ A, (fibre k).card := hSum.symm
      _ ≤ ∑ _k ∈ A, U.card := Finset.sum_le_sum hj
      _ = _ := by simp [A]
  have hUne : U.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hCard
    exact (not_le_of_gt (Finset.card_pos.mpr ⟨i₀,hi₀⟩)) hCard
  let r := min R (B^(j+1))
  have hR : 1 ≤ R := (hf i₀ hi₀).1.trans (hf i₀ hi₀).2
  have hBpow : 1 ≤ B^(j+1) := pow_pos (by omega : 0 < B) _
  refine ⟨U,hSub,hUne,hCard,r,le_min hR hBpow,min_le_left _ _,?_⟩
  intro i hiU
  obtain ⟨hiI,he⟩ := Finset.mem_filter.mp hiU
  change Nat.log B (f i) = j at he
  have hl := Nat.pow_log_le_self B (Nat.ne_of_gt (hf i hiI).1)
  have hu := Nat.lt_pow_succ_log_self hb (f i)
  rw [he] at hl hu
  refine ⟨le_min (hf i hiI).2 hu.le, (min_le_right _ _).trans ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ hl

end BPSW.PrimeStratum
end

/- Adapted from BPSW.PrimePhase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw BPSW.PrimeProduct

namespace BPSW.PrimePhase

variable {X T Z A H B W k R n : ℕ} {u : Supply X T Z X}

set_option maxHeartbeats 650000 in
noncomputable def marginalRate (A B H W R : ℕ) :=
  max (1/(W * (A:ℝ))) ((R:ℝ)/(W*B*(H:ℝ)))

set_option maxHeartbeats 650000 in
structure Block (u : Supply X T Z X) (A B H W n : ℕ) where
  R : ℕ
  old : Supply X T Z R
  sub : old.I ⊆ u.I
  size : u.I.card ≤ n*old.I.card
  hp : 0 < R
  cap : R ≤ H
  top : ∀ i ∈ old.I, modulus (large Z R i) ≤ R
  v : Marginal old
  eq : v.ρ = marginalRate A B H W R
  spread : ∀ i ∈ old.I, 2^(plus Z i ∪ minus Z i).card ≤ W

set_option maxHeartbeats 650000 in
theorem lower (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hb : 1 < B)
    (hw : 0 < W) {i : ℕ} (hi : i ∈ u.I) (hr : R ≤ B * modulus (large Z X i)) :
    marginalRate A B H W R * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card := by
  have hl : (modulus (medium T Z i):ℝ) ≤ A * (T:ℝ)^(medium T Z i).card := by
    exact_mod_cast h.single i hi
  have hj : (R:ℝ) * modulus (medium T Z i) ≤
      B * (H * (T:ℝ)^(medium T Z i).card) := by
    have hu := (Nat.mul_le_mul_right (modulus (medium T Z i)) hr)
    rw [mul_assoc,mul_comm (modulus (large Z X i))] at hu
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (h.joint i hi))
  have hb' : 0 < B := by omega
  rw [marginalRate,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
    max_mul_of_nonneg _ _ (Nat.cast_nonneg _),max_le_iff]
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hj]

set_option maxHeartbeats 650000 in
theorem select (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hx : H ≤ X)
    (hb : 1 < B) (hn : H < B^n) (hk : 0 < k) (hw : 0 < W)
    (hs : (2^k)^(2^k)*X^2 ≤ W^k) :
    Nonempty (Block u A B H W n) := by
  obtain ⟨U,hU,hu,hsize,r,hr,hup,ht⟩ := PrimeStratum.select
    (fun i => modulus (large Z X i)) u.nonempty hb hn
    (fun i hi => ⟨PrimeProduct.pos _ _ _,PrimeProduct.cap h hi⟩)
  let g := PrimeProduct.restrict u hU hu (R := r) (fun i hi => (ht i hi).1)
  have hp : 0 < marginalRate A B H W r :=
    lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/(W*(A:ℝ))) (le_max_left _ _)
  let v := PrimeSpread.marginal g hk hs hp
    (fun i hi => lower h ha hh hb hw (hU hi) (ht i hi).2)
  exact ⟨⟨r,g,hU,hsize,hr,hup,fun i hi => (PrimeProduct.sub (hup.trans hx) Z i).trans
    (ht i hi).1,v,rfl,fun _ hi => PrimeSpread.width g hk hs hi⟩⟩

end BPSW.PrimePhase
end

/- Adapted from BPSW.PrimeStage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimePhase BPSW.PrimeInput BPSW.PrimeConfig

namespace BPSW.PrimeStage

variable {X T Z A B H W n : ℕ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
structure Scalars (X T Z A B H W : ℕ) where
  N : ℕ
  D : ℕ
  a : ℝ
  h : ℝ
  target : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  G : ℝ
  t : ℕ
  J : ℕ
  j : ℕ
  L : ℕ
  Q : ℕ
  Y : ℝ
  hN : 0 < N
  hA : 0 < A
  hB : 1 < B
  hH : 0 < H
  hW : 0 < W
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : H ≤ X
  hzX : Z ≤ X
  hD : H < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*H)
  pop : 93 * Real.log X ≤ 100 * Real.log ((N:ℝ)*(1/((W:ℝ)*A))/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*((W:ℝ)*B*H) ≤ (N:ℝ)
  hC : 0 < C
  ht : 0 < t
  fixed : 8*(t:ℝ)*((W:ℝ)*B*H) ≤ (N:ℝ)
  energy : PrimePair.upper X D Z Q j N (1/((W:ℝ)*A)) ((W:ℝ)/L) Y ≤ (C/16)*(N:ℝ)^2
  overlap : W*B*(H:ℝ) + (2:ℝ)^D * X * (1 + Real.log L + (W:ℝ)/L) ≤
    (G/64)*(N:ℝ)
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤
    (target/8)*((degree:ℝ)+1)

variable (d : Scalars X T Z A B H W) (b : Block u A B H W n)

set_option maxHeartbeats 850000 in
private theorem rise {n m c a t : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : n*a+t ≤ c*n^2) :
    m*a+t ≤ c*m^2 := by
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ m*(n*a+t) := by nlinarith only [mul_le_mul_of_nonneg_right hm ht]
    _ ≤ m*(c*n^2) := mul_le_mul_of_nonneg_left h (hn.le.trans hm)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg hc hn.le) (hn.le.trans hm))
      nlinarith only [hh]

set_option maxHeartbeats 850000 in
theorem low : 1/((W:ℝ)*A) ≤ b.v.ρ := by
  rw [b.eq]
  exact le_max_left _ _

set_option maxHeartbeats 850000 in
theorem quota (d : Scalars X T Z A B H W) :
    (b.R:ℝ)/b.v.ρ ≤ (W:ℝ)*B*H := by
  have hw := d.hW
  have hh := d.hH
  have hb : 0 < B := by have := d.hB; omega
  rw [div_le_iff₀ b.v.pos,mul_comm,← div_le_iff₀ (by positivity),b.eq]
  exact le_max_right _ _

set_option maxHeartbeats 850000 in
theorem energy (hn : d.N ≤ b.old.I.card) :
    PrimePair.upper X d.D Z d.Q d.j b.old.I.card b.v.ρ ((W:ℝ)/d.L) d.Y ≤
      d.C/16 * (b.old.I.card:ℝ)^2 := by
  have hw := d.hW
  have ha := d.hA
  have hc := d.hC
  have hx := d.hH.trans_le d.hX
  have h := d.energy
  unfold PrimePair.upper at h ⊢
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hp)
      (by positivity) (low b)) le_rfl) (Nat.cast_nonneg _)) le_rfl) ?_
  exact rise (Nat.cast_pos.mpr d.hN) (Nat.cast_le.mpr hn)
    (div_nonneg hc.le (by norm_num)) (by positivity) h

set_option maxHeartbeats 850000 in
theorem overlap (hn : d.N ≤ b.old.I.card) :
    (b.old.I.card:ℝ) * ((b.R:ℝ)/b.v.ρ +
      (2:ℝ)^d.D * X * (1 + Real.log d.L + (W:ℝ)/d.L)) ≤
      (d.G/64)*(b.old.I.card:ℝ)^2 := by
  have hg := d.hG
  rw [sq,mul_left_comm (d.G/64)]
  exact mul_le_mul_of_nonneg_left ((add_le_add (quota b d) le_rfl).trans
    (d.overlap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))))
    (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
noncomputable def parameters (d : Scalars X T Z A B H W) (b : Block u A B H W n)
    (hn : d.N ≤ b.old.I.card) : Parameters b.v where
  D := d.D
  a := d.a
  h := d.h
  target := d.target
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  C := d.C
  V := d.V
  G := d.G
  t := d.t
  J := d.J
  j := d.j
  L := d.L
  Q := d.Q
  H := (W:ℝ)/d.L
  Y := d.Y
  ha := d.ha
  hh := d.hh
  hG := d.hG
  hT := d.hT
  hX := b.cap.trans d.hX
  hzX := d.hzX
  cap := b.top
  hD := b.cap.trans_lt d.hD
  hJ := d.hJ
  hj := d.hj
  hL := d.hL
  hLT := d.hLT
  hQ := d.hQ
  hZ := d.hZ
  hY := d.hY
  space := by
    have hr := b.hp
    have hl := d.hL
    exact d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.cap) (Nat.cast_nonneg _)))
  tail := fun i hi => div_le_div_of_nonneg_right
    (by exact_mod_cast b.spread i hi) (Nat.cast_nonneg _)
  pop := by
    have ha := d.hA
    have hw := d.hW
    have hn' := d.hN
    exact d.pop.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hn)
        (low b) (by positivity) (Nat.cast_nonneg _)) (by norm_num))) (by norm_num))

  small := d.small
  floor := d.floor
  product := by
    have ht := d.hT
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.product.trans (Nat.cast_le.mpr hn))
  hC := d.hC
  hR := b.hp
  ht := d.ht
  fixed := by
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.fixed.trans (Nat.cast_le.mpr hn))
  energy := energy d b hn
  overlap := overlap d b hn
  large_fee := d.large_fee
  degree_bound := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

set_option maxHeartbeats 850000 in
theorem select {k : ℕ} (d : Scalars X T Z A B H W) (h : PrimeProduct.Window u A H)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n)
    (hn : n*d.N ≤ u.I.card) :
    ∃ b : Block u A B H W n, ∃ hp : d.N ≤ b.old.I.card,
      Nonempty (PoolOutput.Result (plan (parameters d b hp))) := by
  obtain ⟨b⟩ := PrimePhase.select h d.hA d.hH d.hX d.hB hh hk d.hW hw
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hp := Nat.le_of_mul_le_mul_left (hn.trans b.size) hn'
  exact ⟨b,hp,result _⟩

end BPSW.PrimeStage
end

/- Adapted from BPSW.CutoffPool in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffGood BPSW.CutoffCarrier
open BPSW.PrimeStage BPSW.PrimeProduct BPSW.PrimeInput BPSW.PrimePhase
open BPSW.PaidFamily

namespace BPSW.CutoffPool

variable {J Z n A X T B H W U : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W}

set_option maxHeartbeats 850000 in
structure Batch (u : Supply X T Z X) (s : Menu J) (d : Scalars X T Z U B H W)
    (A n : ℕ) where
  k : Fin J
  v : Supply X T Z X
  sub : v.I ⊆ u.I
  all : ∀ i ∈ v.I, good s A Z X k i
  b : Block v U B H W n
  many : d.N ≤ b.old.I.card
  result : PoolOutput.Result (PrimeConfig.plan (parameters d b many))

set_option maxHeartbeats 850000 in
theorem select {k : ℕ} {ε : ℝ} (h : Window u U H)
    (hl : s.L^2 ≤ Z) (hs : ((exceptional s A d.D).card:ℝ) ≤
      Fintype.card (Grid d.D s.L) * ε) (hJ : 0 < J)
    (hc : feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ u.I.card)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n) :
    Nonempty (Batch u s d A n) := by
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hx : d.Y ≤ (X:ℝ)/H :=
    d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr d.hH)
      (by exact_mod_cast Nat.le_mul_of_pos_left H d.hL))
  obtain ⟨i,v,hv,hm,hu,ha⟩ := CutoffGood.select h d.hD d.hY hx hl d.hj hs hJ
    (Nat.mul_pos hn d.hN) hc
  obtain ⟨b,hb,⟨q⟩⟩ := PrimeStage.select d hu hk hw hh hm
  exact ⟨⟨i,v,hv,ha,b,hb,q⟩⟩

variable (q : Batch u s d A n)

set_option maxHeartbeats 850000 in
theorem sub : q.result.o.g.W ⊆ u.I :=
  q.result.o.sub.trans (q.result.sub.trans (q.b.sub.trans q.sub))

set_option maxHeartbeats 850000 in
theorem point {r : ℕ} (hr : r ∈ q.result.f.S) :
    Nat.gcd (r-1) (s.E q.k)^A ≤ 2^(s.n q.k) := by
  obtain ⟨hp,_,i,hi,hd⟩ := q.result.f.carries r hr
  have hi' := q.b.sub (q.result.sub hi)
  have hz : r ∈ high Z q.b.R := q.result.high hr
  obtain ⟨_,hl,hu⟩ := mem_high.mp hz
  exact CutoffOrder.point (q.all i hi') (Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,hl,hu.trans (q.b.cap.trans d.hX)⟩⟩)

set_option maxHeartbeats 850000 in
theorem torsion (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    Nat.gcd (r-1) (s.E q.k) ≤ 2^(s.n q.k / A + 1) :=
  CutoffOrder.cap ha (point q (q.result.o.high hr))

set_option maxHeartbeats 850000 in
theorem two (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    2^(r-1).factorization 2 ∣ s.E q.k :=
  CutoffOrder.two ha (point q (q.result.o.high hr))

end BPSW.CutoffPool
end

/- Adapted from BPSW.CutoffPaid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffPool BPSW.PrimeStage BPSW.PrimeInput
open BPSW.PaidFamily BPSW.MasterCrt

namespace BPSW.CutoffPaid

variable {J Z n A X T B H W U P V : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W} (q : Batch u s d A n)

set_option maxHeartbeats 850000 in
def count (d : Scalars X T Z U B H W) :=
  T + 4*(2^d.J + 12*d.J*T) + d.D

set_option maxHeartbeats 850000 in
theorem size : modulusD q.result.o.g ≤ 40*X^(count d) := by
  obtain ⟨F,_,hF,hsub⟩ := q.result.paid
  have hf : F.card ≤ 4*(2^d.J + 12*d.J*T) := by
    change (F.card:ℝ) ≤ 4*((2:ℝ)^d.J+12*d.J*T) at hF
    exact_mod_cast hF
  have hl : (low T).card ≤ T := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Nat.card_Icc]
    omega
  have hm : (PoolRestrict.paid q.result.f).card ≤ T + 4*(2^d.J + 12*d.J*T) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hl hf))
  have hh : (PoolRestrict.paid q.result.o.g).card ≤ count d :=
    (Finset.card_le_card q.result.o.paid).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hm (q.result.width _ (q.result.o.sub q.result.o.old))))
  change ((supports q.result.o.g).A ∪ (supports q.result.o.g).B).card ≤ count d at hh
  rw [Finset.card_union_of_disjoint (supports q.result.o.g).disj] at hh
  have hx := (supports q.result.o.g).large
  exact (PaidModulus.size _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh))

set_option maxHeartbeats 850000 in
theorem avoids (hp : P = 1 ∨ P.Prime ∧ 5 < P)
    (h : ∀ i ∈ u.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) :
    P.Coprime (modulusD q.result.o.g) ∧ P.Coprime (modulus q.result.o.g.S) := by
  rcases hp with rfl|⟨hp,ht⟩
  · exact ⟨Nat.coprime_one_left _,Nat.coprime_one_left _⟩
  exact PaidFamily.avoids _ hp (by omega) (by omega) fun i hi =>
    (h i (sub q hi)).resolve_right (by omega)

set_option maxHeartbeats 850000 in
def lowOrder (u : Supply X T Z X) (V : ℕ) :=
  ∀ i ∈ u.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
    2^(r-1).factorization 2 ∣ V

set_option maxHeartbeats 850000 in
theorem power (ha : 2 ≤ A) (he : s.E q.k ∣ V) (hv : 0 < V) (h4 : 4 ∣ V)
    (h : lowOrder u V) :
    2^(Monoid.exponent (ZMod (modulusD q.result.o.g))ˣ).factorization 2 ∣ V := by
  refine PaidModulus.power _ hv h4 fun r hr => ?_
  rcases Finset.mem_union.mp hr with hr|hr
  · obtain ⟨ho,hp,i,hi,hd⟩ := (mem_pred _).mp hr
    exact h i (sub q hi) r hp ho ((u.smooth i (sub q hi) r hp hd).trans u.hz) (.inl hd)
  obtain ⟨ho,hp,_,i,hi,hd⟩ := (mem_succ _).mp hr
  by_cases hz : r ≤ Z
  · exact h i (sub q hi) r hp ho hz (.inr hd)
  have hi' := q.b.sub (q.result.sub (q.result.o.sub hi))
  have hr : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,lt_of_not_ge hz,u.cap i (sub q hi) r hp hd (lt_of_not_ge hz)⟩⟩
  exact (CutoffOrder.two ha (CutoffOrder.point (q.all i hi') hr)).trans he

end BPSW.CutoffPaid
end

/- Adapted from BPSW.CleanPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeCharge BPSW.PrimeInput BPSW.PoolCarrier

namespace BPSW.CleanPrice

variable {X Z P D m : ℕ} {I : Finset ℕ} {Y : ℝ}

set_option maxHeartbeats 850000 in
def either (I : Finset ℕ) (r : ℕ) := I.filter fun i => r ∣ i-1 ∨ r ∣ i+1

set_option maxHeartbeats 850000 in
def avoid (I : Finset ℕ) (P : ℕ) := if P = 1 then ∅ else either I P

set_option maxHeartbeats 850000 in
def lowBad (I : Finset ℕ) (Z m : ℕ) :=
  (progression (low Z) m).biUnion (either I)

set_option maxHeartbeats 850000 in
theorem low_price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hz : Z ≤ X) (hm : 0 < m) :
    ((lowBad I Z m).card:ℝ) ≤ 2*X*((1+Real.log X)/m) := by
  have he (r) (hr : r ∈ low Z) : 1 < r ∧ r ≤ X :=
    ⟨(mem_low.mp hr).1.one_lt,(mem_low.mp hr).2.2.trans hz⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PoolLarge.reciprocal he hm) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [← mul_div_assoc,mul_one]
  exact CleanLarge.bound (lt_trans Nat.zero_lt_one (he r (Finset.mem_filter.mp hr).1).1) h

set_option maxHeartbeats 850000 in
theorem price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hi : MasterCrt.Primes I)
    (hz : 0 < Z) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    ((avoid I P).card:ℝ) ≤ 2*(fee X Y / D) + 2*(X:ℝ)/Z := by
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rcases hp with rfl|⟨hp,ht⟩
  · rw [avoid,if_pos rfl,Finset.card_empty,Nat.cast_zero]
    positivity
  rw [avoid,if_neg hp.ne_one]
  have hP := hp.pos
  rcases le_or_gt P Z with hu|hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hY : Y ≤ (X:ℝ)/P :=
      hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Nat.cast_le.mpr hu))
    have single_le (J : Finset ℕ) (hj : J ⊆ I) (a : ℕ) (ha : ∀ i ∈ J, Nat.ModEq P i a) :
        (J.card:ℝ) ≤ fee X Y / D := by
      refine (single a hP hy hY (fun i hh =>
        ⟨hi i (hj hh),(Nat.le_succ i).trans (h i (hj hh)).2,ha i hh⟩)).trans ?_
      rw [Nat.totient_prime hp]
      exact div_le_div_of_nonneg_left hf (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (by omega))
    rw [either,Finset.filter_or,two_mul]
    refine le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add (single_le _ (Finset.filter_subset _ _) 1 ?_)
      (single_le _ (Finset.filter_subset _ _) (P-1) ?_)
    · intro i hh
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hh
      exact ((Nat.modEq_iff_dvd' (h i hh).1.le).mpr he).symm
    intro i hh
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hP]
    exact (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hh).2).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  exact le_add_of_nonneg_of_le (by positivity) ((CleanLarge.bound hP h).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hu.le)))

end BPSW.CleanPrice
end

/- Adapted from BPSW.CleanSupply in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeCharge BPSW.PrimeInput BPSW.PoolCarrier BPSW.CleanPrice
open BPSW.MasterCrt BPSW.NegFifteenFullNeighbours

namespace BPSW.CleanSupply

set_option maxHeartbeats 850000 in
structure Raw (X T Z B H : ℕ) where
  I : Finset ℕ
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  smooth : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i-1 → r ≤ T
  single : ∀ i ∈ I, modulus (medium T Z i) ≤ B * T^(medium T Z i).card
  joint : ∀ i ∈ I, modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card

variable {X T Z B H P D m k : ℕ} {Y : ℝ} (u : Raw X T Z B H)

set_option maxHeartbeats 850000 in
noncomputable def feeAll (X D Z m : ℕ) (Y : ℝ) :=
  2*(fee X Y / D) + 4*(X:ℝ)/Z + 2*X*((1+Real.log X)/m)

set_option maxHeartbeats 850000 in
noncomputable def reject (u : Raw X T Z B H) (P m : ℕ) :=
  avoid u.I P ∪ SieveSquares.bad u.I Z ∪ lowBad u.I Z m

set_option maxHeartbeats 850000 in
noncomputable def keep (u : Raw X T Z B H) (P m : ℕ) := u.I \ reject u P m

set_option maxHeartbeats 850000 in
theorem loss (hm : 0 < m) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    (u.I.card:ℝ) ≤ (keep u P m).card + feeAll X D Z m Y := by
  have hh (i) (hi : i ∈ u.I) : 1 < i ∧ i+1 ≤ X :=
    ⟨(u.prime i hi).one_lt,(u.interval i hi).1⟩
  have hz := u.ht.trans u.hz
  have hX := hz.trans u.hx
  have hs := SieveSquares.bound u.I Z (X-1) (by omega)
    (fun i hi => ⟨(hh i hi).1,by have := (hh i hi).2; omega⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ X),Nat.cast_one,sub_add_cancel] at hs
  have hu (A B : Finset ℕ) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  have he : u.I ⊆ keep u P m ∪ reject u P m := by
    intro i hi
    by_cases h : i ∈ reject u P m
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  refine (Nat.cast_le.mpr (Finset.card_le_card he)).trans ((hu _ _).trans
    (add_le_add le_rfl ?_))
  unfold reject feeAll
  exact (hu _ _).trans (add_le_add ((hu _ _).trans
    ((add_le_add (price hh u.prime (by omega) hy hx hd hp) hs).trans_eq (by ring)))
      (low_price hh u.hx hm))

set_option maxHeartbeats 850000 in
theorem conditions {i : ℕ} (hi : i ∈ keep u P (2^k)) :
    (¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) ∧
    (∀ r : ℕ, r.Prime → Z < r → ¬r^2 ∣ i+1) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
      2^(r-1).factorization 2 ∣ 2^k := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  simp only [reject,Finset.mem_union,not_or] at hn
  refine ⟨?_,?_,?_⟩
  · by_cases hp : P = 1
    · exact .inr hp
    left
    have hh := hn.1.1
    rw [avoid,if_neg hp,either,Finset.mem_filter] at hh
    exact not_or.mp fun e => hh ⟨hi,e⟩
  · intro r hr hz hd
    apply hn.1.2
    refine Finset.mem_filter.mpr ⟨hi,r,hr,hz,?_⟩
    have hl := (u.prime i hi).pos
    have he : i^2-1 = (i-1)*(i+1) := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
      have h : (l+1)^2 = l*(l+1+1)+1 := by ring
      rw [h,Nat.add_sub_cancel]
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  intro r hr ho hz hh
  apply pow_dvd_pow
  by_contra! h
  have hd : 2^k ∣ r-1 := (pow_dvd_pow 2 h.le).trans (Nat.ordProj_dvd (r-1) 2)
  exact hn.2 (Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
    ⟨mem_low.mpr ⟨hr,by have := hr.two_le; omega,hz⟩,hd⟩,Finset.mem_filter.mpr ⟨hi,hh⟩⟩)

set_option maxHeartbeats 850000 in
theorem supply (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P)
    (hc : feeAll X D Z (2^k) Y < u.I.card) :
    ∃ v : Supply X T Z X, (u.I.card:ℝ) ≤ v.I.card + feeAll X D Z (2^k) Y ∧
      PrimeProduct.Window v B H ∧ CutoffPaid.lowOrder v (2^k) ∧
      ∀ i ∈ v.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1 := by
  have hh := loss u (by positivity : 0 < (2:ℕ)^k) hy hx hd hp
  have he : (keep u P (2^k)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (by linarith only [hh,hc] :
      (0:ℝ) < (keep u P (2^k)).card))
  have hs : keep u P (2^k) ⊆ u.I := Finset.sdiff_subset
  let v : Supply X T Z X :=
    ⟨_,he,fun _ hi => u.prime _ (hs hi),fun _ hi => u.signs _ (hs hi),
      fun _ hi => u.interval _ (hs hi),u.ht,u.hz,fun _ hi => u.smooth _ (hs hi),
      fun i hi _ _ h _ => (Nat.le_of_dvd (Nat.succ_pos i) h).trans (u.interval _ (hs hi)).1,
      fun _ hi => (conditions u hi).2.1⟩
  exact ⟨v,hh,⟨fun _ hi => u.single _ (hs hi),fun _ hi => u.joint _ (hs hi)⟩,
    fun _ hi => (conditions u hi).2.2,fun _ hi => (conditions u hi).1⟩

end BPSW.CleanSupply
end

/- Adapted from BPSW.ScoreMiddle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt

namespace BPSW.ScoreMiddle

variable {T Z B i r X K H : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def toll (T B r : ℕ) := (Real.log r - Real.log T) / Real.log B

set_option maxHeartbeats 650000 in
noncomputable def total (T Z B i : ℕ) :=
  ∑ r ∈ medium T Z i, toll T B r

set_option maxHeartbeats 650000 in
theorem mem (ht : 3 ≤ T) :
    r ∈ medium T Z i ↔ r.Prime ∧ T < r ∧ r ≤ Z ∧ r ∣ i+1 := by
  simp only [medium,mid,plus,Finset.mem_inter,Finset.mem_filter,mem_low,
    Nat.mem_primeFactors,Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨⟨⟨h,_,hz⟩,hl⟩,⟨_,hd⟩,_⟩
    exact ⟨h,hl,hz,hd⟩
  rintro ⟨h,hl,hz,hd⟩
  exact ⟨⟨⟨h,by omega,hz⟩,hl⟩,⟨h,hd⟩,h,by omega,hz⟩

set_option maxHeartbeats 650000 in
theorem nonneg (ht : 3 ≤ T) (hb : 1 < B) (i Z : ℕ) : 0 ≤ total T Z B i := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hh : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb.le)
  exact Finset.sum_nonneg fun r hr => div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hp (Nat.cast_le.mpr ((mem ht).mp hr).2.1.le))) hh

set_option maxHeartbeats 650000 in
theorem single (ht : 3 ≤ T) (hb : 1 < B) (h : total T Z B i ≤ 1) :
    modulus (medium T Z i) ≤ B*T^(medium T Z i).card := by
  have hp : 0 < T := by omega
  have hl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < B)
  have hr (r) (h : r ∈ medium T Z i) : 0 < (r:ℝ) :=
    Nat.cast_pos.mpr ((mem ht).mp h).1.pos
  have he : 0 < ∏ r ∈ medium T Z i, (r:ℝ) := Finset.prod_pos hr
  rw [total] at h
  unfold toll at h
  rw [← Finset.sum_div,div_le_iff₀ hl,one_mul,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at h
  rw [modulus,← Nat.cast_le (α := ℝ),Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,
    ← Real.log_le_log_iff he (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_prod (fun r hr' => (hr r hr').ne')]
  linarith only [h]

set_option maxHeartbeats 650000 in
theorem joint (ht : 3 ≤ T) (hi : i+1 ≤ X) (hx : X ≤ H*T^K)
    (hk : K ≤ (medium T Z i).card) :
    modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card :=
  (Nat.le_of_dvd (Nat.succ_pos i) (PrimeProduct.divides T Z X i)).trans
    (hi.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))))

end BPSW.ScoreMiddle
end

/- Adapted from BPSW.ScoreSieve in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange

namespace BPSW.ScoreSieve

variable {T Z B i M z K : ℕ} {S R : Finset ℕ}

set_option maxHeartbeats 650000 in
noncomputable def hit (R : Finset ℕ) (i q : ℕ) : ℝ :=
  (if q ∣ i then 1 else 0) + (if q ∈ R ∧ q ∣ i+1 then 1/2 else 0)

set_option maxHeartbeats 650000 in
noncomputable def score (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (i : ℕ) :=
  (2:ℝ)^K * eval U (hit R i) + eval U (hit ∅ i) * ScoreMiddle.total T Z B i

set_option maxHeartbeats 650000 in
theorem range (R : Finset ℕ) (i : ℕ) (hp : Primes S) :
    ∀ q ∈ S, 0 ≤ hit R i q ∧ hit R i q ≤ 1 := by
  intro q hq
  have he (hd : q ∣ i) (hh : q ∈ R ∧ q ∣ i+1) : False :=
    (hp q hq).not_dvd_one ((Nat.dvd_add_right hd).mp hh.2)
  unfold hit
  split_ifs with h hh <;> first | exact (he h hh).elim | norm_num

variable {a : Pack S M z}

set_option maxHeartbeats 650000 in
theorem nonneg (ha : Valid a) (hp : Primes S) (ht : 3 ≤ T) (hb : 1 < B)
    (Z K : ℕ) (R : Finset ℕ) (i : ℕ) :
    0 ≤ score T Z B K R a.U i := by
  have he (F : Finset ℕ) : 0 ≤ eval a.U (hit F i) :=
    (ha _ (range F i hp)).pos.trans (ha _ (range F i hp)).hi
  exact add_nonneg (mul_nonneg (by positivity) (he R))
    (mul_nonneg (he ∅) (ScoreMiddle.nonneg ht hb i Z))

set_option maxHeartbeats 650000 in
theorem prime (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) (R : Finset ℕ) :
    model S (hit R i) = (1/2:ℝ)^(S.filter fun q => q ∈ R ∧ q ∣ i+1).card := by
  rw [model,← Finset.prod_const,Finset.prod_filter]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hd : ¬q ∣ i := fun h =>
    (hs q hq).ne ((Nat.prime_dvd_prime_iff_eq (hp q hq) hi).mp h)
  rw [hit,if_neg hd,zero_add]
  split <;> norm_num

set_option maxHeartbeats 650000 in
theorem basic (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) :
    1 ≤ eval a.U (hit ∅ i) := by
  apply le_trans _ (ha _ (range ∅ i hp)).hi
  simp [prime hp hi hs]

set_option maxHeartbeats 650000 in
theorem enough (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i)
    (ht : 3 ≤ T) (hb : 1 < B) (hr : R ⊆ mid T Z)
    (h : score T Z B K R a.U i < 1) :
    ScoreMiddle.total T Z B i ≤ 1 ∧ K ≤ (medium T Z i).card := by
  have he := ha _ (range R i hp)
  have hn := ScoreMiddle.nonneg ht hb i Z
  unfold score at h
  constructor
  · have hh := mul_le_mul_of_nonneg_right (basic ha hp hi hs) hn
    linarith only [hh,h,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^K) (he.pos.trans he.hi)]
  by_contra! hh
  have hu : (S.filter fun q => q ∈ R ∧ q ∣ i+1) ⊆ medium T Z i := by
    intro q hq
    obtain ⟨hl,hm,hd⟩ := Finset.mem_filter.mp hq
    have hg := hr hm
    exact Finset.mem_inter.mpr ⟨hg,Finset.mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp q hl,hd,by omega⟩,(Finset.mem_filter.mp hg).1⟩⟩
  have hm : 1 ≤ (2:ℝ)^K * eval a.U (hit R i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he.hi (by positivity))
    rw [prime hp hi hs,div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hu).trans hh.le)
  exact (not_le.mpr h) (hm.trans (le_add_of_nonneg_right (mul_nonneg
    (zero_le_one.trans (basic ha hp hi hs)) hn)))

end BPSW.ScoreSieve
end

/- Adapted from BPSW.ScoreModel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt

namespace BPSW.ScoreModel

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def scale (R : Finset ℕ) (q : ℕ) : ℝ :=
  (1 + if q ∈ R then 1/2 else 0) / q.totient

set_option maxHeartbeats 650000 in
noncomputable def factor (u q : ℕ) : ℝ := if q ∣ u then 1 + 6/(q:ℝ) else 1
set_option maxHeartbeats 650000 in
noncomputable def price (S : Finset ℕ) (u : ℕ) := ∏ q ∈ S, factor u q

set_option maxHeartbeats 650000 in
noncomputable def mask (R : Finset ℕ) (u q : ℕ) : ℝ :=
  if q ∣ u then 0 else scale R q

set_option maxHeartbeats 650000 in
theorem point (R : Finset ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    0 ≤ scale R q ∧ scale R q ≤ 1/2 ∧ scale R q ≤ 3/q := by
  have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
  have h : (0:ℝ) < q-1 := by linarith
  have hu : (0:ℝ) < q := by linarith
  rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  split <;> refine ⟨by positivity,?_,?_⟩ <;> field_simp <;> linarith

set_option maxHeartbeats 650000 in
theorem one (R : Finset ℕ) (u : ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    1 - mask R u q ≤ (1-scale R q)*factor u q := by
  rw [mask,factor]
  split
  · have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
    have hu : (0:ℝ) < q := by linarith
    have h : (0:ℝ) < q-1 := by linarith
    rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
    split <;> field_simp <;> nlinarith
  exact le_of_eq (mul_one _).symm

set_option maxHeartbeats 650000 in
theorem smaller {R' : Finset ℕ} (hr : R' ⊆ R) (u q : ℕ) :
    0 ≤ mask R' u q ∧ mask R' u q ≤ scale R q := by
  have hp (F) : 0 ≤ scale F q := by unfold scale; split <;> positivity
  unfold mask
  split
  · exact ⟨le_rfl,hp R⟩
  refine ⟨hp R',div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (Nat.cast_nonneg _)⟩
  split_ifs with h h' <;> norm_num
  exact (h' (hr h)).elim

set_option maxHeartbeats 650000 in
theorem bound (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (R : Finset ℕ) (u : ℕ) :
    model S (mask R u) ≤ model S (scale R)*price S u := by
  rw [model,model,price,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun q hq => sub_nonneg.mpr ?_)
    (fun q hq => one R u (hp q hq) (hS q hq))
  exact (smaller (Finset.Subset.rfl (s := R)) u q).2.trans
    ((point R (hp q hq) (hS q hq)).2.1.trans (by norm_num))

end BPSW.ScoreModel
end

/- Adapted from BPSW.ScoreMask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt BPSW.ScoreModel

namespace BPSW.ScoreMask

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def strike (r u q : ℕ) :=
  if q = r then (0:ℝ) else mask ∅ u q

set_option maxHeartbeats 650000 in
theorem uniform (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hz : 1 ≤ z)
    (hs : ∀ i ∈ S, i ≤ z) (n : ℕ) (hn : Even n) (R : Finset ℕ) :
    ∃ a : Pack S (z^(2*n+4)) z, Valid a ∧ Error a (scale R) (ShortTail.fee n) :=
  ShortSieve.uniform z hz S hp hs n hn (scale R) (fun q h => point R (hp q h) (hS q h))

set_option maxHeartbeats 650000 in
theorem eff (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (u : ℕ) :
    eval a.U (mask R u) ≤ model S (scale R)*price S u / (1-e) := by
  refine (ScoreAffine.control ha hu he ?_ (fun q _ => smaller Finset.Subset.rfl u q)).trans
    (div_le_div_of_nonneg_right (bound hp hS R u) (sub_nonneg.mpr he.le))
  intro q hq
  have hh := point R (hp q hq) (hS q hq)
  exact ⟨hh.1,hh.2.1.trans_lt (by norm_num)⟩

set_option maxHeartbeats 650000 in
theorem strike_model (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hr : r ∈ S) (u : ℕ) :
    model S (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) := by
  have hp' := hp r hr
  have h5 : (5:ℝ) ≤ r := by exact_mod_cast hS _ hr
  have ht := Nat.totient_pos.mpr hp'.pos
  have h2 : (0:ℝ) < r-2 := by linarith
  have hs : (0:ℝ) < r-1 := by linarith
  have hf : 1 ≤ factor u r := by unfold factor; split <;> simp; positivity
  have hn : 0 ≤ model (S.erase r) (mask ∅ u) := by
    refine Finset.prod_nonneg fun q hq => sub_nonneg.mpr ?_
    have h := (Finset.mem_erase.mp hq).2
    exact (smaller (Finset.Subset.rfl (s := ∅)) u q).2.trans
      ((point ∅ (hp q h) (hS q h)).2.1.trans (by norm_num))
  have hm : model S (strike r u) = model (S.erase r) (mask ∅ u) := by
    rw [model,← Finset.mul_prod_erase S _ hr,show strike r u r = 0 by simp [strike],
      sub_zero,one_mul]
    exact Finset.prod_congr rfl fun q hq => by
      rw [strike,if_neg (Finset.mem_erase.mp hq).1]
  have hl := bound (S := S.erase r) (fun q h => hp _ (Finset.mem_erase.mp h).2)
    (fun q h => hS q (Finset.mem_erase.mp h).2) ∅ u
  rw [hm,show model S (scale ∅) = ∏ q ∈ S, (1-scale ∅ q) from rfl,price,← Finset.mul_prod_erase S (fun q => 1 - scale ∅ q) hr,
    ← Finset.mul_prod_erase S (factor u) hr,mul_mul_mul_comm]
  change _ ≤ (1-scale ∅ r)*factor u r*(model (S.erase r) (scale ∅)*price (S.erase r) u) / _
  have hid : (1-scale ∅ r) * (r.totient:ℝ) = r-2 := by
    simp only [scale,Finset.notMem_empty,if_false,add_zero,Nat.totient_prime hp',
      Nat.cast_sub hp'.pos,Nat.cast_one]
    field_simp
    ring
  rw [div_le_div_iff₀ (by positivity) h2]
  have hm' := mul_le_mul_of_nonneg_right
    (hl.trans (le_mul_of_one_le_left (hn.trans hl) hf)) h2.le
  refine hm'.trans_eq ?_
  rw [← hid]
  ring

set_option maxHeartbeats 650000 in
theorem marked (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hr : r ∈ S) (u : ℕ) :
    eval a.U (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) / (1-e) := by
  have hh (q) (hq : q ∈ S) : 0 ≤ scale R q ∧ scale R q < 1 := by
    have h := point R (hp q hq) (hS q hq)
    exact ⟨h.1,h.2.1.trans_lt (by norm_num)⟩
  have hs (q) (hq : q ∈ S) : 0 ≤ strike r u q ∧ strike r u q ≤ scale R q := by
    rw [strike]
    split
    · exact ⟨le_rfl,(hh q hq).1⟩
    exact smaller (Finset.empty_subset R) u q
  refine (div_le_div_of_nonneg_right (ScoreAffine.control ha hu he hh hs)
    (Nat.cast_nonneg _)).trans ?_
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (strike_model hp hS hr u) (sub_nonneg.mpr he.le)

end BPSW.ScoreMask
end

/- Adapted from BPSW.ScoreRaw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeInput BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange
open BPSW.NegFifteenFullNeighbours BPSW.ScoreSieve

namespace BPSW.ScoreRaw

variable {T Z B X H M z K : ℕ} {S R : Finset ℕ} {a : Pack S M z}

set_option maxHeartbeats 650000 in
structure Source (X T Z B H K : ℕ) (S R : Finset ℕ) where
  I : Finset ℕ
  F : Finset ℕ
  w : ℕ → ℝ
  V : ℝ
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  hb : 1 < B
  hk : X ≤ H*T^K
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  small : ∀ i ∈ I, ∀ q ∈ S, q < i
  hp : Primes S
  hr : R ⊆ mid T Z
  pred : ∀ i ∈ I, i-1 ∈ F
  pos : ∀ u ∈ F, 0 ≤ w u
  cap : ∀ u ∈ F, w u ≤ V
  smooth : ∀ u ∈ F, 0 < w u → ∀ r : ℕ, r.Prime → r ∣ u → r ≤ T

variable (b : Source X T Z B H K S R)

set_option maxHeartbeats 650000 in
noncomputable def lower := ∑ i ∈ b.I, b.w (i-1)
set_option maxHeartbeats 650000 in
noncomputable def upper (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * score T Z B K R a.U (u+1)
set_option maxHeartbeats 650000 in
noncomputable def selected (a : Pack S M z) :=
  b.I.filter fun i => 0 < b.w (i-1) ∧ score T Z B K R a.U i < 1

set_option maxHeartbeats 650000 in
theorem loss (ha : Valid a) :
    lower b ≤ upper b a + (selected b a).card*b.V := by
  let f (u : ℕ) := b.w u * score T Z B K R a.U (u+1)
  have hn (u) (hu : u ∈ b.F) : 0 ≤ f u :=
    mul_nonneg (b.pos u hu) (ScoreSieve.nonneg ha b.hp b.ht b.hb Z K R _)
  have hm : b.I.image (fun i => i-1) ⊆ b.F := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact b.pred _ hi
  have he : Set.InjOn (fun i => i-1) (b.I : Set ℕ) := by
    intro i hi j hj hh
    exact (Nat.sub_add_cancel (b.prime i hi).pos).symm.trans
      ((congrArg (fun t => t+1) hh).trans (Nat.sub_add_cancel (b.prime j hj).pos))
  have hs : (∑ i ∈ b.I, f (i-1)) ≤ upper b a := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hm (fun u h _ => hn _ h)
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← nsmul_eq_mul,← Finset.sum_const,selected,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := b.pred i hi
  have hh := hn _ hw
  split
  · exact (b.cap _ hw).trans (le_add_of_nonneg_left hh)
  rename_i h
  rw [add_zero]
  by_cases hp : 0 < b.w (i-1)
  · have hs' := le_of_not_gt (fun hl => h ⟨hp,hl⟩)
    rw [show f (i-1) = b.w (i-1)*score T Z B K R a.U i by
      unfold f; rw [Nat.sub_add_cancel (b.prime i hi).pos]]
    exact le_mul_of_one_le_right hp.le hs'
  exact (le_of_not_gt hp).trans hh

set_option maxHeartbeats 650000 in
noncomputable def raw (ha : Valid a) : CleanSupply.Raw X T Z B H where
  I := selected b a
  ht := b.ht
  hz := b.hz
  hx := b.hx
  prime _ h := b.prime _ (Finset.mem_filter.mp h).1
  signs _ h := b.signs _ (Finset.mem_filter.mp h).1
  interval _ h := b.interval _ (Finset.mem_filter.mp h).1
  smooth i h := b.smooth _ (b.pred i (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2.1
  single := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.single b.ht b.hb (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).1
  joint := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.joint b.ht (b.interval i hi).1 b.hk (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).2

set_option maxHeartbeats 650000 in
theorem size (ha : Valid a) (hv : 0 < b.V) {N : ℝ}
    (h : upper b a + N*b.V ≤ lower b) : N ≤ ((raw b ha).I.card:ℝ) :=
  le_of_mul_le_mul_right (le_of_add_le_add_left (h.trans (loss b ha))) hv

end BPSW.ScoreRaw
end

/- Adapted from BPSW.ScoreEstimate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange BPSW.MasterCrt BPSW.ScoreModel
open BPSW.ScoreMask BPSW.ScoreSieve BPSW.PrimeInput BPSW.ScoreMiddle

namespace BPSW.ScoreEstimate

variable {X T Z B H K : ℕ} {S R : Finset ℕ} {M z : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def predicted (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (u : ℕ) :=
  (2:ℝ)^K * eval U (mask R u) +
    ∑ r ∈ mid T Z, toll T B r * (eval U (strike r u) / (r.totient:ℝ))

set_option maxHeartbeats 650000 in
noncomputable def rate (T Z B K : ℕ) (S R : Finset ℕ) :=
  (2:ℝ)^K * model S (scale R) +
    model S (scale ∅) * ∑ r ∈ mid T Z, toll T B r / ((r:ℝ)-2)

set_option maxHeartbeats 650000 in
theorem toll_pos (ht : 3 ≤ T) (hb : 1 < B) (r) (hr : r ∈ mid T Z) :
    0 ≤ toll T B r := by
  have hh : 0 < T := by omega
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Finset.mem_filter.mp hr).2.le)))
    (Real.log_nonneg (by exact_mod_cast hb.le))

set_option maxHeartbeats 650000 in
theorem main (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1)
    (ht : 3 ≤ T) (hb : 1 < B) (hs : mid T Z ⊆ S) (K u : ℕ) :
    predicted T Z B K R a.U u ≤ price S u / (1-e) * rate T Z B K S R := by
  unfold predicted rate
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (eff hp hS ha hu he u)
    (by positivity)).trans_eq (by ring)) ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (marked hp hS ha hu he (hs hr) u)
    (toll_pos ht hb r hr)).trans_eq (by ring)

variable (b : ScoreRaw.Source X T Z B H K S R)
set_option maxHeartbeats 650000 in
noncomputable def bulk := ∑ u ∈ b.F, b.w u * price S u

set_option maxHeartbeats 650000 in
noncomputable def residual (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * (score T Z B K R a.U (u+1) - predicted T Z B K R a.U u)

set_option maxHeartbeats 650000 in
theorem upper (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S) :
    ScoreRaw.upper b a ≤ residual b a + bulk b / (1-e) * rate T Z B K S R := by
  rw [ScoreRaw.upper,residual,bulk,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu' => ?_
  have h := mul_le_mul_of_nonneg_left (main b.hp hS ha hu he b.ht b.hb hs K u)
    (b.pos u hu')
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

set_option maxHeartbeats 650000 in
theorem size (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S)
    (hv : 0 < b.V) {N : ℝ} (h : residual b a + bulk b / (1-e) * rate T Z B K S R +
      N*b.V ≤ ScoreRaw.lower b) : N ≤ ((ScoreRaw.raw b ha).I.card:ℝ) :=
  ScoreRaw.size b ha hv ((add_le_add (upper b hS ha hu he hs) le_rfl).trans h)

end BPSW.ScoreEstimate
end

/- Adapted from BPSW.ScoreCrt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve

namespace BPSW.ScoreCrt

variable {F V R : Finset ℕ} {w : ℕ → ℝ} {m q b d : ℕ} {E : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def avg (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  (∑ u ∈ F with u.Coprime d, w u) / (d.totient:ℝ)

set_option maxHeartbeats 650000 in
def Dist (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (E : ℝ) :=
  ∀ b : ℕ, b.Coprime d → |(∑ u ∈ F with d ∣ u+b, w u) - avg F w d| ≤ E

set_option maxHeartbeats 650000 in
noncomputable def half (R : Finset ℕ) (q : ℕ) : ℝ := if q ∈ R then 1/2 else 0
set_option maxHeartbeats 650000 in
noncomputable def cost (R V : Finset ℕ) := ∏ q ∈ V, (1 + half R q)

set_option maxHeartbeats 650000 in
noncomputable def side (F : Finset ℕ) (w : ℕ → ℝ) (R V : Finset ℕ) (m b : ℕ) :=
  ∑ u ∈ F with m ∣ u+b, w u * ∏ q ∈ V, hit R (u+1) q

set_option maxHeartbeats 650000 in
theorem pair (hc : m.Coprime q) (hb : b.Coprime m) {a : ℕ} (ha : a.Coprime q) :
    ∃ c : ℕ, c.Coprime (m*q) ∧ ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+a := by
  obtain ⟨c,hm,hq⟩ := Nat.chineseRemainder hc b a
  refine ⟨c,Nat.coprime_mul_iff_right.mpr ⟨hm.gcd_eq.trans hb,hq.gcd_eq.trans ha⟩,?_⟩
  intro u
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_and_modEq_iff_modEq_mul hc,
    Nat.modEq_zero_iff_dvd,Nat.modEq_zero_iff_dvd]
  exact and_congr ((hm.add_left u).dvd_iff dvd_rfl) ((hq.add_left u).dvd_iff dvd_rfl)

set_option maxHeartbeats 650000 in
private theorem add_prime (R : Finset ℕ) (hn : q ∉ V) {c e : ℕ}
    (h1 : ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+1)
    (h2 : ∀ u : ℕ, m*q ∣ u+e ↔ m ∣ u+b ∧ q ∣ u+2) :
    side F w R (insert q V) m b =
      side F w R V (m*q) c + half R q * side F w R V (m*q) e := by
  simp only [side,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.prod_insert hn,h1,h2,hit,half,show u+1+1 = u+2 by rfl]
  by_cases hm : m ∣ u+b
  · simp only [hm,ite_true,true_and]
    by_cases hr : q ∈ R <;> by_cases hj : q ∣ u+2 <;> simp [hr,hj]
    split <;> ring
  simp [hm]

set_option maxHeartbeats 650000 in
private theorem combine {x y A B e : ℝ} (he : 0 ≤ e)
    (hx : |x - A| ≤ B) (hy : |y - A| ≤ B) :
    |x + e*y - (1+e)*A| ≤ (1+e)*B := by
  rw [show x+e*y-(1+e)*A = (x-A)+e*(y-A) by ring,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hy he

set_option maxHeartbeats 650000 in
theorem expand (R : Finset ℕ) (hp : Primes V) (hs : ∀ q ∈ V, 5 ≤ q)
    (hc : ∀ q ∈ V, m.Coprime q) (hb : b.Coprime m)
    (hd : d = m * modulus V) (h : Dist F w d E) :
    |side F w R V m b - cost R V * avg F w d| ≤ cost R V * E := by
  induction V using Finset.induction_on generalizing m b with
  | empty =>
    simp [modulus] at hd
    subst d
    simpa [side,cost] using h b hb
  | @insert q V hn ih =>
    have hq := Finset.mem_insert_self q V
    have hu := hp q hq
    have h5 := hs q hq
    have ht (r) (hr : r ∈ V) : r ∈ insert q V := Finset.mem_insert_of_mem hr
    have hd' : d = m*q * modulus V := by
      rw [hd,modulus,Finset.prod_insert hn,mul_assoc]
    have hc' (r) (hr : r ∈ V) : (m*q).Coprime r := by
      refine Nat.coprime_mul_iff_left.mpr ⟨hc r (ht r hr),?_⟩
      exact (Nat.coprime_primes hu (hp r (ht r hr))).mpr (fun he => hn (he.symm ▸ hr))
    have ih' (c) (hh : Nat.Coprime c (m*q)) :=
      ih (fun r hr => hp r (ht r hr)) (fun r hr => hs r (ht r hr)) hc' hh hd'
    have htwo : Nat.Coprime 2 q :=
      (hu.coprime_iff_not_dvd.mpr (fun he => by
        have := Nat.le_of_dvd (by decide : 0 < 2) he
        omega)).symm
    obtain ⟨c,hc1,h1⟩ := pair (hc _ hq) hb (Nat.coprime_one_left q)
    obtain ⟨e,he,h2⟩ := pair (hc _ hq) hb htwo
    rw [add_prime R hn h1 h2,show cost R (insert q V) = (1+half R q)*cost R V by
      rw [cost,Finset.prod_insert hn]; rfl,mul_assoc,mul_assoc]
    exact combine (by unfold half; split <;> norm_num) (ih' c hc1) (ih' e he)

end BPSW.ScoreCrt
end

