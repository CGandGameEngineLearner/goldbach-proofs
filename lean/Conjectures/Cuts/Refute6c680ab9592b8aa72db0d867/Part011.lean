import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part010
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic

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

/- Adapted from BPSW.PoolSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue

namespace BPSW.PoolSplit

variable {X i L : ℕ} {b : Base} {w : ℕ → Finset ℕ} {g : ℕ → ℕ → ℝ} {Y H : ℝ}

set_option maxHeartbeats 650000 in
def active (b : Base) (F : Finset ℕ) :=
  b.I.filter fun i => F ⊆ labels b i

set_option maxHeartbeats 650000 in
def front (b : Base) (L : ℕ) :=
  b.M.powerset.filter fun F => modulus F ≤ L

set_option maxHeartbeats 650000 in
noncomputable def tail (b : Base) (i L : ℕ) :=
  ∑ F ∈ (labels b i).powerset.filter (fun F => ¬modulus F ≤ L), rate b.p F / (modulus F:ℝ)

set_option maxHeartbeats 650000 in
noncomputable def block (b : Base) (g : ℕ → ℕ → ℝ) (i : ℕ) (F : Finset ℕ) :=
  rate b.p F * ∑ j ∈ matchesAt b i F, g i j

set_option maxHeartbeats 650000 in
theorem subset {F : Finset ℕ} : matchesAt b i F ⊆ active b F := by
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hj
  rw [swap] at hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hl,hr.trans (sub b j i)⟩

set_option maxHeartbeats 650000 in
theorem restrict {F : Finset ℕ} (h : i ∉ active b F) (hi : i ∈ b.I) :
    block b g i F = 0 := by
  have he : matchesAt b i F = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    exact h (Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hj).2.trans (sub b i j)⟩)
  simp [block,he]

set_option maxHeartbeats 650000 in
theorem short (hf : Fair b) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ b.I, ∑ F ∈ front b L, block b g i F) ≤
    ∑ F ∈ front b L, rate b.p F * full (active b F) g := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun F hF => ?_
  have hsub : active b F ⊆ b.I := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub (f := fun i => block b g i F) (fun _ hi he => restrict he hi)]
  have he := nonneg b hf (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  unfold full
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg subset (fun j _ _ => hg i j)) he

set_option maxHeartbeats 650000 in
theorem long (s : Data b w X) (hi : i ∈ b.I) (hy : 0 ≤ Y)
    (hu : ∀ i ∈ b.I, ∀ j ∈ b.I, g i j ≤ Y) (ht : tail b i L ≤ H) :
    (∑ F ∈ (labels b i).powerset.filter (fun F => ¬modulus F ≤ L), block b g i F) ≤
      X * Y * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (X:ℝ) * Y))
  rw [tail,Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF => ?_
  have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have he := nonneg b s.fair (h.trans (small hi))
  have hh : (∑ j ∈ matchesAt b i F, g i j) ≤ (X:ℝ)/modulus F * Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (plain s hi h) hy)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => hu i hi j
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1)
  exact (mul_le_mul_of_nonneg_left hh he).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem split (s : Data b w X) (hy : 0 ≤ Y)
    (hg : ∀ i j, 0 ≤ g i j) (hu : ∀ i ∈ b.I, ∀ j ∈ b.I, g i j ≤ Y)
    (ht : ∀ i ∈ b.I, tail b i L ≤ H) :
    cost (draw b) g ≤ (b.I.card:ℝ) * (Y/b.ρ + X*Y*H) +
      ∑ F ∈ front b L, rate b.p F * full (active b F) g := by
  refine le_trans ?_ (add_le_add le_rfl (short s.fair hg))
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  change (∑ j ∈ b.I, g i j / shared (draw b) i j) ≤ _
  rw [row b s.fair hi]
  have hsub : (labels b i).powerset.filter (fun F => modulus F ≤ L) ⊆ front b L :=
    Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (small hi))
  have he : (∑ F ∈ (labels b i).powerset.filter (fun F => modulus F ≤ L), block b g i F) =
      ∑ F ∈ front b L, block b g i F := by
    refine Finset.sum_subset hsub fun F hF h => restrict ?_ hi
    intro ha
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hF).2⟩)
  have hc := Finset.sum_filter_add_sum_filter_not (labels b i).powerset
    (fun F => modulus F ≤ L) (block b g i)
  rw [he] at hc
  change g i i / b.ρ + (∑ F ∈ (labels b i).powerset, block b g i F) ≤ _
  rw [← hc,add_comm (∑ F ∈ front b L, block b g i F),← add_assoc]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right (hu i hi i hi) b.pos.le)
    (long s hi hy hu (ht i hi))) le_rfl

end BPSW.PoolSplit
end

/- Adapted from BPSW.PoolShort in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolWeighted

namespace BPSW.PoolShort

variable {L T i : ℕ} {F : Finset ℕ} {b : Base}

set_option maxHeartbeats 650000 in
structure Cover (b : Base) (L : ℕ) : Prop where
  fair : Fair b
  prime : Primes b.M
  pos : 0 < L
  low : ∀ r ∈ b.M, r ≤ L → fee b.p r = 1
  high : ∀ r ∈ b.M, L < r → fee b.p r / r ≤ 1/(L:ℝ)

set_option maxHeartbeats 650000 in
theorem cover (h : Fair b) (hp : Primes b.M) (hl : 0 < L) (ht : L ≤ T)
    (hu : ∀ r ∈ b.M, b.p r = if r ≤ T then 1/2 else (T:ℝ)/r) : Cover b L := by
  refine ⟨h,hp,hl,?_,?_⟩
  · intro r hr he
    rw [fee,hu r hr,if_pos (he.trans ht)]
    norm_num
  · intro r hr he
    have hh := hp r hr
    rw [fee,hu r hr]
    split
    · rw [show ((1/2:ℝ)⁻¹ - 1) = 1 by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he.le)
    · have ht' := hl.trans_le ht
      have hr' := hh.pos
      rw [inv_div]
      calc
        _ ≤ ((r:ℝ)/T)/r := div_le_div_of_nonneg_right
          (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
        _ = 1/(T:ℝ) := by field_simp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)

variable (s : Cover b L)
include s

set_option maxHeartbeats 650000 in
theorem unit (hf : F ⊆ b.M) (hl : modulus F ≤ L) : rate b.p F = 1 := by
  refine Finset.prod_eq_one fun r hr => s.low r (hf hr) ?_
  have hp := PoolResidue.pos (F := F) (fun _ h => s.prime _ (hf h))
  exact (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem id hr)).trans hl

set_option maxHeartbeats 650000 in
theorem price (hf : F ⊆ b.M) (hl : L < modulus F) :
    rate b.p F / (modulus F:ℝ) ≤ 1/(L:ℝ) := by
  have hp := s.pos
  by_cases hh : ∀ r ∈ F, r ≤ L
  · have he : rate b.p F = 1 := Finset.prod_eq_one fun r hr => s.low r (hf hr) (hh r hr)
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl.le)
  push Not at hh
  obtain ⟨r,hr,he⟩ := hh
  let f (q : ℕ) := fee b.p q / q
  have hlo (q) (hq : q ∈ F) : 0 ≤ f q := by
    have h := nonneg b s.fair (F := {q}) (Finset.singleton_subset_iff.mpr (hf hq))
    simp only [rate,Finset.prod_singleton] at h
    exact div_nonneg h (Nat.cast_nonneg _)
  have hu (q) (hq : q ∈ F) : f q ≤ 1 := by
    by_cases h : q ≤ L
    · unfold f
      rw [s.low q (hf hq) h]
      exact div_le_one_of_le₀ (by exact_mod_cast (s.prime q (hf hq)).one_lt.le)
        (Nat.cast_nonneg _)
    exact (s.high q (hf hq) (lt_of_not_ge h)).trans
      (div_le_one_of_le₀ (by exact_mod_cast hp) (Nat.cast_nonneg _))
  have ha : rate b.p F / (modulus F:ℝ) = ∏ q ∈ F, f q := by
    simp [rate,modulus,f,Finset.prod_div_distrib]
  rw [ha,← Finset.mul_prod_erase F f hr]
  refine (mul_le_of_le_one_right (hlo r hr) ?_).trans (s.high r (hf hr) he)
  exact Finset.prod_le_one₀ (fun _ h => hlo _ (Finset.mem_of_mem_erase h))
    (fun _ h => hu _ (Finset.mem_of_mem_erase h))

set_option maxHeartbeats 650000 in
theorem long_bound (hi : i ∈ b.I) :
    tail b i L ≤ (2:ℝ)^(labels b i).card / L := by
  let S := (labels b i).powerset
  calc
    _ ≤ ∑ _F ∈ S.filter (fun F => ¬modulus F ≤ L), 1/(L:ℝ) := by
      refine Finset.sum_le_sum fun F hF => ?_
      obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hF
      exact price s ((Finset.mem_powerset.mp hl).trans (small hi)) (lt_of_not_ge hh)
    _ ≤ ∑ _F ∈ S, 1/(L:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by simp [S,div_eq_mul_inv]

end BPSW.PoolShort
end

/- Adapted from BPSW.PoolMangoldt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.PoolMangoldt

set_option maxHeartbeats 600000 in
private noncomputable def indicator (m r : ℕ) : ℝ := if m ∣ r-1 then 1 else 0

set_option maxHeartbeats 600000 in
noncomputable def count (I : Finset ℕ) (w : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ r ∈ w i, if m ∣ r-1 then 1 else 0

set_option maxHeartbeats 600000 in
private theorem kernel_sum {r s X : ℕ} (hr : 1 < r) (hrX : r ≤ X) :
    PoolCosts.kernel r s =
      ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (indicator m r * indicator m s) := by
  let g := Nat.gcd (r-1) (s-1)
  have hp : 0 < r-1 := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hFilter : (Finset.Icc 1 X).filter (fun m => m ∣ r-1 ∧ m ∣ s-1) = g.divisors := by
    ext m
    constructor
    · intro hm
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hm
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h₁ h₂,hg.ne'⟩
    · intro hm
      have hd := Nat.dvd_of_mem_divisors hm
      have hd₁ := hd.trans (Nat.gcd_dvd_left (r-1) (s-1))
      have hd₂ := hd.trans (Nat.gcd_dvd_right (r-1) (s-1))
      have hUpper := (Nat.le_of_dvd hp hd₁).trans ((Nat.sub_le r 1).trans hrX)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hg,hUpper⟩,
        hd₁,hd₂⟩
  change Real.log g = _
  rw [← vonMangoldt_sum, ← hFilter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ => by
    by_cases h₁ : m ∣ r-1 <;> by_cases h₂ : m ∣ s-1 <;> simp [indicator,h₁,h₂]

set_option maxHeartbeats 600000 in
theorem energy {X : ℕ} {I : Finset ℕ} {w : ℕ → Finset ℕ}
    (h : ∀ i ∈ I, ∀ r ∈ w i, 1 < r ∧ r ≤ X) :
    PoolCoins.energy I w = ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (count I w m)^2 := by
  let M := Finset.Icc 1 X
  let f (m r s : ℕ) := vonMangoldt m * (indicator m r * indicator m s)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, ∑ m ∈ M, f m r s :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun _ _ =>
          kernel_sum (h i hi r hr).1 (h i hi r hr).2
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, ∑ m ∈ M, f m r s :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m ∈ M, ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, f m r s := by
      simp_rw [← Finset.sum_comm (s := M)]
    _ = _ := by
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ = vonMangoldt m * (∑ i ∈ I, ∑ r ∈ w i, indicator m r)^2
      rw [pow_two]
      simp only [f, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by
          rw [mul_comm (indicator m r) (indicator m s)]

end BPSW.PoolMangoldt
end

/- Adapted from BPSW.PoolCarrier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction BPSW.PoolMangoldt BPSW.HitPool

namespace BPSW.PoolCarrier

variable {X : ℕ} {I S : Finset ℕ} {w : ℕ → Finset ℕ} {A : ℝ}

set_option maxHeartbeats 650000 in
def progression (S : Finset ℕ) (m : ℕ) := S.filter fun r => m ∣ r-1

set_option maxHeartbeats 650000 in
theorem rearrange (hs : ∀ i ∈ I, w i ⊆ S) (m : ℕ) :
    PoolMangoldt.count I w m = ∑ r ∈ progression S m, (links I w r:ℝ) := by
  let f (i r : ℕ) : ℝ := if r ∈ w i then 1 else 0
  have he (i) (hi : i ∈ I) : (∑ r ∈ w i, if m ∣ r-1 then (1:ℝ) else 0) =
      ∑ r ∈ progression S m, f i r := by
    have hh : (w i).filter (fun r => m ∣ r-1) =
        (progression S m).filter (fun r => r ∈ w i) := by
      ext r
      simp only [progression,Finset.mem_filter]
      exact ⟨fun h => ⟨⟨hs i hi h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    unfold f
    rw [← Finset.sum_filter,← Finset.sum_filter,hh]
  unfold PoolMangoldt.count
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hh : I.filter (fun i => r ∈ w i) = HitSpread.fibre w I r := by
    ext i
    simp only [HitSpread.fibre,Finset.mem_filter]
  unfold f links
  rw [← Finset.sum_filter,hh,Finset.sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 650000 in
theorem upper (hs : ∀ i ∈ I, w i ⊆ S)
    (hr : ∀ r ∈ S, (links I w r:ℝ) ≤ A * (1/(r:ℝ))) (m : ℕ) :
    PoolMangoldt.count I w m ≤ A * ∑ r ∈ progression S m, 1/(r:ℝ) := by
  rw [rearrange hs,Finset.mul_sum]
  exact Finset.sum_le_sum fun r h => hr r (Finset.mem_filter.mp h).1

set_option maxHeartbeats 650000 in
noncomputable def price (X : ℕ) (S : Finset ℕ) :=
  ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (∑ r ∈ progression S m, 1/(r:ℝ))^2

set_option maxHeartbeats 650000 in
theorem bound (hs : ∀ i ∈ I, w i ⊆ S) (hx : ∀ r ∈ S, 1 < r ∧ r ≤ X)
    (hr : ∀ r ∈ S, (links I w r:ℝ) ≤ A * (1/(r:ℝ))) :
    PoolCoins.energy I w ≤ A^2 * price X S := by
  rw [PoolMangoldt.energy (fun i hi r h => hx r (hs i hi h)),price,Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hpos : 0 ≤ PoolMangoldt.count I w m := by
    rw [rearrange hs]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [mul_left_comm (A^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (upper hs hr m) 2)
    vonMangoldt_nonneg

end BPSW.PoolCarrier
end

/- Adapted from BPSW.PoolEnergy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolSelect

namespace BPSW.PoolEnergy

variable {X L D : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {A H : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def factor (F : Finset ℕ) := ∏ r ∈ F, 4 / (r:ℝ)

set_option maxHeartbeats 650000 in
noncomputable def multiplier (b : Base) :=
  ∏ r ∈ b.M, ((4/(r:ℝ))^2 + 1)

set_option maxHeartbeats 650000 in
theorem euler (h : PoolShort.Cover b L) :
    (∑ F ∈ front b L, rate b.p F * (factor F)^2) ≤ multiplier b := by
  calc
    _ = ∑ F ∈ front b L, (factor F)^2 := by
      refine Finset.sum_congr rfl fun F hF => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hF
      rw [PoolShort.unit h (Finset.mem_powerset.mp hl) hu,one_mul]
    _ ≤ ∑ F ∈ b.M.powerset, (factor F)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      simp only [multiplier,factor,Finset.prod_add,Finset.prod_const_one,mul_one,Finset.prod_pow]

set_option maxHeartbeats 650000 in
theorem single (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (i) (hui : i ∈ b.I) (j) (huj : j ∈ b.I) :
    logsum w i j ≤ (D:ℝ)^2 * Real.log X := by
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  calc
    _ ≤ ∑ _r ∈ w i, ∑ _s ∈ w j, Real.log X := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s _ => ?_
      obtain ⟨hl,hu⟩ := hs r (hi i hui hr)
      have hd : 0 < r-1 := by omega
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hd))
        (Nat.cast_le.mpr ((Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)).trans (by omega)))
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (hw i hui))
        (Nat.cast_le.mpr (hw j huj)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp

set_option maxHeartbeats 650000 in
theorem price_bound (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, tail b i L ≤ H)
    (hr : ∀ F ∈ front b L, ∀ r ∈ S,
      (HitPool.links (active b F) w r:ℝ) ≤ (A * factor F) * (1/(r:ℝ))) :
    cost (draw b) (logsum w) ≤
      (b.I.card:ℝ) * (((D:ℝ)^2*Real.log X)/b.ρ + X*((D:ℝ)^2*Real.log X)*H) +
      (A^2 * PoolCarrier.price X S) * multiplier b := by
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  have he (i j) : 0 ≤ logsum w i j := Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun t _ => PoolTransfer.kernel_nonneg r t
  refine (PoolSplit.split s (mul_nonneg (sq_nonneg _) hp) he (single hx hi hs hw) ht).trans
    (add_le_add le_rfl ?_)
  have hg : 0 ≤ PoolCarrier.price X S :=
    Finset.sum_nonneg fun m _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler cov) (mul_nonneg (sq_nonneg A) hg))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF => ?_
  have h := PoolCarrier.bound (fun i h => hi i (Finset.mem_filter.mp h).1) hs (hr F hF)
  have hn := nonneg b s.fair (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)

end BPSW.PoolEnergy
end

/- Adapted from BPSW.PrimeTotient in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeTotient

set_option maxHeartbeats 600000 in
theorem power {m : ℕ} (hm : IsPrimePow m) : m ≤ 2*m.totient := by
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  calc
    _ ≤ p^k*(2*(p-1)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
    _ = _ := by ac_rfl

set_option maxHeartbeats 600000 in
private theorem coprime_modulus {F : Finset ℕ} {r : ℕ} (hf : Primes F)
    (hr : r.Prime) (hn : r ∉ F) : r.Coprime (modulus F) :=
  Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes hr (hf p hp)).mpr (fun he => hn (he.symm ▸ hp))

set_option maxHeartbeats 600000 in
private theorem ratios {F : Finset ℕ} (hf : Primes F) :
    (2 : ℝ)^F.card / ((modulus F).totient : ℝ) = ∏ p ∈ F, 2/(p.totient : ℝ) := by
  induction F using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p F hpf ih =>
    have hp := hf p (Finset.mem_insert_self _ _)
    have hF : Primes F := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hMod : modulus (insert p F) = p * modulus F := Finset.prod_insert hpf
    rw [Finset.card_insert_of_notMem hpf, pow_succ', hMod,
      Nat.totient_mul (coprime_modulus hF hp hpf), Nat.cast_mul, Finset.prod_insert hpf, ← ih hF,
      div_mul_div_comm]

set_option maxHeartbeats 600000 in
private theorem inverse_totient {p : ℕ} (hp : p.Prime) :
    (1 : ℝ)/(p.totient : ℝ) ≤ 2/(p : ℝ) := by
  have ht : (0 : ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  apply (div_le_div_iff₀ ht hp0).mpr
  rw [one_mul]
  exact_mod_cast power hp.isPrimePow

set_option maxHeartbeats 600000 in
theorem factor {F : Finset ℕ} {r : ℕ} (hf : MasterCrt.Primes F) (hr : r.Prime) (hn : r ∉ F) :
    (2 : ℝ)^F.card / ((MasterCrt.modulus F * r).totient : ℝ) ≤
      2 * PoolEnergy.factor F * (1/(r : ℝ)) := by
  have hRatios : (2 : ℝ)^F.card / ((modulus F).totient : ℝ) ≤ PoolEnergy.factor F := by
    rw [ratios hf, PoolEnergy.factor]
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    have h := mul_le_mul_of_nonneg_left (inverse_totient (hf p hp)) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [← mul_div_assoc, mul_one, show (2 : ℝ)*2 = 4 by norm_num] using h
  have hFactor : 0 ≤ PoolEnergy.factor F := Finset.prod_nonneg fun p _ => by positivity
  rw [Nat.totient_mul (coprime_modulus hf hr hn).symm, Nat.cast_mul]
  calc
    _ = ((2 : ℝ)^F.card / ((modulus F).totient : ℝ)) * (1/(r.totient : ℝ)) := by
      rw [div_mul_div_comm, mul_one]
    _ ≤ PoolEnergy.factor F * (2/(r : ℝ)) :=
      mul_le_mul hRatios (inverse_totient hr) (by positivity) hFactor
    _ = _ := by ring

end BPSW.PrimeTotient
end

/- Adapted from BPSW.PrimeCharge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolEnergy BPSW.PoolCarrier BPSW.PrimeSift

namespace BPSW.PrimeCharge

variable {X L Z Q j r m : ℕ} {S F : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {Y : ℝ}

set_option maxHeartbeats 650000 in
theorem reciprocal (hz : 1 < Z) (hq : Q^2 ≤ Z) (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ Z*2^j)
    (hu : m ≤ Q) (hm : IsPrimePow m) :
    (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ (j * (7056 / Real.log Z)) / m := by
  have hp := hm.pos
  have ht := Nat.totient_pos.mpr hp
  have hl := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < Z)
  have he (r) (hr : r ∈ progression S m) :
      r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq m r 1 := by
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hr
    obtain ⟨ha,hb,hc⟩ := hs r hl
    exact ⟨ha,hb,hc,(Nat.modEq_iff_dvd' ha.one_lt.le).mpr hd |>.symm⟩
  refine (PrimeBand.upper 1 hz hp ((Nat.pow_le_pow_left hu 2).trans hq) j he).trans ?_
  rw [mul_div_assoc (j:ℝ) (7056 / Real.log Z)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  field_simp
  have hh : (m:ℝ) ≤ 2*m.totient := by exact_mod_cast PrimeTotient.power hm
  linarith only [hh]

set_option maxHeartbeats 650000 in
noncomputable def fee (X : ℕ) (Y : ℝ) := 1764 * X / Real.log Y

set_option maxHeartbeats 650000 in
theorem single {I : Finset ℕ} (a : ℕ) (hm : 0 < m) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/m) (hi : ∀ i ∈ I, i.Prime ∧ i ≤ X ∧ Nat.ModEq m i a) :
    (I.card:ℝ) ≤ fee X Y / m.totient := by
  have hn : Y ≤ scale 0 X m := by simpa [scale] using hx
  have hp := Real.log_pos hy
  have ht := Nat.totient_pos.mpr hm
  have hs : I ⊆ primes 0 X m a := by
    intro i h
    obtain ⟨hl,hu,he⟩ := hi i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl.pos,hu⟩,he⟩,hl⟩
  have hh := PrimeUpper.bound a (Nat.zero_le X) hm (hy.le.trans hn)
  rw [Nat.cast_zero,sub_zero] at hh
  rw [le_div_iff₀ (by positivity),fee,le_div_iff₀ hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
    (Nat.cast_nonneg _)) (Real.log_le_log (by linarith only [hy]) hn) hp.le (by positivity)).trans hh

set_option maxHeartbeats 650000 in
def tag (b : Base) (F : Finset ℕ) (i : ℕ) := F ∩ b.U i

set_option maxHeartbeats 650000 in
theorem many {I : Finset ℕ} (hm : 0 < m) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/m) (hi : ∀ i ∈ I, i.Prime ∧ i ≤ X)
    (hc : ∀ i ∈ I, ∀ j ∈ I, tag b F i = tag b F j → Nat.ModEq m j i) :
    (I.card:ℝ) ≤ (2:ℝ)^F.card * (fee X Y / m.totient) := by
  have he (i) (_ : i ∈ I) : tag b F i ∈ F.powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_left
  rw [Finset.card_eq_sum_card_fiberwise he,Nat.cast_sum]
  have hp := Real.log_pos hy
  calc
    _ ≤ ∑ _G ∈ F.powerset, fee X Y / m.totient := by
      refine Finset.sum_le_sum fun G _ => ?_
      by_cases hh : (I.filter fun i => tag b F i = G).Nonempty
      · obtain ⟨i,hh⟩ := hh
        obtain ⟨hil,hie⟩ := Finset.mem_filter.mp hh
        refine single i hm hy hx ?_
        intro j hj
        obtain ⟨hjl,hje⟩ := Finset.mem_filter.mp hj
        exact ⟨(hi _ hjl).1,(hi _ hjl).2,hc i hil j hjl (hie.trans hje.symm)⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero]
      unfold fee
      positivity
    _ = _ := by simp

set_option maxHeartbeats 650000 in
theorem charges (s : Data b w X) (hi : Primes b.I)
    (hf : F ∈ front b L) (hr : r.Prime) (hn : r ∉ b.M)
    (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/(L*r)) :
    (HitPool.links (active b F) w r:ℝ) ≤
      ((2 * fee X Y) * factor F) * (1/(r:ℝ)) := by
  obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hf
  have hs := Finset.mem_powerset.mp hu
  have hp : Primes F := fun _ h => s.prime _ (hs h)
  have hm := Nat.mul_pos (PoolResidue.pos hp) hr.pos
  have he : Y ≤ (X:ℝ)/(modulus F * r:ℕ) := by
    refine hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)
  let I := HitSpread.fibre w (active b F) r
  have hh (i) (h : i ∈ I) : (i ∈ b.I ∧ F ⊆ labels b i) ∧ r ∈ w i := by
    simpa only [I,HitSpread.fibre,active,Finset.mem_filter] using h
  have ha (i) (h : i ∈ I) := (hh i h).1.1
  have ht (i) (h : i ∈ I) (j) (hj : j ∈ I) (heq : tag b F i = tag b F j) :
      Nat.ModEq (modulus F*r) j i := by
    have hg : F ⊆ agree b i j := by
      intro q hq
      have h1 := (hh i h).1.2 hq
      have h2 := (hh j hj).1.2 hq
      have h3 : q ∈ b.U i ↔ q ∈ b.U j := by
        have h4 : q ∈ tag b F i ↔ q ∈ tag b F j := by rw [heq]
        simpa [tag,hq] using h4
      simp only [agree,labels,Finset.mem_union,Finset.mem_inter] at h1 h2 ⊢
      tauto
    have hd : Disjoint F {r} := Finset.disjoint_singleton_right.mpr (Finset.notMem_mono hs hn)
    have hq : Primes {r} := by simpa [Primes] using hr
    have hcrt := PoolProgression.crt (i := i) (j := j) hp hq hd
    rw [show modulus {r} = r by simp [modulus]] at hcrt
    refine hcrt fun q hq => ?_
    rcases Finset.mem_union.mp hq with hq|hq
    · exact s.localLow i (ha i h) j (ha j hj) q (hg hq)
    rw [Finset.mem_singleton.mp hq]
    exact s.localHigh i (ha i h) j (ha j hj) r (Finset.mem_inter.mpr ⟨(hh i h).2,(hh j hj).2⟩)
  have hfee : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  have hc := many hm hy he (fun i h => ⟨hi _ (ha i h),s.cap _ (ha i h)⟩) ht
  have hv := mul_le_mul_of_nonneg_left (PrimeTotient.factor hp hr (Finset.notMem_mono hs hn)) hfee
  refine hc.trans ?_
  convert hv using 1 <;> ring

end BPSW.PrimeCharge
end

/- Adapted from BPSW.PoolSeries in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolShort

namespace BPSW.PoolSeries

variable {L i : ℕ} {b : Base} (s : Cover b L)
include s

set_option maxHeartbeats 650000 in
theorem small_sum (hi : i ∈ b.I) :
    (∑ F ∈ (labels b i).powerset.filter (fun F => modulus F ≤ L),
      rate b.p F / (modulus F:ℝ)) ≤ 1 + Real.log L := by
  let V := (labels b i).powerset.filter fun F => modulus F ≤ L
  have hp (F) (hF : F ∈ V) : F ⊆ b.M :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1).trans (small hi)
  have he (F) (hF : F ∈ V) : Primes F := fun _ h => s.prime _ (hp F hF h)
  have hinj : Set.InjOn modulus (V : Set (Finset ℕ)) := by
    intro F hF G hG h
    exact (Nat.primeFactors_prod (he F hF)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (he G hG)))
  have hs : V.image modulus ⊆ Finset.Icc 1 L := by
    intro n hn
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨PoolResidue.pos (he F hF),(Finset.mem_filter.mp hF).2⟩
  calc
    _ = ∑ n ∈ V.image modulus, (n:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [PoolShort.unit s (hp F hF) (Finset.mem_filter.mp hF).2,one_div]
    _ ≤ ∑ n ∈ Finset.Icc 1 L, (n:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (harmonic L:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log L

set_option maxHeartbeats 650000 in
theorem upper (hi : i ∈ b.I) :
    PoolWeighted.harmonic b i ≤ 1 + Real.log L + (2:ℝ)^(labels b i).card / L := by
  rw [PoolWeighted.harmonic,← Finset.sum_filter_add_sum_filter_not
    (labels b i).powerset (fun F => modulus F ≤ L)]
  exact add_le_add (small_sum s hi) (long_bound s hi)

end BPSW.PoolSeries
end

/- Adapted from BPSW.PoolEuler in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PoolEuler

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have hx' : 0 < x+1 := by positivity
  calc
    _ ≤ 1/(x*(x+1)) := by
      apply one_div_le_one_div_of_le (mul_pos hx hx')
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
    _ = _ := by
      field_simp
      ring

private theorem reciprocal_sum (n : ℕ) :
    (∑ r ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(r : ℝ)^2) ≤ 1 - 1/(↑(n+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (show 1 ≤ n+1 by omega)]
    have hs := reciprocal_step (x := (↑(n+1 : ℕ) : ℝ)) (by positivity)
    push_cast at ih hs ⊢
    linarith only [ih,hs]

theorem bound {S : Finset ℕ} (h : ∀ r ∈ S, 1 < r) :
    (∏ r ∈ S, ((4/(r : ℝ))^2 + 1)) ≤ Real.exp 16 := by
  let n := S.sup id
  have hSubset : S ⊆ Finset.Ioc 1 (n+1) := by
    intro r hr
    have hrn : r ≤ n := Finset.le_sup (f := id) hr
    exact Finset.mem_Ioc.mpr ⟨h r hr,hrn.trans (Nat.le_succ n)⟩
  have hSum : (∑ r ∈ S, (1 : ℝ)/(r : ℝ)^2) ≤ 1 := by
    calc
      _ ≤ ∑ r ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(r : ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by positivity)
      _ ≤ 1 - 1/(↑(n+1 : ℕ) : ℝ) := reciprocal_sum n
      _ ≤ _ := sub_le_self _ (by positivity)
  have hScale : (∑ r ∈ S, (4/(r : ℝ))^2) = 16 * ∑ r ∈ S, (1 : ℝ)/(r : ℝ)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [div_pow]; ring
  calc
    _ = ∏ r ∈ S, (1 + (4/(r : ℝ))^2) := Finset.prod_congr rfl fun _ _ => add_comm _ _
    _ ≤ Real.exp (∑ r ∈ S, (4/(r : ℝ))^2) := Real.prod_one_add_le_exp_sum _ (fun _ => sq_nonneg _)
    _ ≤ _ := by
      rw [hScale]
      exact Real.exp_le_exp.mpr (by linarith only [hSum])

end BPSW.PoolEuler
end

/- Adapted from BPSW.PoolDyadic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.PoolDyadic

set_option maxHeartbeats 600000 in
private theorem Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]

set_option maxHeartbeats 600000 in
private theorem sum_mangoldt (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, vonMangoldt m) ≤ 6*(N : ℝ) := by
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  calc
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast, Icc_eq_Ioc]
    _ ≤ (Real.log 4 + 4)*(N : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ (6 : ℝ)) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
private theorem segment {H : ℕ} (hH : 0 < H) (k : ℕ) :
    (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (m : ℝ)^k) ≤
      6*(↑(2*H : ℕ) : ℝ)/(H : ℝ)^k := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc
    _ ≤ ∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (H : ℝ)^k := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hHm : (H : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (pow_pos hH' _) (pow_le_pow_left₀ hH'.le hHm _)
    _ = (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m) / (H : ℝ)^k := (Finset.sum_div ..).symm
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
        (sum_mangoldt _)) (by positivity)
      · intro m hm
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
      · exact fun _ _ _ => vonMangoldt_nonneg

set_option maxHeartbeats 600000 in
theorem first (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (2^n), vonMangoldt m / (m : ℝ)) ≤ 12*(n : ℝ) := by
  rw [Icc_eq_Ioc]
  induction n with
  | zero =>
    rw [pow_zero, ← Icc_eq_Ioc]
    simp
  | succ n ih =>
    rw [pow_succ', ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2^n))
      (show 2^n ≤ 2*2^n by omega)]
    have hBlock :
        (∑ m ∈ Finset.Ioc (2^n) (2*2^n), vonMangoldt m / (m : ℝ)) ≤ 12 := by
      have hh := segment (H := 2^n) (by positivity) 1
      simp only [pow_one] at hh
      refine hh.trans_eq ?_
      push_cast
      field_simp
      norm_num
    rw [Nat.cast_succ]
    linarith only [ih,hBlock]

set_option maxHeartbeats 600000 in
private theorem segment_sq {H : ℕ} (hH : 0 < H) :
    (∑ m ∈ Finset.Ioc H (2*H), vonMangoldt m / (m : ℝ)^2) ≤ 12/(H : ℝ) := by
  refine (segment hH 2).trans_eq ?_
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  push_cast
  field_simp
  norm_num

set_option maxHeartbeats 600000 in
private theorem tail_aux (n : ℕ) {H X : ℕ} (hH : 0 < H) (hX : X ≤ H*2^n) :
    (∑ m ∈ Finset.Ioc H X, vonMangoldt m / (m : ℝ)^2) ≤ 24/(H : ℝ) := by
  induction n generalizing H X with
  | zero =>
    have hEmpty : Finset.Ioc H X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hmH,hmX⟩ := Finset.mem_Ioc.mp hm
      rw [pow_zero, mul_one] at hX
      omega
    rw [hEmpty, Finset.sum_empty]
    positivity
  | succ n ih =>
    have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    by_cases hCut : X ≤ 2*H
    · have hSubset : Finset.Ioc H X ⊆ Finset.Ioc H (2*H) := fun m hm =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2.trans hCut⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hSubset
        (fun _ _ _ => div_nonneg vonMangoldt_nonneg (sq_nonneg _))).trans (segment_sq hH)).trans
        (div_le_div_of_nonneg_right (by norm_num) hH'.le)
    · have hNext : X ≤ (2*H)*2^n := by
        simpa only [pow_succ', mul_left_comm, mul_assoc] using hX
      rw [← Finset.sum_Ioc_consecutive _ (show H ≤ 2*H by omega) (le_of_not_ge hCut)]
      calc
        _ ≤ 12/(H : ℝ) + 24/(↑(2*H : ℕ) : ℝ) := add_le_add (segment_sq hH) (ih (by omega) hNext)
        _ = _ := by
          push_cast
          field_simp
          norm_num

set_option maxHeartbeats 600000 in
theorem tail {H : ℕ} (h : 0 < H) (X : ℕ) :
    (∑ m ∈ Finset.Ioc H X, vonMangoldt m / (m : ℝ)^2) ≤ 24/(H : ℝ) := by
  apply tail_aux X h
  have h1 : (1 : ℕ) ≤ H := h
  exact (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^X) h1)

end BPSW.PoolDyadic
end

/- Adapted from BPSW.PoolLarge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction BPSW.PoolCarrier

namespace BPSW.PoolLarge

variable {X m Q : ℕ} {S : Finset ℕ} {C : ℝ}

set_option maxHeartbeats 650000 in
theorem reciprocal (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hm : 0 < m) :
    (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ (1+Real.log X)/m := by
  let f (r : ℕ) := (r-1)/m
  let I := progression S m
  have he (r) (hr : r ∈ I) : m * f r = r-1 :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
  have hpos (r) (hr : r ∈ I) := hs r (Finset.mem_filter.mp hr).1
  have hf (r) (hr : r ∈ I) : 0 < f r := by
    have hh := he r hr
    have h := hpos r hr
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    omega
  have hsub : I.image f ⊆ Finset.Icc 1 X := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨hf r hr,(Nat.div_le_self _ _).trans
      ((Nat.sub_le _ _).trans (hpos r hr).2)⟩
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro r hr s ht hh
    have hu := he r hr
    rw [hh,he s ht] at hu
    have := (hpos r hr).1
    have := (hpos s ht).1
    omega
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  calc
    _ ≤ ∑ t ∈ I.image f, (t:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun r hr => ?_
      have ht := hf r hr
      have hh := (hpos r hr).1
      rw [one_div,inv_mul_eq_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      exact_mod_cast (he r hr).trans_le (Nat.sub_le r 1)
    _ ≤ ∑ t ∈ Finset.Icc 1 X, (t:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (harmonic X:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log X

set_option maxHeartbeats 650000 in
theorem price_bound (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hq : 0 < Q)
    (hu : ∀ m ≤ Q, IsPrimePow m → (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ C/m) :
    price X S ≤ 24*C^2 + 24*(1+Real.log X)^2/Q := by
  let f (m : ℕ) := vonMangoldt m * (∑ r ∈ progression S m, 1/(r:ℝ))^2
  have he : price X S = ∑ m ∈ Finset.Ioc 1 X, f m := by
    symm
    refine Finset.sum_subset (Finset.Ioc_subset_Icc_self) ?_
    intro m hm hn
    simp only [Finset.mem_Icc,Finset.mem_Ioc] at hm hn
    have hh : m = 1 := by omega
    simp [f,hh]
  have hb (m : ℕ) {c : ℝ} (h : IsPrimePow m →
      (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ c/m) :
      f m ≤ vonMangoldt m / (m:ℝ)^2 * c^2 := by
    by_cases hm : IsPrimePow m
    · have hpos : 0 ≤ ∑ r ∈ progression S m, 1/(r:ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (h hm) 2)
        (vonMangoldt_nonneg (n := m))).trans_eq (by ring)
    simp [f,vonMangoldt_eq_zero_iff.mpr hm]
  rw [he,← Finset.sum_filter_add_sum_filter_not _ (fun m => m ≤ Q)]
  apply add_le_add
  · have hh := PoolDyadic.tail (by decide : 0 < 1) X
    rw [Nat.cast_one,div_one] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg C))
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun m => m ≤ Q) (Finset.Ioc 1 X))
      (fun _ _ _ => mul_nonneg (div_nonneg vonMangoldt_nonneg (sq_nonneg _)) (sq_nonneg C)))
    exact Finset.sum_le_sum fun m hm => hb m (hu m (Finset.mem_filter.mp hm).2)
  · rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (PoolDyadic.tail hq X) (sq_nonneg _))
    rw [Finset.sum_mul]
    have hsub : (Finset.Ioc 1 X).filter (fun m => ¬m ≤ Q) ⊆ Finset.Ioc Q X := by
      intro m hm
      obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hr,(Finset.mem_Ioc.mp hl).2⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (div_nonneg vonMangoldt_nonneg (sq_nonneg _)) (sq_nonneg _)))
    exact Finset.sum_le_sum fun m hm => hb m (fun _ =>
      reciprocal hs (hq.trans (Finset.mem_Ioc.mp (hsub hm)).1))

end BPSW.PoolLarge
end

/- Adapted from BPSW.PoolNumeric in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolSelect

open BPSW.PoolEnergy BPSW.PoolCarrier
namespace BPSW.PoolNumeric

variable {X L D R Q : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {A H C : ℝ}

set_option maxHeartbeats 650000 in
theorem overlap (s : Data b w X) (cov : PoolShort.Cover b L)
    (hw : ∀ i ∈ b.I, (w i).card ≤ D) (hr : ∀ i ∈ b.I, modulus (w i) ≤ R)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H) :
    cost (draw b) (PoolTrim.common w) ≤
      (b.I.card:ℝ) * ((R:ℝ)/b.ρ + (2:ℝ)^D * X * (1 + Real.log L + H)) := by
  obtain ⟨i,hi⟩ := b.nonempty
  have hn := Real.log_nonneg (by exact_mod_cast cov.pos : (1:ℝ) ≤ L)
  have hh : 0 ≤ H := le_trans (by positivity) (ht i hi)
  exact PoolWeighted.price_bound s (by positivity) hw hr fun j hj =>
    (PoolSeries.upper cov hj).trans (add_le_add le_rfl (ht j hj))

set_option maxHeartbeats 650000 in
theorem energy (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H)
    (hq : 0 < Q) (hu : ∀ m ≤ Q, IsPrimePow m →
      (∑ r ∈ PoolCarrier.progression S m, 1/(r:ℝ)) ≤ C/m)
    (hr : ∀ F ∈ front b L, ∀ r ∈ S,
      (HitPool.links (active b F) w r:ℝ) ≤ (A * factor F) * (1/(r:ℝ))) :
    cost (draw b) (logsum w) ≤
      (b.I.card:ℝ) * (((D:ℝ)^2*Real.log X)/b.ρ + X*((D:ℝ)^2*Real.log X)*H) +
      (A^2 * (24*C^2+24*(1+Real.log X)^2/Q)) * Real.exp 16 := by
  have ht' (i) (h : i ∈ b.I) := (PoolShort.long_bound cov h).trans (ht i h)
  refine (PoolEnergy.price_bound s cov hx hi hs hw ht' hr).trans (add_le_add le_rfl ?_)
  have hg : 0 ≤ PoolCarrier.price X S :=
    Finset.sum_nonneg fun m _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have he : multiplier b ≤ Real.exp 16 :=
    PoolEuler.bound (fun r h => (s.prime r h).one_lt)
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg A) hg)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PoolLarge.price_bound hs hq hu) (sq_nonneg _)) (Real.exp_pos _).le)

end BPSW.PoolNumeric
end

/- Adapted from BPSW.PrimePair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSelect BPSW.PrimeCharge

namespace BPSW.PrimePair

variable {X L D R Z Q j : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ}
    {H Y : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def upper (X D Z Q j N : ℕ) (ρ H Y : ℝ) :=
  (N:ℝ) * (((D:ℝ)^2*Real.log X)/ρ + X*((D:ℝ)^2*Real.log X)*H) +
    ((2 * PrimeCharge.fee X Y)^2 *
      (24*((j:ℝ) * (7056 / Real.log Z))^2+24*(1+Real.log X)^2/Q)) * Real.exp 16

set_option maxHeartbeats 650000 in
theorem energy (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X)
    (hp : Primes b.I) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ X ∧ r ∉ b.M ∧ Y ≤ (X:ℝ)/(L*r))
    (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H)
    (hq : 0 < Q) (hz : 1 < Z) (hl : Q^2 ≤ Z) (hj : X ≤ Z*2^j) (hy : 1 < Y) :
    cost (draw b) (logsum w) ≤ upper X D Z Q j b.I.card b.ρ H Y := by
  refine PoolNumeric.energy s cov hx hi (fun r hr =>
    ⟨(hs r hr).1.one_lt,(hs r hr).2.2.1⟩) hw ht hq ?_ ?_
  · refine fun m hm h => reciprocal hz hl (fun r hr => ?_) hm h
    obtain ⟨hr',hv,hu,_⟩ := hs r hr
    exact ⟨hr',hv,hu.trans hj⟩
  · intro F hF r hr
    obtain ⟨hr',_,_,hn,he⟩ := hs r hr
    exact charges s hp hF hr' hn hy he

end BPSW.PrimePair
end

/- Adapted from BPSW.PoolOutput in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolClass BPSW.PoolSelect BPSW.PoolTrim
open BPSW.PaidFamily BPSW.PoolSupply BPSW.PoolPrepare

namespace BPSW.PoolOutput

variable {X : ℕ} {d : Draw} {u : Source X d}

set_option maxHeartbeats 850000 in
structure Plan (u : Source X d) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  G : ℝ
  M : ℝ
  R : ℕ
  t : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ u.S, z ≤ r
  width : ∀ i ∈ d.I, (w u i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log (size d/8)
  small : 2*(a*(2*G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ z
  cap : ∀ i ∈ d.I, modulus (w u i) ≤ R
  product : 16*T*R ≤ size d
  hC : 0 < C
  hM : 0 < M
  hR : 0 < R
  ht : 0 < t
  fixed : 8*(t:ℝ)*R ≤ size d
  energy : cost d (logsum (w u)) ≤ (C/16)*(d.I.card:ℝ)^2
  overlap : cost d (common (w u)) ≤ (G/64)*(d.I.card:ℝ)^2
  middle : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ M
  large : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ T/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h T G D ≤ (T/8)*((degree:ℝ)+1)

set_option maxHeartbeats 850000 in
structure Result (q : Plan u) where
  f : Family X
  sub : f.W ⊆ d.I
  high : f.S ⊆ u.S
  paid : ∃ J ⊆ d.B, (J.card:ℝ) ≤ 4*q.M ∧ PoolRestrict.paid f ⊆ u.A ∪ J
  o : Outcome f q.t q.G
  n : size d ≤ 4*(f.W.card:ℝ)
  width : ∀ i ∈ f.W, (labels f i).card ≤ q.D
  cap : ∀ i ∈ f.W, modulus (labels f i) ≤ q.R
  overlap : 4*weight f.W (labels f) ≤ q.G*(f.W.card:ℝ)^2
  energy : PoolCoins.energy f.W (labels f) ≤ q.C*(f.W.card:ℝ)^2

set_option maxHeartbeats 850000 in
theorem select (q : Plan u) : Nonempty (Result q) := by
  obtain ⟨a,_,hn,hw,he,hm⟩ := PoolSelect.choose d (w u)
    (div_pos q.hG (by norm_num)) (div_pos q.hC (by norm_num)) q.hM q.overlap q.energy q.middle
  have hp := size_pos d
  have hpos : (hits d a).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (by linarith only [hn,hp] : (0:ℝ) < (hits d a).card))
  let f := family u hpos
  have hsub : f.W ⊆ d.I := PoolSupply.sub a
  have hov : 4*weight f.W (labels f) ≤ q.G*(f.W.card:ℝ)^2 := by
    rw [(PoolSupply.pair u hpos).1]
    change 4*weight (hits d a) (w u) ≤ q.G*((hits d a).card:ℝ)^2
    linarith only [hw]
  have hcap (i) (hi : i ∈ f.W) : modulus (labels f i) ≤ q.R := by
    rw [PoolSupply.eq u hpos hi]
    exact q.cap i (hsub hi)
  have hc : 4*(q.t*q.R) ≤ 3*f.W.card := by
    have hh : 4*((q.t:ℝ)*q.R) ≤ 3*((hits d a).card:ℝ) := by
      linarith only [q.fixed,hn,hp]
    exact_mod_cast hh
  obtain ⟨o⟩ := prepare q.hG hov q.ht q.hR hc hcap
  refine ⟨⟨f,hsub,PoolSupply.high u hpos,
    ⟨d.B ∩ a,Finset.inter_subset_left,hm,PoolSupply.paid u hpos⟩,o,hn,?_,hcap,hov,?_⟩⟩
  · intro i hi
    rw [PoolSupply.eq u hpos hi]
    exact q.width i (hsub hi)
  · rw [(PoolSupply.pair u hpos).2]
    change PoolCoins.energy (hits d a) (w u) ≤ q.C*((hits d a).card:ℝ)^2
    linarith only [he]

variable {q : Plan u} (b : Result q)

set_option maxHeartbeats 850000 in
noncomputable def input (b : Result q) : PoolReady.Data b.f q.G where
  D := q.D
  z := q.z
  a := q.a
  h := q.h
  T := q.T
  K := q.K
  degree := q.degree
  s := q.s
  m := q.m
  qmax := q.qmax
  C := q.C
  V := q.V
  ha := q.ha
  hh := q.hh
  hG := q.hG
  hT := q.hT
  hz := q.hz
  hs := fun r hr => q.hs r (b.high hr)
  width := b.width
  pop := q.pop.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos (size_pos d) (by norm_num)) (by linarith only [b.n])) (by norm_num))
  small := q.small
  floor := q.floor
  product := by
    intro i hi
    have hh := (supports b.f).large
    have hp : 0 < q.h := lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))) q.hh
    have hn := Finset.card_pos.mpr b.f.nonempty
    refine le_trans ?_ (one_le_pow₀ ((one_le_div (sq_pos_of_pos hp)).mpr q.large))
    have hr : (∏ r ∈ labels b.f i, (r:ℝ)) ≤ q.R := by
      simpa only [modulus,Nat.cast_prod,id_eq] using (Nat.cast_le (α := ℝ)).mpr (b.cap i hi)
    refine le_trans (mul_le_mul_of_nonneg_left hr (by have := q.hT; positivity)) ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith only [q.product,b.n]
  energy := b.energy
  hC := q.hC.le
  overlap := b.overlap
  large := q.large
  degree_bound := q.degree_bound
  pos := q.pos
  pair := q.pair
  count := q.count
  risk := q.risk

end BPSW.PoolOutput
end

/- Adapted from BPSW.PrimeInput in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.NegFifteenFullNeighbours

namespace BPSW.PrimeInput

set_option maxHeartbeats 650000 in
def low (Z : ℕ) := (Finset.Icc 3 Z).filter Nat.Prime
set_option maxHeartbeats 650000 in
def mid (T Z : ℕ) := (low Z).filter fun r => T < r
set_option maxHeartbeats 650000 in
def high (Z R : ℕ) := (Finset.Ioc Z R).filter Nat.Prime
set_option maxHeartbeats 650000 in
def plus (Z i : ℕ) := (i+1).primeFactors ∩ low Z
set_option maxHeartbeats 650000 in
def minus (Z i : ℕ) := (i-1).primeFactors ∩ low Z
set_option maxHeartbeats 650000 in
def small (T Z i : ℕ) := (plus Z i ∪ minus Z i).filter fun r => r ≤ T
set_option maxHeartbeats 650000 in
def medium (T Z i : ℕ) := mid T Z ∩ plus Z i
set_option maxHeartbeats 650000 in
def large (Z R i : ℕ) := (i+1).primeFactors ∩ high Z R
set_option maxHeartbeats 650000 in
noncomputable def prob (T r : ℕ) := if r ≤ T then (1:ℝ)/2 else (T:ℝ)/r

set_option maxHeartbeats 650000 in
structure Supply (X T Z R : ℕ) where
  I : Finset ℕ
  nonempty : I.Nonempty
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  ht : 3 ≤ T
  hz : T ≤ Z
  smooth : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i-1 → r ≤ T
  cap : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i+1 → Z < r → r ≤ R
  simple : ∀ i ∈ I, ∀ r : ℕ, r.Prime → Z < r → ¬r^2 ∣ i+1

variable {X T Z R i r : ℕ}

set_option maxHeartbeats 650000 in
theorem mem_low : r ∈ low Z ↔ r.Prime ∧ 3 ≤ r ∧ r ≤ Z := by
  simp only [low,Finset.mem_filter,Finset.mem_Icc]
  tauto

set_option maxHeartbeats 650000 in
theorem mem_high : r ∈ high Z R ↔ r.Prime ∧ Z < r ∧ r ≤ R := by
  simp only [high,Finset.mem_filter,Finset.mem_Ioc]
  tauto

set_option maxHeartbeats 650000 in
theorem apart (hi : 1 < i) (Z : ℕ) : Disjoint (minus Z i) (plus Z i) := by
  refine Finset.disjoint_left.mpr fun r hr hh => ?_
  have h := (mem_low.mp (Finset.mem_inter.mp hr).2).2.1
  have ha := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hr).1
  have hb := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hh).1
  have hc : r ∣ 2 := by
    rw [show 2 = (i+1)-(i-1) by omega]
    exact Nat.dvd_sub hb ha
  have := Nat.le_of_dvd (by decide : 0 < 2) hc
  omega

variable (s : Supply X T Z R)
include s

set_option maxHeartbeats 650000 in
theorem pred (hi : i ∈ s.I) (hr : r ∈ minus Z i) : r ≤ T :=
  s.smooth _ hi _ (mem_low.mp (Finset.mem_inter.mp hr).2).1
    (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hr).1)

set_option maxHeartbeats 650000 in
theorem split (hi : i ∈ s.I) :
    plus Z i ∪ minus Z i = small T Z i ∪ medium T Z i := by
  ext r
  simp only [small,medium,mid,Finset.mem_union,Finset.mem_filter,Finset.mem_inter]
  by_cases h : r ≤ T
  · simp [h,not_lt.mpr h]
  · have hh : r ∉ minus Z i := fun e => h (pred s hi e)
    have hu : r ∈ plus Z i → r ∈ low Z := fun e => (Finset.mem_inter.mp e).2
    simp [h,hh,lt_of_not_ge h,and_iff_right_of_imp hu]

set_option maxHeartbeats 650000 in
theorem mass (hi : i ∈ s.I) :
    PoolSigns.mass (prob T) (plus Z i) (minus Z i) =
      (1/2:ℝ)^(small T Z i).card * ((T:ℝ)^(medium T Z i).card / modulus (medium T Z i)) := by
  have ha : (∏ r ∈ minus Z i, (1-prob T r)) = ∏ r ∈ minus Z i, prob T r := by
    refine Finset.prod_congr rfl fun r h => ?_
    rw [prob,if_pos (pred s hi h)]
    norm_num
  have hh := (s.signs i hi).1
  have hd : Disjoint (small T Z i) (medium T Z i) := by
    exact Finset.disjoint_left.mpr fun r h he =>
      (not_lt.mpr (Finset.mem_filter.mp h).2) (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
  rw [PoolSigns.mass,ha,← Finset.prod_union (apart (by omega : 1 < i) Z).symm,
    split s hi,Finset.prod_union hd]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ h => if_pos (Finset.mem_filter.mp h).2
  · have he : (∏ r ∈ medium T Z i, prob T r) = ∏ r ∈ medium T Z i, (T:ℝ)/r :=
      Finset.prod_congr rfl fun _ h =>
        if_neg (not_le.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
    rw [he,Finset.prod_div_distrib,Finset.prod_const,modulus,Nat.cast_prod]

end BPSW.PrimeInput
end

/- Adapted from BPSW.PrimeDraw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PrimeInput

namespace BPSW.PrimeDraw

variable {X T Z R L i j r : ℕ} {s : Supply X T Z R}

set_option maxHeartbeats 650000 in
structure Marginal (s : Supply X T Z R) where
  ρ : ℝ
  pos : 0 < ρ
  lower : ∀ i ∈ s.I, ρ * (2:ℝ)^(small T Z i).card * modulus (medium T Z i) ≤
    (T:ℝ)^(medium T Z i).card

set_option maxHeartbeats 650000 in
theorem point (ht : 3 ≤ T) (r : ℕ) : 0 < prob T r ∧ prob T r ≤ 1 := by
  unfold prob
  split
  · norm_num
  next h =>
    have h1 : 0 < T := by omega
    have h2 : T < r := by omega
    exact ⟨div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr (h1.trans h2)),div_le_one_of_le₀ (by exact_mod_cast h2.le) (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 650000 in
noncomputable def base (v : Marginal s) : Base where
  I := s.I
  M := low Z
  B := mid T Z
  U := plus Z
  V := minus Z
  p := prob T
  ρ := v.ρ
  pos := v.pos
  nonempty := s.nonempty
  hb := Finset.filter_subset _ _
  hu _ _ := Finset.inter_subset_right
  hv _ _ := Finset.inter_subset_right
  hd _ hi := apart ((by decide : 1 < 13).trans (s.signs _ hi).1) _
  hp r _ := ⟨(point s.ht r).1.le,(point s.ht r).2⟩
  hm := by
    intro i hi
    have hp : 0 < modulus (medium T Z i) := Finset.prod_pos fun q h =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1).pos
    rw [mass s hi,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),
      le_div_iff₀ (by positivity)]
    exact v.lower i hi

variable (v : Marginal s)

set_option maxHeartbeats 650000 in
theorem fair : PoolExpand.Fair (base v) where
  pos r _ := (point s.ht r).1
  half := by
    intro i hi r hr
    change 1 - prob T r = prob T r
    rw [prob,if_pos (pred s hi hr)]
    norm_num

set_option maxHeartbeats 650000 in
theorem cover (hl : 0 < L) (hu : L ≤ T) : PoolShort.Cover (base v) L :=
  PoolShort.cover (fair v) (fun _ h => (mem_low.mp h).1) hl hu fun _ _ => rfl

set_option maxHeartbeats 650000 in
noncomputable def source (v : Marginal s) : PoolSupply.Source X (draw (base v)) where
  A := low T
  S := high Z R
  prime := s.prime
  signs := s.signs
  interval := s.interval
  high _ h := s.ht.trans (s.hz) |>.trans_lt (mem_high.mp h).2.1
  simple _ h i hi := s.simple i hi _ (mem_high.mp h).1 (mem_high.mp h).2.1
  low := by
    intro i hi r hr he hd
    have hh := s.smooth _ hi _ hr hd
    have h2 := hr.two_le
    have hu := (s.signs _ hi).1
    refine ⟨mem_low.mpr ⟨hr,by omega,hh⟩,Finset.mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,
      mem_low.mpr ⟨hr,by omega,hh.trans s.hz⟩⟩,?_⟩
    exact fun h => (not_lt.mpr (hh.trans s.hz)) (mem_high.mp h).2.1
  other := by
    intro i hi r hr he hd hn
    have h2 := hr.two_le
    have hh : r ≤ Z := le_of_not_gt fun h =>
      hn (mem_high.mpr ⟨hr,h,s.cap _ hi r hr hd h⟩)
    have hl := (mem_low (Z := Z)).mpr ⟨hr,by omega,hh⟩
    have hp : r ∈ plus Z i :=
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,hl⟩
    refine ⟨?_,Finset.mem_insert_of_mem hp⟩
    rcases le_or_gt r T with hu|hu
    · exact Finset.mem_union_left _ (mem_low.mpr ⟨hr,by omega,hu⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl,hu⟩)

set_option maxHeartbeats 650000 in
private theorem successor (h : r ∣ i+1) (g : r ∣ j+1) : Nat.ModEq r j i :=
  Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr g).trans
    (Nat.modEq_zero_iff_dvd.mpr h).symm)

set_option maxHeartbeats 650000 in
theorem data : PoolResidue.Data (base v) (large Z R) X where
  fair := fair v
  cap i hi := (Nat.le_succ i).trans (s.interval i hi).1
  prime _ h := (mem_low.mp h).1
  high _ _ _ h := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
  split _ _ := Finset.disjoint_left.mpr fun _ hr h =>
    (not_lt.mpr (mem_low.mp hr).2.2) (mem_high.mp (Finset.mem_inter.mp h).2).2.1
  localLow := by
    intro i hi j hj r hr
    rcases Finset.mem_union.mp hr with h|h
    · obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
      exact successor (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hu).1)
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
    have hh := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors
      (Finset.mem_inter.mp hu).1)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)).symm
    have hx : Nat.ModEq r (j-1+1) (i-1+1) := hh.add_right 1
    rwa [Nat.sub_add_cancel (s.prime j hj).pos,Nat.sub_add_cancel (s.prime i hi).pos] at hx
  localHigh := by
    intro i _ j _ r hr
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp hr
    exact successor (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hl).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hu).1)

end BPSW.PrimeDraw
end

/- Adapted from BPSW.PrimeWidth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeWidth

theorem bound {F : Finset ℕ} (k : ℕ) (h : MasterCrt.Primes F) :
    ((2 : ℕ)^F.card)^k ≤ (2^k)^(2^k) * MasterCrt.modulus F := by
  let B : ℕ := 2^k
  let S := F.filter fun r => r < B
  let T := F.filter fun r => ¬r < B
  have hB : 1 ≤ B := by exact pow_pos (by decide : 0 < (2 : ℕ)) _
  have hCard : S.card ≤ B := by
    have hs : S ⊆ Finset.range B := fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    simpa only [Finset.card_range] using Finset.card_le_card hs
  have hCards : S.card + T.card = F.card := Finset.card_filter_add_card_filter_not _
  have hLarge : B^T.card ≤ modulus T := by
    calc
      _ = ∏ _r ∈ T, B := (Finset.prod_const B).symm
      _ ≤ _ := Finset.prod_le_prod' fun r hr => le_of_not_gt (Finset.mem_filter.mp hr).2
  have hSmall : 1 ≤ modulus S := Finset.prod_pos fun p hp => (h p (Finset.mem_filter.mp hp).1).pos
  have hProd : modulus S * modulus T = modulus F :=
    Finset.prod_filter_mul_prod_filter_not F (fun r => r < B) id
  calc
    _ = B^F.card := by
      change ((2 : ℕ)^F.card)^k = ((2 : ℕ)^k)^F.card
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = B^S.card * B^T.card := by rw [← pow_add, hCards]
    _ ≤ B^B * modulus T := Nat.mul_le_mul (Nat.pow_le_pow_right hB hCard) hLarge
    _ ≤ B^B * (modulus S * modulus T) := Nat.mul_le_mul_left _
      (by simpa only [one_mul] using Nat.mul_le_mul_right (modulus T) hSmall)
    _ = _ := by rw [hProd]

end BPSW.PrimeWidth
end

/- Adapted from BPSW.PrimeSpread in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeSpread

variable {X T Z R k W i : ℕ} (u : Supply X T Z R)
include u

set_option maxHeartbeats 650000 in
theorem upper (hi : i ∈ u.I) :
    modulus (plus Z i ∪ minus Z i) ≤ X^2 := by
  have hh := (u.signs i hi).1
  have hx := (u.interval i hi).1
  have hdiv {F : Finset ℕ} {n : ℕ} (h : F ⊆ n.primeFactors) (hn : 0 < n) :
      modulus F ≤ n := Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n))
  rw [modulus,Finset.prod_union (apart (by omega : 1 < i) Z).symm,sq]
  exact Nat.mul_le_mul ((hdiv (n := i+1) Finset.inter_subset_left (by omega)).trans hx)
    ((hdiv (n := i-1) Finset.inter_subset_left (by omega)).trans (by omega))

set_option maxHeartbeats 650000 in
theorem width (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hi : i ∈ u.I) :
    2^(plus Z i ∪ minus Z i).card ≤ W := by
  have hp : Primes (plus Z i ∪ minus Z i) := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h <;>
      exact (mem_low.mp (Finset.mem_inter.mp h).2).1
  exact (Nat.pow_le_pow_iff_left hk.ne').mp ((PrimeWidth.bound k hp).trans
    ((Nat.mul_le_mul_left _ (upper u hi)).trans hw))

set_option maxHeartbeats 650000 in
noncomputable def marginal (u : Supply X T Z R)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) {ρ : ℝ} (hp : 0 < ρ)
    (hl : ∀ i ∈ u.I, ρ * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card) :
    Marginal u where
  ρ := ρ
  pos := hp
  lower := by
    intro i hi
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Finset.card_filter_le (plus Z i ∪ minus Z i) (fun r => r ≤ T))
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hp.le) (Nat.cast_nonneg _)) (hl i hi)
    exact_mod_cast hh.trans (width u hk hw hi)

end BPSW.PrimeSpread
end

/- Adapted from BPSW.PrimeMiddle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput

namespace BPSW.PrimeMiddle

set_option maxHeartbeats 600000 in
private theorem mem_mid {T Z r : ℕ} (ht : 3 ≤ T) :
    r ∈ mid T Z ↔ r.Prime ∧ T < r ∧ r ≤ Z := by
  rw [mid, Finset.mem_filter, mem_low]
  constructor
  · rintro ⟨⟨hp,_,hz⟩,hr⟩
    exact ⟨hp,hr,hz⟩
  · rintro ⟨hp,hr,hz⟩
    exact ⟨⟨hp,ht.trans hr.le,hz⟩,hr⟩

set_option maxHeartbeats 600000 in
private theorem reciprocal {T : ℕ} (ht : 3 ≤ T) (J : ℕ) :
    (∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
  induction J with
  | zero =>
    simp only [pow_zero, pow_one, Nat.cast_zero, mul_zero]
    have hEmpty : mid T T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨_,hl,hu⟩ := (mem_mid ht).mp hr
      omega
    rw [hEmpty, Finset.sum_empty]
  | succ J ih =>
    let y := T^(2^J)
    have hTy : T ≤ y := by
      calc
        T = T^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 0 < (2 : ℕ)^J by positivity)
    have hy3 : 3 ≤ y := ht.trans hTy
    have hySq : y ≤ y^2 := (pow_one y).symm.trans_le
      (Nat.pow_le_pow_right (by omega : 1 ≤ y) (by decide : 1 ≤ 2))
    have he : T^(2^(J+1)) = y^2 := by
      rw [pow_succ (2 : ℕ), pow_mul]
    have hSplit : mid T (y^2) = mid T y ∪ mid y (y^2) := by
      ext r
      simp only [Finset.mem_union, mem_mid ht, mem_mid hy3]
      by_cases hp : r.Prime
      · simp only [hp, true_and]
        omega
      · simp [hp]
    have hDisjoint : Disjoint (mid T y) (mid y (y^2)) := by
      apply Finset.disjoint_left.mpr
      intro r hr hs
      exact (not_lt_of_ge ((mem_mid ht).mp hr).2.2) ((mem_mid hy3).mp hs).2.1
    have hBlock := ShortHarmonic.bound (mid y (y^2)) y (by omega) (fun r hr => by
      obtain ⟨hp,hl,hu⟩ := (mem_mid hy3).mp hr
      exact ⟨hp,hl,hu.trans (Nat.pow_le_pow_left (Nat.le_succ y) 2)⟩)
    rw [he,hSplit,Finset.sum_union hDisjoint, Nat.cast_succ]
    exact (add_le_add ih hBlock).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem bound {T Z : ℕ} (ht : 3 ≤ T) (J : ℕ) (hz : Z ≤ T^(2^J)) :
    (∑ r ∈ PrimeInput.mid T Z, PrimeInput.prob T r) ≤ 12*(J : ℝ)*T := by
  have hSub : mid T Z ⊆ mid T (T^(2^J)) := fun r hr => by
    obtain ⟨hp,hl,hu⟩ := (mem_mid ht).mp hr
    exact (mem_mid ht).mpr ⟨hp,hl,hu.trans hz⟩
  have hSum : (∑ r ∈ mid T Z, 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
    calc
      _ ≤ ∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal ht J
  calc
    _ = (T : ℝ) * ∑ r ∈ mid T Z, 1/(r : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by
        rw [prob, if_neg (not_le_of_gt ((mem_mid ht).mp hr).2.1), mul_one_div]
    _ ≤ (T : ℝ) * (12*(J : ℝ)) := mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem width {T Z i : ℕ} (ht : 3 ≤ T) (J : ℕ) (hi : i+1 ≤ T^(2^J)) :
    (PrimeInput.medium T Z i).card ≤ 2^J := by
  let F := medium T Z i
  have hSub : F ⊆ (i+1).primeFactors := fun r hr =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp hr).2).1
  have hT : 1 < T := by omega
  apply (Nat.pow_le_pow_iff_right hT).mp
  calc
    T^F.card = ∏ _r ∈ F, T := (Finset.prod_const T).symm
    _ ≤ modulus F := Finset.prod_le_prod' fun r hr =>
      ((mem_mid ht).mp (Finset.mem_inter.mp hr).1).2.1.le
    _ ≤ i+1 := Nat.le_of_dvd (Nat.succ_pos i)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hi

end BPSW.PrimeMiddle
end

/- Adapted from BPSW.PrimeConfig in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeConfig

variable {X T Z R : ℕ} {u : Supply X T Z R} {v : Marginal u}

set_option maxHeartbeats 850000 in
structure Parameters (v : Marginal u) where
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
  H : ℝ
  Y : ℝ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : R ≤ X
  hzX : Z ≤ X
  cap : ∀ i ∈ u.I, modulus (large Z R i) ≤ R
  hD : R < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*R)
  tail : ∀ i ∈ u.I, (2:ℝ)^(plus Z i ∪ minus Z i).card / L ≤ H
  pop : 93 * Real.log X ≤ 100 * Real.log ((u.I.card:ℝ)*v.ρ/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*R ≤ (u.I.card:ℝ)*v.ρ
  hC : 0 < C
  hR : 0 < R
  ht : 0 < t
  fixed : 8*(t:ℝ)*R ≤ (u.I.card:ℝ)*v.ρ
  energy : PrimePair.upper X D Z Q j u.I.card v.ρ H Y ≤ (C/16)*(u.I.card:ℝ)^2
  overlap : (u.I.card:ℝ) * ((R:ℝ)/v.ρ + (2:ℝ)^D * X * (1 + Real.log L + H)) ≤
    (G/64)*(u.I.card:ℝ)^2
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤ (target/8)*((degree:ℝ)+1)

variable (q : Parameters v)

set_option maxHeartbeats 850000 in
theorem width {i : ℕ} (hi : i ∈ u.I) : (large Z R i).card ≤ q.D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z R i).card ≤ modulus (large Z R i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h
  exact (not_le.mpr q.hD) ((Nat.pow_le_pow_right hz h).trans (he.trans (q.cap i hi)))

set_option maxHeartbeats 850000 in
noncomputable def plan (q : Parameters v) : PoolOutput.Plan (source v) where
  D := q.D
  z := Z
  a := q.a
  h := q.h
  T := q.target
  K := q.K
  degree := q.degree
  s := q.s
  m := q.m
  qmax := q.qmax
  C := q.C
  V := q.V
  G := q.G
  M := (2:ℝ)^q.J + 12*q.J*T
  R := R
  t := q.t
  ha := q.ha
  hh := q.hh
  hG := q.hG
  hT := q.hT
  hz := (by decide : 0 < 3).trans_le (u.ht.trans u.hz)
  hs := fun _ h => (mem_high.mp h).2.1.le
  width := fun _ hi => width q hi
  pop := q.pop
  small := q.small
  floor := q.floor
  cap := q.cap
  product := q.product
  hC := q.hC
  hM := by positivity
  hR := q.hR
  ht := q.ht
  fixed := q.fixed
  energy := by
    have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
    have hx := q.hR.trans_le q.hX
    refine le_trans (PrimePair.energy (data v) (cover v q.hL q.hLT) hx u.prime
      (S := high Z R) (fun _ _ => Finset.inter_subset_right) ?_
      (fun _ hi => width q hi) q.tail q.hQ hz q.hZ q.hj q.hY) q.energy
    intro r hr
    obtain ⟨hp,hl,hu⟩ := mem_high.mp hr
    have hL := q.hL
    have hr' := hp.pos
    exact ⟨hp,hl,hu.trans q.hX,fun h => (not_lt.mpr (mem_low.mp h).2.2) hl,
      q.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)))⟩
  overlap := (PoolNumeric.overlap (data v) (cover v q.hL q.hLT)
    (fun _ hi => width q hi) q.cap q.tail).trans q.overlap
  middle := by
    intro i hi
    rw [PoolPrivate.middle]
    have hn := PrimeMiddle.width (Z := Z) u.ht q.J ((u.interval i hi).1.trans q.hJ)
    exact add_le_add (by exact_mod_cast hn :
      ((medium T Z i).card:ℝ) ≤ (2:ℝ)^q.J)
      (PrimeMiddle.bound u.ht q.J (q.hzX.trans q.hJ))
  large := q.large_fee
  degree_bound := q.degree_bound
  pos := q.pos
  pair := q.pair
  count := q.count
  risk := q.risk

set_option maxHeartbeats 850000 in
theorem result : Nonempty (PoolOutput.Result (plan q)) :=
  PoolOutput.select _

end BPSW.PrimeConfig
end

/- Adapted from BPSW.PrimeProduct in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeProduct

variable {X T Z R i : ℕ}

set_option maxHeartbeats 650000 in
theorem pos (Z R i : ℕ) : 0 < modulus (large Z R i) :=
  Finset.prod_pos fun _ h => (mem_high.mp (Finset.mem_inter.mp h).2).1.pos

set_option maxHeartbeats 650000 in
theorem divides (T Z R i : ℕ) :
    modulus (medium T Z i) * modulus (large Z R i) ∣ i+1 := by
  have hd : Disjoint (medium T Z i) (large Z R i) := by
    refine Finset.disjoint_left.mpr fun r hr hu => ?_
    have hl := (mem_low.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1).2.2
    exact (not_lt.mpr hl) (mem_high.mp (Finset.mem_inter.mp hu).2).2.1
  have hs : medium T Z i ∪ large Z R i ⊆ (i+1).primeFactors :=
    Finset.union_subset (Finset.inter_subset_right.trans Finset.inter_subset_left)
      Finset.inter_subset_left
  rw [modulus,modulus,← Finset.prod_union hd]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)

set_option maxHeartbeats 650000 in
theorem power (T Z i : ℕ) : T^(medium T Z i).card ≤ modulus (medium T Z i) := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.le

set_option maxHeartbeats 650000 in
structure Window (u : Supply X T Z X) (A H : ℕ) : Prop where
  single : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A * T^(medium T Z i).card
  joint : ∀ i ∈ u.I, modulus (medium T Z i) * modulus (large Z X i) ≤
    H * T^(medium T Z i).card

variable {u : Supply X T Z X} {A H K : ℕ}

set_option maxHeartbeats 650000 in
theorem window (hm : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A)
    (hk : ∀ i ∈ u.I, K ≤ (medium T Z i).card) (hx : X ≤ H*T^K) :
    Window u A H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  refine ⟨fun i hi => (hm i hi).trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  intro i hi
  exact (Nat.le_of_dvd (by omega : 0 < i+1) (divides T Z X i)).trans
    ((u.interval i hi).1.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hk i hi)))))

set_option maxHeartbeats 650000 in
theorem cap (h : Window u A H) (hi : i ∈ u.I) : modulus (large Z X i) ≤ H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  have hh := (Nat.mul_le_mul_right _ (power T Z i)).trans (h.joint i hi)
  rw [mul_comm H] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

set_option maxHeartbeats 650000 in
theorem shrink {U : Finset ℕ} (hU : U ⊆ u.I)
    (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) (hi : i ∈ U)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ i+1) (hl : Z < r) : r ≤ R := by
  have hu := (Nat.le_of_dvd (by omega : 0 < i+1) hd).trans (u.interval i (hU hi)).1
  have hm : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,mem_high.mpr ⟨hr,hl,hu⟩⟩
  exact (Nat.le_of_dvd (pos Z X i) (Finset.dvd_prod_of_mem id hm)).trans (hn i hi)

set_option maxHeartbeats 650000 in
def restrict (u : Supply X T Z X) {U : Finset ℕ} (hU : U ⊆ u.I)
    (hu : U.Nonempty) (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) : Supply X T Z R where
  I := U
  nonempty := hu
  prime i hi := u.prime i (hU hi)
  signs i hi := u.signs i (hU hi)
  interval i hi := u.interval i (hU hi)
  ht := u.ht
  hz := u.hz
  smooth i hi := u.smooth i (hU hi)
  cap _ hi _ hr hd hl := shrink hU hn hi hr hd hl
  simple i hi := u.simple i (hU hi)

set_option maxHeartbeats 650000 in
theorem sub (hr : R ≤ X) (Z i : ℕ) :
    modulus (large Z R i) ≤ modulus (large Z X i) := by
  have hh : large Z R i ⊆ large Z X i := by
    intro r h
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
    obtain ⟨hp,he,hx⟩ := mem_high.mp hu
    exact Finset.mem_inter.mpr ⟨hl,mem_high.mpr ⟨hp,he,hx.trans hr⟩⟩
  exact Nat.le_of_dvd (pos Z X i) (Finset.prod_dvd_prod_of_subset _ _ _ hh)

end BPSW.PrimeProduct
end

/- Adapted from BPSW.CutoffPad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.CutoffPad

theorem pad {H F : Finset ℕ} {D : ℕ} (h : F ⊆ H) (hd : F.card ≤ D) :
    ∃ t : Fin D → Option (↥H), ∀ f : ℕ → ℕ,
      (∏ i, (t i).elim 1 (fun r => f r.val)) = ∏ r ∈ F, f r := by
  induction D generalizing F with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨fun _ => none, fun f => by simp [hF]⟩
  | succ D ih =>
    rcases F.eq_empty_or_nonempty with hF | ⟨r, hr⟩
    · exact ⟨fun _ => none, fun f => by simp [hF]⟩
    have hsub : F.erase r ⊆ H := (Finset.erase_subset _ _).trans h
    have hcard : (F.erase r).card ≤ D := by
      rw [Finset.card_erase_of_mem hr]
      omega
    obtain ⟨t, ht⟩ := ih hsub hcard
    refine ⟨Fin.cons (some ⟨r, h hr⟩) t, fun f => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, ht f]
    exact Finset.mul_prod_erase F f hr

end BPSW.CutoffPad
end

/- Adapted from BPSW.CutoffTensor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.CutoffTensor

set_option maxHeartbeats 650000 in
theorem transfer {I α β : Type} [Fintype I] [Fintype α] [Fintype β] {D : ℕ}
    (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (t : I → Fin D → α) (hi : Function.Injective t)
    (T : Finset (Fin D → β)) (hT : ∀ x y, (∀ i, K (t x i) (y i) ≠ 0) → y ∈ T)
    {C : ℝ} (hc : ∀ b, (∑ a, K a b) ≤ C) :
    (∑ x, ∏ i, ∑ b, K (t x i) b) ≤ T.card * C^D := by
  let f (z : Fin D → α) (y : Fin D → β) := ∏ i, K (z i) (y i)
  have he (x : I) : (∏ i, ∑ b, K (t x i) b) = ∑ y ∈ T, f (t x) y := by
    refine (Fintype.prod_sum (κ := fun _ : Fin D => β) fun i b => K (t x i) b).trans ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y _ hy
    by_contra hn
    exact hy (hT x y (fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)))
  calc
    _ = ∑ y ∈ T, ∑ x, f (t x) y := by simp_rw [he]; rw [Finset.sum_comm]
    _ ≤ ∑ _y ∈ T, C^D := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ = ∑ z ∈ Finset.univ.image t, f z y :=
          (Finset.sum_image (f := fun z => f z y) hi.injOn).symm
        _ ≤ ∑ z : Fin D → α, f z y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => Finset.prod_nonneg fun i _ => hK _ _
        _ = ∏ i, ∑ a, K a (y i) :=
          (Fintype.prod_sum (κ := fun _ : Fin D => α) fun i a => K a (y i)).symm
        _ ≤ ∏ _i : Fin D, C :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hK _ _) (fun _ _ => hc _)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end BPSW.CutoffTensor
end

/- Adapted from BPSW.CutoffModulus in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.CutoffModulus

variable {n m E a p : ℕ}

set_option maxHeartbeats 650000 in
def small (n : ℕ) := (Finset.Icc 1 (2^n)).filter Nat.Prime
set_option maxHeartbeats 650000 in
def block (n m : ℕ) := small m \ small n
set_option maxHeartbeats 650000 in
def modulus (E n : ℕ) := (∏ p ∈ small n, p)^E

set_option maxHeartbeats 650000 in
theorem mem : p ∈ small n ↔ p.Prime ∧ p ≤ 2^n := by
  simp only [small,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

set_option maxHeartbeats 650000 in
theorem at_block (p : ℕ) (h : p ∈ block n m) :
    p.Prime ∧ 2^n < p ∧ p ≤ 2^m := by
  rw [block,Finset.mem_sdiff,mem,mem] at h
  exact ⟨h.1.1,lt_of_not_ge (fun hh => h.2 ⟨h.1.1,hh⟩),h.1.2⟩

set_option maxHeartbeats 650000 in
theorem pos (E n : ℕ) : 0 < modulus E n :=
  pow_pos (Finset.prod_pos fun _ h => (mem.mp h).1.pos) _

set_option maxHeartbeats 650000 in
theorem factors (he : 0 < E) (p : ℕ) (h : p ∈ (modulus E n).primeFactors) :
    p ≤ 2^n := by
  rw [modulus,Nat.primeFactors_pow _ he.ne',Nat.primeFactors_prod
    (fun _ h => (mem.mp h).1)] at h
  exact (mem.mp h).2

set_option maxHeartbeats 650000 in
theorem split (E : ℕ) (h : n ≤ m) :
    modulus E m = modulus E n * (∏ p ∈ block n m, p)^E := by
  have hs : small n ⊆ small m := fun p hp => mem.mpr
    ⟨(mem.mp hp).1,(mem.mp hp).2.trans (Nat.pow_le_pow_right (by decide) h)⟩
  rw [modulus,modulus,block,← mul_pow,mul_comm,Finset.prod_sdiff hs]

set_option maxHeartbeats 650000 in
theorem divides (E : ℕ) (h : n ≤ m) : modulus E n ∣ modulus E m := by
  rw [split E h]
  exact dvd_mul_right _ _

set_option maxHeartbeats 650000 in
theorem covers (he : n ≤ E) (ha : 0 < a) (hu : a ≤ 2^n) : a ∣ modulus E n := by
  have hs : a.primeFactors ⊆ small n := by
    intro p hp
    obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem.mpr ⟨hh,(Nat.le_of_dvd ha hd).trans hu⟩
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p :=
      (Nat.prod_primeFactors_pow_factorization ha.ne')
    _ ∣ ∏ p ∈ a.primeFactors, p^E := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (le_trans ?_ he)
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact (Nat.pow_le_pow_left (mem.mp (hs hp)).1.two_le _).trans
        ((Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans hu)
    _ ∣ modulus E n := by
      rw [modulus,← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs

set_option maxHeartbeats 650000 in
theorem big (he : n ≤ E) (hn : 1 ≤ n) : 1 < modulus E n := by
  have ht := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  rw [pow_one] at ht
  exact Nat.le_of_dvd (pos E n) (covers he (by decide : 0 < 2) ht)

end BPSW.CutoffModulus
end

/- Adapted from BPSW.CutoffDiscount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.CutoffDiscount

set_option maxHeartbeats 600000 in
private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

set_option maxHeartbeats 600000 in
private theorem exp_neg_two_mul_le_sub {g : ℝ} (hg : 0 ≤ g) (hh : g ≤ 1 / 2) :
    Real.exp (-(2 * g)) ≤ 1 - g := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * g)) (by linarith))
  have h := mul_nonneg hg (show 0 ≤ 1 - 2 * g by linarith)
  nlinarith

set_option maxHeartbeats 600000 in
theorem lower {n R D : ℕ} (hn : 2 ≤ n) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n*R)) :
    Real.exp (-(96 * (D : ℝ) * R)) ≤ ∏ p ∈ P, (1 - 1/(p.totient : ℝ))^D := by
  let g := fun p : ℕ => 1 / (p.totient : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl (p : ℕ) (hP : p ∈ P) : (n : ℝ) / 2 ≤ Real.log p := by
    have hpow : (2 : ℝ)^n ≤ p := by exact_mod_cast (hp p hP).2.1.le
    calc
      _ ≤ (n : ℝ) * Real.log 2 := by
        have h := mul_le_mul_of_nonneg_left log_two_ge_half hn0.le
        linarith
      _ = Real.log ((2 : ℝ)^n) := (Real.log_pow _ _).symm
      _ ≤ Real.log p := Real.log_le_log (by positivity) hpow
  have hg (p : ℕ) (hP : p ∈ P) : 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ 2 / (p : ℝ) := by
    have hpp := (hp p hP).1
    have hp4 : (4 : ℝ) ≤ p := by
      have hfour : 4 ≤ (2 : ℕ)^n := calc
        4 = (2 : ℕ)^2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
      exact_mod_cast hfour.trans (hp p hP).2.1.le
    have hden : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    change 0 ≤ 1 / (p.totient : ℝ) ∧ _
    simp only [g, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
    refine ⟨div_nonneg (by norm_num) hden.le, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · apply (div_le_div_iff₀ hden hp0).2
      linarith
  have hs : (∑ p ∈ P, vonMangoldt p / (p : ℝ)) ≤ 12 * ((n * R : ℕ) : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2^(n*R))) ?_ ?_)
      (PoolDyadic.first (n*R))
    · intro p hP
      exact Finset.mem_Icc.mpr ⟨(hp p hP).1.one_le, (hp p hP).2.2⟩
    · intro p _ _
      exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hr : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 24 * (R : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc
      _ = ∑ p ∈ P, (n : ℝ) * (1 / (p : ℝ)) := Finset.mul_sum ..
      _ ≤ ∑ p ∈ P, 2 * (vonMangoldt p / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        rw [vonMangoldt_apply_prime (hp p hP).1]
        have h := mul_le_mul_of_nonneg_right (hl p hP)
          (show 0 ≤ (2 : ℝ) / p by positivity)
        convert h using 1 <;> ring
      _ = 2 * ∑ p ∈ P, vonMangoldt p / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [Nat.cast_mul] at hs
        linarith
  have ht : (∑ p ∈ P, 2 * g p) ≤ 96 * (R : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, 4 * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        calc
          _ ≤ 2 * (2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (hg p hP).2.2 (by norm_num)
          _ = _ := by ring
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp (∑ p ∈ P, -(D : ℝ) * (2 * g p)) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      linarith
    _ = ∏ p ∈ P, Real.exp (-(D : ℝ) * (2 * g p)) := Real.exp_sum ..
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
      intro p hP
      rw [show -(D : ℝ) * (2 * g p) = (D : ℝ) * (-(2 * g p)) by ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (exp_neg_two_mul_le_sub (hg p hP).1 (hg p hP).2.1) D

end BPSW.CutoffDiscount
end

/- Adapted from BPSW.SieveAccess in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MasterAverage BPSW.HitDesign

namespace BPSW.SieveAccess

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem dvd_iff_subset {S : Finset ℕ} (hS : Primes S) {f : ℕ}
    (hf : Squarefree f) : f ∣ modulus S ↔ f.primeFactors ⊆ S := by
  constructor
  · intro h
    simpa only [show (modulus S).primeFactors = S from Nat.primeFactors_prod hS] using
      Nat.primeFactors_mono h (MasterLaw.squarefree hS).ne_zero
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hf]
    exact Finset.prod_dvd_prod_of_subset _ _ _ h

theorem chance_eq (G : Pool ι d) (f : ℕ) (hdiv : f ∣ modulus G.S) :
    chance G.S G.p (fun S => f ∣ modulus S) = ∏ r ∈ f.primeFactors, G.p r := by
  have hf : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
  have hSub : f.primeFactors ⊆ G.S := (dvd_iff_subset G.highPrime hf).mp hdiv
  calc
    _ = ∑ S ∈ G.S.powerset,
        if f.primeFactors ⊆ S then JointBernoulli.bernoulliWeight G.S G.p S else 0 := by
      simp only [chance, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      have hPrime : Primes S := fun p hp => G.highPrime p (Finset.mem_powerset.mp hS hp)
      have hIff := dvd_iff_subset hPrime hf
      by_cases hContains : f.primeFactors ⊆ S
      · rw [if_pos (hIff.mpr hContains), if_pos hContains]
      · rw [if_neg (fun h => hContains (hIff.mp h)), if_neg hContains]
    _ = _ := by
      have hDec : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
        Subsingleton.elim (α := DecidableEq ℕ) _ _
      have h := MasterThinning.sum_containing_eq_prod G.S f.primeFactors G.p hSub
      rw [hDec] at h
      simpa only [Finset.sum_filter] using h

theorem bound (G : Pool ι d) (f : ℕ) (hf : 0 < f) :
    chance G.S G.p (fun S => f ∣ modulus S) ≤ (f : ℝ) ^ (-89 / 100 : ℝ) := by
  by_cases hdiv : f ∣ modulus G.S
  · have hSq : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
    have hSub := (dvd_iff_subset G.highPrime hSq).mp hdiv
    rw [chance_eq G f hdiv]
    calc
      _ ≤ ∏ r ∈ f.primeFactors, (r : ℝ) ^ (-89 / 100 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro r hr
          exact (G.prob r (hSub hr)).1
        · intro r hr
          have hpr := (G.prob r (hSub hr)).1
          have hsmall := G.small r (hSub hr)
          linarith only [hpr, hsmall]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (fun r _ => Nat.cast_nonneg r), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hSq]
  · unfold chance
    rw [Finset.sum_filter]
    calc
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro A hA
        exact if_neg (fun haDvd => hdiv
          (haDvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hA))))
      _ ≤ _ := Real.rpow_nonneg (by exact_mod_cast hf.le) _

end BPSW.SieveAccess
end

/- Adapted from BPSW.SieveLower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SievePaid BPSW.SieveScreen BPSW.SieveMain BPSW.SieveSubtract
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.ShortSieve BPSW.SieveLists
open BPSW.NegFifteenFullNeighbours BPSW.SieveLift BPSW.SieveCoset

namespace BPSW.SieveLower

set_option maxHeartbeats 560000 in
def indices (S : Finset ℕ) (z : ℕ) := S.powerset.filter fun W => modulus W ≤ z^441

set_option maxHeartbeats 560000 in
noncomputable def loss (T Q : Finset ℕ) (d P z : ℕ) (w : ℕ → ℝ) (m : ℝ) :=
  err (indices (primes d P z Q) z) (price T w hits) density m + lifts T Q w

variable {T Q : Finset ℕ} {d P z E A L Y n : ℕ} {w : ℕ → ℝ} {K m : ℝ}

set_option maxHeartbeats 560000 in
set_option maxRecDepth 4096 in
theorem lower (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (b A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ)
    (hm : 0 ≤ m) :
    m / (2 * factor z) - loss T Q d P z (weight w b d A H x) m ≤
      K * (tags T b d z A H x).card := by
  let S := primes d P z Q
  have hd' := (by decide : 12 ∣ small).trans hd
  obtain ⟨a,ha,hu⟩ := weights hd' P z Q hz.le (show Even 218 from ⟨109,rfl⟩)
  have he := fee_le (by decide : 217 ≤ 218)
  have hg (i) (hi : i ∈ S) : 0 ≤ density i ∧ density i ≤ 1 :=
    ⟨(local_bounds hd' hi).1,(local_bounds hd' hi).2.1.trans (by norm_num)⟩
  have hsub : ShortPair.lower a ⊆ indices S z := by
    intro W h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_union.mp h).elim (a.iu W) (a.ib W)),?_⟩
    simpa only [← pow_succ] using lower_level a hz.le W h
  have hpos := factor_pos hz
  have hmain : 1 / factor z ≤ model S density :=
    (div_le_iff₀' hpos).mpr (main hd P Q hz)
  have hfee : m / (2 * factor z) ≤ m * ((1-ShortTail.fee 218) * model S density) := by
    rw [show m / (2 * factor z) = m * ((1/2)*(1/factor z)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [he]) hmain
      (by positivity) (by linarith only [he])) hm
  refine le_trans ?_ (lower_count (screen hw hQ b d z A H x) a ha hu
    (by linarith only [he]) hg hm)
  rw [loss,← sub_sub]
  exact sub_le_sub (sub_le_sub hfee (Finset.sum_le_sum_of_subset_of_nonneg
    hsub (fun _ _ _ => abs_nonneg _))) le_rfl

set_option maxHeartbeats 560000 in
def Control (T Q : Finset ℕ) (d P z E A L n Y : ℕ) (w : ℕ → ℝ) (K : ℝ) :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod (modulus Q))ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} →
    ∀ x : (ZMod (modulus Q))ˣ, ∃ m : ℝ, 0 ≤ m ∧
      K * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ m / (4 * factor z) ∧
      loss T Q d P z (weight w b d A H x) m ≤ m / (4 * factor z)

set_option maxHeartbeats 560000 in
theorem lists (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (hc : Control T Q d P z E A L n Y w K) :
    Lower T d (modulus Q) z E A L n Y := by
  intro b hb hres hs H hh hi x
  obtain ⟨m,hm,hsize,herr⟩ := hc b hb hres hs H hh hi x
  apply le_of_mul_le_mul_left _ hw.pos
  refine hsize.trans (le_trans ?_ (lower hw hQ hd hz b A H x hm))
  rw [show m / (2 * factor z) = 2 * (m / (4 * factor z)) by ring]
  linarith only [herr]

end BPSW.SieveLower
end

/- Adapted from BPSW.SieveRisk in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MasterAverage BPSW.MasterBernoulli BPSW.HitDesign
open BPSW.SieveLower BPSW.SieveSample BPSW.SieveScreen

namespace BPSW.SieveRisk

variable {ι β : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)
    (I : Finset β) (f : β → ℕ) (u : β → ℝ)

set_option maxHeartbeats 600000 in
noncomputable def cost (S : Finset ℕ) :=
  ∑ i ∈ I, if f i ∣ modulus S then u i else 0

set_option maxHeartbeats 600000 in
noncomputable def mean :=
  ∑ i ∈ I, (f i : ℝ)^(-89/100:ℝ) * u i

set_option maxHeartbeats 600000 in
theorem expected (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i) :
    expectation G.S G.p (cost I f u) ≤ mean I f u := by
  unfold expectation cost mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (SieveAccess.bound G (f i) (hf i hi)) (hu i hi))
  rw [chance,Finset.sum_mul,Finset.sum_filter]
  exact le_of_eq (Finset.sum_congr rfl fun S _ => by by_cases h : f i ∣ modulus S <;> simp [h])

set_option maxHeartbeats 600000 in
theorem ample (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100) (keep : Finset ℕ → Prop)
    (h : ∀ S ⊆ G.S, cost I f u S < 1 → keep S) :
    99/100 ≤ chance G.S G.p keep := by
  have hp (S) (_ : S ∈ G.S.powerset) : 0 ≤ cost I f u S := by
    refine Finset.sum_nonneg fun i hi => ?_
    split
    · exact hu i hi
    · exact le_rfl
  have hb : chance G.S G.p (fun _ => True) = 1 := by
    simpa [chance] using total G.S G.p
  have hh := HitRisk.restrict G.prob (fun _ => True) keep _ hp zero_lt_one
    (fun S hs => h S (Finset.mem_powerset.mp hs))
  rw [hb,div_one,show (fun S => True ∧ keep S) = keep by funext; simp] at hh
  linarith only [hh,(expected G I f u hf hu).trans hm]

set_option maxHeartbeats 600000 in
theorem event_bound {T : Finset ℕ} {P z E A L n Y : ℕ} {w : ℕ → ℝ} {K : ℝ}
    (hw : Raw T P w K) (hd : SievePaid.small ∣ d) (hz : 1 < z)
    (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100)
    (hc : ∀ S ⊆ G.S, cost I f u S < 1 → S.card ≤ G.K →
      ∀ Q ⊆ S, Control T Q d P z E A L n Y w K) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine ample G I f u hf hu hm _ ?_
  intro S hs he hcard Q hq
  exact lists hw (fun p hp => G.highPrime p (hs (hq hp))) hd hz (hc S hs he hcard Q hq)

end BPSW.SieveRisk
end

/- Adapted from BPSW.SieveFourier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveFourier

variable {ι V : Type*} [CommGroup V] [Fintype V]
set_option maxHeartbeats 560000 in
abbrev Dual (V : Type*) [CommGroup V] := AddChar (Additive V) ℂ

set_option maxHeartbeats 560000 in
noncomputable def target (C : Finset V) (χ : Dual V) :=
  ∑ y ∈ C, χ (Additive.ofMul y⁻¹)

set_option maxHeartbeats 560000 in
noncomputable def raw (T : Finset ι) (w : ι → ℝ) (b : ι → V) (χ : Dual V) :=
  ∑ i ∈ T, (w i : ℂ) * χ (Additive.ofMul (b i))

set_option maxHeartbeats 560000 in
noncomputable def count (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :=
  ∑ i ∈ T, if b i ∈ C then w i else 0

set_option maxHeartbeats 560000 in
theorem point (C : Finset V) (x : V) :
    (∑ χ : Dual V, target C χ * χ (Additive.ofMul x)) =
    if x ∈ C then (Fintype.card V : ℂ) else 0 := by
  have he (y : V) : Additive.ofMul y⁻¹ + Additive.ofMul x = 0 ↔ y = x := by
    change y⁻¹ * x = 1 ↔ y = x
    rw [inv_mul_eq_one]
  simp only [target,Finset.sum_mul,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [AddChar.sum_apply_eq_ite,he,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm]
  simp

set_option maxHeartbeats 560000 in
theorem inversion (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ : Dual V, target C χ * raw T w b χ) =
    (Fintype.card V : ℂ) * (count T w b C : ℂ) := by
  simp only [raw,Finset.mul_sum]
  rw [Finset.sum_comm,count,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (target C _) (w i : ℂ),← Finset.mul_sum,point]
  by_cases h : b i ∈ C <;> simp [h,mul_comm]

set_option maxHeartbeats 560000 in
theorem difference (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, target C χ * raw T w b χ) =
    ((Fintype.card V * count T w b C - C.card * (∑ i ∈ T, w i) : ℝ) : ℂ) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),inversion]
  simp [target,raw,Complex.ofReal_sum]

set_option maxHeartbeats 560000 in
theorem discrepancy (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V)
    (u : Dual V → ℝ) (hu : ∀ χ, χ ≠ 1 → 0 ≤ u χ)
    (h : ∀ χ, χ ≠ 1 → target C χ ≠ 0 → ‖raw T w b χ‖ ≤ u χ) :
    |(Fintype.card V : ℝ) * count T w b C - C.card * (∑ i ∈ T, w i)| ≤
      C.card * ∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, u χ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← difference,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
  have hn := (Finset.mem_erase.mp hχ).1
  by_cases he : target C χ = 0
  · rw [he,zero_mul,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hu χ hn)
  have hc : ‖target C χ‖ ≤ C.card := by
    refine (norm_sum_le _ _).trans ?_
    simp [AddChar.norm_apply]
  rw [norm_mul]
  exact mul_le_mul hc (h χ hn he) (norm_nonneg _) (Nat.cast_nonneg _)

end BPSW.SieveFourier
end

/- Adapted from BPSW.SievePrimitive in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveFourier

namespace BPSW.SievePrimitive

set_option maxHeartbeats 560000 in
abbrev Packet := Σ n : ℕ, DirichletCharacter ℂ n

set_option maxHeartbeats 560000 in
noncomputable def sum (T : Finset ℕ) (w : ℕ → ℝ) (i : Packet) :=
  ∑ a ∈ T, (w a : ℂ) * i.2 (a : ZMod i.1)

variable {M : ℕ} {V : Type*} [CommGroup V] (π : (ZMod M)ˣ →* V)

set_option maxHeartbeats 560000 in
noncomputable def lift (χ : Dual V) : DirichletCharacter ℂ M :=
  let f : (ZMod M)ˣ →* ℂ := {
    toFun := fun x => χ (Additive.ofMul (π x))
    map_one' := by simp
    map_mul' := fun x y => by rw [map_mul]; exact χ.map_add_eq_mul _ _
  }
  MulChar.ofUnitHom f.toHomUnits

set_option maxHeartbeats 560000 in
theorem unit (χ : Dual V) (x : (ZMod M)ˣ) :
    lift π χ x = χ (Additive.ofMul (π x)) := by simp [lift]

set_option maxHeartbeats 560000 in
noncomputable def key (χ : Dual V) : Packet :=
  ⟨(lift π χ).conductor,(lift π χ).primitiveCharacter⟩

set_option maxHeartbeats 560000 in
private noncomputable def restore (M : ℕ) (i : Packet) : DirichletCharacter ℂ M :=
  if h : i.1 ∣ M then DirichletCharacter.changeLevel h i.2 else 1

set_option maxHeartbeats 560000 in
private theorem restore_key (χ : Dual V) : restore M (key π χ) = lift π χ := by
  unfold restore key
  split
  · exact (lift π χ).changeLevel_primitiveCharacter
  · rename_i h
    exact (h (lift π χ).conductor_dvd_level).elim

set_option maxHeartbeats 560000 in
theorem injective (hs : Function.Surjective π) : Function.Injective (key π) := by
  intro χ ψ h
  have he : lift π χ = lift π ψ := by
    simpa only [restore_key] using congrArg (restore M) h
  apply DFunLike.ext
  intro y
  obtain ⟨x,hx⟩ := hs y.toMul
  have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
  rw [← hxy,← unit,← unit,he]

set_option maxHeartbeats 560000 in
theorem valid [NeZero M] (hs : Function.Surjective π) (χ : Dual V) (hχ : χ ≠ 1) :
    1 < (key π χ).1 ∧ (key π χ).1 ∣ M ∧ (key π χ).2.IsPrimitive := by
  refine ⟨?_,(lift π χ).conductor_dvd_level,(lift π χ).primitiveCharacter_isPrimitive⟩
  have hp := Nat.pos_of_dvd_of_pos (lift π χ).conductor_dvd_level (NeZero.pos M)
  have hn : (lift π χ).conductor ≠ 1 := by
    intro he
    have hu : lift π χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he
    apply hχ
    apply DFunLike.ext
    intro y
    obtain ⟨x,hx⟩ := hs y.toMul
    have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
    rw [← hxy,← unit,hu]
    simp
  change 1 < (lift π χ).conductor
  omega

set_option maxHeartbeats 560000 in
theorem eq_sum (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (χ : Dual V) : raw T w b χ = sum T w (key π χ) := by
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : w a = 0
  · simp [h]
  obtain ⟨x,hx,hb'⟩ := hb a ha h
  have hc : IsCoprime (a : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime a M).mp (hx ▸ x.isUnit))
  have he := (lift π χ).primitiveCharacter_apply_of_isCoprime hc
  simp only [Int.cast_natCast] at he
  rw [← hb',← unit,hx]
  exact congrArg ((w a : ℂ) * ·) he.symm

end BPSW.SievePrimitive
end

/- Adapted from BPSW.SieveBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveFourier BPSW.SievePrimitive

namespace BPSW.SieveBound

variable {V : Type*} [CommGroup V] [Fintype V] {M : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def fee (I : Finset Packet) (u : Packet → ℝ) (M : ℕ) :=
  ∑ i ∈ I.filter (fun i => i.1 ∣ M), u i

set_option maxHeartbeats 600000 in
noncomputable def charge (I : Finset Packet) (u : Packet → ℝ) (i : Packet) :=
  if i ∈ I then u i else 0

variable (π : (ZMod M)ˣ →* V) (I : Finset Packet) (u : Packet → ℝ)

set_option maxHeartbeats 600000 in
theorem aggregate (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, (charge I u (key π χ) + e)) ≤
      fee I u M + Fintype.card V * e := by
  let A := (Finset.univ : Finset (Dual V)).erase 1
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ he)
  · unfold fee charge
    rw [← Finset.sum_filter,← Finset.sum_image (injective π hs).injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨χ,hχ,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hχ).2,
        (lift π χ).conductor_dvd_level⟩
    · exact fun _ h _ => hu _ (Finset.mem_filter.mp h).1
  · have hh := Finset.card_le_univ A
    change A.card ≤ Fintype.card (AddChar (Additive V) ℂ) at hh
    rw [AddChar.card_eq,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm] at hh
    exact_mod_cast hh

set_option maxHeartbeats 600000 in
theorem estimate [NeZero M] (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V) (C : Finset V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (except : Packet → Prop)
    (hz : ∀ χ, except (key π χ) → target C χ = 0)
    (h : ∀ i : Packet, 1 < i.1 → i.1 ∣ M → i.2.IsPrimitive → ¬except i →
      ‖SievePrimitive.sum T w i‖ ≤ charge I u i + e)
    {δ : ℝ} (hd : Fintype.card V * δ = (C.card : ℝ)) :
    |count T w b C - δ * (∑ i ∈ T, w i)| ≤ δ * fee I u M + C.card * e := by
  have hp : 0 < (Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,← mul_assoc,hd]
  have hc : (Fintype.card V : ℝ) * (δ * fee I u M + C.card * e) =
      C.card * (fee I u M + Fintype.card V * e) := by rw [← hd]; ring
  rw [hc]
  refine le_trans (discrepancy T w b C (fun χ => charge I u (key π χ) + e) ?_ ?_)
    (mul_le_mul_of_nonneg_left (aggregate π I u hs hu he) (Nat.cast_nonneg _))
  · intro χ _
    refine add_nonneg ?_ he
    unfold charge
    split
    · exact hu _ ‹_›
    · exact le_rfl
  · intro χ hn hne
    obtain ⟨hl,hdv,hi⟩ := valid π hs χ hn
    rw [eq_sum π T w b hb]
    exact h _ hl hdv hi (fun hh => hne (hz χ hh))

end BPSW.SieveBound
end

/- Adapted from BPSW.SieveLoss in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveSubtract BPSW.SieveLower
open BPSW.SieveBound BPSW.SievePrimitive BPSW.ShortJoin BPSW.ShortCount

namespace BPSW.SieveLoss

set_option maxHeartbeats 600000 in
noncomputable def g (W : Finset ℕ) := ∏ p ∈ W, density p

set_option maxHeartbeats 600000 in
noncomputable def tail (A : Family) (Q : Finset ℕ) (D : ℕ)
    (I : Finset Packet) (u : Packet → ℝ) :=
  (∑ W ∈ A, g W * fee I u (D * modulus Q * modulus W)) +
    ∑ r ∈ Q, (1/(r:ℝ)) * fee I u (D * modulus Q * r)

set_option maxHeartbeats 600000 in
noncomputable def liftPrice (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ a ∈ T, if r^2 ∣ a+1 then w a else 0

set_option maxHeartbeats 600000 in
noncomputable def invSum (Q : Finset ℕ) := ∑ r ∈ Q, 1/(r:ℝ)

variable {T Q : Finset ℕ} {d P z D : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {μ c E : ℝ}

set_option maxHeartbeats 600000 in
theorem bound (A : Family) (ha : A = indices (primes d P z Q) z)
    (hmain : ∀ W ∈ A, |price T w hits W - (c * g W) * μ| ≤
      c * g W * fee I u (D * modulus Q * modulus W) + E)
    (hlift : ∀ r ∈ Q, liftPrice T w r ≤
      c * (1/(r:ℝ)) * (μ + fee I u (D * modulus Q * r)) + E) :
    loss T Q d P z w (c * μ) ≤
      c * (tail A Q D I u + μ * invSum Q) + (A.card + (Q.card:ℝ)) * E := by
  rw [loss,← ha]
  unfold ShortSieve.err
  have hh (W) (hw : W ∈ A) :
      |price T w hits W - c * μ * (∏ i ∈ W, density i)| ≤
        c * (g W * fee I u (D * modulus Q * modulus W)) + E := by
    simpa only [g,mul_assoc,mul_comm,mul_left_comm] using hmain W hw
  have hh' (r) (hr : r ∈ Q) :
      liftPrice T w r ≤ c * ((1/(r:ℝ)) * fee I u (D * modulus Q * r)) +
        (c * μ) * (1/(r:ℝ)) + E := by
    exact (hlift r hr).trans_eq (by ring)
  refine le_trans (add_le_add (Finset.sum_le_sum hh) (Finset.sum_le_sum hh')) ?_
  simp only [tail,invSum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
noncomputable def localFee (A : Family) (Q : Finset ℕ) (D n : ℕ) :=
  (∑ W ∈ A, if n ∣ D * modulus Q * modulus W then g W else 0) +
    ∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0

set_option maxHeartbeats 600000 in
theorem expand (A : Family) (Q : Finset ℕ) (D : ℕ) (I : Finset Packet) (u : Packet → ℝ) :
    tail A Q D I u = ∑ i ∈ I, localFee A Q D i.1 * u i := by
  unfold tail localFee fee
  simp only [Finset.sum_filter,Finset.mul_sum,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun W _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * modulus W <;> simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * r <;> simp [h]

end BPSW.SieveLoss
end

/- Adapted from BPSW.SieveRadical in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveRadical

set_option maxHeartbeats 550000 in
def required (D n : ℕ) := n.primeFactors.filter fun p => ¬ p ∣ D

variable {Q W S : Finset ℕ} {D n b : ℕ}

set_option maxHeartbeats 550000 in
theorem prime (D n : ℕ) : Primes (required D n) :=
  fun _ h => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1

set_option maxHeartbeats 550000 in
theorem large (hd : SievePaid.small ∣ D) {p : ℕ} (h : p ∈ required D n) :
    17 ≤ p := by
  by_contra! hh
  have hc : ∀ i : Fin 17, i.val.Prime → i.val ∣ SievePaid.small := by decide
  exact (Finset.mem_filter.mp h).2 ((hc ⟨p,hh⟩ (prime D n p h)).trans hd)

set_option maxHeartbeats 550000 in
theorem shrink (hp : Primes W) (hd : ∀ p ∈ W, ¬p ∣ D) (hn : 0 < n)
    (h : n ∣ b * modulus W) : n ∣ b * modulus (required D n) := by
  let R := required D n
  have hc : n.Coprime (modulus (W \ R)) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hm => ?_
    obtain ⟨hw,hr⟩ := Finset.mem_sdiff.mp hm
    exact ((hp p hw).coprime_iff_not_dvd.mpr fun hx =>
      hr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp p hw,hx,hn.ne'⟩,hd p hw⟩)).symm
  have he : modulus (W ∩ R) * modulus (W \ R) = modulus W := by
    rw [modulus,modulus,← Finset.prod_union (by simp [Finset.disjoint_left]; aesop)]
    congr 1
    ext p
    simp <;> tauto
  rw [← he,← mul_assoc] at h
  exact (hc.dvd_of_dvd_mul_right h).trans (mul_dvd_mul (dvd_refl _)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right))

set_option maxHeartbeats 550000 in
theorem size (hQ : Primes Q) (hW : Primes W)
    (hd : ∀ p ∈ Q, ¬p ∣ D) (hw : ∀ p ∈ W, ¬p ∣ D)
    (hn : 0 < n) (hD : 0 < D) (h : n ∣ D * modulus Q * modulus W) :
    n ≤ D * modulus (required D n)^2 := by
  have hh := shrink hW hw hn h
  rw [mul_right_comm] at hh
  have hu := shrink hQ hd hn hh
  rw [mul_assoc,← pow_two] at hu
  exact Nat.le_of_dvd (mul_pos hD (pow_pos
    (Finset.prod_pos fun i hi => (prime D n i hi).pos) _)) hu

set_option maxHeartbeats 550000 in
theorem missing (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) : required D n \ S ⊆ W := by
  intro p hp
  obtain ⟨hr,hh⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hf,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hf
  rcases hpr.dvd_mul.mp (hpn.trans h) with hu | hu
  · exact False.elim (hh (hs (PrimitiveCrt.mem_of_dvd hQ hpr ((hpr.dvd_mul.mp hu).resolve_left hd))))
  · exact PrimitiveCrt.mem_of_dvd hW hpr hu

end BPSW.SieveRadical
end

/- Adapted from BPSW.SieveFree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.ShortJoin BPSW.ShortPair

namespace BPSW.SieveFree

variable {Q W U R : Finset ℕ} {d P z : ℕ}

set_option maxHeartbeats 600000 in
theorem pos (hp : Primes W) : 0 ≤ g W := by
  refine Finset.prod_nonneg fun p h => ?_
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)

set_option maxHeartbeats 600000 in
theorem mass (hd : SievePaid.small ∣ d) (P : ℕ) (Q : Finset ℕ) (hz : 1 < z) :
    (∑ W ∈ (primes d P z Q).powerset, g W) ≤ factor z := by
  let S := primes d P z Q
  have hc := (by decide : 12 ∣ SievePaid.small).trans hd
  have h := main hd P Q hz
  have hm : 0 < model S density :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (factor_pos hz).le
  apply le_of_mul_le_mul_right _ hm
  refine le_trans ?_ h
  unfold g
  rw [← Finset.prod_one_add,model,← Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro p hp
    obtain ⟨hl,hh,_⟩ := local_bounds hc hp
    exact mul_nonneg (by linarith) (by linarith)
  · intro p _
    nlinarith [sq_nonneg (density p)]

set_option maxHeartbeats 600000 in
theorem peel (A : Family) (hu : Primes U) (hr : Primes R)
    (hs : inside A U) (hh : ∀ W ∈ A, R ⊆ W) :
    (∑ W ∈ A, g W) ≤ g R * ∑ W ∈ U.powerset, g W := by
  let f (W : Finset ℕ) := W \ R
  have he (W) (hw : W ∈ A) : f W ∪ R = W := Finset.sdiff_union_of_subset (hh W hw)
  have hi : Set.InjOn f ↑A := by
    intro W hw X hx h
    exact (he W hw).symm.trans ((congrArg (· ∪ R) h).trans (he X hx))
  have hm : A.image f ⊆ U.powerset := by
    intro V h
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (hs W hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f := g) hm
      (fun W h _ => pos fun p hp => hu p (Finset.mem_powerset.mp h hp))) (pos hr))
  rw [Finset.sum_image hi,Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun W hw => ?_)
  rw [mul_comm, g,g,g,← Finset.prod_union (show Disjoint (f W) R from Finset.sdiff_disjoint),he W hw]

end BPSW.SieveFree
end

/- Adapted from BPSW.SieveEnvelope in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.ShortJoin BPSW.SieveRadical BPSW.SieveFree

namespace BPSW.SieveEnvelope

variable {Q S : Finset ℕ} {D d P z n : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def cost (D n : ℕ) (S : Finset ℕ) := g (required D n \ S)

set_option maxHeartbeats 600000 in
theorem pos (D n : ℕ) (S : Finset ℕ) : 0 ≤ cost D n S :=
  SieveFree.pos fun p hp => prime D n p (Finset.mem_sdiff.mp hp).1

set_option maxHeartbeats 600000 in
theorem lift (hQ : Primes Q) (hs : Q ⊆ S) :
    (∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0) ≤
      cost D n S * Q.card := by
  rw [mul_comm (cost D n S),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr => ?_
  split
  · next h =>
    have hp : Primes {r} := by simpa [Primes] using hQ r hr
    have hh := missing hQ hp hs (D := D) (n := n) (by simpa [modulus] using h)
    have he : required D n \ S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      have hpr : p = r := Finset.mem_singleton.mp (hh hmem)
      exact (Finset.mem_sdiff.mp hmem).2 (hpr ▸ hs hr)
    simpa [cost,he,g] using (one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ r by exact_mod_cast (hQ r hr).one_le))
  · exact pos _ _ _

set_option maxHeartbeats 600000 in
theorem envelope (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D n : ℕ) :
    localFee (indices (primes d P z Q) z) Q D n ≤ cost D n S * (factor z + S.card) := by
  let U := primes d P z Q
  let A := (indices U z).filter fun W => n ∣ D * modulus Q * modulus W
  have hp : Primes U := fun p h => (Finset.mem_filter.mp h).2.1
  have hi : inside A U := fun W hw =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hr : Primes (required D n \ S) := fun p h =>
    prime D n p (Finset.mem_sdiff.mp h).1
  rw [localFee,← Finset.sum_filter,mul_add]
  refine add_le_add ?_ ((lift hQ hs).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card hs)) (pos D n S)))
  refine (peel A hp hr hi ?_).trans (mul_le_mul_of_nonneg_left (mass hd P Q hz) (pos D n S))
  intro W hw
  exact missing hQ (fun p h => hp p (hi W hw h)) hs (Finset.mem_filter.mp hw).2

end BPSW.SieveEnvelope
end

/- Adapted from BPSW.SieveReach in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope

namespace BPSW.SieveReach

variable {Q S W : Finset ℕ} {D n Z r : ℕ}

set_option maxHeartbeats 550000 in
theorem one_le (hp : Primes W) : 1 ≤ (modulus W : ℝ) * g W := by
  rw [modulus,Nat.cast_prod,g,← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ ?_
  intro p h
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  rw [density,← mul_div_assoc]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

set_option maxHeartbeats 550000 in
theorem charge (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) (hz : modulus W ≤ Z) :
    1 ≤ (Z:ℝ) * cost D n S := by
  have hu := missing hQ hW hs h
  have hdiv : modulus (required D n \ S) ∣ modulus W :=
    Finset.prod_dvd_prod_of_subset _ _ _ hu
  have hl := (Nat.le_of_dvd (Finset.prod_pos fun i hi => (hW i hi).pos) hdiv).trans hz
  exact (one_le (fun p hp => hW p (hu hp))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (pos D n S))

set_option maxHeartbeats 550000 in
theorem lift_charge (hQ : Primes Q) (hs : Q ⊆ S) (hr : r ∈ Q)
    (h : n ∣ D * modulus Q * r) : cost D n S = 1 := by
  have hh := missing hQ (show Primes {r} by simpa [Primes] using hQ r hr)
    hs (D := D) (n := n) (by simpa [modulus] using h)
  have he : required D n \ S = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have hpr : p = r := Finset.mem_singleton.mp (hh hp)
    exact (Finset.mem_sdiff.mp hp).2 (hpr ▸ hs hr)
  simp [cost,g,he]

set_option maxHeartbeats 550000 in
theorem dominate (D n : ℕ) (S : Finset ℕ) :
    cost D n S ≤ SieveRisk.cost (required D n).powerset modulus
      (fun W => g (required D n \ W)) S := by
  let R := required D n
  have hm : R ∩ S ∈ R.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
  have hd : modulus (R ∩ S) ∣ modulus S :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  have he : R \ (R ∩ S) = R \ S := by ext; simp
  have hnn (W : Finset ℕ) (_ : W ∈ R.powerset) :
      0 ≤ if modulus W ∣ modulus S then g (R \ W) else 0 := by
    split
    · exact pos D n W
    · exact le_rfl
  have hh := Finset.single_le_sum hnn hm
  rw [if_pos hd,he] at hh
  exact hh

set_option maxHeartbeats 550000 in
theorem mean_eq (R : Finset ℕ) :
    SieveRisk.mean R.powerset modulus (fun W => g (R \ W)) =
      ∏ p ∈ R, (density p + (p:ℝ)^(-89/100:ℝ)) := by
  simp_rw [add_comm (density _)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [modulus,Nat.cast_prod,Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
  rfl

end BPSW.SieveReach
end

