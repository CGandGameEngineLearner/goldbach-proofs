import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band10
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


/- Upstream section PoolSplit. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue

namespace FiveCycle.PoolSplit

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

end FiveCycle.PoolSplit
end

/- Upstream section PoolShort. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue
open FiveCycle.PoolSplit FiveCycle.PoolWeighted

namespace FiveCycle.PoolShort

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

end FiveCycle.PoolShort
end

/- Upstream section PoolMangoldt. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.PoolMangoldt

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

end FiveCycle.PoolMangoldt
end

/- Upstream section PoolCarrier. -/
section
open scoped BigOperators Classical
open ArithmeticFunction FiveCycle.PoolMangoldt FiveCycle.HitPool

namespace FiveCycle.PoolCarrier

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

end FiveCycle.PoolCarrier
end

/- Upstream section PoolEnergy. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue
open FiveCycle.PoolSplit FiveCycle.PoolSelect

namespace FiveCycle.PoolEnergy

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

end FiveCycle.PoolEnergy
end

/- Upstream section PrimeTotient. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PrimeTotient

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

end FiveCycle.PrimeTotient
end

/- Upstream section PrimeCharge. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue
open FiveCycle.PoolSplit FiveCycle.PoolEnergy FiveCycle.PoolCarrier FiveCycle.PrimeSift

namespace FiveCycle.PrimeCharge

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

end FiveCycle.PrimeCharge
end

/- Upstream section PoolSeries. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolResidue
open FiveCycle.PoolSplit FiveCycle.PoolShort

namespace FiveCycle.PoolSeries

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

end FiveCycle.PoolSeries
end

/- Upstream section PoolEuler. -/
section
open scoped BigOperators

namespace FiveCycle.PoolEuler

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

end FiveCycle.PoolEuler
end

/- Upstream section PoolDyadic. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.PoolDyadic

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

end FiveCycle.PoolDyadic
end

/- Upstream section PoolLarge. -/
section
open scoped BigOperators Classical
open ArithmeticFunction FiveCycle.PoolCarrier

namespace FiveCycle.PoolLarge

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

end FiveCycle.PoolLarge
end

/- Upstream section PoolNumeric. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue
open FiveCycle.PoolSplit FiveCycle.PoolSelect

open FiveCycle.PoolEnergy FiveCycle.PoolCarrier
namespace FiveCycle.PoolNumeric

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

end FiveCycle.PoolNumeric
end

/- Upstream section PrimePair. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue
open FiveCycle.PoolSelect FiveCycle.PrimeCharge

namespace FiveCycle.PrimePair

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

end FiveCycle.PrimePair
end

/- Upstream section PoolOutput. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolClass FiveCycle.PoolSelect FiveCycle.PoolTrim
open FiveCycle.PaidFamily FiveCycle.PoolSupply FiveCycle.PoolPrepare

namespace FiveCycle.PoolOutput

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

end FiveCycle.PoolOutput
end

/- Upstream section PrimeInput. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.NeighbourFullNeighbours

namespace FiveCycle.PrimeInput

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

end FiveCycle.PrimeInput
end

/- Upstream section PrimeDraw. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PrimeInput

namespace FiveCycle.PrimeDraw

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

end FiveCycle.PrimeDraw
end
