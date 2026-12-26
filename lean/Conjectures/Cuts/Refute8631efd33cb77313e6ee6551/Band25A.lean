import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band24
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp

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


/- Upstream section SignalPower. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalPower

open FiveCycle.SignalPhase FiveCycle.ArcSpectrum FiveCycle.ArcGrid FiveCycle.SignalBound
open FiveCycle.ArcBox FiveCycle.ArcNode

variable {q G : ℕ} [NeZero q] [NeZero G]
  {A S T : Finset ℕ} {Y H V b P m : ℕ} {D B : ℕ → ℝ}

omit [NeZero q] in
set_option maxHeartbeats 850000 in
theorem cap (hY : 0 < Y) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (r : ℤ) (P : ℕ) (z : ZMod q) (k : ℤ) :
    ‖short G r P Y A z k‖ ≤ 1 := by
  let F := A.filter fun a : ℕ => (a:ZMod q) = z
  have h : F ⊆ Finset.Ico Y (2*Y) := fun a hx =>
    Finset.mem_Ico.mpr (ha a (Finset.mem_filter.mp hx).1)
  have he := Finset.card_le_card h
  rw [Nat.card_Ico] at he
  rw [short,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hY),one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,peak,ArcOrtho.norm_char,norm_rot,mul_one,Finset.sum_const,
    nsmul_eq_mul]
  exact_mod_cast (show F.card ≤ Y by omega)

set_option maxHeartbeats 850000 in
structure Input (G q : ℕ) [NeZero G] [NeZero q] (b Y H V P m c : ℕ) (r : ℤ)
    (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  ordinary : ∀ z : ZMod q,
    (∑ k ∈ freq m, ‖long c P (H*V) S T D B z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300
  prime : ∀ z x : ZMod q, ∀ k ∈ rare b (freq m) (short G r P Y A z),
    ‖left P H S D x k‖ ≤ 1/(b:ℝ)^240
  gram : ∀ z x : ZMod q,
    (∑ k ∈ rare b (freq m) (short G r P Y A z), ‖right c P V T B z x k‖^2) ≤
      (P:ℝ)*(b:ℝ)^6

set_option maxHeartbeats 850000 in
theorem bound {c : ℕ} {r : ℤ} (hb : 32 ≤ b) (hq : q ≤ b^64)
    (hY : 0 < Y) (hH : 0 < H) (hV : 0 < V)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y) (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v)
    (h : Input G q b Y H V P m c r A S T D B) :
    ArcTarget.power G Y (H*V) P m A S T D B (q,c) r ≤
      ((P:ℝ)/(560*(b:ℝ)^202)) * ((Y:ℝ) * (↑(H*V:ℕ):ℝ))^2 := by
  have he := combine hb hq (short G r P Y A) (long c P (H*V) S T D B)
    (left P H S D) (right c P V T B)
    (fun z k _ => cap hY ha r P z k) h.ordinary
    (fun z => SignalFactor.split_long hH hV huv c P D B z) h.prime h.gram
  simp only [← SignalFactor.split_all hY (Nat.mul_pos hH hV)
    (fun a h => hY.trans_le (ha a h).1) huv c P r _ D B (q := q) (G := G),
    norm_div,norm_mul,Complex.norm_natCast,div_pow,← Finset.sum_div] at he
  simp only [ArcTarget.power,NeZero.ne q,↓reduceDIte]
  exact (div_le_iff₀ (by positivity)).mp he

end FiveCycle.SignalPower
end

/- Upstream section SignalTask. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalTask

open FiveCycle.ArcTask FiveCycle.ArcNodes FiveCycle.SignalPower FiveCycle.ArcTarget

variable {b y H V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
def majorInput (b Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y),
      Input (modulus b) q b Y H V (period b) (degree b) c r A S T D B

set_option maxHeartbeats 850000 in
theorem goal (hb : 32 ≤ b) (hy : y < b) (hH : 0 < H) (hV : 0 < V)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (h : majorInput b (2^y) H V A S T D B) :
    Goal (modulus b) b (2^y) (H*V) (period b) (degree b) A S T D B := by
  let Y : ℕ := 2^y
  let G := modulus b
  let P := period b
  let I := centers (b^64)
  let J := offsets (width G (b^64) Y)
  let L := H*V
  let C := ((P:ℝ)/(560*(b:ℝ)^202)) * ((Y:ℝ) * L)^2
  obtain ⟨a,ha',hl,hr⟩ := hA
  obtain ⟨hfac,hG,_,hcut,_⟩ := ArcModulus.bounds hb hy (rfl : 2^b = 2^b)
    (rfl : Y = 2^y) (rfl : b^64 = b^64) (rfl : G = 2*2^b*(b^64).factorial)
    ⟨a,Finset.mem_Ico.mpr (ha a ha'),hl,hr⟩
  have hg : 0 < G := NeZero.pos (modulus b)
  have hy' : 0 < Y := by unfold Y; positivity
  have hb' : 0 < b := by omega
  have hc : ((I.card:ℝ)*J.card)/G ≤ 5*(b:ℝ)^192/Y :=
    ArcTotal.card hg hb' (by omega) hfac hcut
  have he (z : ℕ × ℕ) (hz : z ∈ I) (r : ℤ) (hr : r ∈ J) :
      power (modulus b) Y L P (degree b) A S T D B z r ≤ C := by
    obtain ⟨q,c⟩ := z
    obtain ⟨hq0,hq⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    change 1 ≤ q at hq0
    letI : NeZero q := ⟨by omega⟩
    exact SignalPower.bound hb hq hy' hH hV ha huv (h q c hz r hr)
  unfold Goal
  refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum (he z hz)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (I.card:ℝ)*(J.card*C) ≤ (G:ℝ)*P*(L:ℝ)^2*Y/(112*(b:ℝ)^10)
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr hg)).mp hc
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hs (by unfold C; positivity)).trans_eq ?_
  unfold C
  field_simp
  ring

end FiveCycle.SignalTask
end

/- Upstream section SignalNeed. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalNeed

open FiveCycle.ArcData FiveCycle.ArcTask FiveCycle.ArcNodes FiveCycle.SignalPhase FiveCycle.SignalBound FiveCycle.ArcGrid

set_option maxHeartbeats 850000 in
def sparse (b Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y), ∀ z x : ZMod q,
    let E := rare b (freq (degree b)) (short (modulus b) r (period b) Y A z)
    (∀ k ∈ E, ‖left (period b) H S D x k‖ ≤ 1/(b:ℝ)^240) ∧
    (∑ k ∈ E, ‖right c (period b) V T B z x k‖^2) ≤ (period b:ℝ)*(b:ℝ)^6

set_option maxHeartbeats 850000 in
def request (b N Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  sparse b Y H V A S T D B ∧ minor b N Y A S T D B

set_option maxHeartbeats 850000 in
theorem reduce {b N y H V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b (2*N) (2^y) (H*V) A S T D B) (hb : 32 ≤ b) (hy : y < b)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : request b N (2^y) H V A S T D B) :
    ArcTask.request b N (2^y) (H*V) A S T D B := by
  have hh : 0 < H := Nat.pos_of_ne_zero fun ht => by have := d.hl; simp [ht] at this
  have hv : 0 < V := Nat.pos_of_ne_zero fun ht => by have := d.hl; simp [ht] at this
  have hm : degree b = period b*(2*N)*b^288 := by unfold degree; rw [d.hx]
  refine ⟨SignalTask.goal hb hy hh hv d.ha (fun u hu v h => (d.hu u hu v h).1.le) hA ?_,hs.2⟩
  intro q hq c hc r hr
  exact ⟨SignalOrdinary.bound d hb rfl hm c,fun z x => (hs.1 q c hc r hr z x).1,
    fun z x => (hs.1 q c hc r hr z x).2⟩

end FiveCycle.SignalNeed
end

/- Upstream section PairRough. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PairRough

set_option maxHeartbeats 650000 in
private theorem coprime_of_rough {u w d : ℕ} (hu : 0 < u)
    (hrough : Disjoint (MassRough.small w) u.primeFactors)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    u.Coprime d := by
  apply Nat.coprime_of_dvd
  intro q hq hqu hqd
  exact Finset.disjoint_left.mp hrough
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hd q hq hqd⟩, hq⟩)
    (Nat.mem_primeFactors.mpr ⟨hq, hqu, hu.ne'⟩)

set_option maxHeartbeats 650000 in
theorem delta_coprime {u w d : ℕ} {c : ℝ} (hu : 0 < u)
    (hD : ShiftTriangle.delta w c u ≠ 0)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    u.Coprime d := by
  apply coprime_of_rough hu _ hd
  by_contra hn
  apply hD
  have hP : MassConvolution.P w u = 0 := by
    unfold MassConvolution.P
    apply if_neg
    rintro ⟨hp, hw⟩
    apply hn
    rw [hp.primeFactors]
    apply Finset.disjoint_left.mpr
    intro q hq he
    obtain rfl := Finset.mem_singleton.mp he
    exact (not_le_of_gt hw) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  rw [ShiftTriangle.delta, Pi.sub_apply, hP, MassConvolution.U, if_neg hn, sub_zero]

set_option maxHeartbeats 650000 in
theorem beta_coprime {N p R w n v d : ℕ} {e : ℝ} (hv : 0 < v)
    (hB : FreezeFixed.beta N p R w n e v ≠ 0)
    (hd : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ w) :
    v.Coprime d := by
  apply coprime_of_rough hv _ hd
  by_contra hn
  exact hB (FreezeSupport.beta hv hn N p R n e)

set_option maxHeartbeats 650000 in
theorem delta_bound {N w u b : ℕ} (hu : u ∈ Finset.Icc 1 (2*N))
    (hC : FreezeBound.H N + SlotPrice.C w ≤ 197 * (b : ℝ)) (hb : 197 ≤ b) :
    |ShiftTriangle.delta w (SlotPrice.C w) u| ≤ (b : ℝ)^2 := by
  obtain ⟨hu1, hNu⟩ := Finset.mem_Icc.mp hu
  have hCu : 0 ≤ SlotPrice.C w := by
    unfold SlotPrice.C MassClass.V ShortPair.model
    exact div_nonneg zero_le_one (Finset.prod_nonneg fun q hq =>
      sub_nonneg.mpr ((PrimeMask.limits hq).2.1.trans (by norm_num)))
  have hlog : Real.log (u : ℝ) ≤ FreezeBound.H N :=
    Real.log_le_log (by exact_mod_cast (show 0 < u from hu1)) (Nat.cast_le.mpr hNu)
  have hH : 0 ≤ FreezeBound.H N :=
    (Real.log_nonneg (by exact_mod_cast hu1)).trans hlog
  have hP : |MassConvolution.P w u| ≤ FreezeBound.H N := by
    rw [abs_of_nonneg (SlotDivisors.nonneg _ _), MassConvolution.P]
    split
    · exact hlog
    · exact hH
  have hU : |MassConvolution.U w u (SlotPrice.C w)| ≤ SlotPrice.C w := by
    unfold MassConvolution.U
    split
    · exact (abs_of_nonneg hCu).le
    · simpa only [abs_zero] using hCu
  calc
    _ ≤ FreezeBound.H N + SlotPrice.C w := by
      rw [ShiftTriangle.delta, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add hP hU)
    _ ≤ 197 * (b : ℝ) := hC
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem beta_bound {N p R w n v b : ℕ} {e : ℝ} (hN : 2 ≤ N) (hR : 0 < R)
    (hv : v ∈ Finset.Icc 1 (2*N)) (hn : (n : ℝ) * FreezeSum.C n R e ≤ (b : ℝ)^2) :
    |FreezeFixed.beta N p R w n e v| ≤ (b : ℝ)^2 :=
  (MarginBeta.bounded hN hR hv p w n e).trans hn

end FiveCycle.PairRough
end

/- Upstream section StairEndpoint. -/
section
namespace FiveCycle.StairEndpoint

set_option maxHeartbeats 650000 in
theorem bounds {H J N Q j : ℕ} (hH : 0 < H) (hN : N = H*J) (hJ : 2*Q ≤ J)
    (hQ : Q ∣ H) (hj : j < Q) :
    let a := StairGrid.edge H Q j
    let c := StairGrid.edge H Q (j+1)
    J ≤ 2*(N/a) ∧ N/a ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*(N/a) := by
  let a := StairGrid.edge H Q j
  let c := StairGrid.edge H Q (j+1)
  let V := N/a
  change J ≤ 2*V ∧ V ≤ J ∧ J ≤ 2*N/c ∧ 2*N/c ≤ 2*V
  obtain ⟨hHa, hac, hcH, hdiff⟩ := StairGrid.limits hH hQ hj
  change H ≤ a at hHa
  change a < c at hac
  change c ≤ 2*H at hcH
  change Q*(c-a) = H at hdiff
  have ha : 0 < a := hH.trans_le hHa
  have hwidth : 2*H ≤ (c-a)*J := calc
    _ = (c-a)*(2*Q) := by rw [← hdiff]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hJ
  have hband : (J+1)*a ≤ 2*N := calc
    _ = J*a+a := by ring
    _ ≤ J*a+(c-a)*J := Nat.add_le_add_left (hac.le.trans (hcH.trans hwidth)) _
    _ = J*(a+(c-a)) := by ring
    _ = J*c := by rw [show a+(c-a) = c by omega]
    _ ≤ J*(2*H) := Nat.mul_le_mul_left _ hcH
    _ = _ := by rw [hN]; ring
  have he : N < (V+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self V)
  have hJV : J ≤ 2*V := by
    apply le_of_not_gt
    intro ht
    have hmul : (2*(V+1))*a ≤ (J+1)*a := Nat.mul_le_mul_right _ (by omega)
    have hlow : 2*N < (2*(V+1))*a := calc
      _ < 2*((V+1)*a) := Nat.mul_lt_mul_of_pos_left he (by decide)
      _ = _ := by ring
    exact (not_lt_of_ge (hmul.trans hband)) hlow
  have hround : a ≤ (c-a)*(2*V+1) :=
    (hac.le.trans (hcH.trans hwidth)).trans
      (Nat.mul_le_mul_left _ (hJV.trans (Nat.le_succ _)))
  exact ⟨hJV, StairGeometry.endpoints ha hac hN hHa hcH hround⟩

end FiveCycle.StairEndpoint
end

/- Upstream section TagGeometry. -/
section
namespace FiveCycle.TagGeometry

set_option maxHeartbeats 650000 in
theorem bounds {b k q i j : ℕ} (he : Even b) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hi : i ∈ StairPartition.indices b k) (hj : j < (2:ℕ)^q) :
    let N : ℕ := 2^(b-1)
    let H : ℕ := 2^i
    let a := StairGrid.edge H (2^q) j
    let c := StairGrid.edge H (2^q) (j+1)
    let V := N/a
    let B := 2*N/c
    H ≤ a ∧ a < c ∧ c ≤ 2*H ∧ V ≤ B ∧ B ≤ 2*V ∧
      N ≤ 2*H*V ∧ H*V ≤ N ∧ 2^k ≤ H ∧ 2^k ≤ V ∧
      (2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) := by
  let N : ℕ := 2^(b-1)
  let H : ℕ := 2^i
  let J : ℕ := 2^(b-1-i)
  let Q : ℕ := 2^q
  let a := StairGrid.edge H Q j
  let c := StairGrid.edge H Q (j+1)
  let V := N/a
  let B := 2*N/c
  change H ≤ a ∧ a < c ∧ c ≤ 2*H ∧ V ≤ B ∧ B ≤ 2*V ∧
    N ≤ 2*H*V ∧ H*V ≤ N ∧ 2^k ≤ H ∧ 2^k ≤ V ∧
    (2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
  obtain ⟨hNJ, hH, hJ, _, _⟩ := StairBand.bounds hk hi
  change N = H*J at hNJ
  change 2^k ≤ H at hH
  change 2*2^k ≤ J at hJ
  have hki : k ≤ i := by
    simp only [StairPartition.indices, Finset.mem_union, Finset.mem_Ico] at hi
    omega
  have hQ : Q ∣ H := pow_dvd_pow 2 (hq.trans hki)
  have h2Q : 2*Q ≤ J := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hq)).trans hJ
  have hHp : 0 < H := Nat.pow_pos (by decide)
  obtain ⟨hHa, hac, hcH, _⟩ := StairGrid.limits hHp hQ hj
  change H ≤ a at hHa
  change a < c at hac
  change c ≤ 2*H at hcH
  obtain ⟨hJV, hVJ, hJB, hBV⟩ := StairEndpoint.bounds hHp hNJ h2Q hQ hj
  change J ≤ 2*V at hJV
  change V ≤ J at hVJ
  change J ≤ B at hJB
  change B ≤ 2*V at hBV
  have hNV : N ≤ 2*H*V := calc
    _ = H*J := hNJ
    _ ≤ H*(2*V) := Nat.mul_le_mul_left H hJV
    _ = _ := by ring
  have hVN : H*V ≤ N := by
    rw [hNJ]
    exact Nat.mul_le_mul_left H hVJ
  have hkV : 2^k ≤ V := Nat.le_of_mul_le_mul_left (hJ.trans hJV) (by decide : 0 < 2)
  exact ⟨hHa, hac, hcH, hVJ.trans hJB, hBV, hNV, hVN, hH, hkV,
    StairBand.separated hk hi he hVJ hJV⟩

end FiveCycle.TagGeometry
end

/- Upstream section TagStair. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt

namespace FiveCycle.TagStair

open FiveCycle.TagChoice FiveCycle.TagBound FiveCycle.MarkLoss FiveCycle.StairGrid
open FiveCycle.StairError FiveCycle.StairTriangle FiveCycle.StairPartition

set_option maxHeartbeats 850000 in
def Cells (N b k Q : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ i ∈ indices b k, ∀ j ∈ Finset.range Q,
    Energy N b I P (strip (2^i) Q j)
      (Finset.Ioc (N/edge (2^i) Q j) (2*N/edge (2^i) Q (j+1))) D B

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {N b k q : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hn : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hQ : 2^q ≤ 4*b^2) (ha : 0 ≤ A)
    (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l + 1) = G (l+1))
    (hf : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (he : Cells N b k (2^q) I P D B) :
    |stair N b k (2^q) (term (fun i => G i * Z I P (i-1)) D B)| ≤ 8*A/b := by
  have hb : 0 < b := by omega
  have hn' : 0 < N := by rw [hn]; positivity
  have hN : 2*N = 2^b := by rw [hn,← pow_succ',Nat.sub_add_cancel hb]
  let F := term (fun i => G i * Z I P (i-1)) D B
  let L := (b:ℝ)*(2*(N:ℝ)*A/(b:ℝ)^5)
  have hl : 0 ≤ L := by unfold L; positivity
  have hi (i : ℕ) (hi : i ∈ indices b k) :
      |rectangles N (2^i) (2^q) F| ≤ (↑(2^q:ℕ):ℝ)*L := by
    have hh := (StairBand.bounds hk hi).2.1
    have hqi := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)
    have hj (j : ℕ) (hj : j ∈ Finset.range (2^q)) :
        |∑ u ∈ strip (2^i) (2^q) j,
          piece N (edge (2^i) (2^q) j) (edge (2^i) (2^q) (j+1)) F u| ≤ L := by
      obtain ⟨hl',hac,_,_⟩ := limits (by positivity : 0 < (2:ℕ)^i) (pow_dvd_pow 2 hqi)
        (Finset.mem_range.mp hj)
      let S := strip (2^i) (2^q) j
      let T := Finset.Ioc (N/edge (2^i) (2^q) j) (2*N/edge (2^i) (2^q) (j+1))
      have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ T) :=
        StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl') hac
          (Finset.mem_Ioc.mp hu).1 (Finset.mem_Ioc.mp hu).2 hv
      have hu' (u : ℕ) (h : u ∈ S) (v : ℕ) (h' : v ∈ T) : u*v-1+1 = u*v := by
        have := hu u h v h'
        omega
      refine le_trans (le_of_eq ?_) (TagBound.bound (G := fun x => G (x+1))
        hb hN ha hp hd hg ?_ ?_ (he i hi j hj))
      · apply congrArg abs
        refine Finset.sum_congr rfl fun u h => Finset.sum_congr rfl fun v h' => ?_
        rw [hu' u h v h']
        rfl
      · intro u h v h'
        have := hu u h v h'
        omega
      · intro u h v h'
        rw [hu' u h v h']
        exact hf _ (Finset.mem_Ioc.mpr (hu u h v h'))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [stair,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hi)) (by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hQ' : (↑(2^q:ℕ):ℝ) ≤ 4*(b:ℝ)^2 := by exact_mod_cast hQ
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr (card b k))
    (mul_le_mul_of_nonneg_right hQ' hl) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  unfold L
  field_simp
  all_goals ring

end FiveCycle.TagStair
end

/- Upstream section StairSelector. -/
section
open scoped BigOperators Classical

namespace FiveCycle.StairSelector

set_option maxHeartbeats 650000 in
noncomputable def G0 (s m z : ℕ) : ℝ :=
  MassBox.F s m (z+1) - MassBox.center s m

set_option maxHeartbeats 650000 in
theorem selector_iff {a z : ℕ} (ha6 : a ≡ 1 [MOD 60]) (haD : a.Coprime 240240) :
    a*z ≡ 116116 [MOD 240240] ↔ z ≡ 116116 [MOD 240240] := by
  have hfix : a*116116 ≡ 116116 [MOD 240240] := by
    simpa only [one_mul] using (ha6.mul_right' 116116).of_dvd (by decide : 240240 ∣ 60*116116)
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime haD.symm (h.trans hfix.symm),
    fun h => (h.mul_left a).trans hfix⟩

set_option maxHeartbeats 650000 in
private theorem shift_class (z : ℕ) :
    (z+1) % 240240 = 116117 ↔ z ≡ 116116 [MOD 240240] := by
  have he : (z+1) ≡ (116116+1) [MOD 240240] ↔ z ≡ 116116 [MOD 240240] :=
    ⟨Nat.ModEq.add_right_cancel' 1, Nat.ModEq.add_right 1⟩
  simpa only [Nat.ModEq, show (116116+1) % 240240 = 116117 by decide] using he

set_option maxHeartbeats 650000 in
theorem weight_mul {S : Finset ℕ} {a z k : ℕ} (hS : ∀ q ∈ S, a.Coprime q) :
    BoxWeight.weight S k (a*z) = BoxWeight.weight S k z := by
  rw [BoxWeight.formula, BoxWeight.formula]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : a.Coprime (BoxWeight.base f) :=
    Nat.Coprime.prod_right fun i _ => hS _ (f i).property
  have hd : BoxWeight.base f ∣ a*z ↔ BoxWeight.base f ∣ z :=
    ⟨hc.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h a⟩
  simp only [hd]

set_option maxHeartbeats 650000 in
theorem invariant {s m a z : ℕ} (ha6 : a ≡ 1 [MOD 60]) (haD : a.Coprime 240240)
    (hSlots : ∀ q ∈ BoxDyadic.choices s m, a.Coprime q) :
    G0 s m (a*z) = G0 s m z := by
  simp only [G0, MassBox.F, Nat.add_sub_cancel, shift_class, selector_iff ha6 haD,
    weight_mul hSlots]

end FiveCycle.StairSelector
end

/- Upstream section BandSelector. -/
section
open scoped BigOperators
open Filter FiveCycle.BoxDyadic FiveCycle.BandFamily

namespace FiveCycle.BandSelector

set_option maxHeartbeats 650000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → ∀ z : ℕ,
        StairSelector.G0 s m ((∏ i ∈ I, f i) * z) = StairSelector.G0 s m z := by
  filter_upwards [BandEligible.eligible hs K (by norm_num : (0 : ℝ) < 1),
    SlotCut.small hs 1,
    (StairExchange.grows hs).eventually (eventually_ge_atTop (500 : ℕ))] with m he hsmall hb
  intro I P h f hf z
  have hw : SlotCut.W s m ≤ 2 ^ left s m := by
    have him : SlotCut.index s m ≤ m := by simpa only [mul_one] using hsmall
    have hml : m ≤ left s m :=
      Nat.le_mul_of_pos_left _ (show 0 < 12*s-9 by omega)
    exact Nat.pow_le_pow_right (by decide) (him.trans hml)
  have hlarge : 240240 ≤ (bits s m)^2 :=
    (by decide : 240240 ≤ (500:ℕ)^2).trans (Nat.pow_le_pow_left hb 2)
  have hlabel (i : ℕ) (hi : i ∈ I) :
      (f i).Prime ∧ (bits s m)^2 < f i ∧ f i ≤ SlotCut.W s m :=
    (he I P h).2.2 i hi (f i) (hf i hi)
  apply StairSelector.invariant (h.sign f hf)
  · apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply (hlabel i hi).1.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (hlarge.trans_lt (hlabel i hi).2.1))
      (Nat.le_of_dvd (by decide : 0 < 240240) hd)
  · intro q hq
    have hqi := Finset.mem_filter.mp hq
    have hqMin := (Finset.mem_Ioc.mp hqi.1).1
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    have hfi := hlabel i hi
    have hneq : f i ≠ q := ne_of_lt (hfi.2.2.trans_lt (hw.trans_lt hqMin))
    apply hfi.1.coprime_iff_not_dvd.mpr
    intro hd
    exact hneq ((Nat.dvd_prime hqi.2).mp hd |>.resolve_left hfi.1.ne_one)

end FiveCycle.BandSelector
end

/- Upstream section BandReduce. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.BandReduce

open FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.MassBox FiveCycle.MarkExchange
variable {K s d p R n : ℕ} {e : ℝ}

set_option maxHeartbeats 850000 in
theorem supply (hs : 100 ≤ s) (hK : 16 ∣ K) :
    ∀ᶠ m : ℕ in atTop, ∃ I P, Family K (bits s m) I P := by
  filter_upwards [(StairExchange.grows hs).eventually (BandGrid.grows K 400)] with m h
  exact exists_family hK h

set_option maxHeartbeats 850000 in
theorem reduce (hs : 100 ≤ s) (hK : 16 ∣ K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      value s p R n e d m I P ≤ center s m / 512) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  refine ⟨K,fun ε he => ?_⟩
  apply (h.and_eventually ((supply hs hK).and (BandEligible.eligible hs K he))).mono
  intro m hm
  obtain ⟨I,P,hf⟩ := hm.2.1
  exact ⟨I,P,hm.2.2 I P hf,hm.1 I P hf⟩

end FiveCycle.BandReduce
end

/- Upstream section TagExchange. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt

namespace FiveCycle.TagExchange

open FiveCycle.BandFamily FiveCycle.TagChoice FiveCycle.TagStair FiveCycle.BoxDyadic FiveCycle.SlotCut
open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotCenter FiveCycle.MarkExchange

set_option maxHeartbeats 850000 in
def Square (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  Cells (N s m) (bits s m) (bits s m/d) (2^StairExchange.q (bits s m)) I P
    (ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))) (FreezeFixed.beta (N s m) p R (W s m) n e)

variable {s d p R n K : ℕ} {e : ℝ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (K p R n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Square s p R n e d m I P → |value s p R n e d m I P| ≤ center s m / 512 := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt (4096*ratio s)
  have hr := (SlotCenter.positive hs).2
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K 1),
    (StairExchange.grows hs).eventually (eventually_ge_atTop b₀),
    BandSelector.eventual hs K] with m hc hm hsc hg ht hsel
  intro I P h he
  obtain ⟨_,hc',hf⟩ := hc
  have hx := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨_,_,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,hQ,_⟩ := hsc h1 h2
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q hq' => (Finset.mem_filter.mp (h.band i hi hq')).2
  have hi (f : Tags I P) (l : ℕ) :
      StairSelector.G0 s m (product f * l) = StairSelector.G0 s m l := by
    rw [← extend_prod]
    exact hsel I P h (extend f) (extend_mem f) l
  have hu : 4096*ratio s ≤ (bits s m:ℝ) := hb₀.le.trans (Nat.cast_le.mpr ht)
  have hb : (0:ℝ) < bits s m := lt_of_lt_of_le (by positivity) hu
  refine (TagStair.bound (N := N s m) (G := fun i => F s m i - center s m)
    rfl hk hq hQ (by positivity) hp (BandFamily.disjoint h hg) hi hf he).trans ?_
  apply (div_le_iff₀ hb).mpr
  linarith only [mul_le_mul_of_nonneg_right hu hx.le]

set_option maxHeartbeats 850000 in
theorem reduce (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 16 ∣ K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Square s p R n e d m I P) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  apply BandReduce.reduce hs hK
  apply (h.and_eventually (eventual hs hd K p R n e)).mono
  intro m hm I P hf
  exact le_trans (le_abs_self _) (hm.2 I P hf (hm.1 I P hf))

end FiveCycle.TagExchange
end

/- Upstream section PairExchange. -/
section
open scoped BigOperators Classical

open Filter
namespace FiveCycle.PairExchange

open FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.MassData FiveCycle.MassBox
open FiveCycle.StairGrid FiveCycle.PairTags FiveCycle.StairPartition FiveCycle.StairExchange

set_option maxHeartbeats 850000 in
def Target (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    PairEnergy.main (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B ≤
        (N s m:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2

variable {s d K R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Target s p R n e d m I P → TagExchange.Square s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd]
    with m hc hm hsc hg ht hm'
  intro I P h he i hi' j hj
  let b := bits s m
  let k := bits s m / d
  let X := N s m
  let Q : ℕ := 2^q b
  let a := edge (2^i) Q j
  let c := edge (2^i) Q (j+1)
  let V := X / a
  let S := strip (2^i) Q j
  let T := Finset.Ioc V (2*X/c)
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  have hb : 197 ≤ b := by omega
  obtain ⟨hw,ha,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,hac,hr,_,hB,_,hv,_,_,hx⟩ :=
    TagGeometry.bounds heven hk hq hi' (Finset.mem_range.mp hj)
  have hk2 : 2 ≤ k := by
    have hu : 1 ≤ index s m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0,pow_zero] at hw
      omega
    omega
  have hn : 2 ≤ X := hc.1
  have hn' : 2*X = 2^b := by
    change 2*2^(b-1) = 2^b
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs' : S ⊆ Finset.Icc 1 (2*2^i) := by
    intro u hu
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hr⟩
  have ht' : T ⊆ Finset.Icc 1 (2*V) := by
    intro v hv'
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hv'
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hB⟩
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : 1 < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨lt_trans hn h3,h4⟩
  refine PairEnergy.bound (by omega : 32 ≤ b) hn' h (by omega) hk2 hs' ht' hv hx ?_ hu ?_ (he i hi' j hj)
  · intro u h3 v h4
    have hu' := (Finset.mem_Icc.mp (hs' h3)).1
    have hv' := (Finset.mem_Icc.mp (ht' h4)).1
    have hm1 := (hu u h3 v h4).2
    have hd' := PairRough.delta_bound (N := X) (w := W s m)
      (Finset.mem_Icc.mpr ⟨hu',(Nat.le_mul_of_pos_right _ hv').trans hm1⟩)
      hm'.2.2.2.2.2.2 hb
    have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
      hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
    have he' := PairRough.beta_bound (p := p) (w := W s m) hn hR
      (Finset.mem_Icc.mpr ⟨hv',(Nat.le_mul_of_pos_left _ hu').trans hm1⟩) hb'
    rw [abs_mul]
    exact (mul_le_mul hd' he' (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  · intro y hy
    obtain ⟨_,h'⟩ := hy
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h'
    rw [← (Finset.mem_filter.mp hf).2]
    have hz := (TagRange.bounds (by omega) (by omega) h hK f).2.2.2
    omega

end FiveCycle.PairExchange
end

/- Upstream section ArcExchange. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcExchange

open Filter FiveCycle.TagChoice

open FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.MassData FiveCycle.MassBox
open FiveCycle.StairGrid FiveCycle.PairTags FiveCycle.StairPartition FiveCycle.StairExchange

set_option maxHeartbeats 850000 in
def Input (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    ArcCell.request b (N s m) (2^y) (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B

variable {s d K R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (K : ℕ) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → PairExchange.Target s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+2244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd]
    with m hc hm hsc hg ht hm'
  intro I P h he i hi' j hj y hy hA
  let b := bits s m
  let k := bits s m / d
  let X := N s m
  let Q : ℕ := 2^q b
  let a := edge (2^i) Q j
  let c := edge (2^i) Q (j+1)
  let V := X / a
  let S := strip (2^i) Q j
  let T := Finset.Ioc V (2*X/c)
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  have hb : 197 ≤ b := by omega
  obtain ⟨hw,ha,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,hac,hr,_,hB,_,hv,_,_,hx⟩ :=
    TagGeometry.bounds heven hk hq hi' (Finset.mem_range.mp hj)
  have hk2 : 2 ≤ k := by
    have hu : 1 ≤ index s m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0,pow_zero] at hw
      omega
    omega
  have hn : 2 ≤ X := hc.1
  have hn' : 2*X = 2^b := by
    change 2*2^(b-1) = 2^b
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs' : S ⊆ Finset.Icc 1 (2*2^i) := by
    intro u hu
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hr⟩
  have ht' : T ⊆ Finset.Icc 1 (2*V) := by
    intro v hv'
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hv'
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hB⟩
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : 1 < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨lt_trans hn h3,h4⟩
  have htags (a : ℕ) (ha : a ∈ tags I P y) : 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p := by
    obtain ⟨_,hl',hu',_⟩ := PairTags.bounds h (by omega) y a ha
    refine ⟨hl',hu',?_⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
    intro q hq' hd'
    obtain ⟨i',_,hi⟩ := (hq'.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp hd'
    have hm1 := Finset.mem_filter.mp (h.band _ i'.property (f i').property)
    rw [((Nat.dvd_prime hm1.2).mp hi).resolve_left hq'.ne_one]
    exact (BandSize.lower (K := K) (b := bits s m) (C := 224) (by omega) i').2.trans_lt
      (Finset.mem_Ioc.mp hm1.1).1
  refine ArcCell.bound (by omega : 32 ≤ b) hn' (by positivity) hk2 htags hs' ht' hv hx ?_
    hu (he i hi' j hj y hy hA)
  · intro u h3 v h4
    have hu' := (Finset.mem_Icc.mp (hs' h3)).1
    have hv' := (Finset.mem_Icc.mp (ht' h4)).1
    have hm1 := (hu u h3 v h4).2
    have hd' := PairRough.delta_bound (N := X) (w := W s m)
      (Finset.mem_Icc.mpr ⟨hu',(Nat.le_mul_of_pos_right _ hv').trans hm1⟩)
      hm'.2.2.2.2.2.2 hb
    have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
      hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
    have he' := PairRough.beta_bound (p := p) (w := W s m) hn hR
      (Finset.mem_Icc.mpr ⟨hv',(Nat.le_mul_of_pos_left _ hu').trans hm1⟩) hb'
    rw [abs_mul]
    exact (mul_le_mul hd' he' (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end FiveCycle.ArcExchange
end

/- Upstream section ArcInstance. -/
section
namespace FiveCycle.ArcInstance

set_option maxHeartbeats 850000 in
theorem build {b k N H V Y p R w n : ℕ} {e : ℝ} {A S T : Finset ℕ}
    (hb : 197 ≤ b) (hx : 2*N = 2^b) (hk : 2 ≤ k) (hN : 2 ≤ N) (hR : 0 < R)
    (hC : FreezeBound.H N + SlotPrice.C w ≤ 197*(b:ℝ))
    (hn : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2)
    (hHV : 0 < H*V) (hhi : H*V ≤ N) (hlo : N ≤ 2*(H*V))
    (hsep : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hS : S ⊆ Finset.Icc 1 (2*H)) (hT : T ⊆ Finset.Icc 1 (2*V))
    (huv : ∀ u ∈ S, ∀ v ∈ T, N < u*v ∧ u*v ≤ 2*N)
    (hY : 0 < Y) (hA : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hprime : ∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → q ≤ w) :
    ArcData.Cell b (2*N) Y (H*V) A S T (ShiftTriangle.delta w (SlotPrice.C w))
      (FreezeFixed.beta N p R w n e) := by
  have axes (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ T) :
      u ∈ Finset.Icc 1 (2*N) ∧ v ∈ Finset.Icc 1 (2*N) := by
    have hu₁ := (Finset.mem_Icc.mp (hS hu)).1
    have hv₁ := (Finset.mem_Icc.mp (hT hv)).1
    have hvu := (huv u hu v hv).2
    exact ⟨Finset.mem_Icc.mpr ⟨hu₁, (Nat.le_mul_of_pos_right _ hv₁).trans hvu⟩,
      Finset.mem_Icc.mpr ⟨hv₁, (Nat.le_mul_of_pos_left _ hu₁).trans hvu⟩⟩
  refine {
    hb := by omega
    hx := hx
    hl := hHV
    hL := by omega
    hY := hY
    ha := hA
    hc := ?_
    hu := ?_
    lo := ?_
    short := ?_
    hd := ?_
  }
  · intro a ha u hu v hv hne
    obtain ⟨hu', hv'⟩ := axes u hu v hv
    have hD : ShiftTriangle.delta w (SlotPrice.C w) u ≠ 0 :=
      fun h => hne (by rw [h, zero_mul])
    have hB : FreezeFixed.beta N p R w n e v ≠ 0 :=
      fun h => hne (by rw [h, mul_zero])
    have huC := PairRough.delta_coprime (Finset.mem_Icc.mp hu').1 hD (hprime a ha)
    have hvC := PairRough.beta_coprime (Finset.mem_Icc.mp hv').1 hB (hprime a ha)
    exact huC.symm.mul_right hvC.symm
  · intro u hu v hv
    exact ⟨(show 1 < N by omega).trans (huv u hu v hv).1, (huv u hu v hv).2⟩
  · intro u hu v hv
    exact hhi.trans (huv u hu v hv).1.le
  · have hs := PairShort.min_mul (Y := 1) (Nat.one_le_pow _ _ (by decide)) hk hhi hsep
    rw [mul_one] at hs
    rcases le_total H V with h | h
    · exact ⟨2*H, by simpa only [min_eq_left h] using hs, Or.inl hS⟩
    · exact ⟨2*V, by simpa only [min_eq_right h] using hs, Or.inr hT⟩
  · intro u hu v hv
    obtain ⟨hu', hv'⟩ := axes u hu v hv
    rw [abs_mul]
    exact (mul_le_mul (PairRough.delta_bound hu' hC hb) (PairRough.beta_bound hN hR hv' hn)
      (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end FiveCycle.ArcInstance
end

/- Upstream section ArcTransfer. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcTransfer

open Filter FiveCycle.TagChoice

open FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.MassData FiveCycle.MassBox
open FiveCycle.StairGrid FiveCycle.PairTags FiveCycle.StairPartition FiveCycle.StairExchange

set_option maxHeartbeats 850000 in
def Input (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    ArcTask.request b (N s m) (2^y) (2^i*(N s m/edge (2^i) Q j)) (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B

variable {s d K R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → ArcExchange.Input s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+2244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd,
    (StairExchange.grows hs).eventually (SieveDyadic.dominates 8 288)]
    with m hc hm hsc hg ht hm' hbig
  intro I P h he i hi' j hj y hy hA
  let b := bits s m
  let k := bits s m / d
  let X := N s m
  let Q : ℕ := 2^q b
  let a := edge (2^i) Q j
  let c := edge (2^i) Q (j+1)
  let V := X / a
  let S := strip (2^i) Q j
  let T := Finset.Ioc V (2*X/c)
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  have hb : 197 ≤ b := by omega
  obtain ⟨hw,ha,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,hac,hr,_,hB,hlo,hv,_,_,hx⟩ :=
    TagGeometry.bounds heven hk hq hi' (Finset.mem_range.mp hj)
  have hk2 : 2 ≤ k := by
    have hu : 1 ≤ index s m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0,pow_zero] at hw
      omega
    omega
  have hn : 2 ≤ X := hc.1
  have hn' : 2*X = 2^b := by
    change 2*2^(b-1) = 2^b
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs' : S ⊆ Finset.Icc 1 (2*2^i) := by
    intro u hu
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hr⟩
  have ht' : T ⊆ Finset.Icc 1 (2*V) := by
    intro v hv'
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hv'
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hB⟩
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : X < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨h3,h4⟩
  have htgs := ArcTags.bounds (y := y) (by omega : 0 < bits s m) hK hg h
  have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
    hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
  have hlow : X ≤ 2*(2^i * V) := by rw [← mul_assoc]; exact hlo
  have hd' := ArcInstance.build (p := p) (A := tags I P y) hb hn' hk2 hn hR
    hm'.2.2.2.2.2.2 hb' (by omega : 0 < 2^i*V) hv hlow hx hs' ht' hu
    (by positivity : 0 < (2:ℕ)^y) (fun a ha => ⟨(htgs a ha).2.1,(htgs a ha).2.2.1⟩)
    (fun a ha q hq hdv => ((htgs a ha).2.2.2 q hq hdv).2)
  refine ArcTask.reduce hd' (by omega) (Finset.mem_range.mp hy) (by exact_mod_cast hbig) hv ?_
    (he i hi' j hj y hy hA)
  obtain ⟨a,ha⟩ := hA
  exact ⟨a,ha,(htgs a ha).1,fun q hq hdv => ((htgs a ha).2.2.2 q hq hdv).1⟩

end FiveCycle.ArcTransfer
end

/- Upstream section SignalTransfer. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalTransfer

open Filter FiveCycle.TagChoice

open FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.MassData FiveCycle.MassBox
open FiveCycle.StairGrid FiveCycle.PairTags FiveCycle.StairPartition FiveCycle.StairExchange

set_option maxHeartbeats 850000 in
def allCells (F : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ → Finset ℕ → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop) (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    F b (N s m) (2^y) (2^i) (N s m/edge (2^i) Q j) (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B

set_option maxHeartbeats 850000 in
def Data (b N Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ArcData.Cell b (2*N) Y (H*V) A S T D B ∧
  ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p

set_option maxHeartbeats 850000 in
abbrev Input := allCells SignalNeed.request

variable {s d K R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      allCells Data s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+2244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd]
    with m hc hm hsc hg ht hm'
  intro I P h i hi' j hj y hy hA
  let b := bits s m
  let k := bits s m / d
  let X := N s m
  let Q : ℕ := 2^q b
  let a := edge (2^i) Q j
  let c := edge (2^i) Q (j+1)
  let V := X / a
  let S := strip (2^i) Q j
  let T := Finset.Ioc V (2*X/c)
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  have hb : 197 ≤ b := by omega
  obtain ⟨hw,ha,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,hac,hr,_,hB,hlo,hv,_,_,hx⟩ :=
    TagGeometry.bounds heven hk hq hi' (Finset.mem_range.mp hj)
  have hk2 : 2 ≤ k := by
    have hu : 1 ≤ index s m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0,pow_zero] at hw
      omega
    omega
  have hn : 2 ≤ X := hc.1
  have hn' : 2*X = 2^b := by
    change 2*2^(b-1) = 2^b
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs' : S ⊆ Finset.Icc 1 (2*2^i) := by
    intro u hu
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hr⟩
  have ht' : T ⊆ Finset.Icc 1 (2*V) := by
    intro v hv'
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hv'
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hB⟩
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : X < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨h3,h4⟩
  have htgs := ArcTags.bounds (y := y) (by omega : 0 < bits s m) hK hg h
  have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
    hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
  have hlow : X ≤ 2*(2^i * V) := by rw [← mul_assoc]; exact hlo
  have hd' := ArcInstance.build (p := p) (A := tags I P y) hb hn' hk2 hn hR
    hm'.2.2.2.2.2.2 hb' (by omega : 0 < 2^i*V) hv hlow hx hs' ht' hu
    (by positivity : 0 < (2:ℕ)^y) (fun a ha => ⟨(htgs a ha).2.1,(htgs a ha).2.2.1⟩)
    (fun a ha q hq hdv => ((htgs a ha).2.2.2 q hq hdv).2)
  obtain ⟨a,ha⟩ := hA
  exact ⟨hd',a,ha,(htgs a ha).1,fun q hq hdv => ((htgs a ha).2.2.2 q hq hdv).1⟩

set_option maxHeartbeats 850000 in
theorem reduce (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → ArcTransfer.Input s p R n e d m I P := by
  filter_upwards [eventual hs hd hK hR p n e,
    (StairExchange.grows hs).eventually (eventually_ge_atTop 32)] with m h hb
  intro I P hI he i hi j hj y hy hA
  obtain ⟨hc,ha⟩ := h I P hI i hi j hj y hy hA
  exact SignalNeed.reduce hc hb (Finset.mem_range.mp hy) ha (he i hi j hj y hy hA)

end FiveCycle.SignalTransfer
end

/- Upstream section GramTransfer. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramTransfer

open Filter FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.SignalPhase FiveCycle.ArcTask
open FiveCycle.ArcGrid FiveCycle.PairTags FiveCycle.SignalBound FiveCycle.ArcNodes
open FiveCycle.TagChoice FiveCycle.StairGrid FiveCycle.SlotCut FiveCycle.MassData FiveCycle.MassBox

set_option maxHeartbeats 850000 in
def signed (b Y H : ℕ) (A S : Finset ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y), ∀ z x : ZMod q,
    let E := rare b (freq (degree b)) (short (modulus b) r (period b) Y A z)
    ∀ k ∈ E, ‖left (period b) H S D x k‖ ≤ 1/(b:ℝ)^240

set_option maxHeartbeats 850000 in
def request (b N Y H _V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  signed b Y H A S D ∧ ArcTask.minor b N Y A S T D B

set_option maxHeartbeats 850000 in
abbrev Input := SignalTransfer.allCells request

set_option maxHeartbeats 850000 in
theorem reduce {s d K R : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → SignalTransfer.Input s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)),
    GramSupply.eventual hs hd hK] with m hc hm hsc ht hg
  intro I P hI h i hi j hj y hy ha
  obtain ⟨hleft,hmn⟩ := h i hi j hj y hy ha
  refine ⟨?_,hmn⟩
  intro q hq c hqc r hr z x
  refine ⟨hleft q c hqc r hr z x,?_⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hm
  obtain ⟨hq',_,_,_⟩ := hsc h1 h2
  obtain ⟨_,_,_,_,hB,_,_,_,hv,_⟩ :=
    TagGeometry.bounds heven hk hq' hi (Finset.mem_range.mp hj)
  have hn : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
    hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
  refine hg I P hI y ha _ hv _ ?_ _ ?_ _ q r c z x
  · intro v h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Ioc.mpr ⟨h₁,h₂.trans hB⟩
  · intro v h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
    exact PairRough.beta_bound hc.1 hR
      (Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h₁,h₂.trans (Nat.div_le_self _ _)⟩) hn

end FiveCycle.GramTransfer
end

/- Upstream section SignedSlot. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignedSlot

open FiveCycle.ArcTask FiveCycle.SignalPhase FiveCycle.ArcGrid FiveCycle.GramTransfer

set_option maxHeartbeats 850000 in
def estimate (b w H : ℕ) (S : Finset ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ (f : ℕ) [NeZero f], f ≤ b^64 → f ≤ w →
    ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ k ∈ freq (degree b),
      ‖∑ n ∈ S, (D n:ℂ) * rot (period b) H k n * χ n‖ ≤ H/(b:ℝ)^240

set_option maxHeartbeats 850000 in
theorem reduce {b w Y H : ℕ} {S A : Finset ℕ} {c : ℝ} (hH : 0 < H)
    (hs : ∀ n ∈ S, 0 < n) (hw : b^64 ≤ w)
    (h : estimate b w H S (ShiftTriangle.delta w c)) :
    signed b Y H A S (ShiftTriangle.delta w c) := by
  intro q hq t ht r hr z x E k hk
  have hq' : q ≤ b^64 := (Finset.mem_Icc.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
  have hk' : k ∈ freq (degree b) := (Finset.mem_filter.mp hk).1
  unfold left
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (H:ℝ))]
  rw [div_mul_eq_mul_div,one_mul]
  refine SignedClass.bound S (fun n => (ShiftTriangle.delta w c n:ℂ) * rot (period b) H k n)
    x ?_ (by positivity) ?_
  · intro n hn hne
    refine PairRough.delta_coprime (hs n hn) (c := c) (w := w) ?_ ?_
    · intro hz
      exact hne (by simp [hz])
    intro p _ hdiv
    exact (Nat.le_of_dvd (NeZero.pos q) hdiv).trans (hq'.trans hw)
  intro f hf hd χ hχ
  have hle := (Nat.le_of_dvd (NeZero.pos q) hd).trans hq'
  exact h f hle (hle.trans hw) χ hχ k hk'

end FiveCycle.SignedSlot
end

/- Upstream section CleanBatch. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.CutoffFiber FiveCycle.CutoffPool FiveCycle.PrimeStage
open FiveCycle.PrimeInput FiveCycle.PaidFamily FiveCycle.MasterCrt FiveCycle.CleanSupply

namespace FiveCycle.CleanBatch

variable {J Z n A X T B H W U P V D : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W}

set_option maxHeartbeats 850000 in
structure Ready (d : Scalars X T Z U B H W) (s : Menu J) (A n P V : ℕ) where
  u : Supply X T Z X
  q : Batch u s d A n
  ha : 2 ≤ A
  hp : P = 1 ∨ P.Prime ∧ 5 < P
  clear : ∀ i ∈ u.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1
  low : CutoffPaid.lowOrder u V
  hv : 0 < V

set_option maxHeartbeats 850000 in
theorem select (w : Raw X T Z U H) {k a : ℕ} {ε Y : ℝ} (ha : 2 ≤ A)
    (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z) (hd : 5 ≤ D) (hp : P = 1 ∨ P.Prime ∧ D < P)
    (hl : s.L^2 ≤ Z) (hs : ((exceptional s A d.D).card:ℝ) ≤
      Fintype.card (Grid d.D s.L) * ε) (hε : 0 ≤ ε) (hJ : 0 < J)
    (hc : feeAll X D Z (2^a) Y + CutoffCarrier.feeAll X d.D Z d.j d.Y ε +
      (J:ℝ)*(n*d.N:ℕ) ≤ w.I.card)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n) :
    Nonempty (Ready d s A n P (2^a)) := by
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hz : 1 < Z := (by decide : 1 < 3).trans_le (w.ht.trans w.hz)
  have h₁ : 0 ≤ CutoffCarrier.feeAll X d.D Z d.j d.Y ε := by
    have := Real.log_pos d.hY
    have := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < Z)
    unfold CutoffCarrier.feeAll PrimeCharge.fee
    positivity
  have h₂ : 0 < (J:ℝ)*(n*d.N:ℕ) := by have := d.hN; positivity
  obtain ⟨u,hu,hwin,hpow,hclear⟩ := supply (k := a) w hy hx (by omega : 0 < D) hp
    (by linarith only [hc,h₁,h₂])
  obtain ⟨q⟩ := CutoffPool.select (d := d) hwin hl hs hJ
    (by linarith only [hc,hu]) hk hw hh
  exact ⟨⟨u,q,ha,hp.imp_right (fun h => ⟨h.1,hd.trans_lt h.2⟩),hclear,hpow,by positivity⟩⟩

variable (w : Ready d s A n P V)

set_option maxHeartbeats 850000 in
abbrev family := w.q.result.o.g

set_option maxHeartbeats 850000 in
noncomputable def pool :=
  PaidDesign.pool (PoolSmoothed.setup (PoolReady.input (PoolOutput.input w.q.result) w.q.result.o))

set_option maxHeartbeats 850000 in
theorem paid : ∃ f : HitPaid.Paid (pool w), f.F.card = d.t :=
  PoolReady.paid _ _ d.ht

set_option maxHeartbeats 850000 in
noncomputable def rates : HitJoint.Rates (pool w) (d.target/8) d.V :=
  PoolReady.rates _ _

set_option maxHeartbeats 850000 in
theorem mass : ((pool w).I.card:ℝ)*(pool w).ρ = d.target := by
  have hn := Finset.card_pos.mpr (family w).nonempty
  change ((Finset.univ : Finset ↥(family w).W).card:ℝ)*(d.target/(family w).W.card) = _
  rw [Finset.card_univ,Fintype.card_coe,mul_div_cancel₀ _ (by positivity)]

set_option maxHeartbeats 850000 in
theorem price (r) (hr : r ∈ (pool w).S) : (pool w).p r * r ≤ d.a*(2*d.G+1) := by
  let z := PoolReady.input (PoolOutput.input w.q.result) w.q.result.o
  exact PoolPoint.price (PoolSmoothed.positive (family w)) z.ha (PoolSmoothed.log_le z)
    (z.hz.trans_le (z.hs r hr)) (by rw [PoolSmoothed.number]; exact z.freq r hr)

set_option maxHeartbeats 850000 in
theorem power :
    2^(Monoid.exponent (ZMod (modulusD (family w)))ˣ).factorization 2 ∣ 60*s.E w.q.k*V := by
  have hp := Nat.pos_of_dvd_of_pos (s.dvd w.q.k) (NeZero.pos s.L)
  have hv := w.hv
  refine CutoffPaid.power w.q w.ha (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 60) _) _) ?_
  exact fun i hi r hr h2 hz hd => (w.low i hi r hr h2 hz hd).trans (dvd_mul_left _ _)

end FiveCycle.CleanBatch
end

/- Upstream section SieveRadix. -/
section
open FiveCycle.SieveDyadic

namespace FiveCycle.SieveRadix

set_option maxHeartbeats 600000 in
def radix (v : ℕ) := 2^(v^8/10000)

set_option maxHeartbeats 600000 in
theorem shape {v : ℕ} (hv : 20000 ≤ v) :
    top v ≤ radix v ∧ (radix v)^10000 ≤ lo v ∧ hi v ≤ radix v * lo v ∧
      hi v ≤ (radix v)^40000 ∧ lo v ≤ mid v ∧ 8*mid v ≤ hi v := by
  let q := v^8 / 10000
  have h2v : 2*v ≤ v^7 := by
    calc
      _ ≤ v*v := Nat.mul_le_mul_right v (by omega)
      _ = v^2 := (pow_two v).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hBit : 2*v^7 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
    calc
      2*v^7*10000 = v^7*20000 := by ring
      _ ≤ v^7*v := Nat.mul_le_mul_left _ hv
      _ = v^8 := (pow_succ v 7).symm
  have hFloor : q*10000 ≤ v^8 := Nat.div_mul_le_self _ _
  have hRemainder := Nat.mod_add_div (v^8) 10000
  change v^8 % 10000 + 10000*q = v^8 at hRemainder
  have hMod := Nat.mod_lt (v^8) (by decide : 0 < 10000)
  have hHi : v^8 + 2*v^7 ≤ q*40000 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [top, cut, radix, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v*4 ≤ q by omega)
  · rw [radix, lo, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hFloor
  · rw [hi, bits, radix, lo, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v^8+2*v^7 ≤ q+v^8 by omega)
  · rw [hi, bits, radix, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hHi
  · rw [lo, mid]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
  · rw [hi, bits, mid, show (8 : ℕ) = 2^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3+(v^8+v^7) ≤ v^8+2*v^7 by omega)

set_option maxHeartbeats 600000 in
theorem width {v g : ℕ} (hg : 4410000 ≤ g) :
    (2^(v^8/g))^441 ≤ radix v := by
  rw [radix, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
  calc
    (v^8/g)*441*10000 = (v^8/g)*4410000 := by ring
    _ ≤ (v^8/g)*g := Nat.mul_le_mul_left _ hg
    _ ≤ _ := Nat.div_mul_le_self _ _

end FiveCycle.SieveRadix
end

/- Upstream section SieveSmallPrice. -/
section
namespace FiveCycle.SieveSmallPrice

variable {W T D : ℕ} {r a b c : ℝ}

set_option maxHeartbeats 650000 in
theorem ratio (hr : 1 ≤ r) (hw : r^32 ≤ W) (ht : W ≤ T) (hd : D^2 ≤ T) :
    ((D:ℝ)/T)^(1/8:ℝ) ≤ 1/r^2 := by
  have hp : 0 < r := by linarith
  have hi : r^32 ≤ T := hw.trans (Nat.cast_le.mpr ht)
  have hy : (0:ℝ) < T := (by positivity : 0 < r^32).trans_le hi
  have hD : (D:ℝ)^2 ≤ T := by exact_mod_cast hd
  have hq : (D:ℝ)/T ≤ 1/r^16 := by
    rw [div_le_div_iff₀ hy (by positivity),one_mul]
    apply (pow_le_pow_iff_left₀ (by positivity) hy.le (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul,sq (T:ℝ)]
    exact mul_le_mul hD hi (by positivity) hy.le
  refine (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,← Real.rpow_natCast_mul hp.le,
    show ((16:ℕ):ℝ)*(1/8) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]

set_option maxHeartbeats 650000 in
theorem bound (hr : 1 ≤ r) (hw : r^32 ≤ W) (ht : W ≤ T) (hu : T ≤ W^4) (hd : D^2 ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ r) (hb : b ≤ 2/(W:ℝ)^15) (hc : a*c ≤ r) :
    SieveSmall.cap D T b c a ≤ 3/r := by
  have hp : 0 < r := by linarith
  have h1 : r ≤ W := (le_self_pow₀ hr (by decide : (32:ℕ) ≠ 0)).trans hw
  have hW : (1:ℝ) ≤ W := hr.trans h1
  have hw' : (0:ℝ) < W := hp.trans_le h1
  have ht' : (T:ℝ) ≤ (W:ℝ)^4 := by exact_mod_cast hu
  have hd' : (D:ℝ) ≤ (W:ℝ)^4 := by
    exact_mod_cast ((show D ≤ D^2 by nlinarith).trans hd).trans hu
  have hf : (T:ℝ)^2 * (D:ℝ)^(1/8:ℝ) ≤ (W:ℝ)^12 := by
    have hh := (Real.rpow_le_rpow (by positivity) hd' (by norm_num : (0:ℝ) ≤ 1/8)).trans
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hW) (by norm_num))
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) ht' 2) hh
      (by positivity) (by positivity)).trans_eq (by ring)
  have he : a*b ≤ (W:ℝ)*(2/(W:ℝ)^15) :=
    (mul_le_mul_of_nonneg_left hb ha).trans
      (mul_le_mul_of_nonneg_right (ha'.trans h1) (by positivity))
  unfold SieveSmall.cap
  rw [← mul_assoc, mul_assoc (_ ^ (1/8:ℝ)) a c]
  calc
    _ ≤ (W:ℝ)^12 * ((W:ℝ)*(2/(W:ℝ)^15)) + (1/r^2)*r := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_left he (by positivity)).trans
          (mul_le_mul_of_nonneg_right hf (by positivity)))
        ((mul_le_mul_of_nonneg_left hc (by positivity)).trans
          (mul_le_mul_of_nonneg_right (ratio hr hw ht hd) hp.le))
    _ = 2/(W:ℝ)^2 + 1/r := by field_simp
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp
        (h1.trans (le_self_pow₀ hW (by decide : (2:ℕ) ≠ 0)))
      exact (add_le_add hh le_rfl).trans_eq (by ring)

end FiveCycle.SieveSmallPrice
end
