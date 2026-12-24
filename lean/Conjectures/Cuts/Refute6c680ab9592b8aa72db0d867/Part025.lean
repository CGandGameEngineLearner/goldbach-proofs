import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part024
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp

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

/- Adapted from BPSW.SignalPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalPower

open BPSW.SignalPhase BPSW.ArcSpectrum BPSW.ArcGrid BPSW.SignalBound
open BPSW.ArcBox BPSW.ArcNode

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

end BPSW.SignalPower
end

/- Adapted from BPSW.SignalTask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalTask

open BPSW.ArcTask BPSW.ArcNodes BPSW.SignalPower BPSW.ArcTarget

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

end BPSW.SignalTask
end

/- Adapted from BPSW.SignalNeed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalNeed

open BPSW.ArcData BPSW.ArcTask BPSW.ArcNodes BPSW.SignalPhase BPSW.SignalBound BPSW.ArcGrid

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

end BPSW.SignalNeed
end

/- Adapted from BPSW.PairRough in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairRough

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

end BPSW.PairRough
end

/- Adapted from BPSW.StairEndpoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.StairEndpoint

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

end BPSW.StairEndpoint
end

/- Adapted from BPSW.TagGeometry in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.TagGeometry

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

end BPSW.TagGeometry
end

/- Adapted from BPSW.TagStair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagStair

open BPSW.TagChoice BPSW.TagBound BPSW.MarkLoss BPSW.StairGrid
open BPSW.StairError BPSW.StairTriangle BPSW.StairPartition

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

end BPSW.TagStair
end

/- Adapted from BPSW.StairSelector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.StairSelector

set_option maxHeartbeats 650000 in
noncomputable def G0 (s m z : ℕ) : ℝ :=
  MassBox.F s m (z+1) - MassBox.center s m

set_option maxHeartbeats 650000 in
theorem selector_iff {a z : ℕ} (ha10 : a ≡ 1 [MOD 10]) (haD : a.Coprime 120120) :
    a*z ≡ 12012 [MOD 120120] ↔ z ≡ 12012 [MOD 120120] := by
  have hfix : a*12012 ≡ 12012 [MOD 120120] := by
    simpa only [one_mul, show 10*12012 = 120120 by decide] using ha10.mul_right' 12012
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime haD.symm (h.trans hfix.symm),
    fun h => (h.mul_left a).trans hfix⟩

set_option maxHeartbeats 650000 in
private theorem shift_class (z : ℕ) :
    (z+1) % 120120 = 12013 ↔ z ≡ 12012 [MOD 120120] := by
  have he : (z+1) ≡ (12012+1) [MOD 120120] ↔ z ≡ 12012 [MOD 120120] :=
    ⟨Nat.ModEq.add_right_cancel' 1, Nat.ModEq.add_right 1⟩
  simpa only [Nat.ModEq, show (12012+1) % 120120 = 12013 by decide] using he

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
theorem invariant {s m a z : ℕ} (ha10 : a ≡ 1 [MOD 10]) (haD : a.Coprime 120120)
    (hSlots : ∀ q ∈ BoxDyadic.choices s m, a.Coprime q) :
    G0 s m (a*z) = G0 s m z := by
  simp only [G0, MassBox.F, Nat.add_sub_cancel, shift_class, selector_iff ha10 haD,
    weight_mul hSlots]

end BPSW.StairSelector
end

/- Adapted from BPSW.BandSelector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open Filter BPSW.BoxDyadic BPSW.BandFamily

namespace BPSW.BandSelector

set_option maxHeartbeats 650000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → ∀ z : ℕ,
        StairSelector.G0 s m ((∏ i ∈ I, f i) * z) = StairSelector.G0 s m z := by
  filter_upwards [BandEligible.eligible hs K (by norm_num : (0 : ℝ) < 1),
    SlotCut.small hs 1,
    (StairExchange.grows hs).eventually (eventually_ge_atTop (400 : ℕ))] with m he hsmall hb
  intro I P h f hf z
  have hw : SlotCut.W s m ≤ 2 ^ left s m := by
    have him : SlotCut.index s m ≤ m := by simpa only [mul_one] using hsmall
    have hml : m ≤ left s m :=
      Nat.le_mul_of_pos_left _ (show 0 < 12*s-9 by omega)
    exact Nat.pow_le_pow_right (by decide) (him.trans hml)
  have hlarge : 120120 ≤ (bits s m)^2 :=
    (by decide : 120120 ≤ (400:ℕ)^2).trans (Nat.pow_le_pow_left hb 2)
  have hlabel (i : ℕ) (hi : i ∈ I) :
      (f i).Prime ∧ (bits s m)^2 < f i ∧ f i ≤ SlotCut.W s m :=
    (he I P h).2.2 i hi (f i) (hf i hi)
  apply StairSelector.invariant (h.sign f hf)
  · apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply (hlabel i hi).1.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (hlarge.trans_lt (hlabel i hi).2.1))
      (Nat.le_of_dvd (by decide : 0 < 120120) hd)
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

end BPSW.BandSelector
end

/- Adapted from BPSW.BandReduce in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.BandReduce

open BPSW.BandFamily BPSW.BoxDyadic BPSW.MassBox BPSW.MarkExchange
variable {K s d p R n : ℕ} {e : ℝ}

set_option maxHeartbeats 850000 in
theorem supply (hs : 100 ≤ s) (hK : 4 ∣ K) :
    ∀ᶠ m : ℕ in atTop, ∃ I P, Family K (bits s m) I P := by
  filter_upwards [(StairExchange.grows hs).eventually (BandGrid.grows K 32)] with m h
  exact exists_family hK h

set_option maxHeartbeats 850000 in
theorem reduce (hs : 100 ≤ s) (hK : 4 ∣ K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      value s p R n e d m I P ≤ center s m / 512) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  refine ⟨K,fun ε he => ?_⟩
  apply (h.and_eventually ((supply hs hK).and (BandEligible.eligible hs K he))).mono
  intro m hm
  obtain ⟨I,P,hf⟩ := hm.2.1
  exact ⟨I,P,hm.2.2 I P hf,hm.1 I P hf⟩

end BPSW.BandReduce
end

/- Adapted from BPSW.TagExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagExchange

open BPSW.BandFamily BPSW.TagChoice BPSW.TagStair BPSW.BoxDyadic BPSW.SlotCut
open BPSW.MassBox BPSW.MassData BPSW.SlotCenter BPSW.MarkExchange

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
theorem reduce (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 4 ∣ K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Square s p R n e d m I P) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  apply BandReduce.reduce hs hK
  apply (h.and_eventually (eventual hs hd K p R n e)).mono
  intro m hm I P hf
  exact le_trans (le_abs_self _) (hm.2 I P hf (hm.1 I P hf))

end BPSW.TagExchange
end

/- Adapted from BPSW.PairExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

open Filter
namespace BPSW.PairExchange

open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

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

end BPSW.PairExchange
end

/- Adapted from BPSW.ArcExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcExchange

open Filter BPSW.TagChoice

open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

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

end BPSW.ArcExchange
end

/- Adapted from BPSW.ArcInstance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcInstance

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

end BPSW.ArcInstance
end

/- Adapted from BPSW.ArcTransfer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTransfer

open Filter BPSW.TagChoice

open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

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

end BPSW.ArcTransfer
end

/- Adapted from BPSW.SignalTransfer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalTransfer

open Filter BPSW.TagChoice

open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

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

end BPSW.SignalTransfer
end

/- Adapted from BPSW.GramTransfer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramTransfer

open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalPhase BPSW.ArcTask
open BPSW.ArcGrid BPSW.PairTags BPSW.SignalBound BPSW.ArcNodes
open BPSW.TagChoice BPSW.StairGrid BPSW.SlotCut BPSW.MassData BPSW.MassBox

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

end BPSW.GramTransfer
end

/- Adapted from BPSW.SignedSlot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignedSlot

open BPSW.ArcTask BPSW.SignalPhase BPSW.ArcGrid BPSW.GramTransfer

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

end BPSW.SignedSlot
end

/- Adapted from BPSW.CleanBatch in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffPool BPSW.PrimeStage
open BPSW.PrimeInput BPSW.PaidFamily BPSW.MasterCrt BPSW.CleanSupply

namespace BPSW.CleanBatch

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

end BPSW.CleanBatch
end

/- Adapted from BPSW.SieveRadix in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SieveDyadic

namespace BPSW.SieveRadix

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

end BPSW.SieveRadix
end

/- Adapted from BPSW.SieveSmallPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SieveSmallPrice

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

end BPSW.SieveSmallPrice
end

/- Adapted from BPSW.SieveVaughan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace BPSW.SieveVaughan

abbrev AF := ArithmeticFunction ℝ

noncomputable def lo (U : ℕ) (f : AF) : AF :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def shortMu (U : ℕ) : AF := lo U μ

noncomputable def shortMix (U : ℕ) : AF := lo U Λ * shortMu U

noncomputable def longMu (U : ℕ) : AF := ((μ : AF) - shortMu U) * ζ

noncomputable def longLambda (U : ℕ) : AF := Λ - lo U Λ

theorem identity (U : ℕ) :
    Λ = shortMu U * log + lo U Λ - shortMix U * ζ + longMu U * longLambda U := by
  unfold shortMix longMu longLambda
  rw [sub_mul, coe_moebius_mul_coe_zeta, ← vonMangoldt_mul_zeta]
  ring

variable {U n : ℕ}

theorem shortMu_zero (h : U < n) : shortMu U n = 0 := if_neg (not_le.mpr h)

theorem shortMix_zero (h : U^2 < n) : shortMix U n = 0 := by
  rw [shortMix, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases ha : x.1 ≤ U
  · have hb : U < x.2 := by
      by_contra! hle
      apply h.not_ge
      rw [← he, pow_two]
      exact Nat.mul_le_mul ha hle
    rw [shortMu_zero hb, mul_zero]
  · have hl : lo U Λ x.1 = 0 := if_neg ha
    rw [hl, zero_mul]

theorem longMu_zero (h : n ≤ U) : longMu U n = 0 := by
  rw [longMu, coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hiu := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
    (Nat.mem_divisors.mp hi).1).trans h
  change (μ : AF) i - (if i ≤ U then (μ : AF) i else 0) = 0
  rw [if_pos hiu, sub_self]

theorem longLambda_zero (h : n ≤ U) : longLambda U n = 0 := by
  change Λ n - (if n ≤ U then Λ n else 0) = 0
  rw [if_pos h,sub_self]

private theorem mu_bound (n : ℕ) : |(μ : AF) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem shortMu_bound (U n : ℕ) : |shortMu U n| ≤ 1 := by
  change |if n ≤ U then (μ : AF) n else 0| ≤ 1
  split
  · exact mu_bound _
  · simp

theorem shortMix_bound (U n : ℕ) : |shortMix U n| ≤ Real.log n := by
  rw [shortMix, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun i j => lo U Λ i * shortMu U j,
    ← vonMangoldt_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (shortMu_bound _ _)).trans ?_
  change |if i ≤ U then Λ i else 0| ≤ Λ i
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

theorem longMu_bound (U n : ℕ) : |longMu U n| ≤ n.divisors.card := by
  rw [longMu, coe_mul_zeta_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) : |((μ : AF) - shortMu U) i| ≤ 1 := by
    change |(μ : AF) i - (if i ≤ U then (μ : AF) i else 0)| ≤ 1
    split
    · simp
    · rw [sub_zero]; exact mu_bound _
  simpa using Finset.sum_le_sum (s := n.divisors) (fun i _ => h i)

theorem longLambda_bound (U n : ℕ) : |longLambda U n| ≤ Real.log n := by
  refine le_trans ?_ vonMangoldt_le_log
  change |Λ n - (if n ≤ U then Λ n else 0)| ≤ Λ n
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

end BPSW.SieveVaughan
end

/- Adapted from BPSW.SieveConvolution in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive

namespace BPSW.SieveConvolution

variable {a b Y U : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def coeff (x : AF) (n : ℕ) : ℂ := ↑(x n)

set_option maxHeartbeats 600000 in
noncomputable def raw (x : AF) (a b : ℕ) (i : Packet) :=
  ∑ n ∈ Finset.Ioc a b, weight (coeff x) i n

set_option maxHeartbeats 600000 in
theorem expand (x y : AF) (i : Packet) (hb : b ≤ Y) (a : ℕ) :
    raw (x*y) a b i = window (coeff x) (coeff y) 0 Y a b i := by
  let I := Finset.Ioc 0 Y
  let T := Finset.Ioc a b
  let f (z : ℕ × ℕ) := weight (coeff x) i z.1 * weight (coeff y) i z.2
  have he (k : ℕ) (hk : k ∈ T) : k.divisorsAntidiagonal =
      (I ×ˢ I).filter fun z => z.1 * z.2 = k := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
    have hp : 0 < k := by omega
    ext z
    rw [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hz,_⟩
      have h1 : z.1 ∣ k := ⟨z.2,hz.symm⟩
      have h2 : z.2 ∣ k := ⟨z.1,by rw [mul_comm,hz]⟩
      have hm (n : ℕ) (hn : n ∣ k) : n ∈ I := Finset.mem_Ioc.mpr
        ⟨Nat.pos_of_dvd_of_pos hn hp,(Nat.le_of_dvd hp hn).trans (hu.trans hb)⟩
      exact ⟨⟨hm _ h1,hm _ h2⟩,hz⟩
    · exact fun hz => ⟨hz.2,hp.ne'⟩
  have hw (k : ℕ) (hk : k ∈ T) :
      weight (coeff (x*y)) i k = ∑ z ∈ I ×ˢ I, if z.1*z.2 = k then f z else 0 := by
    rw [← Finset.sum_filter, ← he k hk]
    unfold weight coeff
    rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [← h]
    simp only [f,weight,coeff,Nat.cast_mul,mul_inv_rev,Complex.ofReal_mul,map_mul]
    ring
  unfold raw
  rw [Finset.sum_congr (s₂ := T) rfl hw, Finset.sum_comm, Finset.sum_product]
  unfold window
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp [T,f]

set_option maxHeartbeats 600000 in
theorem long (i : Packet) (hb : b ≤ Y) (a U : ℕ) :
    raw (longMu U * longLambda U) a b i =
      window (coeff (longMu U)) (coeff (longLambda U)) U Y a b i := by
  rw [expand _ _ i hb]
  unfold window
  have hs : Finset.Ioc U Y ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1,
      (Finset.mem_Ioc.mp hm).2⟩
  symm
  refine (Finset.sum_congr rfl (fun m _ => Finset.sum_subset hs ?_)).trans
    (Finset.sum_subset hs ?_)
  · intro m hm hn
    have hu : m ≤ U := le_of_not_gt fun h => hn
      (Finset.mem_Ioc.mpr ⟨h,(Finset.mem_Ioc.mp hm).2⟩)
    simp [weight, coeff, longLambda_zero hu]
  · intro n hn hnot
    have hu : n ≤ U := le_of_not_gt fun h => hnot
      (Finset.mem_Ioc.mpr ⟨h,(Finset.mem_Ioc.mp hn).2⟩)
    simp [weight, coeff, longMu_zero hu]

end BPSW.SieveConvolution
end

/- Adapted from BPSW.SieveTypeOne in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution BPSW.SieveBands

namespace BPSW.SieveTypeOne

variable {a b Y Y₀ F D m U : ℕ} {i : Packet} {except : Packet → Prop} {x y : AF} {L M : ℝ}

set_option maxHeartbeats 600000 in
private theorem inner (hi : i ∈ packets D F except) (hm : 0 < m)
    (hy : ∀ n : ℕ, 0 < n → n ≤ Y → 0 ≤ y n ∧ y n ≤ L)
    (hl : ∀ u v : ℕ, 0 < u → u ≤ v → v ≤ Y → y u ≤ y v)
    (hL : 0 ≤ L) (hp : 0 < Y₀) (ha : Y₀ ≤ a) (hb : b ≤ Y) :
    ‖∑ n ∈ Finset.Ioc (a/m) (b/m), weight (coeff y) i n‖ ≤
      L * ((m:ℝ) / Y₀ * (2*F)) := by
  let f (n : ℕ) := (↑((n:ℝ)⁻¹) : ℂ) * i.2 (n : ZMod i.1)
  have he (n : ℕ) : weight (coeff y) i n = (y n : ℂ) * f n := by
    unfold f weight coeff
    ring
  simp_rw [he]
  refine SieveInterval.single f (fun n => y n) (by positivity) hL ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp hn
    exact hy n (Nat.zero_le _ |>.trans_lt hl') (hu.trans ((Nat.div_le_self _ _).trans hb))
  · intro u v z hu huv _ hz
    exact (min_le_left _ _).trans (hl u v (Nat.zero_le _ |>.trans_lt hu) huv (by
      have hh := Nat.div_le_self b m
      omega))
  · intro u v hu _ _
    refine SieveInterval.reciprocal (fun n => i.2 (n : ZMod i.1))
      (SievePairs.single hi) (by positivity) (by positivity) ?_
    intro n hn
    have hh := hu.trans_lt (Finset.mem_Ioc.mp hn).1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (Nat.zero_le _).trans_lt hh)
    have hmn := ha.trans ((Nat.div_lt_iff_lt_mul hm).mp hh).le
    rw [← one_div,div_le_div_iff₀ hn0 (by positivity : 0 < (Y₀:ℝ)),one_mul,mul_comm]
    exact_mod_cast hmn

set_option maxHeartbeats 600000 in
private theorem row (i : Packet) (hm : 0 < m) (hb : b ≤ Y) (a : ℕ) (x y : AF) :
    (∑ n ∈ Finset.Ioc 0 Y, if m*n ∈ Finset.Ioc a b then
      weight (coeff x) i m * weight (coeff y) i n else 0) =
    weight (coeff x) i m * ∑ n ∈ Finset.Ioc (a/m) (b/m), weight (coeff y) i n := by
  have he : (Finset.Ioc 0 Y).filter (fun n => m*n ∈ Finset.Ioc a b) =
      Finset.Ioc (a/m) (b/m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc,Nat.div_lt_iff_lt_mul hm,
      Nat.le_div_iff_mul_le hm, Nat.mul_comm n m]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · by_contra! h0
      have := h.1
      rw [show n = 0 by omega, mul_zero] at this
      omega
    · exact (Nat.le_mul_of_pos_left n hm).trans (h.2.trans hb)
  rw [← Finset.sum_filter, he, Finset.mul_sum]

set_option maxHeartbeats 600000 in
theorem single (hi : i ∈ packets D F except) (hx : ∀ n : ℕ, 0 < n → n ≤ U → |x n| ≤ M)
    (hz : ∀ n : ℕ, U < n → x n = 0)
    (hy : ∀ n : ℕ, 0 < n → n ≤ Y → 0 ≤ y n ∧ y n ≤ L)
    (hl : ∀ u v : ℕ, 0 < u → u ≤ v → v ≤ Y → y u ≤ y v)
    (hL : 0 ≤ L) (hp : 0 < Y₀) (ha : Y₀ ≤ a) (hb : b ≤ Y) (hu : U ≤ Y) :
    ‖raw (x*y) a b i‖ ≤ (U:ℝ) * (M * L * (2*F) / Y₀) := by
  rw [expand x y i hb]
  unfold window
  have hs : Finset.Ioc 0 U ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2.trans hu⟩
  rw [← Finset.sum_subset hs (by
    intro m hm hn
    have hh : U < m := lt_of_not_ge fun h =>
      hn (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,h⟩)
    simp [weight,coeff,hz m hh])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Ioc 0 U, M * L * (2*F) / Y₀ := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hlm,hum⟩ := Finset.mem_Ioc.mp hm
      rw [row i hlm hb, norm_mul]
      have hxm : ‖weight (coeff x) i m‖ ≤ (m:ℝ)⁻¹ * M := by
        unfold weight coeff
        rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (by positivity) (i.2.norm_le_one _)).trans
          (mul_le_mul_of_nonneg_left (hx m hlm hum) (by positivity))
      have hmp : 0 ≤ M := (abs_nonneg _).trans (hx m hlm hum)
      refine (mul_le_mul hxm (inner hi hlm hy hl hL hp ha hb)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      have hm0 : (m:ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by simp [Nat.card_Ioc]

end BPSW.SieveTypeOne
end

/- Adapted from BPSW.SieveTypeTwo in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution BPSW.SieveBands

namespace BPSW.SieveTypeTwo

variable {a b k Y U : ℕ}

set_option maxHeartbeats 600000 in
private theorem first_energy (U Y : ℕ) :
    energy U Y (coeff (longMu U)) ≤ (1 + Real.log Y)^4 := by
  have hs : Finset.Ioc U Y ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1,
      (Finset.mem_Ioc.mp hm).2⟩
  refine le_trans ?_ (SieveDivisor.bound Y)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [coeff,Complex.norm_real,Real.norm_eq_abs]
  exact longMu_bound _ _

set_option maxHeartbeats 600000 in
theorem upper {n : ℕ} (hn : 0 < n) (hy : n ≤ Y) : Real.log n ≤ 1 + Real.log Y :=
  (Real.log_le_log (by positivity) (Nat.cast_le.mpr hy)).trans
    (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 600000 in
private theorem second_energy (U Y : ℕ) :
    energy U Y (coeff (longLambda U)) ≤ (1 + Real.log Y)^3 := by
  let L := 1 + Real.log Y
  calc
    _ ≤ ∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹ * L^2 := by
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [coeff,Complex.norm_real,Real.norm_eq_abs]
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
      exact (longLambda_bound _ _).trans (upper (by omega) hu)
    _ = (∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹) * L^2 := (Finset.sum_mul ..).symm
    _ ≤ L*L^2 := mul_le_mul_of_nonneg_right (SieveBilinear.harmonic U Y) (sq_nonneg _)
    _ = _ := by unfold L; ring

set_option maxHeartbeats 600000 in
noncomputable def cost (k U Y F : ℕ) :=
  ((k:ℝ)+1) * (H U Y F * ((1+Real.log Y)^4 + (1+Real.log Y)^3))

set_option maxHeartbeats 600000 in
theorem bound (hU : 0 < U) (hY : 0 < Y) (hk : Y ≤ 2^k)
    (D F : ℕ) (except : Packet → Prop) (hab : a ≤ b) (hb : b ≤ Y) :
    (∑ i ∈ packets D F except, ‖raw (longMu U * longLambda U) a b i‖) ≤ cost k U Y F := by
  simp_rw [SieveConvolution.long _ hb]
  refine (SieveBilinear.bound hU hY hk D F except _ _ hab).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (first_energy U Y) (second_energy U Y)) (pos U F hY).le) (by positivity)

end BPSW.SieveTypeTwo
end

/- Adapted from BPSW.SieveMangoldt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.zeta
open ArithmeticFunction BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution
open BPSW.SieveBands (packets)

namespace BPSW.SieveMangoldt

variable {a b k U Y₀ Y F D : ℕ} {except : Packet → Prop} {i : Packet}

set_option maxHeartbeats 600000 in
private theorem split_raw (i : Packet) (hu : U ≤ a) (b : ℕ) :
    raw Λ a b i = raw (shortMu U * log) a b i - raw (shortMix U * ζ) a b i +
      raw (longMu U * longLambda U) a b i := by
  unfold raw
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : lo U Λ n = 0 := if_neg (not_le.mpr (hu.trans_lt (Finset.mem_Ioc.mp hn).1))
  unfold weight coeff
  rw [identity U, ArithmeticFunction.add_apply, show ∀ x y : AF, (x-y) n = x n - y n from fun _ _ => rfl, ArithmeticFunction.add_apply, h, add_zero]
  push_cast
  ring

set_option maxHeartbeats 600000 in
noncomputable def fee (U Y₀ Y F : ℕ) : ℝ :=
  (U:ℝ) * (1 * (1+Real.log Y) * (2*F) / Y₀) +
    ((U^2 : ℕ) : ℝ) * ((1+Real.log Y) * 1 * (2*F) / Y₀)

set_option maxHeartbeats 600000 in
private theorem row (hi : i ∈ packets D F except) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (h0 : Y₀ ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    ‖raw Λ a b i‖ ≤ fee U Y₀ Y F + ‖raw (longMu U * longLambda U) a b i‖ := by
  have h1 : U ≤ U^2 := le_self_pow₀ hU (by decide)
  have hp := hU.trans_le (h1.trans hu)
  have hy := h0.trans (hab.trans hb)
  have hY := hp.trans_le hy
  have hz (n : ℕ) (hn : 0 < n) : (ζ : AF) n = 1 := by
    rw [natCoe_apply,zeta_apply_ne hn.ne', Nat.cast_one]
  rw [split_raw i (h1.trans (hu.trans h0))]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
  unfold fee
  refine add_le_add (SieveTypeOne.single hi (fun n _ _ => shortMu_bound U n)
    (fun _ hn => shortMu_zero hn) ?_ ?_ ?_ hp h0 hb (h1.trans (hu.trans hy)))
    (SieveTypeOne.single hi ?_ (fun _ hn => shortMix_zero hn) ?_ ?_ zero_le_one
      hp h0 hb (hu.trans hy))
  · intro n hn hny
    exact ⟨Real.log_nonneg (by exact_mod_cast hn),SieveTypeTwo.upper hn hny⟩
  · intro u v h hv _
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hv)
  · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hY))
  · intro n hn hnu
    exact (shortMix_bound U n).trans (SieveTypeTwo.upper hn (hnu.trans (hu.trans hy)))
  · intro n hn _
    rw [hz n hn]
    exact ⟨zero_le_one,le_rfl⟩
  · intro u v h hv _
    rw [hz u h,hz v (h.trans_le hv)]

set_option maxHeartbeats 600000 in
noncomputable def cost (k U Y₀ Y F : ℕ) :=
  (F:ℝ)^2 * fee U Y₀ Y F + SieveTypeTwo.cost k U Y F

set_option maxHeartbeats 600000 in
theorem bound (D F : ℕ) (except : Packet → Prop) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (h0 : Y₀ ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (hk : Y ≤ 2^k) :
    (∑ i ∈ packets D F except, ‖raw Λ a b i‖) ≤ cost k U Y₀ Y F := by
  have hY := (show 0 < U^2 by positivity).trans_le (hu.trans (h0.trans (hab.trans hb)))
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hY)
  refine (Finset.sum_le_sum (fun i hi => row hi hU hu h0 hab hb)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast SieveSmall.count F D except)
    (by unfold fee; positivity)) (SieveTypeTwo.bound hU hY hk D F except hab hb)

end BPSW.SieveMangoldt
end

/- Adapted from BPSW.SieveMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction BPSW.SieveBilinear BPSW.SievePrimitive BPSW.SieveConvolution
open BPSW.SieveBands (packets value)

namespace BPSW.SieveMean

variable {k U Y₀ Y F D : ℕ} {except : Packet → Prop} {g : ℕ → ℝ}

set_option maxHeartbeats 600000 in
noncomputable def tags (Y₀ Y : ℕ) := (Finset.Ioc Y₀ Y).filter Nat.Prime

set_option maxHeartbeats 600000 in
noncomputable def w (g : ℕ → ℝ) (n : ℕ) := g n * Real.log n / n

set_option maxHeartbeats 600000 in
noncomputable def weighted (Y₀ Y : ℕ) (g : ℕ → ℝ) (i : Packet) :=
  ∑ n ∈ Finset.Ioc Y₀ Y, (g n : ℂ) * weight (coeff Λ) i n

set_option maxHeartbeats 600000 in
noncomputable def error (k Y₀ Y : ℕ) : ℝ :=
  (Nat.sqrt Y : ℝ) * k * ((Y₀:ℝ)⁻¹ * (1 + Real.log Y))

set_option maxHeartbeats 600000 in
theorem remove (i : Packet) (h0 : 0 < Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hg : ∀ n ∈ Finset.Ioc Y₀ Y, 0 ≤ g n ∧ g n ≤ 1) :
    ‖weighted Y₀ Y g i - SievePrimitive.sum (tags Y₀ Y) (w g) i‖ ≤ error k Y₀ Y := by
  let T := Finset.Ioc Y₀ Y
  let C := T.filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let f (n : ℕ) := (g n : ℂ) * weight (coeff Λ) i n
  have he : weighted Y₀ Y g i - SievePrimitive.sum (tags Y₀ Y) (w g) i =
      ∑ n ∈ C, f n := by
    unfold weighted SievePrimitive.sum tags C T
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Nat.Prime n
    · simp [hn, weight, coeff, w, vonMangoldt_apply_prime hn]
      ring
    · by_cases h : IsPrimePow n
      · simp [hn,h,f]
      · simp [hn,h,weight,coeff,vonMangoldt_eq_zero_iff.mpr h]
  rw [he]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast h0.trans_le hY)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ C, (Y₀:ℝ)⁻¹ * (1+Real.log Y) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have ht := (Finset.mem_filter.mp hn).1
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp ht
      obtain ⟨hg0,hg1⟩ := hg n ht
      unfold f weight coeff
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hg0]
      refine (mul_le_of_le_one_left (norm_nonneg _) hg1).trans ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (i.2.norm_le_one _)).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
      refine mul_le_mul ?_ (vonMangoldt_le_log.trans (SieveTypeTwo.upper (h0.trans hl) hu))
        vonMangoldt_nonneg (by positivity)
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hl.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      unfold error
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast SievePowers.count (a := Y₀) le_rfl hk

set_option maxHeartbeats 600000 in
noncomputable def cost (k U Y₀ Y F : ℕ) :=
  SieveMangoldt.cost k U Y₀ Y F + (F:ℝ)^2 * error k Y₀ Y

set_option maxHeartbeats 600000 in
theorem bound (D F : ℕ) (except : Packet → Prop) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hg : ∀ n ∈ Finset.Ioc Y₀ Y, 0 ≤ g n ∧ g n ≤ 1) (hp : SieveInterval.Peak Y₀ Y g) :
    (∑ i ∈ packets D F except, value (tags Y₀ Y) (w g) i) ≤ cost k U Y₀ Y F := by
  have h0 := (show 0 < U^2 by positivity).trans_le hu
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast h0.trans_le hY)
  have he (i : Packet) : value (tags Y₀ Y) (w g) i ≤
      ‖weighted Y₀ Y g i‖ + error k Y₀ Y := by
    have hh := remove i h0 hY hk hg
    unfold value
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl hh)
  refine (Finset.sum_le_sum (s := packets D F except) (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold cost
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast SieveSmall.count F D except) (by unfold error; positivity))
  have hc : 0 ≤ SieveMangoldt.cost k U Y₀ Y F := by
    unfold SieveMangoldt.cost SieveMangoldt.fee SieveTypeTwo.cost H
    positivity
  simpa only [one_mul,weighted] using
    SieveInterval.mean (packets D F except) (weight (coeff Λ)) g hc zero_le_one hg hp
      (fun a b ha hab hb => SieveMangoldt.bound D F except hU hu ha hab.le hb hk)

end BPSW.SieveMean
end

/- Adapted from BPSW.SieveMeanPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SieveMean

namespace BPSW.SieveMeanPrice

variable {b k Y₀ Y U F : ℕ} {A : ℝ}

set_option maxHeartbeats 650000 in
theorem root_le (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀) :
    Nat.sqrt Y * b^300 ≤ Y₀ := by
  have hh : b^(1+300*2) ≤ Y₀ :=
    (Nat.pow_le_pow_right hb (by decide : 1+300*2 ≤ 10000)).trans h0
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ b*Y₀ * b^(300*2) := Nat.mul_le_mul_right _ ((Nat.sqrt_le' Y).trans hY)
    _ = Y₀ * b^(1+300*2) := by rw [pow_add,pow_one]; ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hh

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem prime_error (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀)
    (hk : (k:ℝ)+1 ≤ A) (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A)
    (ha : A^2 ≤ b) :
    error k Y₀ Y ≤ 1/(b:ℝ)^201 := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have hh : (Nat.sqrt Y:ℝ)* (b:ℝ)^300 ≤ Y₀ := by exact_mod_cast root_le hb h0 hY
  have he : (k:ℝ)*(1+Real.log Y) ≤ b := (mul_le_mul (by linarith : (k:ℝ) ≤ A)
    hu (by linarith) (by linarith)).trans (by rwa [← sq])
  have hi : (1:ℝ) ≤ b := by exact_mod_cast hb
  unfold error
  calc
    _ = ((Nat.sqrt Y:ℝ) * ((k:ℝ)*(1+Real.log Y))) / Y₀ := by ring
    _ ≤ ((Nat.sqrt Y:ℝ) * b) / Y₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi
        (by decide : 201+1 ≤ 300)) (by positivity)).trans hh

set_option maxHeartbeats 650000 in
theorem short (hU : 0 < U) (hy : 0 < Y₀) (h : F^3*U^2 ≤ Y₀)
    (hl : 1 ≤ 1+Real.log Y) :
    (F:ℝ)^2 * SieveMangoldt.fee U Y₀ Y F ≤ 4*(1+Real.log Y) := by
  have hh : (F:ℝ)^3*(U:ℝ)^2 ≤ Y₀ := by exact_mod_cast h
  have hi : (U:ℝ) ≤ (U:ℝ)^2 :=
    le_self_pow₀ (by exact_mod_cast hU) (by decide)
  have he := (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (F:ℝ)^3)).trans hh
  have hp : 0 ≤ 1+Real.log Y := by linarith
  unfold SieveMangoldt.fee
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right he hp,mul_le_mul_of_nonneg_right hh hp]

set_option maxHeartbeats 650000 in
theorem long (hU : 0 < U) (h : F^4 ≤ U) (hk : (k:ℝ)+1 ≤ A)
    (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A) :
    SieveTypeTwo.cost k U Y F ≤ 6*A^6 := by
  have hh : (F:ℝ)^4 ≤ U := by exact_mod_cast h
  have hp : 0 ≤ 1+Real.log Y := by linarith
  have ha : 1 ≤ A := hl.trans hu
  have he : SieveBilinear.H U Y F ≤ 3*A := by
    have hu' : (F:ℝ)^2 * ((U:ℝ)⁻¹ * (2*(F:ℝ)^2)) ≤ 2 := by
      field_simp
      linarith
    unfold SieveBilinear.H
    linarith
  have hi : (1+Real.log Y)^4 + (1+Real.log Y)^3 ≤ 2*A^4 := by
    linarith [pow_le_pow_left₀ hp hu 4, pow_le_pow_right₀ hl (by decide : 3 ≤ 4)]
  unfold SieveTypeTwo.cost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul he hi (by positivity)
    (by linarith)) (by positivity : 0 ≤ (k:ℝ)+1)) ?_
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq
    (by ring)

set_option maxHeartbeats 650000 in
theorem bound (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀)
    (hk : (k:ℝ)+1 ≤ A) (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A)
    (ha : A^2 ≤ b) :
    SieveMean.cost k (b^1000) Y₀ Y (b^100) ≤ 11*A^6 := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht : 1 ≤ A := hl.trans hu
  have hU : 0 < b^1000 := by positivity
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have h1 : (b^100)^3*(b^1000)^2 ≤ Y₀ := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right hb (by decide : 100*3+1000*2 ≤ 10000)).trans h0
  have h2 : (b^100)^4 ≤ b^1000 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hb (by decide)
  have he : ((b^100:ℕ):ℝ)^2 * error k Y₀ Y ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (prime_error hb h0 hY hk hl hu ha) (by positivity)).trans ?_
    rw [Nat.cast_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ hp (by decide)
  unfold SieveMean.cost SieveMangoldt.cost
  linarith [short hU hy h1 hl,long hU h2 hk hl hu,one_le_pow₀ ht (n := 6),
    le_self_pow₀ ht (by decide : (6:ℕ) ≠ 0)]

end BPSW.SieveMeanPrice
end

/- Adapted from BPSW.SieveBandCap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SieveBandCap

set_option maxHeartbeats 600000 in
theorem bound {b D Z x Y j : ℕ} {L : ℝ} (hb : 3 ≤ b) (hy : 0 < Y) (hl : 0 ≤ L)
    (hu : L ≤ b) (hx : x ≤ b*Y) (hd : D ≤ b) (hz : Z ≤ b) (hj : 1 ≤ j)
    (hf : j.factorial ≤ b) :
    SieveWindow.cap D Z Y x j ((b^100)^j) L (1/(b:ℝ)^2) ≤ 1/(b:ℝ) := by
  let B : ℝ := b
  let w := L^2 / (Y : ℝ)
  let e := 1 / B^2
  let r := ((D : ℝ) / (((b^100)^j : ℕ) : ℝ)) ^ (1/8 : ℝ)
  have hB3 : 3 ≤ B := by change (3 : ℝ) ≤ (b : ℝ); exact_mod_cast hb
  have hB : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hY : (0 : ℝ) < Y := Nat.cast_pos.mpr hy
  have hW : 0 ≤ w := div_nonneg (sq_nonneg _) hY.le
  have hR : 0 ≤ r := by dsimp only [r]; positivity
  have hX : (x : ℝ) / Y ≤ B := (div_le_iff₀ hY).mpr (by
    change (x : ℝ) ≤ (b : ℝ) * (Y : ℝ)
    exact_mod_cast hx)
  have hWX : w * (x : ℝ) ≤ B^3 := by
    calc
      _ = L^2 * ((x : ℝ)/Y) := by dsimp only [w]; ring
      _ ≤ B^2 * B := mul_le_mul (pow_le_pow_left₀ hl hu _) hX (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hPower : (w*(x : ℝ)*B^4)^j ≤ B^(7*j) := by
    calc
      _ ≤ (B^3*B^4)^j := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hWX (by positivity)) j
      _ = _ := by rw [← pow_add, ← pow_mul]
  have hCoeff : 3 * (j.factorial : ℝ) * (Z : ℝ) ≤ B^3 := by
    have hhf : (j.factorial : ℝ) ≤ B := Nat.cast_le.mpr hf
    have hhz : (Z : ℝ) ≤ B := Nat.cast_le.mpr hz
    calc
      _ ≤ (B*B)*B := mul_le_mul (mul_le_mul hB3 hhf (Nat.cast_nonneg _) hB.le)
        hhz (Nat.cast_nonneg _) (mul_nonneg hB.le hB.le)
      _ = _ := by ring
  have hRatioInput : (D : ℝ) / (((b^100)^j : ℕ) : ℝ) ≤ 1/B^(96*j) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    change (D : ℝ)/B^(100*j) ≤ 1/B^(96*j)
    apply (div_le_div_iff₀ (pow_pos hB _) (pow_pos hB _)).mpr
    calc
      _ ≤ B * B^(96*j) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
      _ = B^(96*j+1) := (pow_succ' _ _).symm
      _ ≤ 1 * B^(100*j) := by
        rw [one_mul]
        exact pow_le_pow_right₀ hB1 (by omega)
  have hRatio : r ≤ 1/B^(12*j) := by
    calc
      _ ≤ (1/B^(96*j))^(1/8 : ℝ) := Real.rpow_le_rpow (by positivity) hRatioInput (by norm_num)
      _ = _ := by
        rw [Real.div_rpow (by norm_num) (pow_nonneg hB.le _) _, Real.one_rpow,
          ← Real.rpow_natCast_mul hB.le]
        have he : ((96*j : ℕ) : ℝ) * (1/8) = ((12*j : ℕ) : ℝ) := by push_cast; ring
        rw [he, Real.rpow_natCast]
  have hE : e^2 = 1/B^4 := by
    dsimp only [e]
    rw [div_pow, one_pow, ← pow_mul]
  change (w^j * (j.factorial : ℝ) * (3*(x : ℝ)^j) / (e^j)^2) * (r*(Z : ℝ)) ≤ 1/B
  calc
    _ = (w*(x : ℝ)*B^4)^j * (3*(j.factorial : ℝ)*(Z : ℝ)) * r := by
      rw [← pow_mul e, Nat.mul_comm j 2, pow_mul e, hE, div_pow (1 : ℝ) (B^4) j, one_pow,
        div_div_eq_mul_div, div_one, mul_pow (w*(x : ℝ)) (B^4), mul_pow w (x : ℝ)]
      ring
    _ ≤ B^(7*j) * B^3 * (1/B^(12*j)) := by
      exact mul_le_mul (mul_le_mul hPower hCoeff (by positivity) (by positivity))
        hRatio hR (by positivity)
    _ ≤ _ := by
      rw [← pow_add, mul_one_div]
      apply (div_le_div_iff₀ (pow_pos hB _) hB).mpr
      rw [← pow_succ, one_mul]
      exact pow_le_pow_right₀ hB1 (by omega)

end BPSW.SieveBandCap
end

/- Adapted from BPSW.SieveGeometric in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveBands

namespace BPSW.SieveGeometric

variable {b D Z x Y J n F N : ℕ} {L : ℝ}

set_option maxHeartbeats 600000 in
theorem covers (hf : 0 < F) (hn : F < n) (hu : n ≤ F^(2*J)) :
    ∃ j ∈ Finset.Ioc 0 J, F^j ≤ n ∧ n ≤ F^(2*j) := by
  induction J with
  | zero =>
    simp only [mul_zero,pow_zero] at hu
    omega
  | succ J ih =>
    by_cases h : n ≤ F^(2*J)
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      rw [Finset.mem_Ioc] at hj
      exact ⟨j,Finset.mem_Ioc.mpr ⟨hj.1,by omega⟩,h1,h2⟩
    refine ⟨J+1,Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩,?_,hu⟩
    rcases Nat.eq_zero_or_pos J with rfl|hj
    · simpa using hn.le
    exact (Nat.pow_le_pow_right hf (by omega : J+1 ≤ 2*J)).trans (by omega)

set_option maxHeartbeats 600000 in
def bands (hF : 0 < F) (hx : F^6 ≤ x) (hN : N ≤ F^(2*J)) : Cover x F N where
  J := Finset.Ioc 0 J
  R j := F^j
  Q j := F^(2*j)
  pos _ _ := by positivity
  size j _ := by
    rw [← pow_mul,show 2*j*3 = 6*j by omega,pow_mul]
    exact Nat.pow_le_pow_left hx _
  covers _ h h' := covers hF h (h'.trans hN)

set_option maxHeartbeats 600000 in
theorem bound (hb : 3 ≤ b) (hy : 0 < Y) (hl : 0 ≤ L) (hu : L ≤ b)
    (hx : x ≤ b*Y) (hd : D ≤ b) (hz : Z ≤ b) (hf : J.factorial ≤ b)
    (hF : (b^100)^6 ≤ x) (hN : N ≤ (b^100)^(2*J)) :
    ∃ c : Cover x (b^100) N,
      high c D Z Y L (1/(b:ℝ)^2) ≤ (J:ℝ)/b := by
  have hp : 0 < b := by omega
  refine ⟨bands (by positivity) hF hN,?_⟩
  change (∑ j ∈ Finset.Ioc 0 J,
    SieveWindow.cap D Z Y x j ((b^100)^j) L (1/(b:ℝ)^2)) ≤ _
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc 0 J, 1/(b:ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨h0,h1⟩ := Finset.mem_Ioc.mp hj
      exact SieveBandCap.bound hb hy hl hu hx hd hz h0 ((Nat.factorial_le h1).trans hf)
    _ = _ := by rw [Finset.sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]; ring

end BPSW.SieveGeometric
end

/- Adapted from BPSW.SieveBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SieveMean BPSW.SieveBands

namespace BPSW.SieveBudget

variable {W T D Z k b Y₀ Y N J : ℕ} {a r A δ : ℝ}

set_option maxHeartbeats 650000 in
structure Shape (b Y₀ Y k W J : ℕ) (A r a : ℝ) : Prop where
  start : b^10000 ≤ Y₀
  order : Y₀ ≤ Y
  width : Y ≤ b*Y₀
  top : W^4 ≤ b
  first : 3 ≤ b
  last : J.factorial ≤ b
  bands : 200*J ≤ b
  bits : (k:ℝ)+1 ≤ A
  height : 1+Real.log Y ≤ A
  square : A^2 ≤ b
  pos : 0 ≤ a
  size : a ≤ r
  product : a*(11*A^6) ≤ r
  enough : 600 ≤ r
  decay : r^32 ≤ W

set_option maxHeartbeats 650000 in
theorem bound (s : Shape b Y₀ Y k W J A r a) (ht : W ≤ T) (hu : T ≤ W^4) (hd : D^2 ≤ T)
    (hz : Z ≤ b) (hN : N ≤ (b^100)^(2*J)) (hδ : δ ≤ 1/(W:ℝ)^15) :
    ∃ c : Cover Y (b^100) N,
      SieveSmall.cap D T (δ + error k Y₀ Y) (cost k (b^1000) Y₀ Y (b^100)) a +
        high c D Z Y₀ (1+Real.log Y) (1/(b:ℝ)^2) ≤ 1/100 := by
  have hb := s.first
  have hb' : 1 ≤ b := by omega
  have h0 := s.start
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have hl : 1 ≤ 1+Real.log Y := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast hy.trans_le s.order))
  have ha := hl.trans s.height
  have hd' := ((show D ≤ D^2 by nlinarith).trans hd).trans (hu.trans s.top)
  have he : 1+Real.log Y ≤ b := s.height.trans ((le_self_pow₀ ha
    (by decide : (2:ℕ) ≠ 0)).trans s.square)
  have hF : (b^100)^6 ≤ Y := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hb' (by decide : 100*6 ≤ 10000)).trans (h0.trans s.order)
  obtain ⟨c,hc⟩ := SieveGeometric.bound hb hy (by linarith : 0 ≤ 1+Real.log Y) he
    s.width hd' hz s.last hF hN
  have hJ : (J:ℝ)/b ≤ 1/200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast s.bands
  have hr : 600 ≤ r := s.enough
  have hr' : 1 ≤ r := by linarith
  have hw : (1:ℝ) ≤ W := (one_le_pow₀ hr').trans s.decay
  have hh : (W:ℝ)^15 ≤ (b:ℝ)^201 := by
    have hh : W ≤ b := (show W ≤ W^4 by
      exact le_self_pow₀ (by exact_mod_cast hw) (by decide)).trans s.top
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hb') (by decide))
  have herr := (SieveMeanPrice.prime_error hb' h0 s.width s.bits hl s.height s.square).trans
    (one_div_le_one_div_of_le (by positivity) hh)
  have hsum : δ + error k Y₀ Y ≤ 2/(W:ℝ)^15 :=
    (add_le_add hδ herr).trans_eq (by ring)
  have hm := (mul_le_mul_of_nonneg_left (SieveMeanPrice.bound hb' h0 s.width
    s.bits hl s.height s.square) s.pos).trans s.product
  have hs := SieveSmallPrice.bound hr' s.decay ht hu hd s.pos s.size hsum hm
  have hs' : 3/r ≤ 1/200 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨c,(add_le_add (hs.trans hs') (hc.trans hJ)).trans (by norm_num)⟩

end BPSW.SieveBudget
end

/- Adapted from BPSW.SievePolynomial in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMain

namespace BPSW.SievePolynomial

variable {v z K : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def tol (v : ℕ) := 1/(v:ℝ)^80

set_option maxHeartbeats 650000 in
theorem height (hv : 20000 ≤ v) :
    (bits v:ℝ)+1 ≤ (v:ℝ)^10 ∧ 1+Real.log (hi v) ≤ (v:ℝ)^10 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have h : (bits v:ℝ)+1 ≤ (v:ℝ)^10 := by
    unfold bits
    push_cast
    linarith [pow_le_pow_right₀ hl (by decide : 7 ≤ 8),
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^8),
      pow_le_pow_right₀ hl (by decide : 9 ≤ 10), one_le_pow₀ hl (n := 8)]
  refine ⟨h,?_⟩
  unfold hi
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left log_bounds.2 (Nat.cast_nonneg (α := ℝ) (bits v))]

set_option maxHeartbeats 650000 in
theorem volume (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) :
    factor z ≤ (v:ℝ)^17 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have hp := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  have he := Real.log_le_log (by positivity : (0:ℝ) < z) (Nat.cast_le.mpr hu)
  unfold lo at he
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_pow] at he
  have hi : 2*(1+48*Real.log z) ≤ 98*(v:ℝ)^8 := by
    linarith [mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^8),
      one_le_pow₀ hl (n := 8)]
  unfold factor
  linarith [pow_le_pow_left₀ (by positivity) hi 2,
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^16),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 16]

set_option maxHeartbeats 650000 in
theorem price (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) (hk : K ≤ v^9) :
    (factor z + K) / tol v ≤ (v:ℝ)^98 := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have he : (K:ℝ) ≤ (v:ℝ)^9 := by exact_mod_cast hk
  have hi : factor z + K ≤ (v:ℝ)^18 := by
    linarith [volume hv hz hu,pow_le_pow_right₀ hl (by decide : 9 ≤ 17),
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (v:ℝ)^17),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 17]
  rw [tol,one_div,div_inv_eq_mul,show 98 = 18+80 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

set_option maxHeartbeats 650000 in
theorem shape (J : ℕ) : ∀ᶠ v : ℕ in atTop, ∀ {z K : ℕ}, 1 < z → z ≤ lo v → K ≤ v^9 →
    SieveBudget.Shape (radix v) (lo v) (hi v) (bits v) (cut v) J
      ((v:ℝ)^10) ((v:ℝ)^170) ((factor z + K) / tol v) := by
  filter_upwards [eventually_ge_atTop 20000,eventually_ge_atTop J.factorial,
    eventually_ge_atTop (200*J),dominates 1 5440] with v hv hj hJ h
  intro z K hz hu hk
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  obtain ⟨ht,h0,hy,_,hm,h8⟩ := SieveRadix.shape hv
  have hc : (v:ℝ)^5440 ≤ cut v := by simpa [cut] using h
  have hm' : cut v ≤ radix v := (le_self_pow₀ (by change 0 < cut v; unfold cut; positivity)
    (by decide : (4:ℕ) ≠ 0)).trans ht
  have hb : (v:ℝ)^5440 ≤ radix v := hc.trans (Nat.cast_le.mpr hm')
  have hvb : v ≤ radix v := by
    exact_mod_cast (le_self_pow₀ hl (by decide : (5440:ℕ) ≠ 0)).trans hb
  have hs := price hv hz hu hk
  have hf := factor_pos hz
  have h1 : (v:ℝ) ≤ (v:ℝ)^170 := le_self_pow₀ hl (by decide)
  refine ⟨h0,hm.trans ((by omega : mid v ≤ 8*mid v).trans h8),hy,ht,by omega,hj.trans hvb,
    hJ.trans hvb,(height hv).1,(height hv).2,?_,by unfold tol; positivity,
    hs.trans (pow_le_pow_right₀ hl (by decide)),?_,by linarith,?_⟩
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hl (by decide : 10*2 ≤ 5440)).trans hb
  · have hi : 11*((v:ℝ)^10)^6 ≤ (v:ℝ)^61 := by
      rw [← pow_mul,show 61 = 10*6+1 by rfl,pow_succ' (v:ℝ) (10*6)]
      exact mul_le_mul_of_nonneg_right (by linarith : 11 ≤ (v:ℝ)) (by positivity)
    refine (mul_le_mul hs hi (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hl (by decide)
  · rw [← pow_mul]
    exact hc

end BPSW.SievePolynomial
end

/- Adapted from BPSW.SieveAnalytic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveWindow

namespace BPSW.SieveAnalytic

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R : ℕ} (G : Pool ι d)
    {T : Finset ℕ} {w : ℕ → ℝ} {e t M b c l : ℝ} {except : Packet → Prop} {C : Finset (U P)}

set_option maxHeartbeats 650000 in
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (h : Data T G.S P d z w) (hc : Balanced C except)
    (hM : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (he : 0 < e) (ht : 0 < t) (hR : 0 < R) (hb : 0 ≤ b)
    (hp : Primes T) (hx : ∀ a ∈ T, a ≤ Y) (hY : 0 < Y) (hy : 0 < Y₀)
    (hl : ∀ a ∈ T, w a ≠ 0 → Y₀ < a ∧ |w a| ≤ l/(a:ℝ))
    (s : Cover Y F N)
    (hsmall : ∀ i ∈ packets (P*d^2) R except, value T w i ≤ b)
    (hmean : (∑ i ∈ packets (P*d^2) F except, value T w i) ≤ c)
    (hm : SieveSmall.cap (P*d^2) R b c ((factor z + G.K) / t) +
      high s (P*d^2) (z^441) Y₀ l e ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ T, w a) e t M) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine SieveInput.supply G A hz h hc hM hw hn (fun i _ => norm_nonneg _)
    he.le ht (fun i hi => (mem.mp hi).2.1) (fun _ hj => feasible_bad hj)
    (SieveBands.raw T w (P*d^2) F N he.le except) ?_ hg
  have ha := div_nonneg (add_nonneg (factor_pos hz).le (Nat.cast_nonneg G.K)) ht.le
  exact (add_le_add (SieveSmall.bound ha hb hR hsmall hmean)
    (SieveBands.upper s hp hx hY hy hl he (P*d^2) (z^441))).trans hm

end BPSW.SieveAnalytic
end

/- Adapted from BPSW.SievePoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveWindow

open BPSW.SieveMean

namespace BPSW.SievePoint

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R k u : ℕ} (G : Pool ι d)
    {e t b : ℝ} {except : Packet → Prop} {C : Finset (U P)} {g : ℕ → ℝ}

set_option maxHeartbeats 650000 in
noncomputable def height (Y : ℕ) := 1 + Real.log Y

set_option maxHeartbeats 650000 in
theorem data [NeZero d] [NeZero P] (hP : P = 1 ∨ P.Prime)
    (hpd : P.Coprime d) (hpq : P.Coprime (modulus G.S)) (hdq : d.Coprime (modulus G.S))
    (hsmall : SievePaid.small ∣ d) (hX : G.X ≤ Y₀) (hZ : z ≤ Y₀)
    (hp : P ≤ Y₀) (hd : d ≤ Y₀) (Y : ℕ) (g : ℕ → ℝ) :
    Data (tags Y₀ Y) G.S P d z (w g) := by
  refine ⟨G.highPrime,hP,hpd,hpq,hdq,hsmall,?_⟩
  intro a ha _
  obtain ⟨ht,hpr⟩ := Finset.mem_filter.mp ha
  have ha0 := (Finset.mem_Ioc.mp ht).1
  have hc (m : ℕ) [NeZero m] (hm : m ≤ Y₀) : a.Coprime m :=
    hpr.coprime_iff_not_dvd.mpr fun h =>
      (hm.trans_lt ha0).not_ge (Nat.le_of_dvd (NeZero.pos m) h)
  refine ⟨hpr,hZ.trans_lt ha0,hc _ hp,hc _ hd,?_⟩
  exact Nat.coprime_prod_right_iff.mpr fun p hm =>
    (Nat.coprime_primes hpr (G.highPrime _ hm)).mpr
      (ne_of_gt (((G.hs _ hm).2.trans hX).trans_lt ha0))

set_option maxHeartbeats 650000 in
theorem weight (hg : ∀ a ∈ Finset.Ioc Y₀ Y, 0 ≤ g a ∧ g a ≤ 1) {a : ℕ}
    (ha : a ∈ tags Y₀ Y) : 0 ≤ w g a ∧ w g a ≤ height Y / a := by
  obtain ⟨ht,hpr⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl,hu⟩ := hg a ht
  have hp := Real.log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast hpr.pos)
  exact ⟨by unfold w; positivity,div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hp hu).trans (SieveTypeTwo.upper hpr.pos (Finset.mem_Ioc.mp ht).2))
    (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 650000 in
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (hP : P = 1 ∨ P.Prime) (hpd : P.Coprime d) (hpq : P.Coprime (modulus G.S))
    (hdq : d.Coprime (modulus G.S)) (hpaid : SievePaid.small ∣ d)
    (hX : G.X ≤ Y₀) (hZ : z ≤ Y₀) (hp : P ≤ Y₀) (hd : d ≤ Y₀)
    (hc : Balanced C except)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (he : 0 < e) (ht : 0 < t) (hR : 0 < R) (hb : 0 ≤ b)
    (hu : 0 < u) (hu' : u^2 ≤ Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hw : ∀ a ∈ Finset.Ioc Y₀ Y, 0 ≤ g a ∧ g a ≤ 1) (hpeak : SieveInterval.Peak Y₀ Y g)
    (s : Cover Y F N)
    (hsmall : ∀ i ∈ packets (P*d^2) R except, ‖weighted Y₀ Y g i‖ ≤ b)
    (hm : SieveSmall.cap (P*d^2) R (b + error k Y₀ Y) (cost k u Y₀ Y F)
      ((factor z + G.K) / t) + high s (P*d^2) (z^441) Y₀ (height Y) e ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ tags Y₀ Y, w g a) e t (height Y / Y₀)) :
    99/100 ≤ chance G.S G.p (event G (tags Y₀ Y) z E A L n Y) := by
  have h0 := (show 0 < u^2 by positivity).trans_le hu'
  have hy := h0.trans_le hY
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hy)
  have hh : 0 < height Y := by unfold height; positivity
  refine SieveAnalytic.supply G A hz (data G hP hpd hpq hdq hpaid hX hZ hp hd Y g) hc
    (by positivity) ?_ hn he ht hR (by unfold error; positivity)
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun a ha => (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2) hy h0 ?_ s ?_
    (SieveMean.bound _ F except hu hu' hY hk hw hpeak) hm hg
  · intro a ha
    exact ⟨(weight hw ha).1,(weight hw ha).2.trans
      (div_le_div_of_nonneg_left hh.le (by positivity)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1.le))⟩
  · intro a ha _
    rw [abs_of_nonneg (weight hw ha).1]
    exact ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1,(weight hw ha).2⟩
  · intro i hi
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (hsmall i hi) (SieveMean.remove i h0 hY hk hw))

end BPSW.SievePoint
end

/- Adapted from BPSW.SieveQuota in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.MasterCrt BPSW.SievePrimitive BPSW.SieveRaw BPSW.SieveMain
open BPSW.SieveActual BPSW.SieveGeometry

namespace BPSW.SieveQuota

variable {P d z K x E L n Y j : ℕ} [NeZero d] [NeZero P] {μ e t M B : ℝ}
    {C : Finset (U P)} {except : Packet → Prop} {Q : Finset ℕ}

set_option maxHeartbeats 600000 in
noncomputable def share (d : ℕ) (B : ℝ) := (1/2:ℝ) / ((d:ℝ)^2 * B)

set_option maxHeartbeats 600000 in
structure Bounds (P d z K x n Y : ℕ) (B e t M : ℝ) : Prop where
  size : M * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ share d B * (1/16) / (4 * factor z)
  err : t ≤ (1/16) / (16 * factor z)
  ratio : (K:ℝ)/x ≤ 1 / (16 * factor z)
  cap : ((↑(z^441 : ℕ) : ℝ) + K) * (P * e) ≤ share d B * (1/16) / (8 * factor z)

set_option maxHeartbeats 600000 in
theorem lower (h : Balanced C except) (hj : 0 < j) (hb : (j:ℝ) ≤ B) :
    share d B ≤ scale C d j := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  have hh : (Nat.totient (d^2):ℝ) * j ≤ (d:ℝ)^2 * B :=
    mul_le_mul (by exact_mod_cast Nat.totient_le (d^2)) hb (by positivity) (by positivity)
  have hc : (1/2:ℝ) * Nat.totient P ≤ C.card := by
    linarith [h.density,Nat.cast_nonneg (α := ℝ) (Nat.totient P)]
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2)
    (by positivity) hh).trans ?_
  unfold scale
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

set_option maxHeartbeats 600000 in
theorem terms (hz : 1 < z) (hc : Balanced C except) (he : 0 ≤ e)
    (hm : 1/16 ≤ μ) (hl : 0 < L) (_hq : NeZero (modulus Q))
    (hi : ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B)
    (h : Bounds P d z K x n Y B e t M) :
    Terms P d z K x E L n Y Q C μ e t M := by
  letI : Nonempty {y : U (modulus Q) // y^E = 1} := ⟨1,one_pow _⟩
  have hj : 0 < L^2 * Nat.card {y : U (modulus Q) // y^E = 1} :=
    Nat.mul_pos (pow_pos hl _) Nat.card_pos
  have hf := factor_pos hz
  have hn := mul_le_mul (lower (d := d) hc hj hi) hm (by norm_num)
    (by unfold scale; positivity)
  refine ⟨h.size.trans (div_le_div_of_nonneg_right hn (by positivity)),?_,?_⟩
  · have hh : 0 ≤ μ := by linarith
    have ht := h.err.trans (div_le_div_of_nonneg_right hm (by positivity))
    exact (add_le_add ht (mul_le_mul_of_nonneg_left h.ratio hh)).trans_eq (by ring)
  · have hcard : (C.card:ℝ) ≤ P := by
      exact_mod_cast (Finset.card_le_univ C).trans
        ((ZMod.card_units_eq_totient P).le.trans (Nat.totient_le P))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard he)
      (by positivity)).trans (h.cap.trans (div_le_div_of_nonneg_right hn (by positivity)))

end BPSW.SieveQuota
end

/- Adapted from BPSW.SieveWindowQuota in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMain BPSW.SievePolynomial

namespace BPSW.SieveWindowQuota

variable {v z K x d P n : ℕ} {B : ℝ}

set_option maxHeartbeats 650000 in
theorem bound (hv : 20000 ≤ v) (hz : 1 < z) (hu : z ≤ lo v) (hk : K ≤ v^9)
    (hx : v^30 ≤ x) (hK : K ≤ radix v) (hZ : z^441 ≤ radix v) (hd : 0 < d) (hb : 0 < B)
    (hsize : ((n:ℝ) + 2*((hi v:ℝ)+1)/z) * ((d:ℝ)^2*B) * (v:ℝ)^30 ≤ lo v)
    (hindex : (d:ℝ)^2 * B * P * (v:ℝ)^30 ≤ radix v) :
    SieveQuota.Bounds P d z K x n (hi v) B (1/(radix v:ℝ)^2) (tol v)
      (SievePoint.height (hi v) / lo v) := by
  have hh : (20000:ℝ) ≤ v := by exact_mod_cast hv
  have hl : (1:ℝ) ≤ v := by linarith
  have hp : (0:ℝ) < v := by linarith
  have hy : 0 < lo v := by unfold lo; positivity
  have hr : 0 < radix v := by unfold radix; positivity
  have hf := factor_pos hz
  have hm := volume hv hz hu
  have hv30 : 0 < v^30 := by positivity
  have hx' := hv30.trans_le hx
  have hpow (i : ℕ) (hi : i+1 ≤ 30) : 512*(v:ℝ)^i ≤ (v:ℝ)^30 := by
    refine le_trans ?_ (pow_le_pow_right₀ hl hi)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : 512*factor z ≤ (v:ℝ)^30 :=
    (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (hpow 17 (by decide))
  constructor
  · have hh' : 128*SievePoint.height (hi v)*factor z ≤ (v:ℝ)^30 := by
      unfold SievePoint.height
      have h := mul_le_mul (SievePolynomial.height hv).2 hm hf.le (by positivity)
      linarith [hpow 27 (by decide),pow_nonneg hp.le 27]
    have h := (mul_le_mul_of_nonneg_left hh'
      (by positivity : 0 ≤ ((n:ℝ)+2*((hi v:ℝ)+1)/z)*((d:ℝ)^2*B))).trans hsize
    unfold SieveQuota.share
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp at h ⊢
    linarith
  · unfold tol
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ hl (by decide : 30 ≤ 80)]
  · have hm' := mul_le_mul (by exact_mod_cast hk : (K:ℝ) ≤ (v:ℝ)^9) hm hf.le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hpow 26 (by decide),(by exact_mod_cast hx : (v:ℝ)^30 ≤ x),
      pow_nonneg hp.le 26]
  · have hs : ((z^441:ℕ):ℝ) + K ≤ 2*(radix v:ℝ) := by
      linarith [(by exact_mod_cast hZ : ((z^441:ℕ):ℝ) ≤ radix v),(by exact_mod_cast hK : (K:ℝ) ≤ radix v)]
    have hi := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (d:ℝ)^2*B*P)).trans hindex
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (P:ℝ)*(1/(radix v:ℝ)^2))).trans ?_
    unfold SieveQuota.share
    field_simp
    linarith

end BPSW.SieveWindowQuota
end

/- Adapted from BPSW.SieveShift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.SieveDyadic BPSW.SieveLow

namespace BPSW.SieveShift

variable {v : ℕ}

set_option maxHeartbeats 650000 in
theorem shifts (hv : 1000 ≤ v) :
    0 < shift (axis v) (deg v) ∧ shift (axis v) (deg v) ≤ 1/(v:ℝ)^4 ∧
    0 < 1/(2*axis v) ∧ 1/(2*axis v) ≤ 1/(v:ℝ)^4 ∧
    ((deg v+1:ℕ):ℝ) * Real.log 8 ≤ axis v/2 := by
  have hx : (1000:ℝ) ≤ v := by exact_mod_cast hv
  have hi : (1:ℝ) ≤ v := by linarith
  have hp : (0:ℝ) < v := by linarith
  have h8 := (axis_bounds (v := v) (by omega)).1
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le h8
  have h4 : 2*((deg v+1:ℕ):ℝ) ≤ (v:ℝ)^4 := by
    unfold deg
    push_cast
    nlinarith [one_le_pow₀ hi (n := 3),mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (v:ℝ)^3)]
  have hs : ((deg v+1:ℕ):ℝ) * (v:ℝ)^4 ≤ axis v := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (v:ℝ)^4)]
  unfold shift
  refine ⟨by positivity,(div_le_div_iff₀ ha (by positivity)).mpr (by linarith),
    by positivity,one_div_le_one_div_of_le (by positivity) ?_,?_⟩
  · linarith [pow_le_pow_right₀ hi (by decide : 4 ≤ 8)]
  · have hl : 2*Real.log 8 ≤ (v:ℝ)^4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
        pow_le_pow_right₀ hi (by decide : 1 ≤ 4)]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (deg v+1))]

set_option maxHeartbeats 650000 in
theorem gap (hv : 1000 ≤ v) :
    shift (axis v) (deg v) ≤ SieveLandau.scale (top v) / 200 ∧
    Real.exp 1 * shift (axis v) (deg v) ≤ (SieveLandau.scale (top v) / 400) / 2 := by
  have hx : (1000:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : 4 * (1/(v:ℝ)^4) ≤ (SieveLandau.scale (top v) / 400) / 2 := by
    rw [scale_eq]
    field_simp
    linarith [log_bounds.2,pow_le_pow_left₀ (by norm_num) hx 3]
  have hs := (shifts hv).2.1
  exact ⟨by linarith [(shifts hv).1],(mul_le_mul exp_bounds.2 hs
    (shifts hv).1.le (by norm_num)).trans he⟩

set_option maxHeartbeats 650000 in
theorem growth : ∀ᶠ v : ℕ in atTop,
    16*(top v:ℝ) ≤ shift (axis v) (deg v) * Real.exp (level v) := by
  filter_upwards [eventually_ge_atTop 1,dominates 32 8] with v hv h
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  obtain ⟨hl,hu⟩ := axis_bounds hv
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le hl
  have hh : 16*axis v ≤ (2:ℝ)^v := by linarith
  have ht : (top v:ℝ) = 2^(4*v) := by unfold top cut; push_cast; rw [mul_comm,pow_mul]
  have he : (2:ℝ)^(16*v) ≤ Real.exp (level v) := by
    refine (pow_le_pow_left₀ (by norm_num) exp_bounds.1 (16*v)).trans_eq ?_
    rw [← Real.exp_nat_mul,level]
    push_cast
    ring_nf
  rw [ht,shift,div_mul_eq_mul_div,le_div_iff₀ ha]
  calc
    _ = (16*axis v) * 2^(4*v) := by ring
    _ ≤ (2:ℝ)^v * 2^(4*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ (2:ℝ)^(16*v) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (by exact_mod_cast Nat.succ_pos (deg v)))

set_option maxHeartbeats 650000 in
theorem input : ∀ᶠ v : ℕ in atTop,
    Input (axis v) (width v) (level v) (deg v) (top v) (lo v) (hi v) := by
  obtain ⟨ε,hε,hs⟩ := SievePage.small
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop n,growth] with v hv hv' hg
  have hp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh : 1/(v:ℝ)^4 < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ hε).mp
    exact (hn.trans_le (Nat.cast_le.mpr hv')).trans_le (by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ v by omega) : (1:ℝ) ≤ v)
        (by decide : 1 ≤ 4))
  obtain ⟨h0,h1,h2,h3,_⟩ := shifts hv
  exact ⟨by unfold axis; positivity,by unfold width; positivity,by unfold level; positivity,
    hs _ h0 (h1.trans_lt hh),hs _ h2 (h3.trans_lt hh),(gap hv).1,hg,outer v⟩

end BPSW.SieveShift
end

/- Adapted from BPSW.SieveLowCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SieveLowCost

set_option maxHeartbeats 600000 in
theorem bound {u H K : ℝ} {m R v : ℕ} (hu : 0 < u) (_hh : 0 < H) (hk : 0 < K)
    (ha : 0 < SieveLandau.scale R)
    (h1 : Real.exp 1 * (((m+1 : ℕ) : ℝ) / u) ≤ (SieveLandau.scale R / 400) / 2)
    (h2 : 16*v ≤ m) (h3 : 16*(v : ℝ) ≤ (m : ℝ) * (H/(2*u+H))^2) :
    SieveLow.cost u H K m R ≤
      (2*K*((m+1+1 : ℕ) : ℝ)/(SieveLandau.scale R/400) + 4*Real.exp 1*u*(11/10)) /
        (2 : ℝ)^(16*v) := by
  let a := SieveLandau.scale R / 400
  let d := m+1
  let E := Real.exp 1
  let q := 16*v
  let A := 2*K*((d+1 : ℕ) : ℝ)/a
  let B := 4*E*u*(11/10)
  have ha0 : 0 < a := div_pos ha (by norm_num)
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hq : q ≤ d := h2.trans (Nat.le_succ m)
  have hq' : (q : ℝ) ≤ (m : ℝ) * (H/(2*u+H))^2 := by
    simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using h3
  have hRatio : (E/u*(d : ℝ))/a ≤ 1/2 := by
    apply (div_le_iff₀ ha0).2
    calc
      _ = E * ((d : ℝ)/u) := by ring
      _ ≤ a/2 := h1
      _ = _ := by ring
  have hPower : ((E/u*(d : ℝ))/a)^d ≤ 1/(2 : ℝ)^q := by
    calc
      _ ≤ (1/2 : ℝ)^d := pow_le_pow_left₀ (by positivity) hRatio _
      _ = 1/(2 : ℝ)^d := one_div_pow ..
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hq)
  have hFactorial : (d.factorial : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  have hMain : (E/u)^d * (((d+1).factorial : ℝ)*(2*K)/a^(d+1)) ≤ A/(2 : ℝ)^q := by
    calc
      _ = A * (((d.factorial : ℝ)*(E/u)^d) / a^d) := by
        dsimp only [A]
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ a d]
        field_simp
      _ ≤ A * (((d : ℝ)^d*(E/u)^d)/a^d) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hFactorial (by positivity)) (by positivity)) hA
      _ = A * ((E/u*(d : ℝ))/a)^d := by
        rw [div_pow (E/u*(d : ℝ)) a, mul_pow (E/u) (d : ℝ) d, mul_comm ((E/u)^d)]
      _ ≤ A * (1/(2 : ℝ)^q) := mul_le_mul_of_nonneg_left hPower hA
      _ = _ := mul_one_div _ _
  have hE2 : (2 : ℝ) ≤ E := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hExp : Real.exp (-(m : ℝ) * (H/(2*u+H))^2) ≤ 1/(2 : ℝ)^q := by
    calc
      _ ≤ Real.exp (-(q : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hq'])
      _ = 1/E^q := by rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) hE2 _)
  have hTail : 4*E*u*Real.exp (-(m : ℝ) * (H/(2*u+H))^2)*(11/10) ≤ B/(2 : ℝ)^q := by
    calc
      _ = B * Real.exp (-(m : ℝ) * (H/(2*u+H))^2) := by dsimp only [B]; ring
      _ ≤ B * (1/(2 : ℝ)^q) := mul_le_mul_of_nonneg_left hExp hB
      _ = _ := mul_one_div _ _
  change (E/u)^d * (((d+1).factorial : ℝ)*(2*K)/a^(d+1)) +
    4*E*u*Real.exp (-(m : ℝ) * (H/(2*u+H))^2)*(11/10) ≤ (A+B)/(2 : ℝ)^q
  rw [add_div]
  exact add_le_add hMain hTail

end BPSW.SieveLowCost
end

