import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band21A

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


/- Upstream section TwistStrip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistStrip

open DirichletCharacter FiveCycle.SieveZero FiveCycle.TwistRange FiveCycle.TwistZero Metric

variable {U q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T ε : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
theorem close {δ : ℝ} (hd : 0 < δ) (hz : |z.re-1| ≤ 2*δ) :
    z ∈ closedBall (center δ+z.im*Complex.I) (16*δ/4) := by
  have he : z-(center δ+z.im*Complex.I) = (↑(z.re-1-δ):ℂ) := by
    apply Complex.ext <;> simp [center]
    ring
  rw [mem_closedBall_iff_norm,he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1,hd],by linarith only [(abs_le.mp hz).2,hd]⟩

set_option maxHeartbeats 850000 in
def Free (U : ℕ) (a : ℝ) : Prop := ∀ i, ¬SievePage.Exceptional U (101*a) i

set_option maxHeartbeats 850000 in
theorem bound (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |z.im|) :
    LFunction χ z ≠ 0 ∧ ‖LFunction χ z‖ ≤ M ∧
      ‖logDeriv (LFunction χ) z‖ ≤ 8*K/(16*(a/2000)) := by
  have hp (hn : χ ≠ 1) : ¬Near (LFunction χ) (101*a) := by
    have hu : 1 < q := by
      have hq' := NeZero.pos q
      have hh : q ≠ 1 := fun h => hn (eq_one_iff_conductor_eq_one.mpr (hχ.trans h))
      omega
    exact fun h => hf ⟨q,χ⟩ ⟨hu,hq,hχ,inferInstance,h⟩
  obtain ⟨hd,hw⟩ := TwistBand.window p g hr he hq hχ ht hc hp
  have hδ := p.inner.pos
  have hl := close hδ hz
  have hi := closedBall_subset_ball (show 16*(a/2000)/4 < 16*(a/2000) by linarith) hl
  refine ⟨(hw z hi).1,g q hq χ hχ z ?_ ?_ ?_,
    TwistInterior.bound (by positivity) p.hk hd (fun w h => (hw w h).1)
      (fun w h => (hw w h).2) hl⟩
  · linarith only [hz,p.gap,p.small.pos]
  · linarith only [ht,p.hr,abs_nonneg z.im]
  · refine hc.imp_right fun h => ?_
    have he' := Complex.abs_im_le_norm (z-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at he'
    linarith only [he',h,p.hr]

end FiveCycle.TwistStrip
end

/- Upstream section PageAdjacent. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PageAdjacent

open FiveCycle.SievePage FiveCycle.SieveLandau Filter

set_option maxHeartbeats 850000 in
def Good (v : ℕ) := ∀ i, ¬Exceptional (2^v) (scale (2^(v+1))) i

set_option maxHeartbeats 850000 in
theorem enlarge {R T : ℕ} {a b : ℝ} {i : Family}
    (hr : R ≤ T) (ha : a ≤ b) (hi : Exceptional R a i) : Exceptional T b i := by
  obtain ⟨hl,hu,hp,hn,z,hz,he⟩ := hi
  exact ⟨hl,hu.trans hr,hp,hn,z,Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right ha (by norm_num)) hz,he⟩

set_option maxHeartbeats 850000 in
theorem same {v : ℕ} {i k : Family}
    (h : Single (2^(v+1)) (scale (2^(v+1))))
    (hi : Exceptional (2^v) (scale (2^(v+1))) i)
    (hk : Exceptional (2^(v+1)) (scale (2^(v+1+1))) k) : i = k := by
  refine h.unique i k (enlarge (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl hi)
    (enlarge le_rfl ?_ hk)
  have hl : 1 < (2:ℕ)^(v+1) := Nat.one_lt_two_pow (by omega)
  have hh : (2:ℕ)^(v+1) ≤ 2^(v+1+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hp := Real.log_pos (by exact_mod_cast hl : (1:ℝ) < ↑((2:ℕ)^(v+1)))
  exact one_div_le_one_div_of_le (by positivity : 0 < 20000 * Real.log (↑((2:ℕ)^(v+1))))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr hh)) (by norm_num))

set_option maxHeartbeats 850000 in
theorem frequent : ∃ᶠ v : ℕ in atTop, Good v := by
  obtain ⟨B,hB⟩ := page
  rw [frequently_atTop]
  intro m
  by_contra! h
  have bad (v : ℕ) (hv : m ≤ v) : ∃ i, Exceptional (2^v) (scale (2^(v+1))) i :=
    not_forall_not.mp (h v hv)
  let t := max m B
  obtain ⟨i,hi⟩ := bad t (le_max_left _ _)
  have allv (v : ℕ) (hv : t ≤ v) : Exceptional (2^v) (scale (2^(v+1))) i := by
    induction v, hv using Nat.le_induction with
    | base => exact hi
    | @succ v hv ih =>
      have hm := (le_max_left m B).trans hv
      have hb : B ≤ 2^(v+1) := ((le_max_right m B).trans hv).trans
        ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
      obtain ⟨k,hk⟩ := bad (v+1) (by omega)
      exact (same (hB _ hb).2 ih hk).symm ▸ hk
  obtain ⟨A,hA⟩ := SieveEscape.escape i.1
  let v := max A t
  have ha : A ≤ 2^(v+1) :=
    (le_max_left A t).trans ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
  exact (lt_irrefl i.1) (hA _ ha i (enlarge
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl (allv v (le_max_right _ _))))

end FiveCycle.PageAdjacent
end

/- Upstream section SlotAverage. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotAverage

variable {n w : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def paid (n w : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ rough n w, (Real.log (↑(2*n:ℕ):ℝ) / Real.log i) * f i

set_option maxHeartbeats 850000 in
theorem weighted (w : ℕ) (hn : 2 ≤ n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) ≤ (1+δ)*Real.log n) (hd : 0 ≤ δ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ rough n w, f i) ≤ paid n w f ∧
      paid n w f ≤ (1+δ)*(∑ i ∈ rough n w, f i) := by
  have hh (i : ℕ) (hi : i ∈ rough n w) :
      1 ≤ Real.log (↑(2*n:ℕ):ℝ) / Real.log i ∧
      Real.log (↑(2*n:ℕ):ℝ) / Real.log i ≤ 1+δ := by
    obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have hp := Real.log_pos (by exact_mod_cast (show 1 < i by omega) : (1:ℝ) < i)
    exact ⟨(one_le_div hp).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hu)),
      (div_le_iff₀ hp).mpr (hl.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl'.le)) (by positivity)))⟩
  rw [paid,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => le_mul_of_one_le_left (hf i) (hh i hi).1,
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hh i hi).2 (hf i)⟩

set_option maxHeartbeats 850000 in
theorem scaled (w n : ℕ) (f : ℕ → ℝ) :
    scale n * (∑ i ∈ Finset.Ioc n (2*n), single w (C w) i * f i) =
      paid n w f / (n * V w) := by
  rw [scale,paid,rough,Finset.sum_filter,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold single MassConvolution.U C
  split <;> ring

set_option maxHeartbeats 850000 in
theorem subtract (s m w : ℕ) :
    centerSum s m (single w (C w)) =
      (paid (N s m) w (F s m) - center s m * paid (N s m) w (fun _ => 1)) /
        (N s m * V w) := by
  unfold centerSum
  rw [scaled]
  unfold paid
  simp only [mul_sub,Finset.sum_sub_distrib,mul_one,Finset.mul_sum]
  simp only [mul_comm (center s m)]

end FiveCycle.SlotAverage
end

/- Upstream section SlotApprox. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotApprox

variable {a b d δ e s t u x c y : ℝ}

set_option maxHeartbeats 850000 in
theorem enclose (hx : 0 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/8) (he : e ≤ δ)
    (hl : (1-e)*x-d ≤ s) (hh : s ≤ x/(1-e)+d)
    (hc : d ≤ δ*x) (ha : s ≤ a) (hb : a ≤ (1+δ)*s) :
    (1-2*δ)*x ≤ a ∧ a ≤ (1+5*δ)*x := by
  have ht : x/(1-e) ≤ (1+2*δ)*x := by
    rw [div_le_iff₀ (by linarith)]
    have h : 1 ≤ (1+2*δ)*(1-e) := by
      nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*δ by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hx]
  have hw : s ≤ (1+3*δ)*x := by linarith only [hh,ht,hc]
  constructor
  · linarith only [hl,hc,ha,mul_le_mul_of_nonneg_right he hx]
  · have h : (1+δ)*(1+3*δ) ≤ 1+5*δ := by nlinarith
    linarith only [hb,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+δ by positivity),
      mul_le_mul_of_nonneg_right h hx]

set_option maxHeartbeats 850000 in
theorem difference (hx : 0 < x) (hc : 0 ≤ c)
    (ha : (1-2*δ)*(x*c) ≤ a ∧ a ≤ (1+5*δ)*(x*c))
    (hb : (1-2*δ)*x ≤ b ∧ b ≤ (1+5*δ)*x) :
    |(a - c*b)/x| ≤ 7*δ*c := by
  rw [abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
  constructor <;> linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_left hb.1 hc,
    mul_le_mul_of_nonneg_left hb.2 hc]

end FiveCycle.SlotApprox
end

/- Upstream section SlotAnchor. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotAnchor

open FiveCycle.SlotApprox FiveCycle.SlotAverage FiveCycle.ShortTail
open FiveCycle.BoxDyadic (D left)
variable {s m w r : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hn : 2 ≤ N s m) (hw : 240240 ≤ w) (hl : w ≤ 2^left s m)
    (hr : Even r) (he : fee r ≤ δ) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m))
    (ha : 46080 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w)) :
    |centerSum s m (single w (C w))| ≤ 7*δ*center s m := by
  let n := N s m
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have he' : fee r < 1 := by linarith
  have hp := (SlotEuler.upper (show 1 < w by omega)).1
  have hn' : 0 < n := by unfold n; omega
  have hD : 1 ≤ (D s m:ℝ) := by
    exact_mod_cast (show 1 ≤ D s m by unfold D; exact Nat.pow_pos (by decide))
  have hb : (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hD])) ha
  have hf : BoxPrime.mass s m * D s m * (w:ℝ)^(2*r+5) ≤
      δ * (N s m * V w * center s m) := by
    have hh := mul_le_mul_of_nonneg_right ha hc
    unfold center at *
    linarith only [hh]
  rw [subtract]
  refine difference (mul_pos (Nat.cast_pos.mpr hn') hp) hc ?_ ?_
  · obtain ⟨hl',hu'⟩ := MassSlots.bounds hw hl hr he' n
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := F s m) (by
      intro i; unfold F BoxWeight.weight; split <;> positivity)
    refine enclose (by positivity) hd hu he ?_ ?_ hf ha' hb'
    · unfold n at hl'
      linarith only [hl']
    · unfold n at hu'
      rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      convert hu' using 1
      ring
  · obtain ⟨hl',hu'⟩ := MassClass.plain (by omega : 1 ≤ w) hr he' (N s m)
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := fun _ => 1) (fun _ => zero_le_one)
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at ha' hb'
    refine enclose (by positivity) hd hu he ?_ ?_ hb ha' hb'
    · linarith only [hl']
    · rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      exact hu'

end FiveCycle.SlotAnchor
end

/- Upstream section SlotSize. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.MassData

namespace FiveCycle.SlotSize

set_option maxHeartbeats 650000 in
private theorem dyadic {s m : ℕ} (hs : 100 ≤ s) (hm : 1 ≤ m) :
    (2:ℕ)^m ≤ 2^left s m ∧ 2^m ≤ N s m ∧ D s m * 2^m * 2^m ≤ N s m := by
  have ha : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hl : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hr : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hr]
  have hroom : right s m * (2*s) + m + m ≤ bits s m-1 := by omega
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by linarith only [ha, hl]), ?_, ?_⟩
  · unfold N
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D, N, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hroom

set_option maxHeartbeats 650000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^left s m ∧ 2 ≤ N s m ∧
      Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m) ∧
      (46080:ℝ)*D s m*(2:ℝ)^m ≤ δ*N s m := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈(46080:ℝ)/δ⌉₊)] with m hm
  obtain ⟨hm1, hmceil⟩ := max_le_iff.mp hm
  obtain ⟨hl, hmN, hprod⟩ := dyadic hs hm1
  have hN : 2 ≤ N s m := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm1).trans hmN
  have hlarge : (46080:ℝ)/δ ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hmceil)
  have hpay : (46080:ℝ) ≤ δ*m := by
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hlarge
  refine ⟨hl, hN, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity : 0 < (↑(2^m:ℕ):ℝ)) (Nat.cast_le.mpr hmN)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hpos : (0:ℝ) < N s m := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos.ne']
    have hone : (1:ℝ) ≤ δ*m := (by norm_num : (1:ℝ) ≤ 46080).trans hpay
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hone hlog2,
      mul_le_mul_of_nonneg_left hlog hd.le]
  · have hpow : (m:ℝ) ≤ (2:ℝ)^m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hprod' : (D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m ≤ (N s m:ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le.mpr hprod : (↑(D s m*2^m*2^m:ℕ):ℝ) ≤ (N s m:ℝ))
    calc
      _ = (46080:ℝ)*((D s m:ℝ)*(2:ℝ)^m) := by ring
      _ ≤ (δ*(2:ℝ)^m)*((D s m:ℝ)*(2:ℝ)^m) :=
        mul_le_mul_of_nonneg_right (hpay.trans (mul_le_mul_of_nonneg_left hpow hd.le))
          (by positivity)
      _ = δ*((D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod' hd.le

end FiveCycle.SlotSize
end

/- Upstream section SlotSingle. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotSingle

open FiveCycle.ShortTail
open FiveCycle.BoxDyadic (D left)

set_option maxHeartbeats 850000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) (e : ℝ) :
    ∃ L W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w → w^L ≤ 2^m →
      e * centerSum s m (single w (C w)) ≤ center s m/64 := by
  let δ := 1/(512*(|e|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (512*(|e|+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hu : δ ≤ 1/8 := by linarith only [he,mul_nonneg hd.le (abs_nonneg e)]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp 216/δ) (by norm_num : (1:ℝ) < 4)
  let r := k+k
  have hf : fee r ≤ δ := by
    rw [fee,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp (hk.le.trans (pow_le_pow_right₀ (by norm_num)
      (by unfold r; omega : k ≤ r)))
  obtain ⟨W,hW⟩ := eventually_atTop.1 (SlotPrice.decay (by norm_num : (0:ℝ) ≤ 1))
  refine ⟨2*r+6,max 240240 W,?_⟩
  filter_upwards [SlotSize.eventual hs hd,SlotCenter.eventual hs] with m hh hm
  obtain ⟨hl,hn,hx,ha⟩ := hh
  have hc := (SlotCenter.positive hs).1.trans_le hm.2.1
  intro w hw hz
  obtain ⟨hw,hw'⟩ := max_le_iff.mp hw
  have hp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hh : C w ≤ w := by
    have hu' := hW w hw'
    rw [one_mul,div_le_iff₀ hp] at hu'
    linarith only [hu',hp]
  have hv := (SlotEuler.upper (show 1 < w by omega)).1
  have hm' : w ≤ 2^left s m := le_trans
    (Nat.le_self_pow (by omega : 2*r+6 ≠ 0) w) (hz.trans hl)
  have ha' : 46080 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) := by
    have he' : (w:ℝ)^(2*r+5) * w ≤ 2^m := by
      rw [← pow_succ]; exact_mod_cast hz
    rw [← mul_assoc,← div_le_iff₀ hv]
    have hb := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (w:ℝ)^(2*r+5))) he') (by positivity : (0:ℝ) ≤ 46080 * D s m)
    unfold C at hb
    convert hb.trans ha using 1
    ring
  have hu' := SlotAnchor.bound hn hw hm' (show Even r from ⟨k,rfl⟩) hf hd hu hx ha'
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hu' (abs_nonneg e)).trans ?_
  have h : |e| * (7*δ) ≤ 1/64 := by linarith only [he,hd]
  linarith only [mul_le_mul_of_nonneg_right h hc.le]

end FiveCycle.SlotSingle
end

/- Upstream section SlotCut. -/
section
open scoped BigOperators Classical
open FiveCycle.BoxDyadic (bits)
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotCut

set_option maxHeartbeats 850000 in
def index (s m : ℕ) := Nat.sqrt (Nat.sqrt (bits s m))
set_option maxHeartbeats 850000 in
def W (s m : ℕ) := 2^index s m

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem root (s m a : ℕ) : a ≤ index s m ↔ a^4 ≤ bits s m := by
  rw [index,Nat.le_sqrt,Nat.le_sqrt]
  ring_nf

set_option maxHeartbeats 850000 in
theorem lower (hs : 100 ≤ s) (a : ℕ) : ∀ᶠ m : ℕ in atTop, a ≤ W s m := by
  filter_upwards [eventually_ge_atTop (a^4)] with m hm
  have hs' : 0 < s := by omega
  have hh : a ≤ index s m := (root s m a).mpr
    (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact hh.trans Nat.lt_two_pow_self.le

set_option maxHeartbeats 850000 in
theorem small (hs : 100 ≤ s) (L : ℕ) : ∀ᶠ m : ℕ in atTop, index s m * L ≤ m := by
  filter_upwards [eventually_ge_atTop ((K s*L+1)^4)] with m hm
  have hs' : 0 < s := by omega
  have ht : 0 < K s := by unfold K; positivity
  have hh : K s*L+1 ≤ index s m := (root s m _).mpr (hm.trans (Nat.le_mul_of_pos_left _ ht))
  have hl : 1 ≤ index s m := by omega
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = index s m * (K s*L) := by ring
    _ ≤ index s m * index s m := Nat.mul_le_mul_left _ (by omega)
    _ ≤ index s m ^ 4 := by
      rw [← sq]; exact Nat.pow_le_pow_right hl (by decide)
    _ ≤ _ := (root s m _).mp le_rfl

end FiveCycle.SlotCut
end

/- Upstream section PageIndex. -/
section
namespace FiveCycle.PageIndex

set_option maxHeartbeats 650000 in
theorem realize {s : ℕ} (hs : 100 ≤ s) (m₀ v : ℕ) (hv : (24*s*s)*(m₀+1) ≤ v) :
    ∃ m : ℕ, m₀ ≤ m ∧ SlotCut.index s m = v := by
  let k := 24*s*s
  let m := v^4/k+1
  have hs₀ : 0 < s := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  change k*(m₀+1) ≤ v at hv
  have hkv : k ≤ v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m₀)).trans hv
  have hv₀ : 0 < v := hk.trans_le hkv
  have hvpow : v ≤ v^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hv₀ (by decide : 1 ≤ 4))
  have hm₀ : m₀+1 ≤ v^4/k := (Nat.le_div_iff_mul_le hk).mpr
    (by simpa only [mul_comm (m₀+1) k] using hv.trans hvpow)
  have hlo : v^4 ≤ BoxDyadic.bits s m := by
    have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (v^4/k))
    change v^4 < m*k at hh
    change v^4 ≤ k*m
    simpa only [mul_comm k m] using hh.le
  have hgap : v^4+v < (v+1)^4 := calc
    _ < v^4+(4*v^3+6*v^2+4*v+1) := Nat.add_lt_add_left (by omega) _
    _ = _ := by ring
  have hhi : BoxDyadic.bits s m < (v+1)^4 := calc
    _ = v^4/k*k+k := by
      change k*(v^4/k+1) = v^4/k*k+k
      ring
    _ ≤ v^4+k := Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
    _ ≤ v^4+v := Nat.add_le_add le_rfl hkv
    _ < _ := hgap
  refine ⟨m, by dsimp [m]; omega, le_antisymm ?_ ((SlotCut.root s m v).mpr hlo)⟩
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge (fun h => (not_le_of_gt hhi) ((SlotCut.root s m (v+1)).mp h))

end FiveCycle.PageIndex
end

/- Upstream section PageWidth. -/
section
open Filter

namespace FiveCycle.PageWidth

set_option maxHeartbeats 850000 in
theorem scale {v : ℕ} (hv : 40000 ≤ v) :
    1/(v:ℝ)^2 ≤ SieveLandau.scale (2^(v+1)) := by
  have hvR : (40000:ℝ) ≤ v := by exact_mod_cast hv
  have hlog₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog₁
  rw [SieveLandau.scale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 20000*((v:ℝ)+1) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hlog₁) (by norm_num)
    _ ≤ 20000*(2*(v:ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hvR]) (by norm_num)
    _ = 40000*(v:ℝ) := by ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hvR (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, (BoxDyadic.bits s m)^64 ≤ SlotCut.W s m := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (SieveDyadic.dominates (↑((2:ℕ)^256):ℝ) 256)
  filter_upwards [eventually_ge_atTop ((max 1 T)^4)] with m hm
  let v := SlotCut.index s m
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ BoxDyadic.bits s m :=
    Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hv : max 1 T ≤ v := (SlotCut.root s m (max 1 T)).mpr (hm.trans hmb)
  have hv₁ : 1 ≤ v := (le_max_left _ _).trans hv
  have hpower : (2:ℕ)^256 * v^256 ≤ 2^v := by
    exact_mod_cast (hT v ((le_max_right _ _).trans hv))
  have hhi : BoxDyadic.bits s m < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hg : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  change (BoxDyadic.bits s m)^64 ≤ (2:ℕ)^v
  calc
    _ ≤ ((v+1)^4)^64 := Nat.pow_le_pow_left hhi.le _
    _ ≤ ((2*v)^4)^64 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
    _ = (2:ℕ)^256*v^256 := by
      rw [← pow_mul]
      exact mul_pow _ _ _
    _ ≤ _ := hpower

end FiveCycle.PageWidth
end

/- Upstream section PageRoot. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PageRoot

open Filter FiveCycle.SlotCut

set_option maxHeartbeats 850000 in
def Good (s m : ℕ) := ∀ i, ¬SievePage.Exceptional (W s m) (1/(index s m:ℝ)^2) i

set_option maxHeartbeats 850000 in
theorem frequent {s : ℕ} (hs : 100 ≤ s) :
    ∃ᶠ m : ℕ in atTop, Good s m := by
  rw [frequently_atTop]
  intro m₀
  obtain ⟨v,hv,hg⟩ := frequently_atTop.mp (PageAdjacent.frequent.and_eventually (eventually_ge_atTop 40000)) ((24*s*s)*(m₀+1))
  obtain ⟨m,hm,he⟩ := PageIndex.realize hs m₀ v hv
  refine ⟨m,hm,?_⟩
  unfold Good W
  rw [he]
  exact fun i hi => hg.1 i (PageAdjacent.enlarge le_rfl (PageWidth.scale hg.2) hi)

end FiveCycle.PageRoot
end

/- Upstream section TwistReady. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistReady

open Filter FiveCycle.TwistPrice FiveCycle.TwistRange FiveCycle.SlotCut FiveCycle.BoxDyadic

set_option maxHeartbeats 850000 in
theorem eventual {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      2 ≤ b ∧ 2 ≤ Real.log b ∧ (radius D b)^2*b ≤ 1 ∧ 5*radius D b ≤ ε ∧
      Params (scale D b) (radius D b) (fee b) ((b:ℝ)^2) := by
  obtain ⟨η,hη,ha⟩ := SievePage.small
  let A := min η ε
  have hp : 0 < A := lt_min hη hε
  obtain ⟨n,hn⟩ := exists_nat_gt (25/A^2)
  filter_upwards [TwistBudget.eventual D hD,eventually_ge_atTop (n+2)] with b hb hn'
  obtain ⟨hl,hr⟩ := hb
  have ht : 2 ≤ b := by omega
  have hi : 25 < A^2*b := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hn.trans_le (Nat.cast_le.mpr (by omega)))
  have hh := tiny hp hi (show (radius D b)^2*b ≤ 1 from hr)
  have he := hh.trans_le (min_le_left η ε)
  have ha' : 0 < scale D b := mul_pos (by norm_num) (size hD ht hl).1
  have hg := (size hD ht hl).2.1
  exact ⟨ht,hl,hr,hh.le.trans (min_le_right η ε),disk hD ht hl
    (ha _ ha' (by linarith)) (ha _ (by positivity) (by linarith))⟩

set_option maxHeartbeats 850000 in
theorem free {D s m : ℕ} (hD : 1 ≤ D) (hg : PageRoot.Good s m)
    (hb : 2 ≤ bits s m) (hl : 2 ≤ Real.log (bits s m))
    (hr : (radius D (bits s m))^2*(bits s m:ℝ) ≤ 1)
    (hw : (bits s m)^64 ≤ W s m) :
    TwistStrip.Free ((bits s m)^64) (scale D (bits s m)) := by
  let v := index s m
  have hv : 0 < v := (root s m 1).mpr (by norm_num; omega)
  have hv' : (v:ℝ)^4 ≤ bits s m := by exact_mod_cast ((root s m v).mp le_rfl)
  have hsq : (radius D (bits s m)*(v:ℝ)^2)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans hr
  have he : 101*scale D (bits s m) ≤ 1/(v:ℝ)^2 := by
    refine (size hD hb hl).2.1.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact le_of_sq_le_sq (by simpa using hsq) zero_le_one
  intro i hi
  exact hg i (PageAdjacent.enlarge hw he hi)

end FiveCycle.TwistReady
end

/- Upstream section TwistBoth. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistBoth

open DirichletCharacter FiveCycle.SieveZero FiveCycle.TwistRange FiveCycle.TwistZero
open FiveCycle.TwistRegular FiveCycle.TwistStrip

variable {U : ℕ} {a R K M T ε η C : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
def Local (η C : ℝ) : Prop := ∀ w : ℂ, ‖w-1‖ < η →
  G w ≠ 0 ∧ ‖logDeriv G w‖ ≤ C ∧ ‖Z w‖ ≤ C

set_option maxHeartbeats 850000 in
theorem zeta (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hu : 1 ≤ U)
    (hl : Local η C) (hη : 5*R ≤ η)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) :
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ max C (R⁻¹ + 8*K/(16*(a/2000))) ∧
      ‖Z z‖ ≤ max C (M + R⁻¹) := by
  by_cases h : 4*R ≤ |z.im|
  · have hh := TwistStrip.bound p g hr he hf hu
      (χ := (1 : DirichletCharacter ℂ 1)) (by exact conductor_one) hz ht (Or.inr h)
    rw [LFunction_modOne_eq] at hh
    have hu : R ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
      linarith only [hi,h,p.hr]
    have hn := norm_pos_iff.mp (p.hr.trans_le hu)
    have hne := sub_ne_zero.mp hn
    have hi : ‖(z-1)⁻¹‖ ≤ R⁻¹ := by
      rw [norm_inv,← one_div,← one_div R]
      exact one_div_le_one_div_of_le p.hr hu
    rw [G_apply hne,logDeriv_G hne hh.1,Z_apply hne]
    exact ⟨mul_ne_zero hn hh.1,le_max_of_le_right ((norm_add_le _ _).trans
      (add_le_add hi hh.2.2)),le_max_of_le_right ((norm_sub_le _ _).trans
      (add_le_add hh.2.1 hi))⟩
  have hh : ‖z-1‖ < η := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    linarith only [hη,h,hz,p.gap,p.small.pos]
  obtain ⟨hn,h1,h2⟩ := hl z hh
  exact ⟨hn,le_max_of_le_left h1,le_max_of_le_left h2⟩

end FiveCycle.TwistBoth
end

/- Upstream section TwistPole. -/
section
open scoped Topology
open Filter Metric DirichletCharacter

namespace FiveCycle.TwistPole

set_option maxHeartbeats 850000 in
private noncomputable abbrev G := LFunctionTrivChar₁ 1

set_option maxHeartbeats 850000 in
private theorem g_one : G 1 = 1 := by simp [G, LFunctionTrivChar₁]

set_option maxHeartbeats 850000 in
private theorem pole {z : ℂ} (hz : z ≠ 1) : G z = (z-1)*riemannZeta z := by
  unfold G LFunctionTrivChar₁
  rw [Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]

set_option maxHeartbeats 850000 in
theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
    riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100 := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hnz : ∀ᶠ z : ℂ in nhds 1, 0 < ‖G z‖ :=
    hd.continuous.continuousAt.norm.eventually (lt_mem_nhds (by
      change 0 < ‖G (1:ℂ)‖
      rw [g_one, norm_one]
      norm_num))
  have hs : ContinuousAt (fun z : ℂ => ‖(z-1)*logDeriv G z‖) 1 :=
    ((continuousAt_id.sub continuousAt_const).mul hc).norm
  have hs' : ∀ᶠ z : ℂ in nhds 1, ‖(z-1)*logDeriv G z‖ < 1/100 :=
    hs.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hnz.and hs')
  refine ⟨ε, hε, ?_⟩
  intro z hz hdist
  obtain ⟨hpos, hsmall⟩ := hb z (by simpa only [mem_ball, dist_eq_norm] using hdist)
  have hzne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hz)
  have hn : riemannZeta z ≠ 0 := by
    intro h0
    exact (norm_pos_iff.mp hpos) (by rw [pole hzne, h0, mul_zero])
  have he : logDeriv G z = logDeriv riemannZeta z + (z-1)⁻¹ := by
    rw [logDeriv_apply, logDeriv_apply, pole hzne,
      deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hzne, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp [sub_ne_zero.mpr hzne, hn]
  have hid : (z-1)*logDeriv G z = (z-1)*logDeriv riemannZeta z + 1 := by
    rw [he, mul_add, mul_inv_cancel₀ (sub_ne_zero.mpr hzne)]
  exact ⟨hn, hid ▸ hsmall.le⟩

end FiveCycle.TwistPole
end

/- Upstream section TerminalAxis. -/
section
namespace FiveCycle.TerminalAxis

set_option maxHeartbeats 650000 in
private theorem denom {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    let d := max ((↑(4*p+1:ℕ):ℝ)/R) x
    0 < d ∧ 1 ≤ (R:ℝ)*d := by
  dsimp only
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  refine ⟨(div_pos (zero_lt_one.trans_le hp) hR').trans_le hd, ?_⟩
  simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)

set_option maxHeartbeats 650000 in
private theorem cut_bound (p R : ℕ) (x : ℝ) :
    0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

set_option maxHeartbeats 650000 in
theorem bound {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  obtain ⟨hpos, hscale⟩ := denom p hR x
  exact ⟨div_nonneg (cut_bound p R x).1 hpos.le,
    (div_le_iff₀ hpos).mpr ((cut_bound p R x).2.trans hscale)⟩

set_option maxHeartbeats 650000 in
private theorem cut_lip (p R : ℕ) (x y : ℝ) :
    |MassRamp.cut p R x - MassRamp.cut p R y| ≤ ((R:ℝ)/2) * |x-y| := by
  let z (t : ℝ) := ((R:ℝ)*t - (↑(4*p+1:ℕ):ℝ))/2
  have he : z x - z y = ((R:ℝ)/2)*(x-y) := by dsimp [z]; ring
  change |min 1 (max 0 (z x)) - min 1 (max 0 (z y))| ≤ _
  calc
    _ ≤ |max 0 (z x) - max 0 (z y)| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 (z x) - max 0 (z y)))] using
        abs_min_sub_min_le_max 1 (max 0 (z x)) 1 (max 0 (z y))
    _ ≤ |z x - z y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z x - z y))] using
        abs_max_sub_max_le_max 0 (z x) 0 (z y)
    _ = _ := by rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)/2)]

set_option maxHeartbeats 650000 in
theorem lip {R : ℕ} (p : ℕ) (hR : 0 < R) (x y : ℝ) :
    |SlotWeight.axis p R x - SlotWeight.axis p R y| ≤ (2*(R:ℝ)^2) * |x-y| := by
  let c := MassRamp.cut p R
  let d (t : ℝ) := max ((↑(4*p+1:ℕ):ℝ)/R) t
  have hx : 0 < d x := (denom p hR x).1
  have hy : 0 < d y := (denom p hR y).1
  have hn : 0 ≤ 1/(d x*d y) := div_nonneg zero_le_one (mul_nonneg hx.le hy.le)
  have hr (t : ℝ) : 1 / d t ≤ (R:ℝ) :=
    (div_le_iff₀ (denom p hR t).1).mpr (denom p hR t).2
  have hInv : 1/(d x*d y) ≤ (R:ℝ)^2 := calc
    _ = (1/d x)*(1/d y) := by rw [div_mul_div_comm, one_mul]
    _ ≤ (R:ℝ)*(R:ℝ) := mul_le_mul (hr x) (hr y) (div_nonneg zero_le_one hy.le) (Nat.cast_nonneg _)
    _ = _ := by rw [pow_two]
  have hD : |d y - d x| ≤ |x-y| := calc
    _ ≤ |y-x| := by
      unfold d
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (y - x))] using
        abs_max_sub_max_le_max ((↑(4*p+1:ℕ):ℝ)/R) y ((↑(4*p+1:ℕ):ℝ)/R) x
    _ = _ := abs_sub_comm y x
  have hFirst : |(c x-c y)*(1/d x)| ≤ (((R:ℝ)/2)*|x-y|)*(R:ℝ) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hx.le)]
    exact mul_le_mul (cut_lip p R x y) (hr x) (div_nonneg zero_le_one hx.le) (by positivity)
  have hSecond : |c y*((d y-d x)*(1/(d x*d y)))| ≤ |x-y| * (R:ℝ)^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (cut_bound p R y).1, abs_of_nonneg hn]
    have hmul := mul_le_mul hD hInv hn (abs_nonneg (x-y))
    calc
      _ ≤ 1 * (|x-y| * (R:ℝ)^2) :=
        mul_le_mul (cut_bound p R y).2 hmul (mul_nonneg (abs_nonneg _) hn) zero_le_one
      _ = _ := one_mul _
  have he : c x/d x-c y/d y = (c x-c y)*(1/d x)+c y*((d y-d x)*(1/(d x*d y))) := by
    field_simp [hx.ne', hy.ne']
    ring
  change |c x/d x-c y/d y| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg (R:ℝ)) (abs_nonneg (x-y))]

end FiveCycle.TerminalAxis
end

/- Upstream section TerminalPrefix. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TerminalPrefix

set_option maxHeartbeats 650000 in
noncomputable def prefixValue (m : ℕ) (l : List ℕ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, Real.log (SlotIndex.entry i l)/Real.log m

set_option maxHeartbeats 650000 in
noncomputable def D (m t j : ℕ) (l a : List ℕ) :=
  ∑ k ∈ Finset.range (j-1), |prefixValue m l (k+1) - prefixValue t a (k+1)|

set_option maxHeartbeats 650000 in
private theorem prefix_cons (m q k : ℕ) (l : List ℕ) :
    prefixValue m (q :: l) (k+1) = Real.log q/Real.log m + prefixValue m l k := by
  rw [prefixValue, Finset.sum_range_succ', add_comm]
  rfl

set_option maxHeartbeats 650000 in
theorem prefix_merge {m i k : ℕ} {l : List ℕ} (hi : i+1 < l.length)
    (h : ∀ q ∈ l, 0 < q) :
    prefixValue m (SlotIndex.merge i l) k = prefixValue m l (if k ≤ i then k else k+1) := by
  induction i generalizing l k with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | q :: r :: l =>
      cases k with
      | zero => simp [prefixValue]
      | succ k =>
        have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (h q (by simp)).ne'
        have hr : (r:ℝ) ≠ 0 := by exact_mod_cast (h r (by simp)).ne'
        rw [if_neg (by omega : ¬ k.succ ≤ 0), SlotIndex.merge, prefix_cons,
          prefix_cons, prefix_cons, Nat.cast_mul, Real.log_mul hq hr]
        ring
  | succ i ih =>
    cases k with
    | zero => simp [prefixValue]
    | succ k =>
      cases l with
      | nil => simp at hi
      | cons q l =>
        have hi' : i+1 < l.length := by simp only [List.length_cons] at hi; omega
        have hrec := ih (k := k) hi' (fun r hr => h r (List.mem_cons_of_mem q hr))
        rw [SlotIndex.merge, prefix_cons, hrec]
        by_cases hk : k ≤ i
        · rw [if_pos hk, if_pos (by omega : k.succ ≤ i.succ), prefix_cons]
        · rw [if_neg hk, if_neg (by omega : ¬ k.succ ≤ i.succ), prefix_cons]

set_option maxHeartbeats 650000 in
private def skip (i k : ℕ) : ℕ := if k < i then k else k+1

set_option maxHeartbeats 650000 in
private theorem sum_skip {j i : ℕ} (hi : i < j) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (j-1), F (skip i k)) =
      ∑ k ∈ (Finset.range j).erase i, F k := by
  refine Finset.sum_bij' (fun k _ => skip i k) (fun k _ => if k < i then k else k-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_range.mpr ?_⟩ <;> unfold skip <;> split <;> omega
  · intro k hk
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hk
    have hh := Finset.mem_range.mp hr
    apply Finset.mem_range.mpr
    split <;> omega
  · intro k _
    unfold skip
    split_ifs <;> omega
  · intro k hk
    have hn := (Finset.mem_erase.mp hk).1
    unfold skip
    split_ifs <;> omega

set_option maxHeartbeats 650000 in
theorem sum_merge {m t j : ℕ} {l a : List ℕ} (_hj : 1 ≤ j) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m (j+1)) (ha : a ∈ SlotRows.rows t (j+1)) :
    (∑ i ∈ Finset.range j, D m t j (SlotIndex.merge i l) (SlotIndex.merge i a)) =
      ((j:ℝ)-1)*D m t (j+1) l a := by
  have hm' : 0 < m := (by decide : 0 < 1).trans hm
  have ht' : 0 < t := (by decide : 0 < 1).trans ht
  have hll := ((SlotRows.mem hm').mp hl).1
  have hal := ((SlotRows.mem ht').mp ha).1
  let F (k : ℕ) := |prefixValue m l (k+1) - prefixValue t a (k+1)|
  have hrow (i : ℕ) (hi : i ∈ Finset.range j) :
      D m t j (SlotIndex.merge i l) (SlotIndex.merge i a) =
        ∑ k ∈ (Finset.range j).erase i, F k := by
    have hi' := Finset.mem_range.mp hi
    have hml (k : ℕ) := prefix_merge (m := m) (k := k) (by omega : i+1 < l.length) (SlotRows.positive hm' hl)
    have hma (k : ℕ) := prefix_merge (m := t) (k := k) (by omega : i+1 < a.length) (SlotRows.positive ht' ha)
    calc
      _ = ∑ k ∈ Finset.range (j-1), F (skip i k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hml, hma]
        by_cases hk : k < i
        · simp only [skip, if_pos hk, F, if_pos (by omega : k+1 ≤ i)]
        · simp only [skip, if_neg hk, F, if_neg (by omega : ¬ k+1 ≤ i)]
      _ = _ := sum_skip hi' F
  have herase (i : ℕ) (hi : i ∈ Finset.range j) :
      (∑ k ∈ (Finset.range j).erase i, F k) = (∑ k ∈ Finset.range j, F k) - F i :=
    (eq_sub_iff_add_eq).mpr (Finset.sum_erase_add _ _ hi)
  have he : D m t (j+1) l a = ∑ k ∈ Finset.range j, F k := by
    simp only [D, Nat.add_sub_cancel, F]
  rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl herase, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_range, he]
  ring

end FiveCycle.TerminalPrefix
end

/- Upstream section TerminalLists. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalLists

open FiveCycle.TerminalProduct

set_option maxHeartbeats 850000 in
theorem rows_zero (m : ℕ) (hm : 1 ≤ m) :
    rows m 0 = if m = 1 then {[]} else ∅ := by
  ext l
  rw [mem hm]
  cases l <;> split <;> simp_all [eq_comm]

set_option maxHeartbeats 850000 in
theorem total (f : Weight) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map f).prod) = H f j x := by
  induction j generalizing x with
  | zero =>
    rw [H,Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hx⟩)]
    · simp [rows_zero 1 le_rfl]
    intro t ht hn
    simp [rows_zero t (Finset.mem_Icc.mp ht).1,hn]
  | succ j ih =>
    rw [TerminalRows.cons,H]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
    have hh := (Nat.le_div_iff_mul_le hl).mpr (show 1*q ≤ x by simpa using hu)
    rw [← ih hh]
    simp only [List.map_cons,List.prod_cons,Finset.mul_sum]

set_option maxHeartbeats 850000 in
private theorem divide (l : List ℕ) (f : Weight) :
    (l.map (fun q => f q/q)).prod = (l.map f).prod / l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih,div_mul_div_comm,Nat.cast_mul]

set_option maxHeartbeats 850000 in
theorem weighted (w : ℕ) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (j.factorial:ℝ) * (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) ≤
      (Real.log x + 6*j)^j := by
  let f : Weight := fun q => P w q / q
  refine le_trans (le_of_eq ?_) (TerminalProduct.upper (f := f)
    (fun q => div_nonneg (SlotDivisors.nonneg _ _) (Nat.cast_nonneg _))
    (fun _ h => TerminalHarmonic.upper w h) hx j)
  rw [← total f hx]
  congr 1
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun l hl => ?_
  unfold f
  rw [divide,((mem (Finset.mem_Icc.mp ht).1).mp hl).2]

end FiveCycle.TerminalLists
end

/- Upstream section TerminalTail. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalTail

variable {x y : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def clipped (w y : ℕ) (l : List ℕ) :=
  if l.tail.prod ≤ y then (l.map (P w)).prod else 0

set_option maxHeartbeats 850000 in
theorem prod_pos (w : ℕ) (l : List ℕ) : 0 ≤ (l.map (P w)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => exact mul_nonneg (SlotDivisors.nonneg _ _) ih

set_option maxHeartbeats 850000 in
theorem restricted (w j : ℕ) (hy : 1 ≤ y) (hx : y ≤ x) :
    (j.factorial:ℝ) * (∑ m ∈ Finset.Icc 1 x, ∑ l ∈ rows m (j+1), clipped w y l) ≤
      6 * x * (Real.log y + 6*j)^j := by
  have hh (t : ℕ) (ht : t ∈ Finset.Icc 1 x) :
      (∑ q ∈ Finset.Icc 1 (x/t), ∑ l ∈ rows t j, clipped w y (q::l)) ≤
        if t ≤ y then 6 * x * (∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) else 0 := by
    have hl := (Finset.mem_Icc.mp ht).1
    rw [Finset.sum_comm]
    split
    · next hu =>
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hh => ?_
      have he := ((mem hl).mp hh).2
      simp only [clipped,List.tail_cons,he,if_pos hu,List.map_cons,List.prod_cons,
        ← Finset.sum_mul]
      have ht' : (↑(x/t:ℕ):ℝ) ≤ x / (t:ℝ) := Nat.cast_div_le
      exact (mul_le_mul_of_nonneg_right ((TerminalHarmonic.raw w _).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))) (prod_pos _ _)).trans_eq (by ring)
    · next hu =>
      exact le_of_eq (Finset.sum_eq_zero fun l hh => Finset.sum_eq_zero fun q _ => by
        simp only [clipped,List.tail_cons,((mem hl).mp hh).2,if_neg hu])
  rw [TerminalRows.cons,TerminalRows.flip]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) (Nat.cast_nonneg _)).trans ?_
  have he : (Finset.Icc 1 x).filter (fun t => t ≤ y) = Finset.Icc 1 y := by
    ext t; simp only [Finset.mem_filter,Finset.mem_Icc]; omega
  rw [← Finset.sum_filter,he,← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (TerminalLists.weighted w hy j) (by positivity)

end FiveCycle.TerminalTail
end

/- Upstream section TerminalMean. -/
section
open scoped BigOperators Classical
open FiveCycle.MassBox FiveCycle.SlotTelescoping
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalMean

set_option maxHeartbeats 850000 in
abbrev Func := ℕ → List ℕ → ℝ

set_option maxHeartbeats 850000 in
noncomputable def μ (N w n : ℕ) (f : Func) :=
  scale N * ∑ m ∈ Finset.Ioc N (2*N), T (P w) m n (f m)

variable {N w n : ℕ} {f g : Func}

set_option maxHeartbeats 850000 in
theorem mono (hn : 2 ≤ N)
    (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l ≤ g m l) :
    μ N w n f ≤ μ N w n g := by
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) hs
  have he := (Finset.mem_Ioc.mp hm).1
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have ht : 0 ≤ SlotTelescoping.norm m n := by unfold SlotTelescoping.norm; positivity
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l hh =>
    mul_le_mul_of_nonneg_left (h m hm l hh) (TerminalTail.prod_pos _ _)) ht

set_option maxHeartbeats 850000 in
theorem congr (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l = g m l) :
    μ N w n f = μ N w n g := by
  unfold μ T pureSum
  exact congrArg (scale N * ·) (Finset.sum_congr rfl fun m hm =>
    congrArg (· * SlotTelescoping.norm m n) (Finset.sum_congr rfl fun l hl => by rw [h m hm l hl]))

set_option maxHeartbeats 850000 in
theorem add (N w n : ℕ) (f g : Func) :
    μ N w n (fun m l => f m l + g m l) = μ N w n f + μ N w n g := by
  simp only [μ,T,pureSum,mul_add,Finset.sum_add_distrib,add_mul]

set_option maxHeartbeats 850000 in
theorem mul (N w n : ℕ) (a : ℝ) (f : Func) :
    μ N w n (fun m l => a * f m l) = a * μ N w n f := by
  rw [μ,μ,mul_left_comm a,Finset.mul_sum _ _ a]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T,T,← mul_assoc,pureSum,pureSum,Finset.mul_sum]
  exact congrArg (· * SlotTelescoping.norm i n) (Finset.sum_congr rfl fun l _ =>
    mul_left_comm _ a _)

set_option maxHeartbeats 850000 in
theorem sum {α : Type*} (N w n : ℕ) (s : Finset α) (h : α → Func) :
    μ N w n (fun m l => ∑ i ∈ s, h i m l) = ∑ i ∈ s, μ N w n (h i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ,T,pureSum]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add,ih]

set_option maxHeartbeats 850000 in
theorem swap {i j : ℕ} (hi : i < n) (hj : j < n) (f : Func) :
    μ N w n (fun m l => f m (TerminalSwap.swap i j l)) = μ N w n f := by
  unfold μ T pureSum
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hp := (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hm).1
  rw [TerminalSwap.sum_eq hp hi hj (P w) (f m)]

end FiveCycle.TerminalMean
end

/- Upstream section TerminalClip. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalClip

open FiveCycle.TerminalMean FiveCycle.TerminalTail FiveCycle.MassBox FiveCycle.SlotTelescoping

variable {N y : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def test (y : ℕ) : Func := fun _ l => if l.tail.prod ≤ y then 1 else 0

set_option maxHeartbeats 850000 in
theorem upper (w j : ℕ) (hn : 2 ≤ N) (hy : 1 ≤ y) (hx : y ≤ 2*N) :
    μ N w (j+1) (test y) ≤ 12 * (Real.log (↑(2*N:ℕ):ℝ) / Real.log N) *
      ((Real.log y + 6*j) / Real.log N)^j := by
  let S := Finset.Ioc N (2*N)
  let A (m : ℕ) := ∑ l ∈ rows m (j+1), clipped w y l
  have hp (m : ℕ) : 0 ≤ A m := Finset.sum_nonneg fun l _ => by
    unfold clipped
    split
    · exact prod_pos w l
    exact le_rfl
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) hN.le
  have hu (m : ℕ) (hm : m ∈ S) :
      T (P w) m (j+1) (test y m) ≤ A m * ((j.factorial:ℝ) / Real.log N^(j+1)) := by
    have hh := hl.trans_le (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le))
    have he : pureSum (P w) m (j+1) (test y m) = A m := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [clipped,test]
    rw [T,he,SlotTelescoping.norm,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hl.le
        (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le)) _)) (hp m)
  have hsub : S ⊆ Finset.Icc 1 (2*N) :=
    fun m h => Finset.mem_Icc.mpr ⟨(Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp h).1,
      (Finset.mem_Ioc.mp h).2⟩
  have hh := Finset.sum_le_sum hu
  rw [← Finset.sum_mul] at hh
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := A) (fun m _ _ => hp m)
  have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j.factorial)).trans
    (restricted w j hy hx)
  refine (mul_le_mul_of_nonneg_left hh hs).trans ?_
  rw [← mul_div_assoc,mul_comm _ (j.factorial:ℝ)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) hs).trans_eq ?_
  rw [scale]
  push_cast
  rw [div_pow,pow_succ]
  field_simp
  ring

end FiveCycle.TerminalClip
end

/- Upstream section TerminalLimit. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotReplace FiveCycle.MassConvolution

namespace FiveCycle.TerminalLimit

open FiveCycle.TerminalMean FiveCycle.TerminalClip

set_option maxHeartbeats 850000 in
private theorem ratio (a c : ℝ) :
    Tendsto (fun N : ℕ => (a * Real.log (↑(2*N:ℕ):ℝ) + c)/Real.log N) atTop (nhds a) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun N : ℕ => a + (a*Real.log 2+c)*(Real.log N)⁻¹) atTop (nhds a) := by
    simpa only [Pi.inv_apply,Function.comp_def,mul_zero,add_zero] using
      ((ht.inv_tendsto_atTop).const_mul (a*Real.log 2+c)).const_add a
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem uniform (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ w y : ℕ, 1 ≤ y → y ≤ 2*N →
      Real.log y ≤ a*Real.log (↑(2*N:ℕ):ℝ) →
      μ N w (j+1) (test y) ≤ 24*a^j := by
  have ht := ((ratio 1 0).const_mul 12).mul ((ratio a (6*j)).pow j)
  simp only [one_mul,add_zero,mul_one] at ht
  have hh : 12*a^j < 24*a^j := by linarith only [show 0 < a^j by positivity]
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds hh)] with N hn he
  intro w y hy hx hl
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hu := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : 1 ≤ (↑(2*N:ℕ):ℝ))
  refine (upper w j hn hy hx).trans (le_trans ?_ (le_of_lt he))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg
    (add_nonneg (Real.log_nonneg (by exact_mod_cast hy)) (by positivity)) hp.le)
    (div_le_div_of_nonneg_right (add_le_add hl le_rfl) hp.le) j) (by positivity)

end FiveCycle.TerminalLimit
end

/- Upstream section TerminalTheta. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalTheta

set_option maxHeartbeats 850000 in
noncomputable def θ (i : ℕ) : Func := fun m l => Real.log (entry i l)/Real.log m
set_option maxHeartbeats 850000 in
noncomputable def event (δ : ℝ) (i : ℕ) : Func := fun m l => if δ ≤ θ i m l then 1 else 0

variable {m n i N : ℕ} {l : List ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem range (hm : 1 < m) (hl : l ∈ rows m n) (hi : i < n) :
    0 ≤ θ i m l ∧ θ i m l ≤ 1 := by
  have hp := SlotDivisors.member (show 0 < m by omega) hl hi
  have hh := Nat.pos_of_mem_divisors hp
  have hu := Nat.le_of_dvd (show 0 < m by omega) (Nat.mem_divisors.mp hp).1
  have he := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ entry i l from hh))) he.le,
    (div_le_one he).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu))⟩

set_option maxHeartbeats 850000 in
theorem total (hm : 1 < m) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, θ i m l = 1 := by
  unfold θ
  rw [← Finset.sum_div,SlotAxis.log_sum (by omega : 0 < m) hl,
    div_self (Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))).ne']

set_option maxHeartbeats 850000 in
theorem major (hn : 2 ≤ N) (hu : δ < 1) (j : ℕ) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ 2*N ∧ Real.log y ≤ (1-δ)*Real.log (↑(2*N:ℕ):ℝ) ∧
      ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m (j+1), event δ 0 m l ≤ test y m l := by
  let A := (1-δ)*Real.log (↑(2*N:ℕ):ℝ)
  let S := (Finset.Icc 1 (2*N)).filter fun (a : ℕ) => Real.log a ≤ A
  have he : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩
    rw [Nat.cast_one,Real.log_one]
    exact mul_nonneg (sub_nonneg.mpr hu.le)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))
  let y := S.max' ⟨1,he⟩
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp (show y ∈ S from S.max'_mem _)
  refine ⟨y,(Finset.mem_Icc.mp hy).1,(Finset.mem_Icc.mp hy).2,ha,?_⟩
  intro m hm l hl
  obtain ⟨h0,h1⟩ := Finset.mem_Ioc.mp hm
  have hh : 1 < m := by omega
  by_cases h : δ ≤ θ 0 m l
  · have hb : l.tail.prod ∈ S := by
      obtain ⟨h3,h4⟩ := (mem (by omega : 0 < m)).mp hl
      cases l with
      | nil => simp at h3
      | cons q l =>
        rw [List.prod_cons] at h4
        have hmul : 0 < q*l.prod := by omega
        have hq := Nat.pos_of_mul_pos_right hmul
        have ht := Nat.pos_of_mul_pos_left hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,
          (Nat.le_mul_of_pos_left _ hq).trans (h4.le.trans h1)⟩,?_⟩
        have hm' := Real.log_pos (by exact_mod_cast hh : 1 < (m:ℝ))
        change δ ≤ Real.log q/Real.log m at h
        have hdiv := (le_div_iff₀ hm').mp h
        have hlog : Real.log m = Real.log q + Real.log l.prod := by
          rw [← h4,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        exact le_trans (show Real.log l.prod ≤ (1-δ)*Real.log m by linarith only [hdiv,hlog])
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (Nat.cast_le.mpr h1)) (sub_nonneg.mpr hu.le))
    rw [event,if_pos h,test,if_pos (Finset.le_max' _ _ hb)]
  · rw [event,if_neg h,test]; split <;> norm_num

end FiveCycle.TerminalTheta
end

/- Upstream section TerminalDifference. -/
section
open scoped BigOperators Classical
open FiveCycle.TerminalTheta FiveCycle.TerminalPrefix

namespace FiveCycle.TerminalDifference

variable {m t j : ℕ} {l a : List ℕ}

set_option maxHeartbeats 650000 in
theorem prefix_bound {k : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hk : k ≤ j) :
    |prefixValue m l k - prefixValue t a k| ≤ D m t j l a := by
  have hD : 0 ≤ D m t j l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk0 : k = 0
  · simpa only [hk0, prefixValue, Finset.range_zero, Finset.sum_empty, sub_self, abs_zero] using hD
  by_cases hkj : k = j
  · have hl' : prefixValue m l j = 1 := total hm hl
    have ha' : prefixValue t a j = 1 := total ht ha
    simpa only [hkj, hl', ha', sub_self, abs_zero] using hD
  have hmem : k-1 ∈ Finset.range (j-1) := Finset.mem_range.mpr (by omega)
  have he : k-1+1 = k := by omega
  have hs := Finset.single_le_sum
    (f := fun i => |prefixValue m l (i+1) - prefixValue t a (i+1)|)
    (fun _ _ => abs_nonneg _) hmem
  simpa only [he, D] using hs

set_option maxHeartbeats 650000 in
theorem bound {i : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hi : i < j) :
    |θ i m l - θ i t a| ≤ 2*D m t j l a := by
  let d (k : ℕ) := prefixValue m l k - prefixValue t a k
  have h : θ i m l - θ i t a = d (i+1) - d i := by
    simp only [d, prefixValue, Finset.sum_range_succ, θ]
    ring
  have hp (k : ℕ) (hk : k ≤ j) : |d k| ≤ D m t j l a := prefix_bound hm ht hl ha hk
  rw [h, sub_eq_add_neg]
  calc
    _ ≤ |d (i+1)| + |-d i| := abs_add_le _ _
    _ = |d (i+1)| + |d i| := by rw [abs_neg]
    _ ≤ D m t j l a + D m t j l a := add_le_add (hp _ hi) (hp _ hi.le)
    _ = _ := by rw [two_mul]

end FiveCycle.TerminalDifference
end

/- Upstream section TerminalVanish. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TerminalVanish

set_option maxHeartbeats 650000 in
private theorem axis_zero {R : ℕ} (p : ℕ) (hR : 0 < R) {x : ℝ} (hx : x ≤ 1/(R:ℝ)) :
    SlotWeight.axis p R x = 0 := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have he : (R:ℝ)*x ≤ (↑(4*p+1:ℕ):ℝ) := calc
    _ ≤ (R:ℝ)*(1/(R:ℝ)) := mul_le_mul_of_nonneg_left hx hR'.le
    _ = 1 := mul_div_cancel₀ _ hR'.ne'
    _ ≤ _ := by exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hc : MassRamp.cut p R x = 0 := by
    unfold MassRamp.cut
    rw [max_eq_left (by linarith only [he]), min_eq_right zero_le_one]
  rw [SlotWeight.axis, hc, zero_div]

set_option maxHeartbeats 650000 in
theorem vanish {p R m j : ℕ} {l : List ℕ} (hRj : R ≤ j) (hm : 1 < m) (hR : 0 < R)
    (hl : l ∈ SlotRows.rows m j) : SlotValue.tests p R m j l = 0 := by
  have hj : 0 < j := hR.trans_le hRj
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hindex : ∃ i < j, TerminalTheta.θ i m l ≤ 1/(R:ℝ) := by
    by_contra! h
    have hs : (∑ _i ∈ Finset.range j, 1/(R:ℝ)) < ∑ i ∈ Finset.range j, TerminalTheta.θ i m l :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hj⟩
        (fun i hi => h i (Finset.mem_range.mp hi))
    rw [TerminalTheta.total hm hl, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      mul_one_div] at hs
    have hle : (1:ℝ) ≤ (j:ℝ)/(R:ℝ) := (le_div_iff₀ hR').mpr (by
      simpa only [one_mul] using (Nat.cast_le.mpr hRj : (R:ℝ) ≤ j))
    exact (not_lt_of_ge hle) hs
  obtain ⟨i, hi, hθ⟩ := hindex
  have hlen := ((SlotRows.mem (by omega : 0 < m)).mp hl).1
  have hip : i < l.length := hi.trans_eq hlen.symm
  have hq : SlotIndex.entry i l ∈ l := by
    rw [SlotIndex.entry, List.getElem?_eq_getElem hip, Option.getD_some]
    exact List.getElem_mem hip
  have hz : (l.map (fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m))).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨SlotIndex.entry i l, hq, axis_zero p hR hθ⟩)
  rw [SlotValue.tests, SlotWeight.g, hz, zero_div]

end FiveCycle.TerminalVanish
end
