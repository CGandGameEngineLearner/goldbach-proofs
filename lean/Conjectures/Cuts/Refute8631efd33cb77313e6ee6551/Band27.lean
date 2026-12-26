import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band27A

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


/- Upstream section JointMasterCost. -/
section
namespace FiveCycle.JointMasterCost

set_option maxHeartbeats 650000 in
theorem bound {b k S w v X W s r C U d L M j : ℕ}
    (hL : L = 4000*b*S) (hM : M = (C*k+1)*L) (hj : j = 16*s*M)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hS : 1 ≤ S) (_hw : 1 ≤ w) (hv : v ≤ k)
    (hX : X ≤ W^(16*s)) (hjW : j ≤ W^804) (hW : 2 ≤ W) (hr : 805 ≤ r)
    (hU : 6400000*(C+1) ≤ U)
    (hmargin : 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000 ≤ w) :
    X^M*j^j ≤ (W^r)^j ∧
      1600*w*M ≤ (U*w)*b*k*S ∧
        6+v+2*j+2*d*j ≤ (U*w)*b*k*S := by
  have hMbound : M ≤ (C+1)*4000*(b*k*S) := by
    calc
      _ = (C*k+1)*(4000*b*S) := by rw [hM, hL]
      _ ≤ ((C+1)*k)*(4000*b*S) := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hk _
      _ = _ := by ring
  have hjbound : j ≤ (16*s*(C+1)*4000)*(b*k*S) := by
    calc
      _ = 16*s*M := hj
      _ ≤ (16*s)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = _ := by ring
  have hmin : 1 ≤ b*k*S := Nat.mul_pos (Nat.mul_pos hb hk) hS
  have hvbound : v ≤ b*k*S := hv.trans (by
    simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right k hb) hS)
  have hU₁ : 1 ≤ U := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (W^(16*s))^M*(W^804)^j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hX _) (Nat.pow_le_pow_left hjW _)
      _ = W^(805*j) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← hj]
        congr 1
        omega
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hr)
  · calc
      _ ≤ (1600*w)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = (6400000*(C+1))*w*(b*k*S) := by ring
      _ ≤ (U*w)*(b*k*S) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU)
      _ = _ := by ring
  · calc
      _ ≤ 6*(b*k*S) + (b*k*S) + 2*((16*s*(C+1)*4000)*(b*k*S)) +
          (2*d)*((16*s*(C+1)*4000)*(b*k*S)) :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left 6 hmin)
            hvbound) (Nat.mul_le_mul_left _ hjbound)) (Nat.mul_le_mul_left _ hjbound)
      _ = (6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000)*(b*k*S) := by ring
      _ ≤ w*(b*k*S) := Nat.mul_le_mul_right _ hmargin
      _ ≤ (U*w)*(b*k*S) := by
        apply Nat.mul_le_mul_right
        simpa only [one_mul] using Nat.mul_le_mul_right w hU₁
      _ = _ := by ring

end FiveCycle.JointMasterCost
end

/- Upstream section JointCheck. -/
section
open FiveCycle.JointBase FiveCycle.JointGrid FiveCycle.JointData FiveCycle.JointItem
open FiveCycle.NumberOuter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.JointCheck

set_option maxHeartbeats 850000 in
theorem build {s d r m R M : ℕ} (o : Base s d r) {x : Numbers s d r m}
    (u : Ready o R M x) {i e z : ℕ} (h : Entry o m i e) (a : CleanScale.Plan x (v o m) z)
    (ht : a.t = 2^Ubit o m) (he : a.e = 3*(x.t : ℝ)/(x.qmax : ℝ)^64)
    (hζ : a.ζ = 1/(x.qmax : ℝ)^128)
    (hq : a.quota = (↑(2^(v o m^8-i*order o m) : ℕ) : ℝ)) (hak : a.k = slope o m) :
    Nonempty (CleanMaster.Check a) := by
  let k₀ := k o m
  let S := tower (s := s) m
  let L := 4000*o.B*S
  let j := idx o m
  let α := 1600*step s m
  have hm : 0 < m := u.smalls.hm
  have hW : 2 ≤ W s m := (by decide : 2 ≤ 10).trans u.smalls.hw
  have hW₀ : 0 < W s m := by omega
  have hW₁ : (1 : ℝ) ≤ W s m := by exact_mod_cast (show 1 ≤ W s m by omega)
  have hr : 1000 ≤ r := by have := o.hP; have := o.large; omega
  have hk : 0 < k₀ := (weights o hm).1
  have hS : 0 < S := pow_pos (Nat.succ_pos (bits s m)) _
  have hxK : x.K = o.C*k₀ := by
    rw [u.shape.K, o.order_eq]
    rfl
  have hX₀ : 2 ≤ X s m := hW.trans (initial o.toParameters hm).2.2.2
  have hXX : X s m+1 ≤ (X s m)^2 := by
    calc
      _ ≤ X s m+X s m := by omega
      _ = 2*X s m := by ring
      _ ≤ X s m*X s m := Nat.mul_le_mul_right _ hX₀
      _ = _ := (pow_two _).symm
  have hX16 : X s m+1 ≤ W s m^(16*s) := hXX.trans_eq (by
    rw [(powers s m).2.1, ← pow_mul]
    congr 1
    ring)
  have hZpow : (Z s d m)^d = X s m := by
    rw [Z, ← pow_mul, (BoxDyadic.lengths o.toParameters m).2.2.1, X]
  have hpowers : (X s m+1)^j ≤ Z s d m^(2*d*j) := by
    calc
      _ ≤ ((X s m)^2)^j := Nat.pow_le_pow_left hXX _
      _ = _ := by
        rw [← hZpow, ← pow_mul, ← pow_mul]
        congr 1
        ring
  have hWα : (2 : ℕ)^α = W s m^1600 := by
    dsimp [α]
    rw [W, ← pow_mul]
    congr 1
    ring
  have hAmp : x.a*(2*x.G+1)*(L : ℝ) ≤ (↑(2^α : ℕ) : ℝ) := by
    rw [hWα, Nat.cast_pow]
    calc
      _ ≤ (W s m : ℝ)^804*(W s m : ℝ) :=
        mul_le_mul u.amp (Nat.cast_le.mpr u.smalls.rate) (Nat.cast_nonneg _) (by positivity)
      _ = (W s m : ℝ)^805 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hW₁ (by decide)
  have hslot : freq o m+1 ≤ k₀ :=
    (Nat.le_mul_of_pos_left _ o.hc).trans_eq (weights o hm).2.2.2.1.symm
  have horder : order o m ≤ k₀ := by
    have hh := (JointGrowth.floor o hm).2.2.2.2.2
    exact (show order o m ≤ freq o m+1 by unfold freq; omega).trans hslot
  have hmaster := JointMasterCost.bound
    (L := L) (M := (o.C*k₀+1)*L) (j := j) rfl rfl rfl
    o.hB hk hS (JointHeight.bounds o hm).1 (JointGrowth.floor o hm).2.2.2.2.1
    hX16 u.smalls.diagonal hW (show 805 ≤ r by omega) o.hU u.smalls.hrest
  have hsmall : 12*a.t*(4*o.B*k₀)*S ≤ x.qmax^64 := by
    rw [ht, u.shape.top]
    calc
      _ = (2:ℕ)^Ubit o m * (12*(4*o.B*k₀)*S) := by ring
      _ ≤ (2:ℕ)^Ubit o m * W s m^804 := Nat.mul_le_mul_left _ u.smalls.small
      _ = (2:ℕ)^(Ubit o m+step s m*804) := by rw [W, ← pow_mul, ← pow_add]
      _ ≤ _ := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have hh := Nat.mul_le_mul_right (step s m) o.hU'
        unfold Ubit Pbit
        linarith only [hh]
  have hlowAmp : (bits s m+1)^k₀ ≤ L^a.k := by
    have hH := (JointGrid.positive o).2.2.1
    calc
      _ ≤ (bits s m+1)^(o.H*k₀) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ hH)
      _ = S^slope o m := by rw [← (exacts o m).2.2]; dsimp [S, tower]; rw [pow_mul]
      _ ≤ _ := by
        rw [hak]
        exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hB)) _
  have htime : 100*k₀ ≤ x.t := by
    rw [u.shape.t]
    calc
      _ ≤ W s m^2*W s m^801 := Nat.mul_le_mul
        (show 100 ≤ W s m^2 from Nat.pow_le_pow_left u.smalls.hw 2) u.smalls.hbig
      _ = W s m^803 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hW₀ (by omega)
  apply NumberCheck.build (b := o.B) (k := k₀) (s := S) (j := j) (u := 2*d*j)
    (α := α) (τ := Ubit o m) (i := i) (t := order o m) (C := o.C) (H₂ := bits s m+1)
  exact {
    target_eq := u.shape.target.trans (congrArg (fun q : ℕ => (q : ℝ)) u.shape.t).symm
    step_eq := ht
    error_eq := he
    zeta_eq := hζ
    quota_eq := hq
    order_eq := hxK
    order_pos := by rw [hxK]; exact Nat.mul_pos o.hC hk
    b_pos := o.hB
    s_pos := hS
    amplification := hAmp
    amplification_le := by rw [hWα]; exact (JointData.bounds o u).2.2.2.1
    power := hpowers
    diagonal := by rw [hxK, u.shape.t]; exact hmaster.1
    ceiling := JointData.ceiling o u
    gap_height := JointHeight.master o hm u.smalls.hv
    gap_amplification := by
      rw [hxK]
      exact hmaster.2.1
    gap_rest := hmaster.2.2
    lower_height := (Nat.le_succ _).trans ((JointGrowth.floor o hm).2.2.2.2.2.trans horder)
    lower_time := horder
    lower_base := h.lower
    lower_amplification := hlowAmp
    small := hsmall
    width_pos := by rw [u.shape.D]; unfold width; omega
    room_time := htime
    room_slots := by rw [u.shape.mix]; exact hslot
    room_trim := by rw [u.shape.freq]; exact Nat.div_le_self _ _
    room_degree := by
      rw [u.shape.degree_eq, u.shape.D, u.shape.t, NumberRisk.degree, NumberRisk.divisor]
      exact Nat.div_mul_le_self _ _
    room_qmax := by
      rw [u.shape.top]
      exact (hW.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _)).trans (JointData.bounds o u).2.1
  }

end FiveCycle.JointCheck
end

/- Upstream section NumberMix. -/
section
open scoped BigOperators Classical
open FiveCycle.HitTorsion FiveCycle.SieveMixFee

namespace FiveCycle.NumberMix

set_option maxHeartbeats 650000 in
private noncomputable def lowWidth (J Y B u j : ℕ) : ℝ :=
  32*(J : ℝ)*Y*(j : ℝ)^B*32^u/(j : ℝ)^u

set_option maxHeartbeats 650000 in
private theorem top_threshold {Y B J s : ℕ} (hJ : 0 < J)
    (h : 800*J*Y^6*32^s ≤ J^s) : threshold Y B J s J ≤ 2 := by
  have h' : (800 : ℝ)*J*(Y : ℝ)^6*32^s ≤ (J : ℝ)^s := by exact_mod_cast h
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc
    _ = 1 + (800*(J : ℝ)*(Y : ℝ)^6*32^s)/(J : ℝ)^s := by
      simp only [threshold, MixBucket.cap, lt_irrefl, if_false, Nat.cast_pow]
      ring
    _ ≤ 1 + 1 := add_le_add le_rfl ((div_le_iff₀ (pow_pos hJ' _)).mpr (by simpa using h'))
    _ = 2 := by norm_num

set_option maxHeartbeats 650000 in
private theorem low_threshold {Y B J u j : ℕ} (h32 : 32 ≤ j) (hj : j < J) :
    threshold Y B J (2*u+1) j ≤ 1 + (lowWidth J Y B u j)^2 := by
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hj₃₂ : (32 : ℝ) ≤ j := by exact_mod_cast h32
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let v : ℝ := (Y : ℝ)*(j : ℝ)^B*(32 : ℝ)^u/(j : ℝ)^u
  have hpow (x : ℝ) : x^(2*u+1) = (x^u)^2*x := by
    rw [pow_add, mul_comm 2 u, pow_mul, pow_one]
  have hfactor : (800 : ℝ)*J*(32/(j : ℝ)) ≤ (32*(J : ℝ))^2 := by
    have hdiv : (32 : ℝ)/(j : ℝ) ≤ 1 := (div_le_iff₀ hj₀).mpr (by simpa using hj₃₂)
    calc
      _ ≤ (800 : ℝ)*J*1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ _ := by
        have hsq := mul_le_mul_of_nonneg_right hJ₁ (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
        nlinarith only [hsq, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  calc
    _ = 1 + (800*(J : ℝ)*(32/(j : ℝ)))*v^2 := by
      simp only [threshold, MixBucket.cap, if_pos hj, Nat.cast_pow, hpow]
      dsimp [v]
      field_simp [hj₀.ne']
      ring
    _ ≤ 1 + (32*(J : ℝ))^2*v^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))
    _ = _ := by
      dsimp [v, lowWidth]
      ring

set_option maxHeartbeats 650000 in
private theorem low_term {m Y B J u a τ j : ℕ} {A : ℝ}
    (hm : 0 < m) (hmj : m ≤ j) (hu : B+τ+a ≤ u) (hA : 0 ≤ A) :
    (A*(j : ℝ)^τ) * lowWidth J Y B u j ≤ 32*(J : ℝ)*Y*A*32^u/(m : ℝ)^a := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (hm.trans_le hmj)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hratio : (j : ℝ)^(B+τ)/(j : ℝ)^u ≤ 1/(m : ℝ)^a := by
    apply (div_le_div_iff₀ (pow_pos hj₀ _) (pow_pos hm₀ _)).mpr
    rw [one_mul]
    calc
      _ ≤ (j : ℝ)^(B+τ)*(j : ℝ)^a :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmj) _)
          (by positivity)
      _ = (j : ℝ)^(B+τ+a) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hj₁ hu
  calc
    _ = (32*(J : ℝ)*Y*A*32^u) * ((j : ℝ)^(B+τ)/(j : ℝ)^u) := by
      rw [pow_add]
      unfold lowWidth
      ring
    _ ≤ (32*(J : ℝ)*Y*A*32^u) * (1/(m : ℝ)^a) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem bound {V : ℕ} (C : Control V) {d K L H m J s Y B z n u a τ : ℕ}
    {A_H A_L R₀ : ℝ} (hm : 32 ≤ m) (hJ : m < J) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hAH : 0 ≤ A_H) (hAL : 0 ≤ A_L) (hR : 0 ≤ R₀)
    (hP : SieveMixBuild.pairs Y B z n + 2 ≤ R₀^2)
    (hTop : 800*J*Y^6*32^s ≤ J^s)
    (hHigh : ∀ j ∈ Finset.Ioc m J, (amount C d K L H J j : ℝ) ≤ A_H)
    (hLow : ∀ j ∈ Finset.Ioc m J, j < J →
      (amount C d K L H J j : ℝ) ≤ A_L*(j : ℝ)^τ) :
    SieveMixBuild.price C d K L H m J s Y B z n ≤
      (J : ℝ)*A_H*R₀ + 32*(J : ℝ)^2*Y*A_L*32^u/(m : ℝ)^a := by
  let extra : ℝ := 32*(J : ℝ)*Y*A_L*32^u/(m : ℝ)^a
  have hExtra : 0 ≤ extra := by dsimp [extra]; positivity
  have hm₀ : 0 < m := by omega
  have hJ₀ : 0 < J := hm₀.trans hJ
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ioc m J) :
      (amount C d K L H J j : ℝ) *
        Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤ A_H*R₀+extra := by
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hj
    by_cases hfull : j = J
    · subst j
      have hsqrt : Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s J) ≤ R₀ :=
        (Real.sqrt_le_sqrt ((add_le_add le_rfl (top_threshold hJ₀ hTop)).trans hP)).trans_eq
          (Real.sqrt_sq hR)
      exact (mul_le_mul (hHigh J hj) hsqrt (Real.sqrt_nonneg _) hAH).trans
        (le_add_of_nonneg_right hExtra)
    · have hlt : j < J := lt_of_le_of_ne hh hfull
      have hw : 0 ≤ lowWidth J Y B u j := by unfold lowWidth; positivity
      have hth : threshold Y B J s j ≤ 1 + (lowWidth J Y B u j)^2 := by
        rw [hs]
        exact low_threshold (hm.trans hl.le) hlt
      have hsqrt :
          Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤
            R₀ + lowWidth J Y B u j := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (add_nonneg hR hw))
        nlinarith only [hP, hth, mul_nonneg hR hw]
      calc
        _ ≤ (amount C d K L H J j : ℝ) * (R₀ + lowWidth J Y B u j) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
        _ = (amount C d K L H J j : ℝ)*R₀ +
            (amount C d K L H J j : ℝ)*lowWidth J Y B u j := mul_add _ _ _
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hHigh j hj) hR)
          ((mul_le_mul_of_nonneg_right (hLow j hj hlt) hw).trans (low_term hm₀ hl.le hu hAL))
  unfold SieveMixBuild.price
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc m J, (A_H*R₀+extra) := Finset.sum_le_sum hpoint
    _ = ((Finset.Ioc m J).card : ℝ) * (A_H*R₀+extra) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (A_H*R₀+extra) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (mul_nonneg hAH hR) hExtra)
      exact Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    _ = _ := by
      dsimp [extra]
      ring

end FiveCycle.NumberMix
end

/- Upstream section NumberCost. -/
section
open scoped BigOperators Classical
open FiveCycle.HitTorsion

namespace FiveCycle.NumberCost

variable {d V K l h p g B u τ t b j : ℕ}

set_option maxHeartbeats 850000 in
def control (V b g τ : ℕ) (hb : 0 < b) (hv : V ≤ 2^(g*(2*b)))
    (ht : b+1 ≤ τ*2) : Control V where
  b := b
  pos := hb
  cap j := 2^g*j^τ
  h j hj := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact Nat.mul_le_mul hv (Nat.pow_le_pow_right hj (by
      linarith only [Nat.mul_le_mul_left b ht]))

set_option maxHeartbeats 850000 in
theorem high (C : Control V) (hd : d ≤ 2^B) (j : ℕ) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*h+K) := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤ 2^B*((2^h)^3*2^K) := by
    unfold amount
    apply Nat.mul_le_mul hd
    split
    · exact min_le_left _ _
    · exact le_rfl
  rw [← pow_mul,← pow_add,← pow_add,← add_assoc,mul_comm h] at he
  exact_mod_cast he

set_option maxHeartbeats 850000 in
theorem low (C : Control V) (hd : d ≤ 2^B)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ) (hj : j < 2^p) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*l+K+g)*(j:ℝ)^τ := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤
      2^B*((2^l)^3*2^K*(2^g*j^τ)) := by
    rw [amount,if_pos hj]
    exact Nat.mul_le_mul hd ((min_le_right _ _).trans (Nat.mul_le_mul_left _ (hc j)))
  rw [← pow_mul,mul_comm l] at he
  simp only [← mul_assoc,← pow_add,← add_assoc] at he
  exact_mod_cast he

set_option maxHeartbeats 850000 in
theorem top {y s : ℕ} (ht : 10+p+6*y+5*s ≤ p*s) :
    800*2^p*(2^y)^6*32^s ≤ (2^p)^s := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by decide : 800 ≤ 2^10)))).trans ?_
  rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add,← pow_add,mul_comm y]
  exact Nat.pow_le_pow_right (by decide) ht

end FiveCycle.NumberCost
end

/- Upstream section JointControl. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointControl

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointData FiveCycle.JointTail FiveCycle.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem control :
    ∃ C : HitTorsion.Control x.V, ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1) := by
  have he := (weights o u.smalls.hm).2.1
  have hv : x.V ≤ 2^((fee o M*k o m)*(2*(2*E o m))) := by
    rw [u.shape.V]
    apply Nat.pow_le_pow_right (by decide)
    change M*(k o m)^2 ≤ _
    have hh := congrArg (fun q => M*k o m*q) (exacts o m).2.1
    unfold fee
    linarith only [hh,Nat.zero_le (M*(k o m)^2)]
  exact ⟨NumberCost.control x.V (2*E o m) (fee o M*k o m) (E o m+1)
    (by positivity) hv (by omega),fun _ => le_rfl⟩

set_option maxHeartbeats 850000 in
theorem window :
    1000*Real.log (↑(2^Pbit o m:ℕ):ℝ) ≤ Real.log (↑(X s m+1:ℕ):ℝ) ∧
    100*Real.log 2 ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ)/3 ∧
    100*Real.log (↑(X s m+1:ℕ):ℝ) ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ) ∧
    23*Real.log ((2:ℝ)^win o m*(↑(2^(64*rho o m):ℕ):ℝ)) /
      (10*Real.log (↑(X s m+1:ℕ):ℝ))+1 ≤ (↑(X s m+1:ℕ):ℝ)^(1/200:ℝ) ∧
    (SieveDyadic.hi (v o m):ℝ)^4 ≤ 2^win o m*(↑(2^(64*rho o m):ℕ):ℝ) := by
  obtain ⟨hx,hp,_,_,hn⟩ := JointData.bounds o u
  obtain ⟨_,_,ht,hq,_⟩ := JointHeight.bounds o u.smalls.hm
  have hh : 2^(1000*Pbit o m) ≤ X s m+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.le_succ _)
  have he : 2 ≤ X s m+1 := (Nat.le_self_pow (by omega : 1000*Pbit o m ≠ 0) _).trans hh
  have hr := u.more.hρ
  have hv := u.smalls.hv
  have hu := (exacts o m).1
  have hi := u.more.hB
  have hK : 2*k o m ≤ rho o m := by linarith only [hr,Nat.zero_le (o.C*k o m)]
  have hs : (X s m+1)^100 ≤ 2^(64*rho o m) := by
    refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h1,h2,h3⟩ := NumberWindow.range hh (by omega) (by omega) hs
  refine ⟨h1,h2,h3,NumberWindow.cover he ?_,NumberWindow.big ?_⟩
  · have hm := u.smalls.tag
    have hl : 3*(win o m+64*rho o m)+1 ≤ (2^Pbit o m)^3 := by
      have ha : 2 ≤ 2^Pbit o m := Nat.le_self_pow (by omega) _
      have hb := Nat.pow_le_pow_left ha 2
      rw [pow_succ _ 2]
      have ht' : win o m+64*rho o m ≤ 2^Pbit o m := by omega
      nlinarith only [ht',ha,hb,Nat.mul_le_mul_right (2^Pbit o m) hb]
    exact (Nat.pow_le_pow_left hl _).trans (le_trans (by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.zero_le (Pbit o m)])) hh)
  · have hs' : 2*v o m^7 ≤ v o m^8 := by
      rw [pow_succ' _ 7]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [SieveDyadic.bits,win]
    linarith only [hs',Nat.zero_le (amb o*v o m^8),Nat.zero_le (rho o m)]

end FiveCycle.JointControl
end

/- Upstream section NumberPairs. -/
section
namespace FiveCycle.NumberPairs

set_option maxHeartbeats 650000 in
theorem rpow_le (r : ℕ) :
    (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) ≤ ((2 : ℝ)^(16*r))⁻¹ := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbase : 1 ≤ (2 : ℝ)^(64*r) := one_le_pow₀ (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_le hbase
    (show (-29/100 : ℝ) ≤ -((4 : ℝ)⁻¹) by norm_num)).trans_eq ?_
  have he : (2 : ℝ)^(64*r) = ((2 : ℝ)^(16*r))^4 := by
    rw [← pow_mul]
    congr 1
    omega
  have hc := Real.pow_rpow_inv_natCast (x := (2 : ℝ)^(16*r)) (n := 4)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at hc
  rw [Real.rpow_neg (by positivity), he, ← one_div (4 : ℝ), hc]

set_option maxHeartbeats 650000 in
private theorem first {r B y : ℕ} (hy : 64*r ≤ y) (hB : 4*B ≤ 2^r) :
    2^y * (B * (2 * (2^y / 2^(64*r) + 1))) ≤ ((2 : ℕ)^(y-7*r))^2 := by
  have he : (2 : ℕ)^y = 2^(64*r) * 2^(y-64*r) := by
    rw [← pow_add]
    congr 1
    omega
  have hq : (2 : ℕ)^y / 2^(64*r) = 2^(y-64*r) :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by simpa only [mul_comm] using he)
  rw [hq]
  have hq₁ : 1 ≤ (2 : ℕ)^(y-64*r) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^y * ((4*B) * 2^(y-64*r)) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ B * (2 * (2^(y-64*r) + 2^(y-64*r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hq₁ _))
        _ = _ := by ring
    _ ≤ 2^y * (2^r * 2^(y-64*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
    _ = 2^(y+(r+(y-64*r))) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 650000 in
private theorem second {r B w y : ℕ} (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hB : 4*B+2 ≤ r) :
    (↑(w+1 : ℕ) : ℝ) *
      (4^(B+B) * (2*(↑((2 : ℕ)^y) : ℝ))^2 *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ)) ≤ ((2 : ℝ)^(y-7*r))^2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcost : (4 : ℝ)^(B+B) * (2*(2 : ℝ)^y)^2 = (2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2) := by
    have hfour : (4 : ℝ)^(B+B) = (2 : ℝ)^(4*B) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [hfour, mul_pow, ← pow_mul, pow_add, mul_assoc]
  have hcoef : (↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2)) ≤
      (2 : ℝ)^(2*r+2*y) := by
    have hw' : (↑(w+1 : ℕ) : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast hw
    have hpow : (2 : ℝ)^(4*B+2) ≤ (2 : ℝ)^r := pow_le_pow_right₀ (by norm_num) hB
    calc
      _ ≤ (2 : ℝ)^r * ((2 : ℝ)^r * (2 : ℝ)^(y*2)) := by
        exact mul_le_mul hw' (mul_le_mul_of_nonneg_right hpow (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  calc
    _ = ((↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2))) *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) := by
      rw [hcost]
      ring
    _ ≤ (2 : ℝ)^(2*r+2*y) * ((2 : ℝ)^(16*r))⁻¹ :=
      mul_le_mul hcoef (rpow_le r) (by positivity) (by positivity)
    _ = _ := by
      rw [show 2*r+2*y = (y-7*r)*2 + 16*r by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one, pow_mul]

set_option maxHeartbeats 650000 in
theorem bound {r B w y : ℕ} (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hB' : 4*B ≤ 2^r) :
    SieveMixBuild.pairs (2^y) B (2^(64*r)) w + 2 ≤ ((2 : ℝ)^(y-4*r))^2 := by
  let E : ℝ := ((2 : ℝ)^(y-7*r))^2
  have hfirst :
      (↑(2^y * (B * (2 * (2^y / 2^(64*r) + 1))) : ℕ) : ℝ) ≤ E := by
    dsimp [E]
    exact_mod_cast first hy hB'
  have hsecond := second hy hw hB
  have hsmall : (2 : ℝ) ≤ E := by
    dsimp [E]
    rw [← pow_mul]
    simpa only [pow_one] using (show (2 : ℝ)^1 ≤ (2 : ℝ)^((y-7*r)*2) from
      pow_le_pow_right₀ (by norm_num) (by omega))
  have hscale : (3 : ℝ) ≤ (2 : ℝ)^(6*r) := by
    exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ)^2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ E+E+E := by
      unfold SieveMixBuild.pairs
      exact add_le_add (add_le_add hfirst hsecond) hsmall
    _ = 3*E := by ring
    _ ≤ (2 : ℝ)^(6*r)*E := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = _ := by
      dsimp [E]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      omega

end FiveCycle.NumberPairs
end

/- Upstream section NumberLoss. -/
section
open scoped BigOperators Classical
open FiveCycle.HitTorsion FiveCycle.NumberCost

namespace FiveCycle.NumberLoss

variable {d V K l h p g B u τ i s y a r w x D : ℕ}

set_option maxHeartbeats 850000 in
private theorem half {P Q z : ℕ} (hP : 1+p+P+z ≤ x)
    (hQ : 6+2*p+y+Q+5*u ≤ x+i*a) :
    (↑(2^p:ℕ):ℝ)*2^P*2^z +
      32*(↑(2^p:ℕ):ℝ)^2*(↑(2^y:ℕ):ℝ)*2^Q*32^u/(↑(2^i:ℕ):ℝ)^a ≤ (↑(2^x:ℕ):ℝ) := by
  push_cast
  have ha : (2:ℝ)*(2^p*2^P*2^z) ≤ 2^x := by
    rw [← pow_add,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (2:ℝ)*(32*(2^p)^2*2^y*2^Q*32^u/(2^i)^a) ≤ 2^x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),show (32:ℝ) = 2^5 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,
      ← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [ha,hb]

set_option maxHeartbeats 850000 in
theorem price (C : Control V)
    (hd : d ≤ 2^D) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hp : i < p) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hb : 4*B+2 ≤ r)
    (hb' : 4*B ≤ 2^r) (ht : 10+p+6*y+5*s ≤ p*s)
    (hH : 1+p+(D+3*h+K)+(y-4*r) ≤ x)
    (hL : 6+2*p+y+(D+3*l+K+g)+5*u ≤ x+i*a) :
    SieveMixBuild.price C d K (2^l) (2^h) (2^i) (2^p) s (2^y) B (2^(64*r)) w ≤
      (↑(2^x:ℕ):ℝ) := by
  refine le_trans ?_ (half hH hL)
  refine NumberMix.bound C ((show 32 = (2:ℕ)^5 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) hi)) (Nat.pow_lt_pow_right (by decide) hp)
    hs hu (by positivity) (by positivity) (by positivity)
    (NumberPairs.bound hr hy hw hb hb') (top ht) (fun j _ => high C hd j)
    (fun _ _ hj => low C hd hc hj)

end FiveCycle.NumberLoss
end

/- Upstream section NumberQuota. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic FiveCycle.HitTorsion FiveCycle.PrimeStage

namespace FiveCycle.NumberQuota

variable {v p u r h l K D g i t k c A x m B τ w : ℕ}

set_option maxHeartbeats 850000 in
theorem split (hs : 2*v+2*l+K+2 ≤ i*t/2) (ha : 2*K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hi : 5 ≤ i) (hh : 6*h ≤ r) (hd : 2*(p+D+K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) (hb : v^8 = 64*4410000*r) :
    2*v+2*l+(i/A+1)*K+2 ≤ i*t ∧
    1+p+(D+3*h+K)+(bits v-4*r) ≤ v^8-i*t ∧
    6+2*p+bits v+(D+3*l+K+g)+5*u ≤ v^8-i*t+i*(4*t) := by
  have he : 2*(i/A*K) ≤ i*t := by
    calc
      _ = i/A*(2*K) := by ring
      _ ≤ i/A*(A*t) := Nat.mul_le_mul_left _ ha
      _ ≤ i*t := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [add_mul _ 1,one_mul,bits,show i*(4*t)=4*(i*t) by ring]
  have hi' : t ≤ i*t := Nat.le_mul_of_pos_left _ (by omega)
  omega

variable {X T Z U P H W j n : ℕ}

set_option maxHeartbeats 850000 in
theorem build (z : Scalars X T Z U P H W) (C : Control z.V)
    (hx : X ≤ 2^n) (hn : n ≤ v^8)
    (hD : D = 3+n*CutoffPaid.count z) (hp : 4*D ≤ v) (hv : v^30 ≤ 2^v)
    (hk : z.K ≤ v^9) (hz : v^30 ≤ Z) (hj : n*z.K ≤ bits v*j)
    (hb : v^8 = 64*4410000*r) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hpi : i < p) (hzu : z.s = 2*u+1)
    (hu : B+τ+4*t ≤ u) (hTop : 10+p+6*bits v+5*z.s ≤ p*z.s)
    (hs : 2*v+2*l+z.K+2 ≤ i*t/2) (ha : 2*z.K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+z.K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hh : 6*h ≤ r) (hd : 2*(p+D+z.K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) :
    CleanNeeds.Bounds z v j (2^(64*r)) (2^l)
      (2^(v^8-i*t)+2^(v^8-i*t)) (2^(i/A+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling z) z.K (2^l) (2^h) (2^i) (2^p) z.s
      (SieveDyadic.hi v) B (2^(64*r)) w ≤ (↑(2^(v^8-i*t):ℕ):ℝ) := by
  obtain ⟨h1,h2,h3⟩ := split hs ha hl hm hlo ht hi hh hd hr hb
  subst D
  have hh' : 4*B ≤ 2^r := (show 4*B ≤ r by omega).trans (Nat.lt_two_pow_self (n := r)).le
  exact ⟨NumberUnits.bounds z hx hn hp hv hk hz hj (by omega) hb h1 hr,
    NumberLoss.price C (NumberUnits.ceiling z hx) hc hi hpi hzu hu (by omega)
      (by unfold bits; omega) hw hB hh' hTop h2 h3⟩

end FiveCycle.NumberQuota
end

/- Upstream section JointQuota. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointQuota

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointData FiveCycle.JointTail FiveCycle.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem range :
    k o m ≤ rho o m ∧ 100*(bits s m+1) ≤ 64*rho o m ∧
    bits s m+1 ≤ v o m^8 ∧ x.K ≤ v o m^9 ∧
    (bits s m+1)*x.K ≤ SieveDyadic.bits (v o m)*amb o ∧
    v o m^30 ≤ Z s d m := by
  have hr : k o m ≤ rho o m :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*(o.C+1) by positivity)).trans u.more.hρ
  have hh := u.more.hρ
  have hx := (JointData.bounds o u).2.2.2.2
  have hw := u.smalls.hw
  have hb := (exacts o m).1
  have hk : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have he : x.K*(bits s m+1) = amb o*v o m^8 := by
    rw [hk]; exact (JointGrid.lengths o m).2.2
  refine ⟨hr,by linarith only [hh,hx,Nat.zero_le (o.C*k o m),Nat.zero_le (k o m)],
    by omega,?_,?_,?_⟩
  · rw [pow_succ' _ 8]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (he.le.trans (Nat.mul_le_mul_right _ u.more.hK))
  · rw [mul_comm _ x.K,he,mul_comm (amb o)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (Nat.pow_le_pow_left u.smalls.hv' 30).trans ?_
    rw [← pow_mul,W,← pow_mul,(JointAmp.place o m).2]
    exact Nat.pow_le_pow_right (by decide)
      (by linarith only [(JointAmp.place o m).1,Nat.zero_le (step s m)])

set_option maxHeartbeats 850000 in
theorem costs {i e : ℕ} (a : Entry o m i e) (hi : threshold o M ≤ i)
    (hv : 4*4410000 ≤ v o m) (C : HitTorsion.Control x.V)
    (hc : ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1)) :
    CleanNeeds.Bounds x (v o m) (amb o) (2^(64*rho o m)) (2^(base o M*k o m))
      (2^(v o m^8-i*order o m)+2^(v o m^8-i*order o m)) (2^(i/cutoff o+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling x) x.K (2^(base o M*k o m)) (2^(Hbit o m*k o m))
      (2^i) (2^Pbit o m) x.s (SieveDyadic.hi (v o m)) (4*4410000)
      (2^(64*rho o m)) (win o m) ≤ (↑(2^(v o m^8-i*order o m):ℕ):ℝ) := by
  have hm := u.smalls.hm
  obtain ⟨hr,_,hn,hk,hj,hz⟩ := range o u
  obtain ⟨hi',ha,hs,hlo⟩ := rate o hm hi u.more.hsize
  obtain ⟨_,_,_,hk',hzu,_⟩ := weights o hm
  obtain ⟨_,_,hw,hv',_,ht⟩ := JointGrowth.floor o hm
  have he : freq o m+1 ≤ k o m := (Nat.le_mul_of_pos_left _ o.hc).trans_eq hk'.symm
  have hK : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have hp := u.smalls.hp
  have hpay := u.paid
  have ht' := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
  have ho : order o m ≤ k o m := by unfold freq at he; omega
  have hsize : 5+2*Pbit o m+(3+(bits s m+1)*CutoffPaid.count x) ≤ k o m := by
    unfold freq at he; omega
  refine NumberQuota.build x C (JointData.bounds o u).1 hn rfl u.paid u.more.hv hk hz hj
    (exacts o m).1 u.more.hr u.more.hB hc hi' a.hp (u.shape.mix.trans hzu)
    ?_ ?_ (by rw [hK]; exact hs) (by rw [hK]; exact ha) hsize ?_
    (by rw [hK]; exact hlo) ht (JointHeight.high o m) ?_ ?_
  · unfold order at ht ⊢
    omega
  · have hh := JointHeight.top o hm u.smalls.hv
    have hh' := (exacts o m).1
    rw [u.shape.mix]
    unfold SieveDyadic.bits at hh ⊢
    omega
  · omega
  · rw [hK]
    linarith only [hsize,u.more.hρ,Nat.zero_le (Pbit o m)]
  · have := a.large
    linarith only [this,ht,ho,Nat.mul_le_mul_left i ho,Nat.zero_le (rho o m)]

end FiveCycle.JointQuota
end

/- Upstream section JointTest. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointTest

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointData FiveCycle.JointTail FiveCycle.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open FiveCycle.CutoffMenu

set_option maxHeartbeats 850000 in
theorem test {J : ℕ} (a : Menu J) (i : Fin J)
    (ht : threshold o M ≤ a.n i) (h : Entry o m (a.n i) (a.E i))
    (hv : 4*4410000 ≤ v o m) :
    Nonempty (CleanPackage.Test x a (cutoff o) (W s m) (v o m) (amb o) i) := by
  let l := JointPlan.make o u (a.n i)
  obtain ⟨C,hC⟩ := JointControl.control o u
  obtain ⟨hc,hl⟩ := JointQuota.costs o u h ht hv C hC
  obtain ⟨hb⟩ := LineCover.cover (JointBand.fit o u) C hC l rfl rfl
  obtain ⟨hm⟩ := JointCheck.build o u h l rfl (by rw [u.shape.top]; rfl)
    (by rw [u.shape.top]; rfl) rfl rfl
  obtain ⟨h1,h2,h3,h4,h5⟩ := JointControl.window o u
  exact ⟨⟨2^(64*rho o m),l,JointPlan.atIndex o u a i h,C,hb,hm,
    CleanNeeds.limit a (cutoff o) i,le_rfl,hc,win o m,
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h.hp,
    u.shape.top.symm.le,h1,h2,h3,h4,h5,hl⟩⟩

end FiveCycle.JointTest
end

/- Upstream section JointClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointClosure

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
open FiveCycle.JointData FiveCycle.JointItem

include o in
set_option maxHeartbeats 850000 in
theorem compatible : NumberTests.Compatible s d r := by
  refine ⟨cutoff o,?_,?_⟩
  · unfold cutoff
    linarith only [Nat.mul_pos o.hC o.hc]
  intro R M _ _
  refine ⟨F o,threshold o M,(positive o).2.1,?_⟩
  intro J a h
  refine ⟨amb o,?_⟩
  filter_upwards [JointData.eventual o R M,entries o a,eventually_ge_atTop (4*4410000)]
    with m hu he hm
  obtain ⟨_,_,hw,hv,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  refine ⟨v o m,freq o m,k o m/50,2^Pbit o m,hw.trans hv,?_⟩
  exact fun x hx i => JointTest.test o (hu x hx) a i (h i) (he i) (hm.trans (hw.trans hv))

set_option maxHeartbeats 850000 in
theorem budget : NumberTests.Budget :=
  JointBase.enough fun _ _ _ a => compatible a

end FiveCycle.JointClosure
end

/- Upstream section MassClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassData FiveCycle.MassTarget

namespace FiveCycle.MassClosure

set_option maxHeartbeats 850000 in
def Supply := ∀ᶠ s : ℕ in atTop, ∃ r p : ℕ, MassFee.Choice (K s) r p ∧
  ∃ᶠ m : ℕ in atTop, Correlation s r p m

set_option maxHeartbeats 850000 in
theorem prime_mass (h : Supply) : BoxClosure.PrimeMass := by
  refine ⟨1/737280,by norm_num,?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with s hh hs
  obtain ⟨r,p,c,hf⟩ := hh
  exact reduction hs c hf

end FiveCycle.MassClosure
end

/- Upstream section SlotClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotClosure

open FiveCycle.SlotTail FiveCycle.MassRamp
set_option maxHeartbeats 850000 in
def TerminalBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m

set_option maxHeartbeats 850000 in
def ExchangeBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop, Exchange s r p n e m

set_option maxHeartbeats 850000 in
theorem supply (ht : TerminalBound) (hx : ExchangeBound) : MassClosure.Supply := by
  filter_upwards [ht,hx,eventually_ge_atTop 100] with s h1 h2 hs
  have hh : 0 < s := by omega
  obtain ⟨r,p,c⟩ := MassFee.choose (K := K s) (by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) hh) hh)
  obtain ⟨n,e,hn,he⟩ := h1 r p c
  refine ⟨r,p,c,?_⟩
  apply ((h2 r p c n e hn).and_eventually (he.and (SlotTail.eventual hs c hn e))).mono
  exact fun _ h => h.2.2 h.2.1 h.1

end FiveCycle.SlotClosure
end

/- Upstream section TerminalClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalClosure

set_option maxHeartbeats 850000 in
theorem terminal : SlotClosure.TerminalBound := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  exact fun _ _ c => TerminalEstimate.terminal hs c

end FiveCycle.TerminalClosure
end

/- Upstream section FreezeClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.FreezeExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop,
      FreezeExchange.compare s p (denom s r p) n e m ≤ center s m / 128

set_option maxHeartbeats 850000 in
theorem exchange (h : Bound) : SlotClosure.ExchangeBound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (FreezeExchange.eventual hs p e hr
    (hr.trans_le hn))).mono
  intro m hh
  unfold SlotTail.Exchange
  linarith only [hh.1,(abs_le.mp hh.2).2]

end FiveCycle.FreezeClosure
end

/- Upstream section MarginClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.MarginExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      kept s p (denom s r p) n e d m ≤ 3 * center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : FreezeClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨d,h1,h2⟩ := ((h' r p c n e hn).and_eventually
    (MarginExchange.eventual hs p n e hr)).exists
  apply (h1.and_eventually h2).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

end FiveCycle.MarginClosure
end

/- Upstream section StairClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.StairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      value s p (denom s r p) n e d m ≤ center s m / 256

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarginClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  apply (hd.1.and_eventually (StairExchange.eventual hs hd.2 p n e hr)).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

end FiveCycle.StairClosure
end

/- Upstream section MarkClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.MarkExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P, Eligible s m J ε I P ∧
        value s p (denom s r p) n e d m I P ≤ center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : StairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ⟩ := hd.1
  obtain ⟨ε,he,hu⟩ := MarkExchange.eventual hs hd.2 p n e hr J
  apply ((hJ ε he).and_eventually hu).mono
  intro m hh
  obtain ⟨I,P,hI,hv⟩ := hh.1
  linarith only [hv,(abs_le.mp (hh.2 I P hI)).2]

end FiveCycle.MarkClosure
end

/- Upstream section TagClosure. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt

namespace FiveCycle.TagClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.TagExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Square s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarkClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hf⟩ := hd.1
  exact TagExchange.reduce hs hd.2 hJ hf

end FiveCycle.TagClosure
end

/- Upstream section PairClosure. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.PairClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.PairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Target s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : TagClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,?_⟩
  apply (hf.and_eventually (PairExchange.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end FiveCycle.PairClosure
end

/- Upstream section ArcClosure. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.ArcClosure

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.ArcExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : PairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcExchange.eventual hs hd.2 J hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end FiveCycle.ArcClosure
end

/- Upstream section ArcConclusion. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcConclusion

open Filter FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.ArcTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcTransfer.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end FiveCycle.ArcConclusion
end

/- Upstream section SignalClosure. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalClosure

open Filter FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.SignalTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcConclusion.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (SignalTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end FiveCycle.SignalClosure
end

/- Upstream section GramClosure. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramClosure

open Filter FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.GramTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : SignalClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (GramTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end FiveCycle.GramClosure
end

/- Upstream section SignedGoal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignedGoal

open Filter FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.ArcTask FiveCycle.SlotCut
open FiveCycle.StairGrid FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.TagChoice

set_option maxHeartbeats 850000 in
def Slot : Prop := ∀ (s d : ℕ), 100 ≤ s → 8 ≤ d → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m →
  let b := bits s m
  let w := W s m
  ∀ H A C : ℕ, 2^(b/d) ≤ H → H ≤ A → A < C → C ≤ 2*H → 2*H ≤ 2^b →
    SignedSlot.estimate b w H (Finset.Ioc A C) (ShiftTriangle.delta w (SlotPrice.C w))

set_option maxHeartbeats 850000 in
def Minor : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 16 ∣ J ∧ 1 ≤ J ∧ ∀ᶠ m : ℕ in atTop, PageRoot.Good s m →
        ∀ I P, Family J (bits s m) I P →
          SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y)
            s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (hsig : Slot) (hmin : Minor) : GramClosure.Bound := by
  filter_upwards [hmin,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  refine ⟨J,hJ,hpos,?_⟩
  have he := (hsig s d hs hd.2).and (hf.and ((PageWidth.eventual hs).and
    ((MarginScales.eventual hs hd.2).and
      ((StairExchange.grows hs).eventually (StairScale.eventual hd.2)))))
  apply ((PageRoot.frequent hs).and_eventually he).mono
  intro m hm I P hI i hi j hj y hy ha
  obtain ⟨hg,hs',hf',hw,hsc,ht⟩ := hm
  refine ⟨?_,hf' hg I P hI i hi j hj y hy ha⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hsc
  obtain ⟨hq,_,_,_⟩ := ht h1 h2
  obtain ⟨hl,hac,hr,_,_,_,hx,hH,hV,_⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have hv := (by positivity : 0 < (2:ℕ)^(b/d)).trans_le hV
  have hi' : 2^i ≤ 2^(b-1) := (Nat.le_mul_of_pos_right _ hv).trans hx
  have hb : 1 ≤ b := by omega
  have hh : 2*2^i ≤ (2:ℕ)^b := by
    refine (Nat.mul_le_mul_left 2 hi').trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hb]
  refine SignedSlot.reduce (by positivity) ?_ hw (hs' hg _ _ _ hH hl hac hr hh)
  intro u hu
  exact ((by positivity : (0:ℕ) < 2^i).trans_le hl).trans (Finset.mem_Ioc.mp hu).1

end FiveCycle.SignedGoal
end

/- Upstream section BalanceSlot. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceSlot

open Filter DirichletCharacter FiveCycle.SlotCut FiveCycle.BoxDyadic FiveCycle.BalancePack FiveCycle.BalancePoly
open FiveCycle.TwistTarget FiveCycle.PerronTime

set_option maxHeartbeats 850000 in
theorem slot (hband : Band) : SignedGoal.Slot := by
  intro s d hs hd
  let D := 10000*d
  have hD : 1 ≤ D := by unfold D; omega
  have ht := StairExchange.grows hs
  filter_upwards [hband s D hs hD,ht.eventually (PerronScale.eventual hd),
    ht.eventually PerronTime.eventual,ht.eventually BalanceMass.eventual,
    BalanceScale.eventual hs hd] with m hc hscale htime hrad hsize
  intro hgood
  let b := bits s m
  let w := W s m
  let v := index s m
  obtain ⟨hb,hδ,hδ',hH⟩ := hscale
  have hd₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hδ
  obtain ⟨r,hr,hw,hv,hfee,hlog,hlevel⟩ := hsize
  have hb₀ : v^4 ≤ b := (SlotCut.root s m _).mp le_rfl
  obtain ⟨a,ha,he⟩ := ShortSieve.uniform w (by omega) (PrimeMask.mask 1 w)
    (PrimeMask.prime 1 w) (fun _ hi => (PrimeMask.mem.mp hi).2.1) r hr
    PrimeModel.inv (fun _ hi => PrimeMask.limits hi)
  have h₁ : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    eq_one_iff_conductor_eq_one.mp rfl
  have hp := BalancePoly.poly a h₁ ha hw hv hb₀ rfl hd₀ hlog
  have hvb := (BalanceMoments.bounds a hv hb₀ rfl).1
  intro _ _ H A C hlow hha hac hch htop q hq hqb _ χ hχ k hk
  obtain ⟨hl,hh⟩ := hH H hlow
  obtain ⟨hwH,hm⟩ := hlevel H hlow
  have hA := BalancePoly.poly a hχ ha hw hv hb₀ rfl hd₀ hlog
  obtain ⟨hi,hsum⟩ := BalanceInput.input hb hδ hrad (nonneg a ha)
    hp (expands a _) hχ hA (expands a χ) (time b k)
  have he₀ : 0 ≤ ShortTail.fee r := by unfold ShortTail.fee; positivity
  have hdata := BalanceLocal.data a hb hw ha he he₀ hfee htop hvb hm hi hsum
  have hbox := BalanceStrip.box hb (hc hgood) hqb hχ hA hδ (htime k hk)
  exact PerronReplace.bound (g:=smooth a) (δ:=TwistPrice.width D b)
    (B:=fun z => BalanceStrip.series χ (BalancePoly.A a χ) (z-time b k*Complex.I))
    ⟨hdata,hbox,hb,Nat.zero_lt_of_lt hwH,htop,hδ,hδ',hl⟩ hh hwH hha hac hch

end FiveCycle.BalanceSlot
end

/- Upstream section WideGoal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideGoal

open Filter FiveCycle.WideLate FiveCycle.TwistPrice FiveCycle.TwistTarget
open FiveCycle.WideBlocks FiveCycle.WideDiff

set_option maxHeartbeats 850000 in
def Dyadic : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ z : ℂ, |z.re-1| ≤ 4*radius D b → |z.im|+3 ≤ (2:ℝ)^(2*b+3) →
    ∀ j : ℕ, start D b ≤ j → j ≤ 5*b → (2:ℝ)^j ≤ |z.im|^3 →
      ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^(u D b)

set_option maxHeartbeats 850000 in
private theorem final_price {b : ℕ} (hb : 64 ≤ b) :
    2*(b:ℝ)*Real.sqrt b + 1 + (b:ℝ)*Real.sqrt b + 16 ≤ (b:ℝ)^2 := by
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  have hs : Real.sqrt b ≤ (b:ℝ)/8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

set_option maxHeartbeats 850000 in
theorem wide (h : Dyadic) : Wide := by
  intro D hD
  filter_upwards [h D hD,WideLate.eventual hD] with b hdy ht
  obtain ⟨hb,hl,he,h5,hN,_,_,_,hr⟩ := ht
  obtain ⟨ha,hinit,hprice⟩ := WideFee.price hD hb hl he
  obtain ⟨h₁,h₂,hi,_,_⟩ := TwistPrice.size hD (by omega : 2 ≤ b) hl
  have hpos : 0 < radius D b := by unfold TwistPrice.scale at h₂; linarith
  intro q hq hq' χ hχ z hz hT hn
  have ht' : |z.im|+3 ≤ (2:ℝ)^(2*b+3) := by
    unfold height at hT
    rw [pow_add,pow_mul',show (2:ℝ)^3 = 8 by norm_num]
    have hu : 1 ≤ ((2:ℝ)^b)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨m,hm,hm',hcut,hbig⟩ :=
    WideCutoff.exists_index hb h5 (NeZero.pos q) hq' hN (abs_nonneg _) ht'
  have hu := WideBlocks.bound (χ:=χ) hb hm hm' hz hprice (fun j hj hj' =>
    hdy q hq' χ hχ z hz ht' j hj (by omega) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      hj'.le).trans (hbig (hj.trans_lt hj'))))
  have hone : χ ≠ 1 ∨ z ≠ 1 := hn.imp_right fun h' h'' => by
    rw [h'',sub_self,norm_zero] at h'
    exact hpos.not_ge h'
  have hP (h' : χ = 1) := WideShort.pole hb hm hz hpos hr hi
    (hn.resolve_left (not_not.mpr h')) hinit hbig
  refine (WideTail.bound hχ (hz.trans hr) hone hcut (by positivity) hP).trans ?_
  have hi' := WideShort.initial χ hb ha hz hinit
  linarith only [hu,hi',final_price hb]

end FiveCycle.WideGoal
end
