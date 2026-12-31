import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part035
-- SPDX-License-Identifier: Apache-2.0

-- Effort
section
/- SPDX-License-Identifier: Apache-2.0
A finite cost estimate used in the triangular flow argument.
The exponent comparison is separated from the operator inequalities. -/

noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
namespace OAI.NumberTheory.RFS.Arch
variable (u : ParamV) {s : ℝ} {n j : ℕ}

set_option maxRecDepth 20000 in
lemma effort_nonnegVBc (hs : 0 < s) : 0 ≤ fundVBc u s * blurVBc u :=
  by
    unfold fundVBc blurVBc
    have hh := u.L_posBc
    have h := u.P_posBc
    positivity

private lemma effort_numV {P Q D L s n : ℝ} (hQ : 0 < Q)
    (hD : 0 < D) (hL : 1 ≤ L) (hs : 0 < s) (hn : 0 < n)
    (hh : 4 * P * Q ≤ D^2) :
    (2 * (n * (s * P / D^2))) * L^2 ≤ n * (s * L^4) * (1/Q) / 2 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  field_simp
  nlinarith only [hh, mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 2)) (sq_nonneg D)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1400000 in
lemma effortVBc (hs : 0 < s) (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * (s*u.P^Param.C/(u.D:ℝ)^2))) :
    (j : ℝ) * u.L^2 ≤ n * fundVBc u s * blurVBc u / 2 := by
  refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans ?_
  unfold fundVBc blurVBc
  refine effort_numV ?_ ?_ u.L0Bc hs hn ?_
  · have hp := u.P_posBc
    positivity
  · exact_mod_cast u.D_posBc
  rw [u.D_realBc, ← pow_mul, mul_assoc, ← pow_add]
  exact u.coefPBc (by decide) (by norm_num)

end OAI.NumberTheory.RFS.Arch
end
end

-- BucketCosts
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Flow.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
noncomputable section
namespace OAI.NumberTheory.RFS.Arch
open Param

def depthVBc (u : ParamV) (s : ℝ) (i : Fin (rowsVBc u)) := fundVBc u s * tilt _ i

variable {u : ParamV} {s : ℝ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
lemma depth_antiVBc (hs : 0 < s) : Antitone (depthVBc u s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (tilt_strictAnti.antitone h) (fund_posVBc _ hs).le

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
private lemma priceLineV {j k n L B D R Y : ℝ}
    (hs : 0 < s) (hk' : 0 < k) (hn : 0 < n) (hb : 0 < B) (hr : 0 ≤ D)
    (hj' : j*L^2 ≤ n*(s*L^4)*B/2)
    (hk : k ≤ 2*(n*(s*L^2))) (hsmall : R ≤ B/2)
    (hdiff : r0*Y/k ≤ D+R) :
    (j+Y)*L^2 ≤ n*((s*L^4)*D+(s*L^4)*B) := by
  have hr0 : 0 < r0 := by norm_num [r0,C0]
  have hb' : Y ≤ (D+B/2)*(n*(s*L^2)) := by
    calc
      _ ≤ ((D+R)*k)/r0 := by
        rw [le_div_iff₀ hr0, mul_comm Y]
        exact (div_le_iff₀ hk').mp hdiff
      _ ≤ _ := by
        rw [mul_div_assoc]
        refine mul_le_mul (add_le_add_right hsmall _) ?_ (by positivity) (add_nonneg hr (by positivity))
        rw [div_le_iff₀ hr0, mul_comm _ r0]
        exact hk.trans (mul_le_mul_of_nonneg_right (by norm_num [r0,C0]) (by positivity))
  rw [add_mul]
  refine (add_le_add hj' (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
lemma priceVBc (hs : 0 < s) {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * (s*u.P^Param.C/(u.D:ℝ)^2)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depthVBc u s (bucketStd (rowsVBc u) k x) - depthVBc u s (bucketStd (rowsVBc u) k y) +
        fundVBc u s * blurVBc u) := by
  let R (z : Fin k) := tilt _ (bucketStd (rowsVBc u) k z)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rowsVBc u := by
    rw [mul_sub, sub_div]
    linear_combination
        (bucketStd_tilt_bounds (rowsVBc u) x).1 + (bucketStd_tilt_bounds (rowsVBc u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
  rw [depthVBc,depthVBc,← mul_sub]
  change _ ≤ (n : ℝ) * (fundVBc u s * (R x - R y) + _)
  rw [add_sub_assoc]
  exact priceLineV hs hk' hn (by have hp := u.P_posBc; unfold blurVBc; positivity) hr
    (effortVBc u hs hn hj) hk (rows_blurVBc u) hdiff

end OAI.NumberTheory.RFS.Arch
end
end

-- Flow
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Flow.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
/- Explicit internal transfer adapted from the Apache-2.0 proof in
CGandGameEngineLearner/goldbach-proofs, HilbertRationalRankAlgorithm.P104. -/
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.RFS

open Arch Jets Op

namespace Arch

variable {D : Script} {ι : Type} [LinearOrder ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
private lemma flow_of_coeffV {b : Arr (D.S) (fixed ι)} {a : ι → ℝ} {δ : ℝ} {A : D.R}
    (ha : Antitone a) (hδ : 0 ≤ δ) (hA : A.Good D.n)
    (h : ∀ i j x y g, b x = std i → b y = std j → A.coeff x y g ≠ 0 →
        i ≤ j ∧ Op.archBdd (A.coeff x y g) (D.n * std (a i - a j + δ))) :
    Flow b a δ A where
  good := hA
  zero hij := block_zero _ _ _ _ fun x y g hx hy =>
    of_not_not fun he => hij.not_ge (h _ _ x y g hx hy he).1

  cost {i j} hij := by
    have hg : (block b i * A * block b j).Good D.n :=
      ((good_block ..).mul hA).mul (good_block ..)
    have hb : (block b i * A * block b j).Bdd (D.n * std (a i - a j + δ)) := by
      have hz (r : (fixed ℝ)) : Op.archBdd (0 : Hy D.K) r := by
        (refine (askSt (adB1 start r) _).use ?_; rintro ⟨_,r⟩); simp [Real.exp_nonneg]
      rw [Op.bdd_iff]
      intro x y g
      rw [coeff_mul_block, coeff_block_mul]
      split_ifs with hy hx
      · by_cases he : A.coeff x y g = 0
        · rw [he]; exact hz _
        exact (h _ _ x y g hx hy he).2
      · exact hz _
      · exact hz _
    refine (hb.good hg.supp hg.integral ?_ (add_nonneg (sub_nonneg.mpr (ha hij)) hδ)).2
    rw [mul_comm, mul_div_cancel_right₀ _ (cast_pos D.fits.large).ne']
    exact HasSt.of_std _

end Arch
namespace Jets.WorkshopVBc

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    (W : WorkshopVBc D s) (J : ArchKitVBc D.arena) (i : Fin u.capBc) (axis : Fin u.dim)

def coarseProbe : Arr (D.S) (fixed (Fin (rowsVBc u))) :=
  icomp (bucket (rowsVBc u) _) (hpGet W.probe)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
private lemma passCostV {m:ℕ} [NeZero m] (N Q K:fixed ℕ) (X Y:HFin K)
  (Z:Hy D.K) (a b:Fin m) (r e L:ℝ) (F:Fin m->Fin m->ℝ)
  (pr:∀ {n j k:ℕ},0<(n:ℝ)->(j:ℝ)<=2*(n*r) →
   (k:ℝ)<=2*(n*e) -> ∀ {x y:Fin k},x<=y →
   (j+(y.val:ℝ) - x.val)*L<=n*F (bucketStd m k x) (bucketStd m k y))
  (ht:hval X<=hval Y)
  (hb:Op.archBdd Z (((Q:fixed ℝ)+hval Y - hval X)*std L))
  (hx:bucket m K X=std a) (hy:bucket m K Y=std b)
  (hj:(Q:fixed ℝ)<=2*(N*std r))
  (hk:(K:fixed ℝ)<=2*(N*std e))
  (hn:0<(N:fixed ℝ)):
  a<=b/\Op.archBdd Z (N*std (F a b)):=by
 rw [Arch.wP (a<=b)]
 revert ht hb hx hy hj hk hn
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start N) K) Q) X) Y) Z) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,n⟩,k⟩,j⟩,X⟩,Y⟩,Z⟩ ht hb hx hy hj hk hn
 rw [← hx, <- hy]
 refine ⟨bucketStd_mono ht,λv=>(hb v).trans (Real.exp_le_exp.mpr ?_)⟩
 norm_num at hj hk
 exact pr hn hj hk ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
private lemma raw_flow_bound (a b : Fin (rowsVBc u)) (x y : D.S) (g : Hy Gate)
    (hx : W.coarseProbe x = std a) (hy : W.coarseProbe y = std b)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    a ≤ b ∧ Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (D.n * std (depthVBc u s a - depthVBc u s b + fundVBc u s * blurVBc u)) := by
  obtain ⟨ht,hb⟩ := W.frameO_band J i axis x y g h
  clear h
  have hj := (u.j_sizedBc D.large W.pos (some i)).upper
  have hk := (u.k_sizedBc D.large W.pos).upper
  have hn := Op.cast_pos D.large
  unfold coarseProbe at hx hy
  rw [icomp_apply] at hx hy
  exact passCostV (D := D) D.n (u.jBc D.n s (some i)) (u.kBc D.n s)
    (W.probe x) (W.probe y) ((W.frameO J i axis).raw.coeff x y g)
    a b (s*u.P^Param.C/(u.D:ℝ)^2) (s*u.L^2) (u.L^2)
    (fun a b => depthVBc u s a - depthVBc u s b + fundVBc u s * blurVBc u)
    (fun {_ _ _} hn hj hk {_ _} h => priceVBc W.pos hn hj hk h) ht hb hx hy hj hk hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
lemma frameO_flow :
    Flow (D := D.script) W.coarseProbe (depthVBc u s) (fundVBc u s * blurVBc u) (W.frameO J i axis).raw :=
  flow_of_coeffV (depth_antiVBc W.pos) (effort_nonnegVBc u W.pos) (W.frameO_valid J i axis).good
    (W.raw_flow_bound J i axis)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
lemma testO_flow {M : Type} (l : LayoutVBc u M) (β : M → ℤ) :
    Flow (D:=D.script) W.coarseProbe (depthVBc u s) (fundVBc u s * blurVBc u) (W.testO J l i β axis) := by
  refine flow_of_coeffV (depth_antiVBc W.pos) (effort_nonnegVBc u W.pos) (W.testO_good ..) ?_
  intro a b x y g hx hy
  rw [testO_eq, FrameVBc.coeff_test]
  exact W.raw_flow_bound J i axis _ _ _ _ _ hx hy

end Jets.WorkshopVBc
end OAI.NumberTheory.RFS
end
end
