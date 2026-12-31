import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part094
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P121
-- SPDX-License-Identifier: Apache-2.0

-- PShift
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.PShift.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P121 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.WorkshopVBc
open OAI.NumberTheory OAI.NumberTheory.RankCircuits NSA Pas Growth
variable{u:ParamV}{D:ActDataVBc u}{s:ℝ}
 (W:WorkshopVBc D s)
def shiftMat(D:ActDataVBc u)(s:ℝ):
  HMatrix (ProbeVBc u D.n s) (ProbeVBc u D.n s) D.K:=
 (by refine(imB1 (adB1 start D.n) _).pick ?_;exact(λR=>translate (D.arena.p.val:D.K) (kStdVBc u R.2 s)))
def shift:D.script.R:=
 mount D.script W.probe (shiftMat D s)
include W in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma decay(t:(fixed ℕ))(ht:band D.n s<=t):
   (by refine Pin21.pred (adB1 (adB1 start (qLog D.n D.arena.p (10*s*u.P))) t) ?_;exact λρ=>((D.arena.p.val:ℝ)⁻¹)^ρ.2<=Real.exp (-ρ.1.2)):=by
 have l:=W.pos;have r:0<(D.n:(fixed ℝ)):=Op.cast_pos D.large
 have j:qLog D.n D.arena.p (10*s*u.P)/D.n<std (20*s*u.P):=by
   have h:=((qLog_hasSt D.large D.arena.p (10*s*u.P)).lt (M3 (20*s*u.P))).mp
    (by nlinarith[PU l u.P_posBc])
   exact lt_of_not_ge (λhe=>h (.of_le he))
 rw[div_lt_iff₀ r] at j
 (revert j ht;refine(askSt (adB1 (adB1 (adB1 start (qLog D.n D.arena.p (10*s*u.P))) D.n) t) _).use ?_;rintro⟨⟨_,n⟩,t⟩ ht j)
 dsimp only at ht j ⊢;have k:20*s*(n:ℝ)<=(t:ℝ):=by simpa using(Nat.ceil_le.mp ht)
 have v:=D.arena.p.property.pos
 rw[Real.exp_neg,inv_pow,<-Real.exp_log (show 0<(D.arena.p.val:ℝ)^t by positivity),
   Real.log_pow]
 apply inv_anti₀ (Real.exp_pos _);rw[Real.exp_le_exp]
 refine le_trans j.le (le_trans (le_of_eq ?_) (mul_le_mul k D.arena.p_large u.P_posBc.le
   (Nat.cast_nonneg _)))
 ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma shift_good:W.shift.Good D.n:=by
 let c:=Real.log (D.arena.p.val*2)
 have h:1<=D.arena.p.val*(2:ℝ):=by
   have:1<(D.arena.p.val:ℝ):=by exact_mod_cast D.arena.p.property.one_lt
   linarith
 refine(W.gauge.good_of W.shift (c:=c) (Real.log_nonneg h) ?_ ?_ c9).1
 · change Op.Bdd (mount D.script W.probe _) (std c*u.kBc D.n s)
   rw[I6,Op.inflate_bdd]
   (refine(askSt (adB1 start D.n) _).use ?_;rintro⟨_,n⟩)
   intro i j g v
   classical
   dsimp only
   erw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
   split
   · refine(translate_arch v _ i j).trans (le_of_eq ?_)
     rw[WU c,Real.exp_nat_mul];unfold c;rw[Real.exp_log (one_pos.trans_le h)]
   ·simp[Real.exp_nonneg]
 · rw[shift,I6,Op.inflate_integral]
   (refine(askSt (adB1 start D.n) _).use ?_;intro _)
   intro i j g
   classical
   dsimp only
   erw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
   split
   ·exact translate_integral (isIntegral_natCast _) i j
   ·exact isIntegral_zero
variable(v:FinEmb D.K D.arena.p)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma translate_locally{S K:Type}[Field K]{p:Nat.Primes}(w:FinEmb K p)[f:Fintype S][d:DecidableEq S](M:Matrix S S K)(h:IsUnit M/\LocalBoth w M):
  ∀f':Fintype S, ∀d':DecidableEq S,letI:=f';letI:=d';IsUnit M/\LocalBoth w M:=by
 intro f' d';cases Subsingleton.elim f f';cases Subsingleton.elim d d';exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma shift_robust:o5 v W.shift:=by
 apply qXO
 (refine(askSt (adB1 start D.n) _).use ?_;rintro⟨_,n⟩)
 refine translate_locally v (translate (D.arena.p.val:D.K) (kStdVBc u n s)) ?_
 refine⟨translate_unit ..,λi j=>finEmb_norm_le_one v
  ⟨_,translate_integral (isIntegral_natCast _) i j⟩, ?_⟩
 intro i j
 have e(x:D.K) (k):Ring.inverse (translate x k)=translate (-x) k:=by
  apply(translate_unit x k).mul_left_cancel;rw[Ring.mul_inverse_cancel _ (translate_unit ..),translate_inverse]
 rw[e];exact finEmb_norm_le_one v ⟨_,translate_integral (isIntegral_natCast _).neg i j⟩
include W in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma divAt_decay{X:D.script.R}
   (h:∀i j g,X.coeff i j g≠0->∃t:(fixed ℕ),band D.n s<=t ∧
    Op.vn v (X.coeff i j g)<=(by refine(imB1 (adB1 start t) _).pick ?_;exact(λR=>((D.arena.p.val:ℝ)⁻¹)^R.2))):
   X.DivAt D.n v (10*s*u.P):=by
 refine Op.divAt_iff.mpr (λi j g=> ?_)
 by_cases hz:X.coeff i j g=0
 · rw[hz]
   (refine(askSt (adB1 start (qLog D.n D.arena.p (10*s*u.P))) _).use ?_;rintro⟨_,n⟩)
   simp[Real.exp_nonneg]
 obtain⟨t,r,k⟩:=h i j g hz;have l:=W.decay t r
 (revert k l;refine(askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start (qLog D.n D.arena.p (10*s*u.P))) t) D.S) X) i) j) g) _).use ?_;rintro _ k l)
 exact k.trans l
private def narrowMat(D:ActDataVBc u)(s:ℝ):
  HMatrix (ProbeVBc u D.n s) (ProbeVBc u D.n s) D.K:=
 (by refine(imB1 (adB1 start D.n) _).pick ?_;exact(λR=>Matrix.of λi j=>if i.val<=j.val + ⌈20*s*R.2⌉₊ then translate (D.arena.p.val:D.K) (kStdVBc u R.2 s) i j else 0))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma narrow_upper{k:ℕ}(b:ℕ)(i j:Fin k)
   (h:(translate (D.arena.p.val:D.K) k-Matrix.of λx y=>
    if x.val<=y.val+b then translate (D.arena.p.val:D.K) k x y else 0) i j≠0):
   ∃t,b<=t /\ ‖v ((translate (D.arena.p.val:D.K) k-Matrix.of λx y=>
    if x.val<=y.val+b then translate (D.arena.p.val:D.K) k x y else 0) i j)‖ ≤
    ((D.arena.p.val:ℝ)⁻¹)^t:=by
 simp only[Matrix.sub_apply,Matrix.of_apply] at h ⊢
 split_ifs at h ⊢
 ·exact(h (sub_self _)).elim
 · rw[sub_zero]
   exact⟨i.val-j.val,by omega,translate_small v i j⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma shift_narrow:
  (W.shift-mount D.script W.probe (narrowMat D s)).DivAt D.n v (10*s*u.P):=by
 rw[shift,<-map_sub];refine W.divAt_decay v (λi j g h=> ?_);have k:=IG h;rw[k] at h ⊢
 generalize W.probe i=a,W.probe j=b at *
 (revert h;refine(askSt (adB1 (adB1 (adB1 start D.n) a) b) _).use ?_;rintro⟨⟨⟨_,n⟩,a⟩,b⟩ h)
 dsimp only at h ⊢;norm_num only[Nat.cast_ofNat] at h ⊢;exact narrow_upper (D:=D) v ⌈20*s*(n:ℝ)⌉₊ a b h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3800000 in
lemma shift_translate:TranslateVBc W v W.shift:=by
 have j:W.shift.Pure:=c9;obtain⟨s,k⟩:=W.shift_robust v
 refine⟨⟨⟨_,rfl⟩,j,W.shift_good.rat,s⟩,j.inverse,k,_,?_,c9,
   W.shift_narrow v,λx y g h=> ?_⟩
 · have l:=(W.shift_narrow v).integralAt (mul_nonneg
    (mul_nonneg (by norm_num) W.pos.le) u.P_posBc.le)
   exact⟨c9.supp,by simpa using k.1.integral.sub l⟩
 · rw[IG h] at h
   generalize W.probe x=a,W.probe y=b at h ⊢
   (revert h;refine(askSt (adB1 (adB1 (adB1 start D.n) a) b) _).use ?_;rintro _ h)
   exact of_not_not (λe=>h (by dsimp only;erw [Matrix.of_apply,ite_eq_right e]))
end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

-- Charges
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Pricing, ShaAV.SF.Jets.Drive.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
noncomputable section

namespace OAI.NumberTheory.RFS.Jets

variable {u : ParamV} {M : Type}

def shareVBc (u : ParamV) (s : ℝ) : u.IndexBc → ℝ
  | none => s * u.X ^ 38
  | some _ => s / u.capBc

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma charge_limitBc {s : ℝ} (hs : 0 < s)
    (i : u.IndexBc) {j n : ℝ} (hle : j ≤ 2 * (n * u.jScaleBc s i)) (hn : 0 ≤ n) :
    j * Raw.charge u i ≤ n * shareVBc u s i := by
  have hp := u.P_posBc
  have hx := u.X_posBc
  have hD : 0 < (u.D : ℝ) := by rw [u.D_realBc]; positivity
  cases i
  · simp only [Raw.charge, shareVBc, ParamV.jScaleBc] at *
    have tiny : 2 * u.L ^ 5 ≤ u.X ^ 5 :=
      ((u.coefLNBc (i := 5) (j := 6) (by decide) (by norm_num)).trans (u.LpowXBc (by norm_num))).trans
        (le_self_pow₀ u.X0Bc (by decide))
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_
    have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tiny (pow_pos hx 33).le) (mul_nonneg hn hs.le)
    convert bound using 1 <;> ring
  · simp only [Raw.charge, shareVBc, ParamV.jScaleBc] at *
    rw [u.cap_realBc]
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans ?_
    rw [pow_add]
    have hb : 2 * u.P ^ Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A ≤ u.P ^ (200 * Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A) :=
      u.coefPBc (by decide) (by norm_num)
    field_simp
    rw [mul_comm (2:ℝ) n, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hn

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma total_chargeBc {s : ℝ} (hs : 0 < s) :
    s * u.X ^ 38 + (u.capBc : ℝ) * (s / u.capBc) + 0 ≤ s * u.X ^ 39 := by
  have hc : (u.capBc : ℝ) ≠ 0 := by rw [u.cap_realBc]; exact (pow_pos u.P_posBc _).ne'
  rw [add_zero, mul_div_cancel₀ _ hc]
  have h : u.X ^ 38 + 1 ≤ u.X ^ 39 := by
    linarith only [one_le_pow₀ u.X0Bc (n := 38),
      u.coefXBc (i := 38) (j := 39) (c := 2) (by decide) (by norm_num)]
  simpa [mul_add] using mul_le_mul_of_nonneg_left h hs.le

end OAI.NumberTheory.RFS.Jets
end
end

-- Pricing
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Pricing.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P117 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type}

namespace WorkshopVBc

variable {D : ActDataVBc u} {s : ℝ}

variable (W : WorkshopVBc D s) (F : Raw.Factory D.arena) (l : LayoutVBc u M) (S : SwitchV D.arena M)
  (i : u.IndexBc)

include W in
set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma js : Sized D.n (u.jBc D.n s i) (u.jScaleBc s i) :=
  u.j_sizedBc D.large W.pos i
include W in
set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma ks : Sized D.n (u.kBc D.n s) (s * u.L^2) :=
  u.k_sizedBc D.large W.pos

include W in
set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma coarse(c:ℝ):
  (Grow 2 (((↑(u.jBc D.n s i+u.kBc D.n s):(fixed ℝ))*std c)) ((D.n:(fixed ℝ)))):=by
 rw[show (↑(u.jBc D.n s i+u.kBc D.n s):(fixed ℝ))=u.jBc D.n s i+(u.kBc D.n s:(fixed ℝ)) by (refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩);simp]
 simpa only [mul_one] using((W.js i).bdd.add W.ks.bdd).mul (trop_std c).1
set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma both_fst : hpSub (W.both i) hpFst = W.station i := hpPair_fst _

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_pure (P a) : (W.raw F i P a).Pure := by rw [raw_mount]; exact c9

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_on (P a) : OnPort (W.both i) (W.raw F i P a) := ⟨_,rfl⟩

variable {P : D.arena.Zone} (hp : (F.table i).Site P)

include hp

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_rat (a) : (W.raw F i P a).Rat D.n := by
  obtain ⟨c,hc⟩ := (F.table i).forward_tag hp a
  rw [raw_mount,I6]
  apply D7.rat _ (W.coarse i c)
  have hj := W.late i hc
  (revert hj; refine (askSt (adB1 start D.n) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨_,n⟩ hj)
  have ht := hj (kStdVBc u n s)
  rw [← Nat.cast_add] at ht
  exact Conjectures.Bsd.WorldIndexBc.tag (K:=D.K) ht

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma term_rat (a) : (W.term F l S i P a).Rat D.n :=
  ((W.bend_inv_good l S i).rat.mul (W.raw_rat F i hp a)).mul (W.bend_good l S i).rat

omit hp in
def shaft (P : D.arena.Zone) :
    HMatrix (StationVBc u D.n s i) (StationVBc u D.n s i) D.K :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => (F.table i).stem P (jStdVBc u ρ.2 s i)))

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_center :
    W.raw F i P (F.quietBc i) = mount D.script (W.station i) (shaft F i P) := by
  have e : rawMat (s := s) F i P (F.quietBc i) = hpInflate hpFst (shaft F i P) := by
    have hj := W.late i (F.table i).runs
    (revert hj; refine (askSt (adB1 start D.n) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨_,n⟩ hj)
    ext x y : 2
    rw [Conjectures.Bsd.ShaAvJetsComplete.Raw.Factory.quietBc,hj.forward_still hp]
    dsimp only [Port.infM,Port.vary]
    erw [Matrix.of_apply]
    rcases x with ⟨x,r⟩; rcases y with ⟨y,t⟩
    simp [Port.Fiber,Port.fst]
    by_cases h : r = t
    · subst t; rw [ite_eq_left rfl]; symm; apply ite_eq_left; rfl
    · rw [ite_eq_right h]
      symm
      apply ite_eq_right
      intro e
      exact h (congrArg Prod.snd e)
  rw [raw_mount,e,
    I6, ← Op.inflate_ofMatrix, ← Op.inflate_subport, both_fst,I6]

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_station : OnPort (W.station i) (W.raw F i P (F.quietBc i)) := by
  exact ⟨Op.ofMatrix (shaft (s:=s) F i P),(W.raw_center F i hp).symm⟩

omit hp

private lemma stem_one_indep {A K : Type} [Field K] (m : Matrix A A K) [d:DecidableEq A]
    (h : m = 1) : ∀ d' : DecidableEq A, letI := d'; m = 1 := by
  intro d'
  cases Subsingleton.elim d d'
  exact h

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma term_zero : W.term F l S i 0 (F.quietBc i) = 1 := by
  have H : shaft (s := s) F i 0 = 1 := by
    have hj := W.late i (F.table i).runs
    revert hj
    refine (askSt (adB1 (adB1 start D.n) (idxDec (I:=StationVBc u D.n s i))) _).use ?_
    dsimp only [askSt,imB1]
    rintro ⟨⟨_,n⟩,d⟩ hj
    exact stem_one_indep _ hj.stem_zero d
  rw [term,W.raw_center F i (P:=0) (F.table i).zero,H,map_one,mul_one]
  exact Ring.inverse_mul_cancel _ (W.bend_unit ..)

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma raw_clears (σ : D.script.Br) :
    Clears D.n (shareVBc u s i) (W.raw F i (S.z i σ) (F.quietBc i)) := by
  have hz := F.site_zBc S i σ
  rw [W.raw_center F i hz,I6]
  apply D7.clears
  have hj := W.late i (F.table i).runs
  have he := (W.js i).upper
  (revert he; revert hj; refine (askSt (adB1 start D.n) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨_,n⟩ hj he)
  exact (Conjectures.Bsd.WorldIndexBc.tag (hj.stem_tag S i rfl σ)).mono (charge_limitBc W.pos i he (Nat.cast_nonneg _))

set_option maxRecDepth 29000 in
set_option maxHeartbeats 760000 in
lemma term_clears (σ : D.script.Br) :
    Clears D.n (shareVBc u s i) (W.term F l S i (S.z i σ) (F.quietBc i)) := by
  rw [term,bend_eq,Arch.FrameVBc.bend_inverse]
  have H g : Clears D.n 0 ((W.hubFrame i).bend g) :=
    Clears.free (Arch.FrameVBc.bend_good ..) (Arch.FrameVBc.bend_cost ..)
  exact (((H _).mul (W.raw_clears F S i σ)).mul (H _)).mono (by simp)

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end
