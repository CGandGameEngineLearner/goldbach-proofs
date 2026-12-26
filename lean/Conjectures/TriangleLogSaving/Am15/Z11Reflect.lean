import Conjectures.TriangleLogSaving.Am15.Z10Resources

section PartReflect
noncomputable section
namespace Many
open Osc
open Finset Complex
open scoped ComplexConjugate

lemma flipRay_raw {K : ℕ} (S : Spec K) (p : Ray) (r : ℕ) :
    S.raw (flipRay p) r = flipVec (S.raw p r) := by
  simp [Spec.raw,leg,flipRay_arrow,flipVec,Spec.arm,show (flipRay p).1 = p.1 from rfl]
  ring

variable {K : ℕ}

lemma cov_flip (g : Grid K) (f : ℕ → Vec) :
    actualCov g (fun r => flipVec (f r)) = flipCov (actualCov g f) := by
  unfold actualCov Grid.comb
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [flipCov];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,flipCov_add,ih,flipCov_smul]
    simp only [flipVec_covar]

lemma cov_minus (g : Grid K) (f h : ℕ → Vec) :
    actualCov g (f-h) = (actualCov g f+actualCov g h) -
      (actualCov g (f+h) - (actualCov g f+actualCov g h)) := by
  unfold actualCov
  rw [← g.comb_add,← g.comb_sub,← g.comb_sub]
  exact congrArg _ (funext fun r => covar_parallelogram _ _)

namespace Spec
variable (S : Spec K)
def leftCol (j : ℝ) (p : Ray) := S.col j (S.raw p)
def rightCol (j : ℝ) (p : Ray) := S.col j (S.rev p)
def V (j : ℝ) (p : Ray) := actualCov S.g (S.leftCol j p)
def U (j : ℝ) (p : Ray) := actualCov S.g (S.rightCol j p)
def pairV (j k : ℝ) (p q : Ray) := actualCov S.g (S.leftCol j p + S.rightCol k q)
def driftV (j k : ℝ) (p q : Ray) := S.pairV j k p q - (S.V j p + S.U k q)

lemma flip_left (j : ℝ) (p : Ray) (r : ℕ) :
    S.leftCol j (flipRay p) r = flipVec (S.leftCol j p r) := by
  simp [leftCol,col,flipRay_raw,flipVec]
lemma flip_pair_col (j k : ℝ) (p q : Ray) :
    S.leftCol j (flipRay p)+S.rightCol k q =
      fun r => flipVec ((S.leftCol j p-S.rightCol k q) r) := by
  ext1 r
  rw [Pi.add_apply,flip_left,Pi.sub_apply]
  simp [flipVec,leftCol,rightCol,col,rev,back,raw,leg,sub_eq_add_neg,add_comm]
lemma flip_V (j : ℝ) (p : Ray) :
    S.V j (flipRay p) = flipCov (S.V j p) := by
  rw [V,V,show S.leftCol j (flipRay p) = _ from funext (S.flip_left j p),cov_flip]

lemma flip_U (j : ℝ) (p : Ray) : flipCov (S.U j p) = S.U j p := by
  rw [U,← cov_flip]
  unfold actualCov
  apply congrArg S.g.comb
  ext1 r
  rw [flipVec_covar]
  simp [flipCov,covar,realGram,gram,rightCol,col,rev,back,raw,leg]

lemma flip_pairV (j k : ℝ) (p q : Ray) :
    S.pairV j k (flipRay p) q =
      flipCov (S.V j p + S.U k q - S.driftV j k p q) := by
  rw [pairV,flip_pair_col,cov_flip,cov_minus];rfl
end Spec
end Many
end
end PartReflect

section PartObserve
noncomputable section
namespace Many
open Osc
open Finset Complex
open PrimeRows (X coord)
open scoped ComplexConjugate

namespace Spec
variable {K : ℕ} (S : Spec K)
def alpha (j : ℝ) := (S.g.scale * (Real.sqrt (Real.log K))⁻¹) * (S.amp j)⁻¹
def dust (j : ℝ) (p : Ray) := view p (S.alpha j) (small K (Real.log K) (chart (Real.log K) S.c p.1))
def residue (j : ℝ) (p : Ray) (x : X K) :=
  S.dust j p + play S.g (S.leftCol j p) 1 0 + stream S.g S.g.left (S.leftCol j p) x +
    stream S.g S.g.right (S.leftCol j p) x
def subject := localF S.G K S.g.Q S.d (Real.log K) S.c
def scene (x y : X K) := S.subject (renew S.g.body x y)
def watch (j : ℝ) (p : Ray) (x y : X K) :=
  solo (arrow p*(S.alpha j*S.scene x y p.1)).re (S.alpha j*deriv (S.scene x y) p.1)

lemma play_view (j : ℝ) (p : Ray) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    play S.g (S.leftCol j p) r t = view p (S.alpha j)
      (fun k => row S.G K S.g.Q (Real.log K) S.d (chart (Real.log K) S.c p.1) k r t) := by
  have he : (costAt S.g r:ℂ)*((S.amp j:ℂ)⁻¹ * (Real.sqrt r:ℂ)) = S.alpha j := by
    simp only [costAt,alpha,ofReal_mul,ofReal_inv]
    have hp : (Real.sqrt r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    field_simp
  rw [play,leftCol,col,raw,← mul_smul,← mul_smul,mul_assoc,he,view_leg];rfl
end Spec
end Many
end
end PartObserve

section PartWatch
noncomputable section
namespace Many
open Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

lemma Grid.left_out (g : Grid K) {r : ℕ} (hr : r ∈ g.left) : r ∉ g.body :=
  fun hb => not_lt_of_ge (g.body_mem.mp hb).1 (mem_filter.mp hr).2
lemma Grid.right_out (g : Grid K) {r : ℕ} (hr : r ∈ g.right) : r ∉ g.body :=
  fun hb => not_le_of_gt (g.body_mem.mp hb).2.1 (mem_filter.mp hr).2

lemma Grid.renewed (g : Grid K) (f : ℕ → Vec) (x y : X K) :
    stream g (axes g.Q K) f (renew g.body x y) =
    stream g g.left f x + stream g g.right f x + stream g g.body f y := by
  rw [stream_sum,stream_sum,stream_sum,stream_sum,g.split]
  have he : ∀ r ∈ axes g.Q K, r ∉ g.body → coord (renew g.body x y) r = coord x r :=
    fun r hr => renew_out x y (g.body_sub.trans (axes_odd g.lo)) (axes_mem.mp hr).2.1
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun r hr => ?_
    rw [he r (g.left_sub hr) (g.left_out hr)]
  · refine sum_congr rfl fun r hr => ?_
    rw [he r (g.right_sub hr) (g.right_out hr)]
  refine sum_congr rfl fun r hr => ?_
  rw [renew_in x y hr]

namespace Spec
variable (S : Spec K)
lemma watch_eq (j : ℝ) {p : Ray} (hp : Site K S.c p.1) (x y : X K) :
    S.watch j p x y = S.residue j p x + stream S.g S.g.body (S.leftCol j p) y := by
  let z := chart (Real.log K) S.c p.1
  let a := (renew S.g.body x y)
  have hh : S.watch j p x y =
      view p (S.alpha j) (fun k => readout S.G K S.g.Q (Real.log K) S.d z k a) := by
    unfold watch scene subject
    rw [localF_der S.hg _ _ hp.touch.zone]
    rfl
  rw [hh]
  unfold a
  have hz : Zone K z := hp.touch.zone
  simp only [split_readout S.hg hz,total]
  rw [view_add,view_add]
  have hm : (∑ i ∈ axes S.g.Q K, view p (S.alpha j) (fun k =>
      row S.G K S.g.Q (Real.log K) S.d z k i (coord (renew S.g.body x y) i))) =
      stream S.g (axes S.g.Q K) (S.leftCol j p) (renew S.g.body x y) := by
    rw [stream_sum]
    exact sum_congr rfl fun r hr => (S.play_view j p (roughs_mem.mp (axes_sub hr)).1 _).symm
  rw [view_sum p _ _ (fun i k => row S.G K S.g.Q (Real.log K) S.d z k i (coord (renew S.g.body x y) i)),hm,S.g.renewed]
  rw [residue,S.play_view j p (r := 1) (by decide)]
  unfold dust z
  abel
end Spec
end Many
end
end PartWatch

section PartDual
noncomputable section
namespace Many
open Osc
open Complex MeasureTheory Finset
open scoped ComplexConjugate
open PrimeRows (X coord)

lemma dual_stream {K : ℕ} (S : Spec K) (j : ℝ) (p : Ray) (s : Finset ℕ) (x : X K) :
    stream S.g s (S.rightCol j p) x = dual (stream S.g s (S.leftCol j p) x) := by
  rw [stream_sum,stream_sum]
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [dual];rfl
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,dual_add,ih]
    congr 1
    simp only [play,Spec.rightCol,Spec.leftCol,Spec.col,Spec.rev,← back_smul,act_back]

lemma fold_stream {K : ℕ} (S : Spec K) (j k : ℝ) (p q : Ray) (s : Finset ℕ) (x : X K)
    (d e : Draw) :
    foldDraw (d+stream S.g s (S.leftCol j p) x) (e+stream S.g s (S.leftCol k q) x) =
      foldDraw d e + stream S.g s (S.leftCol j p+S.rightCol k q) x := by
  rw [foldDraw,foldDraw,stream_add,dual_add,dual_stream]
  abel



lemma bar_sum {K : ℕ} (g : Grid K) (f : ℕ → Vec) :
    actualCov g (fun r => back (f r)) = barCov (actualCov g f) := by
  unfold actualCov Grid.comb
  have hadd (x y : Cov) : barCov (x+y) = barCov x+barCov y := by simp [barCov,add_comm]
  have hs (c : ℝ) (x : Cov) : barCov (c • x) = c • barCov x := by simp [barCov]
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [barCov];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,hadd,ih,hs]
    simp only [bar_cov]

lemma Spec.U_eq {K : ℕ} (S : Spec K) (j : ℝ) (p : Ray) :
    S.U j p = barCov (S.V j p) := by
  rw [Spec.U,Spec.V,← bar_sum]
  exact congrArg _ (funext fun r => by simp [Spec.rightCol,Spec.leftCol,Spec.col,Spec.rev,back_smul])


lemma V_only {K : ℕ} (S : Spec K) (j : ℝ) (p : Ray) :
    (S.V j p).2.2 = 0 := by
  simp [Spec.V,actualCov,Grid.comb,Prod.snd_sum,Spec.leftCol,Spec.col,Spec.raw,leg,covar,gram,realGram]
end Many
end
end PartDual

section PartStatistics
noncomputable section
namespace Many
open Osc
open Complex MeasureTheory Finset Jet
open scoped ComplexConjugate
open PrimeRows (X coord)
variable {K : ℕ}

def response (g : Grid K) (f : ℕ → Vec) (d : Draw) :=
  (token d).dot (actual (law K) (stream g g.body f))
def answer (g : Grid K) (f : ℕ → Vec) (d : Draw) :=
  gaussian d (actualCov g f)
lemma response_eq (g : Grid K) (f : ℕ → Vec) (d : Draw) :
    response g f d = actual (law K) (fun y => d+stream g g.body f y) :=
  (token_avg (stream_ct _ _ _) d).symm

namespace Spec
variable (S : Spec K)
def avgNote (j : ℝ) (p : Ray) (x : X K) :=
  ∫ y, Osc.note (S.alpha j) (S.scene x y) p ∂law K
def avgTwo (j k : ℝ) (p q : Ray) (x : X K) :=
  ∫ y, Osc.note (S.alpha j) (S.scene x y) p * conj (Osc.note (S.alpha k) (S.scene x y) q) ∂law K
def bridge (j k : ℝ) (p q : Ray) (x : X K) :=
  foldDraw (S.residue j p x) (S.residue k q x)
def mainNote (j : ℝ) (p : Ray) (x : X K) :=
  (gaussian (S.residue j p x) (S.V j p)).l
def mainTwo (j k : ℝ) (p q : Ray) (x : X K) :=
  (gaussian (S.bridge j k p q x) (S.pairV j k p q)).m

lemma note_watch (j : ℝ) (p : Ray) (x y : X K) :
    Osc.note (S.alpha j) (S.scene x y) p = (token (S.watch j p x y)).l := by
  rw [Osc.note,osc,proj_formula];rfl

lemma avgNote_eq (j : ℝ) {p : Ray} (hp : Site K S.c p.1) (x : X K) :
    S.avgNote j p x = (response S.g (S.leftCol j p) (S.residue j p x)).l := by
  rw [response_eq,actual,avgJet,avgNote]
  simp only [note_watch,S.watch_eq _ hp]

lemma avgTwo_eq (j k : ℝ) {p q : Ray} (hp : Site K S.c p.1) (hq : Site K S.c q.1)
    (x : X K) : S.avgTwo j k p q x =
      (response S.g (S.leftCol j p + S.rightCol k q) (S.bridge j k p q x)).m := by
  rw [response_eq,actual,avgJet,avgTwo]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [note_watch,note_watch,← fold_token (S.watch j p x y) (S.watch k q x y) (by rfl) (by rfl),
    S.watch_eq _ hp,S.watch_eq _ hq,fold_stream]
  rfl

lemma residue_end (j : ℝ) (p : Ray) (x : X K) : (S.residue j p x).2.2 = 0 := by
  simp [residue,dust,view,solo,play,stream,draws,Prod.snd_sum,act,duo,leftCol,col,raw,leg,oscillate]

lemma main_split (j k : ℝ) (p q : Ray) (x : X K) :
    S.mainNote j p x * conj (S.mainNote k q x) =
      (gaussian (S.bridge j k p q x) (S.V j p + S.U k q)).m := by
  rw [U_eq,bridge,gaussian_split _ _ _ _ (S.residue_end ..) (S.residue_end ..)
    (V_only ..) (V_only ..)];rfl
end Spec
end Many
end
end PartStatistics
