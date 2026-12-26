import Conjectures.TriangleLogSaving.Br01.Z30BalancePrice
import Conjectures.TriangleLogSaving.Br01.Z31Assemble

section PartObserve
noncomputable section
namespace Osc
open Finset Complex
open PrimeRows (X coord)
open scoped ComplexConjugate

def view (p : Ray) (a : ℝ) (u : Bool → ℂ) :=
  solo (arrow p*(a*u false)).re (a*u true)
lemma view_add (p : Ray) (a : ℝ) (u v : Bool → ℂ) :
    view p a (fun k => u k+v k) = view p a u+view p a v := by
  simp [view,solo,mul_add]

lemma view_sum (p : Ray) (a : ℝ) (s : Finset ℕ) (u : ℕ → Bool → ℂ) :
    view p a (fun k => ∑ i ∈ s, u i k) = ∑ i ∈ s, view p a (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [view,solo]
  | insert r t hr ih => simp only [sum_insert hr,view_add,ih]

lemma view_leg (p : Ray) (a t : ℝ) (A B : Bool → ℂ) :
    act ((a:ℂ) • leg p A B) t = view p a (fun k => oscillate (A k) (B k) t) := by
  rw [act_scale]
  simp only [act,duo,leg,view,solo,Prod.smul_mk,Prod.fst_zero,Prod.snd_zero,map_zero,smul_zero,
    smul_eq_mul,Complex.real_smul,oscillate,starRingEnd_self_apply,zero_mul,add_zero]
  have h (x y w : ℂ) : ((x+conj y)*w).re = (x*w+y*conj w).re := by simp;ring
  rw [h,← re_ofReal_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> try ring

lemma view_norm (p : Ray) (a : ℝ) {B : ℝ} {u : Bool → ℂ} (hu : ∀ k, ‖u k‖ ≤ B) :
    ‖view p a u‖ ≤ Spec.loadRow p*(|a| * B) := by
  have hh := (norm_nonneg _).trans (hu false)
  have hn := mul_nonneg (abs_nonneg a) hh
  have he : 1 ≤ Spec.loadRow p := by unfold Spec.loadRow;linarith [norm_nonneg (arrow p)]
  have hf : ‖(a:ℂ)‖ ≤ |a| := by simp
  simp only [view,solo,Prod.norm_def,max_le_iff,norm_zero]
  exact ⟨(abs_re_le_norm _).trans (Jet.bound_mul (show ‖arrow p‖ ≤ Spec.loadRow p by
    unfold Spec.loadRow;linarith [norm_nonneg (arrow p)]) (Jet.bound_mul hf (hu _))),
    (Jet.bound_mul hf (hu _)).trans (le_mul_of_one_le_left hn he),
    mul_nonneg (zero_le_one.trans he) hn⟩

namespace Spec
variable {K : ℕ} (S : Spec K)
def alpha (j : ℝ) := (Real.sqrt (Real.log K))⁻¹ * (S.amp j)⁻¹
def dust (j : ℝ) (p : Ray) := view p (S.alpha j) (small K (Real.log K) (chart (Real.log K) S.c p.1))
def residue (j : ℝ) (p : Ray) (x : X K) :=
  S.dust j p + play K (S.leftCol j p) 1 0 + stream K S.g.left (S.leftCol j p) x +
    stream K S.g.right (S.leftCol j p) x
def scene (x y : X K) := held S.G K (tune S.u) S.c (fun _ => S.b) (renew S.g.body x y)
def watch (j : ℝ) (p : Ray) (x y : X K) :=
  solo (arrow p*(S.alpha j*S.scene x y p.1)).re (S.alpha j*deriv (S.scene x y) p.1)

lemma play_view (j : ℝ) (p : Ray) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    play K (S.leftCol j p) r t = view p (S.alpha j)
      (fun k => row S.G K (Real.log K) (tune S.u) S.b (chart (Real.log K) S.c p.1) k r t) := by
  have he : (costAt K r:ℂ)*((S.amp j:ℂ)⁻¹ * (Real.sqrt r:ℂ)) = S.alpha j := by
    rw [costAt,alpha,ofReal_mul,ofReal_mul,ofReal_inv,ofReal_inv,ofReal_inv]
    have hp : (Real.sqrt r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    field_simp
  rw [play,leftCol,col,raw,← mul_smul,← mul_smul,mul_assoc,he,view_leg];rfl
end Spec
end Osc
end
end PartObserve

section PartWatch
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

lemma Grid.left_out (g : Grid K) {r : ℕ} (hr : r ∈ g.left) : r ∉ g.body :=
  fun hb => not_lt_of_ge (g.body_mem.mp hb).1 (mem_filter.mp hr).2
lemma Grid.right_out (g : Grid K) {r : ℕ} (hr : r ∈ g.right) : r ∉ g.body :=
  fun hb => not_le_of_gt (g.body_mem.mp hb).2.1 (mem_filter.mp hr).2

lemma Grid.renewed (g : Grid K) (f : ℕ → Vec) (x y : X K) :
    stream K (axes K) f (renew g.body x y) =
    stream K g.left f x + stream K g.right f x + stream K g.body f y := by
  rw [stream_sum,stream_sum,stream_sum,stream_sum,g.split]
  have he : ∀ r ∈ axes K, r ∉ g.body → coord (renew g.body x y) r = coord x r :=
    fun r hr => renew_out x y (g.body_sub.trans axes_sub) (axes_mem.mp hr).2.1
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
    S.watch j p x y = S.residue j p x + stream K S.g.body (S.leftCol j p) y := by
  let z := chart (Real.log K) S.c p.1
  let a := lock (fun _ => S.b) (renew S.g.body x y)
  have hh : S.watch j p x y =
      view p (S.alpha j) (fun k => readout S.G K (Real.log K) (tune S.u) z k a) := by
    unfold watch scene held model
    rw [localF_der S.hg _ _ hp.touch.zone]
    rfl
  rw [hh]
  unfold a lock
  have hz : Zone K z := hp.touch.zone
  simp only [renew_readout S.hg hz,
    show coord (fun _ : Fin (K+1) => S.b) 2 = S.b from rfl,total]
  rw [view_add,view_add]
  have hm : (∑ i ∈ axes K, view p (S.alpha j) (fun k =>
      row S.G K (Real.log K) (tune S.u) S.b z k i (coord (renew S.g.body x y) i))) =
      stream K (axes K) (S.leftCol j p) (renew S.g.body x y) := by
    rw [stream_sum]
    exact sum_congr rfl fun r hr => (S.play_view j p (odds_mem.mp (axes_sub hr)).1 _).symm
  rw [view_sum p _ _ (fun i k => row S.G K (Real.log K) (tune S.u)
    S.b z k i (coord (renew S.g.body x y) i)),hm,S.g.renewed]
  rw [residue,S.play_view j p (r := 1) (by decide)]
  unfold dust z
  abel
end Spec
end Osc
end
end PartWatch

section PartDual
noncomputable section
namespace Osc
open Complex MeasureTheory Finset
open scoped ComplexConjugate
open PrimeRows (X coord)

def dual (d : Draw) : Draw := (-d.1,conj d.2.2,conj d.2.1)
def foldDraw (d e : Draw) := d+dual e

lemma dual_add (d e : Draw) : dual (d+e) = dual d + dual e := by
  simp [dual,add_comm]
lemma act_back (x : Vec) (t : ℝ) : act (back x) t = dual (act x t) := by
  simp [act,back,dual,duo]

lemma fold_token (d e : Draw) (hd : d.2.2 = 0) (he : e.2.2 = 0) :
    (token (foldDraw d e)).m = (token d).l * conj (token e).l := by
  simp [token,foldDraw,dual,hd,he,cis_add,cis_neg];ring

lemma token_avg {K : ℕ} {u : X K → Draw} (hu : Continuous u) (d : Draw) :
    actual (law K) (fun x => d+u x) = (token d).dot (actual (law K) u) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := token_ct hu
  have hj : Jet.Integrates (law K) (fun x => token (u x)) :=
    ⟨cube_int h₀,cube_int h₁,cube_int h₂,cube_int h₃⟩
  rw [Jet.dot_comm,actual,actual,← avg_dot hj]
  simp only [add_comm d,token_add]

lemma dual_stream {K : ℕ} (S : Spec K) (j : ℝ) (p : Ray) (s : Finset ℕ) (x : X K) :
    stream K s (S.rightCol j p) x = dual (stream K s (S.leftCol j p) x) := by
  rw [stream_sum,stream_sum]
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [dual];rfl
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,dual_add,ih]
    congr 1
    simp only [play,Spec.rightCol,Spec.leftCol,Spec.col,Spec.rev,← back_smul,act_back]

lemma fold_stream {K : ℕ} (S : Spec K) (j k : ℝ) (p q : Ray) (s : Finset ℕ) (x : X K)
    (d e : Draw) :
    foldDraw (d+stream K s (S.leftCol j p) x) (e+stream K s (S.leftCol k q) x) =
      foldDraw d e + stream K s (S.leftCol j p+S.rightCol k q) x := by
  rw [foldDraw,foldDraw,stream_add,dual_add,dual_stream]
  abel



def barCov (v : Cov) : Cov := (v.1,-conj v.2.2.1,-conj v.2.1,conj v.2.2.2)

lemma bar_cov (x : Vec) : covar (back x) = barCov (covar x) := by
  simp [covar,gram,realGram,back,barCov,map_ofNat]
  exact ⟨by ring,by ring,by ring⟩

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

lemma norm_bar (v : Cov) : ‖barCov v‖ = ‖v‖ := by simp [barCov,Prod.norm_def,max_left_comm]

lemma V_only {K : ℕ} (S : Spec K) (j : ℝ) (p : Ray) :
    (S.V j p).2.2 = 0 := by
  simp [Spec.V,actualCov,Grid.comb,Prod.snd_sum,Spec.leftCol,Spec.col,Spec.raw,leg,covar,gram,realGram]
end Osc
end
end PartDual

section PartStatistics
noncomputable section
namespace Osc
open Complex MeasureTheory Finset Jet
open scoped ComplexConjugate
open PrimeRows (X coord)
variable {K : ℕ}

lemma gaussian_split (d e : Draw) (v w : Cov)
    (hd : d.2.2 = 0) (he : e.2.2 = 0) (hv : v.2.2 = 0) (hw : w.2.2 = 0) :
    (gaussian (foldDraw d e) (v+barCov w)).m =
      (gaussian d v).l * conj (gaussian e w).l := by
  rw [gaussian,normal_add]
  simp only [gaussian,foldDraw,dual,token,dot,normal,barCov,hv,hw,hd,he,Prod.fst_add,Prod.snd_add,
    Prod.fst_zero,Prod.snd_zero,cis_add,cis_neg,map_add,map_mul,map_zero,conj_I,conj_ofReal,
    starRingEnd_self_apply]
  ring

def response (g : Grid K) (f : ℕ → Vec) (d : Draw) :=
  (token d).dot (actual (law K) (stream K g.body f))
def answer (g : Grid K) (f : ℕ → Vec) (d : Draw) :=
  gaussian d (actualCov g f)
lemma response_eq (g : Grid K) (f : ℕ → Vec) (d : Draw) :
    response g f d = actual (law K) (fun y => d+stream K g.body f y) :=
  (token_avg (stream_ct _ _ _) d).symm

namespace Spec
variable (S : Spec K)
def avgNote (j : ℝ) (p : Ray) (x : X K) :=
  ∫ y, note (S.alpha j) (S.scene x y) p ∂law K
def avgTwo (j k : ℝ) (p q : Ray) (x : X K) :=
  ∫ y, note (S.alpha j) (S.scene x y) p * conj (note (S.alpha k) (S.scene x y) q) ∂law K
def bridge (j k : ℝ) (p q : Ray) (x : X K) :=
  foldDraw (S.residue j p x) (S.residue k q x)
def mainNote (j : ℝ) (p : Ray) (x : X K) :=
  (gaussian (S.residue j p x) (S.V j p)).l
def mainTwo (j k : ℝ) (p q : Ray) (x : X K) :=
  (gaussian (S.bridge j k p q x) (S.pairV j k p q)).m

lemma note_watch (j : ℝ) (p : Ray) (x y : X K) :
    note (S.alpha j) (S.scene x y) p = (token (S.watch j p x y)).l := by
  rw [note,osc,proj_formula];rfl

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
end Osc
end
end PartStatistics
