import Mathlib

/- Self-contained local certificate, not the frozen theta task. -/

section
-- Source module: Character
open Complex Finset
namespace Zero1
noncomputable section
def tableI (k : ZMod 3) : ℤ := if k=0 then 0 else if k=1 then 1 else -1
def table (k : ZMod 3) : ℂ := (tableI k:ℤ)
def chi : DirichletCharacter ℂ 3 where
  toFun := table
  map_one' := by change ((1:ℤ):ℂ)=_;norm_num
  map_mul' := by
    have h : ∀ a b, tableI (a*b) = tableI a * tableI b := by decide +kernel
    intro a b; unfold table;rw [h,Int.cast_mul]
  map_nonunit' := by intro a h; have hz : a=0 := by by_contra! hn;exact h (isUnit_iff_ne_zero.mpr hn)
                     subst a;change ((0:ℤ):ℂ)=_;norm_num
lemma chi_nontrivial : chi ≠ 1 := by
  intro h;have k:=congrArg (fun f : DirichletCharacter ℂ 3 => f (-1)) h
  have l : chi (-1)=-1 := by change ((-1:ℤ):ℂ)=-1;norm_num
  rw [l, MulChar.one_apply ((isUnit_one (M:=ZMod 3)).neg)] at k;norm_num at k
lemma chi_primitive : chi.IsPrimitive := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp chi.conductor_dvd_level with h|h
  · exact False.elim (chi_nontrivial (chi.eq_one_iff_conductor_eq_one.mpr h))
  · exact h
theorem entire : Differentiable ℂ chi.LFunction := DirichletCharacter.differentiable_LFunction chi_nontrivial
-- Explicit specialization of the L function used by the numerical evaluator.
theorem actualFn (s : ℂ) : chi.LFunction s = (3:ℂ)^(-s)*
    (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1:ZMod 3)) s - HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (2:ZMod 3)) s) := by
  rw [DirichletCharacter.LFunction,ZMod.LFunction];congr 1
  have all : (univ : Finset (ZMod 3))={0,1,2} := by decide
  rw [all,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have z : chi 0 = 0 := by change ((0:ℤ):ℂ)=_;norm_num
  have o : chi 1 = 1 := map_one chi
  have t : chi 2 = -1 := by change ((-1:ℤ):ℂ)=_;norm_num
  rw [z,o,t];ring
-- Independent of height: the actual L-function on the entire RIGHT edge of the contour.
theorem rightSide (s : ℂ) (hs : s.re=2) : 0 < ((1+2*I)*chi.LFunction s).im := by
  let f : ℕ → ℂ := fun n => chi (n : ZMod 3)
  let u := LSeries.term f s
  let w (n : ℕ) : ℝ := 1/(n:ℝ)^2
  have sumw : HasSum w (Real.pi^2/6) := hasSum_zeta_two
  have nd (n : ℕ) : ‖u n‖ ≤ w n := by
    by_cases h:n=0
    · subst n;simp [u,w]
    have pos : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [show u n=f n/(n:ℂ)^s by exact LSeries.term_of_ne_zero h f s,norm_div,show ‖(n:ℂ)^s‖=(n:ℝ)^2 by convert Complex.norm_cpow_eq_rpow_re_of_pos pos s using 1 <;> simp [hs]]
    exact div_le_div_of_nonneg_right (chi.norm_le_one _) (sq_nonneg _)
  have su : Summable u := Summable.of_norm_bounded sumw.summable nd
  have A:=su.sum_add_tsum_nat_add 2;have B:=sumw.summable.sum_add_tsum_nat_add 2
  have Y : (∑ k ∈ range 2, u k)=1 := by norm_num [u,f,Finset.sum_range_succ]
  have X : (∑ k ∈ range 2, w k)=1 := by norm_num [w,Finset.sum_range_succ]
  rw [X,sumw.tsum_eq] at B;rw [Y] at A
  have c : chi.LFunction s = ∑' n, u n := chi.LFunction_eq_LSeries (by rw [hs];norm_num)
  have tr: ‖chi.LFunction s-1‖ ≤ Real.pi^2/6-1 := by
    rw [c,← A,add_sub_cancel_left]; calc
      _ ≤ ∑' n, ‖u (n+2)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).2 su.norm)
      _ ≤ ∑' n, w (n+2) := ((summable_nat_add_iff 2).2 su.norm).tsum_le_tsum (fun k => nd (k+2)) ((summable_nat_add_iff 2).2 sumw.summable)
      _ = _ := by linarith only [B]
  have h : ‖chi.LFunction s-1‖ < 0.65 := by nlinarith [Real.pi_lt_d4,Real.pi_pos,mul_pos (sub_pos.mpr Real.pi_lt_d4) (by linarith [Real.pi_pos] : 0<3.1416+Real.pi)]
  have re:=Complex.abs_re_le_norm (chi.LFunction s-1); have im:=Complex.abs_im_le_norm (chi.LFunction s-1)
  simp [Complex.mul_im,Complex.sub_re,Complex.sub_im] at re im ⊢
  linarith [(abs_le.mp re).1,(abs_le.mp im).1]
end
end Zero1

end

section
-- Source module: Isolate
open Complex Metric
open scoped NNReal
namespace Zero1
noncomputable section
def cen : ℂ := ⟨1/2,4525969657310473/562949953421312⟩
def rad : ℝ := 1/562949953421312
def pre : ℂ := ⟨21/25,9/50⟩
-- Only two analytic inputs about the actual L-function; no oracle for a zero.
theorem isolate
    (value : ‖pre*chi.LFunction cen‖ ≤ rad/8)
    (der : ∀ z ∈ closedBall cen rad, ‖1-pre*deriv chi.LFunction z‖ ≤ 1/200) :
    ∃ z ∈ closedBall cen rad, chi.LFunction z=0 ∧ deriv chi.LFunction z≠0 ∧
      ∀ t ∈ closedBall cen rad, chi.LFunction t=0 → t=z := by
  let f := chi.LFunction
  let D := closedBall cen rad
  let G (z : ℂ) := z-pre*f z
  have a0 : pre≠0 := by intro h; have k:=congrArg Complex.re h;norm_num [pre] at k
  have rr : 0<rad := by norm_num [rad]
  have c0 : cen ∈ D := mem_closedBall_self rr.le
  have h (z : ℂ) : HasDerivAt G (1-pre*deriv f z) z := (hasDerivAt_id z).sub ((entire z).hasDerivAt.const_mul pre)
  have lip (x y : ℂ) (hx : x∈D) (hy : y∈D) : dist (G y) (G x) ≤ (1/200:ℝ)*dist y x := by
    simp only [dist_eq_norm];apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=G) (s:=D) (f':=fun z => 1-pre*deriv f z) (fun z _ => (h z).hasDerivWithinAt) der (convex_closedBall cen rad) hx hy
  have maps : Set.MapsTo G D D := by
    intro x hx
    have a:=lip cen x c0 hx;have b:=dist_triangle (G x) (G cen) cen
    have c : dist (G cen) cen ≤ rad/8 := by simpa [G,f,dist_eq_norm] using value
    have d:=mem_closedBall.mp hx;apply mem_closedBall.mpr;linarith
  let k : ℝ≥0 := ⟨1/200,by norm_num⟩
  have ct : ContractingWith k (maps.restrict G D D) := by
    constructor
    · change (1/200:ℝ)<1;norm_num
    · apply LipschitzWith.of_dist_le_mul;intro x y;exact lip _ _ y.property x.property
  obtain ⟨z,hz,hg,-⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete) maps ct c0 (edist_ne_top cen (G cen))
  change z-pre*f z=z at hg
  have fz : f z=0 := (mul_eq_zero.mp (by linear_combination -hg : pre*f z=0)).resolve_left a0
  refine ⟨z,hz,fz,?_,?_⟩
  · intro e;have s:=der z hz;rw [e,mul_zero,sub_zero,norm_one] at s;norm_num at s
  · intro t ht ft;have b:=lip z t hz ht;have k1 : G t=t := by simp [G,f,ft]
    have k2 : G z=z := by simp [G,fz]
    rw [k1,k2] at b; exact dist_eq_zero.mp (by linarith [(dist_nonneg : 0≤dist t z)])
end
end Zero1


end

section
-- Source module: Coarse
open Complex Metric
open scoped NNReal
namespace Zero1
noncomputable section
def cc : ℂ := ⟨1/2,401987/50000⟩
def rc : ℝ := 1/32768
theorem coarseDisk
    (value : ‖pre*chi.LFunction cc‖ ≤ rc/4)
    (der : ∀ z ∈ closedBall cc rc, ‖1-pre*deriv chi.LFunction z‖ ≤ 1/2) :
    ∃ z ∈ closedBall cc rc, chi.LFunction z=0 ∧ deriv chi.LFunction z≠0 ∧
      ∀ t ∈ closedBall cc rc, chi.LFunction t=0 → t=z := by
  let f := chi.LFunction
  let D := closedBall cc rc
  let G (z : ℂ) := z-pre*f z
  have a0 : pre≠0 := by intro h; have k:=congrArg Complex.re h;norm_num [pre] at k
  have rr : 0<rc := by norm_num [rc]
  have c0 : cc ∈ D := mem_closedBall_self rr.le
  have h (z : ℂ) : HasDerivAt G (1-pre*deriv f z) z := (hasDerivAt_id z).sub ((entire z).hasDerivAt.const_mul pre)
  have lip (x y : ℂ) (hx : x∈D) (hy : y∈D) : dist (G y) (G x) ≤ (1/2:ℝ)*dist y x := by
    simp only [dist_eq_norm];apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=G) (s:=D) (f':=fun z => 1-pre*deriv f z) (fun z _ => (h z).hasDerivWithinAt) der (convex_closedBall cc rc) hx hy
  have maps : Set.MapsTo G D D := by
    intro x hx
    have a:=lip cc x c0 hx;have b:=dist_triangle (G x) (G cc) cc
    have c : dist (G cc) cc ≤ rc/4 := by simpa [G,f,dist_eq_norm] using value
    have d:=mem_closedBall.mp hx;apply mem_closedBall.mpr;linarith
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have ct : ContractingWith k (maps.restrict G D D) := by
    constructor
    · change (1/2:ℝ)<1;norm_num
    · apply LipschitzWith.of_dist_le_mul;intro x y;exact lip _ _ y.property x.property
  obtain ⟨z,hz,hg,-⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete) maps ct c0 (edist_ne_top cc (G cc))
  change z-pre*f z=z at hg
  have fz : f z=0 := (mul_eq_zero.mp (by linear_combination -hg : pre*f z=0)).resolve_left a0
  refine ⟨z,hz,fz,?_,?_⟩
  · intro e;have s:=der z hz;rw [e,mul_zero,sub_zero,norm_one] at s;norm_num at s
  · intro t ht ft;have b:=lip z t hz ht;have k1 : G t=t := by simp [G,f,ft]
    have k2 : G z=z := by simp [G,fz]
    rw [k1,k2] at b; exact dist_eq_zero.mp (by linarith [(dist_nonneg : 0≤dist t z)])
theorem coarseWindow {z : ℂ} (hz : z∈closedBall cc rc) : 8.0397≤z.im ∧ z.im≤8.0398 := by
  have h:=mem_closedBall.mp hz;rw [dist_eq_norm] at h
  have b:=abs_le.mp ((Complex.abs_im_le_norm (z-cc)).trans h)
  simp only [Complex.sub_im,cc,rc] at b
  constructor <;> linarith [b.1,b.2]
end
end Zero1
end

section
-- Source module: Mellin3
open Complex Filter MeasureTheory Asymptotics Set
open scoped Topology
namespace Inputs
noncomputable section
def ker (t : ℝ) : ℂ := let u := Real.exp (-t); (u/(1+u+u^2):ℝ)
lemma normKer (t : ℝ) : ‖ker t‖ ≤ Real.exp (-t) := by
  unfold ker; rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)];apply div_le_self (by positivity);nlinarith [Real.exp_pos (-t),sq_nonneg (Real.exp (-t))]
@[simp] lemma ch0 : Zero1.chi (0:ZMod 3)=0 := by change ((0:ℤ):ℂ)=_;norm_num
private lemma gen (t : ℝ) (ht : 0<t) : HasSum (fun n : ℕ => Zero1.chi (n:ZMod 3) * (Real.exp (-(n:ℝ)*t):ℂ)) (ker t) := by
  let u : ℝ := Real.exp (-t)
  have u0 : 0<u := Real.exp_pos _
  have u1 : u<1 := by simpa [u] using (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  let f (n : ℕ) : ℂ := Zero1.chi (n:ZMod 3)*(u:ℂ)^n
  have h : Summable f := Summable.of_norm_bounded (summable_geometric_of_lt_one u0.le u1) (fun n => by
    dsimp [f];rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u0];exact mul_le_of_le_one_left (by positivity) (Zero1.chi.norm_le_one _))
  have period (n : ℕ) : f (n+3)=(u:ℂ)^3*f n := by simp [f,pow_add,show (3:ZMod 3)=0 by decide];ring
  have split:=h.sum_add_tsum_nat_add 3
  simp_rw [period] at split;rw [tsum_mul_left] at split
  have a : (∑ n ∈ Finset.range 3, f n) = (u:ℂ)-(u:ℂ)^2 := by
    have t2 : Zero1.chi 2=(-1:ℂ) := by change ((-1:ℤ):ℂ)=-1;norm_num
    simp [Finset.sum_range_succ,f,t2];ring
  rw [a] at split
  have den : (1-(u:ℂ)^3) ≠ 0 := by exact_mod_cast (by have := pow_lt_one₀ u0.le u1 (by decide : 3≠0);linarith : (1-u^3)≠0)
  have id : (∑' n, f n)=ker t := by
    apply mul_left_cancel₀ den;rw [show (1-(u:ℂ)^3)*(∑' n,f n)=(u:ℂ)-(u:ℂ)^2 by linear_combination -split]
    change _=(1-(u:ℂ)^3)*((u/(1+u+u^2):ℝ):ℂ); push_cast
    have nn : (1+(u:ℂ)+(u:ℂ)^2)≠0 := by exact_mod_cast (by positivity : (1+u+u^2)≠0)
    field_simp;ring
  rw [←id];convert h.hasSum using 1;funext n; simp only [f];congr 1;rw [←Complex.ofReal_pow,←Real.exp_nat_mul];congr 2;ring
private lemma large (s : ℂ) (hs : 1<s.re) : mellin ker s=Complex.Gamma s*Zero1.chi.LFunction s := by
  have b:=hasSum_mellin (a:=fun n : ℕ => Zero1.chi (n:ZMod 3)) (p:=fun n:ℕ => (n:ℝ)) (s:=s) (fun n => by cases n with | zero => simp | succ n => exact Or.inr (by positivity)) (by linarith) gen (by
    apply Summable.of_nonneg_of_le (fun n=>by positivity) _ (Real.summable_one_div_nat_rpow.mpr hs);intro n;exact div_le_div_of_nonneg_right (Zero1.chi.norm_le_one _) (by positivity))
  rw [←b.tsum_eq,Zero1.chi.LFunction_eq_LSeries hs,LSeries,←tsum_mul_left];apply tsum_congr;intro n
  cases n with
  | zero => simp
  | succ n => rw [LSeries.term_of_ne_zero (by omega)];push_cast;ring
private lemma holo (s : ℂ) (hs : 0<s.re) : DifferentiableAt ℂ (mellin ker) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp (a:=1) (b:=0) (by norm_num) _ _ _ hs
  · have hh : Continuous (fun t : ℝ => Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
    have h₁ : Continuous (fun t : ℝ => 1+Real.exp (-t)+Real.exp (-t)^2) := (continuous_const.add hh).add (hh.pow 2)
    have h₂ : Continuous (fun t : ℝ => Real.exp (-t)/(1+Real.exp (-t)+Real.exp (-t)^2)) := hh.div h₁ (fun t => by dsimp; positivity)
    exact (Complex.continuous_ofReal.comp h₂).continuousOn.locallyIntegrableOn measurableSet_Ioi
  · apply Asymptotics.IsBigO.of_bound 1;filter_upwards with t; simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using normKer t
  · apply Asymptotics.IsBigO.of_bound 1;filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0<t := ht;have h:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le);simpa using (normKer t).trans h
/-- Actual mod-3 L-function, across the critical line, not an extrapolation from numerical samples. -/
theorem mellin_id (s : ℂ) (hs : 0<s.re) : mellin ker s=Complex.Gamma s*Zero1.chi.LFunction s := by
  let U := {s:ℂ | 0<s.re};have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have a : AnalyticOnNhd ℂ (mellin ker) U := DifferentiableOn.analyticOnNhd (fun z hz => (holo z hz).differentiableWithinAt) op
  have b : AnalyticOnNhd ℂ (fun z=>Complex.Gamma z*Zero1.chi.LFunction z) U := by
    intro z hz;apply AnalyticAt.mul _ (Zero1.entire.analyticAt z);apply DifferentiableOn.analyticAt (s:=U) _ (op.mem_nhds hz);intro v hv;apply DifferentiableAt.differentiableWithinAt;apply Complex.differentiableAt_Gamma;intro n e;have := congrArg Complex.re e;simp at this; have : 0<v.re := hv;have := Nat.cast_nonneg (α:=ℝ) n;linarith
  have co : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  apply a.eqOn_of_preconnected_of_eventuallyEq b co.isPreconnected (z₀:=(2:ℂ)) (by norm_num [U]) _ hs
  filter_upwards [(isOpen_lt (f:=fun _ : ℂ=> (1:ℝ)) continuous_const Complex.continuous_re).mem_nhds (show 1<(2:ℂ).re by norm_num)] with v hv;exact large v hv
end
end Inputs



end

section
-- Source module: Poly
open Complex Filter MeasureTheory Set Finset
namespace Inputs
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def den : ℕ := 3^18
def coeffs : Array ℤ := #[387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420489,-387420489,0,387420488,-387420452,-666,387428258,-387486497,435231,385103474,-377191025,-38172789,509507094,-725521161,816819363,-1342975902,2836946139,-5290267437,8021223858,-10038828531,10615101273,-9651408042,7633803369,-5290267437,3224366628,-1730396391,816819363,-338100672,122086605,-38172789,10229464,-2317015,435231,-66008,7769,-666,37,-1]
def cf (i : ℕ) := coeffs[i]?.getD 0
def pol (u : ℝ) := ∑ i ∈ range 71, (cf i:ℝ)*u^(i+1)
lemma polynomial (u : ℝ) : (1+u+u^2)*pol u=den*u-u*(u*(1-u))^36 := by
  unfold pol; simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd,cf,coeffs] <;> norm_num [den] <;> ring
noncomputable def ap (s : ℂ) : ℂ := (∑ i ∈ range 71, (cf i:ℂ) / ((i+1:ℕ):ℂ)^s)/(den:ℂ)
noncomputable def kp (t : ℝ) : ℂ := (pol (Real.exp (-t))/(den:ℝ):ℝ)
lemma rembox (t : ℝ) (ht : 0<t) : ‖ker t-kp t‖ ≤ (1/(4:ℝ)^36/den)*Real.exp (-t) := by
  let u:=Real.exp (-t);have a : 0<u:=Real.exp_pos _;have b : u≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have c : 0≤u*(1-u) := mul_nonneg a.le (by linarith)
  have d : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  have h:=polynomial u;have g : 0<(den:ℝ) := by norm_num [den]
  have j : 0 < 1+u+u^2 := by positivity
  have eq : u/(1+u+u^2)-pol u/(den:ℝ)=u*(u*(1-u))^36/((den:ℝ)*(1+u+u^2)) := by field_simp;linear_combination -h
  change ‖((u/(1+u+u^2):ℝ):ℂ)-((pol u/(den:ℝ):ℝ):ℂ)‖≤_;rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,eq,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).2
  have w:=pow_le_pow_left₀ c d 36;change _≤1/(4:ℝ)^36/(den:ℝ)*u*((den:ℝ)*(1+u+u^2));field_simp; nlinarith [mul_le_mul_of_nonneg_left w a.le,sq_nonneg u,mul_nonneg a.le (sq_nonneg u)]
lemma pmellin (s : ℂ) (hs : 0<s.re) : mellin kp s=Complex.Gamma s*ap s := by
  let a (i : Fin 71) : ℂ := (cf i:ℂ)/(den:ℂ)
  have b:=hasSum_mellin (a:=a) (p:=fun i:Fin 71 => (i.val+1:ℝ)) (s:=s) (fun _ => Or.inr (by positivity)) hs (F:=kp) (by
    intro t ht;convert hasSum_fintype _ using 1;symm;unfold kp pol; push_cast
    rw [←Fin.sum_univ_eq_sum_range];rw [Finset.sum_div];simp only [a];apply sum_congr rfl;intro i _
    rw [←Complex.exp_nat_mul,show -((i.val:ℂ)+1)*(t:ℂ)=((i.val+1:ℕ):ℂ)*(-(t:ℂ)) by push_cast;ring];ring) ((hasSum_fintype _).summable)
  rw [←b.tsum_eq,tsum_fintype,ap,←Fin.sum_univ_eq_sum_range];rw [Finset.sum_div,mul_sum];apply sum_congr rfl;intro i _;unfold a;push_cast;ring
end
end Inputs

end

section
-- Source module: Residual
open Complex MeasureTheory Set Filter
set_option maxRecDepth 10000
namespace Inputs
noncomputable section
def eps : ℝ := 1/4^36/den
private lemma maj {s : ℂ} (hs : 0<s.re) {F : ℝ→ℂ} (hf : Continuous F) (B : ℝ) (hB : 0≤B) (bound : ∀ t, 0<t → ‖F t‖≤ B*Real.exp (-t)) :
    MellinConvergent F s ∧ ‖mellin F s‖ ≤ B*Real.Gamma s.re := by
  have integ:= (Real.GammaIntegral_convergent hs).const_mul B
  have h (t : ℝ) (ht : 0<t) : ‖(t:ℂ)^(s-1) • F t‖ ≤ B*(Real.exp (-t)*t^(s.re-1)) := by
    rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re];nlinarith only [mul_le_mul_of_nonneg_left (bound t ht) (Real.rpow_nonneg ht.le (s.re-1))]
  have ae:= (ae_restrict_mem measurableSet_Ioi : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), t∈ Ioi 0).mono (fun t ht=>h t ht)
  constructor
  · apply Integrable.mono' integ _ ae
    exact (by fun_prop : Measurable (fun t : ℝ => (t:ℂ)^(s-1) • F t)).aestronglyMeasurable
  · exact (norm_integral_le_of_norm_le integ ae).trans_eq (by rw [integral_const_mul,←Real.Gamma_eq_integral hs])
private lemma ck : Continuous ker := by
  have hh : Continuous (fun t : ℝ=> Real.exp (-t)):=Real.continuous_exp.comp continuous_neg
  exact Complex.continuous_ofReal.comp (hh.div ((continuous_const.add hh).add (hh.pow 2)) (fun t=>by dsimp;positivity))
private lemma cp : Continuous kp := by
  unfold kp;apply Complex.continuous_ofReal.comp;apply Continuous.div_const; unfold pol;apply continuous_finsetSum;intro i _;exact (continuous_const (y:=(cf i:ℝ))).mul ((show Continuous (fun t:ℝ=>Real.exp (-t)) from Real.continuous_exp.comp continuous_neg).pow (i+1))
lemma rawResidual (s : ℂ) (hs : 0<s.re) : ‖Complex.Gamma s‖*‖Zero1.chi.LFunction s-ap s‖ ≤ eps*Real.Gamma s.re := by
  have e : 0≤eps := by norm_num [eps,den]
  have h:=(maj hs (ck.sub cp) eps e (rembox · ·))
  have g:=(maj hs ck 1 (by norm_num) (by simpa using fun t (_ : 0<t) => normKer t)).1
  have j : MellinConvergent kp s := by
    have A : IntegrableOn (fun t:ℝ => (t:ℂ)^(s-1) • ker t) (Ioi 0) := g
    have B : IntegrableOn (fun t:ℝ => (t:ℂ)^(s-1) • (ker t-kp t)) (Ioi 0) := h.1
    simpa [MellinConvergent,Pi.sub_def,mul_sub] using A.sub B
  rw [←norm_mul,mul_sub,←mellin_id s hs,←pmellin s hs]
  convert h.2 using 2; unfold mellin;rw [←integral_sub g j];simp [Pi.sub_apply,mul_sub]
lemma gammaNorm (s : ℂ) (hs : 0<s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  have h := (maj (s:=s) hs (F:=fun t=>(Real.exp (-t):ℂ)) (by fun_prop) 1 (by norm_num) (by intro t _;simp [Complex.norm_exp])).2
  simpa [Complex.Gamma_eq_integral hs,Complex.GammaIntegral_eq_mellin] using h
private lemma sinBound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin,norm_div];norm_num only [Complex.norm_ofNat]; apply (div_le_iff₀ (by norm_num)).2
  rw [norm_mul,Complex.norm_I,mul_one];apply (norm_sub_le ..).trans; simp [Complex.norm_exp,Complex.mul_re];
  nlinarith [Real.exp_le_exp.mpr (le_abs_self z.im),Real.exp_le_exp.mpr (neg_le_abs z.im)]
private lemma lowsin (x : ℝ) (hx : 1/4≤x) (hx' : x≤3/4) : 1/2 ≤ Real.sin (Real.pi*x) := by
  have h:=Real.pi_pos
  by_cases g : x≤1/2
  · rw [←Real.sin_pi_div_six];exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
  · rw [←Real.sin_pi_sub,←Real.sin_pi_div_six];exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
theorem residual (s : ℂ) (h : 1/4 ≤ s.re) (H : s.re ≤ 3/4) (t : |s.im|≤9) : ‖Zero1.chi.LFunction s-ap s‖ ≤ 1/10^11 := by
  have hx : 0<s.re := by linarith
  have e:=rawResidual s hx
  have pi:=Real.pi_pos
  have sn:=lowsin s.re h H
  have gn:=gammaNorm (1-s) (by simp;linarith)
  have rf:=congrArg norm (Complex.Gamma_mul_Gamma_one_sub s)
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi] at rf
  have ct:=sinBound ((Real.pi:ℂ)*s);simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos pi] at ct
  have p36 : Real.exp (Real.pi*|s.im|) ≤ 3^36 := by
    calc _ ≤ Real.exp (36*1) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul Real.pi_lt_four.le t (abs_nonneg _) (by norm_num : (0:ℝ)≤4)])
         _ = Real.exp 1 ^ 36 := by simpa using Real.exp_nat_mul 1 36
         _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 36
  have r:=Real.Gamma_mul_Gamma_one_sub s.re
  have ns : ‖Complex.sin (Real.pi*s)‖≠0 := by intro z;rw [z,div_zero] at rf;exact (mul_ne_zero (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hx)) (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)))) rf
  have rf' := (eq_div_iff ns).mp rf
  have rr: Real.Gamma s.re * Real.Gamma (1-s.re) ≤ 2*Real.pi := by rw [r];apply (div_le_iff₀ (by linarith)).2;nlinarith [mul_le_mul_of_nonneg_left sn pi.le]
  simp only [Complex.sub_re,Complex.one_re] at gn
  have gpos := (Real.Gamma_pos_of_pos hx).le;have sp:=norm_nonneg (Complex.sin (Real.pi*s));have nr:=norm_nonneg (Zero1.chi.LFunction s-ap s)
  have z:=mul_le_mul_of_nonneg_right e (mul_nonneg (norm_nonneg (Complex.Gamma (1-s))) sp)
  have z2 : ‖Zero1.chi.LFunction s-ap s‖*Real.pi ≤ eps*(2*Real.pi)*3^36 := by
    calc _ = (‖Complex.Gamma s‖*‖Zero1.chi.LFunction s-ap s‖)*(‖Complex.Gamma (1-s)‖*‖Complex.sin (Real.pi*s)‖) := by linear_combination -(‖Zero1.chi.LFunction s-ap s‖)*rf'
         _ ≤ _ := z
         _ ≤ _ := by
             have b: Real.Gamma s.re*‖Complex.Gamma (1-s)‖ ≤ 2*Real.pi := (mul_le_mul_of_nonneg_left gn gpos).trans rr
             have ep : 0≤eps := by norm_num [eps,den]
             have w:=mul_le_mul b (ct.trans p36) sp (by positivity : 0≤2*Real.pi)
             nlinarith only [mul_le_mul_of_nonneg_left w ep]
  have k := (mul_le_mul_iff_left₀ pi).mp (show ‖Zero1.chi.LFunction s-ap s‖*Real.pi ≤ (eps*2*3^36)*Real.pi by linarith only [z2])
  exact k.trans (by norm_num [eps,den])
end
end Inputs

end

section
-- Source module: FixedExp
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
open Complex
namespace FixedExp
noncomputable section
def H : ℤ := 10^25
def D : ℤ := H*2^64*2^100
abbrev Pt := ℤ × ℤ
def val (p : Pt) : ℂ := ⟨p.1/(D:ℝ),p.2/(D:ℝ)⟩
def arg (p : Pt) : ℂ := ⟨p.1/(H:ℝ),p.2/(H:ℝ)⟩
def seed (p : Pt) : Pt := (D+p.1*2^100,p.2*2^100)
def sq (p : Pt) : Pt := ((p.1*p.1-p.2*p.2)/D,(2*p.1*p.2)/D)
def it (p : Pt) : ℕ→Pt | 0 => seed p | k+1 => sq (it p k)
lemma rounddiv (a : ℤ) : |((a/D:ℤ):ℝ)/(D:ℝ)-(a:ℝ)/(D:ℝ)^2| ≤ 1/(D:ℝ) := by
  have pos : 0<D := by norm_num [D,H]
  have d : (0:ℝ)<D := by exact_mod_cast pos
  have h : ((a%D:ℤ):ℝ)+(D:ℝ)*((a/D:ℤ):ℝ)=(a:ℝ) := by exact_mod_cast Int.emod_add_mul_ediv a D
  have h₁ : (0:ℝ)≤((a%D:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a pos.ne'
  have h₂ : ((a%D:ℤ):ℝ) ≤ D := by exact_mod_cast (Int.emod_lt_of_pos a pos).le
  rw [abs_le];constructor <;> field_simp <;> linarith
lemma square (p : Pt) : ‖val (sq p)-(val p)^2‖ ≤ 2/(D:ℝ) := by
  apply (norm_le_abs_re_add_abs_im _).trans
  have a:=rounddiv (p.1*p.1-p.2*p.2);have b:=rounddiv (2*p.1*p.2); push_cast at a b
  simp only [val,sq,sub_re,sub_im,pow_two,mul_re,mul_im];convert add_le_add a b using 1 <;> ring_nf
private lemma first (p : Pt) : val (seed p)=1+arg p/(2^64:ℂ) := by apply Complex.ext <;> norm_num [seed,val,arg,D,H,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring
-- Repeated squaring of a rounded complex box; no transcendental oracle.
lemma sound (p : Pt) (hp : ‖arg p‖ ≤ 50) (neg : (arg p).re≤0) : ‖exp (arg p)-val (it p 64)‖ ≤ 1/10^14 := by
  let w (k : ℕ) : ℂ := arg p*(2:ℂ)^k/2^64
  let B (k : ℕ) : ℝ := (2.1:ℝ)^k/10^35
  have bsmall (k : ℕ) (hk : k≤64) : B k ≤ 1/10^14 := by
    apply (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1≤(2.1:ℝ)) hk) (by norm_num : (0:ℝ)≤10^35)).trans;norm_num
  have t (k : ℕ) (hk : k≤64) : ‖exp (w k)-val (it p k)‖ ≤ B k := by
    induction k with
    | zero =>
      rw [it,first];dsimp [w,B];simp only [pow_zero,mul_one]
      let v:=arg p/(2^64:ℂ);have n : ‖v‖≤50/2^64 := by dsimp [v];rw [norm_div,norm_pow,Complex.norm_ofNat];gcongr
      have a:=norm_exp_sub_one_sub_id_le (show ‖v‖≤1 by linarith); change ‖exp v-(1+v)‖≤_;rw [sub_add_eq_sub_sub];exact a.trans ((pow_le_pow_left₀ (norm_nonneg _) n 2).trans (by norm_num))
    | succ k ih =>
      have a:=ih (by omega);have b:=bsmall k (by omega);have r:=square (it p k)
      let u:=exp (w k);let v:=val (it p k)
      have un : ‖u‖≤1 := by
        have r : w k=((2:ℝ)^k/2^64) • arg p := by dsimp [w];push_cast;ring
        rw [show u=exp (w k) by rfl,Complex.norm_exp,Real.exp_le_one_iff,r,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];exact mul_nonpos_of_nonneg_of_nonpos (by positivity) neg
      have vn : ‖v‖ ≤ 1.01 := by have tr:=norm_sub_le u (u-v);rw [sub_sub_cancel] at tr;change ‖u-v‖≤B k at a;linarith
      have eu : exp (w (k+1))=u^2 := by rw [show w (k+1)=w k+w k by dsimp [w];rw [pow_succ];ring,Complex.exp_add,pow_two]
      rw [eu,it];have q:=norm_add_le (u^2-v^2) (v^2-val (sq (it p k)));rw [sub_add_sub_cancel] at q
      apply q.trans;rw [show u^2-v^2=(u-v)*(u+v) by ring,norm_mul,norm_sub_rev (v^2)];have bnd := mul_le_mul a ((norm_add_le u v).trans (add_le_add un vn)) (norm_nonneg _) (by positivity : 0≤B k)
      have bot : (1:ℝ)/10^35≤B k := by dsimp [B];gcongr;exact one_le_pow₀ (by norm_num)
      have next : B (k+1)=2.1*B k := by dsimp [B];rw [pow_succ];ring
      rw [next];change ‖u-v‖*‖u+v‖ ≤ _ at bnd;norm_num [D,H] at r; linarith only [bnd,r,bot]
  have endp:=t 64 (by decide); have eq : w 64=arg p := by dsimp [w];ring
  rw [eq] at endp;exact endp.trans (bsmall _ (by decide))
end
end FixedExp



end

section
-- Source module: Logs
namespace Inputs
open Finset Real
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
def logs : Array ℤ := #[0,693147180559,1098612288668,1386294361119,1609437912434,1791759469228,1945910149055,2079441541679,2197224577336,2302585092994,2397895272798,2484906649788,2564949357461,2639057329615,2708050201102,2772588722239,2833213344056,2890371757896,2944438979166,2995732273553,3044522437723,3091042453358,3135494215929,3178053830347,3218875824868,3258096538021,3295836866004,3332204510175,3367295829986,3401197381662,3433987204485,3465735902799,3496507561466,3526360524616,3555348061489,3583518938456,3610917912644,3637586159726,3663561646129,3688879454113,3713572066704,3737669618283,3761200115693,3784189633918,3806662489770,3828641396489,3850147601710,3871201010907,3891820298110,3912023005428,3931825632724,3951243718581,3970291913552,3988984046564,4007333185232,4025351690735,4043051267834,4060443010546,4077537443905,4094344562222,4110873864173,4127134385045,4143134726391,4158883083359,4174387269895,4189654742026,4204692619390,4219507705176,4234106504597,4248495242049,4262679877041]
def exps : Array ℕ := #[0,1,1,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6]
def li (i : ℕ) := logs[i]?.getD 0
def ex (i : ℕ) := exps[i]?.getD 0
def ratlog (x : ℚ) : ℚ := 2 * ∑ j ∈ range 19, x ^ (2*j+1)/(2*j+1)
def qx (n m : ℕ) : ℚ := ((n:ℚ)-m)/(n+m)
def lq (i : ℕ) : ℚ := ex i * ratlog (1/3) + ratlog (qx (i+1) (2 ^ ex i))
lemma rowData (i : Fin 71) : 2 ^ (ex i) ≤ i.val+1 ∧ i.val+1 ≤ 2*2 ^ (ex i) ∧ ex i ≤ 6 ∧
    0  ≤  li i ∧ li i  ≤  5000000000000 ∧ |lq i-(li i:ℚ)/10 ^ 12|  ≤  2/10 ^ 12 := by
  exact (show ∀ i : Fin 71, 2 ^ (ex i) ≤ i.val+1 ∧ i.val+1 ≤ 2*2 ^ (ex i) ∧ ex i ≤ 6 ∧
    0  ≤  li i ∧ li i  ≤  5000000000000 ∧ |lq i-(li i:ℚ)/10 ^ 12|  ≤  2/10 ^ 12 from by decide +kernel) i
private lemma logpart (n m : ℕ) (hm : 0 < m) (lo : m ≤ n) (hi : n ≤ 2*m) : |log ((n:ℝ)/m)-(ratlog (qx n m):ℝ)|  ≤  1/10 ^ 15 := by
  let x:=qx n m
  have nn : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (m:ℝ) ≤ n := by exact_mod_cast lo
  have h₂ : (n:ℝ) ≤ 2*m := by exact_mod_cast hi
  have xx : (x:ℝ)=((n:ℝ)-m)/(n+m) := by simp [x,qx]
  have x₀ : (0:ℝ) ≤ x := by rw [xx];positivity
  have x₁ : (x:ℝ) ≤ 1/3 := by rw [xx];apply (div_le_iff₀ (by positivity)).2;linarith
  have id : (1+(x:ℝ))/(1-x)=(n:ℝ)/m := by apply (div_eq_div_iff (by linarith : (1:ℝ)-x≠0) nn.ne').2;rw [xx];field_simp;ring
  have z:=Real.sum_range_sub_log_div_le (x:=(x:ℝ)) (by rw [abs_of_nonneg x₀];linarith) 19
  rw [id,abs_of_nonneg x₀] at z
  have rhs : (x:ℝ) ^ (2*19+1)/(1-x ^ 2) ≤ (1/10 ^ 15:ℝ)/2 := by
    apply (div_le_iff₀ (by nlinarith [pow_le_pow_left₀ x₀ x₁ 2])).2
    have b:=pow_le_pow_left₀ x₀ x₁ 39;have c:=pow_le_pow_left₀ x₀ x₁ 2;norm_num at b c ⊢;linarith
  have eq : (ratlog x : ℝ) = 2*∑ j ∈ range 19, (x:ℝ) ^ (2*j+1)/(2*j+1) := by unfold ratlog;push_cast;rfl
  rw [eq]; rw [abs_le] at z ⊢;constructor  <;> linarith [z.1,z.2]
lemma logval (i : Fin 71) : |log (i.val+1:ℝ) - (li i:ℝ)/10 ^ 12|  ≤  3/10 ^ 12 := by
  obtain ⟨a,b,c,_,_,h⟩:=rowData i
  have g:=logpart (i.val+1) (2 ^ ex i) (by positivity) a b
  have two:=logpart 2 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one] at two
  rw [show qx 2 1=1/3 by decide +kernel] at two
  push_cast at g; rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at g
  have q : |(lq i:ℝ) - (li i:ℝ)/10 ^ 12| ≤  2/10 ^ 12 := by
    have aux := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at aux
    exact aux
  unfold lq at q;push_cast at q
  have m : (ex i:ℝ) ≤ 6 := by exact_mod_cast c
  have e := abs_le.mp two; have f:=abs_le.mp g;have j:=abs_le.mp q
  apply abs_le.mpr;constructor  <;> nlinarith only [mul_le_mul_of_nonneg_left e.1 (Nat.cast_nonneg (α:=ℝ) (ex i)),mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α:=ℝ) (ex i)),m,f.1,f.2,j.1,j.2]
end
end Inputs




end

section
-- Source module: Eval
open Finset Complex FixedExp
namespace Inputs
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
def L (i : Fin 71) : ℝ := Real.log (i.val+1:ℝ)
def ell (i : Fin 71) : ℝ := (li i:ℝ)/10^12
def pin (i : Fin 71) : Pt := (-li i*(5*10^12), -li i*(401987*2*10^8))
def approxW (i : Fin 71) : ℂ := val (it (pin i) 64)
def W (s : ℂ) (i : Fin 71) : ℂ := exp (-(L i:ℂ)*s)
def coeff (i : Fin 71) : ℝ := (cf i:ℝ)/den
def pack (f : Fin 71→ℂ) : ℂ := ∑ i, (coeff i:ℂ)*f i
lemma mass : ∑ i : Fin 71, |coeff i|  ≤  210 := by
  have h : (∑ i : Fin 71, |cf i|)  ≤  210*(den:ℤ) := by decide +kernel
  simp only [coeff,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) den),←sum_div]; apply (div_le_iff₀ (by norm_num [den])).2;exact_mod_cast h
lemma stability {f g : Fin 71→ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖f i-g i‖ ≤ b) : ‖pack f-pack g‖ ≤ 210*b := by
  unfold pack;rw [←sum_sub_distrib]; apply (norm_sum_le ..).trans
  calc _  ≤  ∑ i : Fin 71, |coeff i| *b := by apply sum_le_sum;intro i _;rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs];gcongr;exact h i
       _  ≤  _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right mass hb
lemma apEq (s : ℂ) : ap s=pack (W s) := by
  unfold ap pack coeff W L;rw [←Fin.sum_univ_eq_sum_range,Finset.sum_div];apply sum_congr rfl;intro i _;push_cast
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (i.val+1:ℝ)≠0) : (i.val+1:ℂ)≠0), ←show (((Real.log (i.val+1:ℝ):ℝ):ℂ))=Complex.log (i.val+1:ℂ) by rw [Complex.ofReal_log (by positivity)];push_cast;rfl,neg_mul,Complex.exp_neg];ring
lemma Lbound (i : Fin 71) : 0 ≤ L i ∧ L i  ≤ 5 := by
  constructor
  · exact Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) i.val;linarith : (1:ℝ) ≤ i.val+1)
  · have h₁ : (i.val+1:ℝ) ≤ 128 := by exact_mod_cast (show i.val+1 ≤ 128 by omega)
    have h₂ : Real.log (128:ℝ) ≤ 5 := by rw [show (128:ℝ)=2^7 by norm_num,Real.log_pow];norm_num1;linarith [Real.log_two_lt_d9]
    exact (Real.log_le_log (by positivity) h₁).trans h₂
lemma el (i : Fin 71) : 0 ≤ ell i ∧ ell i ≤ 5 := by
  obtain ⟨_,_,_,h,k,_⟩:=rowData i
  have h' : (0:ℝ) ≤ li i := by exact_mod_cast h
  have k' : (li i:ℝ) ≤ 5000000000000 := by exact_mod_cast k
  unfold ell;constructor <;> linarith
lemma ccNorm : ‖Zero1.cc‖ ≤ 9 := by apply (Complex.norm_le_abs_re_add_abs_im _).trans;norm_num [Zero1.cc]
lemma closeness {a v : ℂ} {e : ℝ} (h₀ : a.re ≤ 0) (h : ‖v‖ ≤ e) (he : e ≤ 1) : ‖exp (a+v)-exp a‖ ≤ 2*e := by
  rw [exp_add,show exp a*exp v-exp a=exp a*(exp v-1) by ring,norm_mul];have z:=norm_exp_sub_one_le (h.trans he);have q : ‖exp a‖ ≤ 1 := by rw [norm_exp,Real.exp_le_one_iff];exact h₀
  nlinarith only [mul_le_mul_of_nonneg_right q (norm_nonneg (exp v-1)),z,h]
lemma pinEq (i : Fin 71) : FixedExp.arg (pin i)= -(ell i:ℂ)*Zero1.cc := by apply Complex.ext <;> norm_num [FixedExp.arg,pin,ell,Zero1.cc,H,Complex.mul_re,Complex.mul_im] <;> ring
lemma cenW (i : Fin 71) : ‖W Zero1.cc i-approxW i‖ ≤ 1/10^9 := by
  let a:=FixedExp.arg (pin i);let v:= -((L i:ℂ)-(ell i:ℂ))*Zero1.cc
  have le:=el i
  have neg : a.re ≤ 0 := by dsimp [a];rw [pinEq];simp [Complex.mul_re,Zero1.cc];linarith [le.1]
  have small : ‖a‖ ≤ 50 := by dsimp [a];rw [pinEq,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg le.1];nlinarith [mul_le_mul le.2 ccNorm (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5)]
  have t:=FixedExp.sound (pin i) small neg
  have vv : ‖v‖ ≤ (3/10^12)*9 := by dsimp [v]; rw [norm_mul,norm_neg,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact mul_le_mul (logval i) ccNorm (norm_nonneg _) (by norm_num)
  have e:=closeness neg vv (by norm_num)
  have eq : a+v=-(L i:ℂ)*Zero1.cc := by dsimp [a,v];rw [pinEq];ring
  rw [eq] at e;change ‖W Zero1.cc i-exp a‖ ≤ _ at e;change ‖exp a-approxW i‖ ≤ _ at t;apply (norm_sub_le_norm_sub_add_norm_sub (W Zero1.cc i) (exp a) (approxW i)).trans;linarith
end
end Inputs

end

section
-- Source module: Box
open Complex FixedExp Finset
namespace Inputs
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
def AA (i : Fin 71) := it (pin i) 64
def AR : ℤ := ∑ i : Fin 71, cf i*(AA i).1
def AI : ℤ := ∑ i : Fin 71, cf i*(AA i).2
def BR : ℤ := ∑ i : Fin 71, -(cf i*li i)*(AA i).1
def BI : ℤ := ∑ i : Fin 71, -(cf i*li i)*(AA i).2
private def T : ℤ := (den:ℤ)*D
private def U : ℤ := T*10^12
private theorem cert : (|AR|+|AI|)*10^6 ≤ 4*T ∧ |50*U-(42*BR-9*BI)|+|42*BI+9*BR| ≤ U := by decide +kernel
private lemma proj (f : Fin 71→ℂ) : (pack f).re=∑ i,coeff i*(f i).re ∧ (pack f).im=∑ i,coeff i*(f i).im := by simp [pack,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]
lemma centerBox : ‖pack approxW‖≤4/10^6 := by
  have projR : (pack approxW).re=(AR:ℝ)/T := by rw [(proj _).1];unfold AR;push_cast;rw [sum_div];apply sum_congr rfl;intro i _;simp [approxW,FixedExp.val,coeff,T,AA];ring
  have projI : (pack approxW).im=(AI:ℝ)/T := by rw [(proj _).2];unfold AI;push_cast;rw [sum_div];apply sum_congr rfl;intro i _;simp [approxW,FixedExp.val,coeff,T,AA];ring
  have tp : (0:ℝ)<T := by norm_num [T,den,D,H]
  apply (norm_le_abs_re_add_abs_im _).trans;rw [projR,projI,abs_div,abs_div,abs_of_nonneg tp.le,←add_div];apply (div_le_iff₀ tp).2
  have h : (|(AR:ℝ)|+|(AI:ℝ)|)*10^6 ≤ 4*(T:ℝ) := by exact_mod_cast cert.1
  linarith only [h]
def E (i : Fin 71) := -(ell i:ℂ)*approxW i
lemma slopeBox : ‖1-Zero1.pre*pack E‖≤1/50 := by
  have pr : (pack E).re=(BR:ℝ)/U := by rw [(proj _).1];unfold BR;push_cast;rw [sum_div];apply sum_congr rfl;intro i _;rw [E,Complex.mul_re];simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero];simp [ell,approxW,FixedExp.val,coeff,U,T,AA];ring
  have pi : (pack E).im=(BI:ℝ)/U := by rw [(proj _).2];unfold BI;push_cast;rw [sum_div];apply sum_congr rfl;intro i _;rw [E,Complex.mul_im];simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,add_zero];simp [ell,approxW,FixedExp.val,coeff,U,T,AA];ring
  have up : (0:ℝ)<U := by norm_num [U,T,den,D,H]
  apply (norm_le_abs_re_add_abs_im _).trans;simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Zero1.pre,pr,pi]
  have h : |50*(U:ℝ)-(42*BR-9*BI)|+|42*(BI:ℝ)+9*BR|≤U := by exact_mod_cast cert.2
  rw [show 1-(21/25*((BR:ℝ)/U)-9/50*((BI:ℝ)/U))=(50*U-(42*BR-9*BI))/(50*(U:ℝ)) by field_simp;ring,show (0:ℝ)-(21/25*(BI/U)+9/50*(BR/U))= -(42*BI+9*BR)/(50*(U:ℝ)) by field_simp;ring,abs_div,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<50*U),←add_div];apply (div_le_iff₀ (by positivity)).2;linarith
end
end Inputs

end

section
-- Source module: Final
open Finset Complex FixedExp Metric
namespace Inputs
noncomputable section
lemma preN : ‖Zero1.pre‖ ≤ 1.1 := (norm_le_abs_re_add_abs_im _).trans (by norm_num [Zero1.pre])
theorem valueMargin : ‖Zero1.pre*Zero1.chi.LFunction Zero1.cc‖ ≤ 0.0000055 := by
  have r:=residual Zero1.cc (by norm_num [Zero1.cc]) (by norm_num [Zero1.cc]) (by norm_num [Zero1.cc]);rw [apEq] at r
  have a:=stability (by norm_num : (0:ℝ) ≤ 1/10^9) cenW
  have m:=norm_sub_le_norm_sub_add_norm_sub (Zero1.chi.LFunction Zero1.cc) (pack (W Zero1.cc)) (pack approxW)
  have t:=norm_add_le (Zero1.chi.LFunction Zero1.cc-pack approxW) (pack approxW);rw [sub_add_cancel] at t
  have k : ‖Zero1.chi.LFunction Zero1.cc‖ ≤ 5/10^6 := by linarith only [r,a,m,t,centerBox]
  rw [norm_mul];exact (mul_le_mul preN k (norm_nonneg _) (by norm_num)).trans (by norm_num [Zero1.rc])
theorem value : ‖Zero1.pre*Zero1.chi.LFunction Zero1.cc‖ ≤ Zero1.rc/4 := valueMargin.trans (by norm_num [Zero1.rc])
def DW (s : ℂ) (i : Fin 71) := -(L i:ℂ)*W s i
lemma dap (s : ℂ) : HasDerivAt ap (pack (DW s)) s := by
  have h (i : Fin 71) : HasDerivAt (fun z => (coeff i:ℂ)*W z i) ((coeff i:ℂ)*DW s i) s := by
    have a:=(((hasDerivAt_id s).const_mul (-(L i:ℂ))).cexp).const_mul (coeff i:ℂ)
    simpa [W,DW,mul_comm,mul_left_comm,mul_assoc] using a
  have b:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  simpa only [funext apEq,pack] using b
lemma diffResidual (s : ℂ) (hs : s ∈ closedBall Zero1.cc Zero1.rc) : ‖deriv Zero1.chi.LFunction s-deriv ap s‖ ≤ 1/10^9 := by
  let f := fun z=> Zero1.chi.LFunction z-ap z
  have dif : Differentiable ℂ f := Zero1.entire.sub (fun z => (dap z).differentiableAt)
  have c:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=s) (R:=(1/8:ℝ)) (C:=1/10^11) (f:=f) (by norm_num) dif.diffContOnCl (by
    intro z hz;have h:=dist_triangle z s Zero1.cc
    rw [show dist z s=1/8 from mem_sphere.mp hz] at h
    have p:=mem_closedBall.mp hs
    have q : ‖z-Zero1.cc‖ ≤ 0.13 := by rw [←dist_eq_norm];norm_num [Zero1.rc] at p;linarith
    have rr:=abs_le.mp ((abs_re_le_norm _).trans q);have ii:=abs_le.mp ((abs_im_le_norm _).trans q)
    simp only [Complex.sub_re,Complex.sub_im,Zero1.cc] at rr ii
    exact residual z (by linarith [rr.1]) (by linarith [rr.2]) (by apply abs_le.mpr;constructor <;> linarith [ii.1,ii.2]))
  rw [show deriv f s = deriv Zero1.chi.LFunction s-deriv ap s from ((Zero1.entire s).hasDerivAt.sub (dap s).differentiableAt.hasDerivAt).deriv] at c;linarith
lemma moves (s : ℂ) (hs : s ∈ closedBall Zero1.cc Zero1.rc) (i : Fin 71) : ‖DW s i-E i‖ ≤ 0.00154 := by
  have r:=mem_closedBall.mp hs;rw [dist_eq_norm] at r;have le:=Lbound i
  let a:= -(L i:ℂ)*Zero1.cc;let v:= -(L i:ℂ)*(s-Zero1.cc)
  have neg : a.re ≤ 0 := by simp [a,Zero1.cc,Complex.mul_re];linarith [le.1]
  have vn : ‖v‖ ≤ 5*Zero1.rc := by dsimp [v];rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg le.1];exact mul_le_mul le.2 r (norm_nonneg _) (by norm_num)
  have w:=closeness neg vn (by norm_num [Zero1.rc]);rw [show a+v= -(L i:ℂ)*s by dsimp [a,v];ring] at w
  have wn : ‖W Zero1.cc i‖≤1 := by rw [W,norm_exp,Real.exp_le_one_iff];exact neg
  have t:=norm_sub_le (W Zero1.cc i) (W Zero1.cc i - approxW i);rw [sub_sub_cancel] at t
  have aw : ‖approxW i‖ ≤ 1.01 := by linarith [cenW i]
  have dis:=norm_sub_le_norm_sub_add_norm_sub (W s i) (W Zero1.cc i) (approxW i)
  change ‖W s i-W Zero1.cc i‖ ≤ _ at w
  have d : ‖W s i-approxW i‖ ≤ 0.000306 := by norm_num [Zero1.rc] at w;linarith [cenW i]
  rw [DW,E,show -(L i:ℂ)*W s i-(-(ell i:ℂ)*approxW i)= -(L i:ℂ)*(W s i-approxW i)-((L i:ℂ)-(ell i:ℂ))*approxW i by ring]; apply (norm_sub_le ..).trans
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg le.1,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];have t:=logval i; change |L i-ell i|≤_ at t
  nlinarith only [mul_le_mul le.2 d (norm_nonneg _) (by norm_num : (0:ℝ)≤5),mul_le_mul t aw (norm_nonneg _) (by norm_num : (0:ℝ)≤3/10^12)]
theorem slopeMargin (s : ℂ) (hs : s∈closedBall Zero1.cc Zero1.rc) : ‖1-Zero1.pre*deriv Zero1.chi.LFunction s‖ ≤ 0.383 := by
  have a:=diffResidual s hs;rw [(dap s).deriv] at a
  have b:=stability (by norm_num : (0:ℝ)≤0.00154) (moves s hs)
  have c:=norm_sub_le_norm_sub_add_norm_sub (deriv Zero1.chi.LFunction s) (pack (DW s)) (pack E)
  have d : ‖deriv Zero1.chi.LFunction s-pack E‖ ≤ 0.33 := by linarith
  rw [show 1-Zero1.pre*deriv Zero1.chi.LFunction s=(1-Zero1.pre*pack E)-Zero1.pre*(deriv Zero1.chi.LFunction s-pack E) by ring];apply (norm_sub_le ..).trans;rw [norm_mul];linarith only [slopeBox,mul_le_mul preN d (norm_nonneg _) (by norm_num : (0:ℝ)≤1.1)]
theorem slope (s : ℂ) (hs : s∈closedBall Zero1.cc Zero1.rc) : ‖1-Zero1.pre*deriv Zero1.chi.LFunction s‖ ≤ 1/2 := (slopeMargin s hs).trans (by norm_num)
theorem root : ∃ z ∈ closedBall Zero1.cc Zero1.rc, Zero1.chi.LFunction z=0 ∧ deriv Zero1.chi.LFunction z ≠ 0 ∧ ∀ t ∈ closedBall Zero1.cc Zero1.rc, Zero1.chi.LFunction t=0 → t=z := Zero1.coarseDisk value slope
theorem located : ∃ z ∈ closedBall Zero1.cc Zero1.rc, 8.0397 ≤ z.im ∧ z.im ≤ 8.0398 ∧ Zero1.chi.LFunction z=0 ∧ analyticOrderNatAt Zero1.chi.LFunction z=1 ∧ ∀ t ∈ closedBall Zero1.cc Zero1.rc, Zero1.chi.LFunction t=0 → t=z := by
  obtain ⟨z,hz,h0,hd,hu⟩ := root
  obtain ⟨hl,hr⟩ := Zero1.coarseWindow hz
  refine ⟨z,hz,hl,hr,h0,?_,hu⟩
  have a := Zero1.entire.analyticAt z
  have b := a.analyticOrderAt_deriv_add_one
  have k := a.deriv.analyticOrderAt_eq_zero.mpr hd
  simp only [h0,sub_zero,k,zero_add] at b
  rw [analyticOrderNatAt,←b];rfl
end
end Inputs


end

#print axioms Inputs.located

open scoped ComplexConjugate

/-!
# New local lemma: conjugation symmetry of the mod-3 L-function

The material above is the group's `CoarseCertified.lean`.  The additions below
are written in this independent review directory only.
-/

namespace Zero1

lemma chi_apply_conj (a : ZMod 3) : conj (chi a) = chi a := by
  have h0 : tableI (0 : ZMod 3) = 0 := by decide
  have h1 : tableI (1 : ZMod 3) = 1 := by decide
  have h2 : tableI (2 : ZMod 3) = -1 := by decide
  fin_cases a
  · change conj (table (0 : ZMod 3)) = table (0 : ZMod 3)
    simp [table, h0]
  · change conj (table (1 : ZMod 3)) = table (1 : ZMod 3)
    simp [table, h1]
  · change conj (table (2 : ZMod 3)) = table (2 : ZMod 3)
    simp [table, h2]

lemma chi_quadratic : chi.IsQuadratic := by
  have h0 : tableI (0 : ZMod 3) = 0 := by decide
  have h1 : tableI (1 : ZMod 3) = 1 := by decide
  have h2 : tableI (2 : ZMod 3) = -1 := by decide
  intro a
  have hlt : a.val < 3 := ZMod.val_lt a
  rw [← ZMod.natCast_zmod_val a]
  interval_cases a.val <;> simp [chi, table, h0, h1, h2]

lemma chi_inv_eq : chi⁻¹ = chi := chi_quadratic.inv

lemma chi_odd : chi.Odd := by
  change chi (-1) = -1
  change ((-1 : ℤ) : ℂ) = -1
  norm_num

end Zero1

namespace Zero1

open Complex

/-- Conjugation symmetry of the actual Dirichlet L-function for the real
mod-3 character.  The proof follows the same identity-principle argument as
Mathlib's `riemannZeta_conj`: on `1 < re z` the Dirichlet series has real
coefficients, and `conj ∘ L ∘ conj` is entire. -/
lemma LFunction_conj (s : ℂ) :
    Zero1.chi.LFunction (conj s) = conj (Zero1.chi.LFunction s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z => conj (Zero1.chi.LFunction (conj z))) Set.univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    exact (differentiableAt_conj_conj_iff.mpr (Zero1.entire.differentiableAt)).differentiableWithinAt
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (Zero1.chi.LFunction (conj z)) = Zero1.chi.LFunction z := by
    rw [DirichletCharacter.LFunction_eq_LSeries Zero1.chi (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries Zero1.chi hz]
    change conj (∑' n, LSeries.term (fun n : ℕ => Zero1.chi (n : ZMod 3)) (conj z) n) =
      ∑' n, LSeries.term (fun n : ℕ => Zero1.chi (n : ZMod 3)) z n
    rw [conj_tsum]
    refine tsum_congr fun n => ?_
    rcases n with _ | n
    · simp [LSeries.term_zero]
    · rw [LSeries.term_def₀ (f := fun n : ℕ => Zero1.chi (n : ZMod 3)) (by
          change (Zero1.table (0 : ZMod 3) : ℂ) = 0
          simp [Zero1.table, Zero1.tableI]),
        LSeries.term_def₀ (f := fun n : ℕ => Zero1.chi (n : ZMod 3)) (by
          change (Zero1.table (0 : ZMod 3) : ℂ) = 0
          simp [Zero1.table, Zero1.tableI])]
      rw [map_mul, Zero1.chi_apply_conj]
      rw [show -(conj z) = conj (-z) by simp]
      rw [← conj_cpow (↑(n + 1) : ℂ) (-z) (by rw [natCast_arg]; positivity), conj_natCast]
  have heq_on : Set.EqOn (fun z => conj (Zero1.chi.LFunction (conj z)))
      Zero1.chi.LFunction {z : ℂ | 1 < z.re} :=
    fun z hz => hgz z hz
  have heq : Set.EqOn (fun z => conj (Zero1.chi.LFunction (conj z)))
      Zero1.chi.LFunction Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq
      (Zero1.entire.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (by simp)
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)) heq_on)
  simpa using congrArg (starRingEnd ℂ) (heq (by simp : s ∈ (Set.univ : Set ℂ)))

end Zero1

#print axioms Zero1.LFunction_conj

namespace Inputs

set_option maxHeartbeats 2000000

open Complex Metric Set Filter
open scoped ComplexConjugate

/-- The unique simple zero located by `Inputs.located` lies on the critical
line.  The proof uses the real mod-3 character's conjugation symmetry and the
functional equation, then uniqueness inside the same coarse disk. -/
theorem located_on_critical_line :
    ∃ z ∈ closedBall Zero1.cc Zero1.rc,
      8.0397 ≤ z.im ∧ z.im ≤ 8.0398 ∧ z.re = 1 / 2 ∧
      Zero1.chi.LFunction z = 0 ∧
      analyticOrderNatAt Zero1.chi.LFunction z = 1 ∧
      ∀ t ∈ closedBall Zero1.cc Zero1.rc,
        Zero1.chi.LFunction t = 0 → t = z := by
  obtain ⟨z, hz, hlo, hhi, hzero, hord, huniq⟩ := Inputs.located
  have hzre_abs : |z.re - (1 / 2 : ℝ)| ≤ Zero1.rc := by
    have hdist : ‖z - Zero1.cc‖ ≤ Zero1.rc := by
      simpa [dist_eq_norm] using hz
    calc
      |z.re - (1 / 2 : ℝ)| = |(z - Zero1.cc).re| := by simp [Zero1.cc]
      _ ≤ ‖z - Zero1.cc‖ := Complex.abs_re_le_norm _
      _ ≤ Zero1.rc := hdist
  have hzpos : 0 < z.re := by
    have h := (abs_le.mp hzre_abs).1
    norm_num [Zero1.rc] at h ⊢
    linarith
  have hzlt : z.re < 1 := by
    have h := (abs_le.mp hzre_abs).2
    norm_num [Zero1.rc] at h ⊢
    linarith
  have hconj : Zero1.chi.LFunction (conj z) = 0 := by
    rw [Zero1.LFunction_conj z, hzero, map_zero]
  have hgamma_conj : DirichletCharacter.gammaFactor Zero1.chi (conj z) ≠ 0 := by
    rw [Zero1.chi_odd.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.conj_re, Complex.one_re]
    linarith
  have hcomp : DirichletCharacter.completedLFunction Zero1.chi (conj z) = 0 := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor Zero1.chi (conj z)
      (Or.inr (by norm_num : (3 : ℕ) ≠ 1))
    rw [hconj] at h
    have hdiv : DirichletCharacter.completedLFunction Zero1.chi (conj z) /
        DirichletCharacter.gammaFactor Zero1.chi (conj z) = 0 := h.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right hgamma_conj
  have hcomp_fe : DirichletCharacter.completedLFunction Zero1.chi (1 - conj z) = 0 := by
    have h := Zero1.chi_primitive.completedLFunction_one_sub (conj z)
    rw [Zero1.chi_inv_eq, hcomp] at h
    simpa using h
  have hgamma_fe : DirichletCharacter.gammaFactor Zero1.chi (1 - conj z) ≠ 0 := by
    rw [Zero1.chi_odd.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.sub_re, Complex.conj_re, Complex.one_re, Complex.add_re]
    linarith
  have hLfe : Zero1.chi.LFunction (1 - conj z) = 0 := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor Zero1.chi (1 - conj z)
      (Or.inr (by norm_num : (3 : ℕ) ≠ 1))
    rw [hcomp_fe] at h
    simpa using h
  have hmem : (1 - conj z) ∈ closedBall Zero1.cc Zero1.rc := by
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z - Zero1.cc‖ ≤ Zero1.rc := by
      simpa [dist_eq_norm] using hz
    have hgeom : 1 - conj z - Zero1.cc = conj (Zero1.cc - z) := by
      apply Complex.ext
      · simp [Zero1.cc]; ring
      · simp [Zero1.cc]; ring
    calc
      ‖1 - conj z - Zero1.cc‖ = ‖conj (Zero1.cc - z)‖ := by rw [hgeom]
      _ = ‖Zero1.cc - z‖ := by rw [norm_conj]
      _ = ‖z - Zero1.cc‖ := by
        rw [show Zero1.cc - z = -(z - Zero1.cc) by ring, norm_neg]
      _ ≤ Zero1.rc := hz'
  have hfix : 1 - conj z = z := huniq (1 - conj z) hmem hLfe
  have hre : z.re = 1 / 2 := by
    have h := congrArg Complex.re hfix
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h
    linarith
  exact ⟨z, hz, hlo, hhi, hre, hzero, hord, huniq⟩

#print axioms Inputs.located_on_critical_line

end Inputs
