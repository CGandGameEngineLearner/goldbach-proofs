import Conjectures.TriangleLogSaving.Br01.Z24FlatError
import Conjectures.TriangleLogSaving.Br01.Z23GramTame

section PartProxy
noncomputable section
namespace Osc
open Finset Complex
open scoped ComplexConjugate

def twistAt (η : ℕ → ℂ) (j : ℝ) (e : ℂ) (r : ℕ) (v : ℝ) := η r * cis (j*v) * e
def ideal (F : ℝ → Vec) := bandMean (fun v => covar (F v))
def actualCov {K : ℕ} (g : Grid K) (f : ℕ → Vec) := g.comb (fun r => covar (f r))

structure Proxy {K : ℕ} (g : Grid K) (η : ℕ → ℂ) (j : ℝ) (f : ℕ → Vec)
    (F : ℝ → Vec) (B D : ℝ) : Prop where
  tune : Tame 1 B F
  cost : D ≤ B
  nn : 0 ≤ D
  shade : ∀ r ∈ g.body, ‖η r‖ = 1
  anchor : ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ r ∈ g.body, let v := freq (Real.log K) r
                          ‖f r - twistAt η j e r v • F v‖ ≤ D

variable {K r : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e a : ℂ}

lemma twist_norm (hη : ‖η r‖ = 1) (he : ‖e‖ = 1) (j v : ℝ) :
    ‖twistAt η j e r v‖ = 1 := by simp [twistAt,norm_mul,hη,he,cis_norm]
lemma twist_rot (hη : ‖η r‖ = 1) (j k v : ℝ) (e a : ℂ) :
    conj (twistAt η j e r v)*twistAt η k a r v = conj e*a * cis ((k-j)*v) := by
  have ht : η r * conj (η r) = 1 := by rw [mul_conj,normSq_eq_norm_sq,hη,one_pow,ofReal_one]
  rw [twistAt,twistAt,map_mul,map_mul,sub_mul,sub_eq_add_neg,cis_add,cis_neg]
  calc
    _ = (η r * conj (η r))*(conj e*a*(cis (k*v)*conj (cis (j*v)))) := by ring
    _ = _ := by rw [ht,one_mul]

lemma Proxy.form (hp : Proxy g η j f F B D) (hr : r ∈ g.body) (he : ‖e‖ = 1) :
    let v := freq (Real.log K) r
    ‖twistAt η j e r v • F v‖ ≤ B := by
  dsimp only
  rw [norm_smul,twist_norm (hp.shade _ hr) he,one_mul]
  exact hp.tune.val _ (g.body_freq hr)

lemma Proxy.bound (hp : Proxy g η j f F B D) (hr : r ∈ g.body) : ‖f r‖ ≤ 2*B := by
  obtain ⟨e,he,ht⟩ := hp.anchor
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ((ht _ hr).trans hp.cost)
    (hp.form hr he)).trans_eq (two_mul _).symm)

lemma Proxy.near (hp : Proxy g η j f F B D) :
    ‖actualCov g f-ideal F‖ ≤ 2*(4*(2*B)*D)+g.debt/Real.log K*(4*(B*B)) := by
  have hb := hp.tune.nn;have hd := hp.nn
  refine g.transfer hp.tune.covar (by positivity) (fun r hr => ?_)
  obtain ⟨e,he,ht⟩ := hp.anchor
  have hh := covar_diff (hp.bound hr) ((hp.form hr he).trans (by linarith : B ≤ 2*B)) (ht r hr)
  rw [covar,covar,gram_rot (twist_norm (hp.shade _ hr) he _ _)] at hh
  exact hh
end Osc
end
end PartProxy

section PartCross
noncomputable section
namespace Osc
open Finset Complex
open scoped ComplexConjugate

variable {K : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e : ℂ}

lemma Tame.unit {U : ℝ → Mat} (hf : Tame 1 B U) (he : ‖e‖ = 1) :
    Tame 1 B (fun t => e • U t) := by
  refine ⟨hf.nn,(continuous_const (y := e)).smul hf.ct,fun t ht => ?_,fun t ht v hv => ?_⟩
  · rw [norm_smul,he,one_mul];exact hf.val _ ht
  rw [← smul_sub,norm_smul,he,one_mul];exact hf.lip _ ht _ hv

lemma gram_comp {x y u v : Vec} (hx : ‖x‖ ≤ 2*B) (hv : ‖v‖ ≤ B)
    (hx' : ‖x-u‖ ≤ D) (hy' : ‖y-v‖ ≤ D) :
    ‖gram y x-gram v u‖ ≤ 6*B*D := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (gram v x) _).trans
  rw [← gram_sub,← sub_gram]
  exact (add_le_add (gram_bound hx hy') (gram_bound hx' hv)).trans_eq (by ring)

def farRate (B D d q : ℝ) := 2*(6*B*D)+(q*(41*(4*(B*B)))+8*(4*(B*B))/|d|)

lemma Proxy.cross (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖g.comb (fun r => gram (f r) (h r))‖ ≤ farRate B D (k-j) (g.debt/Real.log K) := by
  obtain ⟨e,he,hf⟩ := hp.anchor
  obtain ⟨a,ha,hh⟩ := hq.anchor
  have hc : ‖conj e*a‖ = 1 := by simp [ha,he]
  have hs := ((hq.tune.gram hp.tune).unit hc).far g hl hu
  have hb := hp.tune.nn;have hd := hp.nn
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (g.combine (by positivity) ?_) hs
  intro r hr
  have ht := gram_comp (hq.bound hr) (hp.form hr he) (hh _ hr) (hf _ hr)
  rw [gram_pad,twist_rot (hp.shade r hr),mul_comm (conj e*a),mul_smul] at ht
  exact ht

lemma real_comb (g : Grid K) (m : ℕ → Mat) :
    g.comb (fun r => realGram (m r)) = realGram (g.comb m) := by
  unfold Grid.comb
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,realGram_add,ih]
    congr 1
    exact Prod.ext (map_smul Complex.reCLM ((r*Real.log K:ℝ)⁻¹) (m r).1).symm rfl

lemma Proxy.far (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖actualCov g (f+h)-(actualCov g f+actualCov g h)‖ ≤
      2*farRate B D (k-j) (g.debt/Real.log K) := by
  have ha := hp.cross hq hl hu
  rw [abs_sub_comm] at hl hu
  have hb := hq.cross hp hl hu
  rw [farRate,abs_sub_comm] at hb
  have hh : (fun r => covar ((f+h) r)) - ((fun r => covar (f r))+(fun r => covar (h r))) =
        (fun r => realGram (gram (f r) (h r)))+(fun r => realGram (gram (h r) (f r))) := by
    ext1 r
    simp only [Pi.sub_apply,Pi.add_apply,covar,gram_add,add_gram,realGram_add];abel
  rw [actualCov,actualCov,actualCov,← g.comb_add,← g.comb_sub,hh,g.comb_add,real_comb,real_comb,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((realGram_le _).trans ha) ((realGram_le _).trans hb))
end Osc
end
end PartCross

section PartReanchor
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

lemma port_move (p : Ray) (j v : ℝ) : port 0 p v = cis (j*v) • port j p v := by
  have hn : chirp (node 0 p) v = cis (j*v)*chirp (node j p) v := by
    unfold chirp cis node slide
    rw [← Complex.exp_add,ofReal_mul,ofReal_zero];congr 1;ring
  have hm : chirp (mate 0 p) v = cis (j*v)*chirp (mate j p) v := by
    unfold chirp cis mate slide
    rw [← Complex.exp_add,ofReal_mul,ofReal_zero,map_sub,map_sub,map_zero,conj_ofReal]
    congr 1;ring
  simp [port,signal,taps,probeD,chirp_mate,hn,hm]
  exact ⟨by ring,by ring,by ring⟩

lemma mix_move (u d j h v : ℝ) (a : ℕ) :
    mix u d a * cis (j*(v-a*Real.log 2/h)) =
    cis (j*v) * mix u (shiftArg h d j) a := by
  rw [mix,mix,rho,rho,div_pow,div_pow,← cis_nat,← cis_nat]
  rw [show a*shiftArg h d j = a*d - j*(a*Real.log 2/h) by unfold shiftArg;ring,
    mul_sub j v,sub_eq_add_neg,sub_eq_add_neg,cis_add,cis_add]
  ring

lemma spread_move {r K : ℕ} (hr : 0 < r) (u d j : ℝ) (p : Ray) :
    spread K r u d (port 0 p) = cis (j*freq (Real.log K) r) •
      spread K r u (shiftArg (Real.log K) d j) (port j p) := by
  rw [spread,spread,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [port_move p j,Grid.shift hr,← mul_smul,← mul_smul,mix_move]

lemma back_smul (e : ℂ) (x : Vec) : back (e • x) = e • back x := by simp [back]
lemma back_add (x y : Vec) : back (x+y) = back x+back y := by simp [back,add_comm]
lemma back_sub (x y : Vec) : back (x-y) = back x-back y := by simp [back,sub_eq_add_neg,add_comm]
lemma back_norm (x : Vec) : ‖back x‖ = ‖x‖ := by simp [back,Prod.norm_def,max_comm]
lemma back_dist (x y : Vec) : ‖back x-back y‖ = ‖x-y‖ := by rw [← back_sub,back_norm]

lemma back_sum (s : Finset ℕ) (f : ℕ → Vec) : back (∑ a ∈ s, f a) = ∑ a ∈ s, back (f a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [back]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,back_add,ih]

lemma spread_back (K r : ℕ) (u d j : ℝ) (p : Ray) :
    back (spread K r u d (port j p)) = spread K r u d (stern j p) := by
  simp only [spread,back_sum,back_smul,stern]
lemma spread_span (K r : ℕ) (u d j : ℝ) (p q : Ray) :
    spread K r u d (spanVec j p q) = spread K r u d (port j p)+spread K r u d (stern j q) := by
  simp only [spread,spanVec,smul_add,sum_add_distrib]
end Osc
end
end PartReanchor

section PartSpec
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

structure Spec (K : ℕ) where
  g : Grid K
  G : ℂ → ℂ
  hg : Rsv.IsLogGamma G
  c : ℝ
  b : ℝ
  u : ℝ

namespace Spec
variable {K : ℕ} (S : Spec K)

def arg (j : ℝ) := shiftArg (Real.log K) (origin S.b S.c) j
def C (j : ℝ) := coef S.u (S.arg j)
def amp (j : ℝ) := ‖S.C j‖
def η := shade S.G S.c
def spin (j : ℝ) (r : ℕ) := S.η r * cis (j*freq (Real.log K) r)
def arm (p : Ray) (r : ℕ) (s : ℂ) :=
  wing S.G K (Real.log K) (tune S.u) S.b (chart (Real.log K) S.c p.1) r s
def raw (p : Ray) (r : ℕ) := (Real.sqrt r:ℂ) • leg p (S.arm p r I) (S.arm p r (-I))
def rev (p : Ray) (r : ℕ) := back (S.raw p r)
def jointRow (p q : Ray) := S.raw p + S.rev q

lemma eta_norm (r : ℕ) : ‖S.η r‖ = 1 := shade_norm _ _ _
lemma spin_norm (j : ℝ) (r : ℕ) : ‖S.spin j r‖ = 1 := by
  rw [spin,norm_mul,S.eta_norm,cis_norm,one_mul]
lemma amp_le (j : ℝ) : S.amp j ≤ 6 := coef_le _ _
lemma amp_lip (j k : ℝ) : |S.amp j-S.amp k| ≤ 20*(|j-k|/Real.log K) :=
  cap_lip S.g.logpos _ _ _ _

structure Aligned (j : ℝ) (f : ℕ → Vec) (F : ℝ → Vec) (L : ℝ) : Prop where
  nn : 0 ≤ L
  err : ∀ r, Odd r → ‖f r - S.spin j r • spread K r S.u (S.arg j) F‖ ≤ L * flaw K

def loadRow (p : Ray) := 1+2*‖arrow p‖
variable {p q : Ray}

lemma aligned (hp : Site K S.c p.1) (j : ℝ) :
    S.Aligned j (S.raw p) (port j p) (loadRow p) := by
  refine ⟨by unfold loadRow; positivity, fun r hr => ?_⟩
  have hn : 0 < r := by rw [Nat.odd_iff] at hr;omega
  have he := leg_flat S.G K S.c S.b S.u p hn
  rw [spread_move hn _ _ j,← mul_smul] at he
  unfold raw spin η arg arm
  rw [← he,← smul_sub,norm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (leg_diff p (wing_err S.g hp S.hg S.b S.u hr (Or.inl rfl))
    (wing_err S.g hp S.hg S.b S.u hr (Or.inr rfl))) (Real.sqrt_nonneg r)).trans_eq
  have hh : 0 < Real.sqrt r := by positivity
  unfold loadRow
  field_simp

lemma aligned_rev (hp : Site K S.c p.1) (j : ℝ) :
    S.Aligned j (S.rev p) (stern j p) (loadRow p) := by
  have ha := S.aligned hp j
  refine ⟨ha.nn,fun r hr => ?_⟩
  rw [rev,← spread_back,← back_smul,back_dist];exact ha.err r hr

lemma aligned_joint (hp : Site K S.c p.1) (hq : Site K S.c q.1) (j : ℝ) :
    S.Aligned j (S.jointRow p q) (spanVec j p q) (loadRow p+loadRow q) := by
  have ha := S.aligned hp j
  have hb := S.aligned_rev hq j
  refine ⟨add_nonneg ha.nn hb.nn,fun r hr => ?_⟩
  rw [jointRow,Pi.add_apply,spread_span,smul_add,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha.err r hr) (hb.err r hr))
end Spec
end Osc
end
end PartSpec
