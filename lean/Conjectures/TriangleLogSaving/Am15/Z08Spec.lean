import Conjectures.TriangleLogSaving.Am15.Z07FlatError
import Conjectures.TriangleLogSaving.Am15.Z06ProductRule

section PartSpec
noncomputable section
namespace Many
open Osc  
open Complex Finset
open scoped ComplexConjugate

structure Spec (K : ℕ) where
  g : Grid K
  G : ℂ → ℂ
  hg : Rsv.IsLogGamma G
  c : ℝ
  d : Tune

namespace Spec
variable {K : ℕ} (S : Spec K)

def arg (j : ℝ) := S.c+j/Real.log K
def C (j : ℝ) := (choir S.g.Q K S.d).val (S.arg j)
def D (j : ℝ) := (choir S.g.Q K S.d).first (S.arg j)
def amp (j : ℝ) := ‖S.C j‖
def η := shade S.G S.c
def spin (j : ℝ) (r : ℕ) := S.η r * cis (j*freq (Real.log K) r)
def arm (p : Ray) (r : ℕ) (s : ℂ) :=
  wing S.G K S.g.Q (Real.log K) S.d (chart (Real.log K) S.c p.1) r s
def raw (p : Ray) (r : ℕ) := (Real.sqrt r:ℂ) • leg p (S.arm p r I) (S.arm p r (-I))
def rev (p : Ray) (r : ℕ) := back (S.raw p r)
def jointRow (p q : Ray) := S.raw p + S.rev q

lemma eta_norm (r : ℕ) : ‖S.η r‖ = 1 := shade_norm _ _ _
lemma spin_norm (j : ℝ) (r : ℕ) : ‖S.spin j r‖ = 1 := by
  rw [spin,norm_mul,S.eta_norm,cis_norm,one_mul]
lemma amp_le (j : ℝ) : S.amp j ≤ 4913*pot S.g.Q :=
  ((choir S.g.Q K S.d).val_le _).trans (choir_cost ..)
lemma D_le (j : ℝ) : ‖S.D j‖ ≤ 4913*pot S.g.Q :=
  ((choir S.g.Q K S.d).first_le _).trans (choir_cost ..)

lemma arg_gap (j k : ℝ) : |S.arg j - S.arg k| = |j-k|/Real.log K := by
  rw [arg,arg,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos S.g.logpos]

lemma amp_lip (j k : ℝ) : |S.amp j-S.amp k| ≤ 4913*pot S.g.Q*(|j-k|/Real.log K) := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← S.arg_gap]
  exact ((choir S.g.Q K S.d).one _ _).trans (mul_le_mul_of_nonneg_right (choir_cost ..) (abs_nonneg _))

structure Aligned (j : ℝ) (f : ℕ → Vec) (F : ℝ → Vec) (L : ℝ) : Prop where
  nn : 0 ≤ L
  err : ∀ r, 0 < r → ‖f r - S.spin j r • spread K S.g.Q r S.d (S.arg j) F‖ ≤ L * flaw K S.g.Q

def loadRow (p : Ray) := 1+2*‖arrow p‖
variable {p q : Ray}

lemma aligned (hp : Site K S.c p.1) (j : ℝ) :
    S.Aligned j (S.raw p) (port j p) (loadRow p) := by
  refine ⟨by unfold loadRow; positivity, fun r hr => ?_⟩
  have hn : 0 < r := hr
  have he := leg_flat S.G K S.g.Q S.c S.d p hn
  rw [spread_move hn _ _ j,← mul_smul] at he
  unfold raw spin η arg arm
  rw [← he,← smul_sub,norm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (leg_diff p (wing_err (Q := S.g.Q) S.g hp S.hg S.d hr (Or.inl rfl))
    (wing_err (Q := S.g.Q) S.g hp S.hg S.d hr (Or.inr rfl))) (Real.sqrt_nonneg r)).trans_eq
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
end Many
end
end PartSpec

section PartScheme
noncomputable section
namespace Many
open Osc MeasureTheory Finset Complex
open PrimeRows (X)
open scoped Classical

structure Scheme (Q K : ℕ) where
  bias : X K → ℕ → ℝ
  ct : ∀ n, Continuous (fun x => bias x n)
  skip : ∀ i ∈ upper Q K, ∀ (x : X K) (t : ℝ), bias (Function.update x i t) = bias x
  fixed : ∀ i ∈ upper Q K, ∀ x, bias x i.val = bias 0 i.val

variable {Q K : ℕ} {G : ℂ → ℂ}
def frozen (Q K : ℕ) (d : Tune) : Scheme Q K where
  bias _ := biasAngle Q d
  ct _ := continuous_const
  skip _ _ _ _ := rfl
  fixed _ _ _ := rfl

namespace Scheme
variable (P : Scheme Q K)

def angle (x : X K) := spinAngle Q x + P.bias x
def tone (G : ℂ → ℂ) (x : X K) := field G K (P.angle x)
def scene (G : ℂ → ℂ) (h c : ℝ) (x : X K) := P.tone G x ∘ chart h c
def panel (G : ℂ → ℂ) (h c : ℝ) (x : X K) (z : ℂ) := (step Q:ℂ) * P.scene G h c x z

lemma cont (n : ℕ) : Continuous (fun x => P.angle x n) := (spin_cont _ _).add (P.ct n)
lemma tone_ct (G : ℂ → ℂ) (z : ℂ) : Continuous (fun x => P.tone G x z) := by
  unfold tone field
  refine continuous_const.add (continuous_finsetSum _ (fun n hn => ?_))
  have ha := P.cont n
  unfold term
  fun_prop

lemma projection {i : Fin (K+1)} (hK : 8*step Q ≤ K) (hi : i ∈ upper Q K)
    (z : ℂ) (x : X K) : ∃ b, ∀ t, (P.tone G (Function.update x i t) z).re =
      b + level G (P.bias 0) z i.val * Tiny.cwave (offset G (P.bias 0) z i.val).re t := by
  have hm : i.val ∈ Icc 1 K := by
    have := upper_large hK hi
    exact mem_Icc.mpr (by omega)
  let d := P.bias x
  refine ⟨(remTerm K z).re + ∑ n ∈ (Icc 1 K).erase i.val, (term G (spinAngle Q x+d) z n).re, ?_⟩
  intro t
  let a := spinAngle Q (Function.update x i t)
  have h₀ : (term G (a+d) z i.val).re =
      level G (P.bias 0) z i.val * Tiny.cwave (offset G (P.bias 0) z i.val).re t := by
    rw [term_real,show a i.val = _ from lone hK hi x t]
    simp only [level,offset,d,P.fixed i hi x]; rfl
  have he : (∑ n ∈ (Icc 1 K).erase i.val, (term G (a+d) z n).re) =
      ∑ n ∈ (Icc 1 K).erase i.val, (term G (spinAngle Q x+d) z n).re := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hne,hn⟩ := mem_erase.mp hn
    have ha : a n = spinAngle Q x n := elsewhere hi hn hne x t
    simp only [term,Pi.add_apply,ha]
  rw [tone,angle,P.skip i hi x t]
  change (remTerm K z + ∑ n ∈ Icc 1 K, term G (a+d) z n).re = _
  rw [add_re,re_sum,← sum_erase_add _ _ hm,← add_assoc,he,h₀]
end Scheme
end Many
end
end PartScheme

section PartPatches
noncomputable section
namespace Many
open Osc MeasureTheory Finset Complex
open PrimeRows (X)

variable {Q K : ℕ}
lemma upper_nz (hK : 8*step Q ≤ K) : (upper Q K).Nonempty := by
  have he := upper_card hK
  apply card_pos.mp
  by_contra! hx
  rw [Nat.eq_zero_of_le_zero hx,mul_zero] at he
  have := step_pos Q
  omega

namespace Scheme
variable (P : Scheme Q K)
def patches (hK : 8*step Q ≤ K) (G : ℂ → ℂ) (z : ℂ) :
    Tiny.Patch (fun x => ((step Q:ℂ)*P.tone G x z).re) where
  ids := upper Q K
  ne := upper_nz hK
  f := continuous_re.comp (continuous_const.mul (P.tone_ct G z))
  c := fun i => (step Q:ℝ)*level G (P.bias 0) z i.val
  a := fun i => (offset G (P.bias 0) z i.val).re
  pos i hi := mul_ne_zero (step_pos' Q).ne'
    (level_pos (by have := upper_large hK hi;omega) z).ne'
  size i hi := by
    have hd := step_pos' Q
    have hu : (K:ℝ) ≤ 8*(step Q:ℝ)*((upper Q K).card:ℝ) := by exact_mod_cast upper_card hK
    have hv := upper_large hK hi
    have hn : (i.val:ℝ) ≤ K := by exact_mod_cast hv.2
    have he := level_bound (G := G) (d := P.bias 0) (n := i.val) (by omega) z
    rw [mul_inv, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ (step_real Q) (by decide : (2:ℕ) ≠ 0))
      (Nat.cast_nonneg (α := ℝ) (upper Q K).card)]
  wave i hi x := by
    obtain ⟨b,hb⟩ := P.projection (G := G) hK hi z x
    refine ⟨(step Q:ℝ)*b,fun t => ?_⟩
    simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero,hb]
    ring

lemma negative (hK : 8*step Q ≤ K) (G : ℂ → ℂ) (z : ℂ) :
    (∀ᵐ x ∂cube (Fin (K+1)), (step Q:ℂ)*P.tone G x z ≠ 0) ∧
    Integrable (fun x => ‖(step Q:ℂ)*P.tone G x z‖^(-(1/12):ℝ)) (cube (Fin (K+1))) ∧
    (∫ x, ‖(step Q:ℂ)*P.tone G x z‖^(-(1/12):ℝ) ∂cube (Fin (K+1))) ≤ 130 :=
  (P.patches hK G z).negative (continuous_const.mul (P.tone_ct G z)) (fun _ => rfl)
end Scheme
end Many
end
end PartPatches

section PartScene
noncomputable section
namespace Many.Scheme
open Osc Filter Topology Complex
open PrimeRows (X)
variable {K Q : ℕ} {G : ℂ → ℂ} {h c : ℝ} (P : Scheme Q K)
lemma scene_der (hg : Rsv.IsLogGamma G) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : deriv (P.scene G h c x) z =
      (deriv (P.tone G x) (chart h c z)) * (1/(h:ℂ)) :=
  ((show DifferentiableAt ℂ (P.tone G x) (chart h c z) from
    (hz.field_an hg _).differentiableAt).hasDerivAt.comp z (chart_der h c z)).deriv

lemma scene_an (hg : Rsv.IsLogGamma G) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : AnalyticAt ℂ (P.scene G h c x) z :=
  (hz.field_an hg _).comp (chart_an _ _ _)

lemma scene_finite (hg : Rsv.IsLogGamma G) (x : X K) (hh : 0 < h)
    {D : Set ℂ} (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    {z | z ∈ D ∧ P.scene G h c x z = 0}.Finite := by
  have hch : Continuous (chart h c) := continuous_iff_continuousAt.mpr
    fun z => (chart_an h c z).continuousAt
  have hfin := finite_field hg (P.angle x) (hc.image hch) (K := K)
    (by rintro _ ⟨z,hz',rfl⟩; exact hz z hz')
  refine (hfin.image (unwind h c)).subset fun z hs =>
    ⟨chart h c z, ⟨⟨z,hs.1,rfl⟩,hs.2⟩,unwind_chart hh z⟩
end Many.Scheme
end
end PartScene

section PartAssemble
noncomputable section
namespace Many.Scheme
open Osc
open Filter Topology Complex
open PrimeRows (X angle)
variable {K Q : ℕ} {G : ℂ → ℂ} {h c : ℝ} {D : Set ℂ}

variable (P : Scheme Q K)

lemma local_joint (hg : Rsv.IsLogGamma G) 
    (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    ContinuousOn (Function.uncurry (P.scene G h c)) (Set.univ ×ˢ D) := by
  let b : X K × ℂ → ℂ := fun u => chart h c u.2
  have hb : Continuous b := (chart_ct _ _).comp continuous_snd
  intro u hu
  have hw := hz _ hu.2
  have ha : ContinuousAt (fun u => Rsv.th G (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have hr : ContinuousAt (fun u => remTerm K (b u)) u := hw.rem_an.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun u => remTerm K (b u) +
    ∑ n ∈ Finset.Icc 1 K, term G (P.angle u.1) (b u) n) u
  apply hr.add
  apply ct_sum
  intro n hn
  have hi : Continuous (fun u : X K × ℂ => P.angle u.1 n) := (P.cont _).comp continuous_fst
  simp only [term]
  have hz' := (ha.add (continuous_ofReal.comp (hi)).continuousAt).sub
    ((hb.mul (continuous_const (y := (Real.log n:ℂ)))).continuousAt)
  exact (continuousAt_const.mul (Complex.continuous_cos.continuousAt.comp hz')).div_const _

lemma local_derivs (hg : Rsv.IsLogGamma G) 
    (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    ContinuousOn (fun u : X K × ℂ => deriv (P.scene G h c u.1) u.2) (Set.univ ×ˢ D) := by
  let b : X K × ℂ → ℂ := fun u => chart h c u.2
  have hb : Continuous b := (chart_ct _ _).comp continuous_snd
  let J := fun u => (deriv (remTerm K) (b u) +
    ∑ n ∈ Finset.Icc 1 K, slopeTerm G (P.angle u.1) (b u) n) * (1/(h:ℂ))
  refine ContinuousOn.congr (f := J) ?_ (fun u hu => by
    rw [P.scene_der hg u.1 (hz _ hu.2),tone,slope_eq hg (hz _ hu.2)])
  intro u hu
  have hw := hz _ hu.2
  have ha : ContinuousAt (fun u => Rsv.th G (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have ht : ContinuousAt (fun u => deriv (Rsv.th G) (b u)) u :=
    (Rsv.theta_analytic G hg _ hw.thin).deriv.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  have hr : ContinuousAt (fun u => deriv (remTerm K) (b u)) u :=
    hw.rem_an.deriv.continuousAt.comp' (f := b) (x := u) hb.continuousAt
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul _ continuousAt_const
  apply hr.add
  apply ct_sum
  intro n hn
  have hi : Continuous (fun u : X K × ℂ => P.angle u.1 n) := (P.cont _).comp continuous_fst
  simp only [slopeTerm]
  have hz' := (ha.add (continuous_ofReal.comp (hi)).continuousAt).sub
    ((hb.mul (continuous_const (y := (Real.log n:ℂ)))).continuousAt)
  exact (continuousAt_const.mul ((Complex.continuous_sin.continuousAt.comp hz').neg.mul
    (ht.sub continuousAt_const))).div_const _
end Many.Scheme
end
end PartAssemble

section PartPanel
noncomputable section
namespace Many
open Osc Filter Topology Complex MeasureTheory
open PrimeRows (X)
variable {K Q : ℕ} {G : ℂ → ℂ} {h c : ℝ} {D : Set ℂ}
lemma step_ne (Q : ℕ) : (step Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (step_pos Q).ne'

namespace Scheme
variable (P : Scheme Q K)

lemma panel_der (G : ℂ → ℂ) (h c : ℝ) (x : X K) (z : ℂ) :
    deriv (P.panel G h c x) z = (step Q:ℂ) * deriv (P.scene G h c x) z :=
  deriv_const_mul_field _

lemma pack (hg : Rsv.IsLogGamma G) (hK : 8*step Q ≤ K)
    (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    Pack D (P.panel G h c) where
  comp := hc
  hol x z hs := analyticAt_const.mul (P.scene_an hg x (hz z hs))
  joint := continuousOn_const.mul (P.local_joint hg hz)
  derivs := by
    simp only [P.panel_der]
    exact continuousOn_const.mul (P.local_derivs hg hz)
  nz z _ := (P.negative hK G (chart h c z)).1
  inverse z _ := (P.negative hK G (chart h c z)).2

lemma zeros_eq (G : ℂ → ℂ) (h c : ℝ) (x : X K) (D : Set ℂ) :
    zeros D (P.panel G h c x) = zeros D (P.scene G h c x) := by
  ext1 z
  simp only [zeros,Set.mem_setOf_eq,panel,mul_eq_zero,step_ne,false_or]

lemma order_eq (hg : Rsv.IsLogGamma G) (x : X K) {z : ℂ} (hz : Zone K (chart h c z)) :
    analyticOrderNatAt (P.panel G h c x) z = analyticOrderNatAt (P.scene G h c x) z :=
  analyticOrderNatAt_fun_const_mul (P.scene_an hg x hz) (step_ne _)

lemma table (hg : Rsv.IsLogGamma G) (hh : 0 < h)
    (hc : IsCompact D) (hz : ∀ z ∈ D, Inner K (chart h c z)) :
    Table D (P.panel G h c) where
  finite x := by
    rw [P.zeros_eq]
    exact P.scene_finite hg x hh hc (fun z hs => (hz _ hs).zone)
  order x z hZ := by
    rw [P.zeros_eq] at hZ
    rw [P.order_eq hg x (hz z hZ.1).zone,scene,chart_ord hh]
    exact (hz z hZ.1).order hg (a := P.angle x) hZ.2
end Scheme
end Many
end
end PartPanel
