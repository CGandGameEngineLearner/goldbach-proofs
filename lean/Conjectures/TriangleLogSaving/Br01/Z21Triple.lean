import Conjectures.TriangleLogSaving.Br01.Z19RayTime
import Conjectures.TriangleLogSaving.Br01.Z20Average
import Conjectures.TriangleLogSaving.Br01.Z11Unity
import Conjectures.TriangleLogSaving.Br01.Z02Absorb

section PartTriple
noncomputable section
namespace Osc
open MeasureTheory Complex
open scoped ComplexConjugate

abbrev Triple := ℂ × ℂ × ℂ

def duo (u : ℂ) (a b : ℂ × ℂ) (t : ℝ) : Draw :=
  ⟨(u*turn t).re, oscillate a.1 a.2 t, conj (oscillate b.1 b.2 t)⟩
def both (a b : Triple) := duo (a.1-b.1) a.2 b.2
def contract (u : ℂ) (a : ℂ × ℂ) := (conj u * a.1 + u*a.2)/2
def pairing (a b : ℂ × ℂ) := a.1 * conj b.1 + a.2 * conj b.2
def contractions (u : ℂ) (a b : ℂ × ℂ) : Cov :=
  ⟨‖u‖^2/4,contract u a,conj (contract u b),pairing a b⟩
def joined (a b : Triple) := contractions (a.1-b.1) a.2 b.2

lemma unit_power (u : ℂ) : (∫ t, (u*turn t).re^2/2 ∂unitLaw) = ‖u‖^2/4 := by
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [ofReal_div,ofReal_mul,ofReal_ofNat,wave_real,pow_two]
  rw [integral_div,wave_cross,← pow_two,← ofReal_pow,← normSq_eq_norm_sq,← mul_conj]
  ring

lemma stats_duo (u : ℂ) (a b : ℂ × ℂ) : stats (duo u a b) = contractions u a b := by
  simp only [stats,duo,wave_real,wave_conj,wave_cross,unit_power,contractions,contract,pairing,
    map_div₀,map_ofNat,map_add,map_mul,starRingEnd_self_apply]
  congr 1
  apply Prod.ext
  · simp; ring
  simp;ring

lemma stats_both (a b : Triple) : stats (both a b) = joined a b := stats_duo _ _ _

lemma duo_ct (u : ℂ) (a b : ℂ × ℂ) : Continuous (duo u a b) := by
  unfold duo oscillate turn;fun_prop

lemma duo_axis {w : ℝ} {u : ℂ} {a b : ℂ × ℂ} (hu : ‖u‖ ≤ w)
    (ha : ‖a.1‖+‖a.2‖ ≤ w) (hb : ‖b.1‖+‖b.2‖ ≤ w) : Axis (duo u a b) w := by
  refine ⟨duo_ct _ _ _,fun t => ?_,fun t => ?_⟩
  · simp only [duo,turn_half,mul_neg,neg_re,oscillate_neg,map_neg];rfl
  simp only [duo,Prod.norm_def,max_le_iff,norm_conj]
  refine ⟨(abs_re_le_norm _).trans ?_,(oscillate_le _ _ _).trans ha,(oscillate_le _ _ _).trans hb⟩
  rwa [norm_mul,turn_one,mul_one]
end Osc
end
end PartTriple

section PartSlope
noncomputable section
namespace Osc
open Complex MeasureTheory

structure Peak (f : ℝ → ℂ) (a : ℝ) : Prop where
  attained : ∃ x ∈ interval, ‖f x‖ = a
  le : ∀ x ∈ interval, ‖f x‖ ≤ a

variable {f g h k w : ℝ → ℂ} {a b c d H : ℝ}

lemma peak_exists (hf : Continuous f) : ∃ a, Peak f a := by
  obtain ⟨x,hx,he⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hf.norm.continuousOn
  exact ⟨‖f x‖,⟨x,hx,rfl⟩,fun _ hy => he hy⟩

lemma Peak.nn (ha : Peak f a) : 0 ≤ a :=
  (norm_nonneg _).trans (ha.le 0 ⟨le_rfl,zero_le_one⟩)

lemma Peak.diff (ha : Peak f a) (hb : Peak g b) (hf : Runs f g) (hg : Runs g h)
    (hc : ∀ t ∈ interval, ‖h t‖ ≤ c) (hd : 0 ≤ d) (hs : d ≤ 1/2) :
    d*b ≤ 2*a+c*d^2 := by
  obtain ⟨x,hx,he⟩ := hb.attained
  obtain ⟨y,hy,hyx⟩ := reach hx hd hs
  have ht := hf.diff hg hc hx hy
  have hl := norm_sub_le_norm_sub_add_norm_sub ((y-x:ℝ)*g x) (f y-f x) 0
  rw [sub_zero,norm_mul,norm_real,Real.norm_eq_abs,he,hyx,norm_sub_rev,sub_zero] at hl
  rw [hyx] at ht
  linarith [norm_sub_le (f y) (f x),ha.le _ hy,ha.le _ hx]

lemma scaled_diff {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (ht : 0 < H) (hs : H ≤ 1)
    (h₁ : H/64*b ≤ 2*a+c*(H/64)^2)
    (h₂ : H/8*c ≤ 2*b+d*(H/8)^2)
    (h₃ : H*d ≤ 2*c+e*H^2)
    (h₄ : H*e ≤ (a+b+c+d)/100) : H*b ≤ 300*a := by
  have h₂' := mul_le_mul_of_nonneg_left h₂ ht.le
  have h₃' := mul_le_mul_of_nonneg_left h₃ (sq_nonneg H)
  have h₄' := mul_le_mul_of_nonneg_left h₄ (pow_nonneg ht.le 3)
  have hx := mul_le_of_le_one_left ha (pow_le_one₀ ht.le hs (n := 3))
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hs (by decide : 1 ≤ 3)) hb
  have hz := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hs (by decide : 2 ≤ 3)) hc
  linarith

lemma slope_ode (hf : Runs f g) (hg : Runs g h) (hh : Runs h k) (hk : Runs k w)
    (hw : Continuous w) (hH : 2 ≤ H)
    (he : ∀ t ∈ interval, ‖w t‖ ≤ H/100 * (‖f t‖ + ‖g t‖ + ‖h t‖ + ‖k t‖))
    (ha : Peak f a) : ∀ t ∈ interval, ‖g t‖ ≤ 300*H*a := by
  obtain ⟨b,hb⟩ := peak_exists hg.ct
  obtain ⟨c,hc⟩ := peak_exists hh.ct
  obtain ⟨d,hd⟩ := peak_exists hk.ct
  obtain ⟨e,hew⟩ := peak_exists hw
  have hp : 0 < H := by linarith
  have hs : H⁻¹ ≤ 1/2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have ht : H⁻¹*e ≤ (a+b+c+d)/100 := by
    obtain ⟨x,hx,hv⟩ := hew.attained
    rw [inv_mul_le_iff₀ hp,← hv]
    apply (he x hx).trans
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (add_le_add (ha.le x hx) (hb.le x hx)) (hc.le x hx)) (hd.le x hx)) hp.le) (by norm_num)
  have hl := scaled_diff ha.nn hb.nn hc.nn hd.nn hew.nn (inv_pos.mpr hp) (by linarith)
    (ha.diff hb hf hg hc.le (by positivity) (by linarith [inv_pos.mpr hp]))
    (hb.diff hc hg hh hd.le (by positivity) (by linarith [inv_pos.mpr hp]))
    (hc.diff hd hh hk hew.le (by positivity) hs) ht
  rw [inv_mul_le_iff₀ hp] at hl
  exact fun t ht => (hb.le t ht).trans (hl.trans_eq (by ring))
end Osc
end
end PartSlope

section PartEnergy
noncomputable section
namespace Osc
open Complex MeasureTheory

def energy (f : ℝ → ℂ) := ∫ t in interval, ‖f t‖^2

variable {f g : ℝ → ℂ} {a B : ℝ}

lemma energy_nn (f : ℝ → ℂ) : 0 ≤ energy f := integral_nonneg (fun _ => sq_nonneg _)
lemma Peak.energy (ha : Peak f a) (hf : Runs f g) (hB : 1 ≤ B)
    (hb : ∀ x ∈ interval, ‖g x‖ ≤ B*a) :
    a^2 ≤ 8*B*Osc.energy f := by
  have hp : 0 < B := by linarith
  let d : ℝ := (2*B)⁻¹
  have hd : 0 ≤ d := by unfold d; positivity
  have hs : d ≤ 1/2 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  obtain ⟨x,hx,hx'⟩ := ha.attained
  obtain ⟨y,hy,hyx⟩ := reach hx hd hs
  let S := Set.Icc (min x y) (max x y)
  have hsub : S ⊆ interval := Set.Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have hl : max x y - min x y = d := by
    rw [← hyx,max_sub_min_eq_abs,abs_sub_comm]
  have he (t : ℝ) (ht : t ∈ S) : (a/2)^2 ≤ ‖f t‖^2 := by
    have hh : |x-t| ≤ d := by
      obtain ⟨h₁,h₂⟩ := ht
      rw [abs_le]
      constructor <;> linarith [min_le_left x y,le_max_left x y]
    have hh' := (hf.lip hb hx (hsub ht)).trans
      (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le ha.nn))
    have h₀ : B*a*d = a/2 := by unfold d;field_simp
    apply pow_le_pow_left₀ (by have := ha.nn;positivity)
    linarith [norm_le_norm_sub_add (f x) (f t)]
  have hi : IntegrableOn (fun t => ‖f t‖^2) interval := (hf.ct.norm.pow 2).integrableOn_Icc
  have hh : (∫ _ : ℝ in S, (a/2)^2) ≤ Osc.energy f :=
    (setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hi.mono_set hsub) measurableSet_Icc he).trans
        (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall (fun _ hx => hsub hx)))
  dsimp only [S] at hh
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le min_le_max,hl] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*B))
  unfold d
  exact le_of_eq (by field_simp; ring)
end Osc
end
end PartEnergy

section PartOde
noncomputable section
namespace Osc.Band
open Complex

def e1 (a b c d : ℂ) := a+b+c+d
def e2 (a b c d : ℂ) := a*b+c*d+(a+b)*(c+d)
def e3 (a b c d : ℂ) := a*b*(c+d)+c*d*(a+b)
def e4 (a b c d : ℂ) := a*b*c*d

def Ode (a b c d : ℂ) (f : ℕ → ℂ) :=
  f 4 = e1 a b c d*f 3-e2 a b c d*f 2+e3 a b c d*f 1-e4 a b c d*f 0

def stem (A a : ℂ) (n : ℕ) (t : ℝ) := A*a^n * Complex.exp ((t:ℂ)*a)

lemma stem_runs (A a : ℂ) (n : ℕ) : Runs (stem A a n) (stem A a (n+1)) := by
  intro t
  have hd := ((((hasDerivAt_id' t).ofReal_comp).mul_const a).cexp).const_mul (A*a^n)
  convert hd using 1
  · rfl
  unfold stem;rw [pow_succ,ofReal_one];ring

variable {a b c d : ℂ} {D : ℝ} {u v : ℕ → ℂ}

lemma Ode.add (hu : Ode a b c d u) (hv : Ode a b c d v) :
    Ode a b c d (fun n => u n + v n) := by
  unfold Ode at *
  dsimp only
  rw [hu,hv];ring

lemma stem_ode (A x : ℂ) (t : ℝ) (hx : (x-a)*(x-b)*(x-c)*(x-d)=0) :
    Ode a b c d (fun n => stem A x n t) := by
  unfold Ode stem e1 e2 e3 e4
  linear_combination A*Complex.exp ((t:ℂ)*x)*hx

lemma coefs (hs : 1 ≤ D) (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (hc : ‖c‖ ≤ D) (hd : ‖d‖ ≤ D) :
    ‖e1 a b c d‖ ≤ 6*D^4 ∧ ‖e2 a b c d‖ ≤ 6*D^4 ∧
    ‖e3 a b c d‖ ≤ 6*D^4 ∧ ‖e4 a b c d‖ ≤ 6*D^4 := by
  have hx := pow_le_pow_right₀ hs (by decide : 1 ≤ 4)
  have hy := pow_le_pow_right₀ hs (by decide : 2 ≤ 4)
  have hz := pow_le_pow_right₀ hs (by decide : 3 ≤ 4)
  have hp := one_le_pow₀ hs (n := 4)
  open Jet in
    exact ⟨(bound_add (bound_add (bound_add ha hb) hc) hd).trans (by linarith),
      (bound_add (bound_add (bound_mul ha hb) (bound_mul hc hd))
        (bound_mul (bound_add ha hb) (bound_add hc hd))).trans (by linarith),
      (bound_add (bound_mul (bound_mul ha hb) (bound_add hc hd))
        (bound_mul (bound_mul hc hd) (bound_add ha hb))).trans (by linarith),
      (bound_mul (bound_mul (bound_mul ha hb) hc) hd).trans (by linarith)⟩

lemma Ode.bound (hu : Ode a b c d u) (hs : 1 ≤ D)
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (hc : ‖c‖ ≤ D) (hd : ‖d‖ ≤ D) :
    ‖u 4‖ ≤ 600*D^4/100 * (‖u 0‖+‖u 1‖+‖u 2‖+‖u 3‖) := by
  obtain ⟨h1,h2,h3,h4⟩ := coefs hs ha hb hc hd
  have h₂ := Jet.bound_mul h2 (le_refl ‖u 2‖)
  have h₄ := Jet.bound_mul h4 (le_refl ‖u 0‖)
  unfold Ode at hu
  rw [hu,sub_eq_add_neg,sub_eq_add_neg]
  apply (Jet.bound_add (Jet.bound_add (Jet.bound_add
    (Jet.bound_mul h1 (le_refl ‖u 3‖)) ((norm_neg _).trans_le h₂))
    (Jet.bound_mul h3 (le_refl ‖u 1‖))) ((norm_neg _).trans_le h₄)).trans_eq
  ring
end Osc.Band
end
end PartOde

section PartFour
noncomputable section
namespace Osc
open Complex

lemma Runs.sum {f g h k : ℝ → ℂ} (hf : Runs f g) (hh : Runs h k) :
    Runs (fun x => f x + h x) (fun x => g x + k x) := fun x => (hf x).add (hh x)

namespace Band

def four (A a B b C c E d : ℂ) (n : ℕ) (t : ℝ) :=
  (stem A a n t + stem B b n t) + (stem C c n t + stem E d n t)
def fee (D : ℝ) := 2000000 * D^4
lemma fee_large {D : ℝ} (h : 1 ≤ D) : 1 ≤ fee D := by
  unfold fee;linarith [one_le_pow₀ h (n := 4)]

lemma four_runs (A a B b C c E d : ℂ) (n : ℕ) :
    Runs (four A a B b C c E d n) (four A a B b C c E d (n+1)) :=
  ((stem_runs A a n).sum (stem_runs B b n)).sum ((stem_runs C c n).sum (stem_runs E d n))

lemma four_ode (A a B b C c E d : ℂ) (t : ℝ) :
    Ode a b c d (fun n => four A a B b C c E d n t) := by
  have ha := stem_ode (a := a) (b := b) (c := c) (d := d) A a t (by simp)
  have hb := stem_ode (a := a) (b := b) (c := c) (d := d) B b t (by simp)
  have hc := stem_ode (a := a) (b := b) (c := c) (d := d) C c t (by simp)
  have hd := stem_ode (a := a) (b := b) (c := c) (d := d) E d t (by simp)
  exact (ha.add hb).add (hc.add hd)

structure Cost (f : ℝ → ℂ) (P s : ℝ) : Prop where
  peak : Peak f s
  large : 1 ≤ P
  ct : Continuous f
  speed : ∀ t ∈ interval, ‖deriv f t‖ ≤ P*s
  lip : ∀ t ∈ interval, ∀ u ∈ interval, ‖f t-f u‖ ≤ P*s*|t-u|
  lo : s^2 ≤ P*energy f

lemma four_cost {A a B b C c E d : ℂ} {s D : ℝ} (hs : 1 ≤ D)
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (hc : ‖c‖ ≤ D) (hd : ‖d‖ ≤ D)
    (hp : Peak (four A a B b C c E d 0) s) :
    Cost (four A a B b C c E d 0) (fee D) s := by
  have hh := one_le_pow₀ hs (n := 4)
  have hr := four_runs A a B b C c E d
  have he := slope_ode (hr 0) (hr 1) (hr 2) (hr 3) (hr 4).ct
    (show 2 ≤ 600*D^4 by linarith) (fun t _ => (four_ode _ _ _ _ _ _ _ _ t).bound hs ha hb hc hd) hp
  have h₁ : 300*(600*D^4) ≤ fee D := by unfold fee;linarith
  have hm := fun t ht => (he t ht).trans (mul_le_mul_of_nonneg_right h₁ hp.nn)
  refine ⟨hp,fee_large hs,(hr 0).ct,fun t ht => ?_,fun t ht u hu => (hr 0).lip hm ht hu,?_⟩
  · rw [(hr 0 t).deriv];exact hm t ht
  exact (hp.energy (hr 0) (by linarith) he).trans (mul_le_mul_of_nonneg_right
    (by unfold fee;linarith) (energy_nn _))
end Band
end Osc
end
end PartFour
