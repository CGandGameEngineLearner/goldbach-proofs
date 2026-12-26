import Conjectures.TriangleLogSaving.Br01.Z36LocalClt
import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z17Tone

section PartActualSingle
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j q : ℝ} {a : ℤ}

def Spec.jump (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :=
  S.avgNote j p x - S.avgNote j (flipRay p) x

lemma Point.tail (h : Point S b p) (hl : Level S b j a) (hp : ¬ Lite b p) :
    Mom (law K) 2 (S.avgNote j p) (b.w (-300000000000)*soft p) :=
  (h.note hl).weak (b.weight (h.huge hp) (by decide))

lemma Point.nearNote (h : Point S b p) (hl : Level S b j a) (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.avgNote j p x-S.mainNote j p x)
      (b.w (-300000000000)*soft p) :=
  ((h.spot hp).note hl).weak (b.weight h.soft_lb (by decide))

lemma Point.size (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (S.avgNote j p) (b.w 255*soft p) := by
  by_cases hp : Lite b p
  · obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
    exact ((hq.main.enlarge (soft_ge p)).via_diff (h.nearNote hl hp)).weak
      (b.pair (soft_pos p).le (by decide) (by decide))
  exact (h.tail hl hp).pad (soft_pos p).le (by decide)

lemma Point.plain (h : Point S b p) (hl : Level S b j 525000) (ht : p.1 ∈ tile j 4)
    (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.avgNote j p x-Osc.plain j p) (b.w (-640000)*soft p) := by
  obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
  exact (h.nearNote hl hp).link ((hq.plain le_rfl).enlarge (soft_ge _))
    (soft_pos _).le (by decide) (by decide)

lemma Point.aim (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4)
    (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.jump j p x-Osc.aim j p (S.bias b j x))
      (b.w (a-2340000)*soft p) := by
  obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
  have hh := h.flip.nearNote hl (Lite.flip.mpr hp)
  rw [soft_flip] at hh
  have hm := (h.nearNote hl hp).sub hh
  simp only [sub_sub_sub_comm (S.avgNote j p _) (S.mainNote j p _)] at hm
  exact (hm.weak (b.pair (soft_pos p).le (k := -200000000000) (by decide) (by decide))).link
    (hq.aim.enlarge (soft_ge _)) (soft_pos _).le (by have := hl.lo;omega) (by omega)

lemma Point.jump_tail (h : Point S b p) (hl : Level S b j a) (hp : ¬ Lite b p) :
    Mom (law K) 2 (S.jump j p) (b.w (-200000000000)*soft p) := by
  have hh := h.flip.tail hl (mt Lite.flip.mp hp)
  rw [soft_flip] at hh
  exact ((h.tail hl hp).sub hh).weak (b.pair (soft_pos p).le (by decide) (by decide))
end Osc
end
end PartActualSingle

section PartActualNear
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

def blend (j : ℝ) (p r : Ray) := mask j p r + double p r
lemma blend_pos (j : ℝ) (p r : Ray) : 0 < blend j p r := add_pos (mask_pos ..) (double_pos ..)
lemma blend_ge (j : ℝ) (p r : Ray) : double p r ≤ blend j p r :=
  le_add_of_nonneg_left (mask_pos ..).le

lemma Point.exchange (h : Point S b p) (h' : Point T b p) (hl : Level S b j 525000)
    (hl' : Level T b j 525000) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (fun x => S.avgNote j p x-T.avgNote j p x)
      (b.w (-630000)*soft p) := by
  by_cases hp : Lite b p
  · exact (h.plain hl ht hp).parallel (h'.plain hl' ht hp) (soft_pos _).le (by decide) (by decide)
  exact ((h.tail hl hp).sub (h'.tail hl' hp)).weak (b.pair (soft_pos _).le (by decide) (by decide))

lemma Point.equalize (h : Point S b p) (hr : Point S b r) (hl : Level S b j 525000)
    (hk : Level S b k 525000) (ht : p.1 ∈ tile j 4) (hu : r.1 ∈ tile k 4)
    (hh : |k-j| ≤ b.w 1000) (hp : Lite b p ∧ Lite b r) :
    Mom (law K) 2 (fun x => S.avgTwo j j p r x - twin j p r)
      (b.w (-520000)*blend j p r) := by
  obtain ⟨q,hq⟩ := (h.spot hp.1).tip hl ht
  obtain ⟨v,hv⟩ := (hr.spot hp.2).tip hk hu
  obtain ⟨s,hs⟩ := near_exists hq hv hh
  have hb := (h.double_lb hr).trans (blend_ge j p r)
  have he := ((h.spot hp.1).two (hr.spot hp.2) hl hl).weak
    (b.weight hb (k := -300000000000) (by decide))
  exact he.link (hs.main.enlarge (le_add_of_nonneg_right (double_pos p r).le))
    (blend_pos j p r).le (by decide) (by decide)

lemma Point.exchangeTwo (h : Point S b p) (hr : Point S b r)
    (h' : Point T b p) (hr' : Point T b r) (hl : Level S b j 525000)
    (hk : Level S b k 525000) (hl' : Level T b j 525000) (hk' : Level T b k 525000)
    (ht : p.1 ∈ tile j 4) (hu : r.1 ∈ tile k 4) (hh : |k-j| ≤ b.w 1000) :
    Mom (law K) 2 (fun x => S.avgTwo j j p r x - T.avgTwo j j p r x)
      (b.w (-510000)*blend j p r) := by
  by_cases hp : Lite b p ∧ Lite b r
  · exact (h.equalize hr hl hk ht hu hh hp).parallel (h'.equalize hr' hl' hk' ht hu hh hp)
      (blend_pos j p r).le (by decide) (by decide)
  exact ((h.two hr hl hl).sub (h'.two hr' hl' hl')).weak
    ((b.add (k := 6000001) le_rfl le_rfl).trans
      (b.weight ((h.large_pair hr hp).trans (blend_ge ..)) (by decide)))
end Osc
end
end PartActualNear

section PartMixture
noncomputable section
namespace Osc
open MeasureTheory Filter
open scoped ENNReal
variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {F : X → Y → E} {n : ℕ} {A : ℝ} {B : Y → ℝ}

lemma Mom.weighted_pos (hn : 1 ≤ n) (ha : 0 ≤ A) (hb : ∀ y, 0 < B y) (hi : Integrable B ν)
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hh : ∀ᵐ y ∂ν, Mom μ n (fun x => F x y) (A*B y)) :
    Mom μ n (fun x => ∫ y, F x y ∂ν) (A * ∫ y, B y ∂ν) := by
  let ρ := ν.withDensity (fun y => ENNReal.ofReal (B y))
  let G := fun x y => (B y)⁻¹ • F x y
  have hρ : ρ ≪ ν := withDensity_absolutelyContinuous _ _
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hi.2
  have he {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (g : Y → V) :
      (∫ y, g y ∂ρ) = ∫ y, B y • g y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hb _).le]
  have ht : ρ.real Set.univ = ∫ y, B y ∂ν := by
    simpa [integral_const] using he (fun _ => (1:ℝ))
  have hg : AEStronglyMeasurable (Function.uncurry G) (μ.prod ρ) := by
    have hc : μ.prod ρ ≪ μ.prod ν := Measure.AbsolutelyContinuous.rfl.prod hρ
    apply AEStronglyMeasurable.mono_ac hc
    exact (hi.aemeasurable.inv.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).smul hm
  have hu : ∀ᵐ y ∂ρ, Mom μ n (fun x => G x y) A := by
    filter_upwards [hρ.ae_le hh] with y hy
    have hx := hy.smul (B y)⁻¹
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb y)),mul_left_comm,
      inv_mul_cancel₀ (hb y).ne',show A*1=A by ring] at hx
    exact hx
  have hr := Mom.integral hn ha hg hu
  have hfun (x : X) : (∫ y, G x y ∂ρ) = ∫ y, F x y ∂ν := by
    rw [he]
    exact integral_congr_ae (Eventually.of_forall fun y => smul_inv_smul₀ (hb y).ne' _)
  simp only [hfun,ht] at hr
  exact hr

lemma Mom.weighted (hn : 1 ≤ n) (ha : 0 ≤ A) (hb : ∀ y, 0 ≤ B y) (hi : Integrable B ν)
    (hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hh : ∀ᵐ y ∂ν, Mom μ n (fun x => F x y) (A*B y)) :
    Mom μ n (fun x => ∫ y, F x y ∂ν) (A * ((∫ y, B y ∂ν)+1)) := by
  let t := (1+ν.real Set.univ)⁻¹
  have ht : 0 < t := by unfold t;positivity
  have he : ν.real Set.univ * t ≤ 1 := by
    rw [show t = _ from rfl,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hx := Mom.weighted_pos hn ha (fun y => add_pos_of_nonneg_of_pos (hb y) ht)
    (hi.add (integrable_const _)) hm (hh.mono (fun y hy =>
      hy.weak (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) ha)))
  apply hx.weak
  rw [integral_add hi (integrable_const t),integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) ha
end Osc
end
end PartMixture

section PartRepr
noncomputable section
namespace Osc
open MeasureTheory Filter Complex
open scoped ComplexConjugate
variable {X P Q : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Q]
variable {μ : Measure X} {ν : Measure P} {τ : Measure Q}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]

omit [IsFiniteMeasure μ] in
lemma lp_conj {f : X → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => conj (f x)) 2 μ :=
  hf.of_le (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

omit [IsFiniteMeasure μ] in
lemma lp_left {f : X × P → ℂ} (hf : MemLp f 2 (μ.prod ν))
    (τ : Measure Q) [IsFiniteMeasure τ] :
    MemLp (fun u : X × P × Q => f (u.1,u.2.1)) 2 (μ.prod (ν.prod τ)) :=
  (hf.comp_fst τ).comp_measurePreserving
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν τ))

lemma lp_right {f : X × Q → ℂ} (hf : MemLp f 2 (μ.prod τ))
    (ν : Measure P) [IsFiniteMeasure ν] :
    MemLp (fun u : X × P × Q => f (u.1,u.2.2)) 2 (μ.prod (ν.prod τ)) := by
  have hs : MeasurePreserving Prod.swap (ν.prod τ) (τ.prod ν) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact (lp_left hf ν).comp_measurePreserving ((MeasurePreserving.id μ).prod hs)

structure Repr (μ : Measure X) (ν : Measure P) (W : X → ℂ) (A : X → P → ℂ) : Prop where
  lp : MemLp (Function.uncurry A) 2 (μ.prod ν)
  rep : ∀ᵐ x ∂μ, W x = ∫ p, A x p ∂ν

variable {W Z : X → ℂ} {A : X → P → ℂ} {B : X → Q → ℂ}

lemma Repr.int (h : Repr μ ν W A) : Integrable (Function.uncurry A) (μ.prod ν) :=
  h.lp.integrable (by norm_num)
lemma Repr.mean (h : Repr μ ν W A) :
    (∫ x, W x ∂μ) = ∫ p, ∫ x, A x p ∂μ ∂ν :=
  (integral_congr_ae h.rep).trans (integral_integral_swap h.int)
lemma Repr.avg (h : Repr μ ν W A) : Integrable (fun p => ∫ x, A x p ∂μ) ν :=
  h.int.integral_prod_right

def cross (A : X → P → ℂ) (B : X → Q → ℂ) (x : X) (u : P × Q) :=
  A x u.1 * conj (B x u.2)

lemma Repr.cross_int (h : Repr μ ν W A) (g : Repr μ τ Z B) :
    Integrable (Function.uncurry (cross A B)) (μ.prod (ν.prod τ)) :=
  (lp_left h.lp τ).integrable_mul (lp_conj (lp_right g.lp ν))

lemma Repr.cross_avg (h : Repr μ ν W A) (g : Repr μ τ Z B) :
    Integrable (fun u => ∫ x, cross A B x u ∂μ) (ν.prod τ) :=
  (h.cross_int g).integral_prod_right

lemma Repr.pair (h : Repr μ ν W A) (g : Repr μ τ Z B) :
    (∫ x, W x * conj (Z x) ∂μ) = ∫ u, ∫ x, cross A B x u ∂μ ∂ν.prod τ := by
  refine Eq.trans ?_ (integral_integral_swap (f := cross A B) (h.cross_int g))
  refine integral_congr_ae ?_
  filter_upwards [h.rep,g.rep] with x hx hy
  rw [hx,hy,← integral_conj]
  exact (integral_prod_mul (A x) (fun q => conj (B x q))).symm
end Osc
end
end PartRepr

section PartForm
noncomputable section
namespace Osc
open MeasureTheory Filter
open scoped ComplexConjugate
variable {X P Q : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Q]
  {μ : Measure X} {ν : Measure P} {τ : Measure Q}
  {W Z : X → ℂ} {A B : X → P → ℂ} {C : X → Q → ℂ} {R : P → ℝ} {n : ℕ} {D : ℝ}

lemma Mom.eq_ae (h : Mom μ n W D) (he : W =ᵐ[μ] Z) : Mom μ n Z D :=
  h.via (h.meas.congr he) (he.mono fun x hx => by rw [hx])

lemma mp_int {g : P → Q} (hg : MeasurePreserving g ν τ) {F : Q → ℂ} (hf : Integrable F τ) :
    (∫ p, F (g p) ∂ν) = ∫ q, F q ∂τ := by
  have hi : AEStronglyMeasurable F (Measure.map g ν) := hg.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← integral_map hg.aemeasurable hi,hg.map_eq]

structure Form (μ : Measure X) (ν : Measure P) (W : X → ℂ) (A : X → P → ℂ) : Prop where
  int : Integrable (Function.uncurry A) (μ.prod ν)
  rep : ∀ᵐ x ∂μ, W x = ∫ p, A x p ∂ν

variable [IsFiniteMeasure ν] [IsFiniteMeasure τ]
lemma Form.plus [IsFiniteMeasure μ] (h : Form μ ν W A) (g : Form μ ν Z B) : Form μ ν
    (fun x => W x + Z x) (fun x p => A x p + B x p) := by
  refine ⟨h.int.add g.int,?_⟩
  filter_upwards [h.rep,g.rep,h.int.prod_right_ae,g.int.prod_right_ae] with x hx hy hi hj
  rw [hx,hy];exact (integral_add hi hj).symm

lemma Form.diff [IsFiniteMeasure μ] (h : Form μ ν W A) (g : Form μ ν Z B) : Form μ ν
    (fun x => W x - Z x) (fun x p => A x p - B x p) := by
  refine ⟨h.int.sub g.int,?_⟩
  filter_upwards [h.rep,g.rep,h.int.prod_right_ae,g.int.prod_right_ae] with x hx hy hi hj
  rw [hx,hy];exact (integral_sub hi hj).symm

lemma Form.shift [IsFiniteMeasure μ] (h : Form μ ν W A) {g : Q → P}
    (hg : MeasurePreserving g τ ν) : Form μ τ W (fun x q => A x (g q)) := by
  have he := (MeasurePreserving.id μ).prod hg
  refine ⟨(he.integrable_comp h.int.aestronglyMeasurable).mpr h.int,?_⟩
  filter_upwards [h.rep,h.int.prod_right_ae] with x hx hi
  rw [hx];exact (mp_int hg hi).symm

lemma Form.cost [IsProbabilityMeasure μ] (h : Form μ ν W A)
    (hn : 1 ≤ n) (hd : 0 ≤ D) (hr : ∀ p, 0 ≤ R p) (hi : Integrable R ν)
    (hh : ∀ᵐ p ∂ν, Mom μ n (fun x => A x p) (D*R p)) :
    Mom μ n W (D*((∫ p, R p ∂ν)+1)) :=
  (Mom.weighted hn hd hr hi h.int.aestronglyMeasurable hh).eq_ae (h.rep.mono fun _ hx => hx.symm)

variable [IsFiniteMeasure μ]
lemma Repr.form (h : Repr μ ν W A) : Form μ ν W A := ⟨h.int,h.rep⟩
lemma Repr.cross (h : Repr μ ν W A) (g : Repr μ τ Z C) :
    Form μ (ν.prod τ) (fun x => W x * conj (Z x)) (Osc.cross A C) := by
  refine ⟨h.cross_int g,?_⟩
  filter_upwards [h.rep,g.rep] with x hx hy
  rw [hx,hy,← integral_conj]
  exact (integral_prod_mul (A x) (fun q => conj (C x q))).symm
end Osc
end
end PartForm

section PartProject
noncomputable section
namespace Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {P : Type} [MeasurableSpace P] {ν : Measure P} [IsFiniteMeasure ν]
    {W : X K → ℂ} {A : X K → P → ℂ}

def project (s : Finset ℕ) (W : X K → ℂ) (x : X K) := ∫ y, W (renew s x y) ∂law K
def down (s : Finset ℕ) (A : X K → P → ℂ) (x : X K) (p : P) :=
  ∫ y, A (renew s x y) p ∂law K

lemma project_mean (s : Finset ℕ) (hi : Integrable W (law K)) :
    (∫ x, W x ∂law K) = ∫ x, project s W x ∂law K := choose_int _ hi

lemma project_mp (s : Finset ℕ) (ν : Measure P) [IsFiniteMeasure ν] :
    MeasurePreserving (fun u : (X K × P) × X K => (renew s u.1.1 u.2,u.1.2))
      (((law K).prod ν).prod (law K)) ((law K).prod ν) := by
  have hs : MeasurePreserving Prod.swap (ν.prod (law K)) ((law K).prod ν) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have ha := measurePreserving_prodAssoc (law K) ν (law K)
  have hb := ((MeasurePreserving.id (law K)).prod hs).comp ha
  have hc := (MeasurePreserving.symm _ (measurePreserving_prodAssoc (law K) (law K) ν)).comp hb
  exact ((renew_mp s).prod (MeasurePreserving.id ν)).comp hc

lemma Form.down (h : Form (law K) ν W A) (s : Finset ℕ) :
    Form (law K) ν (project s W) (Osc.down s A) := by
  have hp := project_mp (K := K) s ν
  have hi := (hp.integrable_comp h.int.aestronglyMeasurable).mpr h.int
  refine ⟨hi.integral_prod_left,?_⟩
  have hx := Measure.ae_ae_of_ae_prod ((renew_mp s).quasiMeasurePreserving.ae h.rep)
  have hr := ((renew_mp (K := K) s).prod (MeasurePreserving.id ν)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc (law K) (law K) ν))
  have hj := (hr.integrable_comp h.int.aestronglyMeasurable).mpr h.int
  filter_upwards [hx,hj.prod_right_ae] with x he ht
  exact (integral_congr_ae he).trans (integral_integral_swap (f := fun y p => A (renew s x y) p) ht)

lemma Repr.down (h : Repr (law K) ν W A) (s : Finset ℕ) :
    Repr (law K) ν (project s W) (Osc.down s A) := by
  have hx := h.lp.comp_measurePreserving (project_mp (K := K) s ν)
  let f := fun u : (X K × P) × X K => A (renew s u.1.1 u.2) u.1.2
  have hm : Mom (((law K).prod ν).prod (law K)) 2 f
      (lpNorm f (2:ℕ) (((law K).prod ν).prod (law K))) := ⟨by decide,by simpa using! hx,le_rfl⟩
  refine ⟨?_,(h.form.down s).rep⟩
  have hu := hm.over.mem
  simpa using! hu
end Osc
end
end PartProject

section PartSpectral
noncomputable section
namespace Osc
open MeasureTheory Complex Filter
variable {ι : Type} [Fintype ι] {j A : ℝ} {F : (ι → ℝ) → ℂ → ℂ} {f : ℂ → ℂ}

lemma cont_scan_help {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {P : Y → Ray} {g e : Y → ℂ} (hp : Continuous P)
    (hv : ContinuousOn g S) (hw : ContinuousOn e S) (r : ℝ)
    (hf : Continuous (front f)) :
    ContinuousOn (fun y => front f (P y) *
      osc (P y).2.1 (P y).2.2 ((r:ℂ)*g y) ((r:ℂ)*e y)) S := by
  apply ((hf.comp hp).continuousOn).mul
  have h₁ := (continuous_snd.comp hp).continuousOn (s := S)
  have h₂ := (continuousOn_const (c := (r:ℂ))).mul hv
  have h₃ := (continuousOn_const (c := (r:ℂ))).mul hw
  simpa only [Function.comp_def,Pi.mul_apply] using osc_ct.comp_continuousOn (h₁.prodMk (h₂.prodMk h₃))

lemma scan_aesm (hg : Pack (tile j 4) F) (ht : Test (tile j 4) f A) (R r : ℝ) :
    AEStronglyMeasurable (fun u : (ι → ℝ) × Ray => scan f r (F u.1) u.2)
      ((cube ι).prod (rays j R)) := by
  let S : Set ((ι → ℝ) × Ray) := {u | u.2.1 ∈ tile j 4}
  have hs : MeasurableSet S := (tile_comp j 4).measurableSet.preimage
    (measurable_fst.comp measurable_snd)
  have he : ∀ᵐ u ∂(cube ι).prod (rays j R), u ∈ S :=
    Measure.quasiMeasurePreserving_snd.ae ((rays_ae j R).mono (fun _ h => h.1))
  let g (u : (ι → ℝ) × Ray) := (u.1,u.2.1)
  have hc : Continuous g := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hm : Set.MapsTo g S (Set.univ ×ˢ tile j 4) := fun _ hu => ⟨Set.mem_univ _,hu⟩
  have hv := hg.joint.comp hc.continuousOn hm
  have hw := hg.derivs.comp hc.continuousOn hm
  rw [← Measure.restrict_eq_self_of_ae_mem he]
  apply ContinuousOn.aestronglyMeasurable _ hs
  have hv' : ContinuousOn (fun u : (ι → ℝ) × Ray => F u.1 u.2.1) S := hv
  have hw' : ContinuousOn (fun u : (ι → ℝ) × Ray => deriv (F u.1) u.2.1) S := hw
  exact cont_scan_help continuous_snd hv' hw' r (front_ct ht.sm)

lemma cube_ae (ι : Type) [Fintype ι] : ∀ᵐ x ∂cube ι, x ∈ Set.Icc (0:ι → ℝ) 1 := by
  rw [cube_eq];exact ae_restrict_mem measurableSet_Icc

lemma scan_lp (hg : Pack (tile j 4) F) (ht : Test (tile j 4) f A) (R r : ℝ) :
    MemLp (fun u : (ι → ℝ) × Ray => scan f r (F u.1) u.2) 2
      ((cube ι).prod (rays j R)) := by
  obtain ⟨B,hb⟩ := ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).prod hg.comp).exists_bound_of_continuousOn
    (hg.derivs.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))
  apply (((rays_lp j R).comp_snd (cube ι)).const_mul (A/mass*2*|r| * B)).of_le
    (scan_aesm hg ht R r)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cube_ae ι),
    Measure.quasiMeasurePreserving_snd.ae (rays_ae j R)] with u hx hp
  exact (scan_size ht u.2 hp.1 (hb (u.1,u.2.1) ⟨hx,hp.1⟩) r).trans (le_abs_self _)

lemma regular_repr (hg : Pack (tile j 4) F) (ht : Test (tile j 4) f A)
    {R : ℝ} (hr : 0 ≤ R) (r : ℝ) :
    Repr (cube ι) (rays j R) (regular (tile j 4) (fun _ => r^2) f F R)
      (fun x => scan f r (F x)) := by
  have hi := scan_lp hg ht R r
  refine ⟨hi,?_⟩
  filter_upwards [(hi.integrable (by norm_num)).prod_right_ae] with x hx
  exact (kernel_repr _ f F x hr r).trans (rays_formula hx).symm
end Osc
end
end PartSpectral
