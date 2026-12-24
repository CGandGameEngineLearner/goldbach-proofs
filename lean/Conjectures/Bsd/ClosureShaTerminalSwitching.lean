import Mathlib
import Conjectures.Bsd.ClosureExportShaPackC

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/Flags/{Product,ProductFlag}.lean
and Terminal/{Link,Stage,Short,Renew,Interpolate,Switch}.lean.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in that repository.
This version uses the existing Pack C interface and the approved flag calculus.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackA Conjectures.Bsd.ShaPackB

/- Flags/Product -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {ι : Type*}

def WProd (L : ι → Type*) (_w : ι → {r : ℝ // 0 < r}) : Type _ := ∀ i, L i

namespace WProd

variable {L : ι → Type*} {w : ι → {r : ℝ // 0 < r}}

def mk (f : ∀ i, L i) : WProd L w := f

@[simp] lemma mk_apply (f : ∀ i, L i) (i : ι) : (mk f : WProd L w) i = f i := rfl

lemma ext {x y : WProd L w} (h : ∀ i, x i = y i) : x = y :=
  congrArg mk (funext h)

variable [∀ i, RankLat (L i)]

instance : CompleteLattice (WProd L w) :=
  inferInstanceAs (CompleteLattice (∀ i, L i))

lemma le_iff (x y : WProd L w) : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

@[simp] lemma bot_apply (i : ι) : (⊥ : WProd L w) i = ⊥ := rfl
@[simp] lemma top_apply (i : ι) : (⊤ : WProd L w) i = ⊤ := rfl

@[simp] lemma inf_apply (x y : WProd L w) (i : ι) : (x ⊓ y) i = x i ⊓ y i := rfl
@[simp] lemma sup_apply (x y : WProd L w) (i : ι) : (x ⊔ y) i = x i ⊔ y i := rfl

variable [Fintype ι]

instance : ValLat (WProd L w) where
  len x := ∑ i, (w i).1 * len (x i)
  len_mono _ _ h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (len_mono (h i)) (w i).2.le
  len_val x y := by
    simp only [inf_apply, sup_apply, ← Finset.sum_add_distrib, ← mul_add, len_val]

lemma len_eq (x : WProd L w) : len x = ∑ i, (w i).1 * len (x i) := rfl

lemma gap_eq (x y : WProd L w) :
    gap x y = ∑ i, (w i).1 * gap (x i) (y i) := by
  simp [gap, len_eq, mul_sub, Finset.sum_sub_distrib]

instance : Strict (WProd L w) where
  strictMono_len := by
    intro x y h
    rw [len_eq, len_eq]
    have : ∃ i, ¬ y i ≤ x i := not_forall.mp h.not_ge
    obtain ⟨i,hi⟩ := this
    exact Finset.sum_lt_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (len_mono (h.le j)) (w j).2.le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (strictMono_len (lt_of_le_not_ge (h.le i) hi)) (w i).2⟩

instance : MetricSpace (WProd L w) := rankMetric _

lemma dist_eq (x y : WProd L w) :
    dist x y = ∑ i, (w i).1 * dist (x i) (y i) := by
  change d1 x y = _
  simp only [dist_eq_d1, d1, gap_eq, mul_add, Finset.sum_add_distrib]

lemma uniformContinuous_apply (i : ι) :
    UniformContinuous (fun x : WProd L w => x i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨_, mul_pos (w i).2 hε, ?_⟩
  intro x y h
  rw [dist_eq] at h
  exact (mul_lt_mul_iff_right₀ (w i).2).mp ((Finset.single_le_sum (fun j _ =>
    mul_nonneg (w j).2.le (dist_nonneg (x := x j) (y := y j))) (Finset.mem_univ i)).trans_lt h)

lemma tendsto_iff {α : Type*} {f : α → WProd L w} {p : Filter α} {x : WProd L w} :
    Tendsto f p (𝓝 x) ↔ ∀ i, Tendsto (fun a => f a i) p (𝓝 (x i)) := by
  refine ⟨fun h i => ((uniformContinuous_apply i).continuous.tendsto _).comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (w i).1)

instance : RankLat (WProd L w) where
  len_bot := by simp [len_eq]
  dist_eq_d1 _ _ := rfl
  strict := inferInstance
  complete := by
    constructor
    intro p hp
    have := hp.1
    choose x h using fun i => cauchy_iff_exists_le_nhds.mp
      (hp.map (uniformContinuous_apply i))
    exact ⟨mk x, tendsto_id'.mp (tendsto_iff.mpr h)⟩

lemma total_eq : total (WProd L w) = ∑ i, (w i).1 * total (L i) := rfl

end WProd
end Conjectures.Bsd.SeedC03.ShaFiniteness

/- Flags/ProductFlag -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness.WProd

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable {w : ι → {r : ℝ // 0 < r}}

lemma push_eval (i : ι) : Push (w i).1⁻¹ (fun U : WProd L w => U i) where
  nonneg := inv_nonneg.mpr (w i).2.le
  bot := rfl
  top := rfl
  gap_le U V := by
    rw [le_inv_mul_iff₀ (w i).2, gap_eq]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (gap_nonneg ..))
      (Finset.mem_univ i)

lemma tailLen_eq (x : ℝ → WProd L w) (t : ℝ) :
    tailLen x t = ∑ i, (w i).1 * tailLen (fun u => x u i) t := by
  simp only [tailLen, len_eq, total_eq, mul_sub, Finset.sum_sub_distrib]
  split <;> simp

lemma isFil_iff (x : ℝ → WProd L w) : IsFil x ↔ ∀ i, IsFil fun t => x t i := by
  refine ⟨fun h i => (push_eval i).isFil h, fun h =>
    ⟨fun _ _ e i => (h i).anti e,
     fun t => tendsto_iff.mpr fun i => (h i).left t, ?_⟩⟩
  simp_rw [tailLen_eq, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  simpa only [mul_left_comm (w i).1] using (h i).tail.const_mul (w i).1

variable [∀ i, FTh (L i)] [FTh (WProd L w)]

def get (x : F (WProd L w)) (i : ι) : F (L i) := pushF (fun U => U i) x

def join (x : ∀ i, F (L i)) : F (WProd L w) :=
  assemble _ fun t => mk fun i => cut (x i) t

lemma cut_get (x : F (WProd L w)) (i : ι) (t : ℝ) :
    cut (get x i) t = cut x t i :=
  (push_eval (w := w) (L := L) i).cut_push (X := F (WProd L w)) (Y := F (L i)) x t

lemma cut_join (x : ∀ i, F (L i)) (t : ℝ) :
    cut (join (w := w) x) t = mk fun i => cut (x i) t :=
  congrFun (cut_assemble ((isFil_iff _).mpr fun i => isFil_cut (x i))) t

@[simp] lemma get_join (x : ∀ i, F (L i)) : get (join (w := w) x) = x :=
  funext fun i => cut_ext fun t => by rw [cut_get, cut_join, mk_apply]

@[simp] lemma join_get (x : F (WProd L w)) : join (get x) = x := by
  apply cut_ext
  intro t
  rw [cut_join]
  apply WProd.ext
  exact fun i => cut_get x i t

variable (x y : F (WProd L w))

lemma le_get_iff : x ≤ y ↔ ∀ i, get x i ≤ get y i := by
  simp only [le_iff_cut, cut_get]
  exact forall_comm

lemma get_ext {x y : F (WProd L w)} (h : ∀ i, get x i = get y i) : x = y := by
  rw [← join_get x, ← join_get y, funext h]

def getIso : F (WProd L w) ≃o (∀ i, F (L i)) where
  toFun := get
  invFun := join
  left_inv := join_get
  right_inv := get_join
  map_rel_iff' := (le_get_iff ..).symm

@[simp] lemma get_zero (i : ι) : get (0 : F (WProd L w)) i = 0 :=
  (push_eval (w := w) (L := L) i).push_zero (X := F (WProd L w)) (Y := F (L i))
@[simp] lemma get_shift (s : ℝ) (i : ι) :
    get (shift x s) i = shift (get x i) s :=
  (push_eval (w := w) (L := L) i).push_shift (X := F (WProd L w)) (Y := F (L i)) ..
@[simp] lemma get_dil (s : ℝ) (i : ι) :
    get (dil s x) i = dil s (get x i) :=
  (push_eval (w := w) (L := L) i).push_dil (X := F (WProd L w)) (Y := F (L i)) ..

@[simp] lemma get_inf (i : ι) : get (x ⊓ y) i = get x i ⊓ get y i :=
  congrFun (getIso.map_inf x y) i
@[simp] lemma get_sup (i : ι) : get (x ⊔ y) i = get x i ⊔ get y i :=
  congrFun (getIso.map_sup x y) i

lemma len_get : len x = ∑ i, (w i).1 * len (get x i) := by
  rw [len_eq_cut]
  have : tailLen (cut x) = fun t => ∑ i, (w i).1 * tailLen (cut (get x i)) t := by
    ext t
    rw [tailLen_eq]
    simp only [tailLen, cut_get]
    rfl
  rw [this, integral_finsetSum _ fun i _ => (integrable_tail _).const_mul _]
  simp only [integral_const_mul, ← len_eq_cut]

lemma gap_get : gap x y = ∑ i, (w i).1 * gap (get x i) (get y i) := by
  rw [gap, len_get, len_get (x ⊓ y)]
  simp only [get_inf, gap, mul_sub, Finset.sum_sub_distrib]

lemma call_get (s : ℝ) :
    call x y s = ∑ i, (w i).1 * call (get x i) (get y i) s := by
  rw [call, gap_get]
  simp only [get_shift, call]

lemma displ_get :
    displ x y = ∑ i, ENNReal.ofReal (w i).1 • displ (get x i) (get y i) := by
  refine displ_unique (integrable_finsetSum_measure.mpr fun i _ =>
    (displ_int ..).smul_measure ENNReal.ofReal_ne_top) fun s => ?_
  rw [call_get, strike, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      ← strike, displ_call]
  · intro i _
    exact (((displ_int ..).sub (integrable_const s)).sup
      (integrable_const 0)).smul_measure ENNReal.ofReal_ne_top

lemma dist_sq_get : dist x y ^ 2 = ∑ i, (w i).1 * dist (get x i) (get y i) ^ 2 := by
  rw [← displ_second (bt_tight x) (bt_tight y), displ_get, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      displ_second (bt_tight _) (bt_tight _)]
  · exact fun i _ => (displ_sq ..).smul_measure ENNReal.ofReal_ne_top

lemma size_sq_get : size x ^ 2 = ∑ i, (w i).1 * size (get x i) ^ 2 := by
  simpa only [size, get_zero] using dist_sq_get x 0

lemma pair_get : pair x y = ∑ i, (w i).1 * pair (get x i) (get y i) := by
  rw [pair, dist_sq_get, size_sq_get x, size_sq_get y]
  simp only [pair, ← mul_div_assoc, mul_add, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma chord_eq (t : I) :
    chord x y t = join fun i => chord (get x i) (get y i) t := by
  symm
  apply eq_chord <;> rw [← sq_le_sq₀ dist_nonneg (mul_nonneg _ dist_nonneg)] <;>
    try exact t.2.1
  all_goals try exact sub_nonneg.mpr t.2.2
  all_goals
    rw [dist_sq_get, mul_pow, dist_sq_get x y, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [get_join]
  · rw [dist_chord_left, mul_pow, mul_left_comm]
  · rw [dist_chord_right, mul_pow, mul_left_comm]

@[simp] lemma get_chord (t : I) (i : ι) :
    get (chord x y t) i = chord (get x i) (get y i) t := by rw [chord_eq, get_join]

@[simp] lemma get_cadd (i : ι) :
    get (cadd x y) i = cadd (get x i) (get y i) := by simp [cadd_eq]

lemma continuous_get : Continuous (get (L := L) (w := w)) :=
  continuous_pi fun i => (push_eval (L := L) (w := w) i).continuous_push
    (X := F (WProd L w)) (Y := F (L i))

lemma continuous_join : Continuous (join (L := L) (w := w)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun y => dist (join (w := w) y) (join x) ^ 2 := by
    simp_rw [dist_sq_get, get_join]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).dist continuous_const).pow 2)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using (h.sqrt.tendsto x)

end Conjectures.Bsd.SeedC03.ShaFiniteness.WProd

/- Terminal/Link -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
open scoped unitInterval
universe u

variable {L : Type u} [RankLat L]
namespace Link

variable {D : Set L} (p : Link D)

theorem nonneg {a b} (ha : a ∈ D) (hb : b ∈ D) : 0 ≤ p.fee a b :=
  (abs_nonneg _).trans (p.bound ha hb)

theorem free_top : p.Free ⊤ ⊤ := ⟨p.top_mem, p.top_mem, p.top⟩

theorem free_bot : p.Free ⊥ ⊥ := ⟨p.bot_mem, p.bot_mem, p.bot⟩

variable {p} {a b c d : L}

theorem Free.len_eq (h : p.Free a b) : len a = len b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp ((p.bound h.left h.right).trans h.zero.le))

theorem Free.lattice (h : p.Free a b) (k : p.Free c d) :
    p.Free (a ⊓ c) (b ⊓ d) ∧ p.Free (a ⊔ c) (b ⊔ d) := by
  have i := p.lattice.infClosed h.left k.left
  have i' := p.lattice.infClosed h.right k.right
  have j := p.lattice.supClosed h.left k.left
  have j' := p.lattice.supClosed h.right k.right
  have l := p.submod h.left h.right k.left k.right
  rw [h.zero, k.zero] at l
  exact ⟨⟨i, i', by linarith [p.nonneg i i', p.nonneg j j']⟩,
    ⟨j, j', by linarith [p.nonneg i i', p.nonneg j j']⟩⟩

variable [FlagTheory.{u}] (p)

def Match (x y : F L) : Prop := ∀ t, p.Free (cut x t) (cut y t)
variable {x y z w : F L} {p}

theorem Match.len_eq (h : p.Match x y) : len x = len y := by
  rw [len_eq_cut, len_eq_cut]
  simp_rw [tailLen, fun t => (h t).len_eq]

theorem Match.cost (h : p.Match x y) : p.cost x y = 0 := by
  simp [Link.cost, fun t => (h t).zero]

theorem Match.shift (h : p.Match x y) (r : ℝ) : p.Match (shift x r) (shift y r) :=
  fun t => by rw [cut_shift, cut_shift]; exact h _

theorem Match.inf (h : p.Match x y) (k : p.Match z w) : p.Match (x ⊓ z) (y ⊓ w) :=
  fun t => by rw [cut_inf, cut_inf]; exact ((h t).lattice (k t)).1

theorem Match.sup (h : p.Match x y) (k : p.Match z w) : p.Match (x ⊔ z) (y ⊔ w) :=
  fun t => by rw [cut_sup, cut_sup]; exact ((h t).lattice (k t)).2

variable (p)

theorem cost_shift (r : ℝ) (x y : F L) : p.cost (shift x r) (shift y r) = p.cost x y := by
  simp_rw [cost, cut_shift]
  exact integral_sub_right_eq_self (fun t => p.fee (cut x t) (cut y t)) _

theorem cost_dil {r : ℝ} (hr : 0 < r) (x y : F L) :
    p.cost (dil r x) (dil r y) = r * p.cost x y := by
  simp_rw [cost, cut_dil hr]
  simpa only [abs_of_pos hr, smul_eq_mul] using
    Measure.integral_comp_div (fun t => p.fee (cut x t) (cut y t)) r

private abbrev Duo (L : Type u) := WProd (fun _ : Bool => L) (fun _ => ⟨1, one_pos⟩)

private def bothCut (a b : L) : Duo L := WProd.mk (fun i => if i then b else a)

private def both (x y : F L) : F (Duo L) := WProd.join (fun i => if i then y else x)

private theorem both_cut (x y : F L) (t : ℝ) :
    cut (both x y) t = bothCut (cut x t) (cut y t) := by
  rw [both, WProd.cut_join]
  exact WProd.ext (by rintro (_|_) <;> rfl)

private theorem both_chord (x y z w : F L) (t : I) :
    both (chord x z t) (chord y w t) = chord (both x y) (both z w) t := by
  apply WProd.get_ext
  rintro (_|_) <;> rw [both, WProd.get_join, WProd.get_chord,
    both, both, WProd.get_join, WProd.get_join] <;> rfl

theorem cost_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hz : SimpleOn D z) (hw : SimpleOn D w) (t : I) :
    p.cost (chord x z t) (chord y w t) ≤
      (1 - (t : ℝ)) * p.cost x y + t * p.cost z w := by
  let U : Set (Duo L) := {a | ∀ i, a i ∈ D}
  have hU : IsSublattice U :=
    ⟨fun _ ha _ hb i => p.lattice.supClosed (ha i) (hb i),
     fun _ ha _ hb i => p.lattice.infClosed (ha i) (hb i)⟩
  have s {x y} (hx : SimpleOn D x) (hy : SimpleOn D y) : SimpleOn U (both x y) := by
    constructor
    · apply (hx.simple.finite.image2 bothCut hy.simple.finite).subset
      rintro _ ⟨r,rfl⟩
      rw [both_cut]
      exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
    · intro r
      rw [both_cut]
      rintro (_|_)
      · exact hx.mem r
      · exact hy.mem r
  let f (a : Duo L) := p.fee (a false) (a true)
  have e (x y) : p.cost x y = spread f (both x y) := by
    rw [spread_eq_integral (show f ⊤ = 0 from p.top)]
    simp_rw [both_cut]
    rfl
  rw [e, e, e, both_chord]
  exact (s hx hy).spread_chord_le (s hz hw) hU p.bot
    (fun _ ha _ hb => p.submod (ha _) (ha _) (hb _) (hb _)) t

end Link
end Terminal
end Conjectures.Bsd.ShaPackC

/- Terminal/Stage -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable {n k : ℕ}
lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
lemma width_pos : 0 < width := add_pos cutoff_pos cutoff_pos
lemma tail_pos : 0 < tail := by norm_num [tail]
@[simp] lemma side_false (i : Fin k) : side i false = i.castSucc := rfl
@[simp] lemma side_true (i : Fin k) : side i true = i.succ := rfl

end Terminal
end Conjectures.Bsd.ShaPackC

/- Terminal/Short -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

namespace Link
open Filter

private theorem area {R M : ℝ} (hR : 0 ≤ R) (w : ℝ → ℝ)
    (hw : Monotone w) (lo : ∀ t, 0 ≤ w t) (hi : ∀ t, w t ≤ M)
    {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ t, |f t| ≤ w t - w (t-R)) :
    |∫ t, f t| ≤ R * M := by
  refine (abs_integral_le_integral_abs).trans ?_
  have hl := tendsto_setIntegral_of_monotone (s := fun a : ℝ => Ioc (-a) a)
    (fun _ => measurableSet_Ioc) (fun _ _ hab => Ioc_subset_Ioc (neg_le_neg hab) hab)
    hf.abs.integrableOn
  have he : (⋃ a : ℝ, Ioc (-a) a) = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr ⟨|x| + 1, by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  rw [he, setIntegral_univ] at hl

  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have e : -a ≤ a := by linarith
  rw [← intervalIntegral.integral_of_le e]
  have i {s t} : IntervalIntegrable w volume s t := hw.intervalIntegrable
  have j : IntervalIntegrable (fun t => w (t - R)) volume (-a) a :=
    Monotone.intervalIntegrable (fun _ _ h => hw (by gcongr))
  apply (intervalIntegral.integral_mono e hf.abs.intervalIntegrable (i.sub j) h).trans
  rw [intervalIntegral.integral_sub i j, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm i i i,
    intervalIntegral.integral_symm _ (-a), intervalIntegral.integral_symm _ a]
  have l : 0 ≤ ∫ t in -a - R..-a, w t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => lo _)
  have u : (∫ t in a-R..a, w t) ≤ ∫ _t in a-R..a, M :=
    intervalIntegral.integral_mono (by linarith) i intervalIntegrable_const hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at u
  linarith

variable {L : Type u} [RankLat L] {D : Set L} {p : Link D}
variable {a b c d a' b' : L}

private theorem fell (hc : c ∈ D) (hd : d ∈ D) (h : p.Free a b) :
    p.fee (a ⊔ c) (b ⊔ d) ≤ p.fee c d := by
  linarith [p.submod h.left h.right hc hd, h.zero, p.nonneg
    (p.lattice.infClosed h.left hc) (p.lattice.infClosed h.right hd)]

private theorem inc (c : L) (ha : a ≤ a') :
    len (a' ⊓ c) - len (a ⊓ c) = len (a' ⊓ (a ⊔ c)) - len a := by
  have h := len_val a' (a ⊔ c)
  rw [← sup_assoc, sup_eq_left.mpr ha] at h
  linarith [len_val a' c, len_val a c]

private theorem drop (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    |(len (a' ⊓ c) - len (a ⊓ c)) - (len (b' ⊓ d) - len (b ⊓ d))| ≤
    p.fee (a ⊔ c) (b ⊔ d) - p.fee (a' ⊔ c) (b' ⊔ d) := by
  rw [inc _ ha, inc _ hb, h.len_eq, sub_sub_sub_cancel_right]
  have i := p.lattice.supClosed h.left hc
  have j := p.lattice.supClosed h.right hd
  apply (p.bound (p.lattice.infClosed h'.left i) (p.lattice.infClosed h'.right j)).trans
  have k := p.submod h'.left h'.right i j
  rw [← sup_assoc, sup_eq_left.mpr ha, ← sup_assoc, sup_eq_left.mpr hb, h'.zero] at k
  linarith

private theorem falls (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    p.fee (a' ⊔ c) (b' ⊔ d) ≤ p.fee (a ⊔ c) (b ⊔ d) :=
  sub_nonneg.mp ((abs_nonneg _).trans (drop hc hd h h' ha hb))

variable [FlagTheory.{u}] {x y x' y' : F L} {R : ℝ}

structure Short (p : Link D) (x y x' y' : F L) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  start : p.Match x y
  stop : p.Match x' y'
  left : x' ∈ Icc x (shift x R)
  right : y' ∈ Icc y (shift y R)

private def tile (x z : F L) : ℝ → ℝ := layer (fun U => pair (ind U) z) x

private theorem quad (x z x' z' y w y' w' : F L) :
    (pair x' z' - pair x z) - (pair y' w' - pair y w) =
      ∫ t, (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t) := by
  unfold tile
  rw [integral_sub ((integrable_layer_pair ..).sub' (integrable_layer_pair ..))
    ((integrable_layer_pair ..).sub' (integrable_layer_pair ..)),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  simp only [integral_layer_pair]

private theorem quad_int (x z x' z' y w y' w' : F L) :
    Integrable (fun t => (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t)) :=
  ((integrable_layer_pair ..).sub (integrable_layer_pair ..)).sub
    ((integrable_layer_pair ..).sub (integrable_layer_pair ..))

theorem Short.indicator (s : p.Short x y x' y' R) (hc : c ∈ D) (hd : d ∈ D) :
    |(pair (ind c) x' - pair (ind c) x) - (pair (ind d) y' - pair (ind d) y)| ≤
    R * p.fee c d := by
  rw [pair_comm _ x', pair_comm _ x, pair_comm _ y', pair_comm _ y, quad]
  refine area s.nonneg (fun t => p.fee (cut x t ⊔ c) (cut y t ⊔ d)) ?_ ?_ ?_ (quad_int ..) ?_
  · intro r t h
    exact falls hc hd (s.start t) (s.start r) (antitone_cut x h) (antitone_cut y h)
  · exact fun t => p.nonneg (p.lattice.supClosed (s.start t).left hc)
      (p.lattice.supClosed (s.start t).right hd)
  · exact fun t => fell hc hd (s.start t)
  intro t
  simp only [tile, layer, pair_ind, sub_sub_sub_cancel_right]
  apply (drop hc hd (s.start t) (s.stop t)
    (le_iff_cut.mp s.left.1 t) (le_iff_cut.mp s.right.1 t)).trans
  refine sub_le_sub le_rfl (falls hc hd (s.stop t) (s.start (t-R)) ?_ ?_) <;> rw [← cut_shift]
  · exact le_iff_cut.mp s.left.2 t
  · exact le_iff_cut.mp s.right.2 t

theorem Short.bound (s : p.Short x y x' y' R)
    {z w : F L} (hz : SimpleOn D z) (hw : SimpleOn D w) :
    |(pair z x' - pair z x) - (pair w y' - pair w y)| ≤ R * p.cost z w := by
  rw [quad, cost, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (quad_int ..).abs
    ((hz.simple.integrable₂ hw.simple p.bot p.top).const_mul R) ?_
  intro t
  have e (v : F L) : pair (anchor 1) v = len v := by rw [pair_comm, pair_anchor, one_mul]
  simp only [tile, layer, ind_top, e, s.start.len_eq, s.stop.len_eq]
  apply le_of_eq_of_le _ (s.indicator (hz.mem t) (hw.mem t))
  congr 1
  ring

end Link
end Terminal
end Conjectures.Bsd.ShaPackC

/- Terminal/Renew -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

lemma act_trim (m : Meter (F L)) (g : Gate) (a x : F L) :
    m.act g (trim a x) = trim (m.act g a) (m.act g x) := by
  have h := (m.action g).embed
  unfold trim Meter.act gateAct
  rw [h.push_sup, h.push_inf, h.toPush.push_shift, h.toPush.push_shift]

namespace Projection
variable (p : Projection m moves M d)

lemma dist_le (x y : F L) : dist (p.showFlag x) (p.showFlag y) ≤ √d * dist x y := by
  simpa only [Projection.showFlag, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
    (p.grade.toPush.lipschitz_push (Y := F M)).dist_le_mul x y

lemma matched (step : Step n k) (b : Bool) {x y}
    (h : ∀ g ∈ moves step b, m.act g x = y) :
    (p.link step b).Match (p.showFlag x) (p.showFlag y) := by
  intro t
  rw [Projection.showFlag, p.grade.toPush.cut_push, p.grade.toPush.cut_push]
  exact p.free step b (fun g hg => by rw [← h g hg]; exact ((m.action g).toPush.cut_push ..).symm)

end Projection

namespace Schedule
variable (s : Schedule m moves S) (p : Projection m moves M d)

abbrev C (j i) := trim (s.A j) (s.D j i)

lemma step_C (j i b g) (hg : g ∈ moves (j,i) b) :
    m.act g (s.C j (side i b)) = s.C j i.castSucc := by
  rw [C, act_trim, s.step_A j i b g hg, s.step_D j i b g hg]

lemma short (j i b) :
    (p.link (j,i) b).Short
      (shift (p.showFlag (s.A j)) (-cutoff)) (shift (p.showFlag (s.A j)) (-cutoff))
      (p.showFlag (s.C j (side i b))) (p.showFlag (s.C j i.castSucc)) width := by
  have h (a) : p.showFlag (s.C j a) ∈ Icc (shift (p.showFlag (s.A j)) (-cutoff))
      (shift (shift (p.showFlag (s.A j)) (-cutoff)) width) := by
    rw [shift_shift, show -cutoff + width = cutoff by unfold width; ring,
      Projection.showFlag, pushF, ← p.grade.toPush.push_shift, ← p.grade.toPush.push_shift]
    exact ⟨p.grade.toPush.push_mono le_sup_right, p.grade.toPush.push_mono
      (sup_le inf_le_right (monotone_shift _ (by linarith [cutoff_pos])))⟩
  exact ⟨width_pos.le, (p.matched _ b (s.step_A j i b)).shift _,
    p.matched _ b (s.step_C j i b), h _, h _⟩

lemma step_bound (invariant : Invariant m moves H) {x y : F M}
    (hx : SimpleOn p.dom x) (hy : SimpleOn p.dom y)
    {r} (gap : dist x (p.showFlag H) ≤ r) (j : Fin n) (i : Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width * (∑ b, (p.link (j,i) b).cost x y) + 2 * (r * √d * tail) := by
  have change_trim : pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b, (p.link (j,i) b).cost x y := by
    have f := (abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t := (abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f
    rw [side_true] at t
    rw [Fintype.sum_bool]
    linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d * tail := by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (s.tail_le j a) (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  obtain ⟨g,hg⟩ := s.exists_move j i true
  have gate (z) :
      pair (p.showFlag (m.act g H)) (p.showFlag (m.act g z)) =
        pair (p.showFlag H) (p.showFlag z) := p.gate ..

  rw [invariant _ _ _ hg] at gate
  have gD := gate (s.D j (side i true))
  have gC := gate (s.C j (side i true))
  rw [s.step_D j i true g hg, side_true] at gD
  rw [s.step_C j i true g hg, side_true] at gC
  have f := (abs_le.mp (four i.castSucc)).2
  have t := (abs_le.mp (four i.succ)).1
  rw [cross_eq, gC, gD] at f
  rw [cross_eq] at t
  linarith only [f,t,change_trim]

variable {p}

theorem carries_bound (invariant : Invariant m moves H)
    {r value} (h : p.Carries S (p.showFlag H) r value) :
    value ≤ pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n * k * (2 * (r * √d * tail)) + r * √d * √n := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  let f z := pair x (p.showFlag z)
  let bill step := ∑ b, (p.link step b).cost x (y step)

  let err := 2 * (r * √d * tail)
  have block (j : Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ) ≤ width * (∑ i, bill (j,i)) + k * err - f S := by
    have a : f (s.D j 0) - f (s.D j (Fin.last k)) ≤ width * (∑ i, bill (j,i)) + k * err := by
      rw [← sum_steps (fun i => f (s.D j i)), show (k : ℝ) * err = ∑ _ : Fin k, err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s.step_bound p invariant hx (hy _) gap j i
    have b : f (s.D j (Fin.last k)) + f S ≤ f (s.T j.succ) := by
      rw [← s.renew j]
      unfold f Projection.showFlag
      rw [p.add (s.ch_D _ _) s.ch_S, pair_comm, pair_comm x _, pair_comm x _]
      exact pair_cadd ..
    rw [s.start] at a
    linarith only [a,b]
  have total : f (s.T 0) - f (s.T (Fin.last n)) ≤
      width * (∑ step, bill step) + n * (k * err) - n * f S := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block j)
    rw [sum_steps (fun j => f (s.T j)), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at a
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using a

  have four : cross x (p.showFlag H) (p.showFlag (s.T (Fin.last n)))
      (p.showFlag (s.T 0)) ≤ r * √d * √n := by
    rw [mul_assoc]
    exact (cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  rw [cross_eq] at four
  dsimp only [f, err] at total
  apply credit.trans
  change n * pair x (p.showFlag S) - width * ∑ step, bill step ≤ _
  linarith only [four,total]

end Schedule
end Terminal
end Conjectures.Bsd.ShaPackC

/- Terminal/Interpolate -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Projection
variable {p : Projection m moves M d}

lemma fallback (p : Projection m moves M d) (hd : 0 < d)
    (h : Invariant m moves H) (hS : pair H S = 0) {v : ℝ} (hv : v < 0) :
    p.Won S H v := by
  have win : v * d < n * pair (p.showFlag H) (p.showFlag S) := by
    refine lt_of_lt_of_le (mul_neg_of_neg_of_pos hv hd)
      (mul_nonneg (Nat.cast_nonneg _) ?_)
    have e := p.grade.le_pair_push (Y := F M) H S
    rw [hS, mul_zero] at e
    exact e
  have ht := Levels.tendsto_round_approx (p.showFlag H)
  obtain ⟨i,hi,hi'⟩ := (((ht.pair tendsto_const_nhds).const_mul (n : ℝ)).eventually_const_lt win
    |>.and (Metric.tendsto_nhds.mp ht (√d) (Real.sqrt_pos.mpr hd))).exists
  let x := (Levels.approx i).round (p.showFlag H)
  have supp : (Levels.approx i).Supports x := Levels.supports_round ..

  have me : SimpleOn p.dom x := by
    refine ⟨supp.simple, supp.cases_cut (X := F M) (P := (· ∈ p.dom)) p.top_mem p.bot_mem ?_⟩
    intro j
    unfold x
    rw [Levels.cut_round, Projection.showFlag, p.grade.toPush.cut_push]
    exact p.mem _
  have costs (step b) : (p.link step b).cost x x = 0 := by
    apply Link.Match.cost
    refine supp.cases_cut (X := F M) (P := fun a => (p.link step b).Free a a)
      (p.link step b).free_top (p.link step b).free_bot ?_
    intro j
    unfold x
    rw [Levels.cut_round]
    exact p.matched step b (h step b) _
  refine ⟨x, fun _ => x, me, fun _ => me, hi'.le, ?_⟩
  simp only [merit, costs, Finset.sum_const_zero, mul_zero, sub_zero]
  exact hi.le

variable {r v : ℝ} {a : F M}

lemma Carries.change (h : p.Carries S a r v)
    {a' : F M} {r' v' : ℝ} (ha : r + dist a a' ≤ r') (hv : v' ≤ v) :
    p.Carries S a' r' v' := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  exact ⟨x,y,hx,hy,(dist_triangle ..).trans ((add_le_add gap le_rfl).trans ha), hv.trans credit⟩

lemma Carries.interpolate {a' : F M} {v' : ℝ}
    (h : p.Carries S a r v) (h' : p.Carries S a' r v') (t : I) :
    p.Carries S (chord a a' t) r ((1 - (t : ℝ)) * v + t * v') := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  obtain ⟨x',y',hx',hy',gap',credit'⟩ := h'
  have hl := sub_nonneg.mpr t.prop.2
  have hr := t.prop.1
  refine ⟨_, _, hx.chord hx' p.lattice t, fun step => (hy step).chord (hy' step) p.lattice t, ?_, ?_⟩
  · apply (dist_chord_le ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left gap hl)
      (mul_le_mul_of_nonneg_left gap' hr)).trans
    exact le_of_eq (by ring)
  · apply (add_le_add (mul_le_mul_of_nonneg_left credit hl)
      (mul_le_mul_of_nonneg_left credit' hr)).trans
    have cost := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun step _ =>
        Finset.sum_le_sum (s := Finset.univ) fun b _ =>
        (p.link step b).cost_chord hx (hy step) hx' (hy' step) t) width_pos.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cost
    have sig := mul_le_mul_of_nonneg_left (pair_chord x x' (p.showFlag S) t) (Nat.cast_nonneg n)
    unfold merit
    linarith only [sig,cost]

end Projection

namespace Family
variable (f : Family m moves)

lemma pair_limit (x y) :
    Tendsto (fun q => pair ((f.proj q).showFlag x) ((f.proj q).showFlag y))
      cofinite (𝓝 (f.d * pair x y)) := by
  simp_rw [pair, ← mul_div_assoc, mul_sub, mul_add]
  have e (q z) : size ((f.proj q).showFlag z) ^ 2 = f.d * size z ^ 2 :=
    (f.proj q).grade.size_push_sq z
  simp_rw [e]
  exact ((f.limit x y).const_sub _).div_const _

lemma chord_limit (x y : F L) (t : I) :
    Tendsto (fun q => dist (chord ((f.proj q).showFlag x) ((f.proj q).showFlag y) t)
      ((f.proj q).showFlag (chord x y t))) cofinite (𝓝 0) := by
  have hi := (((f.limit x y).const_sub (f.d * dist x y ^ 2)).const_mul
    ((1 - (t : ℝ)) * t)).sqrt
  rw [sub_self, mul_zero, Real.sqrt_zero] at hi
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hi
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (chord_defect (f.proj q).grade.toPush.dist_push_sq_le x y t)

def Won (S H : F L) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in cofinite, (f.proj q).Carries S ((f.proj q).showFlag H)
    (√f.d + ε) (v * f.d)

variable {f} {v : ℝ}

lemma won_of_eventually (h : ∀ᶠ q in cofinite, (f.proj q).Won S H v) :
    f.Won S H v := by
  intro ε hε
  filter_upwards [h] with q hq
  exact Projection.Carries.change hq (by simpa using hε.le) le_rfl

lemma Won.interpolate {H' : F L} {v' : ℝ} (h : f.Won S H v) (h' : f.Won S H' v') (t : I) :
    f.Won S (chord H H' t) ((1 - (t : ℝ)) * v + t * v') := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε),
    (f.chord_limit H H' t).eventually_lt_const (half_pos hε)] with q a b c
  exact (a.interpolate b t).change (by linarith) (le_of_eq (by ring))

end Family
end Terminal
end Conjectures.Bsd.ShaPackC

/- Terminal/Switch -/
namespace Conjectures.Bsd.ShaPackC

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Schedule

variable (s : Schedule m moves S)

theorem won_bound {f : Family m moves} {v : ℝ} {nearby : F L}
    (invariant : Invariant m moves H) (approx : dist nearby H ≤ 1)
    (win : f.Won S nearby v) :
    v ≤ s.gain H + n * k * (6 * tail) + 3 * √n := by
  have lim := (((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d * (n * k * (6 * tail)))).add_const (f.d * (3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h

  have close := ((f.proj q).dist_le nearby H).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a := s.carries_bound invariant (r := 3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d), Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]

variable {α : Type*}

theorem switching (leaf : α → F L) (good : α → Prop) [DecidablePred good]
    (leaf_invariant : ∀ a, Invariant m moves (leaf a)) (orthog : ∀ a, pair (leaf a) S = 0)
    (invariant : Invariant m moves H)
    (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
    (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
    {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * tail) + 3 * √n := by
  let indicator a := if good a then (1 : ℝ) else 0
  have key (t : Blend α) : ∃ req : Finset α, ∀ f : Family m moves,
      (∀ a ∈ req, good a → ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2 * t.avg indicator - 1) * v) := by
    induction t with

    | leaf a =>
      refine ⟨{a}, fun f h => Family.won_of_eventually ?_⟩
      by_cases ha : good a
      · norm_num [Blend.avg, indicator, ha]
        exact h a (by simp) ha
      · exact .of_forall fun q => (f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg, indicator, ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A,hA⟩ := hl
      obtain ⟨B,hB⟩ := hr
      classical
      refine ⟨A ∪ B, fun f h => ?_⟩
      rw [Blend.avg, Blend.eval]
      convert (hA f (fun a ha => h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha => h a (Finset.mem_union_right _ ha))) u using 1
      ring
  obtain ⟨req,hr⟩ := key tree
  obtain ⟨f,hf⟩ := avail req
  apply le_trans _ (s.won_bound invariant approx (hr f hf))
  change 9 / 10 ≤ tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

end Schedule
end Terminal
end Conjectures.Bsd.ShaPackC

end

theorem Conjectures.Bsd.ClosureShaTerminalSwitching : (Conjectures.Bsd.ShaPackC.Terminal.Switching.{1, 0}) := by
  constructor
  exact fun s _ leaf good _ hl ho hi tree ha hm _ hv hw =>
    s.switching leaf good hl ho hi tree ha hm hv hw
