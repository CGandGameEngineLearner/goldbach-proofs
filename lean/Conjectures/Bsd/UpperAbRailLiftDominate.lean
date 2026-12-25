import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

noncomputable section

namespace Conjectures.Bsd.UpperAbRailLiftDominateAux

open Filter Real MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

abbrev Shell := Conjectures.Bsd.UpperAirBudgetV1.RailLift.Shell
abbrev Dust := Conjectures.Bsd.UpperAirBudgetV1.RailLift.Dust
abbrev Span := Conjectures.Bsd.UpperAirBudgetV1.RailLift.Span
abbrev stretch := Conjectures.Bsd.UpperAirBudgetV1.RailLift.stretch

lemma stretch_unique {d : ℝ} (hd : 0 < d) (x : ℝ) : ∃! n, x ∈ stretch d n := by
  have e (n : ℤ) :
      x - n • d ∈ Set.Ioc 0 (0+d) ↔ x ∈ stretch d n := by
    simp only [stretch, Conjectures.Bsd.UpperAirBudgetV1.RailLift.stretch,
      Set.mem_Ioc, zsmul_eq_mul]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp_rw [← e]
  exact existsUnique_sub_zsmul_mem_Ioc hd x 0

lemma disjoint_stretch {d : ℝ} (hd : 0 < d) : Pairwise (Function.onFun Disjoint (stretch d)) :=
  fun _ _ h => Set.disjoint_left.mpr fun {x} hi hj => h ((stretch_unique hd x).unique hi hj)

lemma mstretch (d : ℝ) (n : ℤ) : MeasurableSet (stretch d n) := measurableSet_Ioc

variable {d θ : ℝ}

def piece (S : Shell d θ) (n : ℤ) : Measure RailPoint := S.μ.map (railShift (n*d) (n*θ))

lemma marg (S : Shell d θ) (n : ℤ) :
    MeasurePreserving (fun z : RailPoint => (z.1,z.2.1)) (piece S n)
      ((volume.restrict (stretch d n)).prod gauss) := by
  constructor
  · fun_prop
  have p := (measurePreserving_add_right volume (n*d)).restrict_preimage
    (s:=stretch d n) (mstretch d n)
  rw [show (· + n*d) ⁻¹' stretch d n = Set.Ioc 0 d by
    ext x; simp only [stretch, Conjectures.Bsd.UpperAirBudgetV1.RailLift.stretch,
      Set.mem_preimage,Set.mem_Ioc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith] at p
  rw [piece,Measure.map_map (by fun_prop) (measurable_railShift _ _)]
  exact ((p.prod (MeasurePreserving.id gauss)).comp (S.law n)).map_eq

def rail (S : Shell d θ) (hd : 0 < d) : Rail d θ where
  μ := Measure.sum (piece S)
  marginal := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_sum (by fun_prop)]
    simp_rw [(marg S _).map_eq]
    have u : ⋃ n, stretch d n = Set.univ :=
      Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (stretch_unique hd x).exists)
    rw [← Measure.prod_sum_left,
      ← Measure.restrict_iUnion (disjoint_stretch hd) (fun n => mstretch d n),
      u,Measure.restrict_univ]
  invariant := by
    refine ⟨measurable_railShift _ _, ?_⟩
    have e (n : ℤ) : (piece S n).map (railShift d θ) = piece S (n+1) := by
      unfold piece
      rw [Measure.map_map (measurable_railShift _ _) (measurable_railShift _ _)]
      congr 1
      ext z <;> simp [railShift,add_mul,rot_rot,add_comm,add_left_comm]
    rw [Measure.map_sum (measurable_railShift _ _).aemeasurable]
    simp_rw [e]
    ext t ht
    rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
    exact (Equiv.addRight (1:ℤ)).tsum_eq (fun i => piece S i t)

lemma piece_strip (S : Shell d θ) (hd : 0 < d) (n : ℤ) {I : Set ℝ} (hi : MeasurableSet I)
    (h : I ⊆ stretch d n) :
    (piece S n).restrict (Prod.fst ⁻¹' I) = (rail S hd).strip I := by
  have := S.finite
  have : IsFiniteMeasure (piece S n) := by unfold piece; infer_instance
  refine Measure.eq_of_le_of_measure_univ_eq
    (Measure.restrict_mono_measure (Measure.le_sum _ _) _) ?_
  have hf : MeasurePreserving Prod.fst (piece S n) (volume.restrict (stretch d n)) :=
    (measurePreserving_fst (μ := volume.restrict (stretch d n)) (ν := gauss)).comp (marg S n)
  rw [Rail.strip_univ _ hi,Measure.restrict_apply_univ,
    hf.measure_preimage hi.nullMeasurableSet, Measure.restrict_apply hi,
    Set.inter_eq_left.mpr h]

lemma span_le {I : Type*} (M : Span I) (f g : I → ℝ) (K : ℝ)
    (h : ∀ i, f i ≤ g i ∧ g i - f i ≤ K) : M.eval f ≤ M.eval g := by
  have := M.pos (g - f) K (fun i => ⟨by simp only [Pi.sub_apply]; linarith [(h i).1],
    by simp only [Pi.sub_apply]; exact (h i).2⟩)
  rw [map_sub] at this
  linarith

theorem dominates {I : Type*} (B : Dust I d θ) {S : Shell d θ} (hS : B.Blended S) (a b : ℝ)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i ∈ Set.Ioo a b → B.sample f i ≤ A i) :
    ∫ z in Prod.fst ⁻¹' Set.Ioo a b, f z ∂S.μ ≤ B.avg.eval A := by
  have := S.finite
  let w (n : ℕ) (x : ℝ) := min 1 (max 0 (n * min (x-a) (b-x)))
  let g (n : ℕ) (z : RailPoint) := w n z.1 * f z
  have hw0 n x : 0 ≤ w n x := le_min zero_le_one (le_max_left _ _)
  have hw1 n x : w n x ≤ 1 := min_le_left _ _
  have wn n x (hx : x ∉ Set.Ioo a b) : w n x = 0 := by
    have hm : min (x-a) (b-x) ≤ 0 := le_of_not_gt fun p =>
      hx ⟨by linarith [min_le_left (x-a) (b-x)], by linarith [min_le_right (x-a) (b-x)]⟩
    have : (n:ℝ) * min (x-a) (b-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hm
    simp only [w, max_eq_left this, min_eq_right zero_le_one]
  have cont n : Continuous (g n) := by unfold g w; fun_prop
  have gb n z : |g n z| ≤ |C| := by
    unfold g
    by_cases hz : z.1 ∈ Set.Ioo a b
    · rw [abs_mul, abs_of_nonneg (hw0 n z.1)]
      calc w n z.1 * |f z| ≤ |f z| := mul_le_of_le_one_left (abs_nonneg _) (hw1 n z.1)
        _ ≤ C := hc z hz
        _ ≤ |C| := le_abs_self C
    · rw [wn n _ hz,zero_mul,abs_zero]; exact abs_nonneg C
  have ge n i : B.sample (g n) i ≤ A i := by
    have e : B.sample (g n) i = w n (B.pos i) * B.sample f i :=
      integral_const_mul (μ:=(B.wind i).μ) (w n (B.pos i)) (fun z => f (B.pos i,z))
    rw [e]
    by_cases hi : B.pos i ∈ Set.Ioo a b
    · have := h i hi
      have := (hA i).1
      have := hw0 n (B.pos i)
      have := hw1 n (B.pos i)
      nlinarith
    · rw [wn n _ hi,zero_mul]; exact (hA i).1
  rw [← integral_indicator (measurable_fst measurableSet_Ioo)]
  have tend (z : RailPoint) :
      Tendsto (fun n => g n z) atTop (𝓝 ((Prod.fst ⁻¹' Set.Ioo a b).indicator f z)) := by
    by_cases hz : z ∈ Prod.fst ⁻¹' Set.Ioo a b
    · rw [Set.indicator_of_mem hz]
      change a < z.1 ∧ _ at hz
      have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < min (z.1-a) (b-z.1) from lt_min (by linarith [hz.1]) (by linarith [hz.2]))).eventually
        (eventually_ge_atTop 1)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with n hn
      simp only [g,w,min_eq_left (hn.trans (le_max_right (0:ℝ) _)),one_mul]
    · rw [Set.indicator_of_notMem hz]
      simp [g,show ∀ n, w n z.1 = 0 from fun n => wn n _ hz]
  apply le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun _ => |C|) (fun n => (cont n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (gb n)) (Eventually.of_forall tend))
  intro n
  rw [hS (g n) (cont n) |C| (gb n)]
  refine span_le B.avg _ _ (K+|C|) fun i => ⟨ge n i, ?_⟩
  have : |B.sample (g n) i| ≤ |C| := abs_int_le (fun _ => gb n _)
  linarith [(hA i).2, neg_abs_le (B.sample (g n) i)]

theorem rail_dominates {I : Type*} (B : Dust I d θ) (hd : 0 < d)
    {S : Shell d θ} (hS : B.Blended S)
    (n : ℤ) (a b : ℝ)
    (hsub : Set.Ioc a b ⊆ stretch d n)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i + n*d ∈ Set.Ioo a b →
      B.sample (f ∘ railShift (n*d) (n*θ)) i ≤ A i) :
    ∫ z, f z ∂(rail S hd).strip (Set.Ioc a b) ≤ B.avg.eval A := by
  have e : (rail S hd).strip (Set.Ioc a b) = (rail S hd).strip (Set.Ioo a b) := by
    apply Measure.restrict_congr_set
    have hae : (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := Ioo_ae_eq_Ioc.symm
    exact (rail S hd).fst.quasiMeasurePreserving.preimage_ae_eq hae
  let T := railShift (n*d) (n*θ)
  have hp : MeasurePreserving T S.μ (piece S n) := ⟨measurable_railShift _ _,rfl⟩
  have hm := hp.restrict_preimage (measurable_fst (measurableSet_Ioo (a:=a) (b:=b)))
  have v (x : ℝ) :
      x + n*d ∈ Set.Ioo a b ↔ x ∈ Set.Ioo (a-n*d) (b-n*d) := by
    simp only [Set.mem_Ioo,sub_lt_iff_lt_add,lt_sub_iff_add_lt]
  rw [show T ⁻¹' (Prod.fst ⁻¹' Set.Ioo a b) =
    (Prod.fst ⁻¹' Set.Ioo (a-n*d) (b-n*d)) by ext; exact v _,
    piece_strip S hd n measurableSet_Ioo (Set.Ioo_subset_Ioc_self.trans hsub)] at hm
  rw [e, ← int_map hm f hf.aestronglyMeasurable]
  exact dominates B hS _ _ _ (hf.comp (continuous_railShift _ _))
    (fun z hz => hc _ ((v _).mpr hz)) A hA (fun i hi => h i ((v _).mpr hi))

end Conjectures.Bsd.UpperAbRailLiftDominateAux

open Conjectures.Bsd.UpperAbRailLiftDominateAux in
theorem Conjectures.Bsd.UpperAbRailLiftDominate :
    (Conjectures.Bsd.UpperAirBudgetV1.RailLift.AbRailLiftDominate) := by
  refine ⟨fun d hd x => stretch_unique hd x, fun d hd => disjoint_stretch hd, ?_, ?_⟩
  · intro d θ hd S
    exact ⟨rail S hd, fun n J hJ hsub => piece_strip S hd n hJ hsub⟩
  · intro I d θ hd B S hS
    refine ⟨rail S hd, ?_⟩
    intro n a b hsub f hf C hc A K hA h
    exact rail_dominates B hd hS n a b hsub f hf hc A hA h
