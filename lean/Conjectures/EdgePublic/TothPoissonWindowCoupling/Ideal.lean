import Mathlib
import Conjectures.EdgePublic.TothPoissonWindowCoupling.Transport
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1

/-! ## Realization of the stationary split-merge path as a probability kernel -/

section
open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory
noncomputable section
namespace WindowCoupling

def stage (q : ℝ) (h : List Y → Y → ℝ) (p : List Y) (x : Y) :=
  RefreshPath.op q (h (p ++ [x])) x

def prepend {n : ℕ} (x : Y) (z : H n) : H (n+1) := Fin.cons x z

lemma prepend_meas (n : ℕ) : Measurable (fun a : Y × H n => prepend a.1 a.2) := by
  apply measurable_pi_iff.mpr
  intro j
  cases j using Fin.cases with
  | zero => simpa only [prepend, Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst Y (H n)))
  | succ i =>
    simp only [prepend, Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

lemma prepend_fixed {n : ℕ} (x : Y) : Measurable (prepend (n:=n) x) :=
  (prepend_meas n).comp (measurable_const.prodMk measurable_id)

lemma prepend_cube {n : ℕ} {x : Y} (hx : RefreshPath.State x) {z : H n} (hz : cube z) :
    cube (prepend x z) := by
  intro j i
  cases j using Fin.cases with
  | zero =>
    rw [prepend,Fin.cons_zero]
    exact ⟨hx.2.1 _,by simpa using RefreshPath.sum_bound hx.2.1 hx.2.2 {i}⟩
  | succ j => simpa only [prepend,Fin.cons_succ] using hz j i

/-- Generate the tail from the next state, then put back the current state. -/
def pathKernel (κ : Kernel Y Y) : (n : ℕ) → Kernel Y (H n)
  | 0 => Kernel.deterministic (fun x : Y => fun _ : Fin 1 => x)
      (measurable_pi_iff.mpr fun _ => measurable_id)
  | n+1 => ((Kernel.id : Kernel Y Y) ×ₖ (pathKernel κ n ∘ₖ κ)).map
      (fun a : Y × H n => prepend a.1 a.2)

lemma path_sfin (κ : Kernel Y Y) [IsSFiniteKernel κ] (n : ℕ) : IsSFiniteKernel (pathKernel κ n) := by
  induction n with
  | zero => rw [pathKernel]; infer_instance
  | succ n ih => rw [pathKernel]; infer_instance

lemma path_succ (κ : Kernel Y Y) [IsSFiniteKernel κ] (n : ℕ) (x : Y) :
    pathKernel κ (n+1) x = ((pathKernel κ n) ∘ₘ κ x).map (prepend x) := by
  have := path_sfin κ n
  ext s hs
  rw [pathKernel,Kernel.map_apply' _ (prepend_meas n) _ hs,
    Kernel.id_prod_apply' _ _ (prepend_meas n hs),Kernel.comp_apply,
    Measure.map_apply (prepend_fixed x) hs]
  rfl

def evalPath (q : ℝ) : (n : ℕ) → (H n → ℝ) → Y → ℝ
  | 0, F, x => F (fun _ => x)
  | n+1, F, x => RefreshPath.op q (evalPath q n (fun z => F (prepend x z))) x

lemma eval_stage (q : ℝ) (F : List Y → ℝ) (n : ℕ) (p : List Y) :
    evalPath q n (fun z => F (p ++ List.ofFn z)) =
      ((stage q)^[n] (fun w x => F (w ++ [x]))) p := by
  induction n generalizing p with
  | zero =>
    funext x
    simp only [evalPath,List.ofFn_succ,List.ofFn_zero,Function.iterate_zero_apply]
  | succ n ih =>
    funext x
    rw [evalPath,Function.iterate_succ_apply',stage,← ih]
    have he (z : H n) : p ++ List.ofFn (prepend x z) = (p ++ [x]) ++ List.ofFn z := by
      rw [List.ofFn_succ]
      simp only [prepend,Fin.cons_zero,Fin.cons_succ,List.append_assoc,List.cons_append,List.nil_append]
    simp_rw [he]

lemma eval_final (q : ℝ) (n : ℕ) (F : H n → ℝ) : evalPath q n F =
    ((stage q)^[n] (fun w x => F (extractPath n (w ++ [x])))) [] := by
  simpa only [List.nil_append,ext_exact] using
    eval_stage q (fun w => F (extractPath n w)) n []

/-- The integrated tail is measurable everywhere but is bounded only on
states. Clip off that set before invoking the one-step identity. -/
lemma state_transfer {κ : Measure Y} {q : ℝ} {x : Y} (hx : RefreshPath.State x)
    (ha : ∀ᵐ y ∂κ, RefreshPath.State y)
    (hstep : ∀ f : Y → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      (∫ z, f z ∂κ) = RefreshPath.op q f x)
    {g f : Y → ℝ} (hm : Measurable g)
    (hb : ∀ y, RefreshPath.State y → |g y| ≤ 1)
    (he : ∀ y, RefreshPath.State y → g y = f y) :
    (∫ z, g z ∂κ) = RefreshPath.op q f x := by
  let c := fun y => max (-1) (min 1 (g y))
  have hc (y) (hy : RefreshPath.State y) : c y = g y := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp (hb y hy)
    exact (congrArg (max (-1:ℝ)) (min_eq_right h₁)).trans (max_eq_right h₀)
  have hm' : Measurable c := measurable_const.max (measurable_const.min hm)
  have hb' (y) : |c y| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  exact (integral_congr_ae (ha.mono fun y hy => (hc y hy).symm)).trans
    ((hstep c hm' hb').trans (RefreshPath.op_congr (fun y hy =>
      (hc y hy).trans (he y hy)) q x hx))

lemma eval_law {κ : Kernel Y Y} [IsSFiniteKernel κ] {q : ℝ}
    (hstep : ∀ x : Y, RefreshPath.State x → IsProbabilityMeasure (κ x) ∧
      (∀ᵐ y ∂κ x, RefreshPath.State y) ∧ ∀ g : Y → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
        (∫ z, g z ∂κ x) = RefreshPath.op q g x)
    (n : ℕ) (x : Y) (hx : RefreshPath.State x) :
    IsProbabilityMeasure (pathKernel κ n x) ∧ (∀ᵐ z ∂pathKernel κ n x, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ z, F z ∂pathKernel κ n x) = evalPath q n F x := by
  induction n generalizing x with
  | zero =>
    rw [pathKernel,Kernel.deterministic_apply]
    refine ⟨inferInstance,(ae_dirac_iff (measurable_cube _)).mpr ?_,?_⟩
    · intro _ i
      exact ⟨hx.2.1 _,by simpa using RefreshPath.sum_bound hx.2.1 hx.2.2 {i}⟩
    · intro F _ _
      rw [integral_dirac,evalPath]
  | succ n ih =>
    obtain ⟨hp,ha,ht⟩ := hstep x hx
    obtain ⟨hprob,hs,hint⟩ := mix_law (κ x) (pathKernel κ n)
      (fun F y => ∫ z, F z ∂pathKernel κ n y)
      (ha.mono fun y hy => ⟨(ih y hy).1,(ih y hy).2.1,fun _ _ _ => rfl⟩)
    rw [path_succ]
    refine ⟨⟨?_⟩,(ae_map_iff (prepend_fixed x).aemeasurable (measurable_cube _)).mpr
      (hs.mono fun _ => prepend_cube hx),?_⟩
    · rw [Measure.map_apply (prepend_fixed x) MeasurableSet.univ,Set.preimage_univ,hprob.measure_univ]
    · intro F hm hb
      let f : H n → ℝ := fun z => F (prepend x z)
      have hf : Measurable f := hm.comp (prepend_fixed x)
      have h1 : ∀ z, |f z| ≤ 1 := fun z => hb _
      rw [integral_map (prepend_fixed x).aemeasurable hm.aestronglyMeasurable,
        hint f hf h1,evalPath]
      refine state_transfer hx ha ht (hf.stronglyMeasurable.integral_kernel.measurable) ?_ ?_
      · intro y hy
        have := (ih y hy).1
        exact test_bound h1
      · exact fun y hy => (ih y hy).2.2 f hf h1

lemma path_law {κ : Kernel Y Y} [IsSFiniteKernel κ] {q : ℝ}
    (hstep : ∀ x : Y, RefreshPath.State x → IsProbabilityMeasure (κ x) ∧
      (∀ᵐ y ∂κ x, RefreshPath.State y) ∧ ∀ g : Y → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
        (∫ z, g z ∂κ x) = RefreshPath.op q g x)
    (n : ℕ) (x : Y) (hx : RefreshPath.State x) :
    IsProbabilityMeasure (pathKernel κ n x) ∧ (∀ᵐ z ∂pathKernel κ n x, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ z, F z ∂pathKernel κ n x) =
          ((stage q)^[n] (fun w x => F (extractPath n (w ++ [x])))) [] x := by
  obtain ⟨hp,hs,hi⟩ := eval_law hstep n x hx
  exact ⟨hp,hs,fun F hm hb => (hi F hm hb).trans (congrFun (eval_final q n F) x)⟩

end WindowCoupling
end
end

section
open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory ENNReal

noncomputable section
namespace WindowCoupling

/- Use the closed simplex for measurability, and require full mass only on State.
   Off the simplex the extension is immaterial: the initial law and every
   subsequent transition give full measure to State. -/
private lemma zero_mem_simplex : (fun _ : ℕ => (0 : ℝ)) ∈ RefreshPath.simplex := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; simp
  · intro i; simp
  · intro s; simp

noncomputable def toSimplexVal (x : Y) : Y :=
  if x ∈ RefreshPath.simplex then x else fun _ => 0

private lemma toSimplexVal_mem (x : Y) : toSimplexVal x ∈ RefreshPath.simplex := by
  unfold toSimplexVal
  split_ifs with h
  · exact h
  · exact zero_mem_simplex

noncomputable def toSimplex (x : Y) : RefreshPath.simplex :=
  ⟨toSimplexVal x, toSimplexVal_mem x⟩

private lemma toSimplexVal_measurable : Measurable toSimplexVal := by
  unfold toSimplexVal
  exact Measurable.ite RefreshPath.closed_simplex.measurableSet measurable_id measurable_const

lemma toSimplex_measurable : Measurable toSimplex :=
  toSimplexVal_measurable.subtype_mk

lemma toSimplex_val_mem {x : Y} (hx : x ∈ RefreshPath.simplex) :
    toSimplexVal x = x := by
  unfold toSimplexVal; simp [hx]

lemma toSimplex_apply_state {x : Y} (hx : RefreshPath.State x) :
    (toSimplex x).val = x := by
  unfold toSimplex
  exact toSimplex_val_mem (RefreshPath.state_mem hx)

lemma measurable_rank_cut (i : ℕ) :
    Measurable (fun p : ℝ × RefreshPath.simplex =>
      RefreshPath.rank (RefreshPath.cut p.2.val i (RefreshPath.clip p.1))) :=
  ((RefreshPath.cut_cont i).comp continuous_swap).measurable

noncomputable def diagKernel (i : ℕ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  (Kernel.prod
    (Kernel.const RefreshPath.simplex (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (Kernel.id : Kernel RefreshPath.simplex RefreshPath.simplex)).map
    (fun p : ℝ × RefreshPath.simplex =>
      RefreshPath.rank (RefreshPath.cut p.2.val i (RefreshPath.clip p.1)))

noncomputable def joinKernel (i j : ℕ) (hij : i ≠ j) :
    Kernel RefreshPath.simplex RefreshPath.Y :=
  Kernel.deterministic
    (fun x : RefreshPath.simplex => RefreshPath.rank (RefreshPath.join x.val i j))
    (RefreshPath.join_cont hij).measurable

noncomputable def pairBase (p : ℕ × ℕ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  if h : p.1 = p.2 then diagKernel p.1 else joinKernel p.1 p.2 h

instance (i : ℕ) : IsSFiniteKernel (diagKernel i) := by
  unfold diagKernel
  infer_instance

instance (i j : ℕ) (hij : i ≠ j) : IsSFiniteKernel (joinKernel i j hij) := by
  unfold joinKernel
  infer_instance

instance (p : ℕ × ℕ) : IsSFiniteKernel (pairBase p) := by
  unfold pairBase
  split_ifs with h
  · infer_instance
  · infer_instance

lemma measurable_weight (p : ℕ × ℕ) :
    Measurable (fun x : RefreshPath.simplex =>
      ENNReal.ofReal (x.val p.1 * x.val p.2)) :=
  ENNReal.measurable_ofReal.comp
    ((RefreshPath.coord_cont p.1).mul (RefreshPath.coord_cont p.2)).measurable

noncomputable def weightedBase (p : ℕ × ℕ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  Kernel.withDensity (pairBase p)
    (fun x _ => ENNReal.ofReal (x.val p.1 * x.val p.2))

instance (p : ℕ × ℕ) : IsSFiniteKernel (weightedBase p) := by
  unfold weightedBase
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

noncomputable def mixtureKernel : Kernel RefreshPath.simplex RefreshPath.Y :=
  Kernel.sum fun p : ℕ × ℕ => weightedBase p

instance : IsSFiniteKernel mixtureKernel := by
  unfold mixtureKernel
  infer_instance

noncomputable def stayKernel (q : ℝ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  Kernel.withDensity
    (Kernel.deterministic (fun x : RefreshPath.simplex => x.val) measurable_subtype_coe)
    (fun _ _ => ENNReal.ofReal (1 - q))

instance (q : ℝ) : IsSFiniteKernel (stayKernel q) := by
  unfold stayKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

noncomputable def moveKernel (q : ℝ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  Kernel.withDensity mixtureKernel (fun _ _ => ENNReal.ofReal q)

instance (q : ℝ) : IsSFiniteKernel (moveKernel q) := by
  unfold moveKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

noncomputable def stepKernel (q : ℝ) : Kernel RefreshPath.simplex RefreshPath.Y :=
  stayKernel q + moveKernel q

instance (q : ℝ) : IsSFiniteKernel (stepKernel q) := by
  unfold stepKernel
  infer_instance

noncomputable def nextKernel (q : ℝ) : Kernel Y Y :=
  (stepKernel q).comap toSimplex toSimplex_measurable

instance (q : ℝ) : IsSFiniteKernel (nextKernel q) := by
  unfold nextKernel
  infer_instance

lemma weightedBase_apply (p : ℕ × ℕ) (x : RefreshPath.simplex) :
    weightedBase p x =
      ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x := by
  unfold weightedBase
  have hw : Measurable (Function.uncurry (fun (x : RefreshPath.simplex) (_ : Y) =>
      ENNReal.ofReal (x.val p.1 * x.val p.2))) := by
    simpa only [Function.uncurry_def, Function.comp_def] using
      (measurable_weight p).comp measurable_fst
  rw [Kernel.withDensity_apply _ hw]
  exact withDensity_const (μ := pairBase p x) _

lemma mixtureKernel_apply (x : RefreshPath.simplex) :
    mixtureKernel x = Measure.sum (fun p : ℕ × ℕ => weightedBase p x) := by
  unfold mixtureKernel
  rw [Kernel.sum_apply]

lemma stayKernel_apply (q : ℝ) (x : RefreshPath.simplex) :
    stayKernel q x = ENNReal.ofReal (1 - q) • Measure.dirac x.val := by
  unfold stayKernel
  rw [Kernel.withDensity_apply _ measurable_const,
    Kernel.deterministic_apply measurable_subtype_coe, withDensity_const]

lemma moveKernel_apply (q : ℝ) (x : RefreshPath.simplex) :
    moveKernel q x =
      ENNReal.ofReal q •
        Measure.sum (fun p : ℕ × ℕ =>
          ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) := by
  unfold moveKernel
  rw [Kernel.withDensity_apply _ measurable_const, withDensity_const,
    mixtureKernel_apply]
  congr 1
  congr 1
  funext p
  exact weightedBase_apply p x

lemma stepKernel_apply (q : ℝ) (x : RefreshPath.simplex) :
    stepKernel q x =
      ENNReal.ofReal (1 - q) • Measure.dirac x.val +
      ENNReal.ofReal q •
        Measure.sum (fun p : ℕ × ℕ =>
          ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) := by
  unfold stepKernel
  rw [add_apply, stayKernel_apply, moveKernel_apply]

lemma diagKernel_apply (i : ℕ) (x : RefreshPath.simplex) :
    diagKernel i x =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ => RefreshPath.rank (RefreshPath.cut x.val i (RefreshPath.clip t))) := by
  unfold diagKernel
  rw [Kernel.map_apply _ (measurable_rank_cut i), Kernel.prod_apply,
    Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map (measurable_rank_cut i) measurable_prodMk_right]
  rfl

lemma joinKernel_apply (i j : ℕ) (hij : i ≠ j) (x : RefreshPath.simplex) :
    joinKernel i j hij x =
      Measure.dirac (RefreshPath.rank (RefreshPath.join x.val i j)) := by
  unfold joinKernel
  exact Kernel.deterministic_apply (RefreshPath.join_cont hij).measurable x

lemma integral_diagKernel (i : ℕ) (x : RefreshPath.simplex) {G : Y → ℝ}
    (hG : Measurable G) :
    ∫ y, G y ∂(diagKernel i x) =
      ∫ t in (0 : ℝ)..1,
        G (RefreshPath.rank (RefreshPath.cut x.val i (RefreshPath.clip t))) := by
  have hφ : Measurable (fun t : ℝ =>
      RefreshPath.rank (RefreshPath.cut x.val i (RefreshPath.clip t))) :=
    ((RefreshPath.cut_cont i).comp
      (continuous_swap.comp (continuous_id.prodMk continuous_const))).measurable
  rw [diagKernel_apply i x, integral_map hφ.aemeasurable hG.aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_congr_set (μ := volume)
    (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))).symm

lemma simplex_summable (x : RefreshPath.simplex) : Summable x.val := by
  obtain ⟨s, -, hs⟩ := RefreshPath.simplex_sum x.property
  exact hs.summable

lemma simplex_weight_summable (x : RefreshPath.simplex) :
    Summable (fun p : ℕ × ℕ => x.val p.1 * x.val p.2) := by
  rw [summable_prod_of_nonneg
    (f := fun p : ℕ × ℕ => x.val p.1 * x.val p.2)
    (fun p => mul_nonneg (x.property.2.1 p.1) (x.property.2.1 p.2))]
  constructor
  · intro i
    exact (simplex_summable x).mul_left (x.val i)
  · have h : (fun i => ∑' j, x.val i * x.val j) =
        fun i => x.val i * ∑' j, x.val j := by
      funext i
      exact tsum_mul_left
    rw [h]
    exact (simplex_summable x).mul_right _

lemma measurable_diag_fun (i : ℕ) (x : RefreshPath.simplex) :
    Measurable (fun t : ℝ =>
      RefreshPath.rank (RefreshPath.cut x.val i (RefreshPath.clip t))) :=
  ((RefreshPath.cut_cont i).comp
    (continuous_swap.comp (continuous_id.prodMk continuous_const))).measurable

lemma pairBase_of_eq (i : ℕ) (x : RefreshPath.simplex) :
    pairBase (i, i) x =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ => RefreshPath.rank (RefreshPath.cut x.val i (RefreshPath.clip t))) := by
  unfold pairBase
  rw [dite_eq_left rfl]
  exact diagKernel_apply i x

lemma pairBase_of_ne (i j : ℕ) (hij : i ≠ j) (x : RefreshPath.simplex) :
    pairBase (i, j) x =
      Measure.dirac (RefreshPath.rank (RefreshPath.join x.val i j)) := by
  unfold pairBase
  rw [dite_eq_right hij]
  exact joinKernel_apply i j hij x

lemma pairBase_measure_univ_le_one (p : ℕ × ℕ) (x : RefreshPath.simplex) :
    pairBase p x Set.univ ≤ 1 := by
  rcases p with ⟨i, j⟩
  by_cases hij : i = j
  · subst j
    rw [pairBase_of_eq, Measure.map_apply (measurable_diag_fun i x) MeasurableSet.univ]
    simp [Real.volume_Icc]
  · rw [pairBase_of_ne i j hij]
    simp

lemma weightedBase_measure_univ_le (p : ℕ × ℕ) (x : RefreshPath.simplex) :
    weightedBase p x Set.univ ≤ ENNReal.ofReal (x.val p.1 * x.val p.2) := by
  rw [weightedBase_apply]
  simp only [smul_apply]
  calc ENNReal.ofReal (x.val p.1 * x.val p.2) * pairBase p x Set.univ
      ≤ ENNReal.ofReal (x.val p.1 * x.val p.2) * 1 := by
        gcongr
        exact pairBase_measure_univ_le_one p x
    _ = ENNReal.ofReal (x.val p.1 * x.val p.2) := by simp

lemma finite_sum_weightedBase (x : RefreshPath.simplex) :
    IsFiniteMeasure (Measure.sum (fun p : ℕ × ℕ => weightedBase p x)) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  calc ∑' p : ℕ × ℕ, weightedBase p x Set.univ
      ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (x.val p.1 * x.val p.2) :=
        tsum_le_tsum (fun p => weightedBase_measure_univ_le p x)
    _ < ⊤ := (simplex_weight_summable x).tsum_ofReal_lt_top

lemma sum_weightedBase_eq (x : RefreshPath.simplex) :
    (Measure.sum fun p : ℕ × ℕ =>
        ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x)
      = Measure.sum (fun p : ℕ × ℕ => weightedBase p x) := by
  congr 1
  funext p
  exact (weightedBase_apply p x).symm

lemma finite_sum_pairBase (x : RefreshPath.simplex) :
    IsFiniteMeasure (Measure.sum fun p : ℕ × ℕ =>
      ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) := by
  refine ⟨?_⟩
  rw [sum_weightedBase_eq x]
  exact (finite_sum_weightedBase x).measure_univ_lt_top

lemma integrable_of_bound_finite {μ : Measure Y} [IsFiniteMeasure μ]
    {G : Y → ℝ} (hG : Measurable G) (hbound : ∀ z, |G z| ≤ 1) :
    Integrable G μ := by
  refine Integrable.of_bound hG.aestronglyMeasurable 1 ?_
  filter_upwards with z
  simpa only [Real.norm_eq_abs] using hbound z

lemma abs_payoff_le_one {G : Y → ℝ} (hbound : ∀ z, |G z| ≤ 1)
    (x : Y) (i j : ℕ) :
    |RefreshPath.payoff G x i j| ≤ 1 := by
  unfold RefreshPath.payoff
  split_ifs with hij
  · calc |∫ t in (0:ℝ)..1, G (RefreshPath.rank (RefreshPath.cut x i t))|
        ≤ 1 * |(1:ℝ) - 0| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t : ℝ => G (RefreshPath.rank (RefreshPath.cut x i t)))
            (fun t _ => by simpa only [Real.norm_eq_abs] using hbound _)
      _ = 1 := by norm_num
  · exact hbound _

lemma integral_pairBase (p : ℕ × ℕ) (x : RefreshPath.simplex)
    {G : Y → ℝ} (hG : Measurable G) :
    ∫ y, G y ∂(pairBase p x) =
      RefreshPath.payoff G x.val p.1 p.2 := by
  rcases p with ⟨i, j⟩
  by_cases hij : i = j
  · subst j
    rw [pairBase_of_eq, ← diagKernel_apply i x, integral_diagKernel i x hG,
      ← RefreshPath.payoff_diag G x.val i]
  · rw [pairBase_of_ne i j hij, integral_dirac' G _ hG.stronglyMeasurable]
    rw [RefreshPath.payoff, ite_eq_right hij]

/-- The countable mixture is absolutely integrable against a bounded test.
Its integral agrees with the iterated sum defining the split-merge operator. -/
lemma integral_stepKernel (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : RefreshPath.simplex) {G : Y → ℝ} (hG : Measurable G)
    (hbound : ∀ z, |G z| ≤ 1) :
    ∫ y, G y ∂(stepKernel q x) = RefreshPath.op q G x.val := by
  rw [stepKernel_apply]
  have hdirac_int : Integrable G (ENNReal.ofReal (1 - q) • Measure.dirac x.val) :=
    (integrable_of_bound_finite (μ := Measure.dirac x.val) hG hbound).smul_measure
      ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (Measure.sum fun p : ℕ × ℕ =>
      ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) :=
    finite_sum_pairBase x
  have hsum_int : Integrable G (Measure.sum fun p : ℕ × ℕ =>
      ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) :=
    integrable_of_bound_finite hG hbound
  have hmove_int : Integrable G (ENNReal.ofReal q • Measure.sum fun p : ℕ × ℕ =>
      ENNReal.ofReal (x.val p.1 * x.val p.2) • pairBase p x) :=
    hsum_int.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hdirac_int hmove_int]
  rw [integral_smul_measure, integral_smul_measure]
  rw [integral_dirac' G x.val hG.stronglyMeasurable]
  rw [integral_sum_measure hsum_int]
  simp_rw [integral_smul_measure]
  have htoReal_q : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq
  have htoReal_1q : (ENNReal.ofReal (1 - q)).toReal = 1 - q :=
    ENNReal.toReal_ofReal (by linarith)
  have htoReal : ∀ p : ℕ × ℕ,
      (ENNReal.ofReal (x.val p.1 * x.val p.2)).toReal =
        x.val p.1 * x.val p.2 := by
    intro p
    exact ENNReal.toReal_ofReal
      (mul_nonneg (x.property.2.1 p.1) (x.property.2.1 p.2))
  rw [htoReal_q, htoReal_1q]
  simp_rw [htoReal]
  have hinner : ∀ i : ℕ, Summable (fun j : ℕ =>
      x.val i * x.val j * RefreshPath.payoff G x.val i j) := by
    intro i
    refine (simplex_summable x).mul_left (x.val i) |>.of_norm_bounded (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (x.property.2.1 i) (x.property.2.1 j))]
    have hp := abs_payoff_le_one hbound x.val i j
    calc x.val i * x.val j * |RefreshPath.payoff G x.val i j|
        ≤ x.val i * x.val j * 1 := by
          exact mul_le_mul_of_nonneg_left hp
            (mul_nonneg (x.property.2.1 i) (x.property.2.1 j))
      _ = x.val i * x.val j := by ring
  have hfull : Summable (fun p : ℕ × ℕ =>
      x.val p.1 * x.val p.2 * RefreshPath.payoff G x.val p.1 p.2) := by
    refine (simplex_weight_summable x).of_norm_bounded (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (x.property.2.1 p.1) (x.property.2.1 p.2))]
    have hp := abs_payoff_le_one hbound x.val p.1 p.2
    calc x.val p.1 * x.val p.2 * |RefreshPath.payoff G x.val p.1 p.2|
        ≤ x.val p.1 * x.val p.2 * 1 := by
          exact mul_le_mul_of_nonneg_left hp
            (mul_nonneg (x.property.2.1 p.1) (x.property.2.1 p.2))
      _ = x.val p.1 * x.val p.2 := by ring
  have hsum_kernel : (∑' p : ℕ × ℕ,
      (x.val p.1 * x.val p.2) * ∫ y, G y ∂pairBase p x)
      = RefreshPath.kernel G x.val := by
    have hbase : ∀ p : ℕ × ℕ,
        ∫ y, G y ∂pairBase p x = RefreshPath.payoff G x.val p.1 p.2 :=
      fun p => integral_pairBase p x hG
    simp_rw [hbase]
    rw [hfull.tsum_prod' hinner]
    rw [RefreshPath.kernel]
  simp only [smul_eq_mul]
  rw [hsum_kernel, RefreshPath.op]

lemma stepKernel_isProbabilityMeasure (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : RefreshPath.simplex) (hx : RefreshPath.State x.val) :
    IsProbabilityMeasure (stepKernel q x) := by
  have h := integral_stepKernel q hq hq1 x (G := fun _ => (1 : ℝ))
    measurable_const (fun z => by norm_num)
  rw [RefreshPath.op_one q x.val hx] at h
  refine isProbabilityMeasure_iff_real.mpr ?_
  simpa [Measure.real, integral_const] using h

/-- The indicator of State has the same one-step payoff as the constant one. -/
lemma stepKernel_ae_state (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : RefreshPath.simplex) (hx : RefreshPath.State x.val) :
    ∀ᵐ y ∂(stepKernel q x), RefreshPath.State y := by
  let s : Set Y := {y | RefreshPath.State y}
  have hs : MeasurableSet s := TothMixing.measurableSet_state
  let G : Y → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hG : Measurable G := measurable_const.indicator hs
  have hbound : ∀ z, |G z| ≤ 1 := by
    intro z
    by_cases hz : z ∈ s <;> simp [G, hz]
  have hop : RefreshPath.op q G x.val = 1 := by
    have hcongr := RefreshPath.op_congr (f := G) (g := fun _ => (1 : ℝ))
      (fun z hz => by simp [G, s, hz]) q x.val hx
    rw [hcongr, RefreshPath.op_one q x.val hx]
  have hint := integral_stepKernel q hq hq1 x hG hbound
  have hInt : ∫ y, G y ∂(stepKernel q x) = (stepKernel q x).real s := by
    simpa [G] using (integral_indicator_const (μ := stepKernel q x) (e := (1 : ℝ)) hs)
  rw [hop, hInt] at hint
  have hμs : (stepKernel q x) s = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [Measure.real] using hint
  have hprob := stepKernel_isProbabilityMeasure q hq hq1 x hx
  have hμuniv : (stepKernel q x) Set.univ = 1 := hprob.measure_univ
  have hcompl : (stepKernel q x) sᶜ = 0 := by
    rw [measure_compl hs (by rw [hμs]; norm_num), hμuniv, hμs]
    simp
  rw [ae_iff]
  have hset : {a : Y | ¬ RefreshPath.State a} = sᶜ := by
    ext y
    simp [s]
  rw [hset]
  exact hcompl

lemma nextKernel_isProbabilityMeasure (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Y) (hx : RefreshPath.State x) :
    IsProbabilityMeasure (nextKernel q x) := by
  change IsProbabilityMeasure (stepKernel q (toSimplex x))
  exact stepKernel_isProbabilityMeasure q hq hq1 (toSimplex x)
    (by simpa [toSimplex_apply_state hx] using hx)

lemma ae_state_nextKernel (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Y) (hx : RefreshPath.State x) :
    ∀ᵐ y ∂(nextKernel q x), RefreshPath.State y := by
  change ∀ᵐ y ∂(stepKernel q (toSimplex x)), RefreshPath.State y
  exact stepKernel_ae_state q hq hq1 (toSimplex x)
    (by simpa [toSimplex_apply_state hx] using hx)

lemma nextKernel_integral (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Y) (hx : RefreshPath.State x) {G : Y → ℝ} (hG : Measurable G)
    (hbound : ∀ z, |G z| ≤ 1) :
    ∫ y, G y ∂(nextKernel q x) = RefreshPath.op q G x := by
  change ∫ y, G y ∂(stepKernel q (toSimplex x)) = RefreshPath.op q G x
  rw [integral_stepKernel q hq hq1 (toSimplex x) hG hbound,
    toSimplex_apply_state hx]

lemma step_law (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Y) (hx : RefreshPath.State x) :
    IsProbabilityMeasure (nextKernel q x) ∧
      (∀ᵐ y ∂(nextKernel q x), RefreshPath.State y) ∧
      ∀ g : Y → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
        (∫ z, g z ∂(nextKernel q x)) = RefreshPath.op q g x := by
  refine ⟨?_, ?_, ?_⟩
  · exact nextKernel_isProbabilityMeasure q hq hq1 x hx
  · exact ae_state_nextKernel q hq hq1 x hx
  · intro g hg hgb
    exact nextKernel_integral q hq hq1 x hx hg hgb

end WindowCoupling
end
end
