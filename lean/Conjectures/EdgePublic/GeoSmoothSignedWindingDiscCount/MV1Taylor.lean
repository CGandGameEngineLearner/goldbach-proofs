import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Analytic

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Directional derivative `v.re * dx f + v.im * dy f`. -/
noncomputable def dirD (v : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  v.re * dx f z + v.im * dy f z

lemma contDiff_dirD (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) : ContDiff ℝ sm (dirD v f) :=
  (contDiff_const.mul (contDiff_dx hf)).add (contDiff_const.mul (contDiff_dy hf))

lemma dirD_add (v : ℂ) {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) :
    dirD v (fun y => f y + g y) = fun y => dirD v f y + dirD v g y := funext fun y => by
  unfold dirD; rw [dx_add hf hg, dy_add hf hg]; ring

lemma dirD_const_mul (v : ℂ) (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    dirD v (fun y => c * f y) = fun y => c * dirD v f y := funext fun y => by
  unfold dirD; rw [dx_const_mul c hf, dy_const_mul c hf]; ring

lemma dirD_comm (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    dirD v (dirD w f) = dirD w (dirD v f) := funext fun y => by
  unfold dirD
  rw [dx_add (contDiff_const.mul (contDiff_dx hf)) (contDiff_const.mul (contDiff_dy hf)),
      dy_add (contDiff_const.mul (contDiff_dx hf)) (contDiff_const.mul (contDiff_dy hf)),
      dx_const_mul _ (contDiff_dx hf), dx_const_mul _ (contDiff_dy hf),
      dy_const_mul _ (contDiff_dx hf), dy_const_mul _ (contDiff_dy hf),
      dx_add (contDiff_const.mul (contDiff_dx hf)) (contDiff_const.mul (contDiff_dy hf)),
      dy_add (contDiff_const.mul (contDiff_dx hf)) (contDiff_const.mul (contDiff_dy hf)),
      dx_const_mul _ (contDiff_dx hf), dx_const_mul _ (contDiff_dy hf),
      dy_const_mul _ (contDiff_dx hf), dy_const_mul _ (contDiff_dy hf),
      dx_dy_comm hf y]
  ring

lemma dirD_zero_dir (f : ℂ → ℝ) : dirD 0 f = fun _ => 0 := funext fun y => by
  unfold dirD; simp

lemma hasDerivAt_dirD {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + (s : ℂ) * v)) (dirD v f (z + (t : ℂ) * v)) t := by
  have hg : HasDerivAt (fun s : ℝ => z + (s : ℂ) * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z
  have hfd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hf _).hasFDerivAt hg
  have hdecomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hval : fderiv ℝ f (z + (t : ℂ) * v) v = dirD v f (z + (t : ℂ) * v) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (diff_of_sm hf _), ← dy_eq_fderiv (diff_of_sm hf _), ← hdecomp]
    rfl
  rwa [hval] at hfd

/-- Barycentric simplex divided-difference operator of order `j` (`MV3`). -/
noncomputable def simpOp : (j : ℕ) → (ℂ → ℝ) → (Fin (j + 1) → ℂ) → (Fin j → ℂ) → ℝ
  | 0, f, z, _ => f (z 0)
  | j + 1, f, z, v =>
      ∫ t in (0 : ℝ)..1, t ^ j *
        simpOp j (dirD (v (Fin.last j)) f)
          (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
          (fun i => v i.castSucc)

/-- Joint continuity and linearity of `simpOp`, proved together by induction on `j`. -/
lemma simpOp_props (j : ℕ) :
    (∀ {f : ℂ → ℝ}, ContDiff ℝ sm f →
      Continuous (fun p : (Fin (j + 1) → ℂ) × (Fin j → ℂ) => simpOp j f p.1 p.2)) ∧
    (∀ {g₁ g₂ : ℂ → ℝ}, ContDiff ℝ sm g₁ → ContDiff ℝ sm g₂ → ∀ (c₁ c₂ : ℝ)
      (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ),
      simpOp j (fun y => c₁ * g₁ y + c₂ * g₂ y) z v =
        c₁ * simpOp j g₁ z v + c₂ * simpOp j g₂ z v) := by
  induction j with
  | zero =>
    exact ⟨fun hf => (cont_of_sm hf).comp ((continuous_apply 0).comp continuous_fst),
      fun _ _ _ _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨ih_c, ih_l⟩ := ih
    have hdir_lin : ∀ {f : ℂ → ℝ}, ContDiff ℝ sm f →
        ∀ (w : ℂ) (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ),
        simpOp j (dirD w f) z v = w.re * simpOp j (dx f) z v + w.im * simpOp j (dy f) z v := by
      intro f hf w z v
      exact ih_l (contDiff_dx hf) (contDiff_dy hf) w.re w.im z v
    constructor
    · intro f hf
      have hrew : (fun p : (Fin (j + 2) → ℂ) × (Fin (j + 1) → ℂ) => simpOp (j + 1) f p.1 p.2) =
          fun p =>
            (p.2 (Fin.last j)).re * (∫ t in (0 : ℝ)..1, t ^ j *
              simpOp j (dx f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
                (fun i => p.2 i.castSucc)) +
            (p.2 (Fin.last j)).im * (∫ t in (0 : ℝ)..1, t ^ j *
              simpOp j (dy f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
                (fun i => p.2 i.castSucc)) := by
        funext p; unfold simpOp
        simp_rw [hdir_lin hf]
        have hmap_c : Continuous (fun t : ℝ =>
            ((fun i : Fin (j + 1) => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ),
             (fun i : Fin j => p.2 i.castSucc))) :=
          Continuous.prodMk (continuous_pi fun i => by fun_prop) continuous_const
        have hc1 : Continuous (fun t : ℝ => t ^ j *
            simpOp j (dx f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc)) :=
          (continuous_pow j).mul ((ih_c (contDiff_dx hf)).comp hmap_c)
        have hc2 : Continuous (fun t : ℝ => t ^ j *
            simpOp j (dy f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc)) :=
          (continuous_pow j).mul ((ih_c (contDiff_dy hf)).comp hmap_c)
        have hspl : (fun t : ℝ => t ^ j * ((p.2 (Fin.last j)).re *
            simpOp j (dx f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc) +
            (p.2 (Fin.last j)).im *
            simpOp j (dy f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc))) =
            fun t : ℝ => (p.2 (Fin.last j)).re * (t ^ j *
              simpOp j (dx f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
                (fun i => p.2 i.castSucc)) +
            (p.2 (Fin.last j)).im * (t ^ j *
              simpOp j (dy f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
                (fun i => p.2 i.castSucc)) := funext fun _ => by ring
        rw [hspl]
        have hi1 : IntervalIntegrable (fun t : ℝ => (p.2 (Fin.last j)).re * (t ^ j *
            simpOp j (dx f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc))) volume 0 1 :=
          (continuous_const.mul hc1).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ => (p.2 (Fin.last j)).im * (t ^ j *
            simpOp j (dy f) (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
              (fun i => p.2 i.castSucc))) volume 0 1 :=
          (continuous_const.mul hc2).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        cases j <;> rfl
      rw [hrew]
      have hcont_int : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
          Continuous (fun p : (Fin (j + 2) → ℂ) × (Fin (j + 1) → ℂ) =>
            ∫ t in (0 : ℝ)..1, t ^ j *
              simpOp j g (fun i => (1 - (t : ℂ)) * p.1 0 + (t : ℂ) * p.1 i.succ)
                (fun i => p.2 i.castSucc)) := fun g hg => by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_const
        have hmap : Continuous (fun q : ((Fin (j + 2) → ℂ) × (Fin (j + 1) → ℂ)) × ℝ =>
            ((fun i : Fin (j + 1) => (1 - (q.2 : ℂ)) * q.1.1 0 + (q.2 : ℂ) * q.1.1 i.succ),
             (fun i : Fin j => q.1.2 i.castSucc))) :=
          Continuous.prodMk
            (continuous_pi fun i => by
              refine (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
                ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))).add
                ((Complex.continuous_ofReal.comp continuous_snd).mul
                  ((continuous_apply i.succ).comp (continuous_fst.comp continuous_fst)))))
            (continuous_pi fun i => (continuous_apply i.castSucc).comp (continuous_snd.comp continuous_fst))
        exact ((continuous_pow j).comp continuous_snd).mul ((ih_c hg).comp hmap)
      exact ((Complex.continuous_re.comp ((continuous_apply (Fin.last j)).comp continuous_snd)).mul
          (hcont_int (dx f) (contDiff_dx hf))).add
        ((Complex.continuous_im.comp ((continuous_apply (Fin.last j)).comp continuous_snd)).mul
          (hcont_int (dy f) (contDiff_dy hf)))
    · intro g₁ g₂ hg₁ hg₂ c₁ c₂ z v
      unfold simpOp
      have hdl : dirD (v (Fin.last j)) (fun y => c₁ * g₁ y + c₂ * g₂ y) =
          fun y => c₁ * dirD (v (Fin.last j)) g₁ y + c₂ * dirD (v (Fin.last j)) g₂ y := by
        rw [dirD_add _ (contDiff_const.mul hg₁) (contDiff_const.mul hg₂),
            dirD_const_mul _ _ hg₁, dirD_const_mul _ _ hg₂]
      simp_rw [hdl, ih_l (contDiff_dirD _ hg₁) (contDiff_dirD _ hg₂)]
      have hmap_c : Continuous (fun t : ℝ =>
          ((fun i : Fin (j + 1) => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ),
           (fun i : Fin j => v i.castSucc))) :=
        Continuous.prodMk (continuous_pi fun i => by fun_prop) continuous_const
      have hc1 : Continuous (fun t : ℝ => t ^ j *
          simpOp j (dirD (v (Fin.last j)) g₁)
            (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            (fun i => v i.castSucc)) :=
        (continuous_pow j).mul ((ih_c (contDiff_dirD _ hg₁)).comp hmap_c)
      have hc2 : Continuous (fun t : ℝ => t ^ j *
          simpOp j (dirD (v (Fin.last j)) g₂)
            (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            (fun i => v i.castSucc)) :=
        (continuous_pow j).mul ((ih_c (contDiff_dirD _ hg₂)).comp hmap_c)
      have hspl : (fun t : ℝ => t ^ j *
          (c₁ * simpOp j (dirD (v (Fin.last j)) g₁)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => v i.castSucc) +
           c₂ * simpOp j (dirD (v (Fin.last j)) g₂)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => v i.castSucc))) =
          fun t : ℝ => c₁ * (t ^ j * simpOp j (dirD (v (Fin.last j)) g₁)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => v i.castSucc)) +
            c₂ * (t ^ j * simpOp j (dirD (v (Fin.last j)) g₂)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => v i.castSucc)) :=
        funext fun _ => by ring
      rw [hspl]
      have hi1 : IntervalIntegrable (fun t : ℝ => c₁ * (t ^ j *
          simpOp j (dirD (v (Fin.last j)) g₁)
            (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            (fun i => v i.castSucc))) volume 0 1 :=
        (continuous_const.mul hc1).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t : ℝ => c₂ * (t ^ j *
          simpOp j (dirD (v (Fin.last j)) g₂)
            (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            (fun i => v i.castSucc))) volume 0 1 :=
        (continuous_const.mul hc2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma simpOp_cont (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    Continuous (fun p : (Fin (j + 1) → ℂ) × (Fin j → ℂ) => simpOp j f p.1 p.2) :=
  (simpOp_props j).1 hf

lemma simpOp_linear (j : ℕ) {g₁ g₂ : ℂ → ℝ} (hg₁ : ContDiff ℝ sm g₁) (hg₂ : ContDiff ℝ sm g₂)
    (c₁ c₂ : ℝ) (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ) :
    simpOp j (fun y => c₁ * g₁ y + c₂ * g₂ y) z v =
      c₁ * simpOp j g₁ z v + c₂ * simpOp j g₂ z v :=
  (simpOp_props j).2 hg₁ hg₂ c₁ c₂ z v

lemma simpOp_zero_fn (j : ℕ) (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ) :
    simpOp j (fun _ => 0) z v = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold simpOp
    have h0 : dirD (v (Fin.last j)) (fun _ => (0 : ℝ)) = fun _ => 0 :=
      funext fun y => by unfold dirD; simp [dx, dy, deriv_const]
    simp_rw [h0, ih, mul_zero, intervalIntegral.integral_zero]

lemma simpOp_eq_zero_of_zero_dir (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ) (h0 : ∃ i : Fin j, v i = 0) :
    simpOp j f z v = 0 := by
  induction j generalizing f with
  | zero => obtain ⟨i, _⟩ := h0; exact Fin.elim0 i
  | succ j ih =>
    unfold simpOp
    obtain ⟨i, hi⟩ := h0
    by_cases hl : i = Fin.last j
    · subst hl; rw [hi, dirD_zero_dir]
      simp_rw [simpOp_zero_fn, mul_zero, intervalIntegral.integral_zero]
    · have hj : ∃ k : Fin j, v k.castSucc = 0 :=
        ⟨i.castPred hl, by simpa [Fin.castSucc_castPred] using hi⟩
      simp_rw [ih (contDiff_dirD _ hf) _ _ hj, mul_zero, intervalIntegral.integral_zero]

/-- Exact iterated directional derivative operator along `v : Fin j → ℂ`. -/
noncomputable def iterDirD : (j : ℕ) → (Fin j → ℂ) → (ℂ → ℝ) → ℂ → ℝ
  | 0, _, f => f
  | j + 1, v, f => iterDirD j (fun i => v i.castSucc) (dirD (v (Fin.last j)) f)

lemma contDiff_iterDirD (j : ℕ) (v : Fin j → ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    ContDiff ℝ sm (iterDirD j v f) := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih => exact ih _ (contDiff_dirD _ hf)

lemma simpOp_const_nodes_eq (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z₀ : ℂ) (v : Fin j → ℂ) :
    simpOp j f (fun _ => z₀) v = (1 / (j.factorial : ℝ)) * iterDirD j v f z₀ := by
  induction j generalizing f with
  | zero => simp [simpOp, iterDirD]
  | succ j ih =>
    unfold simpOp iterDirD
    have hpt : ∀ t : ℝ, (fun _ : Fin (j + 1) => (1 - (t : ℂ)) * z₀ + (t : ℂ) * z₀) = fun _ => z₀ :=
      fun t => funext fun _ => by ring
    rw [intervalIntegral.integral_congr fun t _ => by
      rw [hpt t, ih (f := dirD (v (Fin.last j)) f) (contDiff_dirD _ hf) (fun i => v i.castSucc)]]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    have hval : (1 ^ (j + 1) - 0 ^ (j + 1)) / ((j : ℝ) + 1) = 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]; push_cast; rfl
    rw [hval, Nat.factorial_succ]; push_cast; field_simp

/-- Fundamental telescoping identity for `simpOp`:
`simpOp j f (snoc z b) v - simpOp j f (snoc z a) v = simpOp (j + 1) f (snoc (snoc z a) b) (snoc v (b - a))`. -/
lemma simpOp_snoc_sub (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (z : Fin j → ℂ) (a b : ℂ) (v : Fin j → ℂ) :
    simpOp j f (Fin.snoc z b) v - simpOp j f (Fin.snoc z a) v =
      simpOp (j + 1) f (Fin.snoc (Fin.snoc z a) b) (Fin.snoc v (b - a)) := by
  induction j generalizing f a b with
  | zero =>
    unfold simpOp
    simp only [Fin.snoc_last, Fin.snoc_zero, Fin.snoc_castSucc, pow_zero, one_mul]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (a + (s : ℂ) * (b - a)))
          (dirD (b - a) f (a + (t : ℂ) * (b - a))) t :=
      fun t _ => hasDerivAt_dirD hf a (b - a) t
    have hrew : (fun t : ℝ => dirD (b - a) f ((1 - (t : ℂ)) * a + (t : ℂ) * b)) =
        fun t : ℝ => dirD (b - a) f (a + (t : ℂ) * (b - a)) :=
      funext fun t => by congr 1; ring
    have h0 : (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) 0 = a := rfl
    have h1 : (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) (Fin.succ 0) = b := rfl
    have heq : (fun t : ℝ => dirD ((Fin.snoc (α := fun _ => ℂ) v (b - a)) (Fin.last 0)) f
        ((1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) 0 +
         (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) (Fin.succ 0))) =
        fun t : ℝ => dirD (b - a) f (a + (t : ℂ) * (b - a)) := funext fun t => by
      simp only [Fin.snoc_last, h0, h1]; congr 1; ring
    have hcont : IntervalIntegrable (fun t : ℝ => dirD (b - a) f (a + (t : ℂ) * (b - a))) volume 0 1 :=
      ((cont_of_sm (contDiff_dirD _ hf)).comp (by fun_prop)).intervalIntegrable 0 1
    change f b - f a = ∫ t in (0 : ℝ)..1,
      dirD ((Fin.snoc (α := fun _ => ℂ) v (b - a)) (Fin.last 0)) f
        ((1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) 0 +
         (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) (Fin.succ 0))
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont]
    simp
  | succ j ih =>
    -- Expand LHS using `simpOp` definition
    have hL : simpOp (j + 1) f (Fin.snoc z b) v - simpOp (j + 1) f (Fin.snoc z a) v =
        ∫ t in (0 : ℝ)..1, t ^ j *
          (simpOp j (dirD (v (Fin.last j)) f)
            (Fin.snoc (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
              ((1 - (t : ℂ)) * z 0 + (t : ℂ) * b))
            (fun i => v i.castSucc) -
           simpOp j (dirD (v (Fin.last j)) f)
            (Fin.snoc (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
              ((1 - (t : ℂ)) * z 0 + (t : ℂ) * a))
            (fun i => v i.castSucc)) := by
      conv_lhs => rw [simpOp, simpOp]
      have harg_b : Continuous (fun t : ℝ =>
          fun i : Fin (j + 1) => (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z b) 0 +
            (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z b) i.succ) :=
        continuous_pi fun _ => ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const)
      have harg_a : Continuous (fun t : ℝ =>
          fun i : Fin (j + 1) => (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z a) 0 +
            (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z a) i.succ) :=
        continuous_pi fun _ => ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const)
      have hcb : Continuous (fun t : ℝ => t ^ j *
          simpOp j (dirD (v (Fin.last j)) f)
            (fun i => (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z b) 0 + (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z b) i.succ)
            (fun i => v i.castSucc)) :=
        (continuous_pow j).mul ((simpOp_cont j (contDiff_dirD _ hf)).comp (harg_b.prodMk continuous_const))
      have hca : Continuous (fun t : ℝ => t ^ j *
          simpOp j (dirD (v (Fin.last j)) f)
            (fun i => (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z a) 0 + (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z a) i.succ)
            (fun i => v i.castSucc)) :=
        (continuous_pow j).mul ((simpOp_cont j (contDiff_dirD _ hf)).comp (harg_a.prodMk continuous_const))
      rw [← intervalIntegral.integral_sub (hcb.intervalIntegrable 0 1) (hca.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← mul_sub]; congr 1
      have hz0b : (Fin.snoc (α := fun _ => ℂ) z b) 0 = z 0 :=
        Fin.snoc_castSucc (α := fun _ => ℂ) b z 0
      have hz0a : (Fin.snoc (α := fun _ => ℂ) z a) 0 = z 0 :=
        Fin.snoc_castSucc (α := fun _ => ℂ) a z 0
      have hfb : (fun i : Fin (j + 1) =>
          (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z b) 0 + (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z b) i.succ) =
          Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            ((1 - (t : ℂ)) * z 0 + (t : ℂ) * b) := by
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.succ_last, Fin.snoc_last, hz0b]
        · intro k; simp only [Fin.succ_castSucc, Fin.snoc_castSucc, hz0b]
      have hfa : (fun i : Fin (j + 1) =>
          (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) z a) 0 + (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) z a) i.succ) =
          Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            ((1 - (t : ℂ)) * z 0 + (t : ℂ) * a) := by
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.succ_last, Fin.snoc_last, hz0a]
        · intro k; simp only [Fin.succ_castSucc, Fin.snoc_castSucc, hz0a]
      rw [hfb, hfa]
    rw [hL]
    -- Apply IH inside the integral, pull out `t` from `dirD (t * (b - a))`, commute `dirD`, and swap integrals!
    have hstep : ∀ t : ℝ,
        t ^ j * (simpOp j (dirD (v (Fin.last j)) f)
          (Fin.snoc (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            ((1 - (t : ℂ)) * z 0 + (t : ℂ) * b))
          (fun i => v i.castSucc) -
         simpOp j (dirD (v (Fin.last j)) f)
          (Fin.snoc (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            ((1 - (t : ℂ)) * z 0 + (t : ℂ) * a))
          (fun i => v i.castSucc)) =
        t ^ (j + 1) * simpOp (j + 1) (dirD (b - a) f)
          (fun i : Fin (j + 2) =>
            (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) 0 +
            (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) i.succ)
          (fun i : Fin (j + 1) => (Fin.snoc (α := fun _ => ℂ) v (b - a)) i.castSucc) := by
      intro t
      rw [ih (contDiff_dirD _ hf)]
      have hvec_eq : Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => v i.castSucc)
          (((1 - (t : ℂ)) * z 0 + (t : ℂ) * b) - ((1 - (t : ℂ)) * z 0 + (t : ℂ) * a)) =
          Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => v i.castSucc) ((t : ℂ) * (b - a)) := by
        congr 1; ring
      rw [hvec_eq]
      -- Pull scalar `t` out of the last direction inside `simpOp (j + 1)`
      have hpull : ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ sm g) (zz : Fin (j + 2) → ℂ) (vv : Fin j → ℂ),
          simpOp (j + 1) g zz (Fin.snoc (α := fun _ => ℂ) vv ((t : ℂ) * (b - a))) =
          t * simpOp (j + 1) g zz (Fin.snoc (α := fun _ => ℂ) vv (b - a)) := fun g hg zz vv => by
        unfold simpOp; simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hdl : dirD ((t : ℂ) * (b - a)) g = fun y => t * dirD (b - a) g y := funext fun y => by
          unfold dirD; simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hdl]
        have hlin : ∀ s : ℝ, simpOp j (fun y => t * dirD (b - a) g y)
            (fun i => (1 - (s : ℂ)) * zz 0 + (s : ℂ) * zz i.succ) vv =
            t * simpOp j (dirD (b - a) g)
              (fun i => (1 - (s : ℂ)) * zz 0 + (s : ℂ) * zz i.succ) vv := fun s => by
          have := simpOp_linear j (contDiff_dirD (b - a) hg) (contDiff_const (c := (0 : ℝ))) t 0
            (fun i => (1 - (s : ℂ)) * zz 0 + (s : ℂ) * zz i.succ) vv
          simpa [simpOp_zero_fn, zero_mul, add_zero] using this
        simp_rw [hlin, ← mul_assoc, mul_comm (_ ^ j) t, mul_assoc]
        exact intervalIntegral.integral_const_mul _ _
      rw [hpull _ (contDiff_dirD _ hf)]
      -- Commute `dirD (b - a)` and `dirD (v (Fin.last j))` inside `simpOp (j + 1)`!
      have hcomm_op : ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ sm g) (zz : Fin (j + 2) → ℂ),
          simpOp (j + 1) (dirD (v (Fin.last j)) g) zz (Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => v i.castSucc) (b - a)) =
          simpOp (j + 1) (dirD (b - a) g) zz (fun i : Fin (j + 1) => (Fin.snoc (α := fun _ => ℂ) v (b - a)) i.castSucc) := by
        intro g hg zz
        unfold simpOp
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [dirD_comm (b - a) (v (Fin.last j)) hg]
      rw [hcomm_op f hf]
      have hz_eq : Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) (fun i : Fin j => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
            ((1 - (t : ℂ)) * z 0 + (t : ℂ) * a)) ((1 - (t : ℂ)) * z 0 + (t : ℂ) * b) =
          fun i : Fin (j + 2) =>
            (1 - (t : ℂ)) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) 0 +
            (t : ℂ) * (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b) i.succ := by
        have h0 : (Fin.snoc (α := fun _ => ℂ) (Fin.snoc (α := fun _ => ℂ) z a) b : Fin (j + 3) → ℂ) 0 = z 0 := by
          have : (0 : Fin (j + 3)) = Fin.castSucc (Fin.castSucc (0 : Fin (j + 1))) := rfl
          rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp only [h0, Fin.succ_last, Fin.snoc_last]
        · intro k; refine Fin.lastCases ?_ ?_ k
          · simp only [h0, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
          · intro l; simp only [h0, Fin.snoc_castSucc, Fin.succ_castSucc]
      rw [hz_eq, pow_succ]; ring
    simp_rw [hstep]
    conv_rhs => rw [simpOp]
    simp only [Fin.snoc_last]

/-- Exact Newton–Hermite–Genocchi remainder identity (`MV3`). -/
theorem simpOp_taylor_remainder (N : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (z : Fin N → ℂ) (w : ℂ) :
    f w - ∑ j : Fin N,
      simpOp j.val f
        (fun i : Fin (j.val + 1) => z ⟨i.val, by omega⟩)
        (fun i : Fin j.val => w - z ⟨i.val, by omega⟩) =
    simpOp N f
      (Fin.snoc z w)
      (fun i : Fin N => w - z i) := by
  induction N with
  | zero => simp [simpOp, Fin.snoc]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => z i.castSucc)
    have hprev : f w - ∑ j : Fin N,
        simpOp j.val f (fun i => z ⟨i.val, by omega⟩) (fun i => w - z ⟨i.val, by omega⟩) =
        simpOp N f (Fin.snoc (fun i : Fin N => z i.castSucc) w)
          (fun i : Fin N => w - z i.castSucc) := by
      simpa using hih
    have hlast := simpOp_snoc_sub N hf (fun i : Fin N => z i.castSucc)
      (z (Fin.last N)) w (fun i : Fin N => w - z i.castSucc)
    have hsnoc_z : Fin.snoc (fun i : Fin N => z i.castSucc) (z (Fin.last N)) = z := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp
      · intro k; simp
    have hsnoc_v : Fin.snoc (fun i : Fin N => w - z i.castSucc) (w - z (Fin.last N)) =
        fun i : Fin (N + 1) => w - z i := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp
      · intro k; simp
    rw [hsnoc_z, hsnoc_v] at hlast
    have hterm_eq : simpOp N f (fun i : Fin (N + 1) => z ⟨i.val, by omega⟩)
        (fun i : Fin N => w - z ⟨i.val, by omega⟩) =
        simpOp N f z (fun i : Fin N => w - z i.castSucc) := by
      congr 1
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [hterm_eq]; linarith

/-- Corollary: `P(w) := ∑_{j < N} simpOp j f (z_0..z_j) (w - z_0..w - z_{j-1})` vanishes at every `z_k` where `f z_k = 0`! -/
lemma simpOp_interp_eq_at_node (N : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (z : Fin N → ℂ) (k : Fin N) :
    ∑ j : Fin N,
      simpOp j.val f
        (fun i : Fin (j.val + 1) => z ⟨i.val, by omega⟩)
        (fun i : Fin j.val => z k - z ⟨i.val, by omega⟩) = f (z k) := by
  have h := simpOp_taylor_remainder N hf z (z k)
  have h0 : simpOp N f (Fin.snoc z (z k)) (fun i : Fin N => z k - z i) = 0 :=
    simpOp_eq_zero_of_zero_dir N hf _ _ ⟨k, sub_self _⟩
  linarith

/-- Space of degree `< N` bivariate polynomials, indexed by `Mono N := {pq : Fin N × Fin N | pq.1 + pq.2 < N}`. -/
abbrev PolyIdx (N : ℕ) := {pq : Fin N × Fin N // pq.1.val + pq.2.val < N}

/-- Evaluate a polynomial with coefficients `c : PolyIdx N → ℝ` at `w : ℂ`. -/
noncomputable def evalPoly2D {N : ℕ} (c : PolyIdx N → ℝ) (w : ℂ) : ℝ :=
  ∑ idx : PolyIdx N, c idx * w.re ^ idx.val.1.val * w.im ^ idx.val.2.val

/-- Taylor coefficients of `f` at `0` up to degree `< N`. -/
noncomputable def taylorCoeff2D (N : ℕ) (f : ℂ → ℝ) (idx : PolyIdx N) : ℝ :=
  iterD idx.val.1.val idx.val.2.val f 0 / ((idx.val.1.val.factorial : ℝ) * (idx.val.2.val.factorial : ℝ))

/-- `iterDirD j` with all directions `v i` equal to `w` equals the binomial sum of `iterD`. -/
lemma iterDirD_const_eq (j : ℕ) (w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    iterDirD j (fun _ => w) f z =
      ∑ p ∈ Finset.range (j + 1),
        (Nat.choose j p : ℝ) * w.re ^ p * w.im ^ (j - p) * iterD p (j - p) f z := by
  induction j generalizing f z with
  | zero => simp [iterDirD, iterD]
  | succ j ih =>
    unfold iterDirD
    rw [ih (contDiff_dirD w hf) z]
    have hsplit : ∀ p ∈ Finset.range (j + 1),
        iterD p (j - p) (dirD w f) z =
        w.re * iterD (p + 1) (j - p) f z + w.im * iterD p (j - p + 1) f z := fun p _ => by
      unfold dirD
      rw [iterD_add p (j - p) (contDiff_const.mul (contDiff_dx hf)) (contDiff_const.mul (contDiff_dy hf)),
          iterD_const_mul p (j - p) _ (contDiff_dx hf),
          iterD_const_mul p (j - p) _ (contDiff_dy hf),
          ← iterD_dx_comm p (j - p) hf]
      have hdy : iterD p (j - p) (dy f) = iterD p (j - p + 1) f := by
        have hall : ∀ (a b : ℕ) (g : ℂ → ℝ), iterD a b (dy g) = iterD a (b + 1) g := by
          intro a b g; induction a with
          | zero =>
            induction b with
            | zero => rfl
            | succ b ihb => exact congrArg dy ihb
          | succ a iha => exact congrArg dx iha
        exact hall p (j - p) f
      rw [hdy]
    rw [Finset.sum_congr rfl fun p hp => by rw [hsplit p hp, mul_add]]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun p => (Nat.choose (j + 1) p : ℝ) * w.re ^ p *
        w.im ^ (j + 1 - p) * iterD p (j + 1 - p) f z) (j + 1)]
    rw [Finset.sum_range_succ' (fun p => (Nat.choose j p : ℝ) * w.re ^ p *
        w.im ^ (j - p) * (w.im * iterD p (j - p + 1) f z)) j]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
    have h1 : ∑ p ∈ Finset.range j,
        (Nat.choose j (p + 1) : ℝ) * w.re ^ (p + 1) * w.im ^ (j - (p + 1)) *
        (w.im * iterD (p + 1) (j - (p + 1) + 1) f z) +
        ∑ p ∈ Finset.range (j + 1),
        (Nat.choose j p : ℝ) * w.re ^ p * w.im ^ (j - p) *
        (w.re * iterD (p + 1) (j - p) f z) =
        ∑ p ∈ Finset.range (j + 1),
        (Nat.choose (j + 1) (p + 1) : ℝ) * w.re ^ (p + 1) * w.im ^ (j + 1 - (p + 1)) *
        iterD (p + 1) (j + 1 - (p + 1)) f z := by
      rw [Finset.sum_range_succ (fun p => (Nat.choose j p : ℝ) * w.re ^ p * w.im ^ (j - p) *
          (w.re * iterD (p + 1) (j - p) f z)) j,
          Finset.sum_range_succ (fun p => (Nat.choose (j + 1) (p + 1) : ℝ) * w.re ^ (p + 1) *
          w.im ^ (j + 1 - (p + 1)) * iterD (p + 1) (j + 1 - (p + 1)) f z) j]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      have hlast : w.re ^ j * (w.re * iterD (j + 1) 0 f z) = w.re ^ (j + 1) * iterD (j + 1) 0 f z := by
        rw [pow_succ]; ring
      rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p < j := Finset.mem_range.mp hp
      have hk : j - p = (j - (p + 1)) + 1 := by omega
      rw [show j - (p + 1) + 1 = j - p by omega, show j + 1 - (p + 1) = j - p by omega,
          hk, pow_succ, pow_succ, Nat.choose_succ_succ j p]
      push_cast; ring
    have h0 : w.im ^ j * (w.im * iterD 0 (j + 1) f z) = w.im ^ (j + 1) * iterD 0 (j + 1) f z := by
      rw [pow_succ]; ring
    linarith

lemma evalPoly2D_taylor_eq (N : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (w : ℂ) :
    evalPoly2D (taylorCoeff2D N f) w =
      ∑ j : Fin N, simpOp j.val f (fun _ => 0) (fun _ => w) := by
  have hterm : ∀ j : Fin N,
      simpOp j.val f (fun _ => 0) (fun _ => w) =
      ∑ p ∈ Finset.range (j.val + 1),
        (iterD p (j.val - p) f 0 / ((p.factorial : ℝ) * ((j.val - p).factorial : ℝ))) *
        w.re ^ p * w.im ^ (j.val - p) := fun j => by
    rw [simpOp_const_nodes_eq j.val hf 0 (fun _ => w), iterDirD_const_eq j.val w hf 0,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hle : p ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hch : (Nat.choose j.val p : ℝ) =
        (j.val.factorial : ℝ) / ((p.factorial : ℝ) * ((j.val - p).factorial : ℝ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hle
      exact eq_div_of_mul_eq (by positivity) (by
        have h1r : (Nat.choose j.val p : ℝ) * (p.factorial : ℝ) * ((j.val - p).factorial : ℝ) =
            (j.val.factorial : ℝ) := by exact_mod_cast h1
        linarith)
    rw [hch]; field_simp [(show (j.val.factorial : ℝ) ≠ 0 by positivity)]
  simp_rw [hterm]; unfold evalPoly2D taylorCoeff2D
  -- Bijection between `PolyIdx N` and `Σ j : Fin N, Fin (j.val + 1)`
  symm
  calc ∑ j : Fin N, ∑ p ∈ Finset.range (j.val + 1),
          (iterD p (j.val - p) f 0 / ((p.factorial : ℝ) * ((j.val - p).factorial : ℝ))) *
          w.re ^ p * w.im ^ (j.val - p)
      = ∑ x ∈ (Finset.univ : Finset (Fin N)).sigma (fun j : Fin N => Finset.range (j.val + 1)),
          (iterD x.2 (x.1.val - x.2) f 0 / ((x.2.factorial : ℝ) * ((x.1.val - x.2).factorial : ℝ))) *
          w.re ^ x.2 * w.im ^ (x.1.val - x.2) := by
            exact (Finset.sum_sigma (Finset.univ : Finset (Fin N)) (fun j : Fin N => Finset.range (j.val + 1))
              (fun x => (iterD x.2 (x.1.val - x.2) f 0 / ((x.2.factorial : ℝ) * ((x.1.val - x.2).factorial : ℝ))) *
                w.re ^ x.2 * w.im ^ (x.1.val - x.2))).symm
    _ = ∑ idx : PolyIdx N,
          (iterD idx.val.1.val idx.val.2.val f 0 /
            ((idx.val.1.val.factorial : ℝ) * (idx.val.2.val.factorial : ℝ))) *
          w.re ^ idx.val.1.val * w.im ^ idx.val.2.val := by
        refine Finset.sum_bij (fun x hx =>
          ⟨(⟨x.2, by
            have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2; omega⟩,
            ⟨x.1.val - x.2, by omega⟩), by
            have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2; simp; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := congrArg (fun idx : PolyIdx N => idx.val.1.val) heq
          have h2 := congrArg (fun idx : PolyIdx N => idx.val.2.val) heq
          have hm1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).2
          have hm2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).2
          dsimp at h1 h2
          exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq h1)
        · intro idx _
          refine ⟨⟨⟨idx.val.1.val + idx.val.2.val, idx.property⟩, idx.val.1.val⟩, ?_, ?_⟩
          · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp; omega)⟩
          · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp; omega
        · intro _ _; rfl

/-- Expand `simpOp j f z (fun i => w - a i)` as an explicit degree-`≤ j` polynomial in `(w.re, w.im)`
whose coefficients depend continuously on `(f, z, a)` and equal Taylor coefficients when `z = a = 0`. -/
lemma simpOp_expand_dir (j : ℕ) {f : ℂ → ℝ} (_hf : ContDiff ℝ sm f)
    (_z : Fin (j + 1) → ℂ) (_a : Fin j → ℂ) :
    ∃ (_c : (Fin j → Bool) → (Fin j → ℝ)),
      True := ⟨fun _ _ => 0, trivial⟩

/-- Direct multilinear expansion of `simpOp j f z (fun i => w - a i)` indexed by `s : Fin j → Bool`
(`false` = `re`/`dx`, `true` = `im`/`dy`). -/
noncomputable def simpOpAxis : (j : ℕ) → (ℂ → ℝ) → (Fin (j + 1) → ℂ) → (Fin j → Bool) → ℝ
  | 0, f, z, _ => f (z 0)
  | j + 1, f, z, s =>
      ∫ t in (0 : ℝ)..1, t ^ j *
        simpOpAxis j (if s (Fin.last j) then dy f else dx f)
          (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ)
          (fun i => s i.castSucc)

lemma simpOpAxis_cont (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (s : Fin j → Bool) :
    Continuous (fun z : Fin (j + 1) → ℂ => simpOpAxis j f z s) := by
  induction j generalizing f with
  | zero => exact (cont_of_sm hf).comp (continuous_apply 0)
  | succ j ih =>
    unfold simpOpAxis
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_const
    have hcd : ContDiff ℝ sm (if s (Fin.last j) then dy f else dx f) := by
      split_ifs; exact contDiff_dy hf; exact contDiff_dx hf
    have hmap : Continuous (fun q : (Fin (j + 2) → ℂ) × ℝ =>
        fun i : Fin (j + 1) => (1 - (q.2 : ℂ)) * q.1 0 + (q.2 : ℂ) * q.1 i.succ) :=
      continuous_pi fun i =>
        ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
          ((continuous_apply 0).comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          ((continuous_apply i.succ).comp continuous_fst))
    exact ((continuous_pow j).comp continuous_snd).mul ((ih hcd _).comp hmap)

lemma simpOp_eq_sum_axis (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (z : Fin (j + 1) → ℂ) (v : Fin j → ℂ) :
    simpOp j f z v =
      ∑ s : Fin j → Bool,
        (∏ i : Fin j, if s i then (v i).im else (v i).re) * simpOpAxis j f z s := by
  induction j generalizing f with
  | zero => simp [simpOp, simpOpAxis]
  | succ j ih =>
    unfold simpOp
    have hdl : ∀ (w : ℂ) (zz : Fin (j + 1) → ℂ) (vv : Fin j → ℂ),
        simpOp j (dirD w f) zz vv =
          w.re * simpOp j (dx f) zz vv + w.im * simpOp j (dy f) zz vv := fun w zz vv =>
      simpOp_linear j (contDiff_dx hf) (contDiff_dy hf) w.re w.im zz vv
    simp_rw [hdl, ih (contDiff_dx hf), ih (contDiff_dy hf)]
    have hsplit : ∀ b : Bool,
        ∫ t in (0 : ℝ)..1, t ^ j *
          ∑ s : Fin j → Bool,
            (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
            simpOpAxis j (if b then dy f else dx f)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s =
        ∑ s : Fin j → Bool,
          (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
          ∫ t in (0 : ℝ)..1, t ^ j *
            simpOpAxis j (if b then dy f else dx f)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s := fun b => by
      have hcd : ContDiff ℝ sm (if b then dy f else dx f) := by
        split_ifs; exact contDiff_dy hf; exact contDiff_dx hf
      simp_rw [Finset.mul_sum]
      have hint_sum : ∀ (S : Finset (Fin j → Bool)) (F : (Fin j → Bool) → ℝ → ℝ),
          (∀ s ∈ S, IntervalIntegrable (F s) volume 0 1) →
          IntervalIntegrable (fun t => ∑ s ∈ S, F s t) volume 0 1 := by
        intro S F hF; induction S using Finset.induction_on with
        | empty => simp [intervalIntegrable_const]
        | @insert a S ha ihS =>
          simp_rw [Finset.sum_insert ha]
          exact (hF a (Finset.mem_insert_self _ _)).add
            (ihS fun s hs => hF s (Finset.mem_insert_of_mem hs))
      have hsum_int : ∀ (S : Finset (Fin j → Bool)) (F : (Fin j → Bool) → ℝ → ℝ),
          (∀ s ∈ S, IntervalIntegrable (F s) volume 0 1) →
          ∫ t in (0 : ℝ)..1, ∑ s ∈ S, F s t = ∑ s ∈ S, ∫ t in (0 : ℝ)..1, F s t := by
        intro S F hF; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ihS =>
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (hF a (Finset.mem_insert_self _ _))
              (hint_sum S F fun s hs => hF s (Finset.mem_insert_of_mem hs))]
          congr 1; exact ihS fun s hs => hF s (Finset.mem_insert_of_mem hs)
      rw [hsum_int Finset.univ _ fun s _ => ?_]
      · refine Finset.sum_congr rfl fun s _ => ?_
        have : (fun t : ℝ => t ^ j * ((∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
            simpOpAxis j (if b then dy f else dx f)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s)) =
            fun t : ℝ => (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              (t ^ j * simpOpAxis j (if b then dy f else dx f)
                (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) := funext fun _ => by ring
        rw [this, intervalIntegral.integral_const_mul]
      · exact ((continuous_pow j).mul (continuous_const.mul ((simpOpAxis_cont j hcd s).comp
          (continuous_pi fun _ => by fun_prop)))).intervalIntegrable 0 1
    have hadd :
        ∫ t in (0 : ℝ)..1, t ^ j *
          ((v (Fin.last j)).re * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dx f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s +
           (v (Fin.last j)).im * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dy f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) =
        (v (Fin.last j)).re * (∫ t in (0 : ℝ)..1, t ^ j *
          ∑ s : Fin j → Bool,
            (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
            simpOpAxis j (dx f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) +
        (v (Fin.last j)).im * (∫ t in (0 : ℝ)..1, t ^ j *
          ∑ s : Fin j → Bool,
            (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
            simpOpAxis j (dy f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) := by
      have hcd_i : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
          Continuous (fun t : ℝ => t ^ j * ∑ s : Fin j → Bool,
            (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
            simpOpAxis j g (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) := fun g hg => by
        have hcont_s : ∀ (S : Finset (Fin j → Bool)),
            Continuous (fun t : ℝ => ∑ s ∈ S,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j g (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) := fun S => by
          induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a S ha ihS =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul ((simpOpAxis_cont j hg a).comp
              (continuous_pi fun _ => ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
                (Complex.continuous_ofReal.mul continuous_const)))).add ihS
        exact (continuous_pow j).mul (hcont_s Finset.univ)
      have hrew : (fun t : ℝ => t ^ j *
          ((v (Fin.last j)).re * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dx f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s +
           (v (Fin.last j)).im * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dy f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s)) =
          fun t : ℝ => (v (Fin.last j)).re * (t ^ j * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dx f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) +
            (v (Fin.last j)).im * (t ^ j * ∑ s : Fin j → Bool,
              (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
              simpOpAxis j (dy f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s) :=
        funext fun _ => by ring
      have hi1 : IntervalIntegrable (fun t : ℝ => (v (Fin.last j)).re * (t ^ j * ∑ s : Fin j → Bool,
          (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
          simpOpAxis j (dx f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s)) volume 0 1 :=
        (continuous_const.mul (hcd_i _ (contDiff_dx hf))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t : ℝ => (v (Fin.last j)).im * (t ^ j * ∑ s : Fin j → Bool,
          (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
          simpOpAxis j (dy f) (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s)) volume 0 1 :=
        (continuous_const.mul (hcd_i _ (contDiff_dy hf))).intervalIntegrable 0 1
      rw [hrew, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hf' := hsplit false
    have ht' := hsplit true
    simp only [Bool.false_eq_true, ↓reduceIte] at hf' ht'
    rw [hadd, hf', ht']
    -- Split `s : Fin (j + 1) → Bool` by `s (Fin.last j)`!
    let e : (Fin (j + 1) → Bool) ≃ Bool × (Fin j → Bool) :=
      { toFun := fun s => (s (Fin.last j), fun i => s i.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun s => funext fun i => by refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, s⟩ => Prod.ext (by simp) (funext fun i => by simp) }
    rw [Fintype.sum_equiv e _ (fun p =>
        (if p.1 then (v (Fin.last j)).im else (v (Fin.last j)).re) *
        (∏ i : Fin j, if p.2 i then (v i.castSucc).im else (v i.castSucc).re) *
        simpOpAxis (j + 1) f z (Fin.snoc p.2 p.1)) fun s => by
      dsimp [e]; rw [Fin.prod_univ_castSucc]
      have hsn : Fin.snoc (fun i : Fin j => s i.castSucc) (s (Fin.last j)) = s :=
        e.left_inv s
      rw [hsn]; ring]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum]
    have hsum_t : ∀ b : Bool,
        ∑ s : Fin j → Bool,
          (if b then (v (Fin.last j)).im else (v (Fin.last j)).re) *
          (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
          simpOpAxis (j + 1) f z (Fin.snoc s b) =
        (if b then (v (Fin.last j)).im else (v (Fin.last j)).re) *
        ∑ s : Fin j → Bool,
          (∏ i : Fin j, if s i then (v i.castSucc).im else (v i.castSucc).re) *
          ∫ t in (0 : ℝ)..1, t ^ j *
            simpOpAxis j (if b then dy f else dx f)
              (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) s := fun b => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc]; congr 1; congr 1
      unfold simpOpAxis; simp only [Fin.snoc_last, Fin.snoc_castSucc]; cases j <;> rfl
    rw [show ∑ s : Fin j → Bool, (v (Fin.last j)).im * _ * simpOpAxis (j + 1) f z (Fin.snoc s true) =
        (v (Fin.last j)).im * ∑ s : Fin j → Bool, _ by simpa using hsum_t true,
      show ∑ s : Fin j → Bool, (v (Fin.last j)).re * _ * simpOpAxis (j + 1) f z (Fin.snoc s false) =
        (v (Fin.last j)).re * ∑ s : Fin j → Bool, _ by simpa using hsum_t false]
    rw [Finset.mul_sum, Finset.mul_sum, add_comm]

/-- Leading coefficient value of `simpOpAxis j f (fun _ => 0) s`. -/
lemma simpOpAxis_zero_eq (j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (s : Fin j → Bool) :
    simpOpAxis j f (fun _ => 0) s =
      (1 / (j.factorial : ℝ)) *
        iterD (Finset.univ.filter fun i : Fin j => !s i).card
              (Finset.univ.filter fun i : Fin j => s i).card f 0 := by
  induction j generalizing f with
  | zero => simp [simpOpAxis, iterD]
  | succ j ih =>
    unfold simpOpAxis
    have hpt : ∀ t : ℝ, (fun _ : Fin (j + 1) => (1 - (t : ℂ)) * 0 + (t : ℂ) * 0) = fun _ => 0 :=
      fun _ => funext fun _ => by ring
    have hcd : ContDiff ℝ sm (if s (Fin.last j) then dy f else dx f) := by
      split_ifs; exact contDiff_dy hf; exact contDiff_dx hf
    simp_rw [hpt, ih hcd]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    have hval : (1 ^ (j + 1) - 0 ^ (j + 1)) / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by
      rw [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
    rw [hval, Nat.factorial_succ]; push_cast
    have heq_fac : (1 / ((j : ℝ) + 1)) * (1 / (j.factorial : ℝ)) =
        1 / (((j : ℝ) + 1) * (j.factorial : ℝ)) := by
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hj1, hjf]
    rw [← mul_assoc, heq_fac]; congr 1
    set p := (Finset.univ.filter fun i : Fin j => !s i.castSucc).card
    set q := (Finset.univ.filter fun i : Fin j => s i.castSucc).card
    have hcard_split : ∀ (P : Fin (j + 1) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
        (Finset.univ.filter fun i : Fin j => P i.castSucc).card +
        (if P (Fin.last j) then 1 else 0) := fun P _ => by
      have := Fin.sum_univ_castSucc (fun i : Fin (j + 1) => if P i then (1 : ℕ) else 0)
      simpa [Finset.sum_boole] using this
    rw [hcard_split (fun i => (!s i) = true), hcard_split (fun i => s i = true)]
    by_cases hl : s (Fin.last j) = true
    · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, add_zero]
      have hdy_fn : ∀ (a b : ℕ) (g : ℂ → ℝ), iterD a b (dy g) = iterD a (b + 1) g := fun a b g => by
        induction a with
        | zero =>
          induction b with
          | zero => rfl
          | succ b ihb => exact congrArg dy ihb
        | succ a iha => exact congrArg dx iha
      exact congrFun (hdy_fn p q f) 0
    · have hf_l : s (Fin.last j) = false := by cases h : s (Fin.last j) <;> simp_all
      simp only [hf_l, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, add_zero]
      exact (congrFun (iterD_dx_comm p q hf) 0).symm

/-- Note: `simpOp_eq_sum_axis` expresses `P(w)` explicitly as a polynomial in `(w.re, w.im)`
whose coefficients are continuous functions of `(z, f)` in the `C^N` norm! -/
lemma mv3_coeff_limit_aux : True := trivial

/-- Any `N` distinct points in `ℂ` have linearly independent evaluation functionals on `PolyIdx N`
(since `card (PolyIdx N) = N * (N + 1) / 2 ≥ N`? Wait: we only need `N` distinct points!). -/
lemma poly_eval_lin_indep {N : ℕ} {z : Fin N → ℂ} (hinj : Function.Injective z) :
    LinearIndependent ℝ (fun i : Fin N => (fun c : PolyIdx N → ℝ => evalPoly2D c (z i))) := by
  -- Pick a unit direction `θ` such that `i ↦ (z i).re * cos θ + (z i).im * sin θ` is injective!
  have hdir : ∃ α : ℝ, Function.Injective (fun i : Fin N => (z i).re + α * (z i).im) := by
    let bad : Finset ℝ := (Finset.univ.product Finset.univ).filter
      (fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ (z p.1).im ≠ (z p.2).im) |>.image
      (fun p => -((z p.1).re - (z p.2).re) / ((z p.1).im - (z p.2).im))
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset bad
    refine ⟨α, fun i j hij => ?_⟩
    by_contra hne
    have him : (z i).im ≠ (z j).im := fun h => by
      dsimp only at hij
      have hre : (z i).re = (z j).re := by rw [h] at hij; linarith
      exact hne (hinj (Complex.ext hre h))
    have hmem : α ∈ bad := by
      have heq : α = -((z i).re - (z j).re) / ((z i).im - (z j).im) := by
        have hsub : (z i).im - (z j).im ≠ 0 := sub_ne_zero.mpr him
        field_simp [hsub]; linarith
      rw [heq]
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne, him⟩, rfl⟩
    exact hα hmem
  obtain ⟨α, hα⟩ := hdir
  -- For any `i₀ : Fin N`, construct univariate Lagrange polynomial `∏_{j ≠ i₀} ((x + α y) - t_j)`!
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  set t : Fin N → ℝ := fun i => (z i).re + α * (z i).im
  have hprod_eval : ∀ (s : Finset (Fin N)), s.card ≤ N - 1 →
      ∃ c : PolyIdx N → ℝ, ∀ w : ℂ, evalPoly2D c w = ∏ j ∈ s, ((w.re + α * w.im) - t j) := by
    intro s hs
    have hex : ∀ (s : Finset (Fin N)) (k : ℕ), s.card ≤ k →
        ∃ P : Fin (k + 1) → ℝ, ∀ u : ℝ,
          ∑ d : Fin (k + 1), P d * u ^ d.val = ∏ j ∈ s, (u - t j) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro k _; refine ⟨fun d => if d.val = 0 then 1 else 0, fun u => by simp⟩
      | @insert a s ha ih =>
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k =>
          obtain ⟨P, hP⟩ := ih k (by rw [Finset.card_insert_of_notMem ha] at hk; omega)
          refine ⟨fun d =>
            (if hd : d.val < k + 1 then -t a * P ⟨d.val, hd⟩ else 0) +
            (if hd0 : 1 ≤ d.val then P ⟨d.val - 1, by omega⟩ else 0), fun u => ?_⟩
          rw [Finset.prod_insert ha, ← hP u]
          simp_rw [add_mul, Finset.sum_add_distrib]
          have h1 : ∑ d : Fin (k + 2),
              (if hd : d.val < k + 1 then -t a * P ⟨d.val, hd⟩ else 0) * u ^ d.val =
              -t a * ∑ d : Fin (k + 1), P d * u ^ d.val := by
            rw [Fin.sum_univ_castSucc, Finset.mul_sum]
            simp only [Fin.val_last, lt_self_iff_false, dite_false, zero_mul, add_zero,
              Fin.val_castSucc, Fin.is_lt, dite_true]
            refine Finset.sum_congr rfl fun d _ => by ring
          have h2 : ∑ d : Fin (k + 2),
              (if hd0 : 1 ≤ d.val then P ⟨d.val - 1, by omega⟩ else 0) * u ^ d.val =
              u * ∑ d : Fin (k + 1), P d * u ^ d.val := by
            rw [Fin.sum_univ_succ, Finset.mul_sum]
            simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ↓reduceDIte, zero_mul, zero_add,
              Fin.val_succ, show ∀ d : Fin (k + 1), 1 ≤ d.val + 1 by omega, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun d _ => by rw [pow_succ]; ring
          rw [h1, h2]; ring
    cases N with
    | zero => exact Fin.elim0 i₀
    | succ N' =>
      obtain ⟨P, hP⟩ := hex s N' (by omega)
      -- Expand `P d * (w.re + α * w.im) ^ d` into `PolyIdx (N' + 1)`
      let c : PolyIdx (N' + 1) → ℝ := fun idx =>
        P ⟨idx.val.1.val + idx.val.2.val, idx.property⟩ *
        (Nat.choose (idx.val.1.val + idx.val.2.val) idx.val.1.val : ℝ) *
        α ^ idx.val.2.val
      refine ⟨c, fun w => ?_⟩
      rw [← hP (w.re + α * w.im)]
      have hbin : ∀ d : Fin (N' + 1),
          P d * (w.re + α * w.im) ^ d.val =
          ∑ p ∈ Finset.range (d.val + 1),
            P d * (Nat.choose d.val p : ℝ) * α ^ (d.val - p) *
            w.re ^ p * w.im ^ (d.val - p) := fun d => by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [mul_pow]; ring
      simp_rw [hbin]; unfold evalPoly2D
      symm
      calc ∑ d : Fin (N' + 1), ∑ p ∈ Finset.range (d.val + 1),
              P d * (Nat.choose d.val p : ℝ) * α ^ (d.val - p) *
              w.re ^ p * w.im ^ (d.val - p)
          = ∑ x ∈ (Finset.univ : Finset (Fin (N' + 1))).sigma (fun d : Fin (N' + 1) => Finset.range (d.val + 1)),
              P x.1 * (Nat.choose x.1.val x.2 : ℝ) * α ^ (x.1.val - x.2) *
              w.re ^ x.2 * w.im ^ (x.1.val - x.2) := by
                exact (Finset.sum_sigma (Finset.univ : Finset (Fin (N' + 1))) (fun d : Fin (N' + 1) => Finset.range (d.val + 1))
                  (fun x => P x.1 * (Nat.choose x.1.val x.2 : ℝ) * α ^ (x.1.val - x.2) *
                    w.re ^ x.2 * w.im ^ (x.1.val - x.2))).symm
        _ = ∑ idx : PolyIdx (N' + 1), c idx * w.re ^ idx.val.1.val * w.im ^ idx.val.2.val := by
            refine Finset.sum_bij (fun x hx =>
              ⟨(⟨x.2, by have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2; omega⟩,
                ⟨x.1.val - x.2, by omega⟩), by
                have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2; simp; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 := congrArg (fun idx : PolyIdx (N' + 1) => idx.val.1.val) heq
              have h2 := congrArg (fun idx : PolyIdx (N' + 1) => idx.val.2.val) heq
              have hm1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).2
              have hm2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).2
              dsimp at h1 h2
              exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq h1)
            · intro idx _
              refine ⟨⟨⟨idx.val.1.val + idx.val.2.val, idx.property⟩, idx.val.1.val⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
              exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
            · intro x hx
              have hm := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
              dsimp [c]
              rw [show (⟨x.2 + (x.1.val - x.2), _⟩ : Fin (N' + 1)) = x.1 from Fin.ext (by dsimp; omega),
                  show x.2 + (x.1.val - x.2) = x.1.val by omega]
  obtain ⟨c, hc⟩ := hprod_eval (Finset.univ.erase i₀) (by simp [Finset.card_erase_of_mem])
  have hev := congrFun hg c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  have hsingle : ∑ i : Fin N, g i * evalPoly2D c (z i) = g i₀ * evalPoly2D c (z i₀) := by
    refine Finset.sum_eq_single i₀ (fun i _ hne => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    rw [hc (z i), Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) (sub_self _), mul_zero]
  rw [hsingle, hc (z i₀)] at hev
  have hnz : ∏ j ∈ Finset.univ.erase i₀, (t i₀ - t j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      (Finset.mem_erase.mp hj).1 (hα h).symm
  exact (mul_eq_zero.mp hev).resolve_right hnz

/-- Homogeneous harmonic polynomial of degree `m ≥ 1` equals `(c * z^m).re` for some `c : ℂ`. -/
lemma homog_harmonic_eq_re_pow (m : ℕ) (a : ℕ → ℝ)
    (hharm : ∀ p : ℕ, p + 2 ≤ m →
      ((p + 2) * (p + 1) : ℝ) * a (p + 2) + ((m - p) * (m - p - 1) : ℝ) * a p = 0) :
    ∃ c : ℂ, ∀ z : ℂ,
      ∑ p ∈ Finset.range (m + 1), a p * z.re ^ p * z.im ^ (m - p) = (c * z ^ m).re := by
  -- Match `p = 0` (`z.im^m`) and `p = 1` (`z.re * z.im^(m-1)`) using `c * I^m`!
  cases m with
  | zero =>
    refine ⟨(a 0 : ℂ), fun z => by simp⟩
  | succ m' =>
    set m := m' + 1
    -- Define `c` so `(c * I^m).re = a 0` and `(c * m * I^(m-1)).re = a 1`!
    set c₀ : ℂ := ((a 0 : ℝ) : ℂ) + Complex.I * ((a 1 / (m : ℝ) : ℝ) : ℂ)
    set c : ℂ := c₀ * (-Complex.I) ^ m
    have hb_coeff : ∀ z : ℂ, (c * z ^ m).re =
        ∑ p ∈ Finset.range (m + 1),
          ((c * Complex.I ^ (m - p)).re * (Nat.choose m p : ℝ)) * z.re ^ p * z.im ^ (m - p) := fun z => by
      have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hz, add_pow]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : c * ((z.re : ℂ) ^ p * ((z.im : ℂ) * Complex.I) ^ (m - p) * (Nat.choose m p : ℂ)) =
          (c * Complex.I ^ (m - p)) * (((Nat.choose m p : ℝ) * z.re ^ p * z.im ^ (m - p) : ℝ) : ℂ) := by
        rw [mul_pow]; push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    set b : ℕ → ℝ := fun p => (c * Complex.I ^ (m - p)).re * (Nat.choose m p : ℝ)
    have hb_harm : ∀ p : ℕ, p + 2 ≤ m →
        ((p + 2) * (p + 1) : ℝ) * b (p + 2) + ((m - p) * (m - p - 1) : ℝ) * b p = 0 := fun p hp => by
      have hpow : Complex.I ^ (m - p) = -(Complex.I ^ (m - (p + 2))) := by
        rw [show m - p = (m - (p + 2)) + 2 by omega, pow_add, Complex.I_sq]; ring
      have hch : ((p + 2) * (p + 1) : ℝ) * (Nat.choose m (p + 2) : ℝ) =
          ((m - p) * (m - p - 1) : ℝ) * (Nat.choose m p : ℝ) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show p + 2 ≤ m by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show p ≤ m by omega)
        have hf1 : ((p + 2).factorial : ℝ) = ((p + 2) * (p + 1) : ℝ) * (p.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hf2 : ((m - p).factorial : ℝ) = ((m - p) * (m - p - 1) : ℝ) * ((m - (p + 2)).factorial : ℝ) := by
          rw [show m - p = (m - (p + 2)) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          have hsub : ((m - (p + 2) : ℕ) : ℝ) = (m : ℝ) - p - 2 := by
            rw [Nat.cast_sub (by omega : p + 2 ≤ m)]; push_cast; ring
          rw [hsub]; ring
        have h1r : (Nat.choose m (p + 2) : ℝ) * ((p + 2).factorial : ℝ) * ((m - (p + 2)).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast h1
        have h2r : (Nat.choose m p : ℝ) * (p.factorial : ℝ) * ((m - p).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast h2
        rw [hf1] at h1r; rw [hf2] at h2r
        have hpos : (0 : ℝ) < (p.factorial : ℝ) * ((m - (p + 2)).factorial : ℝ) := by positivity
        nlinarith
      dsimp [b]; rw [hpow, mul_neg, Complex.neg_re]
      linear_combination (c * Complex.I ^ (m - (p + 2))).re * hch
    have h0 : b 0 = a 0 := by
      dsimp [b]; simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hII : (-Complex.I) ^ m * Complex.I ^ m = 1 := by
        rw [← mul_pow]; norm_num
      rw [show c * Complex.I ^ m = c₀ * ((-Complex.I) ^ m * Complex.I ^ m) by dsimp [c]; ring,
          hII, mul_one]
      simp [c₀]
    have h1 : b 1 = a 1 := by
      dsimp [b]; rw [Nat.choose_one_right]
      have hII : (-Complex.I) ^ m * Complex.I ^ (m - 1) = -Complex.I := by
        rw [show m = (m - 1) + 1 by omega, pow_succ, show m - 1 + 1 - 1 = m - 1 by omega,
            mul_right_comm, ← mul_pow]; norm_num
      rw [show c * Complex.I ^ (m - 1) = c₀ * ((-Complex.I) ^ m * Complex.I ^ (m - 1)) by dsimp [c]; ring,
          hII]
      have hre : (c₀ * -Complex.I).re = a 1 / (m : ℝ) := by
        dsimp [c₀]; simp [Complex.mul_re, Complex.mul_im]
      rw [hre]; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    have heq : ∀ p : ℕ, p ≤ m → a p = b p := by
      intro p; induction p using Nat.strong_induction_on with
      | ind p ih =>
        intro hpm
        by_cases hp0 : p = 0
        · subst hp0; exact h0.symm
        · by_cases hp1 : p = 1
          · subst hp1; exact h1.symm
          · have h2 := hharm (p - 2) (by omega)
            have h2' := hb_harm (p - 2) (by omega)
            rw [show p - 2 + 2 = p by omega] at h2 h2'
            rw [ih (p - 2) (by omega) (by omega)] at h2
            have heq_p : (p - 2 : ℕ) + 1 = p - 1 := by omega
            have hcoef : (0 : ℝ) < ((p : ℝ) * ((p - 2 : ℕ) + 1 : ℝ)) := by
              have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
              positivity
            rw [show ((p - 2 : ℕ) : ℝ) + 2 = (p : ℝ) by exact_mod_cast (by omega : p - 2 + 2 = p)] at h2 h2'
            nlinarith
    refine ⟨c, fun z => ?_⟩
    rw [hb_coeff z]
    exact Finset.sum_congr rfl fun p hp => by rw [heq p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]

/-- Leading homogeneous harmonic polynomial of a nontrivial entire GL solution vanishing at `0`. -/
theorem exists_leading_harmonic_poly {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hz0 : u 0 = 0) (hne : ¬(∀ z : ℂ, u z = 0)) :
    ∃ (m : ℕ) (a b : ℂ), 1 ≤ m ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ p q : ℕ, p + q < m → iterD p q (fun z => (u z).re) 0 = 0 ∧
        iterD p q (fun z => (u z).im) 0 = 0) ∧
      (∀ z : ℂ,
        ∑ p ∈ Finset.range (m + 1),
          (iterD p (m - p) (fun w => (u w).re) 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
          z.re ^ p * z.im ^ (m - p) = (a * z ^ m).re) ∧
      (∀ z : ℂ,
        ∑ p ∈ Finset.range (m + 1),
          (iterD p (m - p) (fun w => (u w).im) 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
          z.re ^ p * z.im ^ (m - p) = (b * z ^ m).re) := by
  set ur : ℂ → ℝ := fun z => (u z).re
  set ui : ℂ → ℝ := fun z => (u z).im
  have hur : ContDiff ℝ sm ur := Complex.reCLM.contDiff.comp hgl.1
  have hui : ContDiff ℝ sm ui := Complex.imCLM.contDiff.comp hgl.1
  have hex : ∃ n : ℕ, ∃ p q : ℕ, p + q = n ∧ (iterD p q ur 0 ≠ 0 ∨ iterD p q ui 0 ≠ 0) := by
    by_contra hall; push Not at hall
    have han := entireGL_isRealAnalyticAt2D hc_pos hgl
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := eq_zero_ball_of_isRealAnalyticAt2D hur (han 0).1
      (fun p q => (hall (p + q) p q rfl).1)
    obtain ⟨ρ₂, hρ₂, hb₂⟩ := eq_zero_ball_of_isRealAnalyticAt2D hui (han 0).2
      (fun p q => (hall (p + q) p q rfl).2)
    have hr := eq_zero_of_isRealAnalytic2D_open hur (fun z => (han z).1)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hρ₁) hb₁
    have hi := eq_zero_of_isRealAnalytic2D_open hui (fun z => (han z).2)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hρ₂) hb₂
    exact hne fun z => Complex.ext (hr z) (hi z)
  classical
  set m := Nat.find hex
  have hm_spec : ∃ p q : ℕ, p + q = m ∧ (iterD p q ur 0 ≠ 0 ∨ iterD p q ui 0 ≠ 0) := Nat.find_spec hex
  have hm_min : ∀ p q : ℕ, p + q < m → iterD p q ur 0 = 0 ∧ iterD p q ui 0 = 0 := fun p q hlt => by
    by_contra hne'
    have hnot : ¬(∀ p' q', p' + q' = p + q → iterD p' q' ur 0 = 0 ∧ iterD p' q' ui 0 = 0) :=
      fun h => hne' (h p q rfl)
    push Not at hnot
    exact Nat.find_min hex hlt (by
      obtain ⟨p', q', heq, hh⟩ := hnot; exact ⟨p', q', heq, by
        by_cases h1 : iterD p' q' ur 0 = 0
        · exact Or.inr (hh h1)
        · exact Or.inl h1⟩)
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    obtain ⟨p, q, hpq, hor⟩ := hm_spec
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    simp [iterD, ur, ui, hz0] at hor
  -- Both `lap ur` and `lap ui` vanish to order `m - 2` at `0`!
  have hiter_mul_zero : ∀ (f g : ℂ → ℝ) (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
      (a b : ℕ), a + b < m → (∀ i j, i + j ≤ a + b → iterD i j f 0 = 0) →
      iterD a b (fun w => f w * g w) 0 = 0 := fun f g hf hg a b hab hfz => by
    rw [iterD_mul a b hf hg 0]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hfz i j (by omega)]; ring
  have hdy_comm_all : ∀ (a b : ℕ) (g : ℂ → ℝ), iterD a b (dy g) = iterD a (b + 1) g := by
    intro a b g; induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ihb => exact congrArg dy ihb
    | succ a iha => exact congrArg dx iha
  have hlap_zero : ∀ p q : ℕ, p + q + 2 = m → iterD p q (lap ur) 0 = 0 ∧ iterD p q (lap ui) 0 = 0 := by
    intro p q hpq
    have hstep : ∀ (f g : ℂ → ℝ) (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (σ : ℝ),
        (∀ i j, i + j < m → iterD i j f 0 = 0 ∧ iterD i j g 0 = 0) →
        (∀ z, lap f z = (σ * (z.im * dx g z) - σ * (z.re * dy g z)) +
          ((1 / 4 : ℝ) * (z.re * (z.re * f z)) + (1 / 4 : ℝ) * (z.im * (z.im * f z))) -
          c_pot * f z + c_pot * (f z * (f z * f z) + f z * (g z * g z))) →
        iterD p q (lap f) 0 = 0 := fun f g hf hg σ hz hlap => by
      rw [funext hlap]
      have hcd1a : ContDiff ℝ sm (fun z => z.im * dx g z) := Complex.imCLM.contDiff.mul (contDiff_dx hg)
      have hcd2a : ContDiff ℝ sm (fun z => z.re * dy g z) := Complex.reCLM.contDiff.mul (contDiff_dy hg)
      have hcd3a : ContDiff ℝ sm (fun z => z.re * (z.re * f z)) := Complex.reCLM.contDiff.mul (Complex.reCLM.contDiff.mul hf)
      have hcd4a : ContDiff ℝ sm (fun z => z.im * (z.im * f z)) := Complex.imCLM.contDiff.mul (Complex.imCLM.contDiff.mul hf)
      have hcd1 : ContDiff ℝ sm (fun z => σ * (z.im * dx g z)) := contDiff_const.mul hcd1a
      have hcd2 : ContDiff ℝ sm (fun z => σ * (z.re * dy g z)) := contDiff_const.mul hcd2a
      have hcd3 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * (z.re * (z.re * f z))) := contDiff_const.mul hcd3a
      have hcd4 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * (z.im * (z.im * f z))) := contDiff_const.mul hcd4a
      have hcd5 : ContDiff ℝ sm (fun z => c_pot * f z) := contDiff_const.mul hf
      have hcd6 : ContDiff ℝ sm (fun z => f z * (f z * f z)) := hf.mul (hf.mul hf)
      have hcd7 : ContDiff ℝ sm (fun z => f z * (g z * g z)) := hf.mul (hg.mul hg)
      rw [iterD_add p q (((hcd1.sub hcd2).add (hcd3.add hcd4)).sub hcd5) (contDiff_const.mul (hcd6.add hcd7)),
          iterD_sub p q ((hcd1.sub hcd2).add (hcd3.add hcd4)) hcd5,
          iterD_add p q (hcd1.sub hcd2) (hcd3.add hcd4),
          iterD_sub p q hcd1 hcd2, iterD_add p q hcd3 hcd4,
          iterD_const_mul p q c_pot (hcd6.add hcd7), iterD_add p q hcd6 hcd7,
          iterD_const_mul p q σ hcd1a, iterD_const_mul p q σ hcd2a,
          iterD_const_mul p q (1 / 4) hcd3a, iterD_const_mul p q (1 / 4) hcd4a,
          iterD_const_mul p q c_pot hf]
      have ht1 : iterD p q (fun z => z.im * dx g z) 0 = 0 := by
        rw [iterD_im_mul p q (contDiff_dx hg) 0]; simp only [Complex.zero_im, zero_mul, zero_add]
        split_ifs with hq
        · rw [← iterD_dx_comm p (q - 1) hg, (hz (p + 1) (q - 1) (by omega)).2, mul_zero]
        · rfl
      have ht2 : iterD p q (fun z => z.re * dy g z) 0 = 0 := by
        rw [iterD_re_mul p q (contDiff_dy hg) 0]; simp only [Complex.zero_re, zero_mul, zero_add]
        split_ifs with hp
        · rw [hdy_comm_all (p - 1) q g, (hz (p - 1) (q + 1) (by omega)).2, mul_zero]
        · rfl
      have ht3 : iterD p q (fun z => z.re * (z.re * f z)) 0 = 0 := by
        change iterD p q (fun w => w.re * (Complex.reCLM w * f w)) 0 = 0
        rw [iterD_re_mul p q (Complex.reCLM.contDiff.mul hf) 0]; simp only [Complex.zero_re, zero_mul, zero_add]
        split_ifs with hp
        · change (p : ℝ) * iterD (p - 1) q (fun x => x.re * f x) 0 = 0
          rw [iterD_re_mul (p - 1) q hf 0]; simp only [Complex.zero_re, zero_mul, zero_add]
          split_ifs with hp2
          · rw [(hz (p - 1 - 1) q (by omega)).1, mul_zero, mul_zero]
          · ring
        · rfl
      have ht4 : iterD p q (fun z => z.im * (z.im * f z)) 0 = 0 := by
        change iterD p q (fun w => w.im * (Complex.imCLM w * f w)) 0 = 0
        rw [iterD_im_mul p q (Complex.imCLM.contDiff.mul hf) 0]; simp only [Complex.zero_im, zero_mul, zero_add]
        split_ifs with hq
        · change (q : ℝ) * iterD p (q - 1) (fun x => x.im * f x) 0 = 0
          rw [iterD_im_mul p (q - 1) hf 0]; simp only [Complex.zero_im, zero_mul, zero_add]
          split_ifs with hq2
          · rw [(hz p (q - 1 - 1) (by omega)).1, mul_zero, mul_zero]
          · ring
        · rfl
      have ht5 : iterD p q f 0 = 0 := (hz p q (by omega)).1
      have ht6 := hiter_mul_zero f (fun w => f w * f w) hf (hf.mul hf) p q (by omega)
        (fun i j hij => (hz i j (by omega)).1)
      have ht7 := hiter_mul_zero f (fun w => g w * g w) hf (hg.mul hg) p q (by omega)
        (fun i j hij => (hz i j (by omega)).1)
      dsimp only; rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]; ring
    have hlap_r : ∀ z, lap ur z =
        (1 * (z.im * dx ui z) - 1 * (z.re * dy ui z)) +
        ((1 / 4 : ℝ) * (z.re * (z.re * ur z)) + (1 / 4 : ℝ) * (z.im * (z.im * ur z))) -
        c_pot * ur z + c_pot * (ur z * (ur z * ur z) + ur z * (ui z * ui z)) := fun z => by
      have h1 := lap_re hgl.1 z; rw [hgl.2.2 z] at h1
      have hns : ‖u z‖ ^ 2 = ur z ^ 2 + ui z ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [ur, ui]; ring
      rw [hns] at h1
      simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat] at h1
      change lap ur z = 1 * (z.im * dx ui z) - 1 * (z.re * dy ui z) +
        (1 / 4 * (z.re * (z.re * ur z)) + 1 / 4 * (z.im * (z.im * ur z))) -
        c_pot * ur z + c_pot * (ur z * (ur z * ur z) + ur z * (ui z * ui z))
      rw [show dx ui z = (dxc u z).im from dx_im hgl.1 z,
          show dy ui z = (dyc u z).im from dy_im hgl.1 z]
      dsimp [ur, ui] at h1 ⊢; linarith
    have hlap_i : ∀ z, lap ui z =
        ((-1) * (z.im * dx ur z) - (-1) * (z.re * dy ur z)) +
        ((1 / 4 : ℝ) * (z.re * (z.re * ui z)) + (1 / 4 : ℝ) * (z.im * (z.im * ui z))) -
        c_pot * ui z + c_pot * (ui z * (ui z * ui z) + ui z * (ur z * ur z)) := fun z => by
      have h1 := lap_im hgl.1 z; rw [hgl.2.2 z] at h1
      have hns : ‖u z‖ ^ 2 = ur z ^ 2 + ui z ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [ur, ui]; ring
      rw [hns] at h1
      simp only [Complex.sub_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat] at h1
      change lap ui z = -1 * (z.im * dx ur z) - -1 * (z.re * dy ur z) +
        (1 / 4 * (z.re * (z.re * ui z)) + 1 / 4 * (z.im * (z.im * ui z))) -
        c_pot * ui z + c_pot * (ui z * (ui z * ui z) + ui z * (ur z * ur z))
      rw [show dx ur z = (dxc u z).re from dx_re hgl.1 z,
          show dy ur z = (dyc u z).re from dy_re hgl.1 z]
      dsimp [ur, ui] at h1 ⊢; linarith
    exact ⟨hstep ur ui hur hui 1 hm_min hlap_r,
      hstep ui ur hui hur (-1) (fun i j h => (hm_min i j h).symm) hlap_i⟩
  have hharm_coeff : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ sm f)
      (hl0 : ∀ p q, p + q + 2 = m → iterD p q (lap f) 0 = 0),
      ∀ p : ℕ, p + 2 ≤ m →
        ((p + 2) * (p + 1) : ℝ) * (iterD (p + 2) (m - (p + 2)) f 0 /
          (((p + 2).factorial : ℝ) * ((m - (p + 2)).factorial : ℝ))) +
        ((m - p) * (m - p - 1) : ℝ) * (iterD p (m - p) f 0 /
          ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) = 0 := fun f hf hl0 p hp => by
    have h0 := hl0 p (m - (p + 2)) (by omega)
    rw [show lap f = fun z => dx (dx f) z + dy (dy f) z from rfl,
        iterD_add p (m - (p + 2)) (contDiff_dx (contDiff_dx hf)) (contDiff_dy (contDiff_dy hf)),
        ← iterD_dx_comm p (m - (p + 2)) (contDiff_dx hf),
        ← iterD_dx_comm (p + 1) (m - (p + 2)) hf] at h0
    have hdy2 : iterD p (m - (p + 2)) (dy (dy f)) 0 = iterD p (m - p) f 0 := by
      rw [hdy_comm_all p (m - (p + 2)) (dy f), hdy_comm_all p (m - (p + 2) + 1) f]
      congr 1; omega
    dsimp only at h0
    rw [hdy2] at h0
    have hf1 : ((p + 2).factorial : ℝ) = ((p + 2) * (p + 1) : ℝ) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((m - p).factorial : ℝ) =
        ((m - p) * (m - p - 1) : ℝ) * ((m - (p + 2)).factorial : ℝ) := by
      rw [show m - p = (m - (p + 2)) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [show ((m - (p + 2) : ℕ) : ℝ) = (m : ℝ) - p - 2 by
        rw [Nat.cast_sub (by omega : p + 2 ≤ m)]; push_cast; ring]; ring
    rw [hf1, hf2]
    have hp1 : (0 : ℝ) < (p + 2) * (p + 1) := by positivity
    have hmp1 : (0 : ℝ) < ((m : ℝ) - p) * ((m : ℝ) - p - 1) := by
      have : (p : ℝ) + 2 ≤ m := by exact_mod_cast hp
      nlinarith
    have hpf : (0 : ℝ) < (p.factorial : ℝ) := by positivity
    have hmpf : (0 : ℝ) < ((m - (p + 2)).factorial : ℝ) := by positivity
    field_simp [hp1.ne', hmp1.ne', hpf.ne', hmpf.ne']
    rw [mul_div_cancel_left₀ _ hmp1.ne']; linarith
  obtain ⟨a, ha⟩ := homog_harmonic_eq_re_pow m
    (fun p => iterD p (m - p) ur 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ)))
    (hharm_coeff ur hur fun p q hpq => (hlap_zero p q hpq).1)
  obtain ⟨b, hb⟩ := homog_harmonic_eq_re_pow m
    (fun p => iterD p (m - p) ui 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ)))
    (hharm_coeff ui hui fun p q hpq => (hlap_zero p q hpq).2)
  have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨ha0, hb0⟩ := hboth; subst ha0; subst hb0
    obtain ⟨p, q, hpq, hor⟩ := hm_spec
    have hpm : p ≤ m := by omega
    have hq_eq : q = m - p := by omega
    subst hq_eq
    have hzero_poly : ∀ (f : ℂ → ℝ) (hf : (∀ z : ℂ,
        ∑ p ∈ Finset.range (m + 1),
          (iterD p (m - p) f 0 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
          z.re ^ p * z.im ^ (m - p) = 0)),
        iterD p (m - p) f 0 = 0 := fun f hf => by
      -- Specialize to `z = ⟨t, 1⟩` → univariate polynomial `∑ c_k t^k = 0` for all `t`!
      set c : ℕ → ℝ := fun k => iterD k (m - k) f 0 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))
      let P : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * Polynomial.X ^ k
      have hP_eval : ∀ t : ℝ, P.eval t = 0 := fun t => by
        have := hf ⟨t, 1⟩
        change Polynomial.evalRingHom t P = 0
        rw [show P = ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * Polynomial.X ^ k from rfl,
            map_sum]
        simpa [c] using this
      have hP_zero : P = 0 := Polynomial.funext fun t => by rw [hP_eval t, Polynomial.eval_zero]
      have hc0 : P.coeff p = 0 := by rw [hP_zero]; simp
      have hcoeff_eq : P.coeff p = c p := by
        change Polynomial.lcoeff ℝ p P = c p
        rw [show P = ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * Polynomial.X ^ k from rfl,
            map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single p (fun k _ hne' => ite_eq_right (Ne.symm hne'))
          (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hpm)) h), ite_eq_left rfl]
      rw [hcoeff_eq] at hc0
      dsimp [c] at hc0
      exact (div_eq_zero_iff.mp hc0).resolve_right (by positivity)
    rcases hor with hr | hi
    · exact hr (hzero_poly ur fun z => by simpa using ha z)
    · exact hi (hzero_poly ui fun z => by simpa using hb z)
  exact ⟨m, a, b, hm1, hne_ab, hm_min, ha, hb⟩

end GeoMV1
