import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Target

/-!
Repeated applications of the mean value theorem compare differences on a shrinking mesh with
the ordinary derivative. We allow the parameters of the function to vary with the mesh.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

lemma sample_deriv (f : ℝ → ℝ) (k j : ℕ) (h x : ℝ)
    (hf : ∀ i : ℕ, j ≤ i → i ≤ j+k → DifferentiableAt ℝ f (x + i*h)) :
    HasDerivAt (fun y => del^[k] (fun i : ℕ => f (y + i*h)) j)
      (del^[k] (fun i : ℕ => deriv f (x+i*h)) j) x := by
  induction k generalizing j with
  | zero =>
    simpa [Function.comp_def] using (hf j le_rfl (by omega)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (j*h))
  | succ k ih =>
    simp only [del_comm]
    exact (ih (j+1) (fun i hi hj => hf i (by omega) (by omega))).sub
      (ih j (fun i hi hj => hf i hi (by omega)))

lemma sample_mvt (f : ℝ → ℝ) (k : ℕ) {h x : ℝ} (hh : 0 < h)
    (hf : ∀ u ∈ Set.Icc x (x+(k+1:ℕ)*h), DifferentiableAt ℝ f u) :
    ∃ y ∈ Set.Ioo x (x+h), del^[k+1] (fun i : ℕ => f (x + i*h)) 0 =
      del^[k] (fun i : ℕ => deriv f (y+i*h)) 0 * h := by
  let F (y : ℝ) := del^[k] (fun i : ℕ => f (y + i*h)) 0
  let G (y : ℝ) := del^[k] (fun i : ℕ => deriv f (y + i*h)) 0
  have hd (y) (hy : y ∈ Set.Icc x (x+h)) : HasDerivAt F (G y) y := by
    apply sample_deriv
    intro i _ hi
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
    apply hf
    simp only [Set.mem_Icc] at *
    push_cast
    constructor
    · exact hy.1.trans (le_add_of_nonneg_right (by positivity))
    · nlinarith [hy.2]
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F G (show x < x+h by linarith)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Set.Ioo_subset_Icc_self hu))
  rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
  refine ⟨y,hy,?_⟩
  change _ = G y * h
  rw [he,del_comm]
  have hs (n : ℕ) : del^[n] (fun i : ℕ => f (x+h+i*h)) = fun i : ℕ =>
      del^[n] (fun i : ℕ => f (x+i*h)) (i+1) := by
    induction n with
    | zero => funext i; simp; ring_nf
    | succ n ih => rw [del_comm,del_comm,ih]; rfl
  unfold F
  rw [hs]; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cd_partial {F : E → ℝ → ℝ} {p : E} {x : ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ ⊤ (fun q : E × ℝ => deriv (F q.1) q.2) (p,x) := by
  let G (q : E × ℝ) := F q.1
  have h1 : ContDiffAt ℝ ⊤ (Function.uncurry G) ((p,x), (p,x).2) :=
    hf.comp (f:=fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) ((p,x),x) (by fun_prop)
  exact (h1.fderiv contDiffAt_snd le_top).clm_apply (contDiffAt_const (c:=(1:ℝ)))

lemma sample_full (F : E → ℝ → ℝ) (k : ℕ) (p : E) {h x : ℝ} (hh : 0 < h)
    (hf : ∀ u ∈ Set.Icc x (x+k*h), ContDiffAt ℝ ⊤ (Function.uncurry F) (p,u)) :
    ∃ y ∈ Set.Icc x (x+k*h), del^[k] (fun i : ℕ => F p (x + i*h)) 0 =
      iteratedDeriv k (F p) y * h^k := by
  induction k generalizing F x with
  | zero => exact ⟨x,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := sample_mvt (F p) k hh (x:=x) (by
      intro u hu
      have hh' := (hf u hu).comp (f:=fun y : ℝ => (p,y)) u (by fun_prop)
      exact hh'.differentiableAt (by simp))
    have hs : Set.Icc y (y+k*h) ⊆ Set.Icc x (x+(k+1:ℕ)*h) := by
      apply Set.Icc_subset_Icc hy.1.le
      push_cast; linarith [hy.2]
    obtain ⟨z,hz,hz'⟩ := ih (fun a => deriv (F a)) (x:=y) (fun u hu => cd_partial (hf u (hs hu)))
    exact ⟨z,hs hz,by rw [he,hz',iteratedDeriv_succ',pow_succ,mul_assoc]⟩

lemma cd_iter (F : E → ℝ → ℝ) (k : ℕ) {p : E} {x : ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ ⊤ (fun q : E × ℝ => iteratedDeriv k (F q.1) q.2) (p,x) := by
  induction k generalizing F with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ k ih => simp only [iteratedDeriv_succ']; exact ih (fun a => deriv (F a)) (cd_partial hf)

lemma sample_limit (F : E → ℝ → ℝ) (k j : ℕ) {p : E} {ps : ℕ → E} {h : ℕ → ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry F) (p,0))
    (hp : Tendsto ps atTop (𝓝 p)) (hl : Tendsto h atTop (𝓝 0)) (hh : ∀ᶠ n in atTop, 0 < h n) :
    Tendsto (fun n => del^[k] (fun i : ℕ => F (ps n) (i*h n)) j / (h n)^k)
      atTop (𝓝 (iteratedDeriv k (F p) 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hv := ((cd_iter F k hf).continuousAt.eventually (Metric.ball_mem_nhds _ he)).and
    (hf.eventually (by simp))
  obtain ⟨δ,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hv
  have hu : Tendsto (fun n => (j:ℝ)*h n + (k:ℝ)*h n) atTop (𝓝 0) := by
    simpa using (hl.const_mul (j:ℝ)).add (hl.const_mul (k:ℝ))
  filter_upwards [hh,hu.eventually (gt_mem_nhds hd),hp.eventually (Metric.ball_mem_nhds _ hd)]
    with n hn hn' hpn
  have hs (u : ℝ) (hu : u ∈ Set.Icc (j*h n) (j*h n+k*h n)) : dist (ps n,u) (p,0) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg (le_trans (by positivity) hu.1)]
    exact ⟨hpn,hu.2.trans_lt hn'⟩
  obtain ⟨z,hz,hz'⟩ := sample_full F k (ps n) hn (x:=j*h n) (fun u h => (hd' (hs u h)).2)
  have sh (m : ℕ) : del^[m] (fun i : ℕ => F (ps n) (j*h n + i*h n)) = fun i : ℕ =>
      del^[m] (fun i : ℕ => F (ps n) (i*h n)) (j+i) := by
    induction m with
    | zero => funext i; simp [add_mul]
    | succ m ih => rw [del_comm,del_comm,ih]; rfl
  rw [sh] at hz'
  simp only [Nat.add_zero] at hz'
  rw [hz',mul_div_cancel_right₀ _ (by positivity)]
  exact (hd' (hs z hz)).1

end
end SDR
