import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchChoice
import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourFinish
import Conjectures.EdgePublic.FerroTrueOrbitDensity.MixedFinish

noncomputable section
namespace FTOD.Patch
open Filter Finset Axis Pack MeasureTheory
open scoped Topology Classical

def Realizable (β : ℝ) : Prop :=
  ∀ (r : ℕ) {ε : ℝ} (c : Choice r (β/2) ε), scaleCost (V r : ℝ) * ε ≤ 1 →
    ∀ n : ℕ, r+3 ∣ (r+n)+3 →
    ∃ a : Lee.Ensemble (X (r+n)), ∀ x y, Lee.Tested x y →
      |Real.log (a.replicas c.test x y / (part (r+n) β 0)^2) / (c.test*(V (r+n):ℝ)) -
        (cellRate (boxSites r (r+n)) (grid r (r+n)) β c.test x +
         cellRate (boxSites r (r+n)) (grid r (r+n)) β c.test y)| ≤ scaleCost (V r : ℝ)*ε

variable {β m : ℝ} {P : ℝ → ℝ}

def residualPress (β : ℝ) (P : ℝ → ℝ) (u x : ℝ) (l : ℕ) :=
  ((press β (u*x) l - press β 0 l) - (P (u*x) - P 0)) / u

theorem select_volume (hp : PressureLimit β P) (r : ℕ) (m : ℝ)
    {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∃ n : ℕ, r+3 ∣ (r+n)+3 ∧ (r:ℝ) ≤ u*(V (r+n):ℝ) ∧
    ∀ x, Probe x → |residualPress β P u x (r+n)| ≤ ε ∧
      |residualPress β P u (x-2*m) (r+n)| ≤ ε := by
  have hx (x : ℝ) : ∀ᶠ l in atTop, |residualPress β P u x l| ≤ ε := by
    have h : Tendsto (residualPress β P u x) atTop (𝓝 0) := by
      unfold residualPress
      simpa using (((hp (u*x)).sub (hp 0)).sub_const (P (u*x)-P 0)).div_const u
    exact (Metric.tendsto_nhds.mp h ε he).mono fun l hl => by
      rw [Real.dist_eq,sub_zero] at hl; exact hl.le
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((hx 2).and ((hx (2-2*m)).and ((hx 3).and ((hx (3-2*m)).and ((hx 4).and (hx (4-2*m)))))))
  obtain ⟨j,hj⟩ := exists_nat_gt ((r:ℝ)/u)
  let n := (r+3)*(k+j)
  have h : k+j ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hv : j ≤ V (r+n) := le_trans (by omega : j ≤ r+n+3) (Nat.le_self_pow (by decide) _)
  refine ⟨n,⟨k+j+1,by unfold n;ring⟩,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hu).mp (hj.le.trans (by exact_mod_cast hv))
  obtain ⟨h2,h2',h3,h3',h4,h4'⟩ := hk (r+n) (by omega)
  rintro x (rfl|rfl|rfl)
  · exact ⟨h2,h2'⟩
  · exact ⟨h3,h3'⟩
  · exact ⟨h4,h4'⟩

def tol (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol;positivity

theorem tol_zero : Tendsto tol atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold tol
  simpa only [one_div,Pi.inv_def] using h.inv_tendsto_atTop


theorem floor_from_choice (hc : PlainComparison) (hx : Realizable β) (hb : 0 < β)
    (hm : Mag β m) : ∃ s : Scale, s.SquareFloor β m := by
  obtain ⟨P,hp,hs⟩ := hm
  let C (r : ℕ) := scaleCost (V r : ℝ)
  let ε (r : ℕ) := tol r / C r
  have hC (r : ℕ) : 1 ≤ C r := scaleCost_one _
  have he (r : ℕ) : 0 < ε r := div_pos (tol_pos _) (zero_lt_one.trans_le (hC _))
  have hCe (r : ℕ) : C r * ε r = tol r := mul_div_cancel₀ _ (zero_lt_one.trans_le (hC r)).ne'
  have hc' (r : ℕ) : C r * ε r ≤ 1 := by
    rw [hCe,tol,div_le_iff₀ (by positivity)]
    simp
  let c (r : ℕ) : Choice r (β/2) (ε r) := Classical.choice (choose r (by positivity) (he r))
  let u (r : ℕ) := (c r).test
  have hu (r : ℕ) : 0 < u r := (c r).test_pos
  have hu0 : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero (fun r => (hu r).le) _ tol_zero
    exact fun r => (c r).test_le.trans (div_le_self (tol_pos r).le (hC r))
  choose n hn hv hq using fun r => select_volume hp r m (hu r) (tol_pos r)
  let s : Scale := ⟨id,fun r => r+n r,fun r => Nat.le_add_right r _,tendsto_id⟩
  let grids (r : ℕ) := grid r (r+n r)
  have hg (r : ℕ) : Tiling (s.block r) (grids r) := grid_tiling (hn r)
  have hP : Pressures s β m P u := by
    refine ⟨hs,(mag_range hb ⟨P,hp,hs⟩).2,?_,?_⟩
    · intro x h
      exact squeeze_zero_norm (fun r => (hq r x h).1) tol_zero
    · intro x h
      exact squeeze_zero_norm (fun r => (hq r x h).2) tol_zero
  choose a ha using fun r => hx r (c r) (hc' r) (n r) (hn r)
  let T (r : ℕ) := u r * (V (r+n r):ℝ)
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have hi : Lee.ReplicaInput s a u T tol (fun r => part (r+n r) β 0)
      (tiledRate s β u grids) := by
    refine ⟨hu,fun _ => rfl,fun _ => part_zero _ hb,hu0,hT,tol_zero,?_⟩
    intro r x y h
    exact (ha r x y h).trans_eq (hCe r)
  exact ⟨s,floor_of_plain hc hb hg hp hP hi⟩

theorem density_of_choice {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hc : PlainComparison) (hx : Realizable β)
    (hb : 0 < β) (hg : Mag β m) (hmeas : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hcyl : Cyl μ π β) : Density μ π m := by
  obtain ⟨s,hs⟩ := floor_from_choice hc hx hb hg
  exact s.density_of_floor μ π hb hg hmeas hcyl hs



section
open scoped Matrix.Norms.L2Operator

variable {r n : ℕ} {ε : ℝ}

def Layout (β : ℝ) {r : ℕ} {ε : ℝ} (c : Choice r (β/2) ε)
    (n : ℕ) (D G : Finset (X (r+n))) : Prop :=
  letI := c.m.index
  ∃ (W : G → c.m.ι → M (r+n)) (U : Finset ↥G → (G → c.m.ι) → M (r+n)),
    (∀ (x : G) a, Supported (slide D x) (W x a)) ∧
    (∀ x a, ‖W x a‖ ≤ 1) ∧
    (∀ x a, ‖W x a - project r n x (c.m.u a)‖ ≤ c.m.δ*ε) ∧
    (tiled c.m D G W U).Planned ∧ (tiled c.m D G W U).physical β

def Install (β : ℝ) : Prop :=
  ∀ {r : ℕ} {ε : ℝ} (c : Choice r (β/2) ε) (n : ℕ)
    (D G : Finset (X (r+n))) (w : c.m.ι → Plan (r+n)),
    boxSites r (r+n) ⊆ D →
    (∀ i, Legal (β/2) D (w i) ∧ duration (w i) = c.T ∧
      run (ham (β/2) univ) (w i) * NormedSpace.exp ((-c.T) • ham (β/2) univ)
        = 1 + c.m.increment n i) →
    Layout β c n (halo D c.N) G

theorem realize_of_install (hb : 0 < β) (hi : Install β) : Realizable β := by
  intro r ε c he n hdiv
  let _ := c.m.index
  let B := boxSites r (r+n)
  let G := grid r (r+n)
  obtain ⟨S,hB,hp,w,hw⟩ := c.setup n
  let D := halo S c.N
  have hD : B ⊆ D := hB.trans (halo_mono S (Nat.zero_le _))
  have hN : B.card = V r := boxSites_card (Nat.le_add_right r n)
  have ht : scaleCost B.card * ε ≤ 1 := by rwa [hN]
  obtain ⟨W,U,hW,hs,hc,hplan,hheat⟩ := hi c n S G w hB hw
  let b := tiled c.m D G W U
  have hvalid := tiled_valid c.m D G W U ht (grid_tiling hdiv) hD hW hs hc hplan
  have hr := tiled_rates c.m D G W U ht
  refine ⟨b.ensemble univ c.pos.le (c.cap.trans (by norm_num)) hheat,fun x y _ => ?_⟩
  exact (b.tile_output (B := B) (D := D) hvalid hr rfl (fun _ => rfl) hb hheat
    c.pos c.cap hp x y).trans_eq (by rw [show (boxSites r (r+n)).card = V r from hN])

end
end FTOD.Patch
