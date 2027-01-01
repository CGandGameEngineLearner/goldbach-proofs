import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Window

noncomputable section
namespace FTOD.EndWindow
open Filter Finset Axis Pack Patch
open scoped Topology Classical

variable {β m : ℝ}

def rate (β u : ℝ) (r l : ℕ) :=
  fixed l β u (quad (boxSites r l) (grid r l)) 0

theorem rate_upper (hb : 0 < β) (hm : Mag β m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, ∀ d : ℝ, 0 < d → ∃ u : ℝ, 0 < u ∧ u ≤ d ∧
      ∀ᶠ l in atTop, r+3 ∣ l+3 → rate β u r l ≤ -(m^2)+η := by
  obtain ⟨P,hp,hs⟩ := hm
  by_contra! h
  have hbad (j : ℕ) : ∃ r ≥ j, ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, 0 < u → u ≤ d →
      ∃ᶠ l in atTop, r+3 ∣ l+3 ∧ -(m^2)+η < rate β u r l := by
    exact (h.and_eventually (eventually_ge_atTop j)).exists.imp fun _ p => p.symm
  choose r hr d hd bad using hbad
  let C (j : ℕ) := scaleCost (V (r j) : ℝ)
  let e (j : ℕ) := min (d j) (tol j / C j)
  have hC (j : ℕ) : 1 ≤ C j := scaleCost_one _
  have he (j : ℕ) : 0 < e j :=
    lt_min (hd j) (div_pos (tol_pos _) (zero_lt_one.trans_le (hC _)))
  have hCe (j : ℕ) : C j * e j ≤ tol j := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (hC j))).mp (min_le_right _ _)
  have hc' (j : ℕ) : C j * e j ≤ 1 := by
    refine (hCe j).trans ?_
    rw [tol, div_le_iff₀ (by positivity)]
    simp
  let c (j : ℕ) : Choice (r j) (β/2) (e j) := Classical.choice (Patch.choose _ (by positivity) (he j))
  let u (j : ℕ) := (c j).test
  have hu (j : ℕ) : 0 < u j := (c j).test_pos
  have hu0 : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero (fun j => (hu j).le) _ tol_zero
    exact fun j => (c j).test_le.trans
      ((min_le_right _ _).trans (div_le_self (tol_pos j).le (hC j)))
  have hsel (j : ℕ) : ∃ n : ℕ, r j+3 ∣ r j+n+3 ∧ (j:ℝ) ≤ u j * (V (r j+n):ℝ) ∧
      (∀ x, Probe x → |residualPress β P (u j) x (r j+n)| ≤ tol j ∧
        |residualPress β P (u j) (x-2*m) (r j+n)| ≤ tol j) ∧
      -(m^2)+η < rate β (u j) (r j) (r j+n) := by
    have hvol : Tendsto (fun l => (V l:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun l => Nat.cast_le.mpr (le_trans (Nat.le_add_right l 3)
        (Nat.le_self_pow (by decide) _))) tendsto_natCast_atTop_atTop
    have htests : ∀ᶠ l in atTop, ∀ x, Probe x → |residualPress β P (u j) x l| ≤ tol j ∧
        |residualPress β P (u j) (x-2*m) l| ≤ tol j := by
      have hx (x : ℝ) : ∀ᶠ l in atTop, |residualPress β P (u j) x l| ≤ tol j := by
        have ht : Tendsto (residualPress β P (u j) x) atTop (𝓝 0) := by
          unfold residualPress
          simpa using (((hp (u j*x)).sub (hp 0)).sub_const (P (u j*x)-P 0)).div_const (u j)
        exact (Metric.tendsto_nhds.mp ht _ (tol_pos j)).mono fun l hl => by
          rw [Real.dist_eq,sub_zero] at hl
          exact hl.le
      filter_upwards [hx 2,hx (2-2*m),hx 3,hx (3-2*m),hx 4,hx (4-2*m)]
        with l h₂ h₂' h₃ h₃' h₄ h₄'
      rintro x (rfl|rfl|rfl)
      exacts [⟨h₂,h₂'⟩,⟨h₃,h₃'⟩,⟨h₄,h₄'⟩]
    obtain ⟨l,⟨hl,hw⟩,hj,ht,hr'⟩ :=
      ((bad j (u j) (hu j) ((c j).test_le.trans (min_le_left _ _))).and_eventually
        (((hvol.const_mul_atTop (hu j)).eventually (eventually_ge_atTop (j:ℝ))).and
          (htests.and (eventually_ge_atTop (r j))))).exists
    exact ⟨l-r j,by rw [Nat.add_sub_of_le hr'];exact ⟨hl,hj,ht,hw⟩⟩
  choose n hn hv hq hbad' using hsel
  let s : Scale := ⟨r,fun i => r i+n i,fun i => Nat.le_add_right (r i) _,tendsto_atTop_mono hr tendsto_id⟩
  let grids (i : ℕ) := grid (r i) (r i+n i)
  have hg (r : ℕ) : Tiling (s.block r) (grids r) := grid_tiling (hn r)
  have hP : Pressures s β m P u := by
    refine ⟨hs,(mag_range hb ⟨P,hp,hs⟩).2,?_,?_⟩
    · intro x h
      exact squeeze_zero_norm (fun r => (hq r x h).1) tol_zero
    · intro x h
      exact squeeze_zero_norm (fun r => (hq r x h).2) tol_zero
  choose a ha using fun r => realizable_positive hb _ (c r) (hc' r) (n r) (hn r)
  let T (i : ℕ) := u i * (V (r i+n i):ℝ)
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have hi : Lee.ReplicaInput s a u T tol (fun i => part (r i+n i) β 0)
      (tiledRate s β u grids) := by
    refine ⟨hu,fun _ => rfl,fun _ => part_zero _ hb,hu0,hT,tol_zero,?_⟩
    intro r x y h
    exact (ha r x y h).trans (hCe r)
  have hz := hi.zero_field (hP.fields hb hg hu hu0 (by
    intro x hx
    have hx' : 0 < x := by rcases hx with rfl|rfl|rfl <;> norm_num
    exact (plain_tests plainComparison hb ⟨P,hp,hs⟩ hx' hu hu0).aligned hg hb
      (mag_range hb ⟨P,hp,hs⟩).1 hP.bound hP.slope hu hu0 hx' (hP.track x hx)))
  obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds (lt_add_of_pos_right (-(m^2)) hη))).exists
  exact (hbad' j).not_ge hj.le

end FTOD.EndWindow
