import Mathlib

open MeasureTheory Filter Topology

namespace GeoFreeBdy

abbrev Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)

noncomputable def smTop : WithTop ℕ∞ := WithTop.some (⊤ : WithTop ℕ)

noncomputable def dx (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + (t : ℂ))) 0
noncomputable def dy (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0
noncomputable def B (U : Field) (z : ℂ) : ℝ := dx U.2.2 z - dy U.2.1 z
noncomputable def covX (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * U.1 z
noncomputable def covY (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * U.1 z

def okS (U : Field) : Prop :=
  ContDiff ℝ smTop U.1 ∧ ContDiff ℝ smTop U.2.1 ∧ ContDiff ℝ smTop U.2.2

def okA (U : Field) : Prop :=
  ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2

def SmoothDom (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧
  ∀ z ∈ frontier Ω, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ smTop f ∧
    f z = 0 ∧ (dx f z ≠ 0 ∨ dy f z ≠ 0) ∧ ∀ w ∈ Metric.ball z r, (w ∈ Ω ↔ f w < 0)

noncomputable def dens (k a s q H : ℂ → ℝ) (U : Field) (z : ℂ) : ℝ :=
  (k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) +
    (a z * B U z - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2) / 2

noncomputable def energy (Ω : Set ℂ) (k a s q H : ℂ → ℝ) (U : Field) : ℝ :=
  ∫ z in Ω, dens k a s q H U z

def CoeffsOk (Ω : Set ℂ) (k a s q H : ℂ → ℝ) : Prop :=
  ContDiff ℝ smTop k ∧ ContDiff ℝ smTop a ∧ ContDiff ℝ smTop s ∧
  ContDiff ℝ smTop q ∧ ContDiff ℝ smTop H ∧
  ∀ z ∈ closure Ω, 0 < k z ∧ 0 < a z ∧ 0 < s z ∧ 0 < q z

lemma smTop_le_top : (smTop : WithTop ℕ∞) ≤ ⊤ := le_top
lemma one_le_smTop : (1 : WithTop ℕ∞) ≤ smTop := by
  exact WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
lemma two_le_smTop : (2 : WithTop ℕ∞) ≤ smTop := by
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
lemma smTop_ne_zero : (smTop : WithTop ℕ∞) ≠ 0 := by
  intro h; have := one_le_smTop; rw [h] at this; norm_num at this

lemma dx_eq_fderiv {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dx f z = fderiv ℝ f z 1 := by
  unfold dx
  have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
    have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    simpa using this
  have hcomp : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (fderiv ℝ f z 1) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) hg
  exact hcomp.deriv

lemma dy_eq_fderiv {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dy f z = fderiv ℝ f z Complex.I := by
  unfold dy
  have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    simpa using this
  have hcomp : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (fderiv ℝ f z Complex.I) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) hg
  exact hcomp.deriv

lemma contDiff_dx {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (dx f) := by
  have heq : dx f = fun z => fderiv ℝ f z 1 := funext fun z => dx_eq_fderiv (hf.differentiable smTop_ne_zero z)
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ)
    rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma contDiff_dy {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (dy f) := by
  have heq : dy f = fun z => fderiv ℝ f z Complex.I := funext fun z => dy_eq_fderiv (hf.differentiable smTop_ne_zero z)
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ)
    rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma contDiff_B {U : Field} (hU : okS U) : ContDiff ℝ smTop (B U) :=
  (contDiff_dx hU.2.2).sub (contDiff_dy hU.2.1)

lemma deriv_x_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = fderiv ℝ f z 1 := by
  have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) hg).deriv

lemma deriv_y_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ f z Complex.I := by
  have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) hg).deriv

lemma contDiff_covX {U : Field} (hU : okS U) : ContDiff ℝ smTop (covX U) := by
  have heq : covX U = fun z => fderiv ℝ U.1 z 1 - Complex.I * (U.2.1 z : ℂ) * U.1 z :=
    funext fun z => by unfold covX; rw [deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ)
    rfl
  exact ((hU.1.fderiv_right (by rw [hsm])).clm_apply contDiff_const).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hU.2.1)).mul hU.1)

lemma contDiff_covY {U : Field} (hU : okS U) : ContDiff ℝ smTop (covY U) := by
  have heq : covY U = fun z => fderiv ℝ U.1 z Complex.I - Complex.I * (U.2.2 z : ℂ) * U.1 z :=
    funext fun z => by unfold covY; rw [deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ)
    rfl
  exact ((hU.1.fderiv_right (by rw [hsm])).clm_apply contDiff_const).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hU.2.2)).mul hU.1)

lemma contOn_dens {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hc : CoeffsOk Ω k a s q H) (hU : okS U) :
    ContinuousOn (dens k a s q H U) (closure Ω) := by
  unfold dens
  have hck : ContinuousOn k (closure Ω) := hc.1.continuous.continuousOn
  have hca : ContinuousOn a (closure Ω) := hc.2.1.continuous.continuousOn
  have hcs : ContinuousOn s (closure Ω) := hc.2.2.1.continuous.continuousOn
  have hcq : ContinuousOn q (closure Ω) := hc.2.2.2.1.continuous.continuousOn
  have hcH : ContinuousOn H (closure Ω) := hc.2.2.2.2.1.continuous.continuousOn
  have hX : ContinuousOn (covX U) (closure Ω) := (contDiff_covX hU).continuous.continuousOn
  have hY : ContinuousOn (covY U) (closure Ω) := (contDiff_covY hU).continuous.continuousOn
  have hB : ContinuousOn (B U) (closure Ω) := (contDiff_B hU).continuous.continuousOn
  have hP : ContinuousOn U.1 (closure Ω) := hU.1.continuous.continuousOn
  have hane : ∀ z ∈ closure Ω, a z ≠ 0 := fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne'
  refine ContinuousOn.div_const ?_ 2
  refine ((hck.mul ((hX.norm.pow 2).add (hY.norm.pow 2))).add ?_).add
    ((hcs.div_const 4).mul ((hcq.sub (hP.norm.pow 2)).pow 2))
  exact (((hca.mul hB).sub hcH).pow 2).div hca hane

lemma intOn_of_contOn_compact {Ω : Set ℂ} (hΩ : IsCompact (closure Ω))
    {f : ℂ → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩ).mono_set subset_closure

/-- 1D FTC on an open subset `U ⊆ ℝ`: if `f : ℝ → ℝ` is continuous, `f = 0` off `U`,
    `f` is `C¹` on `U` with `f' ∈ L¹(U)` and compact support, then `∫_U f' = 0`. -/
lemma integral_deriv_open_eq_zero {U : Set ℝ} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f f' : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_zero : ∀ x ∉ U, f x = 0)
    (hf_deriv : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hf'_int : IntegrableOn f' U) :
    ∫ x in U, f' x = 0 := by
  obtain ⟨S, hS_sub, hS_count, hS_eq, hS_disj⟩ :
      ∃ S : Set (Set ℝ), S ⊆ connectedComponentIn U '' U ∧ S.Countable ∧
        ⋃₀ S = U ∧ S.PairwiseDisjoint id := by
    let comps := connectedComponentIn U '' U
    refine ⟨comps, Set.Subset.rfl, ?_, ?_, ?_⟩
    · have hopen_comp : ∀ C ∈ comps, IsOpen C ∧ C.Nonempty := by
        rintro C ⟨x, hx, rfl⟩
        exact ⟨hU.connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩⟩
      have hdisj : comps.PairwiseDisjoint id := by
        rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, hx₂, rfl⟩ hne
        exact Set.disjoint_left.mpr fun y hy₁ hy₂ => hne (by
          exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
      have hrat : ∀ C ∈ comps, ∃ q : ℚ, (q : ℝ) ∈ C := fun C hC =>
        let ⟨x, hx⟩ := (hopen_comp C hC).2
        let ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen_comp C hC).1 x hx
        let ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
        ⟨q, hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
      choose f_q hf_q using fun C : comps => hrat C.1 C.2
      have hinj : Function.Injective f_q := fun C₁ C₂ h => Subtype.ext <| by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj C₁.2 C₂.2 hne) (hf_q C₁) (h ▸ hf_q C₂)
      exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
    · ext x; simp only [Set.mem_sUnion, Set.mem_image, comps]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact connectedComponentIn_subset U y hx
      · intro hx; exact ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    · rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, hx₂, rfl⟩ hne
      exact Set.disjoint_left.mpr fun y hy₁ hy₂ => hne (by
        exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
  have hcomp_zero : ∀ C ∈ S, ∫ x in C, f' x = 0 := by
    intro C hC
    obtain ⟨x₀, hx₀, rfl⟩ := hS_sub hC
    set C := connectedComponentIn U x₀
    have hC_open : IsOpen C := hU.connectedComponentIn
    have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx₀
    have hC_sub : C ⊆ U := connectedComponentIn_subset U x₀
    have hC_bdd : Bornology.IsBounded C := hU_bdd.subset hC_sub
    set a := sInf C
    set b := sSup C
    have hC_ne : C.Nonempty := ⟨x₀, mem_connectedComponentIn hx₀⟩
    have hC_eq : C = Set.Ioo a b := by
      ext y; constructor
      · intro hy
        have hle : a ≤ y := csInf_le hC_bdd.bddBelow hy
        have hge : y ≤ b := le_csSup hC_bdd.bddAbove hy
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
        have h1 : y - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 : y + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hC_bdd.bddBelow h1) (by linarith),
               lt_of_lt_of_le (by linarith) (le_csSup hC_bdd.bddAbove h2)⟩
      · rintro ⟨hay, hyb⟩
        obtain ⟨u, huC, hua⟩ := exists_lt_of_csInf_lt hC_ne hay
        obtain ⟨v, hvC, hbv⟩ := exists_lt_of_lt_csSup hC_ne hyb
        exact hC_conn.isPreconnected.Icc_subset huC hvC ⟨hua.le, hbv.le⟩
    have hx0_mem : x₀ ∈ C := mem_connectedComponentIn hx₀
    have hab : a < b := by
      have h' : x₀ ∈ Set.Ioo a b := hC_eq ▸ hx0_mem
      exact h'.1.trans h'.2
    have ha_not : a ∉ U := by
      intro haU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a haU
      have hmid : min (a + ε / 2) ((a + b) / 2) ∈ C := by
        rw [hC_eq]; constructor
        · exact lt_min (by linarith) (by linarith)
        · exact (min_le_right _ _).trans_lt (by linarith)
      have ha_mem : a ∈ C := by
        have hconn_ball : IsPreconnected (Metric.ball a ε) := (convex_ball a ε).isPreconnected
        have hmin_ball : min (a + ε / 2) ((a + b) / 2) ∈ Metric.ball a ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [lt_min (show a < a + ε / 2 by linarith) (show a < (a + b) / 2 by linarith)]
          · linarith [min_le_left (a + ε / 2) ((a + b) / 2)]
        have hsub : Metric.ball a ε ⊆ connectedComponentIn U (min (a + ε / 2) ((a + b) / 2)) :=
          hconn_ball.subset_connectedComponentIn hmin_ball hball
        have heq_cc : connectedComponentIn U (min (a + ε / 2) ((a + b) / 2)) = C :=
          (connectedComponentIn_eq hmid).symm
        rw [heq_cc] at hsub
        exact hsub (Metric.mem_ball_self hε)
      rw [hC_eq] at ha_mem; exact lt_irrefl a ha_mem.1
    have hb_not : b ∉ U := by
      intro hbU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hbU
      have hmid : max (b - ε / 2) ((a + b) / 2) ∈ C := by
        rw [hC_eq]; constructor
        · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        · exact max_lt (by linarith) (by linarith)
      have hb_mem : b ∈ C := by
        have hconn_ball : IsPreconnected (Metric.ball b ε) := (convex_ball b ε).isPreconnected
        have hmax_ball : max (b - ε / 2) ((a + b) / 2) ∈ Metric.ball b ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_left (b - ε / 2) ((a + b) / 2)]
          · linarith [max_lt (show b - ε / 2 < b by linarith) (show (a + b) / 2 < b by linarith)]
        have hsub : Metric.ball b ε ⊆ connectedComponentIn U (max (b - ε / 2) ((a + b) / 2)) :=
          hconn_ball.subset_connectedComponentIn hmax_ball hball
        have heq_cc : connectedComponentIn U (max (b - ε / 2) ((a + b) / 2)) = C :=
          (connectedComponentIn_eq hmid).symm
        rw [heq_cc] at hsub
        exact hsub (Metric.mem_ball_self hε)
      rw [hC_eq] at hb_mem; exact lt_irrefl b hb_mem.2
    have hfa : f a = 0 := hf_zero a ha_not
    have hfb : f b = 0 := hf_zero b hb_not
    rw [hC_eq]
    have hIoo_eq : ∫ x in Set.Ioo a b, f' x = ∫ x in a..b, f' x := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hIoo_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := f) (f' := f')
      hab
      (fun x hx => hf_deriv x (hC_sub (by rw [hC_eq]; exact hx)))
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
        exact hf'_int.mono_set (by rw [← hC_eq]; exact hC_sub))
      (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hftc, hfb, hfa, sub_self]
  by_cases hSem : S = ∅
  · rw [← hS_eq, hSem, Set.sUnion_empty, MeasureTheory.setIntegral_empty]
  · obtain ⟨T, hT_eq⟩ := hS_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hSem)
    have hU_eq : U = ⋃ n : ℕ, T n := by rw [← hS_eq, hT_eq, Set.sUnion_range]
    -- Deduplicate T into pairwise disjoint sets
    let D : ℕ → Set ℝ := fun n => T n \ ⋃ k < n, T k
    have hD_meas : ∀ n, MeasurableSet (D n) := fun n => by
      have hm : ∀ k, MeasurableSet (T k) := fun k => by
        have hk : T k ∈ S := hT_eq ▸ Set.mem_range_self k
        obtain ⟨x₀, _, hx₀⟩ := hS_sub hk
        rw [← hx₀]; exact hU.connectedComponentIn.measurableSet
      exact (hm n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hm k)
    have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij => by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_left.mpr fun x hx1 hx2 => hx2.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hx1.1⟩)
      · exact Set.disjoint_left.mpr fun x hx1 hx2 => hx1.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hx2.1⟩)
    have hD_eq : (⋃ n, D n) = U := by
      classical
      ext x; rw [hU_eq]; simp only [Set.mem_iUnion, D]
      constructor
      · rintro ⟨n, hn, _⟩; exact ⟨n, hn⟩
      · intro hex; exact ⟨Nat.find hex, Nat.find_spec hex, fun h => by
          obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min hex hk hxk⟩
    have hD_zero : ∀ n, ∫ x in D n, f' x = 0 := fun n => by
      by_cases hex : ∃ k < n, T k = T n
      · obtain ⟨k, hk, heq⟩ := hex
        have hDn : D n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hx.2 (Set.mem_iUnion₂.mpr ⟨k, hk, heq.symm ▸ hx.1⟩)
        rw [hDn, MeasureTheory.setIntegral_empty]
      · have hDn : D n = T n := by
          ext x; simp only [D, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
          refine ⟨fun h => h.1, fun hx => ⟨hx, fun n' hn' hxn' => hex ⟨n', hn', ?_⟩⟩⟩
          have h1 : T n ∈ S := hT_eq ▸ Set.mem_range_self n
          have h2 : T n' ∈ S := hT_eq ▸ Set.mem_range_self n'
          by_contra hne
          exact Set.disjoint_left.mp (hS_disj h2 h1 hne) hxn' hx
        rw [hDn]; exact hcomp_zero (T n) (hT_eq ▸ Set.mem_range_self n)
    rw [← hD_eq, MeasureTheory.integral_iUnion hD_meas hD_disj (by rw [hD_eq]; exact hf'_int)]
    simp [hD_zero]

end GeoFreeBdy
