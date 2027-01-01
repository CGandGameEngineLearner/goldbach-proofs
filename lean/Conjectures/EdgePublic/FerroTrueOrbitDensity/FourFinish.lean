import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourAlign

noncomputable section
namespace FTOD.Axis
open Finset Matrix NormedSpace Filter
open scoped Topology

variable {s : Scale} {u : ℕ → ℝ} {β x m q L : ℝ}

/-- Reduction to single permutation traces in a nonnegative longitudinal
field. The factor is independent of the box and field scale. -/
def TraceControl (s : Scale) (u : ℕ → ℝ) (x L : ℝ)
    (A R : ∀ n, SpinOp (X (s.l n))) :=
  ∀ k : ℝ, 0 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ σ : Equiv.Perm (X (s.l n)),
    trace (R n * exp ((k*s.size n) • A n) * R n *
      exp ((u n*x) • spinM (X (s.l n))) * FSM.T σ) ≤
      C * fieldWeight 1 (TailField.profile (s.block n) (u n*x) (k*L)) σ

lemma trace_sum_bound {l r : ℕ} (hr : r ≤ l) (hb : 0 < β) (p z : ℝ)
    (hp : 0 ≤ p) (hz : 0 ≤ z) (M : SpinOp (X l)) {C : ℝ} (hC : 0 < C)
    (ht : ∀ σ : Equiv.Perm (X l),
      trace (M * exp (p • spinM (X l)) * FSM.T σ) ≤
        C * fieldWeight 1 (TailField.profile (boxSites r l) p z) σ) :
    mean l β p M ≤ C * (Real.exp (12*β * side (r+2)^2) *
      (part r β (p+z) / part r β p)) := by
  let W := fieldWeight 1 (TailField.profile (boxSites r l) p z)
  have he : trace (M * tilted l β p) ≤ C * total l β W := by
    rw [tilted_factor,← mul_assoc, spinH,FSM.trace_exp,total,FSM.tot_eq,mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (ht σ) (FSM.ww_nonneg _ (by positivity) _)
  have hu := TailField.field_ratio hr hb 1 p z hp (add_nonneg hp hz)
  rw [one_mul,one_mul] at hu
  exact (div_le_div_of_nonneg_right he (part_pos _ hb _).le).trans
    ((mul_div_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hu hC.le))

lemma shift_ratio (l : ℕ) (hb : 0 < β) (k : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    part l β (p+k) / part l β p ≤
      part l β k / part l β 0 * Real.exp (p/2 * (V l:ℝ)) := by
  have hv := volume_pos l
  have hl := pressure_lipschitz l hb k hp
  have he := part_ge l hb p
  have hr := Real.log_le_log (part_zero l hb) he
  rw [press, press,sub_sub_sub_cancel_right,← sub_div,div_le_iff₀ hv,add_comm k p] at hl
  rw [← Real.log_le_log_iff (div_pos (part_pos _ hb _) (part_pos _ hb _))
    (mul_pos (div_pos (part_pos _ hb _) (part_zero _ hb)) (Real.exp_pos _)),
    Real.log_mul (div_pos (part_pos _ hb _) (part_zero _ hb)).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_div (part_pos _ hb _).ne' (part_pos _ hb _).ne',
    Real.log_div (part_pos _ hb _).ne' (part_zero _ hb).ne']
  linarith only [hl,hr]

lemma TraceControl.ceiling {A R : ∀ n, SpinOp (X (s.l n))}
    (hc : TraceControl s u x L A R) (hb : 0 < β) (hg : Mag β m)
    (hx : 0 < x) (hL : 0 < L) (hq : m*L ≤ q)
    (hu : ∀ n, 0 < u n) (hu0 : Tendsto u atTop (𝓝 0)) :
    ExpCeiling s β u x q A R := by
  obtain ⟨P,hP,hs⟩ := hg
  intro ε hε
  obtain ⟨a,ha,_,he⟩ := Slope.small hs (show 0 < ε/L by positivity)
  let k := a / L
  have hk : 0 < k := div_pos ha hL
  have hl : k*L=a := div_mul_cancel₀ _ hL.ne'
  have hh : P (k*L)-P 0 < k * (q+ε) := by
    rw [hl]
    have hw : (P a - P 0)/a < m+ε/L := by linarith only [(abs_lt.mp he).2]
    have hp := (div_lt_iff₀ ha).mp hw
    rw [show (m+ε/L)*a = k*(m*L+ε) by unfold k; field_simp] at hp
    exact hp.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hq]) hk.le)
  obtain ⟨C,hC,h₁⟩ := hc k hk
  have hp : Tendsto (fun n => 12*β / side (s.r n+2) +
      (press β (k*L) (s.r n) - press β 0 (s.r n))) atTop (𝓝 (P (k*L) - P 0)) := by
    have ht := (effective_free_energy hP (12*β) (k*L)).comp
      (tendsto_atTop_mono (g := fun n => s.r n+2) (fun n => Nat.le_add_right _ _) s.grows)
    simpa only [Function.comp_def,Nat.add_sub_cancel] using ht
  have hv := ((s.size_grows.const_div_atTop (Real.log C)).add hp).add
    ((hu0.mul_const x).div_const 2)
  rw [zero_add,zero_mul,zero_div,add_zero] at hv
  refine ⟨k,hk,?_⟩
  filter_upwards [h₁, hv.eventually_lt_const hh] with n hn hlim
  let p := u n*x
  have hp0 : 0 ≤ p := (mul_pos (hu n) hx).le
  refine (trace_sum_bound (s.le n) hb p (k*L) hp0 (mul_pos hk hL).le _ hC hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shift_ratio _ hb _ hp0) (Real.exp_pos _).le) hC.le).trans ?_
  rw [← mul_assoc (Real.exp _), TailField.ratio_exp _ hb,← s.vol,
    ← Real.exp_add,← Real.exp_log hC,← Real.exp_add,Real.exp_le_exp]
  have hn' := (mul_lt_mul_of_pos_right hlim (s.pos n)).le
  rw [add_mul,add_mul,div_mul_cancel₀ _ (s.pos n).ne'] at hn'
  unfold p
  linarith only [hn']

private lemma trace_axial {l : ℕ} (B : Finset (X l)) (hb : 0 < (B.card:ℝ))
    (p k : ℝ) (σ : Equiv.Perm (X l)) :
    trace ((1 + az B) * exp ((k*(B.card:ℝ)) • az B) * (1 + az B) *
      exp (p • spinM (X l)) * FSM.T σ) ≤ 4 * fieldWeight 1 (TailField.profile B p k) σ := by
  let Z := fun u : X l → Bool => ∑ i ∈ B, spinValue (u i)
  have he : 1 + az B = diagonal (fun u => 1 + Z u / (B.card:ℝ)) := by
    rw [az,blockZ_diag,← diagonal_smul]
    ext u v
    by_cases h : u = v
    · simp [h,Z,div_eq_inv_mul]
    simp [h]
  have hz : exp ((k*(B.card:ℝ)) • az B) = diagonal (fun u => Real.exp (k * Z u)) := by
    rw [az,smul_smul,mul_inv_cancel_right₀ hb.ne',blockZ_diag,← diagonal_smul,
      Matrix.exp_diagonal]
    congr 1
    funext i
    simp [Pi.coe_exp,Real.exp_eq_exp_ℝ,Z]
  have hp (u : X l → Bool) :
      spinField (TailField.profile B p k) u = p * spinSum u + k * Z u := by
    simp only [spinField,spinSum,Z,TailField.profile,mul_sum]
    rw [show (∑ i ∈ B, k * spinValue (u i)) =
        ∑ i, if i ∈ B then k*spinValue (u i) else 0 by simp, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  rw [he,hz,spin_exp_diag, diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal,
    FSM.trace_MT,fieldWeight,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [diagonal_apply,hp,one_mul]
  by_cases hu : u ∘ σ = u
  · rw [ite_eq_left hu,ite_eq_left hu,hu,Real.exp_add]
    have hw : |Z u / (B.card:ℝ)| ≤ 1/2 := meanSpin_bound B (σ,u)
    have ha : (1 + Z u / (B.card:ℝ))^2 ≤ 4 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hw
      nlinarith
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ha
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  rw [ite_eq_right hu,ite_eq_right hu,mul_zero]

lemma axial_control (s : Scale) (u : ℕ → ℝ) (x : ℝ) :
    TraceControl s u x 1 (fun n => az (s.block n)) (fun n => 1 + az (s.block n)) := by
  intro k hk
  refine ⟨4,by norm_num,Eventually.of_forall fun n σ => ?_⟩
  rw [mul_one]
  exact trace_axial (s.block n) (s.pos n) _ _ _

/-- The only directional trace input still needed uses a nonzero transverse
component. A fixed multiplicative constant depending on the direction and
the testing field is allowed. -/
def SideControl (s : Scale) (u : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 →
    TraceControl s u x (1+d^2) (fun n => az (s.block n) + d • ax (s.block n))
      (fun n => 1 + ax (s.block n)) ∧
    TraceControl s u x (1+d^2) (fun n => az (s.block n) - d • ax (s.block n))
      (fun n => 1 - ax (s.block n))

lemma SideControl.tests (h : SideControl s u x) (hb : 0 < β) (hg : Mag β m)
    (hx : 0 < x) (hu : ∀ n, 0 < u n) (hu0 : Tendsto u atTop (𝓝 0)) :
    ExpTests s β m u x := by
  have hm := (mag_range hb hg).2
  refine ⟨(axial_control s u x).ceiling hb hg hx one_pos (by simp) hu hu0, ?_, ?_⟩
  · intro d hd hd'
    exact (h d hd hd').1.ceiling hb hg hx (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg d)]) hu hu0
  · intro d hd hd'
    exact (h d hd hd').2.ceiling hb hg hx (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg d)]) hu hu0

theorem floor_of_side_control {grids : ∀ n, Finset (X (s.l n))}
    (hb : 0 < β) (hG : ∀ n, Tiling (s.block n) (grids n))
    {P : ℝ → ℝ} (hp : PressureLimit β P) (hP : Pressures s β m P u)
    (he : ∀ x, Probe x → SideControl s u x)
    {a : ∀ n, Lee.Ensemble (X (s.l n))} {T ε Z₀ : ℕ → ℝ}
    (h : Lee.ReplicaInput s a u T ε Z₀ (tiledRate s β u grids)) :
    s.SquareFloor β m := by
  have hg : Mag β m := ⟨P,hp,hP.slope⟩
  apply floor_of_replicas hb hP hG _ h
  intro x hx
  have hx' : 0 < x := by rcases hx with rfl|rfl|rfl <;> norm_num
  exact ((he x hx).tests hb hg hx' h.small h.vanishes).aligned hG hb (mag_range hb hg).1
    hP.bound hP.slope h.small h.vanishes hx' (hP.track x hx)


/-- No insertions remain. The required comparison is only for the plain
directional field against a positive longitudinal field. -/
def PlainComparison : Prop :=
  ∀ {l : ℕ} (B : Finset (X l)) (σ : Equiv.Perm (X l)) (p k d : ℝ),
    0 ≤ p → 0 < k → |d| ≤ 1 →
    trace (exp (k • (blockZ B + d • blockX B)) * exp (p • spinM (X l)) * FSM.T σ) ≤
      fieldWeight 1 (TailField.profile B p (k*(1+d^2))) σ

lemma plain_test (hc : PlainComparison) (hb : 0 < β) (hg : Mag β m)
    (hx : 0 < x) (hu : ∀ n, 0 < u n) (hu0 : Tendsto u atTop (𝓝 0))
    {d : ℝ} (hd : |d| ≤ 1) :
    ExpCeiling s β u x (m+d^2) (fun n => az (s.block n)+d • ax (s.block n)) (fun _ => 1) := by
  have he : TraceControl s u x (1+d^2)
      (fun n => az (s.block n)+d • ax (s.block n)) (fun _ => 1) := by
    intro k hk
    refine ⟨1,one_pos,Eventually.of_forall fun n σ => ?_⟩
    have hn : ((s.block n).card:ℝ) ≠ 0 := (s.pos n).ne'
    simp only [one_mul,mul_one]
    rw [Scale.size,az,ax,smul_comm d ((s.block n).card:ℝ)⁻¹,← smul_add,smul_smul,
      mul_inv_cancel_right₀ hn]
    exact hc (s.block n) σ (u n*x) k d (mul_pos (hu n) hx).le hk hd
  have hm := (mag_range hb hg).2
  exact he.ceiling hb hg hx (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg d)]) hu hu0

theorem plain_tests (hc : PlainComparison) (hb : 0 < β) (hg : Mag β m)
    (hx : 0 < x) (hu : ∀ n, 0 < u n) (hu0 : Tendsto u atTop (𝓝 0)) :
    ExpTests s β m u x := by
  refine ⟨(axial_control s u x).ceiling hb hg hx one_pos (by simp) hu hu0, ?_, ?_⟩
  · intro d hd hd'
    have he : |d| ≤ 1 := by rwa [abs_of_pos hd]
    simpa only [one_smul] using plain_to_dressed he (by norm_num : |(1:ℝ)| ≤ 1) hb
      (plain_test (s:=s) hc hb hg hx hu hu0 he)
  · intro d hd hd'
    have he : |-d| ≤ 1 := by rwa [abs_neg, abs_of_pos hd]
    simpa only [neg_sq,neg_smul,one_smul,← sub_eq_add_neg] using
      plain_to_dressed he (by norm_num : |(-1:ℝ)| ≤ 1) hb
        (plain_test (s:=s) hc hb hg hx hu hu0 he)

theorem floor_of_plain {grids : ∀ n, Finset (X (s.l n))}
    (hc : PlainComparison) (hb : 0 < β) (hG : ∀ n, Tiling (s.block n) (grids n))
    {P : ℝ → ℝ} (hp : PressureLimit β P) (hP : Pressures s β m P u)
    {a : ∀ n, Lee.Ensemble (X (s.l n))} {T ε Z₀ : ℕ → ℝ}
    (h : Lee.ReplicaInput s a u T ε Z₀ (tiledRate s β u grids)) :
    s.SquareFloor β m := by
  have hg : Mag β m := ⟨P,hp,hP.slope⟩
  apply floor_of_replicas hb hP hG _ h
  intro x hx
  have hx' : 0 < x := by rcases hx with rfl|rfl|rfl <;> norm_num
  exact (plain_tests hc hb hg hx' h.small h.vanishes).aligned hG hb (mag_range hb hg).1
    hP.bound hP.slope h.small h.vanishes hx' (hP.track x hx)

end FTOD.Axis
