import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseGrowth

noncomputable section
namespace FTOD.Pulse
open Filter Finset Asymptotics
open scoped Topology Classical

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def item (F : Obs r E) (P : Op (Loc r)) (s : ℝ) (v : Loc r) (j : ℕ) :=
  (s^j*((j.factorial : ℝ)⁻¹)) • F ((P^j) v)

def Good (F : Obs r E) (P : Op (Loc r)) (s : ℝ) : Prop :=
  ∀ v : Loc r, Summable (item F P s v)

def move (F : Obs r E) (P : Op (Loc r)) (s : ℝ) : Obs r E :=
  if h : Good F P s then
  { toFun := fun v => ∑' j, item F P s v j
    map_add' := fun u v => by
      rw [← (h u).tsum_add (h v)]
      exact tsum_congr fun j => by simp [item,smul_add]
    map_smul' := fun c v => by
      rw [RingHom.id_apply, ← (h v).tsum_const_smul]
      exact tsum_congr fun j => by simp only [item,map_smul]; rw [smul_comm] }
  else 0

variable {F : Obs r E} {P : Op (Loc r)} {d C R s K : ℝ} {v : Loc r}

theorem Good.sum (h : Good F P s) (v : Loc r) : HasSum (item F P s v) (move F P s v) := by
  rw [move,dite_eq_left h]
  exact (h v).hasSum

theorem item_bound (j : ℕ) (h : ‖F ((P^j) v)‖ ≤ K*(2*d*R)^j*(j.factorial:ℝ)) (s : ℝ) :
    ‖item F P s v j‖ ≤ K*(|s| * (2*d*R))^j := by
  have hne : (j.factorial:ℝ) ≠ 0 := by positivity
  rw [item,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_inv,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ j.factorial)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |s| ^ j * (j.factorial:ℝ)⁻¹)).trans
  rw [mul_pow]
  exact le_of_eq (by field_simp; simp only [mul_pow]; ring)

theorem Major.geom (hm : Major d C R v K) (hF : Grows F C R) (hp : Rate P d)
    (hu : |s| * (2*d*R) ≤ 1/2) (hd : 0 ≤ d) (hr : 0 ≤ R) (j : ℕ) :
    ‖item F P s v j‖ ≤ K*(1/2:ℝ)^j := by
  apply (item_bound j (hm.2 F hF P hp j) s).trans
  have hK := hm.1
  gcongr

theorem half_geom : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

variable [CompleteSpace E]

theorem Grows.good (hF : Grows F C R) (hp : Rate P d) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hr : 0 ≤ R) (hu : |s| * (2*d*R) ≤ 1/2) : Good F P s := by
  intro v
  obtain ⟨K,hm⟩ := major_exists hd hc hr v
  exact Summable.of_norm_bounded ((half_geom.mul_left K).summable) (hm.geom hF hp hu hd hr)

theorem Grows.move (hF : Grows F C R) (hp : Rate P d) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hr : 1 ≤ R) (hu : |s| * (2*d*R) ≤ 1/2) : Grows (Pulse.move F P s) (2*C) (2*R) := by
  intro n w hw
  have hr' : 0 ≤ R := by linarith
  have hi := hF.good hp hd hc hr' hu
  have hm : Major d C R (word w) (C*(2*R)^w.length) :=
    ⟨by positivity,fun F hF P hp => hp.term hd hF hc hr' w⟩
  apply ((hi.sum _).norm_le_of_bounded (half_geom.mul_left (C*(2*R)^w.length))
    (hm.geom hF hp hu hd hr')).trans
  rw [mul_comm _ (2:ℝ),← mul_assoc]
  gcongr
  linarith

theorem Grows.remainder (hF : Grows F C R) (hp : Rate P d) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hr : 0 ≤ R) (hu : |s| * (2*d*R) ≤ 1/2) (hm : Major d C R v K) (n : ℕ) :
    ‖Pulse.move F P s v - ∑ i ∈ range n, item F P s v i‖ ≤ (K*(2*d*R)^n*2) * |s|^n := by
  have h := hF.good hp hd hc hr hu
  rw [← (h.sum v).tsum_eq, ← (h v).sum_add_tsum_nat_add n,add_sub_cancel_left]
  have hm' := hm.1
  have he := ((summable_nat_add_iff n).mpr (h v)).hasSum
  rw [show K*(2*d*R)^n*2* |s|^n = K*(|s| * (2*d*R))^n*2 by rw [mul_pow];ring]
  apply he.norm_le_of_bounded (half_geom.mul_left _)
  intro j
  apply (item_bound (j+n) (hm.2 F hF P hp (j+n)) s).trans
  rw [Nat.add_comm,pow_add,← mul_assoc]
  gcongr


def Jump (F : ℝ → Obs r E) (P : Op (Loc r)) (k : ℕ) (s : ℝ) := move (F s) P (s^k)

theorem jump_near {k : ℕ} (hk : 0 < k) (d R : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, |s^k| * (2*d*R) ≤ 1/2 := by
  have ht : Tendsto (fun s : ℝ => |s^k| * (2*d*R)) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((continuousAt_id (x := (0:ℝ))).pow k).abs.mul_const (2*d*R)
    simpa [id,zero_pow hk.ne'] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ht.eventually (ge_mem_nhds (by norm_num))

theorem jump_growth {k : ℕ} (hk : 0 < k) (hp : Rate P d) (hd : 0 ≤ d)
    (hc : 0 ≤ C) (hr : 1 ≤ R) {Z : ℝ → Obs r E}
    (hz : ∀ᶠ s in 𝓝[>] (0:ℝ), Grows (Z s) C R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Grows (Jump Z P k s) (2*C) (2*R) := by
  filter_upwards [hz,jump_near hk d R] with s ha hu
  exact ha.move hp hd hc hr hu

theorem jump_step {k : ℕ} (hk : 0 < k) (hp : Rate P d) (hd : 0 ≤ d)
    (hc : 0 ≤ C) (hr : 0 ≤ R) {Z : ℝ → Obs r E}
    (hz : ∀ᶠ s in 𝓝[>] (0:ℝ), Grows (Z s) C R) :
    Step (fun s => Z s) (fun s => Jump Z P k s) k P := by
  intro n _ v
  obtain ⟨K,hm⟩ := major_exists hd hc hr v
  apply IsBigO.of_bound (K*(2*d*R)^(n+1)*2)
  filter_upwards [hz,jump_near hk d R] with s ha hu
  simpa only [Jump,item,← pow_mul,Real.norm_eq_abs,abs_pow] using
    ha.remainder hp hd hc hr hu hm (n+1)

omit [CompleteSpace E] in
theorem item_succ (F : Obs r E) (P : Op (Loc r)) (v : Loc r) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun u => item F P u v (j+1)) (item F P s (P v) j) s := by
  have ha := (((hasDerivAt_pow (j+1) s).mul_const
    (((j+1).factorial:ℝ)⁻¹)).smul_const (F ((P^(j+1)) v)))
  have hn : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [item,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ,mul_apply_eq_comp] at ha ⊢
  convert ha using 2
  field_simp

theorem Grows.deriv_move (hF : Grows F C R) (hp : Rate P d) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hr : 0 ≤ R) {t : ℝ} (hu : t * (2*d*R) ≤ 1/2) (hs : |s| < t) (v : Loc r) :
    HasDerivAt (fun u => Pulse.move F P u v) (Pulse.move F P s (P v)) s := by
  have hh {u : ℝ} (hy : u ∈ Set.Ioo (-t) t) : |u| * (2*d*R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (abs_lt.mpr hy).le (by positivity)).trans hu
  have h₀ {u : ℝ} (hy : u ∈ Set.Ioo (-t) t) := hF.good hp hd hc hr (hh hy)
  obtain ⟨K,hm⟩ := major_exists hd hc hr (P v)
  have hm' : s ∈ Set.Ioo (-t) t := abs_lt.mp hs
  have hder := hasDerivAt_tsum_of_isPreconnected
    (g := fun n u => item F P u v (n+1)) (g' := fun n u => item F P u (P v) n)
    ((half_geom.mul_left K).summable) isOpen_Ioo (convex_Ioo (-t) t).isPreconnected
    (fun j u _ => item_succ F P v j u) (fun j u hy => hm.geom hF hp (hh hy) hd hr j)
    hm' ((summable_nat_add_iff 1).mpr (h₀ hm' v)) hm'
  rw [(h₀ hm' |>.sum (P v)).tsum_eq] at hder
  apply (hder.const_add (F v)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hm'] with u hy
  rw [← ((h₀ hy).sum _).tsum_eq,← (h₀ hy v).sum_add_tsum_nat_add 1,sum_range_one]
  congr 1
  simp [item]

omit [CompleteSpace E] in
theorem Good.zero (h : Good F P 0) (v : Loc r) : move F P 0 v = F v := by
  rw [← (h.sum _).tsum_eq,tsum_eq_single 0]
  · simp [item]
  · intro j hj
    simp [item,zero_pow hj]

end FTOD.Pulse
