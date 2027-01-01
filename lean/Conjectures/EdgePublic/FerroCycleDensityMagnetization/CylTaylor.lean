import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylSpread

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock
open scoped Classical Topology

theorem approximate_limit {g : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : ℕ → ℝ,
      (∃ a, Tendsto f atTop (𝓝 a)) ∧ ∀ᶠ l in atTop, |g l - f l| < ε) :
    ∃ a, Tendsto g atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨f,⟨a,ha⟩,hf⟩ := h (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε/3) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  refine ⟨max N M,fun i hi j hj => ?_⟩
  have h1 := hM i (by omega)
  have h2 := hM j (by omega)
  have h3 := hN i (by omega) j (by omega)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

private theorem cost_shrink (d j n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cylCost d j n * x^n / n.factorial ≤
      ((2:ℝ)^j * 2^(d+j)) * (96*x)^n := by
  have hk : (((d+j+n).choose n:ℕ):ℝ) ≤ 2^(d+j+n) := by
    exact_mod_cast Nat.choose_le_two_pow (d+j+n) n
  have he : (2:ℝ)^j * 48^n * x^n * ((d+j+n).choose n:ℝ) =
      cylCost d j n * x^n / n.factorial := by
    rw [Nat.cast_choose ℝ (show n ≤ d+j+n by omega), Nat.add_sub_cancel,cylCost]
    ring
  rw [← he]
  refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_
  rw [pow_add _ (d+j), show (96:ℝ) = 48*2 by norm_num,mul_pow,mul_pow]
  ring

variable {a b : ℝ}

private theorem approx_taylor (ht : a < b) (hstep : 96*(b-a) < 1)
    (F : ℕ → ℝ → ℝ) (d j : ℕ)
    (hc : ∀ l n : ℕ, ContDiff ℝ n (F l))
    (he : ∀ n, ∀ᶠ l in atTop, ∀ t ∈ Set.Icc a b,
      |iteratedDeriv n (F l) t| ≤ cylCost d j n)
    (h : ∀ n : ℕ, ∃ x : ℝ, Tendsto (fun l => iteratedDeriv n (F l) a) atTop (𝓝 x)) :
    ∃ x : ℝ, Tendsto (fun l => F l b) atTop (𝓝 x) := by
  have hp (n : ℕ) : ∃ x : ℝ, Tendsto (fun l =>
      taylorWithinEval (F l) n (Set.uIcc a b) a b) atTop (𝓝 x) := by
    induction n with
    | zero => simpa using h 0
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := h (n+1)
      let c : ℝ := (((n + 1 : ℝ) * n.factorial)⁻¹ * (b - a) ^ (n + 1))
      refine ⟨x+c*y,(hx.add (hy.const_mul c)).congr fun l => ?_⟩
      rw [taylorWithinEval_succ,iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc ht.ne) (hc l (n+1)).contDiffAt Set.left_mem_uIcc]
      rfl
  apply approximate_limit
  intro ε heps
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.le)) hstep).const_mul
    ((2:ℝ)^j * 2^(d+j))
  rw [mul_zero] at hz
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hz.eventually_lt_const heps)
  refine ⟨_,hp n,?_⟩
  filter_upwards [he (n+1)] with l hl
  have hcd : ContDiffOn ℝ (n+1) (F l) (Set.uIcc a b) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (hc l (n+1)).contDiffOn
      (s:=Set.uIcc a b)
  obtain ⟨u,hu,heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht.ne hcd
  rw [Set.uIoo_of_lt ht] at hu
  rw [heq,abs_div,abs_mul,abs_of_pos (pow_pos (sub_pos.mpr ht) _),Nat.abs_cast]
  refine lt_of_le_of_lt ?_ (hn (n+1) (by omega))
  refine le_trans ?_ (cost_shrink d j (n+1) (sub_nonneg.mpr ht.le))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hl u ⟨hu.1.le,hu.2.le⟩) (pow_pos (sub_pos.mpr ht) _).le) (by positivity)

variable {β : ℝ} {v : ℕ → ℕ} {ι : Type} [Fintype ι]

def Limits (β t : ℝ) (v : ℕ → ℕ) (f : ∀ l, (ι → X (v l)) → ℝ) :=
  ∀ (y : ι → Z) (p : List (Z × Z)), ∃ a : ℝ,
    Tendsto (fun l => flow β (f l) y p t) atTop (𝓝 a)

theorem limits_step (hb : 0 < β) (hv : Tendsto v atTop atTop)
    (f : ∀ l, (ι → X (v l)) → ℝ) (hf : ∀ l z, |f l z| ≤ 1)
    (ha : 0 ≤ a) (ht : a < b) (hB : b ≤ β/2)
    (hs : 96*(b-a) < 1) (h : Limits β a v f) : Limits β b v f := by
  intro y p
  apply approx_taylor ht hs (fun l => flow β (f l) y p) (Fintype.card ι) p.length
  · exact fun _ n => bridge_smooth _ _ n
  · intro n
    filter_upwards [hv.eventually (flow_iter_bound hb y p n)] with l hl t ht'
    exact hl (f l) (hf l) t ⟨ha.trans ht'.1,ht'.2.trans hB⟩
  exact flow_iter_limit β a hv f h y p

theorem test_limit (hb : 0 < β) (hs : Static β) (hv : Tendsto v atTop atTop)
    (f : ∀ l, (ι → X (v l)) → ℝ) (hf : ∀ l z, |f l z| ≤ 1)
    (hc : ∀ y : ι → Z, ∃ a, Tendsto (fun l => f l (md (v l) ∘ y)) atTop (𝓝 a))
    (y : ι → Z) :
    ∃ a : ℝ, Tendsto (fun l => av (v l) β (fun σ => f l (σ ∘ md (v l) ∘ y)))
      atTop (𝓝 a) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (96*(β/2))
  have hpos : (0:ℝ) < N := lt_trans (by positivity) hN
  let d := β/2/N
  have hd : 0 < d := by unfold d; positivity
  have he : 96*d < 1 := by
    rw [show 96*d = 96*(β/2)/N by unfold d; ring,div_lt_iff₀ hpos,one_mul]
    exact hN
  have hn : (N:ℝ)*d = β/2 := mul_div_cancel₀ _ hpos.ne'
  have hlim (i : ℕ) (hi : i ≤ N) : Limits β (i*d) v f := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      intro u p
      obtain ⟨a,ha⟩ := hc u
      obtain ⟨b,hb'⟩ := hs p
      refine ⟨a*b,(ha.mul (hb'.comp hv)).congr fun l => ?_⟩
      exact (flow_zero _ _ _ _).symm
    | succ i ih =>
      apply limits_step hb hv f hf (by positivity : 0 ≤ (i:ℝ)*d)
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact lt_add_of_pos_right _ hd
      · rw [← hn]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le
      · rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
        exact he
      exact ih (by omega)
  have h := hlim N le_rfl
  rw [hn] at h
  obtain ⟨a,ha⟩ := h y []
  exact ⟨a,ha.congr fun l => flow_end _ _ _⟩

end FTOD.CD
