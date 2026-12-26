import Conjectures.TriangleLogSaving.Bh03.Series

noncomputable section
open scoped Classical Topology
open Set Filter

namespace BH26
variable {P : ℕ → Bool} {θ C α : ℝ}

private theorem so_eq {f g D : ℂ → ℂ} {s : ℂ}
    (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s)
    (hf' : analyticOrderAt f s ≠ ⊤) (hg' : analyticOrderAt g s ≠ ⊤)
    (hd : AnalyticAt ℂ D s)
    (he : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      f z * g z * D z = f z * deriv g z - deriv f z * g z) :
    analyticOrderAt f s = analyticOrderAt g s := by
  have hf₀ : ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 :=
    hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hf' (analyticOrderAt_eq_top.mpr h))
  have hg₀ : ∀ᶠ z in 𝓝[≠] s, g z ≠ 0 :=
    hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hg' (analyticOrderAt_eq_top.mpr h))
  have hlog : logDeriv (g / f) =ᶠ[𝓝[≠] s] D := by
    filter_upwards [hf₀,hg₀,he.filter_mono nhdsWithin_le_nhds] with z hfz hgz hz
    rw [logDeriv_div z hgz hfz hz.2.1.differentiableAt hz.1.differentiableAt,
      logDeriv_apply, logDeriv_apply, div_sub_div _ _ hgz hfz, div_eq_iff (mul_ne_zero hgz hfz)]
    exact (show deriv g z * f z - g z * deriv f z =
      f z * deriv g z - deriv f z * g z by ring).trans
      (hz.2.2.symm.trans (by ring))
  have hn : 0 ≤ meromorphicOrderAt (logDeriv (g / f)) s := by
    rw [meromorphicOrderAt_congr hlog]
    exact hd.meromorphicOrderAt_nonneg
  have hord : meromorphicOrderAt (g / f) s =
      (((analyticOrderNatAt g s:ℤ) - (analyticOrderNatAt f s:ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div hg.meromorphicAt hf.meromorphicAt,
      hf.meromorphicOrderAt_eq, hg.meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt hf', ← Nat.cast_analyticOrderNatAt hg',
      ENat.map_natCast, ENat.map_natCast]
    rfl
  by_contra hne
  have hne' : (analyticOrderNatAt g s:ℤ) ≠ (analyticOrderNatAt f s:ℤ) := by
    intro h
    apply hne
    rw [← Nat.cast_analyticOrderNatAt hf', ← Nat.cast_analyticOrderNatAt hg',
      Nat.cast_injective h]
  have h₁ : meromorphicOrderAt (g / f) s ≠ 0 := by
    rw [hord, ← WithTop.coe_zero, Ne, WithTop.coe_inj]
    exact sub_ne_zero.mpr hne'
  have h₂ : meromorphicOrderAt (g / f) s ≠ ⊤ := by rw [hord]; exact WithTop.coe_ne_top
  rw [meromorphicOrderAt_logDeriv_eq_neg_one h₁ h₂] at hn
  exact (not_le.mpr (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1:ℤ) < 0))) hn

theorem same_order (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α)
    (s : ℂ) (hs : θ < s.re) (hαs : α < s.re) : Same P s := by
  have hf : AnalyticOnNhd ℂ (F P) {z : ℂ | θ < z.re} :=
    fun z hz => (hr.2.2.2 z hz).2.1
  have hz : AnalyticOnNhd ℂ Z {z : ℂ | θ < z.re} :=
    fun z h => (hr.2.2.2 z h).2.2
  have h1 : (1:ℂ) ∈ {z : ℂ | θ < z.re} := by
    change θ < (1:ℂ).re
    rw [Complex.one_re]
    linarith only [hθ]
  have hF1 : F P 1 ≠ 0 := by simp [F]
  have hZ1 : Z 1 ≠ 0 := by simp [Z]
  have hc := (convex_halfSpace_re_gt θ).isPreconnected
  have hf' := hf.analyticOrderAt_ne_top_of_isPreconnected hc h1
    (show s ∈ {z : ℂ | θ < z.re} from hs)
    ((hf 1 h1).analyticOrderAt_eq_zero.mpr hF1 ▸ ENat.zero_ne_top)
  have hz' := hz.analyticOrderAt_ne_top_of_isPreconnected hc h1
    (show s ∈ {z : ℂ | θ < z.re} from hs)
    ((hz 1 h1).analyticOrderAt_eq_zero.mpr hZ1 ▸ ENat.zero_ne_top)
  have hd := dir_analytic (fun r hr' => (edge.right r hr').2.2.1) s hαs
  apply so_eq (hf s hs) (hz s hs) hf' hz' hd
  have h : ∀ᶠ z in 𝓝 s, max θ α < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (max_lt hs hαs)
  filter_upwards [h] with z hz'
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz'
  exact ⟨hf z h₁, hz z h₁, FZ_dirichlet hθ hr edge z h₁ h₂⟩

theorem FZ_nonzero (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α)
    (s : ℂ) (hs : 1 < s.re) : F P s ≠ 0 ∧ Z s ≠ 0 := by
  have ht : θ < s.re := by linarith only [hθ,hs]
  have hne : s ≠ 1 := fun he => by rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hn : Z s ≠ 0 := by
    rw [Z, ite_eq_right hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re hs)
  have h := (hr.2.2.2 s ht).2
  refine ⟨h.1.analyticOrderAt_eq_zero.mp ?_,hn⟩
  exact (show analyticOrderAt (F P) s = analyticOrderAt Z s from
    same_order hθ hr edge s ht (edge.le_one.trans_lt hs)).trans
    (h.2.analyticOrderAt_eq_zero.mpr hn)

end BH26
