import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseJet
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseCone
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseInsert

noncomputable section
namespace FTOD.Pulse
open Finset Filter Asymptotics
open scoped Topology
variable {V E : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem small_sign {n : ℕ} {c : ℝ} {y : ℝ → ℝ} (hy : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ y r)
    (he : Small (n+1) (fun r => y r - r^n * c)) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨C,hC,hb⟩ := he.exists_pos
  have ht : 0 < -c / C := div_pos (neg_pos.mpr hc) hC
  have hrl : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < -c / C := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨r,hr,hy',hb',hl⟩ := (hrl.and (hy.and (hb.bound.and hlt))).exists
  have hr' : 0 < r := hr
  have hh := (lt_div_iff₀ hC).mp (show r < -c / C from hl)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ r^(n+1)),pow_succ] at hb'
  have he' := (le_abs_self _).trans hb'
  linarith [mul_lt_mul_of_pos_left hh (by positivity : 0 < r^n)]

def Trial (S : Set E) (h : V →ₗ[ℝ] E) (x : V) (u : ℕ → Op V) : Prop :=
  ∃ g, Jet h u g ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), g r x - h x ∈ S

variable {S : Set E} {h : V →ₗ[ℝ] E} {x : V} {u v : ℕ → Op V}
    {f : E →L[ℝ] ℝ} {b : ℝ}

theorem Trial.test (hu : Trial S h x u) (hp : Polar S f b) {k n : ℕ}
    (hk : k < 10) (hn : n < 10) (hkn : n+1 ≤ (k+1)+(k+1))
    (h₀ : ∀ r, approx h u k r x = h x) :
    ∃ y : ℝ → ℝ, (∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ y r) ∧
      Small (n+1) (fun r => y r - f (approx h u n r x - h x)) := by
  obtain ⟨g,hg,hd⟩ := hu
  refine ⟨fun r => f (g r x - h x) + b * ‖g r x - h x‖^2,hd.mono fun _ h' => hp _ h',?_⟩
  have hs := hg k hk x
  simp only [h₀] at hs
  have hsq : Small ((k+1)+(k+1)) (fun r => ‖g r x - h x‖^2) := by
    simpa only [Small,pow_two,pow_add] using hs.norm_left.mul hs.norm_left
  have ht := (f.isBigO_comp _ _).trans (hg n hn x)
  apply (ht.add ((hsq.trans (power_bound hkn)).const_mul_left b)).congr_left
  intro r
  simp only [map_sub]
  ring

theorem Trial.pair (hu : Trial S h x u) (hv : Trial S h x v) (hp : Polar S f b)
    {k n : ℕ} {c : ℝ} (hk : k < 10) (hn : n < 10) (hkn : n+1 ≤ (k+1)+(k+1))
    (h₀ : ∀ r, approx h u k r x = h x) (h₁ : ∀ r, approx h v k r x = h x)
    (he : ∀ r, f (approx h u n r x - h x) + f (approx h v n r x - h x) = r^n*c) :
    0 ≤ c := by
  obtain ⟨y,hy,ey⟩ := hu.test hp hk hn hkn h₀
  obtain ⟨z,hz,ez⟩ := hv.test hp hk hn hkn h₁
  apply small_sign (n := n) (y := fun r => y r + z r)
    ((hy.and hz).mono fun _ h' => add_nonneg h'.1 h'.2)
  exact (ey.add ez).congr_left fun r => by rw [← he]; ring

theorem Trial.simple {P : Op V} (hu : Trial S h x (rise unitSeq 1 P)) (hp : Polar S f b) :
    0 ≤ f (h (P x)) := by
  obtain ⟨y,hy,ey⟩ := hu.test hp (k := 0) (n := 1) (by decide) (by decide) (by decide)
    (fun r => by simp [approx, rise, unitSeq])
  apply small_sign (n := 1) hy
  exact ey.congr_left fun r => by simp [approx, rise, unitSeq, sum_range_succ]


theorem plain_low (h : V →ₗ[ℝ] E) (H T : Op V) (hx : H x = 0) (r : ℝ) :
    approx h (plain H T) 4 r x = h x := by
  simp [approx,sum_range_succ,plain_zero,plain_two _ _ _ hx,plain_four _ _ _ hx,
    plain_odd H T 1 (by decide),plain_odd H T 3 (by decide)]

theorem plain_lead (h : V →ₗ[ℝ] E) (H T : Op V) (hx : H x = 0) (ht : H (T (T x)) = 0)
    (r : ℝ) : approx h (plain H T) 6 r x = h x + r^6 • h (cubic H T x) := by
  rw [approx,sum_range_succ,sum_range_succ,plain_six _ _ _ hx ht,plain_odd H T 5 (by decide)]
  simp only [LinearMap.zero_apply,map_zero,smul_zero,add_zero]
  exact congrArg (· + _) (plain_low h H T hx r)

theorem Trial.commutator {H T : Op V} (hu : Trial S h x (plain H T))
    (hv : Trial S h x (plain H (-T))) (hp : Polar S f b)
    (hx : H x = 0) (ht : H (T (T x)) = 0) :
    f (h (T (H (T x)))) ≤ 0 := by
  have hh := hu.pair hv hp (k := 4) (n := 6) (c := -(f (h (T (H (T x))))) / 24)
    (by decide) (by decide) (by decide) (plain_low h H T hx) (plain_low h H (-T) hx) (by
    intro r
    rw [plain_lead h H T hx ht,plain_lead h H (-T) hx (by simp [ht])]
    simp only [cubic,LinearMap.neg_apply,map_smul,map_sub,map_add,map_neg,neg_neg,smul_eq_mul]
    ring)
  linarith



theorem spike_low (h : V →ₗ[ℝ] E) (H T B : Op V) (hx : H x = 0) (r : ℝ) :
    approx h (spiked H T B) 4 r x = h x := by
  rw [← plain_low h H T hx r]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [spiked_even H T B i (by omega) (.inl hi)]

theorem spike_lead (h : V →ₗ[ℝ] E) (H T B : Op V) (hx : H x = 0)
    (ht : H (T (T x)) = 0) (r : ℝ) :
    approx h (spiked H T B) 9 r x = h x + r^5 • h (B x) + r^6 • h (cubic H T x) +
      r^7 • h ((1/4:ℝ) • (H (B x) + T (B x) - B (T x))) +
      r^8 • h ((1/2:ℝ) • H (cubic H T x)) + r^9 • h (ninth H T B x) := by
  rw [approx,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    spike_nine _ _ _ _ hx,spiked_even H T B 8 (by decide) (.inr (by decide)),
    plain_eight _ _ _ hx ht,spike_seven _ _ _ _ hx,
    spiked_even H T B 6 (by decide) (.inr (by decide)),plain_six _ _ _ hx ht,spike_five]
  rw [show (∑ j ∈ range 5, r^j • h (spiked H T B j x)) = h x from spike_low h H T B hx r]

theorem Trial.conj {H T B : Op V} {a : ℝ} (hu : Trial S h x (spiked H T B))
    (hv : Trial S h x (spiked H (-T) B)) (hp : Polar S f b)
    (hx : H x = 0) (ht : ∀ v, T (T v) = (a^2:ℝ) • v)
    (hc : f (h (T (H (T x)))) = 0) (hd : f (h (H (T (H (T x))))) = 0)
    (hB : f (h (B x)) = 0) (hdB : f (h (H (B x))) = 0)
    (hddB : f (h (H (H (B x)))) = 0) :
    f (h (T (B (T x)))) ≤ 0 := by
  have hh := hu.pair hv hp (k := 4) (n := 9) (c := -(f (h (T (B (T x))))) / 8)
    (by decide) (by decide) (by decide) (spike_low h H T B hx) (spike_low h H (-T) B hx) (by
    intro r
    rw [spike_lead h H T B hx (by simp [ht,hx]),spike_lead h H (-T) B hx (by simp [ht,hx])]
    have he := congrArg (fun v => f (h v)) (ninth_average H T B x a ht)
    simp only [map_smul,map_add,map_sub,smul_eq_mul,hddB,hB] at he
    simp only [cubic,LinearMap.neg_apply,map_smul,map_sub,map_add,map_neg,neg_neg,smul_eq_mul,
      hc,hd,hB,hdB]
    linear_combination 2*r^9 * he)
  linarith

end FTOD.Pulse

end

noncomputable section
namespace FTOD.Pulse
open Finset Filter
open scoped Topology

variable {V E : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Window (S : Set E) (h : ℝ → V →ₗ[ℝ] E) (x : V) (H : Op V) (t : ℝ) : Prop where
  positive : 0 < t
  base : H x = 0
  cont : ∀ v, ContinuousAt (fun r => h r v) 0
  deriv : ∀ s ∈ Set.Ioo 0 t, ∀ v, HasDerivAt (fun r => h r v) (h s (H v)) s
  empty : (0 : E) ∈ S

variable {S : Set E} {h : ℝ → V →ₗ[ℝ] E} {x : V} {H : Op V} {t : ℝ}
    {f : E →L[ℝ] ℝ} {b : ℝ}

def Vanish (h : ℝ → V →ₗ[ℝ] E) (t : ℝ) (f : E →L[ℝ] ℝ) (v : V) : Prop :=
  ∀ s ∈ Set.Ioo 0 t, f (h s v) = 0

theorem Vanish.derived {v : V} (hz : Vanish h t f v) (w : Window S h x H t) :
    Vanish h t f (H v) := by
  intro s hs
  have he : HasDerivAt (fun r => f (h r v)) (f (h s (H v))) s := by
    simpa using (hasDerivAt_const s f).clm_apply (w.deriv s hs v)
  exact (he.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => (hz r hr).symm)).unique
      (hasDerivAt_const s 0)

theorem Vanish.start {v : V} (hz : Vanish h t f v) (w : Window S h x H t) :
    f (h 0 v) = 0 := by
  have ht : Tendsto (fun r => f (h r v)) (𝓝[>] 0) (𝓝 (f (h 0 v))) :=
    (f.continuous.continuousAt.comp (w.cont v)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds w.positive)] with r hr hr'
  exact (hz r ⟨hr,hr'⟩).symm

structure Local (S : Set E) (h : ℝ → V →ₗ[ℝ] E) (x : V) (H : Op V) (t : ℝ)
    (T : Op V) (a : ℝ) : Prop where
  amp : 0 < a
  square : ∀ v, T (T v) = (a^2:ℝ) • v
  plus : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (plain H T)
  minus : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (plain H (-T))

theorem Local.center {T : Op V} {a : ℝ} (d : Local S h x H t T a) (w : Window S h x H t)
    (hp : Polar S f b) (hc : ∀ s ∈ Set.Ioo 0 t, 0 ≤ f (h s (T (H (T x))))) :
    Vanish h t f (T (H (T x))) := by
  intro s hs
  exact le_antisymm ((d.plus s hs).commutator (d.minus s hs) hp w.base
    (by simp [d.square,w.base])) (hc s hs)

theorem Local.propagate {T B C : Op V} {a : ℝ} (d : Local S h x H t T a)
    (w : Window S h x H t) (hp : Polar S f b)
    (hc : Vanish h t f (T (H (T x)))) (hz : Vanish h t f (B x))
    (he : T (B (T x)) = (a^2:ℝ) • C x)
    (hn : ∀ s ∈ Set.Ioo 0 t, 0 ≤ f (h s (C x)))
    (hu : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (spiked H T B))
    (hv : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (spiked H (-T) B)) :
    Vanish h t f (C x) := by
  intro s hs
  have hd := hz.derived w
  have hq := (hu s hs).conj (hv s hs) hp w.base d.square (hc s hs)
    (hc.derived w s hs) (hz s hs) (hd s hs) (hd.derived w s hs)
  rw [he,map_smul,map_smul,smul_eq_mul] at hq
  exact le_antisymm (nonpos_of_mul_nonpos_right hq (pow_pos d.amp _)) (hn s hs)

theorem single_signed {A : Op V} {a : ℝ} (ha : 0 < a)
    (hp : Polar S f b)
    (hu : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (rise unitSeq 1 (H+a • A)))
    (hv : ∀ s ∈ Set.Ioo 0 t, Trial S (h s) x (rise unitSeq 1 (H-a • A)))
    (hx : H x = 0) : Vanish h t f (A x) := by
  intro s hs
  have hp' := (hu s hs).simple hp
  have hn' := (hv s hs).simple hp
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,hx,zero_add,
    zero_sub,map_neg,map_smul,smul_eq_mul] at hp' hn'
  exact (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hn') hp')).resolve_left ha.ne'

theorem single_positive {B : Op V} {s : ℝ}
    (hp : Polar S f b) (hu : Trial S (h s) x (rise unitSeq 1 (H+B))) (hx : H x = 0) :
    0 ≤ f (h s (B x)) := by
  simpa only [LinearMap.add_apply,hx,zero_add] using hu.simple hp

end FTOD.Pulse

end
