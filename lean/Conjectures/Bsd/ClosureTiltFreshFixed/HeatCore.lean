import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatSLaw

/-!
`slaw_mul_call_tendsto`, `Heat` annealing with `ε`-approximate optimizers,
tilt `PricePair` laws, and `tiltCompat_of_dense` for
`Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.HeatH

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom

theorem slaw_mul_call_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → SLaw} {a b : SLaw}
    (hmf : ∀ᶠ i in l, (f i).mass = a.mass)
    (hMf : ∀ᶠ i in l, (f i).moment = a.moment)
    (hgef : ∀ᶠ i in l, ∀ s, a.call s ≤ (f i).call s)
    (hlf : ∀ s, Tendsto (fun i => (f i).call s) l (𝓝 (a.call s)))
    (hmg : ∀ᶠ i in l, (g i).mass = b.mass)
    (hMg : ∀ᶠ i in l, (g i).moment = b.moment)
    (hgeg : ∀ᶠ i in l, ∀ s, b.call s ≤ (g i).call s)
    (hlg : ∀ s, Tendsto (fun i => (g i).call s) l (𝓝 (b.call s)))
    (t : ℝ) :
    Tendsto (fun i => ((f i) * (g i)).call t) l (𝓝 ((a * b).call t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hma : 0 ≤ a.mass := measureReal_nonneg
  have hε1 : 0 < ε / (2 * (a.mass + 1)) := div_pos hε (by linarith)
  have hunif_g := slaw_call_uniform_of_ge hmg hMg hgeg hlg hε1
  -- Pick R large enough for tail of b.call (t + R) and b.put (t - R)
  have hε2 : 0 < ε / (16 * (a.mass + 1)) := div_pos hε (by linarith)
  obtain ⟨R1, hR1⟩ := eventually_atTop.mp ((slaw_call_tail b).eventually (gt_mem_nhds hε2))
  obtain ⟨R2, hR2⟩ := eventually_atBot.mp ((slaw_put_tail b).eventually (gt_mem_nhds hε2))
  let R := max 1 (max (R1 - t) (t - R2))
  have hR_pos : 0 < R := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hbc : b.call (t + R) < ε / (16 * (a.mass + 1)) :=
    hR1 (t + R) (by
      have h1 : R1 - t ≤ R := (le_max_left (R1 - t) (t - R2)).trans (le_max_right 1 (max (R1 - t) (t - R2)))
      linarith)
  have hbp : b.put (t - R) < ε / (16 * (a.mass + 1)) :=
    hR2 (t - R) (by
      have h1 : t - R2 ≤ R := (le_max_right (R1 - t) (t - R2)).trans (le_max_right 1 (max (R1 - t) (t - R2)))
      linarith)
  obtain ⟨c₀, c₁, m, w, u, hpwl⟩ := exists_pwl_approx b t R hR_pos hε2
  let L : ℝ → ℝ := fun x => c₀ + c₁ * x + ∑ k : Fin m, w k * max (x - u k) 0
  have hint_sum : ∀ s : SLaw, Integrable (fun x => ∑ k : Fin m, w k * max (x - u k) 0) s.μ := fun s => by
    have hfun : (fun x : ℝ => ∑ k : Fin m, w k * max (x - u k) 0) =
        ∑ k ∈ (Finset.univ : Finset (Fin m)), (fun x : ℝ => w k * max (x - u k) 0) := by
      funext x; simp
    rw [hfun]
    exact Finset.sum_induction (fun k : Fin m => fun x : ℝ => w k * max (x - u k) 0)
      (fun g => Integrable g s.μ) (fun _ _ => Integrable.add) (integrable_zero _ _ _)
      fun k _ => (slaw_call_int s (u k)).const_mul (w k)
  have hL_err : ∀ x, |b.call (t - x) - L x| ≤ 3 * (ε / (16 * (a.mass + 1))) := fun x => by
    have := hpwl x; linarith
  have hL_int : ∀ s : SLaw, ∫ x, L x ∂s.μ =
      c₀ * s.mass + c₁ * s.moment + ∑ k : Fin m, w k * s.call (u k) := fun s => by
    have hi_lin : Integrable (fun x : ℝ => c₀ + c₁ * x) s.μ :=
      (integrable_const c₀).add (s.integrable.const_mul c₁)
    dsimp [L]
    have hsum_int : ∀ S : Finset (Fin m),
        ∫ x, ∑ k ∈ S, w k * max (x - u k) 0 ∂s.μ = ∑ k ∈ S, w k * s.call (u k) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons k S' hk ih =>
        simp_rw [Finset.sum_cons]
        have hi1 : Integrable (fun x : ℝ => w k * max (x - u k) 0) s.μ :=
          (slaw_call_int s (u k)).const_mul (w k)
        have hi2 : Integrable (fun x : ℝ => ∑ j ∈ S', w j * max (x - u j) 0) s.μ := by
          have hf : (fun x : ℝ => ∑ j ∈ S', w j * max (x - u j) 0) =
              ∑ j ∈ S', fun x : ℝ => w j * max (x - u j) 0 := by funext x; simp
          rw [hf]
          exact Finset.sum_induction _ (fun g => Integrable g s.μ)
            (fun _ _ => Integrable.add) (integrable_zero _ _ _)
            fun j _ => (slaw_call_int s (u j)).const_mul (w j)
        rw [integral_add hi1 hi2, integral_const_mul, ih]; rfl
    rw [integral_add hi_lin (hint_sum s),
        integral_add (integrable_const c₀) (s.integrable.const_mul c₁),
        integral_const, smul_eq_mul, mul_comm (s.μ.real univ) c₀,
        integral_const_mul, hsum_int Finset.univ]; rfl
  have hL_lim : Tendsto (fun i => ∫ x, L x ∂(f i).μ) l (𝓝 (∫ x, L x ∂a.μ)) := by
    simp_rw [hL_int]
    have h1 : Tendsto (fun i => c₀ * (f i).mass + c₁ * (f i).moment) l
        (𝓝 (c₀ * a.mass + c₁ * a.moment)) :=
      tendsto_const_nhds.congr' (by filter_upwards [hmf, hMf] with i h1 h2; rw [h1, h2])
    have h2 : Tendsto (fun i => ∑ k : Fin m, w k * (f i).call (u k)) l
        (𝓝 (∑ k : Fin m, w k * a.call (u k))) :=
      tendsto_finsetSum _ fun k _ => (hlf (u k)).const_mul (w k)
    exact h1.add h2
  have hL_close : ∀ᶠ i in l, |∫ x, L x ∂(f i).μ - ∫ x, L x ∂a.μ| < ε / 8 :=
    (hL_lim.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 8))).mono
      fun i hi => by simpa [Real.dist_eq] using hi
  filter_upwards [hmf, hunif_g, hL_close] with i himf hgi hLi
  rw [Real.dist_eq]
  have h1 : |((f i) * (g i)).call t - ((f i) * b).call t| ≤ ε / 2 := by
    calc |((f i) * (g i)).call t - ((f i) * b).call t|
        ≤ (f i).mass * (ε / (2 * (a.mass + 1))) := slaw_mul_call_sub_le (f i) (g i) b t _ hgi
      _ = a.mass * (ε / (2 * (a.mass + 1))) := by rw [himf]
      _ ≤ (a.mass + 1) * (ε / (2 * (a.mass + 1))) := by nlinarith
      _ = ε / 2 := by field_simp
  have hint_L : ∀ s : SLaw, Integrable L s.μ := fun s =>
    ((integrable_const c₀).add (s.integrable.const_mul c₁)).add (hint_sum s)
  have h_err_int : ∀ s : SLaw, |∫ x, b.call (t - x) ∂s.μ - ∫ x, L x ∂s.μ| ≤
      s.mass * (3 * (ε / (16 * (a.mass + 1)))) := fun s => by
    rw [← integral_sub (slaw_call_integrable s b t) (hint_L s), ← Real.norm_eq_abs]
    calc ‖∫ x, (b.call (t - x) - L x) ∂s.μ‖
        ≤ ∫ x, ‖b.call (t - x) - L x‖ ∂s.μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, 3 * (ε / (16 * (a.mass + 1))) ∂s.μ :=
          integral_mono ((slaw_call_integrable s b t).sub (hint_L s)).norm (integrable_const _)
            fun x => (Real.norm_eq_abs _).trans_le (hL_err x)
      _ = s.mass * (3 * (ε / (16 * (a.mass + 1)))) := by rw [integral_const, smul_eq_mul]; rfl
  have h2 : |((f i) * b).call t - (a * b).call t| < ε / 2 := by
    rw [slaw_mul_call (f i) b t, slaw_mul_call a b t]
    have e1 := h_err_int (f i); rw [himf] at e1
    have e2 := h_err_int a
    have hbd : a.mass * (3 * (ε / (16 * (a.mass + 1)))) ≤ 3 * ε / 16 := by
      calc a.mass * (3 * (ε / (16 * (a.mass + 1))))
          ≤ (a.mass + 1) * (3 * (ε / (16 * (a.mass + 1)))) := by nlinarith
        _ = 3 * ε / 16 := by field_simp
    calc |∫ x, b.call (t - x) ∂(f i).μ - ∫ x, b.call (t - x) ∂a.μ|
        ≤ |∫ x, b.call (t - x) ∂(f i).μ - ∫ x, L x ∂(f i).μ| +
          |∫ x, L x ∂(f i).μ - ∫ x, L x ∂a.μ| +
          |∫ x, L x ∂a.μ - ∫ x, b.call (t - x) ∂a.μ| := by
            have ht1 := abs_add_le ((∫ x, b.call (t - x) ∂(f i).μ - ∫ x, L x ∂(f i).μ) +
                (∫ x, L x ∂(f i).μ - ∫ x, L x ∂a.μ))
              (∫ x, L x ∂a.μ - ∫ x, b.call (t - x) ∂a.μ)
            have ht2 := abs_add_le (∫ x, b.call (t - x) ∂(f i).μ - ∫ x, L x ∂(f i).μ)
              (∫ x, L x ∂(f i).μ - ∫ x, L x ∂a.μ)
            have hsum_eq : (∫ x, b.call (t - x) ∂(f i).μ - ∫ x, L x ∂(f i).μ) +
                (∫ x, L x ∂(f i).μ - ∫ x, L x ∂a.μ) +
                (∫ x, L x ∂a.μ - ∫ x, b.call (t - x) ∂a.μ) =
                ∫ x, b.call (t - x) ∂(f i).μ - ∫ x, b.call (t - x) ∂a.μ := by ring
            rw [hsum_eq] at ht1; linarith
      _ < 3 * ε / 16 + ε / 8 + 3 * ε / 16 := by
          rw [abs_sub_comm (∫ x, L x ∂a.μ)]; linarith
      _ = ε / 2 := by ring
  calc |((f i) * (g i)).call t - (a * b).call t|
      = |(((f i) * (g i)).call t - ((f i) * b).call t) + (((f i) * b).call t - (a * b).call t)| := by ring_nf
    _ ≤ |((f i) * (g i)).call t - ((f i) * b).call t| + |((f i) * b).call t - (a * b).call t| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

section HeatAnneal

structure HStep (δ : ℝ) (a : SLaw) (b : ℕ → SLaw) : Prop where
  mass (i) : (b i).mass = a.mass
  moment (i) : (b i).moment = a.moment
  lower (i t) : a.call t ≤ (b i).call t
  upper (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (b i).call t ≤ (a.call (t - 2 * δ) + a.call (t + 2 * δ)) / 2 + ε

private lemma midpoint_call (a : SLaw) (t δ : ℝ) :
    a.call (t - δ) + a.call (t + δ) ≤
      a.call t + (a.call (t - 2 * δ) + a.call (t + 2 * δ)) / 2 := by
  have hc := slaw_call_convex a
  have m := fun s : ℝ => hc.2 (mem_univ t) (mem_univ s)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t - 2 * δ)
  have y := m (t + 2 * δ)
  rw [show 1 / 2 * t + 1 / 2 * (t - 2 * δ) = t - δ by ring] at x
  rw [show 1 / 2 * t + 1 / 2 * (t + 2 * δ) = t + δ by ring] at y
  linarith

/-- Annealing step using only `ε/2`-approximate optimizers (no attainment required). -/
theorem hstep_of_deg {L : Type*} [ValLat L] [OrderBot L] [PseudoMetricSpace L]
    {D : Deg L ℝ} {E : ℕ → Deg L ℝ}
    (hcallD : ∀ t, D.slope.call t = D.H t)
    (hcallE : ∀ i t, (E i).slope.call t = (E i).H t)
    (hmassD : D.slope.mass = (E 0).slope.mass)
    (hmassE : ∀ i, (E i).slope.mass = D.slope.mass)
    (hmomE : ∀ i, (E i).slope.moment = D.slope.moment)
    (hsup : ∀ ⦃x y⦄, D.Reg x → D.Reg y → D.Reg (x ⊔ y))
    (hinf : ∀ ⦃x y⦄, D.Reg x → D.Reg y → D.Reg (x ⊓ y))
    (hsm : ∀ ⦃x y⦄, D.Reg x → D.Reg y → D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y))
    (hreg : ∀ i x, (E i).Reg x ↔ D.Reg x)
    (hbddD : ∀ t, BddAbove (D.score t '' {x | D.Reg x}))
    (hbddE : ∀ i t, BddAbove ((E i).score t '' {x | (E i).Reg x}))
    (hneD : ∃ x, D.Reg x)
    (hdist : ∀ x y : L, dist x y = d1 x y)
    (g : ℕ → L → ℝ) (diff : ∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x)
    (nn : ∀ i x, D.Reg x → 0 ≤ g i x)
    {δ : ℝ} (lip : ∀ i x y, D.Reg x → D.Reg y → |g i x - g i y| ≤ δ * dist x y)
    (fresh : ∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) :
    HStep δ D.slope (fun i => (E i).slope) where
  mass := hmassE
  moment := hmomE
  lower i t := by
    have hneD' : {x | D.Reg x}.Nonempty := hneD
    rw [hcallD, hcallE]
    refine csSup_le (hneD'.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_trans ?_ (le_csSup (hbddE i t) ⟨x, (hreg i x).mpr hx, rfl⟩)
    unfold Deg.score; linarith [nn i x hx, diff i x hx]
  upper t ε hε := by
    have hneD' : {x | D.Reg x}.Nonempty := hneD
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup (hneD'.image (D.score t))
      (sub_lt_self (D.H t) (half_pos hε))
    filter_upwards [(fresh x hx).eventually (ge_mem_nhds (half_pos hε))] with i hi
    rw [hcallE, hcallD, hcallD]
    refine csSup_le ((hneD'.mono fun z hz => (hreg i z).mpr hz).image ((E i).score t)) ?_
    rintro _ ⟨y, hy, rfl⟩
    have y' := (hreg i y).mp hy
    have l := (abs_le.mp (lip i x y hx y')).1
    rw [hdist, d1_eq_sub] at l
    have v := hsm hx y'
    have m := midpoint_call D.slope t δ
    rw [hcallD, hcallD, hcallD, hcallD, hcallD] at m
    have a : D.score (t - δ) (x ⊔ y) ≤ D.H (t - δ) :=
      le_csSup (hbddD (t - δ)) ⟨x ⊔ y, hsup hx y', rfl⟩
    have b : D.score (t + δ) (x ⊓ y) ≤ D.H (t + δ) :=
      le_csSup (hbddD (t + δ)) ⟨x ⊓ y, hinf hx y', rfl⟩
    have lv := len_val x y
    have htlv : t * len (x ⊓ y) + t * len (x ⊔ y) = t * len x + t * len y := by
      rw [← mul_add, ← mul_add, lv]
    unfold Deg.score at a b hx_gt ⊢
    change g i x ≤ ε / 2 at hi
    linarith [diff i y y', htlv]

def hpaths : ℕ → Filter (List ℕ)
  | 0 => pure []
  | k + 1 => (hpaths k).bind fun l => atTop.map fun i => i :: l

def hschedule : Filter (List ℕ) := atTop.bind hpaths

theorem eventually_length (k : ℕ) : ∀ᶠ l in hpaths k, l.length = k := by
  induction k with
  | zero => simp [hpaths]
  | succ k ih => simpa only [hpaths, eventually_bind, eventually_map,
      List.length_cons, Nat.succ.injEq, eventually_const] using ih

private lemma bind_nb {α β : Type*} (f : Filter α) (g : α → Filter β)
    [f.NeBot] (h : ∀ a, (g a).NeBot) : (f.bind g).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro hn
  obtain ⟨a, ha⟩ := (eventually_bind.mp hn).exists
  have := h a
  obtain ⟨_, hb⟩ := ha.exists
  exact hb trivial

instance (k : ℕ) : (hpaths k).NeBot := by
  induction k with
  | zero => rw [hpaths]; infer_instance
  | succ k ih => rw [hpaths]; exact bind_nb _ _ fun _ => inferInstance

instance : hschedule.NeBot := bind_nb _ _ fun _ => inferInstance

lemma hschedule_length_pos : ∀ᶠ l in hschedule, 0 < l.length := by
  rw [hschedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (eventually_length N).mono fun _ h => h.symm ▸ hn

structure HProcess (a : SLaw) (f : ℕ → List ℕ → SLaw) (C : ℝ) : Prop where
  start : ∀ ⦃N⦄, 0 < N → f N [] = a
  step : ∀ ⦃N : ℕ⦄ ⦃l : List ℕ⦄, l.length < N → HStep (C / N) (f N l) (fun i => f N (i :: l))

namespace HProcess

variable {a : SLaw} {f : ℕ → List ℕ → SLaw} {C : ℝ}

theorem invariant (p : HProcess a f C) {N : ℕ} (hn : 0 < N) {l : List ℕ} (le : l.length ≤ N) :
    (f N l).mass = a.mass ∧ (f N l).moment = a.moment ∧ ∀ t, a.call t ≤ (f N l).call t := by
  induction l with
  | nil => rw [p.start hn]; exact ⟨rfl, rfl, fun _ => le_rfl⟩
  | cons i l ih =>
    have lt : l.length < N := le
    obtain ⟨m, n, h⟩ := ih lt.le
    have s := p.step lt
    exact ⟨(s.mass i).trans m, (s.moment i).trans n, fun t => (h t).trans (s.lower i t)⟩

private lemma quadratic (p : HProcess a f C) {N : ℕ} (hn : 0 < N) {M t₀ b : ℝ}
    (h : ∀ t, a.call t ≤ b + M * (t - t₀) ^ 2)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∀ᶠ l in hpaths k, (f N l).call t ≤
      b + M * (t - t₀) ^ 2 + k * (4 * M * (C / N) ^ 2 + 1 / (N : ℝ) ^ 2) := by
  induction k generalizing t with
  | zero => simpa [hpaths, p.start hn] using h t
  | succ k ih =>
    have lt : k < N := hk
    rw [hpaths, eventually_bind]
    filter_upwards [ih lt.le (t - 2 * (C / N)), ih lt.le (t + 2 * (C / N)), eventually_length k]
      with l hl hr len
    have s := p.step (show l.length < N by omega)
    rw [eventually_map]
    filter_upwards [s.upper t (show 0 < 1 / (N : ℝ) ^ 2 by positivity)] with i hi
    push_cast; linarith

private lemma error (p : HProcess a f C) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃N : ℕ⦄, 0 < N → ∀ᶠ l in hpaths N, (f N l).call t ≤ a.call t + ε + K / N := by
  let M := a.mass ^ 2 / (4 * ε)
  have h : ∀ s, a.call s ≤ a.call t + ε + M * (s - t) ^ 2 := fun s => by
    have g : a.mass * |s - t| ≤ ε + M * |s - t| ^ 2 := by
      unfold M; field_simp; nlinarith [sq_nonneg (2 * ε - a.mass * |s - t|)]
    rw [sq_abs] at g
    linarith [(abs_le.mp (slaw_call_lip a s t)).2]
  refine ⟨4 * M * C ^ 2 + 1, fun N hn => ?_⟩
  filter_upwards [p.quadratic hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]; field_simp; ring

theorem limit_call (p : HProcess a f C) (t : ℝ) :
    Tendsto (fun l : List ℕ => (f l.length l).call t) hschedule (𝓝 (a.call t)) := by
  rw [tendsto_order]
  refine ⟨fun x hx => hschedule_length_pos.mono fun _ hp =>
    hx.trans_le ((p.invariant hp le_rfl).2.2 t), fun x hx => ?_⟩
  have hε : 0 < (x - a.call t) / 2 := by linarith
  obtain ⟨K, hK⟩ := p.error t hε
  rw [hschedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds hε)] with N hn hN
  filter_upwards [hK hn, eventually_length N] with l hl len
  rw [len]; exact hl.trans_lt (by change K / (N : ℝ) < _ at hN; linarith)

theorem eventually_mass (p : HProcess a f C) : ∀ᶠ l : List ℕ in hschedule, (f l.length l).mass = a.mass :=
  hschedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).1

theorem eventually_moment (p : HProcess a f C) : ∀ᶠ l : List ℕ in hschedule, (f l.length l).moment = a.moment :=
  hschedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).2.1

theorem eventually_call_ge (p : HProcess a f C) : ∀ᶠ l : List ℕ in hschedule, ∀ t, a.call t ≤ (f l.length l).call t :=
  hschedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).2.2

end HProcess

end HeatAnneal

end Conjectures.Bsd.TiltFresh.HeatH
