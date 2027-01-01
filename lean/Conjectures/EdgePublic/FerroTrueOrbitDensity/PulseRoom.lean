import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseRoute
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulsePaths

noncomputable section
namespace FTOD.Pulse
open Filter Finset
open scoped Matrix.Norms.L2Operator Classical Topology

variable {r : ℕ} {g τ s b : ℝ} {T : Op (Loc r)} {M : Fam r}

set_option synthInstance.maxHeartbeats 100000 in
theorem signed_law (g a : ℝ) (p : Pair r) :
    Law (a • left p) 0 (a • sw p) g := by
  simpa only [mul_zero] using (law_left p g).shrink a

set_option synthInstance.maxHeartbeats 100000 in
theorem cut_law (g : ℝ) (h : Law T 0 M g) :
    Law (ad g - T) 1 (hh r g + -M) g := by
  rw [sub_eq_add_neg (ad g (r := r)) T]
  apply law_perturb
  simpa only [neg_zero] using h.reverse

theorem add_law (g : ℝ) (h : Law T 0 M g) (p : Pair r) :
    Law (ad g - T + left p) 1 (hh r g + -M + sw p) g := by
  simpa only [add_zero] using (cut_law g h).link (law_left p g)

theorem trial_short (h : Law T 0 M g) (ha : Allowed g M)
    (hs : 0 ≤ s) (hm : Mild g s) (ht : s < τ) :
    Trial (Controls r g τ) (initial r g s) 1 (rise unitSeq 1 (ad g + T)) := by
  have he := (start_track r hm).link (k := 1) (by decide) (law_perturb g h)
  apply he.trial (initial_one r hm)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr ht))] with z hz hv
  have hp : 0 < z := hz
  have hu : z < τ-s := hv
  simp only [pow_one,mul_one]
  exact ⟨(Route.free r g hs).next hp.le ha,by linarith⟩

theorem small_duration (ht : s < τ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ s+z^2 ≤ τ ∧ z^5 ≤ z^2 * (1/2) := by
  have he : Tendsto (fun z : ℝ => s+z^2) (𝓝[>] 0) (𝓝 s) := by
    have hu := ((continuous_const (y := s)).add (continuous_id.pow 2)).continuousAt (x := 0)
    simpa [Pi.add_def,Pi.pow_def] using hu.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,he.eventually (ge_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with z hz hτ he'
  have hp : 0 < z := hz
  have hh : z ≤ 1/2 := (show z < 1/2 from he').le
  refine ⟨hp,hτ,?_⟩
  rw [show z^5 = z^2*z^3 by ring]
  exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one hp.le (by linarith : z ≤ 1) (by decide :
    (3:ℕ) ≠ 0)).trans hh) (sq_nonneg _)

theorem trial_plain (h : Law T 0 M g) (ha : Allowed g M) (hb : Allowed g (-M))
    (hs : 0 ≤ s) (hm : Mild g s) (ht : s < τ) :
    Trial (Controls r g τ) (initial r g s) 1 (plain (ad g) T) := by
  have h₁ := (start_track r hm).stretch (k := 2) (by decide) (law_perturb g h) (1/4)
  have h₂ := h₁.stretch (k := 2) (by decide) (cut_law g h) (1/2)
  have h₃ := h₂.stretch (k := 2) (by decide) (law_perturb g h) (1/4)
  apply h₃.trial (initial_one r hm)
  filter_upwards [small_duration ht] with z hz
  refine ⟨(((Route.free r g hs).next (by positivity) ha).next (by positivity) hb).next
    (by positivity) ha,?_⟩
  linarith [hz.2.1]

theorem trial_spike (h : Law T 0 M g) (ha : Allowed g M) (hb : Allowed g (-M))
    (p : Pair r) (hc : Allowed g (-M + sw p))
    (hs : 0 ≤ s) (hm : Mild g s) (ht : s < τ) :
    Trial (Controls r g τ) (initial r g s) 1 (spiked (ad g) T (left p)) := by
  have h₁ := (start_track r hm).stretch (k := 2) (by decide) (law_perturb g h) (1/4)
  have h₂ := h₁.link (k := 5) (by decide) (add_law g h p)
  have h₃ := h₂.link (k := 5) (by decide) (cut_law g h).reverse
  have h₄ := h₃.stretch (k := 2) (by decide) (cut_law g h) (1/2)
  have h₅ := h₄.stretch (k := 2) (by decide) (law_perturb g h) (1/4)
  obtain ⟨F,C,R,_,_,hf,hy⟩ := h₅
  have he : Jet (initial r g s) (spiked (ad g) T (left p)) (fun z => F z) := by
    apply hf.alter
    intro i hi
    apply rise_eq
    intro j _
    apply rise_eq
    intro k _
    rw [rise_five _ _ _ _ (by omega),show ad g - T + left p + -(ad g - T) = left p by abel]
    rfl
  refine ⟨fun z => F z,he,?_⟩
  filter_upwards [small_duration ht,hy] with z hz hu
  have hp := hz.1
  have ht' := hz.2.1
  have hj := hz.2.2
  have hA := (((((Route.free r g hs).next (s := z^2*(1/4)) (by positivity) ha).next
    (s := z^5) (by positivity) hc).next
    (s := -z^5 + z^2*(1/2)) (by linarith) hb).next (s := z^2*(1/4)) (by positivity) ha)
  refine ⟨_,_,hA,by linarith,fun l => ?_⟩
  rw [map_sub,initial_one r hm,hu.2 _ _,Subalgebra.coe_one,Pi.one_apply,mul_one,
    heat_neg,heat_add (hh r g + -M) (-(z^5)) (z^2*(1/2)),← mul_assoc _ (heat _ _) (heat _ _),
    ← add_assoc (hh r g) (-M) (sw p)]
  simp only [Pi.mul_apply]
  congr 4
  ring

end FTOD.Pulse

end

noncomputable section
namespace FTOD.Pulse
open Filter Finset
open scoped Matrix.Norms.L2Operator Classical Topology

structure Room (g a τ t : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ 1
  safe : a ≤ g
  t_pos : 0 < t
  fits : t ≤ τ
  small : t*(2*(24*|g|)*1) ≤ 1/2

variable {r : ℕ} {g τ s a t b : ℝ} {f : Box r →L[ℝ] ℝ}

theorem room_exists (hg : 0 < g) (hτ : 0 < τ) : ∃ a t, Room g a τ t := by
  let t := min τ (1/(100*g))
  refine ⟨min 1 g,t,lt_min zero_lt_one hg,min_le_left _ _,min_le_right _ _,
    lt_min hτ (by positivity),min_le_left _ _,?_⟩
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 100*g)).mp
    (show t ≤ 1/(100*g) from min_le_right _ _)
  rw [abs_of_pos hg]
  linarith

theorem Room.mild (w : Room g a τ t) (hs : s ∈ Set.Ioo 0 t) : Mild g s := by
  unfold Mild
  rw [abs_of_pos hs.1]
  exact (mul_le_mul_of_nonneg_right hs.2.le (by positivity)).trans w.small

theorem Room.window (w : Room g a τ t) (r : ℕ) :
    Window (Controls r g τ) (initial r g) 1 (ad g) t :=
  fixed_window r g (w.t_pos.le.trans w.fits) w.t_pos w.small

theorem Room.allowed (w : Room g a τ t) (z : Site r) (i : Fin 3) :
    Allowed g (a • sw (edge z i)) :=
  .inr (.inr ⟨z,i,a,(abs_of_pos w.a_pos).le.trans w.a_le,
      (abs_of_pos w.a_pos).le.trans w.safe,.inl rfl⟩)

theorem Room.cut (w : Room g a τ t) (z : Site r) (i : Fin 3) :
    Allowed g (-(a • sw (edge z i))) := by
  have he := abs_neg a |>.trans (abs_of_pos w.a_pos)
  exact .inr (.inr ⟨z,i,-a,he.le.trans w.a_le,he.le.trans w.safe,.inl (neg_smul _ _).symm⟩)

theorem Room.nonneg (w : Room g a τ t) (hp : Polar (Controls r g τ) f b)
    (q : Pair r) (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
    0 ≤ f (initial r g s (gen q)) := by
  have hu := trial_short (law_left q g) (.inr (.inl ⟨q,rfl⟩)) hs.1.le (w.mild hs)
    (hs.2.trans_le w.fits)
  simpa only [left_apply,mul_one] using single_positive hp hu (ad_one g)

set_option synthInstance.maxHeartbeats 100000 in
theorem Room.vanish (w : Room g a τ t) (hp : Polar (Controls r g τ) f b)
    (z : Site r) (i : Fin 3) :
    Vanish (initial r g) t f (gen (edge z i)) := by
  let p := edge z i
  have hn : Law (-(a • left p)) 0 (-(a • sw p)) g := by
    simpa only [neg_zero] using (signed_law g a p).reverse
  have he := single_signed (x := 1) (A := left p) (H := ad g) (h := initial r g)
    (t := t) w.a_pos hp
    (fun s hs => trial_short (signed_law g a p) (w.allowed z i) hs.1.le
      (w.mild hs) (hs.2.trans_le w.fits)) (fun s hs => by
      rw [sub_eq_add_neg (ad g (r := r)) (a • left p)]
      exact trial_short hn (w.cut z i) hs.1.le (w.mild hs) (hs.2.trans_le w.fits)) (ad_one _)
  rw [left_apply,mul_one] at he
  exact he

set_option synthInstance.maxHeartbeats 100000 in
theorem Room.localPulse (w : Room g a τ t) (z : Site r) (i : Fin 3) :
    Local (Controls r g τ) (initial r g) 1 (ad g) t (a • left (edge z i)) a := by
  let p := edge z i
  have hn : Law (-(a • left p)) 0 (-(a • sw p)) g := by
    simpa only [neg_zero] using (signed_law g a p).reverse
  exact ⟨w.a_pos,left_sq _ a,
    fun s hs => trial_plain (signed_law _ _ _) (w.allowed z i) (w.cut z i)
      hs.1.le (w.mild hs) (hs.2.trans_le w.fits),
    fun s hs => trial_plain hn (w.cut z i) (by rw [neg_neg];exact w.allowed z i)
      hs.1.le (w.mild hs) (hs.2.trans_le w.fits)⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem Room.turn (w : Room g a τ t) (hp : Polar (Controls r g τ) f b)
    (z : Site r) (i : Fin 3) (q : Pair r)
    (hq : Vanish (initial r g) t f (gen q)) :
    Vanish (initial r g) t f (gen (Pulse.turn (edge z i) q)) := by
  let p := edge z i
  have hn : Law (-(a • left p)) 0 (-(a • sw p)) g := by
    simpa only [neg_zero] using (signed_law g a p).reverse
  have hl := w.localPulse z i
  have h₀ := hl.center (w.window r) hp (by
    intro s hs
    rw [left_ad,map_smul,map_smul,smul_eq_mul,map_sum,map_sum]
    have hg := w.a_pos.trans_le w.safe
    apply mul_nonneg (by positivity)
    refine sum_nonneg fun j _ => ?_
    rw [map_sub,map_sub]
    have he := w.vanish hp (anchor p j) j.1 s hs
    exact sub_nonneg.mpr (he.le.trans (w.nonneg hp _ s hs)))
  have he := hl.propagate (B := left q) (C := left (Pulse.turn p q)) (w.window r) hp h₀
    (by rw [left_apply,mul_one]; exact hq) (left_conj p q a)
    (by rw [left_apply,mul_one];exact w.nonneg hp _)
    (fun s hs => trial_spike (signed_law g a p) (w.allowed z i) (w.cut z i) q (by
      have hneg := (abs_neg a).trans (abs_of_pos w.a_pos)
      exact .inr (.inr ⟨z,i,-a,hneg.le.trans w.a_le,hneg.le.trans w.safe,
        .inr ⟨q,by rw [neg_smul]⟩⟩)) hs.1.le (w.mild hs) (hs.2.trans_le w.fits))
    (fun s hs => trial_spike hn (w.cut z i) (by rw [neg_neg];exact w.allowed z i) q (by
      rw [neg_neg]
      have ha := abs_of_pos w.a_pos
      exact .inr (.inr ⟨z,i,a,ha.le.trans w.a_le,ha.le.trans w.safe,.inr ⟨q,rfl⟩⟩))
      hs.1.le (w.mild hs) (hs.2.trans_le w.fits))
  rw [left_apply,mul_one] at he
  exact he


theorem Room.nonneg_start (w : Room g a τ t) (hp : Polar (Controls r g τ) f b) (q : Pair r) :
    0 ≤ f (embed r (gen q)) := by
  have hc := (f.continuous.continuousAt.comp ((w.window r).cont (gen q))).tendsto
  rw [← initial_zero r g]
  apply ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds w.t_pos)] with s hs hs'
  exact w.nonneg hp q _ ⟨hs,hs'⟩

theorem vanish_sym (q : Pair r) (h : Vanish (initial r g) t f (gen q)) :
    Vanish (initial r g) t f (gen (q.2,q.1)) := by
  have he : gen (q.2,q.1) = gen q := by
    apply Subtype.ext
    change sw _ = sw q
    funext i
    exact congrArg FSM.T (Equiv.swap_comm (q.2 i) (q.1 i))
  rwa [he]

end FTOD.Pulse

end

noncomputable section
namespace FTOD.Pulse
open Finset
open scoped Matrix.Norms.L2Operator Classical

variable {r : ℕ} {g τ ε : ℝ}

theorem reachable (r : ℕ) (hg : 0 < g) (hτ : 0 < τ) :
    Reach (Controls r g τ) (target r) := by
  obtain ⟨a,t,w⟩ := room_exists hg hτ
  intro f b hp
  apply vanish_block f (fun q => Vanish (initial r g) t f (gen q)) (w.vanish hp)
    (w.turn hp) _ (fun q h => vanish_sym q h) (w.nonneg_start hp)
  intro q h
  have he := h.start (w.window r)
  rwa [initial_zero] at he

theorem pulse_mixture (r : ℕ) (hg : 0 < g) (hτ : 0 < τ) (he : 0 < ε) :
    Nonempty (Mixture (Controls r g τ) (target r) ε) :=
  randomize (idle_ok r g hτ.le) (reachable r hg hτ) he

namespace Mixture

variable (d : Mixture (Controls r g τ) (target r) ε)

def increment (l : ℕ) (i : d.ι) := read r l (d.u i)

def goal (l : ℕ) := (-(d.δ / (V r:ℝ))) • spinK (boxSites r (r+l))

theorem bias_at (l : ℕ) :
    letI := d.index
    ‖(∑ i, d.w i • d.increment l i) - d.goal l‖ < d.δ * ε := by
  let _ := d.index
  have he := (read_norm ((∑ i, d.w i • d.u i) - d.δ • target r) l).trans_lt d.bias
  rw [map_sub,map_sum,map_smul,read_target,smul_smul] at he
  simp only [map_smul] at he
  rw [show d.δ * -(1 / (V r:ℝ)) = -(d.δ / (V r:ℝ)) by ring] at he
  exact he

theorem loss_at (l : ℕ) :
    letI := d.index
    (∑ i, d.w i * ‖d.increment l i‖^2) < d.δ * ε := by
  let _ := d.index
  refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) d.loss
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (read_norm _ l) 2) (d.nn i)

theorem realization (i : d.ι) :
    ∃ t U, Route r g t U ∧ t ≤ τ ∧ ∀ l,
      d.increment l i = U l * heat (-t) (hh r g) l - 1 :=
  d.valid i

end Mixture
end FTOD.Pulse

end
