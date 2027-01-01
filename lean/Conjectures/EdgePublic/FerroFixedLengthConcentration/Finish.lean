import Conjectures.EdgePublic.FerroFixedLengthConcentration.FinishCenter

noncomputable section
namespace FTOD.FLC
open Finset Equiv Filter Press FixedClock.Final
open scoped Classical Topology
namespace Closing

variable {l : ℕ} {k : ℕ} {β ε d t b : ℝ}

lemma absorb {u : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ l in atTop, 4 * decay u l ≤ ε ∧ 4 * decay u l ≤ decay (u/2) l := by
  have hd := decay_lim (half_pos hu)
  have hh := decay_lim hu
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with l hl hk
  constructor
  · linarith only [show decay u l < ε/4 from hl]
  conv_lhs => rw [show u = u/2+u/2 by ring,decay_add]
  linarith only [mul_le_mul_of_nonneg_right (show decay (u/2) l ≤ 1/4 from hk.le)
    (decay_pos (u/2) l).le]

end Closing

theorem result (k : ℕ) (cost : Cost k) {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      let p := av l β (fun σ => long k σ 0)
      av l β (fun σ => if ε*(V l:ℝ) < |∑ x, a x * (long k σ x - p)| then 1 else 0) ≤
        Real.exp (-c*V l) := by
  let q := ε/8
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨u,hu,hlim⟩ := Closing.limit_tail cost hb hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.and (Closing.absorb hu hq))
  refine ⟨u/2,N,half_pos hu,?_⟩
  intro l hl a ha
  obtain ⟨⟨c,hc⟩,h₀,h₁⟩ := hN l hl
  have hp := hc a ha
  have h := av_mono hb (Closing.transfer hb hq a c ha (hp.trans h₀))
  rw [show 8*q = ε by unfold q;ring] at h
  exact h.trans (hp.trans h₁)

end FTOD.FLC
