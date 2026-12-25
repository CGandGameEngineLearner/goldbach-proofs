import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1 MeasureTheory

theorem Conjectures.Bsd.WavefC09SkyLayerEnergy : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ (p q r : Conjectures.Bsd.LowerWaveFV1.Packet) {w : ℝ}, p.profile G ≤ q.profile G → q.profile G ≤ r.profile G → (r.profile G).mass < w → (S.layer w (p.profile G) (r.profile G)).real Set.univ = (S.layer w (p.profile G) (q.profile G)).real Set.univ + (S.layer w (q.profile G) (r.profile G)).real Set.univ ∧ MeasureTheory.integral (S.layer w (p.profile G) (r.profile G)) id = MeasureTheory.integral (S.layer w (p.profile G) (q.profile G)) id + MeasureTheory.integral (S.layer w (q.profile G) (r.profile G)) id ∧ (p.profile G).mass ≤ (q.profile G).mass ∧ (q.profile G).mass ≤ (r.profile G).mass) ∧ (∀ (p : Conjectures.Bsd.LowerWaveFV1.Packet) {t : ℝ}, 0 < t → (a : ℝ) * ‖p.q‖ ^ 2 / t ≤ S.energy p t / t ∧ S.energy p t / t ≤ ((a : ℝ) * ‖p.q‖ ^ 2 + S.C * p.δ ^ 2) / t ∧ 0 ≤ S.energy p t)) := by
  intro G a S hS
  constructor
  · intro p q r w hpq hqr hr
    have reg := Sky.Basic.regular_profile (S := S)
    obtain ⟨_, mqr, _, iqr⟩ := Sky.Basic.layer_law (reg q) (reg r) hqr hr
    have qr : (q.profile G).mass ≤ (r.profile G).mass :=
      sub_nonneg.mp (mqr ▸ measureReal_nonneg)
    obtain ⟨_, mpq, _, ipq⟩ := Sky.Basic.layer_law (reg p) (reg q) hpq (qr.trans_lt hr)
    obtain ⟨_, mpr, _, ipr⟩ := Sky.Basic.layer_law (reg p) (reg r) (hpq.trans hqr) hr
    refine ⟨?_, ?_, sub_nonneg.mp (mpq ▸ measureReal_nonneg), qr⟩
    · rw [mpr, mpq, mqr, add_comm, sub_add_sub_cancel]
    · unfold id
      rw [ipr, ipq, iqr, add_comm, sub_add_sub_cancel]
  · intro p t ht
    obtain ⟨lo, hi⟩ := Sky.Basic.energy_est (S := S) p ht
    have h := sub_nonneg.mp lo
    exact ⟨div_le_div_of_nonneg_right h ht.le,
      div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp hi) ht.le,
      (mul_nonneg (Nat.cast_nonneg a) (sq_nonneg _)).trans h⟩
