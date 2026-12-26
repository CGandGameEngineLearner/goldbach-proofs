import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Cut

/-
Block assembly, Waste.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Waste.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Price and size of the discarded contributions
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}

/-- Pay at far terminals in L-scaled units -/
lemma pay_far {f : (c.Tick → c.Socket) → ℚ} {a b : ℝ}
    (h : PaidV3 (s.farView π) f a) (le : a ≤ s.L * b) :
    PaidV3 (c.socketView π) f b := by
  have pos : (0 : ℝ) < s.L := by exact_mod_cast s.L_pos
  have h' := h.place 0 _ (inv_pos.mpr pos)
  refine (h'.weaker ?_).mono ((inv_mul_le_iff₀ pos).mpr le)
  rintro _ _ _ rel _ rfl _ rfl
  simpa [inv_smul_smul₀ pos.ne'] using rel

def discount (c : Scale) := c.E / c.r ^ shield 40

lemma Stage.grids_volume (s : Stage c) :
    Nat.card s.Grid * (s.cells * s.src.volume) = s.src.U := by
  rw [← mul_assoc, ← s.card_pos, s.grid_card, s.src.vol_full]

lemma Stage.grids_B (s : Stage c) :
    Nat.card s.Grid * (s.cells * s.src.B) = c.E := by
  rw [← mul_assoc, ← s.card_pos, s.grid_card, Level.B, ← mul_assoc, s.src.count_full, c.E_eq]

lemma Stage.discount_le (s : Stage c) : s.L * discount c ≤ s.src.U := by
  rw [discount, shield_eq, c.exp_saved 40 (by decide), s.dist_pow, ← pow_add,
    s.src.U_pow]
  apply expLe
  have := s.factor_log
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Stage.distanceBits Stage.portsBits Level.uLog eLog
  omega

lemma Level.saving_le (l : Level c) : 4 * l.cap ≤ savingBits c := by
  change 2 ^ 2 * l.cap ≤ _
  rw [l.cap_pow, ← pow_add, savingBits, shield_eq, c.e_pow, c.s_eq,
    ← pow_mul, ← pow_add]
  apply expLe
  have := l.bands.g_max
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.uLog
  omega

lemma Level.gap_le (l : Level c) :
    savingGap c + 8 * c.k * l.bits ≤ discount c := by
  rw [savingGap, discount, shield_eq, shield_eq, c.exp_saved _ (by decide),
    c.exp_saved _ (by decide)]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 c.factor_k)) _).trans ?_
  rw [l.bits_pow, mul_assoc 8, ← pow_add, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have := l.bands.g_max
  unfold eLog boxLog Level.bitsLog
  exact expAdd le_rfl le_rfl (by omega) (by omega)

lemma tick_bound {k : s.Total} (pass : s.Pass k) : ticks k.meter ≤ 4 * s.cutLine := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pass i j
  refine h.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  omega

/-- Discount for waste: summed grid quotes save enough because the heavy room term
dominates capped meter contribution and base overhead -/
lemma waste_bound {k : s.Total} (waste : s.Waste k) :
    ↑(Nat.card s.Grid * s.gridBase) + fee c s.dst.hop k ≤
      s.L * (c.fullPrice - (discount c : ℝ)) := by
  have e : Nat.card s.Grid * s.gridBase =
      s.L * c.fullPrice + (512 * radixExtra * s.src.U) := by
    rw [Stage.gridBase, mul_add]
    rw [fullPrice, ← s.grids_B, ← s.grids_volume]
    ring
  have heavy : s.roomLine < k.room.val * s.dst.hop := lt_of_not_ge waste.2
  have h : 512 * radixExtra * s.src.U + toll c * ticks k.meter + s.L * discount c
      ≤ k.room.val * s.dst.hop := by
    refine le_trans ?_ heavy.le
    have h := Nat.mul_le_mul_left (toll c) (tick_bound waste.1.1)
    rw [mul_left_comm (toll c) 4, toll, Stage.cutLine] at h
    have a := Nat.mul_div_le s.src.U c.r0
    have := s.discount_le
    unfold Stage.roomLine radixExtra toll
    rw [shield_eq, shield_eq]
    omega
  rw [e, Nat.cast_add, Nat.cast_mul, add_assoc, mul_sub, sub_eq_add_neg]
  apply add_le_add le_rfl
  rw [fee, ← add_sub_assoc, sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le]
  exact_mod_cast h

lemma shifted_size {x : ℚ} {i : ℤ} {a b : ℕ} (h : Coeff a x) (le : i.natAbs ≤ b) :
    |2 ^ i * x| ≤ 2 ^ (b + a) := by
  have pow : (2 : ℚ) ^ i ≤ 2 ^ b := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i), pow_add]
  exact mul_le_mul pow h.bound (abs_nonneg _) (by positivity)

namespace Spliced

variable (g : Spliced π s r)

lemma save (p : Ticket s.src r.key) (a : s.Report) (hw : s.Waste (s.total a)) :
    Saving π (s.dst.cap + s.totalMass) (discount c) (g.term p a) := by
  unfold term
  by_cases ok : p.ok
  · simp only [ite_eq_left ok]
    refine ⟨fun x =>
        shifted_size (g.product_coeff p a x) (total_exp_safe p _ hw.1),
      fun z => PaidV3.mul_left ?_ _⟩
    refine pay_far ?_ (waste_bound hw)
    rw [Stage.total, ← sum_quote]
    exact PaidV3.prod (fun i => g.price (a i) (fun j => p.cmd (s.cell (i, j))) z)
  · simp only [ite_eq_right ok]
    exact Saving.zero

/-- Combine the waste terms paying public mixing tax -/
lemma saving : Saving π (savingBits c) (savingGap c) (g.part s.Waste) := by
  have bits : Nat.clog 2 (Nat.card (s.Index r)) ≤ s.dst.bits := by
    exact (logBank _).trans (s.index_small r)
  unfold part
  apply Saving.sum (a := s.dst.cap + s.totalMass) (save := discount c)
  · intro i
    by_cases hw : s.Waste (s.total i.2)
    · simp only [ite_eq_left hw]
      exact g.save _ _ hw
    · simp only [ite_eq_right hw]
      exact Saving.zero
  · have := s.mass_cap
    have := s.dst.saving_le
    have := s.cap_up
    have := s.dst.bits_small
    have := s.dst.cap_big
    omega
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ bits) _).trans s.dst.gap_le

end Spliced
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
