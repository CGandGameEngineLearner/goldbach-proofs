import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Report

/-
Block assembly, Cut.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Cut.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Numeric errors of the global substitution
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

namespace Stage

variable {c : Scale} (s : Stage c)

lemma total_eq : s.totalMass = 2 ^ 60 * s.src.U * c.r0 ^ shield 10000000 := by
  rw [totalMass, gridMass, shield_eq, Level.mass, ← s.src.vol_full, ← s.grid_card, s.card_pos]
  ring

lemma mass_cap : s.totalMass ≤ s.src.cap := by
  rw [s.total_eq, s.src.U_pow, c.r0_eq, shield_eq, ← pow_mul, ← pow_add, ← pow_add, s.src.cap_pow]
  apply expLe
  have := c.levels.m
  have := c.levels.r0
  omega

lemma cut_eq : s.cutLine = 2 ^ (s.src.uLog - c.R0) := by
  rw [cutLine, s.src.U_pow, c.r0_eq]
  apply expDiv
  have := s.src.bands.g_min
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.uLog
  omega

lemma cut_space :
    32 * s.src.cap + s.totalMass ≤ c.r0 ^ shield 500000000 * (s.cutLine + 1) := by
  refine (show 32 * s.src.cap + s.totalMass ≤ 2 ^ 6 * s.src.cap from
    by have := s.mass_cap; omega).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  rw [s.src.cap_pow, ← pow_add, c.r0_eq, s.cut_eq, shield_eq, ← pow_mul, ← pow_add]
  apply expLe
  have := c.levels.m
  have := c.levels.r0
  omega

lemma report_cap : Nat.clog 2 (Nat.card s.Report) ≤ s.src.cap :=
  (logBank s.Report).trans (s.width_report.trans
    ((Tpow c (by decide : 2 ≤ 100)).trans (s.src.bits_big.trans
      (s.src.bits_small.trans s.src.cap_big))))

end Stage

namespace Spliced
variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}
  (g : Spliced π s r) (p : Ticket s.src r.key)

/-- Guess bits pay for unscaled coefficient size -/
lemma product_coeff (a : s.Report) (x : Tape c) :
    Coeff s.totalMass (g.product p a x) := by
  have n : Nat.clog 2 (Nat.card g.bank.α) + 0 ≤ s.gridMass := by
    rw [add_zero]
    exact (logBank _).trans g.small
  have h (d : s.Descriptor) (y : s.GridInput r) : Coeff s.gridMass (g.coeff d y) := by
    rw [g.spec]
    exact Coeff.sum (fun _ => weight_coeff _) n
  refine (Coeff.prod (fun i => h (a i) (fun j => (p.cmd (s.cell (i, j))).frame x))).mono ?_
  simp [Stage.totalMass, Nat.card_eq_fintype_card]

lemma product_contract (x : Tape c) :
    Contract c s.totalMass s.total (fun a => g.product p a x)
      (∏ b, r.block ((p.cmd b).frame x)) := by
  rw [← s.cell.prod_comp (fun b => r.block ((p.cmd b).frame x)), Fintype.prod_prod_type]
  exact Contract.pi (fun i => g.contract (fun j => (p.cmd (s.cell (i, j))).frame x))

/-- Cut meters by `Twin`, then independently drop terms with extreme exponent
(`NearV3.far`). -/
lemma safe_cut (x : Tape c) :
    NearV3 (16 * s.src.cap)
      (∏ b, r.block ((p.cmd b).frame x))
      (∑ a, if s.Safe (s.total a) then 2 ^ (s.total a).exp.val * g.product p a x else 0) := by
  let z := 32 * s.src.cap
  let z' := 128 * s.src.cap
  have con := g.product_contract p x
  rw [← con.total]
  have hp := s.src.u_pos
  refine (con.balance.cut (z := z) s.cutLine s.cut_space).trans (n := z) ?_
    (lt_min (by unfold z; omega) (by unfold z; omega))
  refine NearV3.sum (m := z') (fun a => ?_) (by
    have := s.report_cap
    unfold z z'
    omega)
  split
  next pass =>
    by_cases safe : s.Safe (s.total a)
    · simp only [ite_eq_left safe]
      exact NearV3.refl _
    · rw [ite_eq_right safe]
      have h : s.clipLine ≤ (s.total a).exp.val.natAbs :=
        (lt_of_not_ge (fun e => safe ⟨pass, e⟩)).le
      exact NearV3.far _ (g.product_coeff p a x) (by
        have := s.mass_cap
        unfold Stage.clipLine at h
        unfold z'
        omega)
  next pass =>
    simp only [ite_eq_right (show ¬ s.Safe (s.total a) from fun h => pass h.1)]
    exact NearV3.refl _

lemma ticket_cut (x : Tape c) :
    NearV3 (4 * s.src.cap)
      (r.term p x)
      (∑ a, if s.Safe (s.total a) then g.term p a x else 0) := by
  unfold term Rep.term
  split
  next ok =>
    simp only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    simp_rw [← mul_ite_zero (a := (2 : ℚ) ^ p.exp.val), ← Finset.mul_sum]
    exact (g.safe_cut p x).shift _ (by have := p.exp.bound; omega)
  next ok =>
    simp only [ite_self, Finset.sum_const_zero]
    exact NearV3.refl _

/-- Summing over the public, safe terms approximate old evaluation -/
lemma near (x : Tape c) :
    NearV3 s.src.U (r.eval x) (g.part s.Keep x + g.part s.Waste x) := by
  rw [← g.splitSafe, part, Fintype.sum_prod_type]
  exact NearV3.sum (fun i => g.ticket_cut (r.issue i) x) (by
    have h := (logBank _).trans (r.small.trans s.src.bits_small)
    have := s.src.cap_big
    omega)

end Spliced
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
