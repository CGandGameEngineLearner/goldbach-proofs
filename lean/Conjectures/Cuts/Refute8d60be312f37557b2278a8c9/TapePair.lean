import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Alphabet
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Press
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Scores2

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromTapePair

noncomputable section
namespace Conjectures.Bsd.BookModel.Print

open Filter Stamp Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft_const)
open scoped Classical Topology

private lemma pin_record_pair {C : Tariff ℚ} (na : ¬ C.arch) (P : Price Site C)
    (R : Type) [Fintype R] [Nonempty R] (v u w : Plane) (a b : ℝ) :
    Gen.pin P ((record ℚ R v a).move (· - w)) (record ℚ R u b) =
      ↑(a + b + width ({0, u, -w, v - w} : Finset Plane) * Real.log (Nat.card R) : ℝ) := by
  let sites : Finset Plane := {0, u, -w, v - w}
  have diag (i j : R) :
      (∑ᶠ k : R, (record ℚ R v a).T k i * (record ℚ R u b).T k j) =
        if i = j then 1 else 0 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_single i]
    · simp [record_T]
    · intro k hk
      simp [record_T, hk]
  calc
    _ = P.score ((View.copies sites (id : R → R)).map (cloud 1))
          (fun _ => a + b) (fun _ => 1) := by
      symm
      unfold Gen.pin
      refine P.sc_embed (fun i : R => (i, i)) ?_ ?_ ?_ ?_ ?_
      · intro i j h
        exact (Prod.mk.inj h).1
      · intro p i j
        refine forall_congr' fun q => forall_congr' fun _ => ?_
        change (q ∈ sites → i = j) ↔
          ((∀ t : Plane, t - w = q → (record ℚ R v a).view.rel t i j) ∧
            (record ℚ R u b).view.rel q i j)
        simp only [sites, Finset.mem_insert, Finset.mem_singleton, record_rel]
        constructor
        · intro h
          constructor
          · rintro t ht (rfl | rfl)
            · exact h (.inr (.inr (.inl (ht.symm.trans (zero_sub _)))))
            · exact h (.inr (.inr (.inr ht.symm)))
          · rintro (hq | hq)
            · exact h (.inl hq)
            · exact h (.inr (.inl hq))
        · rintro ⟨hl, hr⟩ (hq | hq | hq | hq)
          · exact hr (.inl hq)
          · exact hr (.inr hq)
          · exact hl 0 ((zero_sub _).trans hq.symm) (.inl rfl)
          · exact hl v hq.symm (.inr rfl)
      · intro i _
        change a + b = (0 + a) + (0 + b)
        simp only [zero_add]
      · intro i
        exact ((diag i i).trans (if_pos rfl)).symm
      · rintro ⟨i, j⟩ h
        have hij : i = j := by
          by_contra hne
          exact h ((diag i j).trans (if_neg hne))
        exact ⟨i, Prod.ext rfl hij⟩
    _ = _ := by
      have hs : sites.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
      rw [View.map_copies]
      change P.score (ghzView (sites.image (cloud 1)) R)
        (fun _ => a + b) (fun _ => 1) = _
      rw [P.ghz_score (hs.image (cloud 1)), Width.cloud_rule, C.c_nonarch na]
      simp only [abs_one, one_mul, add_zero, Tariff.scalar_one, zero_add, soft_const,
        Nat.card_eq_fintype_card, ← WithBot.coe_add]
      rfl

theorem Printer.Tested.tape_pair
    {I : Type 1} [Nonempty I] {S : Setup ℚ I} {D : Decor Empty}
    {s : Spec S} {F : Printer S D} {r : Ribbon s D}
    (ht : F.Tested r) (A : Rows I) {v u : I → Plane}
    (hv : Tendsto v S.u (𝓝 0)) (hu : Tendsto u S.u (𝓝 0))
    (s₁ s₂ : I → ℝ) {J : ℝ} (hJ : 0 < J) :
    (F.bare A).Q (F.tape A v s₁) (F.tape A u s₂) J =
      Money.ruler (U := s.u) J ↑(Money.mk s.u (fun t =>
        (width ({0, u t.1, (-J) • D.dir, v t.1 - J • D.dir} : Finset Plane) - J) *
          Real.log (Nat.card (A t.1)) + s₁ t.1 + s₂ t.1)) := by
  unfold Printer.tape
  rw [ht.bare (A := A) hJ (Near.record (K := ℚ) (A := A.carrier) hv s₁)
    (Near.record (K := ℚ) (A := A.carrier) hu s₂)]
  apply congrArg (Money.ruler (U := s.u) J)
  rw [simpleQ, Spec.rowPrice, Spec.mkMoney, ← map_neg, ← Money.bill_coe, ← Money.bill_add]
  refine Money.bill_of_coe ?_
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.neg_apply, pin_record_pair (S.na t.1) t.2 (A t.1), neg_smul,
    ← WithBot.coe_add, WithBot.coe_eq_coe]
  ring

end Conjectures.Bsd.BookModel.Print

end
end FromTapePair
