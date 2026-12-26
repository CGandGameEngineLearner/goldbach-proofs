import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Finish

/-
Signed block sums and their circuit size.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Aggregate.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Summing scores
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {m p : ℕ} {I : Type} [Fintype I]

lemma sum_le_max (f : I → Fin (p + 1)) :
    ∑ i, (f i).val ≤ Nat.card I * p := by
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Nat.le_of_lt_succ (f i).isLt)

/-- Sum all fields, increasing upper bounds accordingly. -/
def aggregate (s : I → Score m p) :
    Score (Nat.card I * m) (Nat.card I * p) where
  exp := ⟨∑ i, (s i).exp.val, by
    apply (Int.natAbs_sum_le ..).trans
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) fun i _ => (s i).exp.bound⟩
  room := ⟨∑ i, (s i).room.val, Nat.lt_succ_of_le (sum_le_max _)⟩
  log a b := ⟨∑ i, ((s i).log a b).val, Nat.lt_succ_of_le (sum_le_max _)⟩

/-- Offset representation and finite sums as in our Stamp proof, commit
a169238b6fde2df1ad6e5f00c33be9e9ab2da245, here at the exact product capacity. -/
lemma aggregate_signed (s : I → Score m p) :
    ∑ i, (Signed.equiv m (s i).exp).val =
      (Signed.equiv (Nat.card I * m) (aggregate s).exp).val := by
  have each (i : I) : ((Signed.equiv m (s i).exp).val : ℤ) = (s i).exp.val + m := by
    have := (s i).exp.bound
    simp only [Signed.equiv, Equiv.coe_fn_mk]
    omega
  have sum : ((∑ i, (Signed.equiv m (s i).exp).val : ℕ) : ℤ) =
      (aggregate s).exp.val + ↑(Nat.card I * m) := by
    rw [Nat.cast_sum]
    simp only [each, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, Nat.card_eq_fintype_card, aggregate]
  change _ = ((aggregate s).exp.val + ↑(Nat.card I * m)).toNat
  omega

lemma product_short {a b n : ℕ} (h : 1 + Nat.clog 2 a + Nat.clog 2 b < n) :
    2 * (a * b) < 2 ^ n := by
  have hle := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) a)
    (Nat.le_pow_clog (by decide : 1 < 2) b)
  refine (Nat.mul_le_mul_left 2 hle).trans_lt ?_
  rw [← pow_add, mul_comm, ← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma sumFinFree {σ : Type} {D : Deck σ} {n b : ℕ} {z : σ → Fin (b + 1)}
    (f : σ → I → ℕ) (h : ∀ i, Cost D (fun s => f s i) 0)
    (e : ∀ s, ∑ i, f s i = (z s).val) (hb : b < 2 ^ n) :
    Cost D z (Nat.card I * (16 * n)) := by
  have a : Cost D (fun s => ∑ i, f s i) (Nat.card I * (16 * n)) := by
    simpa only [Finset.sum_const_zero, Finset.card_univ, zero_add, Nat.card_eq_fintype_card]
      using Cost.sumBound Finset.univ n (f := f) (ks := fun _ => 0) (fun i _ => h i)
        (fun s => (e s).le.trans_lt ((z s).is_le.trans_lt hb))
  have g : Cost D (fun s => (z s).val) (Nat.card I * (16 * n)) := a.congr e
  exact RadixWire.Cost.fin (fun s => (z s).isLt) g

lemma aggregate_gates :
    Gates (aggregate (m := m) (p := p) (I := I))
      (2 ^ shield 80 * (1 + Nat.card I) *
        (1 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p)) := by
  let D := Deck.own (I → Score m p)
  let n := 2 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p
  let C := Nat.card I * (16 * n)
  have b : 2 * (Nat.card I * m) < 2 ^ n := product_short (by unfold n; omega)
  have c : Nat.card I * p < 2 ^ n := by
    have := product_short (a := Nat.card I) (b := p) (n := n) (by unfold n; omega)
    omega
  have field (i : I) : Cost D (fun s => scoreEquiv m p (s i)) 0 :=
    (Cost.own (I → Score m p)).eval i
  have e : Cost D (fun s => Signed.equiv (Nat.card I * m) (aggregate s).exp) C := by
    apply sumFinFree (fun s i => (Signed.equiv m (s i).exp).val) _ aggregate_signed b
    intro i
    have h : Cost D (fun s => Signed.equiv m (s i).exp) 0 := (field i).fst
    exact h.map (RadixWire.Gates.fin_val _)
  have r : Cost D (fun s => (aggregate s).room) C := by
    apply sumFinFree (fun s i => (s i).room.val) _ (fun _ => rfl) c
    intro i
    exact (field i).snd.fst.map (RadixWire.Gates.fin_val _)
  have v : Cost D (fun s => (aggregate s).log) (Nat.card Bool * (Nat.card Bool * C)) := by
    apply Cost.piConst
    intro i
    apply Cost.piConst
    intro j
    apply sumFinFree (fun s k => ((s k).log i j).val) _ (fun _ => rfl)
      (by omega : Nat.card I * m < 2 ^ n)
    intro k
    exact (((field k).snd.snd.eval i).eval j).map (RadixWire.Gates.fin_val _)
  refine (e.pair (r.pair v)).le ?_
  rw [show Nat.card Bool = 2 by simp, shield_eq, mul_assoc (2 ^ 80)]
  let h := 1 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p
  have aux : C ≤ 32 * ((1 + Nat.card I) * h) := by
    rw [mul_left_comm 32]
    exact Nat.mul_le_mul (by omega) (by unfold n h; omega)
  change _ ≤ 2 ^ 80 * ((1 + Nat.card I) * h)
  omega

lemma aggregate_power (s : I → Score m p) :
    (2 : ℚ) ^ (aggregate s).exp.val = ∏ i, (2 : ℚ) ^ (s i).exp.val := by
  change (2 : ℚ) ^ (∑ i, (s i).exp.val) = _
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]

lemma aggregate_room (s : I → Score m p) :
    (aggregate s).room.val = ∑ i, (s i).room.val := rfl

lemma aggregate_meter (s : I → Score m p) :
    (aggregate s).meter = ∑ i, (s i).meter := by
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

lemma aggregate_ticks (s : I → Score m p) :
    ticks (aggregate s).meter = ∑ i, ticks (s i).meter := by
  simp only [aggregate_meter, ticks, Finset.sum_apply]
  rw [Finset.sum_comm (γ := I)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Score-dependent part of the quotation -/
def fee (c : Scale) (hop : ℕ) (s : Score m p) : ℝ :=
  (toll c : ℝ) * ticks s.meter - s.room.val * (hop : ℝ)

lemma aggregate_fee (c : Scale) (hop : ℕ) (s : I → Score m p) :
    fee c hop (aggregate s) = ∑ i, fee c hop (s i) := by
  simp only [fee, aggregate_ticks, aggregate_room, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma sum_quote (c : Scale) (hop : ℕ) (base : ℕ) (s : I → Score m p) :
    ∑ i, ((base : ℝ) + fee c hop (s i)) =
      ↑(Nat.card I * base) + fee c hop (aggregate s) := by
  rw [aggregate_fee, Finset.sum_add_distrib]
  simp [Nat.card_eq_fintype_card]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
