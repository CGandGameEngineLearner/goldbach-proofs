import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book020
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book022
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book025
import Mathlib.FieldTheory.Finiteness
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Stock Finset

section Run

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (L : Finset I) (a : I → ℝ) (Q : (I → ℕ) → Intervention I E) (budget : ℝ)

def Runs : ℕ → (I → ℕ) → ℝ → Prop
  | 0, z, v => v + total a z ≤ budget
  | k + 1, z, v => (Q z).take ≤ z ∧ ∀ j,
      Runs k ((Q z).next z j + Stock.copies L 1) (v + (Q z).cost j)

theorem Runs.plan {P : Intervention I E → Prop} (hp : ∀ z, P (Q z))
    (k : ℕ) (z : I → ℕ) (v : ℝ) (h : Runs L a Q budget k z v) :
    Plan a P budget k (z + Stock.copies L k) v := by
  induction k generalizing z v with
  | zero =>
    rw [show Stock.copies L 0 = 0 by ext i; simp [Stock.copies], add_zero]
    exact Plan.close h
  | succ k ih =>
    obtain ⟨hz, hn⟩ := h
    apply Plan.step (z := z + Stock.copies L (k + 1)) (Q z) (hp z) (fun i => (hz i).trans (Nat.le_add_right _ _))
    intro j
    have he : (Q z).next (z + Stock.copies L (k + 1)) j = ((Q z).next z j + Stock.copies L 1) + Stock.copies L k := by
      funext i
      have hh : (Q z).take i ≤ z i := hz i
      by_cases h : i ∈ L <;> simp [Intervention.next, Stock.copies, h]
      omega
    rw [he]
    exact ih _ _ (hn j)

private theorem runs_of_change {μ : ℝ} (hμ : 0 < μ) (r : ℝ)
    (h : ∀ z, (Q z).take ≤ z ∧ ∀ j,
      potential μ a ((Q z).next z j + Stock.copies L 1) + (Q z).cost j ≤ potential μ a z + r)
    (k : ℕ) (z : I → ℕ) (v : ℝ)
    (hv : v + potential μ a z + r * k + μ * (∑ i, a i ^ 2) / 2 ≤ budget) : Runs L a Q budget k z v := by
  induction k generalizing z v with
  | zero =>
    have he : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
      simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ
    change v + total a z ≤ budget
    simp only [Nat.cast_zero, mul_zero, add_zero] at hv
    linarith
  | succ k ih =>
    obtain ⟨hq, hg⟩ := h z
    refine ⟨hq, fun j => ih _ _ ?_⟩
    rw [Nat.cast_succ] at hv
    linarith only [hv, hg j]

end Run

theorem schedule (N B A m₀ : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ h μ W : ℕ, m₀ ≤ 2 ^ h ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (Q : (I → ℕ) → Intervention I E),
        Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ z : I → ℕ, let p := fun i => price μ (a i) (z i)
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            (C * L.card < ∑ i ∈ L, p i → ρ * L.card ≤ Fintype.card J) ∧
            Intervention.Overlap q N ∧ (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧
            Q z = Intervention.parallel q) →
        Runs L a Q ((C + 2) * L.card * W) W 0 0 := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (max (m₀ : ℝ) (A / (ρ * δ))) (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := 2 ^ h
  have hm : m₀ ≤ 2 ^ h := by exact_mod_cast ((le_max_left _ _).trans_lt hh).le
  have hpay : (A : ℝ) ≤ (m : ℝ) * (ρ * δ) := by
    simpa [m] using ((div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hh)).le
  let R := N * (B * m)
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max ((R : ℝ) / δ) ((A : ℝ) * ((R : ℝ) + 1) ^ 2))
  have hsize := ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hμ)).le
  have herr := ((le_max_right _ _).trans_lt hμ).le
  have hμpos : (0 : ℝ) < μ := (show (0 : ℝ) ≤ _ by positivity).trans_lt hμ
  let W := μ * (A ^ 3 + 4)
  have hW : 4 ≤ W := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.cast_pos.mp hμpos))
  refine ⟨h, μ, W, hm, Nat.cast_pos.mp hμpos, hW, ?_⟩
  intro I E _ _ _ L a Q hi ha hact
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hl : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have error : (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) ≤ L.card := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left herr hl, mul_nonneg hl hμpos.le,
      mul_le_mul_of_nonneg_right hi' (sq_nonneg ((R : ℝ) + 1))]
  apply runs_of_change L a Q _ hμpos ((C + 1) * L.card)
  · intro z
    let p i := price (μ : ℝ) (a i) (z i)
    obtain ⟨J, _, _, q, hd, ho, he, hq⟩ := hact z
    rw [hq]
    obtain ⟨hz, ht⟩ := Intervention.parallel_change q (Stock.copies L 1) (M := 1)
      (by intro i; unfold Stock.copies; split <;> omega) hμpos ho he hsize
    have cost : ∑ i ∈ L, p i ≤ C * L.card + Fintype.card J * ((m : ℝ) * δ) := by
      by_cases hp : C * L.card < ∑ i ∈ L, p i
      · have hmax : ∑ i ∈ L, p i ≤ L.card * (A : ℝ) := by
          simpa using sum_le_sum (s := L) (fun i _ => (show p i ≤ (A : ℝ) from price_le.trans (ha i).2))
        linarith only [hmax, mul_nonneg hC hl, mul_le_mul_of_nonneg_left hpay hl,
          mul_le_mul_of_nonneg_right (hd hp) (by positivity : 0 ≤ (m : ℝ) * δ)]
      · exact (le_of_not_gt hp).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨hz, fun j => ?_⟩
    have hg := ht j
    rw [total_copies, Nat.cast_one, one_mul] at hg
    change _ + _ + Fintype.card J * ((m : ℝ) * δ) ≤ _ + ∑ i ∈ L, p i +
      (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) at hg
    linarith only [hg, error, cost]
  · have hsum : ∑ i, a i ^ 2 ≤ L.card * (A : ℝ) ^ 3 := calc
      _ ≤ ∑ _ : I, (A : ℝ) ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg (A : ℝ))]
    rw [potential_zero (fun i => (ha i).1)]
    unfold W
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsum hμpos.le, mul_nonneg hl hμpos.le,
      show 0 ≤ (L.card : ℝ) * (μ : ℝ) * (A : ℝ) ^ 3 by positivity]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S I E J : Type} [Field K] [Fintype S] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

def flex : Intervention I E :=
  { q.trade g u (m + Fintype.card q.move.letter) with take := (q.trade g u m).take }

theorem flex_support {i : I} (h : (q.flex g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | h
  · exact q.trade_support g u m (.inl h)
  · exact q.trade_support g u _ (.inr h)

variable [Fintype I] [Fintype E]

theorem flex_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B)
    (hm : Fintype.card q.move.letter ≤ m)
    (hm' : (Fintype.card q.move.letter : ℝ) * q.move.block *
      (∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j) ≤ m * (δ / 2)) :
    (q.flex g u m).Efficient p (δ / 2) (2 * B) m := by
  let k := Fintype.card q.move.letter
  have he (n) := q.trade_efficient g u n hg hd hu hc hδ hw hb ho
  constructor
  · intro i
    obtain ⟨hi, hk⟩ := (he m).1 i
    exact ⟨hi.trans (by rw [mul_assoc]; omega), fun e => (half_le_self hδ).trans (hk e)⟩
  intro j
  obtain ⟨hi, hs⟩ := (he (m + k)).2 j
  refine ⟨fun i => (hi i).trans ?_, ?_⟩
  · calc
      _ ≤ B * (m + m) := Nat.mul_le_mul_left B (Nat.add_le_add_left hm _)
      _ = _ := by ring
  let v := ∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j
  have cost (n : ℕ) : total p (q.trade g u n).take = (q.move.block * n : ℕ) * v := by
    unfold v
    rw [← total_copies, ← total_collect, total_split]
    simp only [q.take_core g n hd, sum_const_zero, Nat.cast_zero, add_zero]
    rfl
  change total p ((q.trade g u (m + k)).put j) + (q.trade g u (m + k)).cost j + _ ≤
    total p (q.trade g u m).take
  rw [cost] at hs ⊢
  change (k : ℝ) * q.move.block * v ≤ m * (δ / 2) at hm'
  push_cast at hs ⊢
  linarith only [hs, hm', mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ]

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y] (h : Busemann Y) (s : Segments Y)

def Segments.pt (t : Fraction) (x y : Y) : Y := (s t x y).choose

theorem Segments.divides (t : Fraction) (x y : Y) : Divides t x y (s.pt t x y) :=
  (s t x y).choose_spec

theorem Divides.rev {x y m : Y} {t : Fraction} (hm : Divides t x y m) :
    Divides t.rev y x m := by
  simp only [Divides, Fraction.rev, sub_sub_cancel, dist_comm y m, dist_comm y x, dist_comm m x]
  exact ⟨hm.2, hm.1⟩

include h s in
theorem nested {x y a b : Y} {t u v : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) (he : t.val = v.val * u.val) : Divides v x b a := by
  obtain ⟨m, hm⟩ := s v x b
  have hm' : Divides t x y m := by
    apply Divides.of_le
    · rw [hm.1, hb.1, he, mul_assoc]
    · have hd := dist_triangle m b y
      rw [hm.2, hb.1, hb.2] at hd
      rw [he]
      linarith only [hd]
  exact hm.replace (h.unique hm' ha)

include h s in
theorem speed {x y a b : Y} {t u : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) : dist a b = |t.val - u.val| * dist x y := by
  wlog hle : t.val ≤ u.val generalizing a b t u
  · rw [dist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  rcases u.2.1.eq_or_lt with hz | hp
  · have he : t = u := Subtype.ext (le_antisymm hle (hz ▸ t.2.1))
    subst t
    rw [h.unique ha hb, sub_self, neg_zero, zero_mul]
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  rw [(nested h s ha hb he).2, hb.1, he]
  ring

include h in
theorem Segments.radial (x y z : Y) {t u : Fraction} (hle : t.val ≤ u.val) :
    u.val * dist (s.pt t x y) (s.pt t x z) ≤ t.val * dist (s.pt u x y) (s.pt u x z) := by
  rcases u.2.1.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact mul_nonneg t.2.1 dist_nonneg
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  have hv (w : Y) := nested h s (s.divides t x w) (s.divides u x w) he
  have hh := h v _ _ _ _ _ _ (hv y) (hv z)
  rw [dist_self, mul_zero, zero_add] at hh
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

def half : Fraction := ⟨1 / 2, by norm_num, by norm_num⟩

def MidpointBound (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y m : Y, Divides half x y m → Along half x y m

private def excess (x y z m : Y) (t : Fraction) :=
  dist m z ^ 2 - (1 - t.val) * dist x z ^ 2 - t.val * dist y z ^ 2 +
    t.val * (1 - t.val) * dist x y ^ 2

private theorem excess_rev (x y z m : Y) (t : Fraction) :
    excess y x z m t.rev = excess x y z m t := by
  unfold excess Fraction.rev
  rw [dist_comm y x]
  ring

include h s in
private theorem double_excess (hm : MidpointBound Y) (x y z m : Y) (t : Fraction)
    (ht : Divides t x y m) (hle : t.val ≤ 1 / 2) :
    ∃ b u, Divides u x y b ∧ 2 * excess x y z m t ≤ excess x y z b u := by
  let u : Fraction := ⟨2 * t.val, mul_nonneg (by norm_num) t.2.1, by linarith⟩
  obtain ⟨b, hb⟩ := s u x y
  have he : t.val = half.val * u.val := by dsimp [u, half]; ring
  have hh := hm x b m (nested h s ht hb he) z
  rw [hb.1] at hh
  refine ⟨b, u, hb, ?_⟩
  dsimp only [excess, half, u] at hh ⊢
  linarith only [hh]

include h s in
theorem MidpointBound.all (hm : MidpointBound Y) {x y m : Y} {t : Fraction}
    (ht : Divides t x y m) : Along t x y m := by
  intro z
  let E := {a : ℝ | ∃ b u, Divides u x y b ∧ a = excess x y z b u}
  have ht' : excess x y z m t ∈ E := ⟨m, t, ht, rfl⟩
  have hbd : BddAbove E := by
    refine ⟨(dist x y + dist x z) ^ 2 + dist x y ^ 2, ?_⟩
    rintro _ ⟨b, u, hb, rfl⟩
    have hu := u.2.1
    have hu' := sub_nonneg.mpr u.2.2
    have hd : dist b z ≤ dist x y + dist x z := by
      have := dist_triangle b x z
      rw [dist_comm b x, hb.1] at this
      linarith [mul_nonneg hu' (dist_nonneg (x := x) (y := y))]
    have he : u.val * (1 - u.val) ≤ 1 := by nlinarith
    unfold excess
    linarith only [pow_le_pow_left₀ dist_nonneg hd 2, mul_nonneg hu' (sq_nonneg (dist x z)),
      mul_nonneg hu (sq_nonneg (dist y z)), mul_le_mul_of_nonneg_right he (sq_nonneg (dist x y))]
  have hsup : sSup E ≤ sSup E / 2 := by
    apply csSup_le ⟨_, ht'⟩
    rintro _ ⟨b, u, hb, rfl⟩
    by_cases hu : u.val ≤ 1 / 2
    · obtain ⟨c, v, hc, he⟩ := double_excess h s hm x y z b u hb hu
      exact (le_div_iff₀ (by norm_num)).mpr (by linarith [le_csSup hbd ⟨c, v, hc, rfl⟩])
    · have hu' : u.rev.val ≤ 1 / 2 := by change 1 - u.val ≤ _; linarith
      obtain ⟨c, v, hc, he⟩ := double_excess h s hm y x z b u.rev hb.rev hu'
      rw [excess_rev, ← excess_rev y x z c] at he
      linarith [le_csSup hbd ⟨c, v.rev, hc.rev, rfl⟩]
  have he := le_csSup hbd ht'
  unfold excess at he
  linarith only [hsup, he]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y] {F : Coord → Y}

private theorem slide_le (hf : AffineSector F) (hb : Busemann Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) ≤ dist (F x) (F y) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := dist (F a) (F x) + dist (F b) (F y) + 1
  have hM : 0 < M := by unfold M; positivity
  let t : Fraction := ⟨min 1 (ε / M), (lt_min zero_lt_one (div_pos hε hM)).le, min_le_left _ _⟩
  have ht : 0 < t.val := lt_min zero_lt_one (div_pos hε hM)
  have heps : t.val * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  let A := mix t a x
  let B := mix t b y
  have hA : 0 ≤ A := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) ha) (smul_nonneg ht.le hx)
  have hB : 0 ≤ B := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hb') (smul_nonneg ht.le hy)
  have hh : mix t A B = mix t a y := by
    have eqb : b = a - x + y := by rw [show a - x + y = a - (x - y) by abel, ← he]; abel
    unfold A B mix
    rw [eqb]
    module
  have h₁ := hf t a x ha hx
  have h₂ := hf t b y hb' hy
  have hd : dist (F A) (F B) ≤ dist (F x) (F y) := by
    apply le_of_mul_le_mul_left _ ht
    rw [← (hf t A B hA hB).1, hh]
    simpa only [dist_self, mul_zero, zero_add] using hb t _ _ _ _ _ _ h₁ (hf t a y ha hy)
  have ht' := dist_triangle4 (F a) (F A) (F B) (F b)
  rw [dist_comm (F B), h₁.1, h₂.1] at ht'
  unfold M at heps
  linarith

private theorem same_length (hf : AffineSector F) (hb : Busemann Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) = dist (F x) (F y) :=
  le_antisymm (slide_le hf hb ha hb' hx hy he) (slide_le hf hb hx hy ha hb' he.symm)

private theorem translate (s : Finset Coord) : ∃ z, ∀ x ∈ s, 0 ≤ x + z := by
  obtain ⟨y, hy⟩ := s.finite_toSet.bddBelow
  exact ⟨-y, fun x hx => by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hy hx)⟩

theorem AffineSector.seminorm (hf : AffineSector F) (hb : Busemann Y) :
    ∃ p : Seminorm ℝ Coord, ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y) := by
  have hdec (x : Coord) : ∃ a b : Coord, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b := by
    obtain ⟨z, hz⟩ := translate {0, x}
    exact ⟨x + z, z, hz _ (by simp), by simpa using hz 0 (by simp), by abel⟩
  choose a b ha hb' heq using hdec
  let p := fun x => dist (F (a x)) (F (b x))
  have hp (x y : Coord) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x - y) = dist (F x) (F y) :=
    same_length hf hb (ha _) (hb' _) hx hy (heq _).symm
  have hneg (x : Coord) : p (-x) = p x := by
    rw [heq x, neg_sub, hp _ _ (hb' _) (ha _), hp _ _ (ha _) (hb' _), dist_comm]
  have hadd (x y : Coord) : p (x + y) ≤ p x + p y := by
    obtain ⟨z, hz⟩ := translate {0, x, x + y}
    have hz' : 0 ≤ z := by simpa using hz 0 (by simp)
    have hx := hz x (by simp)
    have hy := hz (x + y) (by simp)
    have h := dist_triangle (F (x + y + z)) (F (x + z)) (F z)
    rw [← hp _ _ hy hz', ← hp _ _ hy hx, ← hp _ _ hx hz'] at h
    rwa [add_sub_cancel_right, show x + y + z - (x + z) = y by abel, add_sub_cancel_right, add_comm (p y)] at h
  have hsmul (t : Fraction) (x : Coord) : p (t.val • x) = t.val * p x := by
    have h := (hf t (b x) (a x) (hb' x) (ha x)).1
    have hy : 0 ≤ mix t (b x) (a x) := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) (hb' x)) (smul_nonneg t.2.1 (ha x))
    have he : mix t (b x) (a x) - b x = t.val • x := by
      rw [show t.val • x = t.val • (a x - b x) by rw [← heq]]
      unfold mix
      module
    rw [dist_comm (F (b x)), ← hp _ _ hy (hb' x), he, dist_comm (F (b x))] at h
    exact h
  have hpos (r : ℝ) (hr : 0 ≤ r) (x : Coord) : p (r • x) = r * p x := by
    rcases le_total r 1 with hl | hl
    · exact hsmul ⟨r, hr, hl⟩ x
    have h₀ : r ≠ 0 := (zero_lt_one.trans_le hl).ne'
    have h := hsmul ⟨r⁻¹, inv_nonneg.mpr hr, inv_le_one_of_one_le₀ hl⟩ (r • x)
    dsimp only at h
    rw [inv_smul_smul₀ h₀] at h
    rw [h, mul_inv_cancel_left₀ h₀]
  refine ⟨Seminorm.of p hadd ?_, hp⟩
  intro r x
  rw [Real.norm_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, hpos r hr]
  · rw [abs_of_nonpos hr, ← hpos (-r) (neg_nonneg.mpr hr), neg_smul, hneg]

theorem sector_cuts (h : CutBound (dist : Y → Y → ℝ)) (p : Seminorm ℝ Coord)
    (hf : ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y)) :
    CutBound (fun x y => p (x - y)) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hh
  let S : Finset Coord := {x, x', y, y', z, z', w, w'}
  obtain ⟨a, ha⟩ := translate S
  let f := fun v => F (v + a)
  have he (v v' : Coord) (hv : v ∈ S) (hv' : v' ∈ S) :
      dist (f v) (f v') = p (v - v') := by
    rw [← hf _ _ (ha v hv) (ha v' hv'), add_sub_add_right_eq_sub]
  have H := h (f x) (f x') (f y) (f y') (f z) (f z') (f w) (f w') t u α β ht hu hα hβ hh
  simpa (disch := simp [S]) only [he] using H

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

private theorem quadratic (p : Seminorm ℝ Coord) (hc : CutBound (fun x y => p (x - y)))
    (x y : Coord) (n : ℕ) :
    p ((n : ℝ) • x - y) ^ 2 =
      n * p (x - y) ^ 2 + n * ((n : ℝ) - 1) * p x ^ 2 - ((n : ℝ) - 1) * p y ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have h := parallelogram_of_cuts p hc (((n : ℝ) + 1) • x - y) x
    have he : ((n : ℝ) + 1) • x - y + x = ((n : ℝ) + 2) • x - y := by module
    have he' : ((n : ℝ) + 1) • x - y - x = (n : ℝ) • x - y := by module
    push_cast at h₁ ⊢
    rw [he, he', h₀, h₁] at h
    linarith only [h]

variable {Y : Type*} [PseudoMetricSpace Y]

theorem dist_match {x y z t : Y} (h : dist x z = 0) (h' : dist y t = 0) :
    dist x y = dist z t := by
  linarith only [h, h', dist_triangle4 x z t y, dist_triangle4 z x y t, dist_comm x z, dist_comm y t]

theorem ray_polynomial (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) (n : ℕ) :
    dist (a n) (b 1) ^ 2 = n * c ^ 2 + n * ((n : ℝ) - 1) * A ^ 2 - ((n : ℝ) - 1) * B ^ 2 := by
  obtain ⟨F, hF, hab⟩ := exists_sector h hs ha hb he
  obtain ⟨p, hp⟩ := hF.seminorm h
  have h₁ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      p ((r, 0) - (0, s)) = dist (a r) (b s) :=
    (hp (r, 0) (0, s) ⟨hr, le_rfl⟩ ⟨le_rfl, hs⟩).trans (dist_match (hab r hr).1 (hab s hs).2)
  have h₀ : dist (a 0) (b 0) = 0 := by simpa using he 0 le_rfl
  have hA : p (1, 0) = A := by
    have hx := h₁ 1 0 zero_le_one le_rfl
    rw [← dist_match (dist_self (a 1)) h₀, ha 1 0 zero_le_one le_rfl] at hx
    simpa using hx
  have hB : p (0, 1) = B := by
    have hx := h₁ 0 1 le_rfl zero_le_one
    rw [dist_match h₀ (dist_self (b 1)), hb 0 1 le_rfl zero_le_one] at hx
    change p (0 - (0, 1)) = _ at hx
    rw [zero_sub, map_neg_eq_map] at hx
    simpa using hx
  have H := quadratic p (sector_cuts hc p hp) (1, 0) (0, 1) n
  rw [show (n : ℝ) • ((1, 0) : Coord) = ((n : ℝ), 0) by simp,
    h₁ _ _ (by positivity) zero_le_one, h₁ _ _ zero_le_one zero_le_one, he 1 zero_le_one,
    one_mul, hA, hB] at H
  exact H

theorem opposite_rays (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b z : ℝ → Y} {A B X Z : ℝ} (ha : Ray a A) (hb : Ray b A) (hz : Ray z B)
    (ho : ∀ r, 0 ≤ r → dist (a r) (b r) = 2 * r * A)
    (hx : ∀ r, 0 ≤ r → dist (a r) (z r) = r * X)
    (hy : ∀ r, 0 ≤ r → dist (b r) (z r) = r * Z) :
    2 * (A ^ 2 + B ^ 2) ≤ X ^ 2 + Z ^ 2 := by
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B ^ 2 / (2 * (A ^ 2 + B ^ 2) - (X ^ 2 + Z ^ 2)))
  rw [div_lt_iff₀ (sub_pos.mpr bad)] at hn
  have hh := pow_le_pow_left₀ dist_nonneg (dist_triangle (a n) (z 1) (b n)) 2
  rw [ho _ (Nat.cast_nonneg _), dist_comm (z 1)] at hh
  linarith only [hh, hn, ray_polynomial h hs hc ha hz hx n, ray_polynomial h hs hc hb hz hy n,
    sq_nonneg (dist (a n) (z 1) - dist (b n) (z 1))]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Filter
open scoped Topology

private def time (n : ℕ) (r : ℝ) : Fraction :=
  if h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1
  then ⟨r / (n + 1), div_nonneg h.1 (by positivity), (div_le_one (by positivity)).mpr h.2⟩
  else ⟨0, le_rfl, zero_le_one⟩

private theorem time_scale {n : ℕ} {r : ℝ} (h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1) :
    ((n : ℝ) + 1) * (time n r).val = r := by
  rw [time, dite_eq_left h]
  exact mul_div_cancel₀ _ (by positivity)

private theorem eventually_large (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN.le.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_right zero_le_one)

variable {Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def rescale (s : Segments Y) (o : Y) (n : ℕ) (p : Y × ℝ) := s.pt (time n p.2) o p.1

theorem rescale_bound (s : Segments Y) (o : Y) (p : Y × ℝ) :
    ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (rescale s o n p) o ≤ D := by
  refine ⟨|p.2| * dist o p.1, fun n => ?_⟩
  unfold rescale
  rw [dist_comm, (s.divides _ _ _).1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  by_cases h : 0 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1
  · rw [time_scale h]; exact le_abs_self _
  · simp only [time, dite_eq_right h, mul_zero]; exact abs_nonneg _

def Rescaled (s : Segments Y) (o : Y) (g : Y × ℝ → Z) (v : Filter ℕ) : Prop :=
  ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (rescale s o n a) (rescale s o n b))
    v (𝓝 (dist (g a) (g b)))

namespace Rescaled

variable {s : Segments Y} {o : Y} {g : Y × ℝ → Z} {v : Filter ℕ} [v.NeBot]
  (h : Rescaled s o g v) (hv : v ≤ atTop) (hb : Busemann Y)

include h hv hb in
theorem ray (x : Y) : Ray (fun r => g (x, r)) (dist o x) := by
  intro r t hr ht
  refine tendsto_nhds_unique (h (x, r) (x, t)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [hv (eventually_large r), hv (eventually_large t)] with n hn hn'
  simp only [rescale]
  rw [speed hb s (s.divides _ _ _) (s.divides _ _ _), ← mul_assoc,
    show ((n : ℝ) + 1) * |(time n r).val - (time n t).val| =
      |((n : ℝ) + 1) * ((time n r).val - (time n t).val)| by rw [abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)],
    mul_sub, time_scale ⟨hr, hn⟩, time_scale ⟨ht, hn'⟩]

include h hv hb in
private theorem lower (x y : Y) {r : ℝ} (hr : 0 ≤ r) (u : Fraction) (hu : 0 < u.val) :
    u.val * dist (g (x, r)) (g (y, r)) ≤ r * dist (s.pt u o x) (s.pt u o y) := by
  apply le_of_tendsto ((h (x, r) (y, r)).const_mul u.val)
  filter_upwards [hv (eventually_large r), hv (eventually_large (r / u.val))] with n hn hn'
  rw [div_le_iff₀ hu] at hn'
  have he := time_scale ⟨hr, hn⟩
  have hl : (time n r).val ≤ u.val :=
    le_of_mul_le_mul_left (he.le.trans hn') (by positivity)
  have hd := mul_le_mul_of_nonneg_left (Segments.radial hb s o x y hl)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc _ (time n r).val, he, mul_left_comm] at hd
  exact hd

include h hv hb in
private theorem slope (x y : Y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    t * dist (g (x, r)) (g (y, r)) ≤ r * dist (g (x, t)) (g (y, t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact mul_nonneg hr dist_nonneg
  apply ge_of_tendsto ((h (x, t) (y, t)).const_mul r)
  filter_upwards [hv (eventually_large t)] with n hn
  have he := time_scale ⟨ht.le, hn⟩
  have hu : 0 < (time n t).val := by
    apply pos_of_mul_pos_right (he.symm ▸ ht) (by positivity)
  have hd := mul_le_mul_of_nonneg_left (h.lower hv hb x y hr _ hu)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc, he, mul_left_comm] at hd
  exact hd

include h hv hb in
theorem linear (x y : Y) (r : ℝ) (hr : 0 ≤ r) :
    dist (g (x, r)) (g (y, r)) = r * dist (g (x, 1)) (g (y, 1)) := by
  simpa only [one_mul] using le_antisymm (h.slope hv hb x y hr zero_le_one)
    (h.slope hv hb x y zero_le_one hr)

include h hb in
theorem contract (x y : Y) : dist (g (x, 1)) (g (y, 1)) ≤ dist x y := by
  apply le_of_tendsto' (h (x, 1) (y, 1))
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := hb t _ _ _ _ _ _ (s.divides t o x) (s.divides t o y)
  rw [dist_self, mul_zero, zero_add] at hh
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ) + 1 by positivity)

include h hb in
theorem opposite {x y : Y} (heq : dist x o + dist o y = dist x y) :
    dist (g (x, 1)) (g (y, 1)) = dist x y := by
  refine le_antisymm (h.contract hb _ _) (ge_of_tendsto' (h (x, 1) (y, 1)) ?_)
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := dist_triangle4 x (s.pt t o x) (s.pt t o y) y
  rw [dist_comm x (s.pt t o x), (s.divides t o x).2, (s.divides t o y).2,
    dist_comm o x, ← heq] at hh
  have hd : t.val * dist x y ≤ dist (s.pt t o x) (s.pt t o y) := by rw [← heq]; linarith
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (n : ℝ) + 1 by positivity)

end Rescaled
end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Filter

theorem WireModels.midpoints {K Y : Type} [Field K] [PseudoMetricSpace Y]
    (h : WireModels K Y) (s : Segments Y) : MidpointBound Y := by
  intro x y m hm z
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z, _, g, hg, hs, hu⟩ := h.zoom s m (rescale s m) (rescale_bound s m) v
  change Rescaled s m g v at hu
  have hb := h.busemann
  have hx := hm.1
  have hy := hm.2
  dsimp only [half] at hx hy ⊢
  have he : dist m y = dist m x := by rw [dist_comm m x]; linarith
  have ho := hu.opposite hb (show dist x m + dist m y = dist x y by linarith)
  have hy' := hu.ray hv hb y
  rw [he] at hy'
  have hc (t : ℝ) (ht : 0 ≤ t) : dist (g (x, t)) (g (y, t)) = 2 * t * dist m x := by
    rw [hu.linear hv hb _ _ t ht, ho, dist_comm m x, hx]
    ring
  have hbnd := opposite_rays hg.busemann hs (hg.cuts (Sphere.shifted_crossing K))
    (hu.ray hv hb x) hy' (hu.ray hv hb z) hc (hu.linear hv hb x z) (hu.linear hv hb y z)
  rw [dist_comm m x, hx] at hbnd
  linarith only [hbnd, pow_le_pow_left₀ dist_nonneg (hu.contract hb x z) 2,
    pow_le_pow_left₀ dist_nonneg (hu.contract hb y z) 2]

theorem spectralComparison (K : Type) [Field K] : SpectralComparison K := by
  intro S _ _ _ f hf a m b u hm z
  let := TermModel.termMetric hf 1 zero_le_one
  have hd (x y : Term S) : dist x y = TermModel.length hf x y := one_mul _
  have h : WireModels K (Term S) := by
    intro B _ _ _ x D hD hx
    simp only [hd] at hx ⊢
    exact TermModel.length_ordinary hf B x D hD hx
  have hs : Segments (Term S) := by
    intro t x y
    refine ⟨.seg t x y, ?_⟩
    simp only [Divides, hd]
    exact TermModel.length_seg hf t x y
  have ht : Divides u (Term.mark a) (.mark b) (.mark m) := by
    simp only [Divides, hd, TermModel.length_mark]
    exact hm
  have he := (h.midpoints hs).all h.busemann hs ht (.mark z)
  simpa only [hd, TermModel.length_mark] using he

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Motion

open Polynomial Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] (a : A → Fin 2 → F) (d : Option F)

def centers : Finset F := univ.image fun i => projection (a i) d

abbrev Index := Fin (centers a d).card

def label : Index a d ≃ ↥(centers a d) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def point (j : Index a d) : F := (label a d j).1

def group (i : A) := (label a d).symm
  ⟨projection (a i) d, mem_image_of_mem (fun j => projection (a j) d) (mem_univ i)⟩

theorem group_spec (i : A) : point a d (group a d i) = projection (a i) d := by
  simp [point, group]

theorem point_inj : Function.Injective (point a d) :=
  Subtype.val_injective.comp (label a d).injective

theorem point_mem (j : Index a d) : point a d j ∈ centers a d := (label a d j).2

theorem at_block (j : Index a d) (i : A) :
    group a d i = j ↔ i ∈ pointsOn a (d, point a d j) := by
  rw [← (point_inj a d).eq_iff, group_spec]
  simp [pointsOn]

theorem block_index (k : Option F × F) (h : k ∈ blocks a) : ∃ j, point a k.1 j = k.2 := by
  obtain ⟨i, hi⟩ := (mem_blocks.mp h).2
  exact ⟨group a k.1 i, (group_spec _ _ _).trans (mem_filter.mp hi).2⟩

theorem sum_blocks {R : Type*} [AddCommMonoid R] (b : Option F × F → R) :
    ∑ k ∈ blocks a, b k = ∑ d ∈ directions a, ∑ j, b (d, point a d j) := by
  rw [← sum_fiberwise_of_maps_to (fun k h => (mem_blocks.mp h).1) b]
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_bij (fun j _ => (d, point a d j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (point_mem a d j)
    exact mem_filter.mpr ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
  · exact fun _ _ _ _ h => point_inj a d (congrArg Prod.snd h)
  · intro k h
    obtain ⟨hk, rfl⟩ := mem_filter.mp h
    obtain ⟨j, hj⟩ := block_index a k hk
    exact ⟨j, mem_univ _, Prod.ext rfl hj⟩

abbrev Choice (M : ℕ) := Pattern (centers a d).card M

variable {M : ℕ}

def budget (t : Choice a d M) := ∑ j, (t j).val

def term (t : Choice a d M) {e : A → ℕ} : States 1 e → F :=
  fusedTerm (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t i).val)

def form (e : A → ℕ) (s : F) (x : States 1 e) : F :=
  wick (fun i j => fieldKernel (position (a i.1) s 1, i.2) (position (a j.1) s 1, j.2)) (inputs x)

def degree (e : A → ℕ) := ((directions a).card - 1) * ((∑ i, e i) / 2)

theorem jets (hd : d ∈ directions a) (e : A → ℕ) (hM : 2 * degree a e < M)
    {i : ℕ} (hi : i ≤ degree a e) :
    (fun b : States 1 e => jetAt (degree a e) d i (correlatorPoly a (X : F[X]) 1 (inputs b))) ∈
      Submodule.span F {v | ∃ t : Choice a d M, budget a d t ≤ 2 * i ∧ term a d t = v} := by
  obtain ⟨c, hc⟩ := fusion_terms (r := 1) (e := e) (point a d) (point_inj a d)
    (group a d) (fun j => collisionOffset (a j) d) (jetVar F M) M (jetVar_pow F M)
  rw [show point a d ∘ group a d = fun j => projection (a j) d from funext (group_spec a d)] at hc
  have h := jets_of_fusion a (inputs (r := 1) (e := e)) d hd ((∑ i, e i) / 2)
    (degree a e) M (fun b => by rw [weight_inputs]) rfl hM
    (fun t : Choice a d M => c • term a d t) (budget a d) hc _ hi
  apply (Submodule.span_le.mpr ?_) h
  rintro _ ⟨t, ht, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

theorem select (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ t : ∀ d, Choice a d M, (∀ d ∈ directions a, term a d (t d) ∉ W) ∧
      ∑ d ∈ directions a, budget a d (t d) ≤ 2 * degree a e := by
  let P (x : States 1 e) := correlatorPoly a (X : F[X]) 1 (inputs x)
  refine select_fusions (directions a) P (degree a e)
    (fun d (t : Choice a d M) => term a d t (e := e)) (fun d t => budget a d t)
    ?_ (fun d hd _ hi => jets a d hd e hM hi) W s ?_
  · intro b
    simpa [P, degree, weight_inputs] using (correlator_form a (inputs b)).1
  · have eqn : (fun b => (P b).eval s) =
        (denominator (directions a) s 1 ^ ((∑ i, e i) / 2)) • form a e s := by
      funext b
      have e := correlator_map (aeval s) a (X : F[X]) 1 (inputs b)
      simp only [aeval_X, map_one, correlator_specialize a s 1 hs, weight_inputs] at e
      simpa [P, form] using e
    rw [eqn, W.smul_mem_iff (pow_ne_zero _ hs)]
    exact he

def menu (e : A → ℕ) (M : ℕ) : Finset (States 1 e → F) :=
  (directions a).biUnion fun d => univ.image (fun t : Choice a d M => term a d t)

theorem menu_size (e : A → ℕ) (M : ℕ) :
    (menu a e M).card ≤ (directions a).card * (M + 1) ^ Fintype.card A := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => card_image_le.trans ?_
  simp only [card_univ, Choice, Pattern, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) card_image_le

theorem select_cuts (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ b : Option F × F → ℕ, (∑ k ∈ blocks a, b k) ≤ 2 * degree a e ∧
      ∀ k ∈ blocks a, ∃ T ∈ menu a e M, T ∉ W ∧
        ∃ L R : Level 1 (b k) → States 1 e → F,
          (∀ x, T x = ∑ j, L j x * R j x) ∧
          (∀ j x y, (∀ i ∈ pointsOn a k, x i = y i) → L j x = L j y) ∧
          (∀ j x y, (∀ i ∉ pointsOn a k, x i = y i) → R j x = R j y) := by
  obtain ⟨t, ht, hcost⟩ := select a e hM W s hs he
  let b (k : Option F × F) := if h : k.2 ∈ centers a k.1 then
    (t k.1 ((label a k.1).symm ⟨k.2, h⟩)).val else 0
  have hb (d : Option F) (j : Index a d) : b (d, point a d j) = (t d j).val := by
    simp [b, point]
  refine ⟨b, ?_, ?_⟩
  · simpa [sum_blocks, hb, budget] using hcost
  · rintro ⟨d, v⟩ hk
    have hd := (mem_blocks.mp hk).1
    obtain ⟨j, hj⟩ := block_index a _ hk
    change Index a d at j
    change point a d j = v at hj
    subst v
    refine ⟨term a d (t d), mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_univ _)⟩, ht d hd, ?_⟩
    rw [hb]
    simp_rw [← at_block a d j]
    exact fused_separates (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t d i).val) j

end OAI.LinearAlgebra.MatrixExponent.Routing.Motion
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

def rounded (a₀ : A) (m z : ℕ) (t : A → ℕ) (a : A) : ℕ :=
  t a / z + 1 + if a = a₀ then m - ∑ j, t j / z else 0

theorem rounded_mem (a₀ : A) {m z : ℕ} (hz : 0 < z)
    {t : A → ℕ} (ht : t ∈ histograms A (m * z)) :
    rounded a₀ m z t ∈ histograms A (m + Fintype.card A) := by
  have hs : ∑ a, t a / z ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [sum_mul, ← mem_histograms.mp ht]
    exact sum_le_sum fun a _ => Nat.div_mul_le_self _ _
  apply mem_histograms.mpr
  simp only [rounded, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    mul_one, sum_ite_eq', mem_univ, ite_true]
  omega

theorem rounded_covers (a₀ : A) (m : ℕ) {z : ℕ} (hz : 0 < z) (t : A → ℕ) (a : A) :
    t a ≤ rounded a₀ m z t a * z := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ hz).le.trans (Nat.mul_le_mul_left z (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Finset Control

variable {K S X Y A : Type} [Field K] [Fintype A] [DecidableEq A] {n : ℕ}

def profile (a₀ : A) (m z : ℕ) (w : Fin n → A) : A → ℕ :=
  rounded a₀ m z (fun a => histogram w a none)

theorem profile_mem (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (w : Fin n → A) :
    profile a₀ m z w ∈ histograms A (m + Fintype.card A) := by
  apply rounded_mem a₀ hz
  rw [mem_histograms, ← hn]
  simpa only [histogram_none, card_univ, Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w) (by simp)).symm

abbrev Address (z : ℕ) (t : A → ℕ) := Σ a : A, Fin (t a * z)

variable [Inhabited Y]

def factor (L : A → S → X → Y → K) (U : A → S → Y → K)
    (z : ℕ) (w : Fin n → A) (t : A → ℕ) (s : S) (x : Fin n → X) (y : Address z t → Y) : K :=
  (∏ i, L (w i) s (x i) (if h : rank w i < t (w i) * z then y ⟨w i, ⟨rank w i, h⟩⟩ else default)) *
    ∏ u : Address z t, if histogram w u.1 none ≤ u.2.val then U u.1 s (y u) else 1

variable [Fintype S] [DecidableEq S] [Fintype Y]
  (P : A → (S → Y) → K) (L : A → S → X → Y → K) (U : A → S → Y → K)
  (hU : ∀ a, ∑ y, (∏ s, U a s (y s)) * P a y = 1)

include hU in
private theorem contract (w : Fin n → A) {z : ℕ} (t : A → ℕ)
    (ht : ∀ a, histogram w a none ≤ t a * z) (x : Fin n → S → X) :
    (∑ y : Address z t → S → Y,
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * ∏ u, P u.1 (y u)) =
      ∏ i, ∑ y, (∏ s, L (w i) s (x i s) (y s)) * P (w i) y := by
  classical
  have ok (i) := (rank_lt w i).trans_le (ht (w i))
  let send (i : Fin n) : Address z t := ⟨w i, ⟨rank w i, ok i⟩⟩
  have inj : Function.Injective send := fun i j h =>
    rank_injective w (congrArg (fun u : Address z t => (u.1, u.2.val)) h)
  let unused (u : Address z t) := histogram w u.1 none ≤ u.2.val
  have used (i) : ¬ unused (send i) := (rank_lt w i).not_ge
  have spare {u} (hu : u ∉ univ.image send) : unused u := by
    by_contra h
    obtain ⟨i, hi, hr⟩ := (rank_range w u.1 u.2.val).mpr (lt_of_not_ge h)
    refine hu (mem_image.mpr ⟨i, mem_univ _, Sigma.ext hi ?_⟩)
    exact (Fin.heq_ext_iff (congrArg (fun a => t a * z) hi)).mpr hr
  let row (s : S) (u : Address z t) (v : Y) :=
    (∏ i, if send i = u then L (w i) s (x i s) v else 1) *
      if unused u then U u.1 s v else 1
  have split (s) (y : Address z t → Y) :
      factor L U z w t s (fun i => x i s) y = ∏ u, row s u (y u) := by
    unfold row
    rw [prod_mul_distrib, prod_comm]
    simp only [factor, dite_eq_left (ok _), prod_ite_eq, mem_univ, ite_true]
    rfl
  let weight (u : Address z t) (v : S → Y) := (∏ s, row s u (v s)) * P u.1 v
  have factors (y : Address z t → S → Y) :
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * (∏ u, P u.1 (y u)) =
        ∏ u, weight u (y u) := by
    simp_rw [split]
    rw [prod_comm, ← prod_mul_distrib]
  simp_rw [factors]
  rw [← Fintype.prod_sum weight]
  have empty (u) (_ : u ∈ univ) (hu : u ∉ univ.image send) : ∑ y, weight u y = 1 := by
    have hne (i) : send i ≠ u := fun he => hu (mem_image.mpr ⟨i, mem_univ _, he⟩)
    simpa only [weight, row, hne, ite_false, prod_const_one, spare hu, ite_true, one_mul] using hU u.1
  rw [← prod_subset (subset_univ _) empty, prod_image inj.injOn]
  apply prod_congr rfl
  intro i _
  simp only [weight, row, inj.eq_iff, prod_ite_eq', mem_univ, ite_true, used, ite_false, mul_one]
  rfl

include hU in

theorem expand (T : (S → X) → K)
    (hT : ∀ x, T x = ∑ a, ∑ y, (∏ s, L a s (x s) (y s)) * P a y)
    (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (x : Fin n → S → X) :
    (∏ i, T (x i)) =
      ∑ t : ↥(histograms A (m + Fintype.card A)), ∑ w : Fin n → A,
        if profile a₀ m z w = t.val then
          ∑ y : Address z t.val → S → Y,
            (∏ s, factor L U z w t.val s (fun i => x i s) (fun u => y u s)) *
              ∏ u, P u.1 (y u)
        else 0 := by
  classical
  rw [sum_comm]
  simp_rw [hT]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  let t : ↥(histograms A (m + Fintype.card A)) := ⟨profile a₀ m z w, profile_mem a₀ hn hz w⟩
  rw [Fintype.sum_eq_single t]
  · rw [ite_eq_left (show profile a₀ m z w = t.val from rfl)]
    exact (contract P L U hU w t.val (rounded_covers a₀ m hz _) x).symm
  · intro u hu
    exact ite_eq_right (fun he => hu (Subtype.ext he.symm))

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Control Install Finset

variable {K A R : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype R]
  (a₀ : A) (D : (R → Bool) → A)

private theorem profile_eq {m z n : ℕ} (hn : n = m * z) (hz : 0 < z)
    (t : ↥(histograms A (m + Fintype.card A))) (w : Fin n → A) :
    profile a₀ m z w = t.val ↔ ∀ a ≠ a₀, histogram w a none / z + 1 = t.val a := by
  have e (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = histogram w a none / z + 1 := by
    simp [profile, rounded, ha]
  constructor
  · exact fun he a ha => (e a ha).symm.trans (congrFun he a)
  · intro h
    have h' (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = t.val a := (e a ha).trans (h a ha)
    funext a
    by_cases ha : a ≠ a₀
    · exact h' a ha
    have : a = a₀ := not_ne_iff.mp ha
    subst a
    have hs := (mem_histograms.mp (profile_mem a₀ hn hz w)).trans (mem_histograms.mp t.property).symm
    rw [← sum_erase_add univ _ (mem_univ a₀), ← sum_erase_add univ _ (mem_univ a₀),
      sum_congr rfl (fun i hi => h' i (mem_erase.mp hi).1)] at hs
    exact add_left_cancel hs

theorem check_net : ∃ B : ℕ, ∀ h m z : ℕ, 2 ^ h = m * z → 0 < z →
    ∀ t : ↥(histograms A (m + Fintype.card A)),
      Weight K (fun x : Fin (2 ^ h) × R → Bool =>
        if profile a₀ m z (letters D x) = t.val then 1 else 0) (B * 2 ^ h * (h + 1)) := by
  let B := rankCost R A + Fintype.card A + 20
  refine ⟨Fintype.card R + Fintype.card A * (5 * Fintype.card R + B), fun h m z hn hz t => ?_⟩
  let test (a : A) (x : Fin (2 ^ h) × R → Bool) :=
    if a ≠ a₀ → histogram (letters D x) a none / z + 1 = t.val a then (1 : K) else 0
  have one (a : A) : Weight K (test a) (B * 2 ^ h * (h + 1)) := by
    let q (x : slots (word (h + 1)) → Bool) :=
      if a ≠ a₀ → (decode (h + 1) x).val / z + 1 = t.val a then (1 : K) else 0
    let select (i : slots (word (h + 1))) : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1)) := (.inl a, i)
    have H := (ranks_bnet K R A D h).weight ((Weight.dense K _ q).pull select)
    have he : (fun x => q (x ∘ select)) ∘ ranks D h = test a := by
      funext x
      have hc : histogram (letters D x) a none < 2 ^ (h + 1) :=
        (histogram_le _ _ _).trans_lt (by exact pow_lt_pow_right₀ (by decide) (by omega))
      change q (bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (letters D x) a none))) = _
      simp [q, test, decode, index, Lookup.value_bits hc]
    rw [he] at H
    apply H.mono
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_slots, wd_word, B,
      show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h, pow_succ]
    have hp : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    nlinarith only [Nat.mul_le_mul_right (Fintype.card A * (h + 1)) hp,
      Nat.mul_le_mul_right (h + 1) hp, Nat.zero_le (2 ^ h * h)]
  have hv : (fun x => ∏ a, test a x) =
      (fun x => if profile a₀ m z (letters D x) = t.val then (1 : K) else 0) := by
    funext x
    simp only [profile_eq a₀ hn hz]
    by_cases hp : ∀ a ≠ a₀, histogram (letters D x) a none / z + 1 = t.val a
    · rw [ite_eq_left hp]
      exact prod_eq_one fun a _ => ite_eq_left (hp a)
    · rw [ite_eq_right hp]
      obtain ⟨a, ha⟩ := not_forall.mp hp
      exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  rw [← hv]
  apply (Weight.finite_product test one).mono
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S B I E J : Type} [Field K] [Fintype S] [Fintype B] [DecidableEq S]
  [DecidableEq B] [Nonempty S] [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}

theorem flex_covers (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (hu : (2 : Tensor K S) ≤ ∏ j ∈ u, T j)
    (n : S → B) (U : I ⊕ E → Tensor K B) (he : ∀ j, Tensor.place n (T j) = U (g j))
    (hT : ∀ j, 1 ≤ T j) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (q.flex g u m).Covers (fun i => U (.inl i) ^ z) (fun e => U (.inr e) ^ z) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  let V j := bundle T (q.orders j)
  have hV (j) : 1 ≤ V j := by
    apply one_le_prod
    intro i _
    have h := pow_le_pow_left' (hT i) (q.orders j i)
    rw [one_pow] at h
    exact h
  let l := m + Fintype.card q.move.letter
  have round (t) (ht : t ∈ histograms q.move.letter (m * z)) :
      ∃ h ∈ histograms q.move.letter l, bundle V t ≤ (bundle V h) ^ z := by
    have hpos : 0 < ∑ i, t i := by rw [mem_histograms.mp ht]; exact Nat.mul_pos hm hz
    obtain ⟨a, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine ⟨rounded a m z t, rounded_mem a hz ht, ?_⟩
    rw [bundle, bundle, ← prod_pow]
    exact prod_le_prod fun i _ => by
      rw [← pow_mul]
      exact pow_le_pow_right' (hV i) (rounded_covers a m hz t i)
  have cmp := q.batch_scaled u hu m l z (Nat.le_add_right _ _) round
  refine q.place_trade g u m l hd (fun j => T j ^ z) n (fun j => U j ^ z) ?_ ?_
  · intro j
    have aux (k : ℕ) : Tensor.place n (T j ^ k) = U (g j) ^ k := by
      induction k with
      | zero => simp [Tensor.place_one]
      | succ k ih => rw [pow_succ, Tensor.place_mul, ih, he, pow_succ]
    exact aux z
  · have hp (t) : bundle (fun j => T j ^ z) t = (bundle T t) ^ z := by
      rw [bundle, bundle, ← prod_pow]
      exact prod_congr rfl (fun i _ => pow_right_comm _ _ _)
    simpa only [hp] using cmp

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (a : Atlas N A M ρ)

namespace Atlas

def Enabled (s : Shape N) (p : s.2.Goods A → ℝ) : Prop :=
  ∃ q ∈ a.menu s, q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p

def select (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : s.Move A :=
  Classical.choose h

theorem selected (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) :
    let q := a.select s p h
    q ∈ a.menu s ∧ q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p :=
  Classical.choose_spec h

def Room (m : ℕ) : Prop :=
  ∀ s q, q ∈ a.menu s → Fintype.card q.move.letter ≤ m ∧
    ∀ p : s.2.Goods A → ℝ, p ≤ (fun _ => (M : ℝ)) →
      (Fintype.card q.move.letter : ℝ) * q.move.block * (∑ j ∈ q.demand, p j) ≤ m * (a.margin / 2)

theorem room : ∃ m₀ : ℕ, ∀ m ≥ m₀, a.Room m := by
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  obtain ⟨D, hD⟩ := a.bound (fun _ q => Fintype.card q.move.letter * q.move.block * q.demand.card * M)
  obtain ⟨t, ht⟩ := exists_nat_gt ((D : ℝ) / (a.margin / 2))
  refine ⟨max C t, fun m hm s q hq => ⟨(hC _ _ hq).trans ((le_max_left _ _).trans hm), ?_⟩⟩
  intro p hp
  calc
    _ ≤ (Fintype.card q.move.letter : ℝ) * q.move.block * (q.demand.card * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using Finset.sum_le_sum (s := q.demand) fun i _ => hp i
    _ ≤ (D : ℝ) := by rw [← mul_assoc]; exact_mod_cast hD _ _ hq
    _ ≤ _ := (div_le_iff₀ (half_pos a.positive)).mp (ht.le.trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))

end Atlas

namespace Market

variable (b : Market I N) (p : b.Request A → ℝ)

def active : Finset I := Finset.univ.filter fun i => a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)

def moveAt (i : b.active a p) : (b.code i).Move A :=
  a.select (b.code i) (b.rates A p ∘ b.assign A i) (Finset.mem_filter.mp i.property).2

omit [DecidableEq I] in
theorem moving (i : b.active a p) :
    let q := b.moveAt a p i
    q ∈ a.menu (b.code i) ∧ q.demand ⊆ (b.shape i).demands A ∧ q.demand.Nonempty ∧
      q.Works a.margin (b.rates A p ∘ b.assign A i) :=
  a.selected _ _ _

def localMove (m : ℕ) (i : b.active a p) : Intervention (b.Request A) b.Edge :=
  (b.moveAt a p i).flex (b.assign A i) ((b.shape i).links A) m

def policy (m : ℕ) : Intervention (b.Request A) b.Edge :=
  Intervention.parallel (b.localMove a p m)

theorem local_overlap [Nonempty S] (m : ℕ) :
    Intervention.Overlap (b.localMove a p m) N := by
  intro x
  let J := b.active a p
  let U := Finset.univ.filter fun j : J => b.home A x ∈ b.support j
  have h : U.map (Function.Embedding.subtype _) ⊆
      Finset.univ.filter (fun j => b.home A x ∈ b.support j) := by
    rintro _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨U, ?_, fun j he => ?_⟩
  · simpa only [Finset.card_map] using (Finset.card_le_card h).trans (b.count_support _)
  · obtain ⟨k, hk⟩ := (b.moveAt a p j).flex_support _ _ _ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.home_mem A j k x hk⟩

omit [DecidableEq I] in
theorem demand_slot (i : b.active a p) :
    ∀ j ∈ (b.moveAt a p i).demand, ∃ l, b.assign A i j = .inl l := by
  intro j hj
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((b.moving a p i).2.1 hj)
  exact ⟨_, rfl⟩

theorem local_efficient (m : ℕ) (hm : a.Room m) (hM : 1 ≤ M)
    (hp : ∀ i, p i ≤ M) (i : b.active a p) :
    (b.localMove a p m i).Efficient p (a.margin / 2) (2 * a.capacity) m := by
  let E := b.shape i
  let g := b.assign A i
  let q := b.moveAt a p i
  have hs := b.moving a p i
  have hu : ∀ j ∈ E.links A, ∃ l, g j = .inr l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨_, rfl⟩
  obtain ⟨hb, ho⟩ := a.small _ q hs.1
  obtain ⟨hm₁, hm₂⟩ := hm _ q hs.1
  refine q.flex_efficient g (E.links A) m (b.assign_injective A i) (b.demand_slot a p i) hu
    (by simp [BallShape.links, E]) a.positive.le hs.2.2.2 hb ho hm₁ (hm₂ _ ?_)
  intro j
  change b.rates A p (g j) ≤ _
  cases g j with
  | inl x => exact hp x
  | inr x => exact Nat.one_le_cast.mpr hM

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical BigOperators

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (b : Market I N) (a : Atlas N A M ρ)

namespace Market

theorem policy_covers [Nonempty S] (p : b.Request A → ℝ) (ha : 0 ∉ A)
    (m : ℕ) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (b.policy a p m).Covers (fun i => b.tensor A (.inl i) ^ z) (fun e => b.tensor A (.inr e) ^ z) := by
  apply Intervention.parallel_covers
  intro i
  let _ : Nonempty (b.Site i) := ⟨(b.shape i).src⟩
  exact (b.moveAt a p i).flex_covers _ _ _ (b.demand_slot a p i)
    ((b.shape i).broadcast A) (b.name i) (b.tensor A) (b.place_tensor A i)
    (fun j => Tensor.one_le _ ((b.shape i).nonzero A ha j)) hm z hz

omit [DecidableEq I] in
theorem active_count [Nonempty I] (hM : 1 ≤ M) (d : ℕ) (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 (M : ℝ)) (hd : ∀ i, |p (.inl i)| ≤ d)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ρ * (b.payload A).card ≤ Fintype.card (b.active a p) := by
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hd h'
  have sub : J ⊆ b.active a p := by
    intro i hi
    let g := b.assign A i
    have hb (j) : b.rates A p (g j) ∈ Set.Icc 0 (M : ℝ) := by
      cases g j with
      | inl x => exact hp x
      | inr x => exact ⟨zero_le_one, Nat.one_le_cast.mpr hM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.detect (b.code i) (b.rates A p ∘ g)
      ⟨fun j => (hb j).1, fun j => (hb j).2⟩).resolve_left (hj _ hi)⟩
  rw [card_payload, Fintype.card_coe]
  exact hJ.le.trans (Nat.cast_le.mpr (Finset.card_le_card sub))

def decision (μ d m : ℕ) (z : b.Request A → ℕ) : Intervention (b.Request A) b.Edge :=
  b.policy a (fun i => price μ (b.cap A d M i) (z i)) m

end Market

theorem Atlas.schedule [Nonempty S] (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ h μ W : ℕ, a.Room (2 ^ h) ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d →
          Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h)) (1203 * Fintype.card I * W) W 0 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨m₀, hm₀⟩ := a.room
  obtain ⟨h, μ, W, hm, hμ, hw, hr⟩ := Routing.schedule N (2 * a.capacity) C m₀
    (half_pos a.positive) hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  have room := hm₀ _ hm
  refine ⟨h, μ, W, room, hμ, hw, fun I _ _ _ b d hd hf => ?_⟩
  have hb (i) : 0 ≤ b.cap A d M i ∧ b.cap A d M i ≤ M := by
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hd⟩
    | inr x => exact ⟨Nat.cast_nonneg _, le_rfl⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hr
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · exact fun i => ⟨(hb i).1, (hb i).2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
  · intro z
    let p i := price μ (b.cap A d M i) (z i)
    have hp (i) : p i ∈ Set.Icc 0 (M : ℝ) :=
      ⟨price_nonneg (Nat.cast_pos.mpr hμ) (hb i).1 (Nat.cast_nonneg _), price_le.trans (hb i).2⟩
    have hv (i) : |p (.inl i)| ≤ d := by
      rw [abs_of_nonneg (hp _).1]
      exact price_le
    exact ⟨b.active a p, inferInstance, inferInstance, b.localMove a p (2 ^ h),
      b.active_count a hM d hf p hp hv, b.local_overlap a p (2 ^ h),
      b.local_efficient a p (2 ^ h) room hM (fun i => (hp i).2), rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Install Control

abbrev Row (h : ℕ) := Fin (2 ^ h)

variable {A R B C K : Type}

abbrev Input (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  (Row h × (R ⊕ B)) ⊕ (Address z t × C)

abbrev Work (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  Input R B C h z t ⊕ ((A ⊕ Row h) × slots (word (h + 1)))

def scale (h : ℕ) := 2 ^ h * (h + 1) ^ 3

theorem rows_le (h : ℕ) : 2 ^ h ≤ scale h := Nat.le_mul_of_pos_right _ (by positivity)

theorem rows_succ_le (h : ℕ) : 2 ^ (h + 1) ≤ 2 * scale h := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (rows_le h)

private theorem row_bits (h : ℕ) : 2 ^ h * (h + 1) ≤ scale h := by
  unfold scale
  ring_nf
  omega

variable [Field K] [Fintype A] [DecidableEq A] [Fintype R] [Fintype B] [Fintype C]
  {h z : ℕ} {t : A → ℕ}

omit [DecidableEq A] in
theorem work_size :
    ∃ M : ℕ, ∀ (h z : ℕ) (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) →
      Fintype.card (Work R B C h z t) ≤ M * scale h := by
  refine ⟨Fintype.card R + Fintype.card B + 2 * Fintype.card A * Fintype.card C +
    (Fintype.card A + 1), fun h z t ht => ?_⟩
  have ha : Fintype.card (Address z t) ≤ Fintype.card A * (2 * scale h) := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (ht a).trans (rows_succ_le h))
  have hi : Fintype.card A + 2 ^ h ≤ (Fintype.card A + 1) * 2 ^ h := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  simp only [Work, Input, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word,
    show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h]
  calc
    _ ≤ scale h * (Fintype.card R + Fintype.card B) +
        (Fintype.card A * (2 * scale h)) * Fintype.card C +
        ((Fintype.card A + 1) * 2 ^ h) * (h + 1) := by gcongr; exact rows_le h
    _ ≤ _ := by
      have := Nat.mul_le_mul_left (Fintype.card A + 1) (row_bits h)
      ring_nf at this ⊢
      omega

def prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) : Work R B C h z t → Bool :=
  Sum.elim v (ranks D h (fun ij => v (.inl (ij.1, .inl ij.2))))

theorem prepare_net (D : (R → Bool) → A) {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) :
    BNet K (prepare (B := B) (C := C) (h := h) (z := z) (t := t) D)
      ((7 * M + 2 * Fintype.card R + rankCost R A) * scale h) := by
  let sel (p : Row h × R) : Input R B C h z t := .inl (p.1, .inl p.2)
  apply ((BNet.id K _).pair ((ranks_bnet K R A D h).pull sel)).mono
  have hc : Fintype.card (Input R B C h z t) ≤ M * scale h :=
    (Fintype.card_le_of_injective Sum.inl Sum.inl_injective).trans hm
  rw [Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_right (Fintype.card R) (rows_le h)
  have hk := Nat.mul_le_mul_left (rankCost R A) (row_bits h)
  ring_nf at this hk hc ⊢
  omega

def load (v : Work R B C h z t → Bool) (a : A) (j : ℕ) (c : C) : Bool :=
  if hj : j < t a * z then v (.inl (.inr (⟨a, ⟨j, hj⟩⟩, c))) else false

def number (v : Work R B C h z t → Bool) (i : A ⊕ Row h) : ℕ :=
  (decode (h + 1) (fun j => v (.inr (i, j)))).val

omit [Fintype R] [Fintype B] [Fintype C] [Fintype A] in
theorem number_prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) (i : A ⊕ Row h) :
    number (prepare D v) i =
      let w := fun j => D (fun k => v (.inl (j, .inl k)))
      Sum.elim (fun a => histogram w a none) (rank w) i := by
  let w := fun j => D (fun k => v (.inl (j, .inl k)))
  let n := Sum.elim (fun a => histogram w a none) (rank w) i
  have hn : n ≤ 2 ^ h := by
    cases i <;> exact histogram_le w _ _
  have hr : n < 2 ^ (h + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ h := by positivity
    omega
  change ((decode (h + 1)) ((decode (h + 1)).symm ⟨n, hr⟩)).val = n
  rw [Equiv.apply_symm_apply]

def up (i : Row h) : Row (h + 1) := ⟨i, by rw [pow_succ]; have := i.isLt; omega⟩

private def down (i : Row (h + 1)) : Row h := if hi : i.val < 2 ^ h then ⟨i, hi⟩ else 0

private abbrev Buffer (h : ℕ) := Row (h + 1) ⊕ (Row (h + 1) × slots (word (h + 1)))

private def buf (a : A) (c : C) (v : Work R B C h z t → Bool) : Buffer h → Bool
  | .inl j => load v a j c
  | .inr p => v (.inr (.inr (down p.1), p.2))

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem buf_depends (a : A) (c : C) :
    Depends (buf (R := R) (B := B) (h := h) (z := z) (t := t) a c) 1 := by
  classical
  intro k
  cases k with
  | inl i =>
    by_cases he : i.val < t a * z
    · refine ⟨{.inl (.inr (⟨a, ⟨i, he⟩⟩, c))}, by simp, fun x y hxy => ?_⟩
      simp only [buf, load, he, dite_true]
      exact hxy _ (by simp)
    · exact ⟨∅, by simp, fun x y _ => by simp [buf, load, he]⟩
  | inr p => exact ⟨{.inr (.inr (down p.1), p.2)}, by simp, fun x y hxy => hxy _ (by simp)⟩

def fetchColumn (ac : A × C) (v : Work R B C h z t → Bool) : Row (h + 1) → Bool :=
  read (h + 1) (buf ac.1 ac.2 v)

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
theorem fetchColumn_up (a : A) (c : C) (v : Work R B C h z t → Bool) (i : Row h) :
    fetchColumn (a, c) v (up i) = load v a (number v (.inr i)) c := by
  have hd : down (up i) = i := by simp [up, down, i.isLt]
  simp only [fetchColumn, Control.read, buf, hd, number]

omit [DecidableEq A] in
theorem column_net {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) (ac : A × C) :
    BNet K (fetchColumn (R := R) (B := B) (h := h) (z := z) (t := t) ac)
      ((M + 4 * localCost 1 + 160000) * scale h) := by
  apply (((buf_depends ac.1 ac.2).bnet K).comp (read_net K (h + 1))).mono
  have hb : Fintype.card (Buffer h) ≤ 4 * scale h := by
    unfold Buffer
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    unfold scale
    ring_nf
    omega
  have hr : 10000 * 2 ^ (h + 1) * (h + 1 + 1) ^ 3 ≤ 160000 * scale h := by
    unfold scale
    ring_nf
    omega
  have hb' := Nat.mul_le_mul_left (localCost 1) hb
  ring_nf at hm hb' hr ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Install Control

variable {K A R B C S : Type} [Field K] [Fintype A] [DecidableEq A]
  [Fintype R] [Fintype B] [Fintype C] {h z : ℕ} {t : A → ℕ}

private def active (L : A → (B → Bool) → (C → Bool) → K) (D : (R → Bool) → A)
    (v : Work R B C h z t → Bool) :=
  ∏ i : Row h,
    let a := D (fun r => v (.inl (.inl (i, .inl r))))
    L a (fun b => v (.inl (.inl (i, .inr b)))) (load v a (number v (.inr i)))

omit [DecidableEq A] in
private theorem active_net (D : (R → Bool) → A) (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ L : A → (B → Bool) → (C → Bool) → K,
        Weight K (active (h := h) (z := z) (t := t) L D) (N * scale h) := by
  let J := A × C
  let Q := (R ⊕ B) ⊕ J
  let n := M + 4 * localCost 1 + 160000
  let q := 8 * 2 ^ Fintype.card Q
  refine ⟨8 * M + Fintype.card J * (5 * M + n + 2) + 2 * Fintype.card Q + q,
    fun h z t hm L => ?_⟩
  let W := Work R B C h z t
  let cols := BNet.finite_share _ (fun j : J => column_net (K := K) hm j)
  let e (ij : Row h × Q) : W ⊕ (J × Row (h + 1)) :=
    Sum.elim (fun k => .inl (.inl (.inl (ij.1, k)))) (fun k => .inr (k, up ij.1)) ij.2
  let table (v : Q → Bool) :=
    let a := D (fun r => v (.inl (.inl r)))
    L a (fun b => v (.inl (.inr b))) (fun c => v (.inr (a, c)))
  have net := ((BNet.id K W).pair cols).weight (((Weight.dense K Q table).prod h).pull e)
  convert net.mono (n := (8 * M + Fintype.card J * (5 * M + n + 2) +
    2 * Fintype.card Q + q) * scale h) ?_ using 1
  · funext v
    simp only [active, Function.comp_def, table, e, Sum.elim_inl, Sum.elim_inr, fetchColumn_up]
  · change 5 * Fintype.card W + Fintype.card W +
      (Fintype.card W + Fintype.card J * (5 * Fintype.card W + n * scale h)) +
      (Fintype.card (W ⊕ (J × Row (h + 1))) + 2 * Fintype.card (Row h × Q) + 2 ^ h * q) ≤ _
    have hc : Fintype.card (W ⊕ (J × Row (h + 1))) =
        Fintype.card W + Fintype.card J * 2 ^ (h + 1) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hc, show Fintype.card (Row h × Q) = 2 ^ h * Fintype.card Q by
      rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have h₁ := Nat.mul_le_mul_left (Fintype.card J) hm
    have h₂ := Nat.mul_le_mul_left (Fintype.card J) (rows_succ_le h)
    have h₃ := Nat.mul_le_mul_right (Fintype.card Q) (rows_le h)
    have h₄ := Nat.mul_le_mul_right q (rows_le h)
    ring_nf at hm h₁ h₂ h₃ h₄ ⊢
    omega

private def extra (a : A) (U : (C → Bool) → K) (v : Work R B C h z t → Bool) :=
  ∏ j : Row (h + 1), if j.val < t a * z then
    if number v (.inl a) ≤ j.val then U (load v a j.val) else 1 else 1

private def flags (a : A) (v : Work R B C h z t ⊕ Row (h + 1) → Bool)
    (p : Row (h + 1) × (Unit ⊕ C)) : Bool :=
  if hj : p.1.val < t a * z then
    Sum.elim (fun _ => v (.inr p.1)) (fun c => v (.inl (.inl (.inr (⟨a, ⟨p.1.val, hj⟩⟩, c))))) p.2
  else false

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem flags_depends (a : A) :
    Depends (flags (R := R) (B := B) (C := C) (h := h) (z := z) (t := t) a) 1 := by
  classical
  rintro ⟨j, k⟩
  by_cases hj : j.val < t a * z
  · cases k with
    | inl u =>
      refine ⟨{.inr j}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inl]
      exact he _ (by simp)
    | inr c =>
      refine ⟨{.inl (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c)))}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inr]
      exact he _ (by simp)
  · exact ⟨∅, by simp, fun x y _ => by simp [flags, hj]⟩

omit [DecidableEq A] in
private theorem extra_net (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ (a : A) (U : (C → Bool) → K),
        Weight K (extra (R := R) (B := B) (h := h) (z := z) (t := t) a U) (N * scale h) := by
  let q := 8 * 2 ^ Fintype.card (Unit ⊕ C)
  refine ⟨8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q), fun h z t hm a U => ?_⟩
  let W := Work R B C h z t
  let e (k : slots (word (h + 1))) : W := .inr (.inl a, k)
  let table (v : Unit ⊕ C → Bool) := if v (.inl ()) then U (v ∘ Sum.inr) else 1
  have ht := (BNet.id K W).pair ((threshold_bnet K (h + 1)).pull e)
  have net := (ht.comp ((flags_depends a).bnet K)).weight ((Weight.dense K _ table).prod (h + 1))
  convert net.mono (n := (8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q)) *
    scale h) ?_ using 1
  · funext v
    unfold extra
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < t a * z
    · have hl : load v a j.val = fun c => v (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c))) := by
        funext c
        simp [load, hj]
      simp [table, flags, e, number, Function.comp_def, hj, hl]
    · simp [table, flags, hj]
  · change 5 * Fintype.card W + Fintype.card W + (Fintype.card W +
        2 * Fintype.card (slots (word (h + 1))) + 2000 * 2 ^ (h + 1) * (h + 1 + 1)) +
      (Fintype.card (W ⊕ Row (h + 1)) + localCost 1 * Fintype.card (Row (h + 1) × (Unit ⊕ C))) +
      2 ^ (h + 1) * q ≤ _
    rw [card_slots, wd_word,
      show Fintype.card (W ⊕ Row (h + 1)) = Fintype.card W + 2 ^ (h + 1) by
        rw [Fintype.card_sum, Fintype.card_fin],
      show Fintype.card (Row (h + 1) × (Unit ⊕ C)) = 2 ^ (h + 1) * Fintype.card (Unit ⊕ C) by
        rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have hh : h + 1 ≤ scale h := by
      have hp := Nat.lt_two_pow_self (n := h)
      exact Nat.le_trans hp (rows_le h)
    have ht : 2000 * 2 ^ (h + 1) * (h + 1 + 1) ≤ 8000 * scale h := by
      unfold scale
      ring_nf
      omega
    have hk := Nat.mul_le_mul_right (1 + localCost 1 * Fintype.card (Unit ⊕ C) + q) (rows_succ_le h)
    ring_nf at hh ht hk hm ⊢
    omega

private theorem prod_prefix {m n : ℕ} (hm : m ≤ n) (f : ℕ → K) :
    (∏ i : Fin n, if i.val < m then f i.val else 1) = ∏ i : Fin m, f i.val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.prod_univ_add]
  simp

omit [Fintype R] [Fintype B] [Fintype C] in
private theorem factor_eq (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) (ht : ∀ a, t a * z ≤ 2 ^ (h + 1)) (s : S)
    (v : Input R B C h z t → Bool) :
    factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
      (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))) =
      active (fun a => L a s) D (prepare D v) * ∏ a, extra a (U a s) (prepare D v) := by
  have hload (a : A) (j : ℕ) : load (prepare D v) a j =
      if hj : j < t a * z then (fun c => v (.inr (⟨a, ⟨j, hj⟩⟩, c))) else default := by
    funext c
    by_cases hj : j < t a * z <;> simp [load, prepare, hj]
  unfold factor
  apply congrArg₂ (· * ·)
  · simp only [active, number_prepare, Sum.elim_inr, hload]
    rfl
  · rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro a _
    unfold extra
    rw [prod_prefix (ht a) (fun j => if number (prepare D v) (.inl a) ≤ j then
      U a s (load (prepare D v) a j) else 1)]
    apply Finset.prod_congr rfl
    intro j _
    simp only [number_prepare, Sum.elim_inl, hload, dite_eq_left j.isLt]

theorem factor_net (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) → ∀ s,
      Weight K (fun v : Input R B C h z t → Bool =>
        factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
          (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))))
        (N * 2 ^ h * (h + 1) ^ 3) := by
  obtain ⟨M, hM⟩ := work_size (A := A) (R := R) (B := B) (C := C)
  obtain ⟨N, hN⟩ := active_net (K := K) (B := B) (C := C) D M
  obtain ⟨P, hP⟩ := extra_net (K := K) (A := A) (R := R) (B := B) (C := C) M
  let cost := 13 * M + 2 * Fintype.card R + rankCost R A + N + Fintype.card A * (5 * M + P)
  refine ⟨cost, fun h z t ht s => ?_⟩
  have hm := hM h z t ht
  have ha := hN h z t hm (fun a => L a s)
  have he := Weight.finite_product _ (fun a => hP h z t hm a (U a s))
  have net := (prepare_net (K := K) D hm).weight (ha.mul he)
  rw [mul_assoc]
  change Weight K _ (cost * scale h)
  convert net.mono (n := cost * scale h) ?_ using 1
  · exact funext (factor_eq L U D ht s)
  · have := Nat.mul_le_mul_left (Fintype.card A) hm
    unfold cost
    ring_nf at hm this ⊢
    omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical

theorem half_independent (k V I : Type) [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [Fintype V] [Fintype I] [DecidableEq I]
    (h : Fintype.card I < Module.finrank k V) :
    Fintype.card (I → V) ≤
      2 * (Finset.univ.filter (fun x : I → V => LinearIndependent k x)).card := by
  let D := {x : I → V // ¬ LinearIndependent k x}
  choose c hc hn using fun x : D => Fintype.not_linearIndependent_iff.mp x.2
  have correction (a : I → k) (ha : ∃ i, a i ≠ 0) (v : V) :
      ∃ y : I → V, ∑ i, a i • y i = v := by
    obtain ⟨j, hj⟩ := ha
    refine ⟨fun i => if i = j then (a j)⁻¹ • v else 0, ?_⟩
    simp [smul_ite, hj]
  choose! t ht using correction
  let f (p : D × V) : (I → k) × (I → V) :=
    (c p.1, p.1.val + t (c p.1) p.2)
  have recover (p : D × V) : ∑ i, (f p).1 i • (f p).2 i = p.2 := by
    simp only [f, Pi.add_apply, smul_add, Finset.sum_add_distrib, hc, ht _ (hn p.1), zero_add]
  have hinj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, v⟩ he
    have huv : u = v := by
      have hu := recover (x, u)
      rw [he, recover] at hu
      exact hu.symm
    subst v
    have hxy : c x = c y := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    simp only [f, hxy] at hs
    exact Prod.ext (Subtype.ext (add_right_cancel hs)) rfl
  have hb := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_prod] at hb
  have hd : 2 * Fintype.card (I → k) ≤ Fintype.card V := by
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := k) (V := V)]
    calc
      _ ≤ Fintype.card k * Fintype.card k ^ Fintype.card I :=
        Nat.mul_le_mul_right _ Fintype.one_lt_card
      _ = Fintype.card k ^ (Fintype.card I + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos h
  have hbad : 2 * Fintype.card D ≤ Fintype.card (I → V) := by
    apply Nat.le_of_mul_le_mul_right (c := Fintype.card (I → k)) _ Fintype.card_pos
    calc
      _ = Fintype.card D * (2 * Fintype.card (I → k)) := by ac_rfl
      _ ≤ Fintype.card D * Fintype.card V := Nat.mul_le_mul_left _ hd
      _ ≤ _ := hb.trans_eq (Nat.mul_comm _ _)
  rw [show Fintype.card D = _ from Fintype.card_subtype_compl _, Fintype.card_subtype] at hbad
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

namespace Shape

abbrev Req (s : Shape N) := BallShape.Requests (Fin s.1.val) A

def prices (s : Shape N) (μ d M : ℕ) (x : s.Req A → ℕ) : s.2.Goods A → ℝ
  | .inl none => price μ d (x none)
  | .inl (some a) => price μ M (x (some a))
  | .inr _ => 1

end Shape

namespace Market

def localStock (z : b.Request A → ℕ) (i : I) : (b.code i).Req A → ℕ := z ∘ b.request A i

def neighbors (i : I) := (b.support i).biUnion fun x => univ.filter fun j => x ∈ b.support j

theorem count_neighbors (i : I) : (b.neighbors i).card ≤ N * N := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ b.support i, N := sum_le_sum fun x _ => b.count_support x
    _ ≤ N * N := by simpa using Nat.mul_le_mul_right N (b.card_support i)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_surj (x : b.Request A) : ∃ i t, b.request A i t = x := by
  rcases x with i | ⟨⟨_, ⟨i, v⟩, rfl⟩, j⟩
  · exact ⟨i, none, rfl⟩
  · exact ⟨i, some (v, j), rfl⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_injective : Function.Injective (b.localStock A) := by
  intro z w h
  funext x
  obtain ⟨i, t, rfl⟩ := b.request_surj A x
  exact congrFun (congrFun h i) t

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_rates (z : b.Request A → ℕ) (μ d M : ℕ) (i : I) :
    b.rates A (fun x => price μ (b.cap A d M x) (z x)) ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := by
  funext x
  rcases x with (_ | ⟨v, j⟩) | e <;> rfl

omit [DecidableEq S] in
theorem overlap_neighbor [Nonempty S] (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A)
    (he : b.request A i x = b.request A j y) : j ∈ b.neighbors i :=
  mem_biUnion.mpr ⟨b.home A (b.request A i x), b.home_mem A i (.inl x) _ rfl,
    mem_filter.mpr ⟨mem_univ _, he.symm ▸ b.home_mem A j (.inl y) _ rfl⟩⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_eq (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A) :
    b.request A i x = b.request A j y ↔
      match x, y with
      | none, none => i = j
      | some (a, k), some (c, l) => k = l ∧ ∀ s, b.name i (a s) = b.name j (c s)
      | _, _ => False := by
  cases x <;> cases y <;> simp [request, Prod.ext_iff, Subtype.ext_iff, funext_iff, and_comm]

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} (a : Atlas N A M ρ)

namespace Atlas

abbrev Branch (s : Shape N) (m : ℕ) (q : a.menu s) :=
  ↥(histograms q.val.move.letter (m + Fintype.card q.val.move.letter))

abbrev Record (s : Shape N) (m : ℕ) := Option (Σ q : a.menu s, a.Branch s m q)

def entry (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : a.menu s :=
  ⟨a.select s p h, (a.selected s p h).1⟩

def Valid (s : Shape N) (m : ℕ) (p : s.2.Goods A → ℝ) (r : a.Record s m) : Prop :=
  if h : a.Enabled s p then ∃ j, r = some ⟨a.entry s p h, j⟩ else r = none

def changeAt (s : Shape N) (m : ℕ) (r : a.Record s m) (put : Bool) (j : s.2.Goods A) : ℕ :=
  match r with
  | none => 0
  | some ⟨q, h⟩ =>
    if put then q.val.output (s.2.links A) (m + Fintype.card q.val.move.letter) h.val j
    else Stock.copies q.val.demand (q.val.move.block * m) j

end Atlas

namespace Market
variable (b : Market I N) (p : b.Request A → ℝ) (m : ℕ)

def live (i : b.active a p) : a.menu (b.code i) :=
  a.entry _ (b.rates A p ∘ b.assign A i) (mem_filter.mp i.property).2

def record (j : (b.policy a p m).choice) (i : I) : a.Record (b.code i) m :=
  if h : i ∈ b.active a p then some ⟨b.live a p ⟨i, h⟩, j ⟨i, h⟩⟩ else none

theorem record_active (j : (b.policy a p m).choice) (i : b.active a p) :
    b.record a p m j i = some ⟨b.live a p i, j i⟩ := dite_eq_left i.property

theorem record_valid (j : (b.policy a p m).choice) (i : I) :
    a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (b.record a p m j i) := by
  by_cases he : a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)
  · let u : b.active a p := ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    rw [Atlas.Valid, dite_eq_left he]
    exact ⟨j u, b.record_active a p m j u⟩
  · rw [Atlas.Valid, dite_eq_right he]
    have hi : i ∉ b.active a p := fun h => he (mem_filter.mp h).2
    exact dite_eq_right hi

theorem record_injective : Function.Injective (b.record a p m) := by
  intro u v h
  funext i
  have he := congrFun h i.val
  rw [record_active, record_active] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

theorem exists_record (r : ∀ i, a.Record (b.code i) m)
    (h : ∀ i, a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i)) :
    ∃! j, b.record a p m j = r := by
  have each (i : b.active a p) : ∃ j : (b.localMove a p m i).choice, r i = some ⟨b.live a p i, j⟩ := by
    have he := h i.val
    rw [Atlas.Valid, dite_eq_left (mem_filter.mp i.property).2] at he
    exact he
  choose j hj using each
  have he : b.record a p m j = r := by
    funext i
    by_cases hi : i ∈ b.active a p
    · exact (b.record_active a p m j ⟨i, hi⟩).trans (hj ⟨i, hi⟩).symm
    · have hv := h i
      have hn : ¬ a.Enabled (b.code i) (b.rates A p ∘ b.assign A i) :=
        fun hh => hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
      rw [Atlas.Valid, dite_eq_right hn] at hv
      exact (dite_eq_right hi).trans hv.symm
  exact ⟨j, he, fun _ h => b.record_injective a p m (h.trans he.symm)⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (p : b.Request A → ℝ) (m : ℕ)

def sent (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :=
  ∑ y ∈ univ.filter (fun y => b.request A j y = x), a.changeAt (b.code j) m r put (.inl y)

omit [Fintype I] in
private theorem sent_collect (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :
    b.sent a m j r put x =
      Stock.collect (b.assign A j) (a.changeAt (b.code j) m r put) (.inl x) := by
  simp only [sent, Stock.collect, sum_filter]
  rw [Fintype.sum_sum_type]
  simp [assign]

theorem sent_active (j : b.active a p) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A) :
    b.sent a m j (b.record a p m u j) put x =
      if put then (b.localMove a p m j).put (u j) x else (b.localMove a p m j).take x := by
  rw [sent_collect, record_active]
  cases put <;> simp only [Bool.false_eq_true, ↓reduceIte, localMove,
    Proposal.flex, Proposal.trade, Function.comp_apply] <;> congr

theorem sent_inactive (j : I) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A)
    (hj : j ∉ b.active a p) : b.sent a m j (b.record a p m u j) put x = 0 := by
  rw [show b.record a p m u j = none from dite_eq_right hj]
  exact sum_eq_zero fun _ _ => rfl

variable [Nonempty S]

def incoming (r : ∀ i, a.Record (b.code i) m) (put : Bool) (i : I) (x : (b.code i).Req A) :=
  ∑ j ∈ b.neighbors i, b.sent a m j (r j) put (b.request A i x)

theorem incoming_eq (u : (b.policy a p m).choice) (put : Bool) (i : I) (x : (b.code i).Req A) :
    b.incoming a m (b.record a p m u) put i x =
      if put then (b.policy a p m).put u (b.request A i x)
      else (b.policy a p m).take (b.request A i x) := by
  let f j := b.sent a m j (b.record a p m u j) put (b.request A i x)
  change (∑ j ∈ b.neighbors i, f j) = _
  calc
    _ = ∑ j, f j := sum_subset (subset_univ _) fun j _ hj =>
      sum_eq_zero fun y hy => (hj (b.overlap_neighbor A i j x y (mem_filter.mp hy).2.symm)).elim
    _ = ∑ j ∈ b.active a p, f j :=
      (sum_subset (subset_univ _) fun j _ hj => b.sent_inactive a p m j u put _ hj).symm
    _ = ∑ j : b.active a p, f j := (sum_coe_sort _ _).symm
    _ = _ := by
      simp only [f, sent_active]
      cases put <;> rfl

def localNext (r : ∀ i, a.Record (b.code i) m) (i : I)
    (v : (b.code i).Req A → ℕ) (x : (b.code i).Req A) : ℕ :=
  v x - b.incoming a m r false i x + b.incoming a m r true i x + if x = none then 1 else 0

theorem localNext_eq (u : (b.policy a p m).choice) (z : b.Request A → ℕ) (i : I) :
    b.localNext a m (b.record a p m u) i (b.localStock A z i) =
      b.localStock A ((b.policy a p m).next z u + Stock.copies (b.payload A) 1) i := by
  funext x
  simp only [localNext, incoming_eq, Bool.false_eq_true, ↓reduceIte,
    localStock, Function.comp_apply, Pi.add_apply, Intervention.next]
  congr 1
  rcases x with _ | ⟨v, j⟩ <;> simp [Stock.copies, payload, request]

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (μ d m : ℕ)

abbrev stockPrice (z : b.Request A → ℕ) (x : b.Request A) := price μ (b.cap A d M x) (z x)

def Checks (v : (i : I) → (b.code i).Req A → ℕ)
    (r : ∀ i, a.Record (b.code i) m) (w : (i : I) → (b.code i).Req A → ℕ) : Prop :=
  ∀ i, a.Valid (b.code i) m ((b.code i).prices A μ d M (v i)) (r i) ∧
    w i = b.localNext a m r i (v i)

def after (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) : b.Request A → ℕ :=
  (b.decision a μ d m z).next z u + Stock.copies (b.payload A) 1

theorem checks_iff (z : b.Request A → ℕ) (r : ∀ i, a.Record (b.code i) m)
    (w : (i : I) → (b.code i).Req A → ℕ) :
    b.Checks a μ d m (b.localStock A z) r w ↔
      ∃! u : (b.decision a μ d m z).choice,
        b.record a (b.stockPrice (M := M) μ d z) m u = r ∧ w = b.localStock A (b.after a μ d m z u) := by
  let p := b.stockPrice (M := M) μ d z
  have he (i) : b.rates A p ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := b.localStock_rates A z μ d M i
  constructor
  · intro h
    have hv (i) : a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i) := by
      rw [he]
      exact (h i).1
    obtain ⟨u, hu, hh⟩ := b.exists_record a p m r hv
    refine ⟨u, ⟨hu, funext fun i => ?_⟩, fun j hj => hh j hj.1⟩
    rw [(h i).2, ← hu]
    exact b.localNext_eq a p m u z i
  · rintro ⟨u, ⟨rfl, rfl⟩, _⟩ i
    rw [← he]
    exact ⟨b.record_valid a p m u i, (b.localNext_eq a p m u z i).symm⟩

theorem after_bound (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) (i : b.Request A) :
    b.after a μ d m z u i ≤ z i + N * (2 * a.capacity * m) + 1 := by
  let p := b.stockPrice (M := M) μ d z
  have hp (i) : p i ≤ M := by
    refine price_le.trans ?_
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have he := b.local_efficient a p m room hm hp
  have h := (Intervention.parallel_bounds _ (b.local_overlap a p m) he i).2.2 u
  have hb : Stock.copies (b.payload A) 1 i ≤ 1 := by unfold Stock.copies; split <;> simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) h) hb

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

abbrev Key (N : ℕ) (A : Finset (Tensor K S)) := Σ s : Shape N, s.Req A

namespace Market

variable (b : Market I N) (A : Finset (Tensor K S))

structure Ports (t : ℕ) where
  addr : Fin (2 ^ t) → I → I
  use : I → Finset (Fin (2 ^ t))
  image : ∀ i, (use i).image (fun j => addr j i) = b.neighbors i
  distinct : ∀ i, Set.InjOn (fun j => addr j i) (use i)

def mask {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x y : Key N A) : Bool :=
  decide (j ∈ g.use i ∧ ∃ u v, x = ⟨b.code i, u⟩ ∧ y = ⟨b.code (g.addr j i), v⟩ ∧
    b.request A i u = b.request A (g.addr j i) v)

theorem mask_test {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x : (b.code i).Req A) (y : (b.code (g.addr j i)).Req A) :
    b.mask A g i j ⟨_, x⟩ ⟨_, y⟩ = true ↔
      j ∈ g.use i ∧ b.request A i x = b.request A (g.addr j i) y := by
  rw [mask, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, x', y', hx, hy, he⟩
    rw [eq_of_heq (Sigma.mk.inj hx).2, eq_of_heq (Sigma.mk.inj hy).2]
    exact ⟨hu, he⟩
  · exact fun h => ⟨h.1, x, y, rfl, rfl, h.2⟩

end Market

namespace Atlas
variable (a : Atlas N A M ρ) (m t R : ℕ)

abbrev Cell (s : Shape N) :=
  (s.Req A → Fin (R + 1)) × a.Record s m × (s.Req A → Fin (R + 1))

abbrev Packet := (Σ s : Shape N, a.Cell m R s) × (Fin (2 ^ t) → Key N A → Key N A → Bool)

instance : Fintype (a.Packet m t R) := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  have _ (s : Shape N) : Finite (a.Record s m) := inferInstance
  have _ (s : Shape N) : Finite (a.Cell m R s) := inferInstance
  have _ : Finite (Key N A) := inferInstance
  exact Fintype.ofFinite _

def received (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R)
    (put : Bool) (u : x.1.1.Req A) : ℕ :=
  ∑ j, ∑ v ∈ univ.filter (fun v => x.2 j ⟨_, u⟩ ⟨(y j).1.1, v⟩ = true),
    a.changeAt (y j).1.1 m (y j).1.2.2.1 put (.inl v)

def test (μ d : ℕ) (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R) : Prop :=
  a.Valid x.1.1 m (x.1.1.prices A μ d M fun u => (x.1.2.1 u).val) x.1.2.2.1 ∧
    ∀ u, (x.1.2.2.2 u).val =
      (x.1.2.1 u).val - a.received m t R x y false u + a.received m t R x y true u +
        if u = none then 1 else 0

end Atlas
namespace Market

variable (b : Market I N) (a : Atlas N A M ρ) {m t R : ℕ} (g : b.Ports t)
  (c : (i : I) → a.Cell m R (b.code i))

def packet (i : I) : a.Packet m t R := (⟨b.code i, c i⟩, b.mask A g i)

theorem received_eq (put : Bool) (i : I) (u : (b.code i).Req A) :
    a.received m t R (b.packet a g c i) (fun j => b.packet a g c (g.addr j i)) put u =
      b.incoming a m (fun j => (c j).2.1) put i u := by
  rw [incoming, ← g.image i, sum_image (g.distinct i)]
  change (∑ j, ∑ v ∈ univ.filter (fun v => b.mask A g i j ⟨_, u⟩ ⟨b.code (g.addr j i), v⟩ = true),
    a.changeAt (b.code (g.addr j i)) m (c (g.addr j i)).2.1 put (.inl v)) = _
  simp only [mask_test]
  rw [← sum_subset (subset_univ (g.use i)) (fun j _ hj => by simp [hj])]
  refine sum_congr rfl fun j hj => ?_
  simp only [hj, true_and, sent, eq_comm]

theorem checked (μ d : ℕ) :
    (∀ i, a.test m t R μ d (b.packet a g c i) (fun j => b.packet a g c (g.addr j i))) ↔
    b.Checks a μ d m (fun i x => ((c i).1 x).val) (fun i => (c i).2.1)
      (fun i x => ((c i).2.2 x).val) := by
  simp only [Atlas.test, Checks, funext_iff, localNext]
  refine forall_congr' fun i => and_congr Iff.rfl (forall_congr' fun u => ?_)
  erw [received_eq, received_eq]
  rfl

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring
open scoped Classical

private theorem dyadic_round (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.clog 2 n) ≤ n * 2 := by
  cases he : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le

private theorem group_chart (A D : Type) [Fintype A] [Fintype D] [Nonempty D] (h b : ℕ)
    (hb : b ≤ h) (hd : Fintype.card D ≤ 2 ^ b) (ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1)) :
    ∃ f : A × D ↪ B (h + 2 - b) × B b, ∀ i j : A × D, i.1 = j.1 → (f i).1 = (f j).1 := by
  let t := Nat.clog 2 (Fintype.card D)
  have ht : t ≤ b := Nat.clog_le_of_le_pow hd
  have hd' : Fintype.card A * 2 ^ t ≤ 2 ^ (h + 2) := calc
    _ ≤ Fintype.card A * (Fintype.card D * 2) :=
      Nat.mul_le_mul_left _ (dyadic_round _ Fintype.card_pos)
    _ ≤ 2 ^ (h + 1) * 2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ha
    _ = _ := (pow_succ _ _).symm
  obtain ⟨a⟩ : Nonempty (A ↪ B (h + 2 - b) × B (b - t)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
    rwa [← pow_add, show h + 2 - b + (b - t) + t = h + 2 by omega]
  obtain ⟨d⟩ : Nonempty (D ↪ B t) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let f : B (b - t) × B t ≃ B b := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel ht])
  let g := (a.prodMap d).trans ((Equiv.prodAssoc _ _ _).toEmbedding.trans
    ((Equiv.refl _).prodCongr f).toEmbedding)
  exact ⟨g, fun _ _ he => congrArg (fun i => (a i).1) he⟩

theorem Routes.grouping {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    {g : controllers F T.embed} (hg : g ∈ T.params.core) (h b : ℕ)
    (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) :
    ∃ f : B (h + 1) ↪ B (h + 2 - b) × B b, ∀ σ i, (f ((T.action h σ).smul g i)).1 = (f i).1 := by
  obtain ⟨A, D, _, _, s, hd, hs⟩ := T.groups g hg h
  have : Nonempty D := ⟨(s (Classical.arbitrary _)).2⟩
  have ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr s]
    exact (T.size h).2.le
  obtain ⟨u, hu⟩ := group_chart A D h b hb' (hd.trans (Nat.pow_le_pow_right (by decide) hb)) ha
  obtain ⟨v⟩ : Nonempty (B (h + 1) ↪ B (h + 2 - b) × B b) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair ((T.embed h).trans v) (s.toEmbedding.trans u)
    ((T.embed h).trans v).injective (s.toEmbedding.trans u).injective
  let f := v.trans p.toEmbedding
  have he (i : T.labels h) : f (T.embed h i) = u (s i) := hp i
  refine ⟨f, fun σ i => ?_⟩
  let q := g.val h (σ.viaEmbedding (T.base h))
  change (f (q.viaEmbedding (T.embed h) i)).1 = _
  by_cases hi : i ∈ Set.range (T.embed h)
  · obtain ⟨j, rfl⟩ := hi
    rw [Equiv.Perm.viaEmbedding_apply, he, he]
    exact hu _ _ (hs _ _)
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]

theorem Routes.portGroup {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    (h b p : ℕ) (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) (f : B p → T.params.core) :
    ∃ group : B (h + 1) × B p → ℕ,
      (∀ i, (Finset.univ.filter (fun k => group k = i)).card ≤ 2 ^ (b + p)) ∧
      ∀ σ x y i j, f i = f j → (T.action h σ).smul (f i).val x = y →
        group (x, i) = group (y, j) := by
  choose d hd using fun g : T.params.core => T.grouping g.property h b hb hb'
  let group := fun k : B (h + 1) × B p => (d (f k.2) k.1).1.val
  refine ⟨group, ?_, ?_⟩
  · intro i
    let g := fun k : B (h + 1) × B p => ((d (f k.2) k.1).2, k.2)
    have he : (Finset.univ.filter (fun k => group k = i)).card ≤
        (Finset.univ : Finset (B b × B p)).card := by
      refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨x, j⟩ hx ⟨y, l⟩ hy hxy
      obtain ⟨he, rfl⟩ := Prod.mk.inj hxy
      have hh := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Prod.ext ((d (f j)).injective (Prod.ext (Fin.ext hh) he)) rfl
    simpa [pow_add] using he
  · intro σ x y i j he hh
    subst y
    change (d (f i) x).1.val = (d (f j) ((T.action h σ).smul (f i).val x)).1.val
    rw [← he, hd]

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

private theorem bound_powers {r A D : ℕ} {cost : ℕ → ℕ} {t : ℝ}
    (hA : A ≤ r) (hr : (r : ℝ) < t)
    (ha : ∀ j, cost (j + 1) ≤ r * cost j + D * A ^ j) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, (cost j : ℝ) ≤ M * t ^ j := by
  have ht : 0 < t := (Nat.cast_nonneg _).trans_lt hr
  let M := max ((cost 0 : ℝ) + 1) ((D : ℝ) / (t - r))
  have hbase : (cost 0 : ℝ) < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hstep : (r : ℝ) * M + D ≤ M * t := by
    have h : (D : ℝ) ≤ M * (t - r) :=
      (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
    linarith
  refine ⟨M, (Nat.cast_nonneg _).trans_lt hbase, ?_⟩
  intro j
  induction j with
  | zero => simpa using hbase.le
  | succ j ih =>
    have harea : (A : ℝ) ^ j ≤ t ^ j :=
      pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hA).trans hr.le) _
    calc
      (cost (j + 1) : ℝ) ≤ (r : ℝ) * cost j + D * (A : ℝ) ^ j := by exact_mod_cast ha j
      _ ≤ (r : ℝ) * (M * t ^ j) + D * t ^ j := by gcongr
      _ = ((r : ℝ) * M + D) * t ^ j := by ring
      _ ≤ (M * t) * t ^ j := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = M * t ^ (j + 1) := by rw [pow_succ', mul_assoc]

theorem side_pow {n i : ℕ} {a : ℝ} (hi : side n a ≤ i) (p : ℕ) :
    side (n ^ p) a ≤ i ^ p := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp hi) _

theorem integral_of_rank {F : Type*} [CommRing F] {n i j k r : ℕ} {a b c s : ℝ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : Integral.Rank F i j k r) (hA : max (i * j) (max (i * k) (j * k)) ≤ r) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Integral.Admissible F a b c s := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hi₀ := (side_pos (by omega) a).trans_le hi
  have hj₀ := (side_pos (by omega) b).trans_le hj
  have hs : 0 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff hn₁).mp
    rw [Real.rpow_zero]
    exact le_trans (by exact_mod_cast (Nat.mul_pos hi₀ hj₀).trans_le ((le_max_left _ _).trans hA)) hrs
  intro ε hε
  have hr' : (r : ℝ) < (n : ℝ) ^ (s + ε) :=
    hrs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn₁ (lt_add_of_pos_right s hε))
  obtain ⟨D, cost, hstep, hpad⟩ := integral_power_cost hr
  obtain ⟨M, hM, hbound⟩ := bound_powers hA hr' hstep
  refine ⟨M * (n : ℝ) ^ (s + ε), by positivity, ?_⟩
  intro m hm
  let p := Nat.log n m + 1
  have hlo : m ≤ n ^ p := (Nat.lt_pow_succ_log_self (by omega : 1 < n) m).le
  have hhi : n ^ p ≤ n * m := by
    rw [show p = Nat.log n m + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left n (Nat.pow_log_le_self n (by omega))
  have pad {a : ℝ} {i : ℕ} (ha : 0 ≤ a) (hi : side n a ≤ i) : side m a ≤ i ^ p :=
    (Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) ha)).trans
      (side_pow hi p)
  obtain ⟨t, ht, hcost⟩ := hpad p _ _ _ (pad ha hi) (pad hb hj) (pad hc hk)
  refine ⟨t, ht, ?_⟩
  calc
    (t : ℝ) ≤ (cost p : ℝ) := by exact_mod_cast hcost
    _ ≤ M * ((n : ℝ) ^ (s + ε)) ^ p := hbound p
    _ = M * ((n : ℝ) ^ p) ^ (s + ε) := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
        mul_comm (s + ε)]
    _ ≤ M * ((n : ℝ) * m) ^ (s + ε) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)) hM.le
    _ = M * (n : ℝ) ^ (s + ε) * (m : ℝ) ^ (s + ε) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

theorem admissible_of_rank {F : Type*} [Field F] {n i j k r : ℕ} {a b c s : ℝ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : RankLE F i j k r) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Admissible F a b c s := by
  have hi₀ := (side_pos (by omega) a).trans_le hi
  have hj₀ := (side_pos (by omega) b).trans_le hj
  have hk₀ := (side_pos (by omega) c).trans_le hk
  have hA : max (i * j) (max (i * k) (j * k)) ≤ r :=
    max_le (hr.area hk₀) (max_le (hr.transpose.cycle.area hj₀) (hr.cycle.area hi₀))
  exact (integral_of_rank hn ha hb hc hi hj hk hr hA hrs).field (RingHom.id F)

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem admissible_of_rank {F : Type*} [Field F] {n r : ℕ} {s : ℝ}
    (hn : 2 ≤ n) (hr : RankLE F n r) (_hs : 2 ≤ s) (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) :
    Admissible F s := by
  have h := Rectangle.admissible_of_rank hn zero_le_one zero_le_one zero_le_one
    (Rectangle.side_one n).le (Rectangle.side_one n).le (Rectangle.side_one n).le hr hrs
  simp only [Rectangle.Admissible, Rectangle.side_one] at h
  exact h

theorem admissible_three (F : Type*) [Field F] : Admissible F 3 :=
  admissible_of_rank (by decide) (Rectangle.rank_volume F 2 2 2) (by norm_num) (by norm_num)

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

variable {F : Type*} [Field F] {a b : ℝ} {n r : ℕ}

private theorem small_rank (h : Admissible F a) (hab : a < b) :
    ∃ n r : ℕ, 2 ≤ n ∧ RankLE (Rat F n) n r ∧ (r : ℝ) < (n : ℝ) ^ b := by
  let ε := (b - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, _, hC⟩ := h ε hε
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop (2 * C))).exists
  obtain ⟨m, hm, hcost⟩ := hC n (by omega)
  refine ⟨n, 2 * m, hn, bilinearize hm, ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    ((2 * m : ℕ) : ℝ) ≤ (2 * C) * (n : ℝ) ^ (a + ε) := by push_cast; linarith
    _ < (n : ℝ) ^ ε * (n : ℝ) ^ (a + ε) :=
      mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hn0 _)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn0, show ε + (a + ε) = b by dsimp [ε]; ring]

private theorem rank_area (hr : RankLE F n r) : (n : ℝ) ^ (2 : ℝ) ≤ (r : ℝ) := by
  rw [Real.rpow_two]
  exact_mod_cast rank_lower hr

theorem two_le_admissible (h : Admissible F a) : 2 ≤ a := by
  by_contra! hlt
  obtain ⟨n, r, _, hr, hp⟩ := small_rank h hlt
  exact (rank_area hr).not_gt hp

theorem two_le_omega (F : Type*) [Field F] : 2 ≤ omega F :=
  le_csInf ⟨3, admissible_three F⟩ (fun _ h => two_le_admissible h)

theorem omega_le_of_admissible (h : Admissible F a) : omega F ≤ a :=
  csInf_le ⟨2, fun _ h' => two_le_admissible h'⟩ h

theorem omega_le_of_rank {s : ℝ} (hn : 2 ≤ n) (hr : RankLE F n r)
    (hrs : (r : ℝ) ≤ (n : ℝ) ^ s) : omega F ≤ s := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  exact omega_le_of_admissible (admissible_of_rank hn hr
    ((Real.rpow_le_rpow_left_iff hn1).mp ((rank_area hr).trans hrs)) hrs)

theorem omega_lt_of_rank (hn : 2 ≤ n) (hr : RankLE F n r)
    (hrs : (r : ℝ) < (n : ℝ) ^ b) : omega F < b := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hr0 : 0 < (r : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).trans_le (rank_area hr)
  let s := Real.log (r : ℝ) / Real.log (n : ℝ)
  have hs : (n : ℝ) ^ s = r := by
    rw [Real.rpow_def_of_pos (by linarith), show Real.log (n : ℝ) * s = Real.log (r : ℝ) by
      dsimp [s]; exact mul_div_cancel₀ _ (Real.log_pos hn1).ne', Real.exp_log hr0]
  exact (omega_le_of_rank hn hr hs.ge).trans_lt ((Real.rpow_lt_rpow_left_iff hn1).mp
    (hs.trans_lt hrs))

theorem rank_of_omega_lt (h : omega F < b) :
    ∃ n r : ℕ, 2 ≤ n ∧ RankLE (Rat F n) n r ∧ (r : ℝ) < (n : ℝ) ^ b := by
  obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt ⟨3, admissible_three F⟩ h
  exact small_rank ha hab

theorem finite_specialization (h : omega F < b) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), omega k < b := by
  obtain ⟨n, r, hn, hr, hrs⟩ := rank_of_omega_lt h
  obtain ⟨k, hk, hf, hkr⟩ := specializeRank hr
  exact ⟨k, hk, hf, omega_lt_of_rank hn hkr hrs⟩

end OAI.LinearAlgebra.MatrixExponent
end
