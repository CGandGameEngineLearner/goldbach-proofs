import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book064
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book068
import Mathlib.Analysis.MeanInequalities
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S]

theorem weighted_state (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v)
    (f : Tensor E S →+* ℝ) (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ M : ITensor (constants E K) S →+ ℝ, Monotone M ∧ 0 < M 1 ∧
      (∀ A B, M (ITensor.fromBase le_rfl A * B) = f A * M B) ∧
      ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
        ∀ B, M (ITensor.scalar _ _ c * B) ≤ Real.exp (-(m : ℝ) * b) * M B := by
  let T := ITensor (constants E K) S
  let L (A : T) (n : ℤ) := Real.exp (-(n : ℝ) * b) * best f (cutoff v E n) A
  have hp (A : T) (n : ℤ) : 0 ≤ L A n :=
    mul_nonneg (Real.exp_pos _).le (best_nonneg f hf _ _)
  have sum (A : T) : Summable (L A) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · obtain ⟨C, hC⟩ := sample_bounded f hf A
      have hg := summable_geometric_of_lt_one (Real.exp_pos (-b)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
      refine Summable.of_nonneg_of_le (fun n => hp _ _) ?_ (hg.mul_right C)
      intro n
      unfold L
      rw [Int.cast_natCast, neg_mul, ← mul_neg, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (best_le _ _ _ (fun l _ => hC l)) (by positivity)
    · obtain ⟨m, hm⟩ := best_floor v f hf A
      apply (summable_nat_add_iff (m + 1)).mp
      have e : ∀ n : ℕ, L A (-(↑(n + (m + 1)) : ℤ)) = 0 := by
        intro n
        unfold L
        rw [hm _ (by push_cast; linarith), mul_zero]
      simpa only [e] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  let M : T →+ ℝ :=
    { toFun := fun A => ∑' n, L A n
      map_zero' := by simp [L, best_zero f hf]
      map_add' := fun A B => by
        rw [← (sum A).tsum_add (sum B)]
        exact tsum_congr fun n => by unfold L; rw [best_add f hf, mul_add] }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro A B h
    exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (best_mono f hf _ h)
      (Real.exp_pos _).le) (sum A) (sum B)
  · have h : 0 < L 1 0 := by simpa [L] using best_unit v f hf hv
    exact h.trans_le ((sum _).le_tsum 0 fun n _ => hp _ n)
  · intro A B
    change (∑' n, L _ n) = _ * ∑' n, L _ n
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by unfold L; rw [best_mul f hf, mul_left_comm]
  · intro c m hc B
    let A := ITensor.scalar (constants E K) S c * B
    change (∑' n, L A n) ≤ _ * ∑' n, L B n
    rw [← (Equiv.addRight m).tsum_eq (L A), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_)
      ((sum A).comp_injective (Equiv.addRight m).injective) ((sum B).mul_left _)
    change L A (n + m) ≤ _ * L B n
    unfold L
    have h := best_shift v f hf (s := ↑(n + m)) c hc B
    rw [Int.cast_add, add_sub_cancel_right] at h
    rw [Int.cast_add, Int.cast_add, neg_add_rev, add_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Prices

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S]

private theorem stable_sum {T I : Type*} [CommSemiring T] (M : T →+ ℝ) (A : I → T) (r : I → ℝ)
    (hr : ∀ i, StableLE M (A i) 1 (r i)) (u : Finset I) :
    StableLE M (∑ i ∈ u, A i) 1 (∑ i ∈ u, r i) := by
  intro x
  rw [Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => hr i x)

private theorem stable_nat {T : Type*} [CommSemiring T] (M : T →+ ℝ) {A : T} {r : ℝ}
    (h : StableLE M A 1 r) (n : ℕ) : StableLE M (A * n) 1 (n * r) := by
  intro x
  rw [mul_comm A, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg n)

theorem weighted_character (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v)
    (f : Tensor E S →+* ℝ) (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ g : ITensor (constants E K) S →+* ℝ, Monotone g ∧
      (∀ A, g (ITensor.fromBase le_rfl A) = f A) ∧
      ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
        g (ITensor.scalar _ _ c) ≤ Real.exp (-(m : ℝ) * b) := by
  classical
  let O := constants E K
  let T := ITensor O S
  obtain ⟨M, hm, h1, hf', hM⟩ := weighted_state v hv f hf b hb
  have hs (c : K) : ∃ r ≥ 0, StableLE M (ITensor.scalar O S c) 1 r := by
    obtain ⟨n, hn⟩ := exists_floor v c
    have h := hM c (-n) (by simpa using hn)
    exact ⟨_, (Real.exp_pos _).le, fun x => by rw [one_mul]; exact h x⟩
  have mono (x y : T) (h : x ≤ y) (u : T) : M (x * u) ≤ M (y * u) := by
    rw [mul_comm x, mul_comm y]
    exact hm (ITensor.mul_le_mul_left _ _ _ h)
  have lower (A : T) : A ≠ 0 → ∃ c, StableLE M 1 A c := by
    refine Quotient.inductionOn A fun a ha => ?_
    obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ITensor.ofRaw_eq_zero a).mpr he)
    obtain ⟨r, hr, h⟩ := hs (a.coeff x)⁻¹
    refine ⟨r, fun u => ?_⟩
    have e := h (ITensor.scalar O S (a.coeff x) * u)
    rw [← mul_assoc, ← ITensor.scalar_mul, inv_mul_cancel₀ hx, ITensor.scalar_one, one_mul, one_mul] at e
    rw [one_mul]
    exact e.trans (mul_le_mul_of_nonneg_left (mono _ _ (ITensor.scalar_coeff a x) _) hr)
  have upper (A : T) : ∃ c ≥ 0, StableLE M A 1 c := by
    refine Quotient.inductionOn A fun a => ?_
    let L (i : ∀ s, a.leg s) := ITensor.scalar O S (a.coeff i)
    let B := ∑ i, L i
    have hb (i : ∀ s, a.leg s) : L i ≤ B := by
      unfold B
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa only [zero_add] using ITensor.add_le_add_right _ _ (L i)
        (ITensor.zero_le (∑ j ∈ Finset.univ.erase i, L j))
    obtain ⟨n, hn⟩ := ITensor.table_bound O a.leg a.coeff B hb
    rw [ITensor.table_coeff] at hn
    choose r hr h using fun i => hs (a.coeff i)
    have h' := stable_nat M (stable_sum M L r h Finset.univ) n
    exact ⟨_, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hr i),
      fun u => (mono _ _ hn u).trans (h' u)⟩
  have test : ProductBound (fun _ : Empty => (1 : T)) (fun _ => (1 : ℝ)) M := by
    refine ⟨M 1, fun w => ?_⟩
    cases w with
    | nil => simp
    | cons i _ => exact i.elim
  obtain ⟨g, hg, _, h⟩ := character_of_products ITensor.mul_le_mul_left ITensor.zero_le
    (fun _ => zero_le_one) M hm h1 test lower upper
  refine ⟨g, hg, ?_, ?_⟩
  · intro A
    let X := ITensor.fromBase (show constants E K ≤ O from le_rfl) A
    have e : ∀ y, M (X * y) = f A * M y := hf' A
    apply le_antisymm
    · simpa only [map_one, mul_one] using h X 1 (f A) (fun u => by rw [one_mul, e])
    · rcases le_or_gt (f A) 0 with hn | hn
      · exact hn.trans (by rw [← map_zero g]; exact hg (ITensor.zero_le _))
      · have hl := h 1 X (f A)⁻¹ (fun u => by rw [one_mul, e, inv_mul_cancel_left₀ hn.ne'])
        rwa [map_one, le_inv_mul_iff₀ hn, mul_one] at hl
  · intro c m hc
    simpa only [map_one, mul_one] using h (ITensor.scalar O S c) 1 (Real.exp (-(m : ℝ) * b))
      (fun u => by rw [one_mul]; exact hM c m hc u)

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
    [Fintype S] [Nonempty S] {O V : Subring K}

theorem of_polynomial (X : S → Type) [∀ s, Fintype (X s)]
    (P : (∀ s, X s) → Polynomial K) :
    ∃ d, Family (fun a => table O X (fun x => (P x).eval a)) d := by
  classical
  obtain ⟨d, hd⟩ := (Set.finite_range (fun x => (P x).natDegree)).bddAbove
  exact ⟨d, X, inferInstance, P, fun x => hd ⟨x, rfl⟩, fun _ => rfl⟩

theorem Family.bound_constants {A : K → ITensor O S} {d : ℕ} (h : Family A d)
    (f : ITensor O S →+* ℝ) (hf : Monotone f) (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    (hv : constants E K ≤ V) {r : ℝ} (hr : ∀ a ∈ constants E K, f (A a) ≤ r)
    (c : K) (hc : c ∈ V) : f (A c) ≤ r := by
  let φ := algebraMap E K
  have hi (t : E) : φ t ∈ constants E K := ⟨t, rfl⟩
  refine h.bound_scalar f hf hV φ φ.injective (fun i => hv (hi i)) ?_ (fun i => hr _ (hi i)) c hc
  intro i j
  rw [← map_sub, ← map_inv₀]
  exact hv (hi _)

theorem bound_grid {I : Type} [Fintype I] [DecidableEq I] (A : (I → K) → ITensor O S)
    (ha : ∀ x i, ∃ d, Family (fun c => A (Function.update x i c)) d)
    (f : ITensor O S →+* ℝ) (hf : Monotone f) (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    (hv : constants E K ≤ V) {r : ℝ} (hr : ∀ x, (∀ i, x i ∈ constants E K) → f (A x) ≤ r)
    (x : I → K) (hx : ∀ i, x i ∈ V) : f (A x) ≤ r := by
  have H (t : Finset I) (y : I → K) (hy : ∀ i, y i ∈ V)
      (hg : ∀ i ∉ t, y i ∈ constants E K) : f (A y) ≤ r := by
    induction t using Finset.induction_on generalizing y with
    | empty => exact hr y fun i => hg i (by simp)
    | @insert i t _ ih =>
      obtain ⟨_, hi⟩ := ha y i
      have hb (c : K) (hc : c ∈ constants E K) : f (A (Function.update y i c)) ≤ r := by
        apply ih
        · intro j
          by_cases h : j = i
          · simpa [h] using hv hc
          · simpa [Function.update_of_ne h] using hy j
        · intro j hj
          by_cases h : j = i
          · simpa [h] using hc
          · simpa [Function.update_of_ne h] using hg j (by simp [hj, h])
      simpa using hi.bound_constants f hf hV hv hb (y i) (hy i)
  exact H Finset.univ x hx fun _ h => (h (Finset.mem_univ _)).elim

theorem integral_mono (f : ITensor (constants E K) S →+* ℝ) (hf : Monotone f)
    (hv : constants E K ≤ V) (hs : ∀ c ∈ V, f (scalar _ _ c) ≤ 1)
    {A B : Raw K S} (h : Restricts V A B) : f (ofRaw B) ≤ f (ofRaw A) := by
  classical
  let I := Σ s, B.leg s × A.leg s
  let X (l : I → K) := table (constants E K) B.leg
    (fun x => ∑ i : A.term, ∏ s, ∑ y, l ⟨s, x s, y⟩ * A.factor i s y)
  have hp (l : I → K) (j : I) : ∃ d, Family (fun c => X (Function.update l j c)) d := by
    let L (i : I) := if i = j then Polynomial.X else Polynomial.C (l i)
    have e (i : I) (c : K) : (L i).eval c = Function.update l j c i := by
      by_cases h : i = j <;> simp [L, h]
    let P (x : ∀ s, B.leg s) :=
      ∑ i : A.term, ∏ s, ∑ y, L ⟨s, x s, y⟩ * Polynomial.C (A.factor i s y)
    obtain ⟨d, hd⟩ := of_polynomial (O := constants E K) B.leg P
    refine ⟨d, ?_⟩
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, e] using hd
  have hr (l : I → K) (hl : ∀ i, l i ∈ constants E K) : f (X l) ≤ f (ofRaw A) := by
    apply hf
    refine ⟨fun s x y => l ⟨s, x, y⟩, fun _ _ _ => hl _, fun x => ?_⟩
    exact Raw.coeff_ofTable _ _ _
  obtain ⟨L, hL, he⟩ := h
  let l (i : I) := L i.1 i.2.1 i.2.2
  have hh := bound_grid X hp f hf hs hv hr l (fun i => hL _ _ _)
  have e : X l = ofRaw B := by
    unfold X l
    rw [← table_coeff (constants E K) B]
    exact congrArg _ (funext he).symm
  rwa [e] at hh

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S T R : Type} [Field K] {O : Subring K}
  [Fintype S] [Fintype T] [Fintype R] [DecidableEq S] [DecidableEq T] [DecidableEq R]

def place (f : T → S) : ITensor O T → ITensor O S :=
  Quotient.map (Raw.group f) fun _ _ h => ⟨h.1.group f, h.2.group f⟩

theorem place_ofRaw (f : T → S) (A : Raw K T) :
    place f (ofRaw (O := O) A) = ofRaw (A.group f) := rfl

theorem place_mono (f : T → S) : Monotone (place (O := O) f) :=
  fun A B => Quotient.inductionOn₂ A B fun _ _ h => Restricts.group h f

theorem place_zero (f : T → S) : place f (0 : ITensor O T) = 0 :=
  ofRaw_eq (Raw.integral_group_zero f)

theorem place_one (f : T → S) : place f (1 : ITensor O T) = 1 :=
  ofRaw_eq (Raw.integral_group_one f)

theorem place_mul (f : T → S) (A B : ITensor O T) :
    place f (A * B) = place f A * place f B :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.integral_group_mul f a b)

theorem place_id (A : ITensor O S) : place id A = A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.integral_group_id a)

theorem place_comp (f : T → S) (g : R → T) (A : ITensor O R) :
    place (f ∘ g) A = place f (place g A) :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.integral_group_comp f g a)

theorem place_inl [Nonempty S] (A : ITensor O S) :
    place (Sum.inl : S → S ⊕ T) A = pad T A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.integral_group_inl a)

def group (f : T → S) (hf : Function.Surjective f) : ITensor O T →+* ITensor O S where
  toFun := place f
  map_zero' := place_zero f
  map_one' := place_one f
  map_mul' := place_mul f
  map_add' A B := Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.integral_group_add f hf a b)

theorem place_eq_group (f : T → S) (hf : Function.Surjective f) (A : ITensor O T) :
    place f A = group f hf A := rfl

theorem group_mono (f : T → S) (hf : Function.Surjective f) :
    Monotone (group (O := O) f hf) := place_mono f

theorem group_pad [Nonempty S] (f : S ⊕ T → S) (hf : Function.Surjective f)
    (h : ∀ s, f (.inl s) = s) (A : ITensor O S) :
    group f hf (pad T A) = A := by
  rw [← place_eq_group, ← place_inl, ← place_comp, show f ∘ Sum.inl = id from funext h, place_id]

theorem place_add_le [Nonempty T] (f : T → S) (A B : ITensor O T) :
    place f (A + B) ≤ place f A + place f B := by
  let g : T ⊕ S → S := Sum.elim f id
  have hg : Function.Surjective g := fun s => ⟨.inr s, rfl⟩
  have he (X : ITensor O T) : place f X = group g hg (pad S X) := by
    rw [← place_eq_group, ← place_inl, ← place_comp]
    rfl
  rw [he, he, he, ← (group g hg).map_add]
  exact group_mono g hg ((padding S).pad_add_le A B)

theorem place_scalar [Nonempty S] [Nonempty T] (f : T → S) (c : K) :
    place f (scalar O T c) = scalar O S c := by
  apply ofRaw_eq
  refine equiv_coeff (fun s => Equiv.ofUnique (Raw.Fiber f s → Unit) Unit) fun x => ?_
  erw [Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable]

variable {E : Type} [Field E] [Algebra E K] (hO : constants E K ≤ O)

theorem place_fromBase (f : T → S) (A : Tensor E T) :
    place f (fromBase hO A) = fromBase hO (Tensor.place f A) := by
  refine Quotient.inductionOn A fun a => ofRaw_eq ?_
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
  exact (map_prod (algebraMap E K) _ _).symm

abbrev wire (a b : S) (n : ℕ) : ITensor O S := fromBase hO (Tensor.wire E a b n)

theorem place_wire (f : T → S) (a b : T) (n : ℕ) :
    place f (wire hO a b n) = wire hO (f a) (f b) n := by
  simp only [wire, place_fromBase, Tensor.place_wire]

theorem wire_ofRaw (a b : S) (n : ℕ) :
    wire hO a b n = ofRaw (Raw.wire K a b n) := by
  apply ofRaw_eq
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
  change Fin n at i x
  change algebraMap E K (if x = Raw.port {a, b} s i then 1 else 0) =
    if x = Raw.port {a, b} s i then 1 else 0
  split <;> simp

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral Prices

variable {E K S U : Type} [Field E] [Field K] [Algebra E K]
  [Fintype S] [Nonempty S] [Fintype U] {O : Subring K} (hv : constants E K ≤ O)

theorem fromBase_table (X : S → Type) [∀ s, Fintype (X s)] (u : (∀ s, X s) → E) :
    fromBase hv (Tensor.ofRaw (Raw.ofTable X u)) = table O X (fun x => algebraMap E K (u x)) := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_map, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

variable [Infinite E] (f : Tensor E S →+* ℝ) (g : ITensor O S →+* ℝ)
    (hg : Monotone g) (he : ∀ A, g (fromBase hv A) = f A)
include hg he

theorem lift_test (A : Tensor E (S ⊕ U)) {r : ℝ}
    (h : ∀ B, Tensor.pad U B ≤ A → f B ≤ r)
    (B : ITensor O S) (hB : pad U B ≤ fromBase hv A) : g B ≤ r := by
  classical
  revert h hB
  refine Quotient.inductionOn₂ A B fun a b h hB => ?_
  let φ := algebraMap E K
  let I := Σ s, (Raw.pad U b).leg s × a.leg s
  let w (x : ∀ s, b.leg s) : ∀ s, (Raw.pad U b).leg s := Sum.rec x (fun _ => ())
  let X (l : I → K) := table O b.leg
    (fun x => ∑ i : a.term, ∏ s, ∑ y, l ⟨s, w x s, y⟩ * φ (a.factor i s y))
  have hp (l : I → K) (j : I) : ∃ d, Family (fun c => X (Function.update l j c)) d := by
    let L (i : I) := if i = j then Polynomial.X else Polynomial.C (l i)
    have e (i : I) (c : K) : (L i).eval c = Function.update l j c i := by
      by_cases h : i = j <;> simp [L, h]
    let P (x : ∀ s, b.leg s) :=
      ∑ i : a.term, ∏ s, ∑ y, L ⟨s, w x s, y⟩ * Polynomial.C (φ (a.factor i s y))
    obtain ⟨d, hd⟩ := of_polynomial (O := O) b.leg P
    refine ⟨d, ?_⟩
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, e] using hd
  have hr (l : I → K) (hl : ∀ i, l i ∈ constants E K) : g (X l) ≤ r := by
    choose v ev using hl
    let F (x : ∀ s, b.leg s) := ∑ i : a.term, ∏ s, ∑ y, v ⟨s, w x s, y⟩ * a.factor i s y
    let C := Raw.ofTable b.leg F
    have e : X l = fromBase hv (Tensor.ofRaw C) := by
      rw [show C = Raw.ofTable _ F from rfl, fromBase_table]
      unfold X F
      simp only [map_sum, map_prod, map_mul, ev]
      rfl
    rw [e, he]
    apply h
    refine ⟨fun s x y => v ⟨s, x, y⟩, fun x => ?_⟩
    erw [Raw.pad_coeff, Raw.coeff_ofTable]
    have hx : w (fun s => x (.inl s)) = x := by funext j; cases j <;> rfl
    unfold F
    rw [hx]
  obtain ⟨L, hi, hL⟩ := hB
  let l (i : I) := L i.1 i.2.1 i.2.2
  have hz := bound_grid X hp g hg (fun c hc => by simpa using hg (scalar_le_one O c hc)) hv hr
    l (fun i => hi _ _ _)
  have e : X l = ofRaw b := by
    rw [← table_coeff O b]
    unfold X
    apply congrArg
    funext x
    have H := hL (w x)
    rw [Raw.pad_coeff] at H
    exact H.symm
  rw [e] at hz
  exact hz

theorem lift_assisted (hf : Monotone f) (A : Tensor E (S ⊕ U)) :
    assisted (pad U) g (fromBase hv A) ≤ Tensor.assisted f A := by
  obtain ⟨k, hk, ek, ea⟩ := (Tensor.assisted_minimum f hf A).1
  refine ((extensionData g hg).test_iff _ _).mpr fun n B hB => ?_
  rw [← map_pow] at hB
  refine lift_test hv f g hg he _ ?_ B hB
  intro C hC
  rw [← ea, ← map_pow, ← ek]
  exact hk hC

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor

open Prices Motion K0 Finset
open scoped Classical

variable {E S U : Type} [Field E] [Fintype S] [Nonempty S] [Fintype U]

theorem scalar_bound {K : Type} [Field K] {v : AddValuation K (WithTop ℚ)}
    {W : Subring K} (f : ITensor W S →+* ℝ)
    (hscalar : ∀ (z : K) (q : ℚ), v z = ↑q → f (scalar W S z) = Real.exp (-(q : ℝ)))
    {z : K} {q : ℚ} (hz : ↑q ≤ v z) :
    f (scalar W S z) ≤ Real.exp (-(q : ℝ)) := by
  by_cases h : z = 0
  · rw [h, show scalar W S 0 = 0 from (ofRaw_eq_zero _).mpr (fun y => Spectral.Raw.coeff_ofTable _ _ y),
      map_zero]
    positivity
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp ((v).ne_top_iff.mpr h)
  rw [hscalar z p hp.symm, Real.exp_le_exp]
  exact neg_le_neg (Rat.cast_le.mpr (WithTop.coe_le_coe.mp (hz.trans_eq hp.symm)))

variable {A : K0 E → ITensor (integralRing (K0.val E)) (S ⊕ U)} {d : ℕ}

theorem Family.assisted_star [Infinite E] (h : Family A d) (f : ITensor (integralRing (K0.val E)) S →+* ℝ)
    (hf : Monotone f)
    (hscalar : ∀ (z : K0 E) (q : ℚ), val E z = ↑q → f (scalar (integralRing (K0.val E)) S z) = Real.exp (-(q : ℝ)))
    {n : ℕ} (c : Fin n → K0 E) (hc : ∀ j, 0 ≤ val E (c j))
    (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j) (R : Option (Fin n) → ℝ)
    (hR : ∀ j y, 0 ≤ val E y → assisted (pad U) f (A (armEnd c r y j)) ≤ Real.exp (R j))
    (μ : ℝ) (hμ : 0 ≤ ∑ j, (μ - R j) / (r j : ℝ))
    (x : K0 E) (hx : 0 ≤ val E x) : assisted (pad U) f (A x) ≤ Real.exp μ := by
  let v := (Set.finite_singleton (0 : E)).infinite_compl.natEmbedding _
  let D : Star.Data E n := ⟨c, hc, hd, r, hr, v.trans (Function.Embedding.subtype _),
    fun i => (v i).2⟩
  let H := extensionData (U := U) f hf
  obtain ⟨C, hC, hb⟩ := Star.linear_size D R μ d
  refine H.test_with_loss _ (Real.exp_nonneg _) hC fun N _ s hs => ?_
  let I := Star.Index (Star.size D R μ d N)
  let w : I → K0 E := Star.node D
  refine (h.test_nodes f hf N x hs w (Star.injective D) (Star.sufficient D R μ d N)).trans ?_
  calc
    _ ≤ ∑ _i : I, Real.exp μ ^ N := by
      refine sum_le_sum fun i _ => ?_
      have ha : assisted (pad U) f (A (w i)) ≤ Real.exp (R i.1) :=
        hR _ _ (by rw [val_C (D.hu _)])
      have hp := H.aided_nonneg (A (w i))
      have hl := scalar_bound f hscalar (Star.lagrange_bound D i hx)
      refine (mul_le_mul hl (pow_le_pow_left₀ hp ha N) (pow_nonneg hp _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hc := Star.credit_bound D R μ d N hμ i
      unfold Star.credit at hc
      linarith only [hc]
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb N) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

private theorem poly (v : AddValuation K (WithTop ℚ)) (P : Polynomial K) :
    ∃ q : ℚ, ∀ x y, 0 ≤ v x → 0 ≤ v y → ∀ m : ℚ, ↑m ≤ v (x - y) →
      ↑q ≤ v (P.eval x) ∧ ↑(q + m) ≤ v (P.eval x - P.eval y) := by
  induction P using Polynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha)
    exact ⟨q, by simp [← hq]⟩
  | add A B ih ig =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := ig
    refine ⟨min q r, fun x y hx hy m hm => ?_⟩
    obtain ⟨h, h'⟩ := hq x y hx hy m hm
    obtain ⟨k, k'⟩ := hr x y hx hy m hm
    simp only [Polynomial.eval_add]
    rw [add_sub_add_comm]
    constructor
    · exact v.map_le_add ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans h)
        ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans k)
    · exact v.map_le_add ((WithTop.coe_le_coe.mpr (by gcongr; exact min_le_left _ _)).trans h')
        ((WithTop.coe_le_coe.mpr (by gcongr; exact min_le_right _ _)).trans k')
  | monomial n a ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q, fun x y hx hy m hm => ?_⟩
    let P := Polynomial.C a * Polynomial.X ^ n
    obtain ⟨h, h'⟩ := hq x y hx hy m hm
    rw [pow_succ, ← mul_assoc]
    change ↑q ≤ v ((P * Polynomial.X).eval x) ∧
      ↑(q + m) ≤ v ((P * Polynomial.X).eval x - (P * Polynomial.X).eval y)
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    constructor
    · rw [v.map_mul]; exact h.trans (le_add_of_nonneg_right hx)
    · rw [show P.eval x * x - P.eval y * y =
        (P.eval x - P.eval y) * y + P.eval x * (x - y) by ring]
      apply v.map_le_add
      · rw [v.map_mul]; exact h'.trans (le_add_of_nonneg_right hy)
      · rw [v.map_mul, WithTop.coe_add]; exact add_le_add h hm

private theorem coordinate_bound [DecidableEq S] {R : Subring K}
    (f : ITensor R S →+* ℝ) (hf : Monotone f) (X : S → Type) [∀ s, Fintype (X s)]
    (a : (∀ s, X s) → K) :
    f (table R X a) ≤ ∑ i, f (scalar R S (a i)) := by
  classical
  let F i x := if x = i then a i else 0
  have h : (∑ i, F i) = a := by ext x; simp [F]
  calc
    _ = f (table R X (∑ i, F i)) := by rw [h]
    _ ≤ ∑ i, f (table R X (F i)) := table_sum X f hf _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hf (table_single _ _ _ _)

variable {ν : AddValuation K (WithTop ℚ)}
variable {A : K → ITensor (integralRing ν) S} {d : ℕ}

theorem Family.uniform_bound (h : Family A d) :
    ∃ B > (0 : ℝ), ∀ (g : ITensor (integralRing ν) S →+* ℝ), Monotone g →
      (∀ (z : K) (r : ℚ), ν z = ↑r → g (scalar (integralRing ν) S z) = Real.exp (-(r : ℝ))) →
      ∀ x y : K, x ∈ integralRing ν → y ∈ integralRing ν → ∀ m : ℚ, ↑m ≤ ν (x - y) →
        g (A x) ≤ B ∧ |g (A x) - g (A y)| ≤ B * Real.exp (-(m : ℝ)) := by
  classical
  obtain ⟨X, _, P, _, he⟩ := h
  choose q hq using fun i => poly ν (P i)
  let B := ∑ i, Real.exp (-(q i : ℝ))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨B + 1, by linarith, fun g hg hv x y hx hy m hm => ?_⟩
  let v (x : K) (i : ∀ s, X s) := (P i).eval x
  have ha : g (A x) ≤ B := by
    rw [he]
    refine (coordinate_bound g hg _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact scalar_bound g hv (hq i x y hx hy m hm).1
  have diff (x y : K) (hx : x ∈ integralRing ν) (hy : y ∈ integralRing ν) (hm : ↑m ≤ ν (x - y)) :
      g (A x) - g (A y) ≤ B * Real.exp (-(m : ℝ)) := by
    have hb : g (table (integralRing ν) X (v x - v y)) ≤ B * Real.exp (-(m : ℝ)) := by
      unfold B
      rw [Finset.sum_mul]
      refine (coordinate_bound g hg _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Real.exp_add, ← neg_add, ← Rat.cast_add]
      exact scalar_bound g hv (hq i x y hx hy m hm).2
    have hw := hg (table_add (integralRing ν) X (v x - v y) (v y))
    rw [sub_add_cancel, map_add, ← he, ← he] at hw
    linarith
  have hm' : ↑m ≤ ν (y - x) := by rwa [AddValuation.map_sub_swap]
  exact ⟨ha.trans (le_add_of_nonneg_right zero_le_one),
    ((abs_sub_le_iff.mpr ⟨diff x y hx hy hm, diff y x hy hx hm'⟩)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))⟩

theorem Family.uniform_continuous (h : Family A d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℚ, 0 < m ∧ ∀ (g : ITensor (integralRing ν) S →+* ℝ), Monotone g →
      (∀ (z : K) (r : ℚ), ν z = ↑r → g (scalar (integralRing ν) S z) = Real.exp (-(r : ℝ))) →
      ∀ x y : K, x ∈ integralRing ν → y ∈ integralRing ν → ↑m ≤ ν (x - y) → |g (A x) - g (A y)| ≤ ε := by
  obtain ⟨B, hB, hc⟩ := h.uniform_bound
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  have hn' := (div_pos hB hε).trans hn
  refine ⟨n, by exact_mod_cast hn', fun g hg hs x y hx hy hm =>
    ((hc g hg hs x y hx hy _ hm).2).trans ?_⟩
  rw [Rat.cast_natCast, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hε).mp (hn.le.trans (by linarith [Real.add_one_le_exp (n : ℝ)]))

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Prices

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U]
    {O : Subring K} {A : K → ITensor O (S ⊕ U)} {d : ℕ}

theorem Family.assisted_bound (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ O) (hu : ∀ i j, (v i - v j)⁻¹ ∈ O)
    {r : ℝ} (hr : ∀ j, assisted (pad U) f (A (v j)) ≤ r) (x : K) (hx : x ∈ O) :
    assisted (pad U) f (A x) ≤ r := by
  let H := extensionData (U := U) f hf
  have hp := (H.aided_nonneg _).trans (hr (Classical.arbitrary J))
  refine H.test_with_loss _ hp (show 0 < (d : ℝ) + 1 by positivity) fun n _ s hs => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have hl (i : Fin (n * d + 1)) : (Lagrange.basis Finset.univ (v ∘ w) i).eval x ∈ O := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact O.prod_mem fun j _ => O.mul_mem (hu _ _) (O.sub_mem hx (hi _))
  refine (h.test_nodes f hf n x hs (v ∘ w) (hv.comp w.injective) (by simp)).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n * d + 1), r ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hz := H.aided_nonneg (A (v (w i)))
      have hb := hf (scalar_le_one O _ (hl i))
      rw [map_one] at hb
      exact (mul_le_of_le_one_left (pow_nonneg hz _) hb).trans (pow_le_pow_left₀ hz (hr _) _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp n)
      push_cast
      linarith

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral Prices

variable {F K S I : Type} [Field F] [Field K] [Algebra F K]
    [Fintype S] [Nonempty S] {O : Subring K} (hv : constants F K ≤ O)

theorem fromBase_pad [DecidableEq S] (U : Type) [Fintype U] [DecidableEq U] (A : Tensor F S) :
    fromBase hv (Tensor.pad U A) = pad U (fromBase hv A) := by
  rw [← place_inl, place_fromBase, Tensor.place_inl]

theorem Family.list_prod {I : Type*} (A : I → K → ITensor O S) (h : ∀ i, ∃ d, Family (A i) d)
    (w : List I) : ∃ d, Family (fun x => (w.map (fun i => A i x)).prod) d := by
  induction w with
  | nil =>
    refine ⟨0, fun _ => Unit, inferInstance, fun _ => 1, by simp, fun _ => ?_⟩
    simp only [List.map_nil, List.prod_nil, Polynomial.eval_one]
    exact (scalar_one (S := S) (O := O)).symm
  | cons i w ih =>
    obtain ⟨d, hd⟩ := h i
    obtain ⟨e, he⟩ := ih
    exact ⟨d + e, hd.mul he⟩

def liftFamily (X : S → Type) [∀ s, Fintype (X s)] (A : (∀ s, X s) → Polynomial F)
    (x : K) : ITensor O S :=
  table O X (fun u => ((A u).map (algebraMap F K)).eval x)

theorem liftFamily_constant (X : S → Type) [∀ s, Fintype (X s)]
    (A : (∀ s, X s) → Polynomial F) (x : F) :
    liftFamily X A (algebraMap F K x) = fromBase hv (evalFamily X A x) := by
  unfold evalFamily liftFamily
  rw [fromBase_table]
  simp only [Polynomial.eval_map_apply]

theorem lift_shared [Infinite F] (f : Tensor F S →+* ℝ) (hf : Monotone f)
    (g : ITensor O S →+* ℝ) (hg : Monotone g) (he : ∀ A, g (fromBase hv A) = f A)
    (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
    (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ)
    (h : ∀ z ∉ B, ∀ w : List I, ∀ T, Tensor.pad Unit T ≤
      (w.map (fun i => evalFamily (X i) (P i) z)).prod → f T ≤ (w.map p).prod)
    (z : K) (hz : z ∈ O) :
    ∃ k : ITensor O (S ⊕ Unit) →+* ℝ, Monotone k ∧ (∀ T, k (pad Unit T) = g T) ∧
      ∀ i, k (liftFamily (X i) (P i) z) ≤ p i := by
  classical
  let A i : K → ITensor O (S ⊕ Unit) := liftFamily (X i) (P i)
  have hA i : ∃ d, Family (A i) d := of_polynomial _ _
  let H := extensionData (U := Unit) g hg
  apply (H.assisted_extension_iff _ p).mpr
  intro w
  obtain ⟨d, hd⟩ := Family.list_prod A hA w
  let J := (↑B : Set F)ᶜ
  let _ : Infinite J := B.finite_toSet.infinite_compl.to_subtype
  let v (j : J) := algebraMap F K j.val
  have hvi : Function.Injective v := fun _ _ h => Subtype.ext ((algebraMap F K).injective h)
  refine hd.assisted_bound g hg v hvi (fun i => hv ⟨i.val, rfl⟩) ?_ ?_ z hz
  · intro i j
    simp only [v, ← map_sub, ← map_inv₀]
    exact hv ⟨_, rfl⟩
  · intro i
    let T j := evalFamily (X j) (P j) i.val
    have ha : (w.map (fun j => A j (v i))).prod = fromBase hv (w.map T).prod := by
      erw [map_list_prod (fromBase hv), List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ => liftFamily_constant hv _ _ _)
    rw [ha]
    exact (lift_assisted hv f g hg he hf _).trans
      ((Tensor.assisted_extension_iff f hf T p).mp ((Tensor.extension_iff f hf T p).mpr (h i.val i.property)) w)

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor

open Prices Motion K0 Finset Filter
open scoped Classical

variable {E S U : Type} [Field E] [Fintype S] [Nonempty S] [Fintype U]

variable {A : K0 E → ITensor (integralRing (K0.val E)) (S ⊕ U)} {d : ℕ} (h : Family A d)
    (f : ITensor (integralRing (K0.val E)) S →+* ℝ) (hf : Monotone f)

include h hf

theorem Family.assisted_generic (x : K0 E) (hx : 0 ≤ val E x) (r : ℝ)
    (hr : r < assisted (pad U) f (A x)) :
    ∀ᶠ c : E in cofinite, r < assisted (pad U) f (A (C c)) := by
  rw [eventually_cofinite]
  by_contra hi
  let B := {c : E | ¬ r < assisted (pad U) f (A (C c))}
  let _ : Infinite B := (show B.Infinite from hi).to_subtype
  have hc (a : E) : C a ∈ integralRing (K0.val E) := by
    change 0 ≤ val E (C a)
    by_cases ha : a = 0 <;> simp [ha]
  apply hr.not_ge
  refine h.assisted_bound f hf (fun a : B => C a.val) (fun _ _ h => Subtype.ext (C.injective h))
    (fun a => hc a.val) ?_ (fun a => le_of_not_gt a.property) x hx
  intro i j
  rw [← map_sub, ← map_inv₀]
  exact hc _

theorem Family.assisted_max :
    ∀ᶠ c : E in cocountable, ∀ x : K0 E, 0 ≤ val E x →
      assisted (pad U) f (A x) ≤ assisted (pad U) f (A (C c)) := by
  have countable (p : E → ℚ → Prop) (hp : ∀ q, ∀ᶠ c in cocountable, p c q) :
      ∀ᶠ c in cocountable, ∀ q, p c q := by
    apply mem_cocountable.mpr
    have h := Set.countable_iUnion (fun q => mem_cocountable.mp (hp q))
    refine h.mono fun c hc => ?_
    change ¬ (∀ q, p c q) at hc
    obtain ⟨q, hq⟩ := not_forall.mp hc
    exact Set.mem_iUnion.mpr ⟨q, hq⟩
  let g x := assisted (pad U) f (A x)
  have hm : ∀ᶠ c : E in cocountable, ∀ r : ℚ, (∃ x, 0 ≤ val E x ∧ (r : ℝ) < g x) →
      (r : ℝ) < g (C c) := by
    apply countable
    intro r
    by_cases he : ∃ x, 0 ≤ val E x ∧ (r : ℝ) < g x
    · obtain ⟨x, hx, hr⟩ := he
      have hs := h.assisted_generic f hf x hx r hr
      have he' : ∀ᶠ c : E in cocountable, (r : ℝ) < g (C c) :=
        mem_cocountable.mpr (mem_cofinite.mp hs).countable
      exact he'.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  refine hm.mono fun c hc x hx => ?_
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
  exact hr.not_gt (hc r ⟨x, hx, hr'⟩)

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Prices Motion K0 ITensor Filter

variable {E K S U : Type} [Field E] [Field K] [Fintype S] [Fintype U] [Nonempty S] {O : Subring K}

theorem countable_tensor [Countable K] : Countable (Tensor K S) := by
  classical
  let B := Σ d : S → ℕ, ((∀ i, Fin (d i)) → K)
  let repr (b : B) := Tensor.ofRaw (Raw.ofTable (fun i => Fin (b.1 i)) b.2)
  have hs : Function.Surjective repr := by
    intro A
    refine Quotient.inductionOn A fun a => ?_
    let d s := Fintype.card (a.leg s)
    let f s : Fin (d s) ≃ a.leg s := (Fintype.equivFin _).symm
    let b : B := ⟨d, fun x => a.coeff (fun s => f s (x s))⟩
    refine ⟨b, Tensor.ofRaw_eq (Raw.equiv_coeff f ?_)⟩
    exact fun x => Raw.coeff_ofTable _ _ x
  exact hs.countable

namespace ITensor
variable {A : K → ITensor O S} {d : ℕ}

theorem Family.constant (A : ITensor O S) : ∃ d, Family (fun _ => A) d := by
  refine Quotient.inductionOn A fun a => ?_
  refine ⟨0, a.leg, inferInstance, fun i => Polynomial.C (a.coeff i), by simp, fun x => ?_⟩
  simp only [Polynomial.eval_C, table_coeff]
  rfl

theorem Family.affine (h : Family A d) (a b : K) : ∃ e, Family (fun s => A (a + b * s)) e := by
  obtain ⟨X, _, P, _, h⟩ := h
  let q := Polynomial.C a + Polynomial.C b * Polynomial.X
  have e (x : K) : q.eval x = a + b * x := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  simpa only [Polynomial.eval_comp, e, h] using of_polynomial (O := O) X (fun i => (P i).comp q)

theorem Family.place [Nonempty U] [DecidableEq S] [DecidableEq U]
    (h : Family A d) (e : S → U) : ∃ n, Family (fun x => ITensor.place e (A x)) n := by
  obtain ⟨X, _, P, _, hp⟩ := h
  let L u := ∀ i : Raw.Fiber e u, X i
  let R (a : ∀ u, L u) := P (fun s => a (e s) ⟨s, rfl⟩)
  have eq (x) : ITensor.place e (A x) = table O L (fun a => (R a).eval x) := by
    rw [hp]
    refine ofRaw_eq (equiv_coeff (fun _ => Equiv.refl _) fun z => ?_)
    erw [Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable]
    rfl
  simpa only [eq] using of_polynomial (O := O) L R

end ITensor

abbrev RingOf (E : Type) [Field E] : Subring (K0 E) := integralRing (val E)

theorem C_mem (c : E) : C c ∈ RingOf E := by
  change 0 ≤ val E (C c)
  by_cases h : c = 0 <;> simp [h]

theorem generic_bounds {I J : Type*} [Countable I] (f : ITensor (RingOf E) S →+* ℝ)
    (hf : Monotone f) (A : I → J → K0 E → ITensor (RingOf E) (S ⊕ U))
    (hA : ∀ i j, ∃ d, Family (A i j) d) :
    ∀ᶠ c : E in cocountable, ∀ i r, (∀ j, assisted (pad U) f (A i j (C c)) ≤ r) →
      ∀ j x, x ∈ RingOf E → assisted (pad U) f (A i j x) ≤ r := by
  have := cocountable_countable E
  apply eventually_countable_forall.mpr
  intro i
  let p j x := assisted (pad U) f (A i j x)
  have ht : ∀ᶠ c : E in cocountable, ∀ t : ℚ, (∃ j x, x ∈ RingOf E ∧ ↑t < p j x) →
      ∃ j, ↑t < p j (C c) := by
    apply eventually_countable_forall.mpr
    intro t
    by_cases h : ∃ j x, x ∈ RingOf E ∧ ↑t < p j x
    · obtain ⟨j, x, hx, ht⟩ := h
      obtain ⟨_, hj⟩ := hA i j
      exact (hj.assisted_max f hf).mono fun c hc _ => ⟨j, ht.trans_le (hc x hx)⟩
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  refine ht.mono fun c hc r hr j x hx => ?_
  by_contra! h
  obtain ⟨t, h₁, h₂⟩ := exists_rat_btwn h
  obtain ⟨k, hk⟩ := hc t ⟨j, x, hx, h₂⟩
  exact (h₁.trans hk).not_ge (hr k)

end OAI.LinearAlgebra.MatrixExponent.Valued
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S T E : Type} [Field K] [Field E] [Algebra E K] {O : Subring K}
  [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] (hO : constants E K ≤ O)

theorem transport (A : Raw K T) (f g : T → S) :
    place g (ofRaw A) ≤ place f (ofRaw A) * ∏ t, wire hO (f t) (g t) (Fintype.card (A.leg t)) := by
  refine Tensor.move_all (fun f => place f (ofRaw A))
    (fun t i j => wire hO i j (Fintype.card (A.leg t))) mul_le_mul_left ?_ f g
  intro v w t h
  rw [wire_ofRaw]
  exact Raw.integral_move A v w t h

variable [Nonempty T] (p : ITensor O S →+* ℝ) (hp : Monotone p)
include hp

theorem price_place_pos (f : T → S) {A : ITensor O T} (h : A ≠ 0) : 0 < p (place f A) := by
  let _ : Nonempty S := ⟨f (Classical.arbitrary T)⟩
  revert h
  refine Quotient.inductionOn A fun a ha => ?_
  obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ofRaw_eq_zero a).mpr he)
  have h := hp (place_mono f (scalar_coeff a x))
  rw [place_scalar] at h
  exact (positive_scalar p hp _ hx).trans_le h

theorem price_transport (A : Raw K T) (h : ofRaw (O := O) A ≠ 0) (f g : T → S) :
    |Real.log (p (place f (ofRaw A))) - Real.log (p (place g (ofRaw A)))| ≤
      ∑ t, Tensor.dist (p.comp (fromBase hO)) (f t) (g t) * Real.log (Fintype.card (A.leg t)) := by
  have dim (t : T) : 0 < Fintype.card (A.leg t) := by
    obtain ⟨x, _⟩ := not_forall.mp (fun he => h ((ofRaw_eq_zero A).mpr he))
    exact Fintype.card_pos_iff.mpr ⟨x t⟩
  refine Tensor.log_transport (p.comp (fromBase hO)) (hp.comp (fromBase_mono hO))
    (fun v => p (place v (ofRaw A))) _ (fun v => price_place_pos p hp v h) dim ?_ f g
  intro v w
  have H := hp (transport hO A v w)
  rw [p.map_mul, map_prod] at H
  exact H

theorem price_place_eq (f g : T → S) (h : ∀ t, Tensor.dist (p.comp (fromBase hO)) (f t) (g t) = 0)
    (A : ITensor O T) : p (place f A) = p (place g A) := by
  refine Quotient.inductionOn A fun a => ?_
  change p (place f (ofRaw a)) = p (place g (ofRaw a))
  by_cases hz : ofRaw (O := O) a = 0
  · simp only [hz, place_zero]
  have he := price_transport hO p hp a hz f g
  simp only [h, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact Real.log_injOn_pos (price_place_pos p hp f hz) (price_place_pos p hp g hz) he

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S U V : Type} [Field K] {O : Subring K} [Fintype S] [Fintype U] [Fintype V]

theorem close_extra [Nonempty S] [DecidableEq S] [DecidableEq V] [DecidableEq U]
    {A : ITensor O (S ⊕ U)} {B : ITensor O (S ⊕ V)}
    (h : pad U B ≤ place (Sum.map Sum.inl id) A) :
    ∃ C : ITensor O S, B ≤ pad V C ∧ pad U C ≤ A := by
  revert h
  refine Quotient.inductionOn A fun a h => ?_
  change pad U B ≤ ofRaw (a.group _) at h
  rw [ofRaw_eq (Raw.group_extra a), pad_le_ofRaw_iff] at h
  obtain ⟨v, hi, hv⟩ := h
  rw [ofRaw_eq (Raw.close_extra a v)] at hv
  exact ⟨ofRaw (a.close v), hv, pad_close_le U a v hi⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open ITensor Spectral

variable {K S U V W : Type} [Field K] {O : Subring K}
  [Fintype S] [Nonempty S] {f : ITensor O S →+* ℝ}

structure Assignment (f : ITensor O S →+* ℝ) (U : Type) [Fintype U] where
  val : ITensor O (S ⊕ U) →+* ℝ
  mono : Monotone val
  old : ∀ A, val (pad U A) = f A

namespace Assignment

variable [Fintype U] [Fintype V] [Fintype W]

theorem exists_iff {I : Type*} (hf : Monotone f) (A : I → ITensor O (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Assignment f U, ∀ i, g.val (A i) ≤ p i) ↔
      ∀ w : List I, Prices.assisted (pad U) f (w.map A).prod ≤ (w.map p).prod := by
  refine Iff.trans ?_ ((extensionData f hf).assisted_extension_iff A p)
  exact ⟨fun ⟨g, h⟩ => ⟨g.val, g.mono, g.old, h⟩, fun ⟨g, hg, he, h⟩ => ⟨⟨g, hg, he⟩, h⟩⟩

theorem nonneg (g : Assignment f U) (A : ITensor O (S ⊕ U)) : 0 ≤ g.val A := by
  simpa using g.mono (zero_le A)

variable [DecidableEq S] [DecidableEq U] [DecidableEq V] [DecidableEq W]

private theorem place_nat {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (x : X → Y) (n : ℕ) : place x (n : ITensor O X) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, place_zero]; exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    refine (place_add_le x _ _).trans ?_
    rw [place_one]
    exact ITensor.add_le_add_right _ _ _ ih

theorem place_pad (x : U → V) (A : ITensor O S) : place (Sum.map id x) (pad U A) = pad V A := by
  rw [← place_inl, ← place_comp, show Sum.map (id : S → S) x ∘ Sum.inl = Sum.inl from rfl, place_inl]

private theorem pull_add (g : Assignment f V) (x : U → V) (A B : ITensor O (S ⊕ U)) :
    g.val (place (Sum.map id x) (A + B)) =
      g.val (place (Sum.map id x) A) + g.val (place (Sum.map id x) B) := by
  let e := Sum.map (id : S → S) x
  let p : ITensor O (S ⊕ U) →* ℝ :=
    { toFun := fun X => g.val (place e X)
      map_one' := by rw [place_one, map_one]
      map_mul' := fun X Y => by rw [place_mul, map_mul] }
  have hp : Monotone p := g.mono.comp (place_mono e)
  have hn (n : ℕ) : p n = (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    apply le_antisymm
    · exact (g.mono (place_nat e n)).trans_eq (map_natCast g.val n)
    · have h := hp (place_nat (Sum.inl : S → S ⊕ U) n)
      change g.val (place (Sum.map id x) (place Sum.inl (n : ITensor O S))) ≤ p n at h
      rwa [place_inl, place_pad, g.old, map_natCast] at h
  obtain ⟨q, _, eq⟩ := Tensor.normalize_hom ITensor.add_le_add_right zero_le p hp
    (by change g.val (place e 0) = _; rw [place_zero, map_zero])
    (fun a b => (g.mono (place_add_le _ _ _)).trans_eq (g.val.map_add _ _)) zero_lt_one hn
  simp only [inv_one, Real.rpow_one] at eq
  exact (eq _).symm.trans ((q.map_add A B).trans (congrArg₂ (· + ·) (eq A) (eq B)))

def pull (g : Assignment f V) (x : U → V) : Assignment f U where
  val :=
    { toFun := fun A => g.val (place (Sum.map id x) A)
      map_zero' := by rw [place_zero, map_zero]
      map_one' := by rw [place_one, map_one]
      map_mul' := fun A B => by rw [place_mul, map_mul]
      map_add' := pull_add g x }
  mono := g.mono.comp (place_mono _)
  old A := (congrArg g.val (place_pad x A)).trans (g.old A)

theorem pull_apply (g : Assignment f V) (x : U → V) (A : ITensor O (S ⊕ U)) :
    (g.pull x).val A = g.val (place (Sum.map id x) A) := rfl

theorem pull_comp (g : Assignment f W) (x : U → V) (y : V → W) (A : ITensor O (S ⊕ U)) :
    ((g.pull y).pull x).val A = (g.pull (y ∘ x)).val A := by
  simp only [pull_apply, ← place_comp]
  rw [show Sum.map (id : S → S) y ∘ Sum.map id x = Sum.map id (y ∘ x) by funext z; cases z <;> rfl]

theorem pull_id (g : Assignment f U) (A : ITensor O (S ⊕ U)) : (g.pull id).val A = g.val A := by
  rw [pull_apply, show Sum.map id id = (id : S ⊕ U → S ⊕ U) by funext z; cases z <;> rfl, place_id]

private abbrev unassoc (S U V : Type) := (Equiv.sumAssoc S U V).symm

def chain (g : Assignment f U) (k : Assignment g.val V) : Assignment f (U ⊕ V) where
  val := k.val.comp (group (unassoc S U V) (unassoc S U V).surjective)
  mono := k.mono.comp (group_mono _ _)
  old A := by
    change k.val (place (unassoc S U V) (pad _ A)) = _
    rw [← place_inl, ← place_comp,
      show unassoc S U V ∘ Sum.inl = Sum.inl ∘ Sum.inl from rfl, place_comp,
      place_inl, place_inl, k.old, g.old]

theorem chain_left (g : Assignment f U) (k : Assignment g.val V) (A : ITensor O (S ⊕ U)) :
    ((g.chain k).pull Sum.inl).val A = g.val A := by
  change k.val (place (unassoc S U V) (place (Sum.map id Sum.inl) A)) = _
  rw [← place_comp, show unassoc S U V ∘ Sum.map id Sum.inl = Sum.inl by
    funext z; cases z <;> rfl, place_inl, k.old]

theorem chain_right (g : Assignment f U) (k : Assignment g.val V) (A : ITensor O (S ⊕ V)) :
    ((g.chain k).pull Sum.inr).val A = k.val (place (Sum.map Sum.inl id) A) := by
  change k.val (place (unassoc S U V) (place (Sum.map id Sum.inr) A)) = _
  rw [← place_comp, show unassoc S U V ∘ Sum.map id Sum.inr = Sum.map Sum.inl id by
    funext z; cases z <;> rfl]

private theorem place_prod (e : U → V) (w : List (ITensor O U)) :
    place e w.prod = (w.map (place e)).prod := by
  induction w with
  | nil => exact place_one e
  | cons i w ih => rw [List.prod_cons, place_mul, ih]; rfl

theorem combine (g : Assignment f U) (h : Assignment f V) :
    ∃ k : Assignment f (U ⊕ V), (∀ A, (k.pull Sum.inl).val A = g.val A) ∧
      ∀ B, (k.pull Sum.inr).val B ≤ h.val B := by
  let e : S ⊕ V → (S ⊕ U) ⊕ V := Sum.map Sum.inl id
  have tests (w : List (ITensor O (S ⊕ V))) (A : ITensor O (S ⊕ U))
      (hA : pad V A ≤ (w.map (place e)).prod) : g.val A ≤ (w.map h.val).prod := by
    rw [← place_prod] at hA
    obtain ⟨B, hB, hC⟩ := close_extra hA
    rw [← map_list_prod]
    exact (g.mono hB).trans ((g.old B).trans_le ((h.old B).symm.trans_le (h.mono hC)))
  obtain ⟨k, hk, ek, hle⟩ := (extension_iff g.val g.mono (place e) h.val).mpr tests
  let k' : Assignment g.val V := ⟨k, hk, ek⟩
  exact ⟨g.chain k', g.chain_left k', fun A => (g.chain_right k' A).trans_le (hle A)⟩

end Assignment
end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Assignment
open ITensor Spectral Routing

variable {F K S U V W : Type} [Field F] [Field K] [Algebra F K] {O : Subring K}
  [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {f : ITensor O S →+* ℝ}

omit [DecidableEq S] [DecidableEq U] in
theorem ext {g k : Assignment f U} (h : ∀ A, g.val A = k.val A) : g = k := by
  cases g
  cases k
  congr
  exact RingHom.ext h

theorem pull_pull (g : Assignment f W) (x : U → V) (y : V → W) :
    (g.pull y).pull x = g.pull (y ∘ x) := ext (g.pull_comp x y)

def atSite (g : Assignment f U) (x : U) : Assignment f Unit := g.pull (fun _ => x)

theorem pull_atSite (g : Assignment f V) (x : U → V) (i : U) :
    (g.pull x).atSite i = g.atSite (x i) := g.pull_pull _ _

theorem atUnit (g : Assignment f Unit) : g.atSite () = g := ext g.pull_id

variable (hO : constants F K ≤ O)

def point (g : Assignment f U) : Tensor F (S ⊕ U) →+* ℝ := g.val.comp (fromBase hO)

omit [DecidableEq S] [DecidableEq U] in
theorem point_mono (g : Assignment f U) : Monotone (g.point hO) := g.mono.comp (fromBase_mono hO)

def dist (g : Assignment f U) : S ⊕ U → S ⊕ U → ℝ := Tensor.dist (g.point hO)

def radius (o : S) (g : Assignment f Unit) : ℝ := dist hO g (.inl o) (.inr ())

theorem dist_pull (g : Assignment f V) (x : U → V) (i j : S ⊕ U) :
    dist hO (g.pull x) i j = dist hO g (Sum.map id x i) (Sum.map id x j) := by
  unfold dist Tensor.dist
  change Real.log (g.val (place (Sum.map id x) (wire hO i j 2))) / _ = _
  rw [place_wire]
  rfl

theorem radius_atSite (o : S) (g : Assignment f U) (x : U) :
    radius hO o (g.atSite x) = dist hO g (.inl o) (.inr x) :=
  dist_pull hO _ _ _ _

theorem dist_nonneg (g : Assignment f U) (i j) : 0 ≤ dist hO g i j :=
  Tensor.dist_nonneg _ (g.point_mono hO) _ _

theorem dist_self (g : Assignment f U) (i) : dist hO g i i = 0 := Tensor.dist_self _ _

theorem price_wire (g : Assignment f U) (i j : S ⊕ U) :
    g.val (wire hO i j 2) = (2 : ℝ) ^ dist hO g i j := by
  exact Tensor.price_wire _ (g.point_mono hO) _ _ (by decide)

theorem pull_eq (g : Assignment f V) (x y : U → V)
    (h : ∀ i, dist hO g (.inr (x i)) (.inr (y i)) = 0) : g.pull x = g.pull y := by
  refine ext fun A => price_place_eq hO _ g.mono _ _ ?_ A
  rintro (i | i)
  · exact dist_self _ _ _
  · exact h i

private def fold (g : Assignment f U) (a : U) : Assignment g.val Unit where
  val := g.val.comp (group (Sum.elim id (fun _ : Unit => Sum.inr a)) (fun b => ⟨.inl b, rfl⟩))
  mono := g.mono.comp (group_mono _ _)
  old B := congrArg g.val (group_pad _ _ (fun _ => rfl) B)

private theorem fold_apply (g : Assignment f U) (a : U) (B : ITensor O (S ⊕ Unit)) :
    (fold g a).val (place (Sum.map Sum.inl id) B) = (g.atSite a).val B := by
  let e : (S ⊕ U) ⊕ Unit → S ⊕ U := Sum.elim id (fun _ => Sum.inr a)
  change g.val (place e (place (Sum.map Sum.inl id) B)) = _
  rw [← place_comp, show e ∘ Sum.map Sum.inl id = Sum.map id (fun _ => a) by funext i; cases i <;> rfl]
  rfl

theorem segment (hc : SpectralComparison F) (g : Assignment f U) (o : S) (a b : U) (t : Fraction) :
    ∃ p : Assignment f Unit,
      (∀ B, p.val B ≤ (g.atSite a).val B ^ (1 - t.val) * (g.atSite b).val B ^ t.val) ∧
      radius hO o p ^ 2 ≤ (1 - t.val) * radius hO o (g.atSite a) ^ 2 + t.val * radius hO o (g.atSite b) ^ 2 -
        t.val * (1 - t.val) * dist hO g (.inr a) (.inr b) ^ 2 := by
  let A := fold g a
  let B := fold g b
  obtain ⟨p, hp, ep, hu⟩ := (extensionData g.val g.mono).interpolate B.val A.val B.mono A.mono
    B.old A.old t.2.1 t.2.2
  let k : Assignment g.val Unit := ⟨p, hp, ep⟩
  have hdist (i j : S ⊕ U) : dist hO k (.inl i) (.inl j) = dist hO g i j := by
    unfold dist Tensor.dist
    change Real.log (p (wire hO (.inl i) (.inl j) 2)) / _ = _
    rw [← place_wire hO Sum.inl, place_inl, ep]
    rfl
  have ev (i : S ⊕ U) (c : U) :
      (fold g c).val (wire hO (.inl i) (.inr ()) 2) = g.val (wire hO i (.inr c) 2) := by
    change g.val (place _ (wire hO _ _ _)) = _
    rw [place_wire]
    rfl
  have hd (i : S ⊕ U) : dist hO k (.inl i) (.inr ()) ≤
      (1 - t.val) * dist hO g i (.inr a) + t.val * dist hO g i (.inr b) := by
    have h := hu (wire hO (.inl i) (.inr ()) 2)
    change k.val _ ≤ (fold g b).val _ ^ _ * (fold g a).val _ ^ _ at h
    rw [ev, ev, price_wire, price_wire, price_wire] at h
    have hz : 0 < (2 : ℝ) := by norm_num
    rw [← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le, ← Real.rpow_add hz] at h
    linarith only [(Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h]
  have hm : Tensor.Between (k.point hO) (.inl (.inr a)) (.inr ()) (.inl (.inr b)) t := by
    apply Tensor.between_of_le _ (k.point_mono hO)
    · change dist hO k _ _ ≤ _ * dist hO k _ _
      simpa [hdist, dist_self] using hd (.inr a)
    · rw [Tensor.dist_comm _ (Sum.inr ())]
      change dist hO k _ _ ≤ _ * dist hO k _ _
      have e : dist hO g (.inr b) (.inr a) = dist hO g (.inr a) (.inr b) := Tensor.dist_comm _ _ _
      simpa [hdist, dist_self, e] using hd (.inr b)
  let P := (g.chain k).pull Sum.inr
  refine ⟨P, ?_, ?_⟩
  · intro X
    rw [show P.val X = k.val _ from g.chain_right k X]
    exact (hu _).trans_eq (by rw [mul_comm, fold_apply, fold_apply])
  · have hx : radius hO o P = dist hO k (.inl (.inl o)) (.inr ()) := by
      unfold radius dist Tensor.dist
      change Real.log (P.val (wire hO (.inl o) (.inr ()) 2)) / _ = _
      rw [show P.val _ = k.val _ from g.chain_right k _, place_wire]
      rfl
    have h := hc _ _ (k.point_mono hO) _ _ _ _ hm (.inl (.inl o))
    simp only [Tensor.dist_comm _ _ (Sum.inl (Sum.inl o))] at h
    rw [hx, radius_atSite, radius_atSite, ← hdist, ← hdist, ← hdist]
    exact h

end OAI.LinearAlgebra.MatrixExponent.Valued.Assignment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Assignment
open ITensor Spectral Routing

variable {F K S U V : Type} [Field F] [Field K] [Algebra F K] {O : Subring K}
  [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] {f : ITensor O S →+* ℝ}

def Supports {I : Type*} (g : Assignment f U) (A : I → ITensor O (S ⊕ U)) (p : I → ℝ) : Prop :=
  ∀ i, g.val (A i) ≤ p i

theorem separate {I : Type*} (hf : Monotone f) (A : U → I → ITensor O (S ⊕ Unit))
    (p : U → I → ℝ) (hp : ∀ u, ∃ g : Assignment f Unit, g.Supports (A u) (p u)) :
    ∃ g : Assignment f U, ∀ u, (g.atSite u).Supports (A u) (p u) := by
  have H (t : Finset U) : ∃ g : Assignment f U, ∀ u ∈ t, (g.atSite u).Supports (A u) (p u) := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg, he⟩ := (extensionData (U := U) f hf).exists_extension
      exact ⟨⟨g, hg, he⟩, by simp⟩
    | @insert u t hu ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨k, hk⟩ := hp u
      obtain ⟨q, h₁, h₂⟩ := g.combine k
      let x (v : U) : U ⊕ Unit := if v = u then .inr () else .inl v
      refine ⟨q.pull x, fun v hv => ?_⟩
      rw [pull_atSite]
      rcases Finset.mem_insert.mp hv with hv | hv
      · subst v
        rw [show x u = .inr () from ite_eq_left rfl, ← pull_atSite, atUnit]
        exact fun i => (h₂ _).trans (hk i)
      · rw [show x v = .inl v from ite_eq_right (fun e : v = u => hu (e ▸ hv)), ← pull_atSite, ext h₁]
        exact hg v hv
  obtain ⟨g, hg⟩ := H Finset.univ
  exact ⟨g, fun u => hg u (Finset.mem_univ u)⟩

variable (hO : constants F K ≤ O) (o : S) {I : Type*}

def pinned (A : I → ITensor O (S ⊕ Unit)) : Option I → ITensor O (S ⊕ Unit)
  | none => wire hO (.inl o) (.inr ()) 2
  | some i => A i

def bounds (p : I → ℝ) (r : ℝ) : Option I → ℝ
  | none => (2 : ℝ) ^ r
  | some i => p i

theorem pinned_iff (g : Assignment f Unit) (A : I → ITensor O (S ⊕ Unit)) (p : I → ℝ) (r : ℝ) :
    g.Supports (pinned hO o A) (bounds p r) ↔ g.Supports A p ∧ radius hO o g ≤ r := by
  have H : g.val (pinned hO o A none) ≤ bounds p r none ↔ radius hO o g ≤ r := by
    rw [pinned, bounds, price_wire, Real.rpow_le_rpow_left_iff (by norm_num)]
    rfl
  exact ⟨fun h => ⟨fun i => h (some i), H.mp (h none)⟩,
    fun h i => by cases i with
      | none => exact H.mpr h.2
      | some i => exact h.1 i⟩

theorem pin_exists {J : Type*} [Nonempty J] (hf : Monotone f)
    (A : J → I → ITensor O (S ⊕ Unit)) (p : I → ℝ)
    (hp : ∀ j, ∃ g : Assignment f Unit, g.Supports (A j) p) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, IsLeast
      {v | ∀ j, ∃ g : Assignment f Unit, g.Supports (pinned hO o (A j)) (bounds p v)} r := by
  let R := {v | ∀ j, ∃ g : Assignment f Unit, g.Supports (pinned hO o (A j)) (bounds p v)}
  have hi : 1 ∈ R := fun j => by
    obtain ⟨g, hg⟩ := hp j
    exact ⟨g, (pinned_iff _ _ _ _ _ _).mpr ⟨hg, Tensor.dist_le_one _ (g.point_mono hO) _ _⟩⟩
  have lo : 0 ∈ lowerBounds R := by
    intro r h
    obtain ⟨g, hg⟩ := h (Classical.arbitrary J)
    exact (dist_nonneg hO g _ _).trans ((pinned_iff _ _ _ _ _ _).mp hg).2
  have hb (i : Option I) : Continuous (fun v => bounds p v i) := by
    cases i with
    | none => simp only [bounds, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; fun_prop
    | some _ => exact continuous_const
  have hw (w : List (Option I)) : Continuous (fun v => (w.map (bounds p v)).prod) := by
    induction w with
    | nil => exact continuous_const
    | cons i w ih => exact (hb i).mul ih
  have hc : IsClosed R := by
    unfold R Supports
    simp only [exists_iff hf, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun w => isClosed_le continuous_const (hw w)
  have hs := hc.isLeast_csInf ⟨1, hi⟩ ⟨0, lo⟩
  exact ⟨_, ⟨lo hs.1, hs.2 hi⟩, hs⟩

theorem mix_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ c) (k : b ≤ c)
    (t : Fraction) : a ^ (1 - t.val) * b ^ t.val ≤ c := by
  have hc := ha.trans h
  have ht := sub_nonneg.mpr t.2.2
  calc
    _ ≤ c ^ (1 - t.val) * c ^ t.val :=
      mul_le_mul (Real.rpow_le_rpow ha h ht) (Real.rpow_le_rpow hb k t.2.1)
        (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)
    _ = c := by rw [← Real.rpow_add_of_nonneg hc ht t.2.1, sub_add_cancel, Real.rpow_one]

theorem pin_unique (hc : SpectralComparison F) (g : Assignment f U)
    {A : I → ITensor O (S ⊕ Unit)} {p : I → ℝ} {r : ℝ}
    (hlo : ∀ h : Assignment f Unit, h.Supports A p → r ≤ radius hO o h)
    {x y : U} (hx : (g.atSite x).Supports (pinned hO o A) (bounds p r))
    (hy : (g.atSite y).Supports (pinned hO o A) (bounds p r)) :
    dist hO g (.inr x) (.inr y) = 0 := by
  obtain ⟨hx, hr⟩ := (pinned_iff _ _ _ _ _ _).mp hx
  obtain ⟨hy, hr'⟩ := (pinned_iff _ _ _ _ _ _).mp hy
  let t : Fraction := ⟨1 / 2, by norm_num⟩
  obtain ⟨k, hk, hd⟩ := segment hO hc g o x y t
  have hb := hlo k fun i => (hk _).trans (mix_le ((g.atSite x).nonneg _) ((g.atSite y).nonneg _)
    (hx i) (hy i) t)
  rw [le_antisymm hr (hlo _ hx), le_antisymm hr' (hlo _ hy)] at hd
  have hz : 0 ≤ r := (dist_nonneg hO (g.atSite x) _ _).trans hr
  have hw := pow_le_pow_left₀ hz hb 2
  dsimp only [t] at hd
  nlinarith only [hd, hw]

theorem pins_equal (hc : SpectralComparison F) {g h : Assignment f U}
    {A : U → I → ITensor O (S ⊕ Unit)} {p : I → ℝ} {r : ℝ}
    (hlo : ∀ i (h : Assignment f Unit), h.Supports (A i) p → r ≤ radius hO o h)
    (hg : ∀ i, (g.atSite i).Supports (pinned hO o (A i)) (bounds p r))
    (hh : ∀ i, (h.atSite i).Supports (pinned hO o (A i)) (bounds p r)) : g = h := by
  have cmp (g h : Assignment f U)
      (hg : ∀ i, (g.atSite i).Supports (pinned hO o (A i)) (bounds p r))
      (hh : ∀ i, (h.atSite i).Supports (pinned hO o (A i)) (bounds p r)) :
      ∀ B, g.val B ≤ h.val B := by
    obtain ⟨k, hl, hr⟩ := g.combine h
    have e : k.pull Sum.inl = k.pull Sum.inr := by
      apply pull_eq hO
      intro i
      apply pin_unique hO o hc k (hlo i)
      · rw [← k.pull_atSite Sum.inl, ext hl]
        exact hg i
      · rw [← k.pull_atSite Sum.inr]
        exact fun j => (hr _).trans (hh i j)
    rw [← ext hl, e]
    exact hr
  exact ext fun B => le_antisymm (cmp g h hg hh B) (cmp h g hh hg B)

end OAI.LinearAlgebra.MatrixExponent.Valued.Assignment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Prices Motion K0 ITensor Assignment Filter

variable (F E S I : Type) [Field F] [Field E] [Algebra F (K0 E)]
  [Fintype S] [DecidableEq S] [Nonempty S]

structure Problem where
  inc : constants F (K0 E) ≤ RingOf E
  f : ITensor (RingOf E) S →+* ℝ
  mono : Monotone f
  scal : ∀ (x : K0 E) (r : ℚ), val E x = ↑r → f (scalar _ _ x) = Real.exp (-(r : ℝ))
  o : S
  A : I → K0 E → ITensor (RingOf E) (S ⊕ Unit)
  poly : ∀ i, ∃ d, Family (A i) d
  p : I → ℝ
  q : I → ℝ
  slack : ∀ i, p i < q i
  feasible : ∀ x ∈ RingOf E, ∃ g : Assignment f Unit, g.Supports (fun i => A i x) p
  r : ℝ
  bound : 0 ≤ r ∧ r ≤ 1
  least : IsLeast
    {v | ∀ x ∈ RingOf E, ∃ g : Assignment f Unit,
      g.Supports (pinned inc o (fun i => A i x)) (bounds q v)} r

namespace Problem
variable {F E S I} (H : Problem F E S I) {U : Type} [Fintype U] [DecidableEq U]

def pin (j : Option I) (x : K0 E) := pinned H.inc H.o (fun i => H.A i x) j

theorem poly_pin (j : Option I) : ∃ d, Family (H.pin j) d := by
  cases j with
  | none => exact Family.constant _
  | some i => exact H.poly i

def cap := bounds H.q H.r

def minimal (x : K0 E) : Prop :=
  ∀ g : Assignment H.f Unit, g.Supports (fun i => H.A i x) H.q → H.r ≤ radius H.inc H.o g

def Joint (z : U → K0 E) (g : Assignment H.f U) : Prop :=
  ∀ i, (g.atSite i).Supports (fun j => H.pin j (z i)) H.cap

theorem joint_exists (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ g, H.Joint z g := separate H.mono _ _ (fun i => H.least.1 _ (hz i))

theorem joint_unique {z : U → K0 E} (hz : ∀ i, H.minimal (z i))
    {g k : Assignment H.f U} (hg : H.Joint z g) (hk : H.Joint z k) : g = k :=
  pins_equal H.inc H.o (Routing.spectralComparison F) hz hg hk

theorem joint_pull {V : Type} [Fintype V] [DecidableEq V] {z : U → K0 E}
    {g : Assignment H.f U} (hg : H.Joint z g) (e : V → U) : H.Joint (z ∘ e) (g.pull e) := by
  intro i
  rw [pull_atSite]
  exact hg (e i)

theorem generic_minimal [Fintype I] (z : K0 E) (hz : z ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, H.minimal (z + C c) := by
  have := cocountable_countable E
  let A (w : List (Option I)) (x : K0 E) := (w.map (fun i => H.pin i (z + x))).prod
  have hA (w : List (Option I)) : ∃ d, Family (A w) d := by
    obtain ⟨d, h⟩ := Family.list_prod H.pin H.poly_pin w
    simpa only [one_mul] using h.affine z 1
  have ht : ∀ᶠ c : E in cocountable, ∀ w, ∀ x ∈ RingOf E,
      assisted (pad Unit) H.f (A w x) ≤ assisted (pad Unit) H.f (A w (C c)) :=
    eventually_countable_forall.mpr fun w => (hA w).choose_spec.assisted_max H.f H.mono
  refine ht.mono fun c hc g hg => H.least.2 fun x hx => ?_
  let r := radius H.inc H.o g
  have hv := (pinned_iff H.inc H.o g _ _ r).mpr ⟨hg, le_rfl⟩
  have hs := (Assignment.exists_iff H.mono _ _).mp ⟨g, hv⟩
  refine (Assignment.exists_iff H.mono _ _).mpr fun w => ?_
  have hd := hc w (x - z) ((RingOf E).sub_mem hx hz)
  simp only [A, add_sub_cancel] at hd
  exact hd.trans (hs w)

end Problem
end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Problem
open Spectral ITensor Prices Motion K0 Assignment Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (H : Problem F E S I)

abbrev Test (F S I U : Type) [Field F] [Fintype S] [Fintype U] :=
  (U × Option I) ⊕ Tensor F (S ⊕ U)

def test (z : U → K0 E) : Test F S I U → ITensor (RingOf E) (S ⊕ U)
  | .inl (i, j) => ITensor.place (Sum.map id (fun _ => i)) (H.pin j (z i))
  | .inr A => fromBase H.inc A

def scores (p : Tensor F (S ⊕ U) → ℝ) : Test F S I U → ℝ
  | .inl (_, j) => H.cap j
  | .inr A => p A

def measure (z : U → K0 E) (w : List (Test F S I U)) : ℝ :=
  assisted (pad U) H.f (w.map (H.test z)).prod

theorem supports_iff (z : U → K0 E) (p : Tensor F (S ⊕ U) → ℝ) :
    (∃ g : Assignment H.f U, H.Joint z g ∧ ∀ A, g.point H.inc A ≤ p A) ↔
      ∀ w, H.measure z w ≤ (w.map (H.scores p)).prod := by
  refine Iff.trans ?_ (Assignment.exists_iff H.mono (H.test z) (H.scores p))
  constructor
  · rintro ⟨g, hg, hp⟩
    exact ⟨g, fun j => match j with
      | .inl (i, j) => hg i j
      | .inr A => hp A⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i j => hg (.inl (i, j)), fun A => hg (.inr A)⟩

theorem test_family (a b : U → K0 E) (w : List (Test F S I U)) :
    ∃ d, Family (fun x => (w.map (H.test (fun i => a i + b i * x))).prod) d := by
  refine Family.list_prod (fun j x => H.test (fun i => a i + b i * x) j) ?_ w
  rintro (⟨i, j⟩|B)
  · obtain ⟨d, h⟩ := H.poly_pin j
    obtain ⟨e, h⟩ := h.affine (a i) (b i)
    exact h.place (Sum.map id (fun _ => i))
  · exact Family.constant _

def translate (z : U → K0 E) (x : K0 E) := fun i => z i + x

def Peak (z : U → K0 E) (x : K0 E) : Prop :=
  (∀ i, H.minimal (translate z x i)) ∧
  ∀ w y, y ∈ RingOf E → H.measure (translate z y) w ≤ H.measure (translate z x) w

theorem controls {z : U → K0 E} {x y : K0 E} (hx : H.Peak z x)
    (g : Assignment H.f U) (hg : H.Joint (translate z x) g) (hy : y ∈ RingOf E) :
    ∃ h : Assignment H.f U, H.Joint (translate z y) h ∧ ∀ A, h.point H.inc A ≤ g.point H.inc A := by
  refine (H.supports_iff _ _).mpr fun w => (hx.2 w y hy).trans ?_
  exact (H.supports_iff _ _).mp ⟨g, hg, fun _ => le_rfl⟩ w

variable [Fintype I] [Countable F]

theorem generic_peak (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, H.Peak z (C c) := by
  have := cocountable_countable E
  have := countable_tensor (K := F) (S := S ⊕ U)
  have hmin := eventually_all.mpr (fun i => H.generic_minimal (z i) (hz i))
  have hw (w : List (Test F S I U)) : ∀ᶠ c : E in cocountable,
      ∀ y ∈ RingOf E, H.measure (translate z y) w ≤ H.measure (translate z (C c)) w := by
    obtain ⟨d, hd⟩ := H.test_family z (fun _ => 1) w
    simp only [one_mul] at hd
    exact hd.assisted_max H.f H.mono
  exact hmin.and (eventually_countable_forall.mpr hw)

variable [Uncountable E]

private theorem model_exists (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ (g : Assignment H.f U) (x : K0 E), x ∈ RingOf E ∧ H.Peak z x ∧ H.Joint (translate z x) g := by
  have := cocountable_neBot E
  obtain ⟨c, hc⟩ := (H.generic_peak z hz).exists
  obtain ⟨g, hg⟩ := H.joint_exists _ (fun i => (RingOf E).add_mem (hz i) (C_mem c))
  exact ⟨g, C c, C_mem c, hc, hg⟩

def model (z : U → K0 E) : Assignment H.f U := by
  have : Nonempty (Assignment H.f U) :=
    ⟨(H.joint_exists (fun _ => 0) (fun _ => (RingOf E).zero_mem)).choose⟩
  exact Classical.epsilon (fun g => ∃ x ∈ RingOf E, H.Peak z x ∧ H.Joint (translate z x) g)

theorem model_peak (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ x ∈ RingOf E, H.Peak z x ∧ H.Joint (translate z x) (H.model z) :=
  Classical.epsilon_spec (H.model_exists z hz)

def price (z : U → K0 E) := (H.model z).point H.inc

theorem price_controls (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {y : K0 E}
    (hy : y ∈ RingOf E) :
    ∃ g : Assignment H.f U, H.Joint (translate z y) g ∧ ∀ A, g.point H.inc A ≤ H.price z A := by
  obtain ⟨x, _, hx, hg⟩ := H.model_peak z hz
  exact H.controls hx _ hg hy

theorem price_eq (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {x : K0 E} (hx : x ∈ RingOf E)
    (hp : H.Peak z x) (g : Assignment H.f U) (hg : H.Joint (translate z x) g) :
    H.price z = g.point H.inc := by
  obtain ⟨h, hh, hb⟩ := H.price_controls z hz hx
  rw [H.joint_unique hp.1 hh hg] at hb
  obtain ⟨y, hy, hyp, hm⟩ := H.model_peak z hz
  obtain ⟨k, hk, he⟩ := H.controls hp g hg hy
  rw [H.joint_unique hyp.1 hk hm] at he
  exact RingHom.ext fun A => le_antisymm (he A) (hb A)

theorem price_pull [Fintype V] [DecidableEq V]
    (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) (e : V → U) (A : Tensor F (S ⊕ V)) :
    H.price (z ∘ e) A = H.price z (Tensor.place (Sum.map id e) A) := by
  have := cocountable_neBot E
  have hy (i) : (z ∘ e) i ∈ RingOf E := hz _
  obtain ⟨c, h₁, h₂⟩ := ((H.generic_peak z hz).and (H.generic_peak _ hy)).exists
  obtain ⟨g, hg, _⟩ := H.price_controls z hz (C_mem c)
  rw [H.price_eq z hz _ h₁ g hg, H.price_eq (z ∘ e) hy _ h₂ (g.pull e) (H.joint_pull hg e)]
  · exact congrArg g.val (place_fromBase H.inc _ A)
  all_goals exact C_mem _

theorem price_shift (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {x : K0 E} (hx : x ∈ RingOf E) :
    H.price (translate z x) = H.price z := by
  have hh i : translate z x i ∈ RingOf E := (RingOf E).add_mem (hz i) hx
  obtain ⟨c, hc, hp, hg⟩ := H.model_peak z hz
  have he (y : K0 E) : translate (translate z x) y = translate z (x + y) := by
    funext i; exact add_assoc _ _ _
  have he' : translate (translate z x) (c - x) = translate z c := by rw [he, add_sub_cancel]
  refine H.price_eq _ hh ((RingOf E).sub_mem hc hx) ?_ _ (by rw [he']; exact hg)
  unfold Peak
  rw [he']
  exact ⟨hp.1, fun w y hy => by rw [he]; exact hp.2 w _ ((RingOf E).add_mem hx hy)⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.Problem
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Problem
open Spectral ITensor Prices Motion K0 Assignment Filter

variable {F E S I U : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (H : Problem F E S I)

def aff (a b : U → K0 E) (x : K0 E) := fun i => a i + b i * x

theorem affine_family (a b : U → K0 E) (w : List (Test F S I U)) (y : K0 E) :
    ∃ d, Family (fun x => (w.map (H.test (translate (aff a b x) y))).prod) d := by
  have e (x) : translate (aff a b x) y = fun i => (a i + y) + b i * x := by
    funext i
    exact add_right_comm _ _ _
  simp_rw [e]
  exact H.test_family _ _ w

theorem cap_pos (j : Option I) : 0 < H.cap j := by
  cases j with
  | none => exact Real.rpow_pos_of_pos (by norm_num) _
  | some i =>
    obtain ⟨g, hg⟩ := H.feasible 0 (RingOf E).zero_mem
    exact ((g.nonneg _).trans (hg i)).trans_lt (H.slack i)

variable [Fintype I] [Countable F] [Uncountable E]

def charge (z : U → K0 E) : Test F S I U → ℝ
  | .inl (_, i) => Real.log (H.cap i)
  | .inr A => Real.log (H.price z A)

private theorem word_bound (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E)
    (w : List (Test F S I U)) (y : K0 E) (hy : y ∈ RingOf E) :
    H.measure (translate z y) w ≤ Real.exp (w.map (H.charge z)).sum := by
  let p (A : Tensor F (S ⊕ U)) := Real.exp (Real.log (H.price z A))
  obtain ⟨g, hg, hp⟩ := H.price_controls z hz hy
  have h (A) : g.point H.inc A ≤ p A := by
    by_cases ha : A = 0
    · simp [ha, p]
    unfold p
    have hpos : 0 < H.price z A := zero_lt_one.trans_le (Tensor.value_one_le ((H.model z).point_mono H.inc) ha)
    rw [Real.exp_log hpos]
    exact hp A
  have he (i : Test F S I U) : H.scores p i = Real.exp (H.charge z i) := by
    rcases i with ⟨j, i⟩ | A
    · exact (Real.exp_log (H.cap_pos i)).symm
    · rfl
  refine ((H.supports_iff _ p).mp ⟨g, hg, h⟩ w).trans_eq ?_
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, Real.exp_add, he, ih]

private theorem generic_affine (a b : U → K0 E)
    (hz : ∀ x ∈ RingOf E, ∀ i, aff a b x i ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, ∀ w, ∀ x ∈ RingOf E, ∀ y ∈ RingOf E,
      H.measure (translate (aff a b x) y) w ≤ Real.exp (w.map (H.charge (aff a b (C c)))).sum := by
  have := countable_tensor (K := F) (S := S ⊕ U)
  let A (w : List (Test F S I U)) (y : RingOf E) (x : K0 E) :=
    (w.map (H.test (translate (aff a b x) y))).prod
  have hA w y : ∃ d, Family (A w y) d := H.affine_family a b w y.val
  refine (generic_bounds H.f H.mono A hA).mono fun c hc w x hx y hy => ?_
  exact hc w _ (fun j => H.word_bound _ (hz _ (C_mem c)) w _ j.2) ⟨y, hy⟩ x hx

private theorem profile_bound {J : Type} [Fintype J] (w : J → ℝ) (hw : ∑ j, w j = 1)
    (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) (v : J → U → K0 E)
    (h : ∀ l, ∀ y ∈ RingOf E, H.measure (translate z y) l ≤
      Real.exp (∑ j, w j * (l.map (H.charge (v j))).sum)) (A : Tensor F (S ⊕ U)) :
    Real.log (H.price z A) ≤ ∑ j, w j * Real.log (H.price (v j) A) := by
  let p (A : Tensor F (S ⊕ U)) := Real.exp (∑ j, w j * Real.log (H.price (v j) A))
  have e (i : Test F S I U) : Real.exp (∑ j, w j * H.charge (v j) i) = H.scores p i := by
    rcases i with ⟨j, i⟩ | B
    · simp only [charge, scores, ← Finset.sum_mul, hw, one_mul, Real.exp_log (H.cap_pos i)]
    · rfl
  have e' (l : List (Test F S I U)) :
      Real.exp (∑ j, w j * (l.map (H.charge (v j))).sum) = (l.map (H.scores p)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, Finset.sum_add_distrib,
        Real.exp_add, e, ih]
  obtain ⟨x, hx, hp, _⟩ := H.model_peak z hz
  obtain ⟨g, hg, he⟩ := (H.supports_iff _ _).mpr fun l => (h l x hx).trans_eq (e' l)
  by_cases ha : A = 0
  · simp [ha]
  rw [H.price_eq z hz hx hp g hg, Real.log_le_iff_le_exp
    (zero_lt_one.trans_le (Tensor.value_one_le (g.point_mono H.inc) ha))]
  exact he A

theorem star (a b : U → K0 E) (x : K0 E) (hx : x ∈ RingOf E) {n : ℕ}
    (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (hz : ∀ i, aff a b x i ∈ RingOf E)
    (he : ∀ j y, y ∈ RingOf E → ∀ i, aff a b (armEnd c r y j) i ∈ RingOf E) :
    ∀ᶠ u : E in cocountable, ∀ A : Tensor F (S ⊕ U),
      Real.log (H.price (aff a b x) A) ≤
        ∑ j, weight r j * Real.log (H.price (aff a b (armEnd c r (C u) j)) A) := by
  let e j y := aff a b (armEnd c r y j)
  have affine (j) : ∃ a' b', e j = aff a' b' := by
    cases j with
    | none =>
      refine ⟨a, fun i => b i * t (-r none), ?_⟩
      funext y i
      simp [e, aff, armEnd, mul_assoc]
    | some j =>
      refine ⟨(fun i => a i + b i * c j), fun i => b i * t (r (some j)), ?_⟩
      funext y i
      simp [e, aff, armEnd, mul_add, mul_assoc, add_assoc]
  have ends (j) : ∀ᶠ u : E in cocountable, ∀ w,
      ∀ y ∈ RingOf E, ∀ z ∈ RingOf E, H.measure (translate (e j y) z) w ≤
        Real.exp (w.map (H.charge (e j (C u)))).sum := by
    obtain ⟨v, w, eq⟩ := affine j
    have h : ∀ y ∈ RingOf E, ∀ i, e j y i ∈ RingOf E := he j
    rw [eq] at h ⊢
    exact H.generic_affine v w h
  refine (eventually_all.mpr ends).mono fun u hu => H.profile_bound _ (weight_sum hr) _ hz _ ?_
  intro l y hy
  obtain ⟨d, h⟩ := H.affine_family a b l y
  let R j := (l.map (H.charge (e j (C u)))).sum
  let μ := ∑ j, weight r j * R j
  refine h.assisted_star H.f H.mono H.scal c hc hd r hr R (fun j z hz => hu j l z hz y hy)
    μ ?_ x hx
  have eq : (∑ j, (μ - R j) / (r j : ℝ)) = 0 := by
    have hp : 0 < ∑ j, (r j : ℝ)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (Rat.cast_pos.mpr (hr j))) Finset.univ_nonempty
    have h : μ * (∑ j, (r j : ℝ)⁻¹) = ∑ j, (r j : ℝ)⁻¹ * R j := by
      simp only [μ, weight, div_mul_eq_mul_div, ← Finset.sum_div, div_mul_cancel₀ _ hp.ne']
    simp only [sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum, h,
      mul_comm (R _), sub_self]
  exact eq.ge

end OAI.LinearAlgebra.MatrixExponent.Valued.Problem
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Problem
open Spectral Prices Motion K0 ITensor Assignment Routing

variable {F E S I : Type} [Field F] [Field E] [Algebra F (K0 E)]
  [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I] (H : Problem F E S I)

omit [Fintype I] in
private theorem absorb (x : K0 E) (hx : x ∈ RingOf E) (t : Fraction)
    (k : Assignment H.f Unit)
    (hk : ∀ i, k.val (H.A i x) ≤ H.q i + t.val * (H.q i - H.p i)) (h : H.minimal x) :
    H.r ^ 2 ≤ radius H.inc H.o k ^ 2 + t.val := by
  obtain ⟨p, hp⟩ := H.feasible x hx
  obtain ⟨b, b₁, b₂⟩ := k.combine p
  let q := b.atSite (.inr ())
  have hq : q.Supports (fun i => H.A i x) H.p := by
    unfold q
    rw [← b.pull_atSite Sum.inr, atUnit]
    exact fun i => (b₂ _).trans (hp i)
  obtain ⟨c, hc, hr⟩ := segment H.inc (spectralComparison F) b H.o (.inl ()) (.inr ()) t
  rw [← b.pull_atSite Sum.inl, atUnit, Assignment.ext b₁] at hc hr
  have ht := t.property.1
  have ht' := sub_nonneg.mpr t.property.2
  have hcost : c.Supports (fun i => H.A i x) H.q := by
    intro i
    let A := H.A i x
    have hg := Real.geom_mean_le_arith_mean2_weighted ht' ht (k.nonneg A) (q.nonneg A)
      (sub_add_cancel 1 t.val)
    have h₁ := mul_le_mul_of_nonneg_left (hk i) ht'
    have h₂ := mul_le_mul_of_nonneg_left (hq i) ht
    have h₃ := mul_nonneg (sq_nonneg t.val) (sub_nonneg.mpr (H.slack i).le)
    change c.val A ≤ H.q i
    unfold A at *
    linarith only [(hc _).trans hg, h₁, h₂, h₃]
  have hr' := pow_le_pow_left₀ H.bound.1 (h c hcost) 2
  have h₁ : radius H.inc H.o q ≤ 1 := Tensor.dist_le_one _ (q.point_mono H.inc) _ _
  have h₂ : 0 ≤ radius H.inc H.o q := Assignment.dist_nonneg H.inc _ _ _
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 2) ht
  have h₄ := mul_nonneg ht (sq_nonneg (radius H.inc H.o k))
  have h₅ := mul_nonneg (mul_nonneg ht ht')
    (sq_nonneg (dist H.inc b (.inr (.inl ())) (.inr (.inr ()))))
  unfold q at h₃
  linarith only [hr', hr, h₃, h₄, h₅]

theorem continuity (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℚ, 0 < N ∧ ∀ (z : Bool → K0 E) (g : Assignment H.f Bool),
      (∀ i, z i ∈ RingOf E) → ↑N ≤ val E (z true - z false) →
      (∀ i, H.minimal (z i)) → H.Joint z g → dist H.inc g (.inr true) (.inr false) ≤ ε := by
  let t : Fraction := ⟨min (ε ^ 2 / 8) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ht : 0 < t.val := lt_min (by positivity) zero_lt_one
  let δ i := t.val * (H.q i - H.p i)
  have hd i : 0 < δ i := mul_pos ht (sub_pos.mpr (H.slack i))
  choose m _ hm using fun i => (H.poly i).choose_spec.uniform_continuous (hd i)
  obtain ⟨N, hN⟩ := (Set.finite_range m).bddAbove
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z g hz hv hl hp => ?_⟩
  have hb (b : Bool) := (pinned_iff H.inc H.o (g.atSite b) _ _ _).mp (hp b)
  have hr (b : Bool) : radius H.inc H.o (g.atSite b) = H.r :=
    le_antisymm (hb b).2 (hl b _ (hb b).1)
  let u : Fraction := ⟨1 / 2, by norm_num⟩
  obtain ⟨k, hk, hr'⟩ := segment H.inc (spectralComparison F) g H.o true false u
  rw [hr, hr] at hr'
  have hq (i : I) : k.val (H.A i (z true)) ≤ H.q i + δ i := by
    let j := g.atSite false
    have hv' : ↑(m i) ≤ val E (z true - z false) :=
      (WithTop.coe_le_coe.mpr ((hN ⟨i, rfl⟩).trans (le_max_left _ _))).trans hv
    have he (a : K0 E) (r : ℚ) (ha : val E a = ↑r) :
        j.val (scalar (RingOf E) _ a) = Real.exp (-(r : ℝ)) := by
      rw [← pad_scalar, j.old, H.scal _ _ ha]
    have hdiff := (abs_sub_le_iff.mp (hm i j.val j.mono he _ _ (hz true) (hz false) hv')).1
    have h₁ := (hb true).1 i
    have h₂ := (hb false).1 i
    refine (hk _).trans (mix_le ((g.atSite true).nonneg _) ((g.atSite false).nonneg _) ?_ ?_ u)
    · exact h₁.trans (le_add_of_nonneg_right (hd i).le)
    · unfold j at hdiff
      exact (sub_le_iff_le_add'.mp hdiff).trans (add_le_add_left h₂ _)
  have hk' := H.absorb (z true) (hz true) t k hq (hl true)
  have hh : t.val ≤ ε ^ 2 / 8 := min_le_left _ _
  dsimp only [u] at hr'
  nlinarith only [hk', hr', hh, hε]

end OAI.LinearAlgebra.MatrixExponent.Valued.Problem
end
end
