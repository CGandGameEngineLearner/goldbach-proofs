import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book000
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book001
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book002
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U]

def pad (A : Raw K S) : Raw K (S ⊕ U) where
  leg := Sum.elim A.leg fun _ => Unit
  fleg := Sum.rec (fun s => A.fleg s) (fun _ => inferInstanceAs (Fintype Unit))
  term := A.term
  factor i := Sum.rec (A.factor i) fun _ _ => 1

variable {U} [Nonempty S]

abbrev Covectors (A : Raw K (S ⊕ U)) := ∀ u, A.leg (.inr u) → K

def scalar (A : Raw K (S ⊕ U)) (v : A.Covectors) (i : A.term) : K :=
  ∏ u, ∑ y, v u y * A.factor i (.inr u) y

open Classical in
def weight (a : K) (s : S) : K := if s = Classical.arbitrary S then a else 1

def close (A : Raw K (S ⊕ U)) (v : A.Covectors) : Raw K S where
  leg s := A.leg (.inl s)
  term := A.term
  factor i s x := A.factor i (.inl s) x * weight (A.scalar v i) s

omit [Nonempty S] in
theorem pad_coeff (A : Raw K S) (x : ∀ s, (pad U A).leg s) :
    (pad U A).coeff x = A.coeff (fun s => x (.inl s)) := by
  simp only [coeff, Fintype.prod_sum_type]
  change (∑ i : A.term, (∏ s, A.factor i s (x (.inl s))) * ∏ _ : U, (1 : K)) = _
  simp

theorem close_action (A : Raw K (S ⊕ U)) (v : A.Covectors)
    (w : ∀ s, A.leg (.inl s) → K) :
    (∑ i : (A.close v).term, ∏ s, ∑ y, w s y * (A.close v).factor i s y) =
      ∑ i : A.term, (∏ s, ∑ y, w s y * A.factor i (.inl s) y) * A.scalar v i := by
  classical
  change (∑ i : A.term, ∏ s, ∑ y, w s y * (A.factor i (.inl s) y * weight (A.scalar v i) s)) = _
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.prod_mul_distrib]
  simp [weight]

theorem restricts_pad_iff (A : Raw K (S ⊕ U)) (B : Raw K S) :
    A.Restricts (pad U B) ↔ ∃ v : A.Covectors, (A.close v).Restricts B := by
  constructor
  · rintro ⟨L, h⟩
    let v : A.Covectors := fun u => L (.inr u) ()
    refine ⟨v, fun s => L (.inl s), fun x => ?_⟩
    let x' : ∀ s, (pad U B).leg s := Sum.rec x (fun _ => ())
    refine Eq.trans ?_ (close_action A v (fun s => L (.inl s) (x s))).symm
    have hx := h x'
    rw [pad_coeff] at hx
    simp only [Fintype.prod_sum_type] at hx
    exact hx
  · rintro ⟨v, L, h⟩
    refine ⟨Sum.rec L (fun u _ => v u), fun x => ?_⟩
    refine (pad_coeff B x).trans ((h _).trans ((close_action A v
      (fun s => L s (x (.inl s)))).trans ?_))
    simp only [Fintype.prod_sum_type]
    rfl

omit [Fintype S] [Nonempty S] in
theorem pad_scalar (A : Raw K S) (v : (pad U A).Covectors) (i : A.term) :
    (pad U A).scalar v i = ∏ u, v u () := by
  change U → Unit → K at v
  change (∏ u, ∑ y : Unit, v u y * 1) = _
  simp

theorem pad_restricts_iff (A B : Raw K S) :
    (pad U A).Restricts (pad U B) ↔ A.Restricts B := by
  classical
  rw [restricts_pad_iff]
  constructor
  · rintro ⟨v, h⟩
    suffices A.Restricts ((pad U A).close v) from this.trans h
    refine ⟨fun s x y => if y = x then weight (∏ u, v u ()) s else 0, fun x => ?_⟩
    change (∀ s, A.leg s) at x
    change (∑ i : A.term, ∏ s, A.factor i s (x s) * weight ((pad U A).scalar v i) s) = _
    simp [pad_scalar, mul_comm]
  · intro h
    let v : (pad U A).Covectors := fun _ _ => 1
    have he : ((pad U A).close v) ≈ A := by
      refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
      change A.term at i
      change A.factor i s x * weight ((pad U A).scalar v i) s = A.factor i s x
      simp [pad_scalar, weight, v]
    exact ⟨v, he.1.trans h⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U]

theorem pad_zero : pad U (0 : Raw K S) ≈ 0 := by
  constructor <;>
    exact ⟨fun _ _ _ => 0, fun _ => Finset.sum_congr rfl fun i _ => Empty.elim i⟩

theorem pad_one : pad U (1 : Raw K S) ≈ 1 := by
  let e (s : S ⊕ U) : (pad U (1 : Raw K S)).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x <;> rfl

theorem pad_mul (A B : Raw K S) : pad U (A * B) ≈ pad U A * pad U B := by
  let e (s : S ⊕ U) : (pad U (A * B)).leg s ≃ (pad U A * pad U B).leg s :=
    match s with
    | .inl s => Equiv.refl (A.leg s × B.leg s)
    | .inr _ => (Equiv.punitProd Unit).symm
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x
  · rfl
  · exact (one_mul (1 : K)).symm

theorem pad_add (A B : Raw K S) : (pad U A + pad U B).Restricts (pad U (A + B)) := by
  classical
  let L (s : S ⊕ U) : (pad U (A + B)).leg s → (pad U A + pad U B).leg s → K :=
    match s with
    | .inl s => fun (x y : A.leg s ⊕ B.leg s) => if y = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨L, fun x => Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_⟩
  change A.term ⊕ B.term at i
  cases s with
  | inl s =>
    have key (z : A.leg s ⊕ B.leg s) (f : A.leg s ⊕ B.leg s → K) :
        f z = ∑ y, (if y = z then (1 : K) else 0) * f y := by simp [ite_mul]
    exact key (x (.inl s)) ((A + B).factor i s)
  | inr u =>
    change 1 = ∑ y : Unit ⊕ Unit, 1 * (pad U A + pad U B).factor i (.inr u) y
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, one_mul]
    cases i
    · exact (add_zero (1 : K)).symm
    · exact (zero_add (1 : K)).symm

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable (K S : Type) [Field K] [Fintype S]

def diag (X : Type) [Fintype X] [DecidableEq X] : Raw K S :=
  ⟨fun _ => X, X, fun i _ x => if x = i then 1 else 0⟩

variable {K S}

theorem Restricts.zero (A : Raw K S) [Nonempty S] : A.Restricts 0 :=
  ⟨fun _ x _ => Empty.elim x, fun x => Empty.elim (x (Classical.arbitrary S))⟩

theorem zero_restricts_iff (A : Raw K S) :
    (0 : Raw K S).Restricts A ↔ ∀ x, A.coeff x = 0 := by
  constructor
  · rintro ⟨L, h⟩ x
    rw [h]
    exact Finset.sum_eq_zero (fun i _ => Empty.elim i)
  · intro h
    refine ⟨fun _ _ _ => 0, fun x => ?_⟩
    rw [h]
    exact (Finset.sum_eq_zero (fun i _ => Empty.elim i)).symm

theorem diag_equiv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) : diag K S X ≈ diag K S Y := by
  refine relabel e (fun _ => e) fun i _ x => ?_
  change X at x i
  change (if x = i then (1 : K) else 0) = if e x = e i then 1 else 0
  simp only [e.apply_eq_iff_eq]

theorem diag_sum (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    diag K S (X ⊕ Y) ≈ diag K S X + diag K S Y := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  intro i s x
  change X ⊕ Y at x i
  change (if x = i then (1 : K) else 0) = _
  rcases i with i | i <;> rcases x with x | x <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;> rfl

theorem term_bound (A : Raw K S) [DecidableEq A.term] :
    (diag K S A.term).Restricts A := by
  refine ⟨fun s x i => A.factor i s x, fun x => ?_⟩
  change A.coeff x = ∑ i : A.term, ∏ s, ∑ j : A.term,
    A.factor j s (x s) * if j = i then 1 else 0
  simp [coeff, mul_ite]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] [Nontrivial S]

theorem diag_restricts_le {m n : ℕ}
    (h : (diag K S (Fin n)).Restricts (diag K S (Fin m))) : m ≤ n := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne S
  obtain ⟨L, hL⟩ := h
  change S → Fin m → Fin n → K at L
  change ∀ x : S → Fin m, (∑ i : Fin m, ∏ s, if x s = i then (1 : K) else 0) =
    ∑ i : Fin n, ∏ s, ∑ y : Fin n, L s (x s) y * if y = i then 1 else 0 at hL
  simp [mul_ite] at hL
  let A : Matrix (Fin m) (Fin n) K := L u
  let B : Matrix (Fin n) (Fin m) K := fun k j => ∏ s ∈ Finset.univ.erase u, L s j k
  have hAB : A * B = 1 := by
    ext i j
    let x : S → Fin m := fun s => if s = u then i else j
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = ∑ k : Fin n, ∏ s, L s (x s) k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
        simp only [A, B, x, ↓reduceIte]
        congr 1
        apply Finset.prod_congr rfl
        intro s hs
        rw [ite_eq_right (Finset.ne_of_mem_erase hs)]
      _ = ∑ k : Fin m, ∏ s, if x s = k then (1 : K) else 0 := (hL x).symm
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · simp [x, hij]
          · rw [ite_eq_right hij]
            exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [x, huv.symm, Ne.symm hij])
        · intro k _ hk
          exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [x, Ne.symm hk])
        · simp
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa [hAB] using hr

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S U : Type} [Field K] [Fintype S] [Fintype U] [Nonempty S]

theorem close_add (A B : Raw K (S ⊕ U)) (v : (A + B).Covectors) :
    (A + B).close v ≈ A.close (fun u x => v u (.inl x)) + B.close (fun u x => v u (.inr x)) := by
  have hl (i : A.term) :
      (A + B).scalar v (.inl i) = A.scalar (fun u x => v u (.inl x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (A.factor i (.inr u)) (fun _ => 0) y) = _
    simp [Fintype.sum_sum_type]
  have hr (i : B.term) :
      (A + B).scalar v (.inr i) = B.scalar (fun u x => v u (.inr x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (fun _ => 0) (B.factor i (.inr u)) y) = _
    simp [Fintype.sum_sum_type]
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro (i | i) s (x | x)
  · exact congrArg (fun a => A.factor i (.inl s) x * weight a s) (hl i)
  · exact zero_mul _
  · exact zero_mul _
  · exact congrArg (fun a => B.factor i (.inl s) x * weight a s) (hr i)

theorem close_mul (A : Raw K S) (B : Raw K (S ⊕ U)) (v : (pad U A * B).Covectors) :
    (pad U A * B).close v ≈ A * B.close (fun u x => v u ((), x)) := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro ⟨i, j⟩ s ⟨x, y⟩
  have h : (pad U A * B).scalar v (i, j) = B.scalar (fun u z => v u ((), z)) j := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ z : Unit × B.leg (.inr u), v u z * (1 * B.factor j (.inr u) z.2)) = _
    simp [Fintype.sum_prod_type]
    rfl
  change A.factor i s x * B.factor j (.inl s) y * weight ((pad U A * B).scalar v (i, j)) s = _
  rw [h, mul_assoc]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S]

theorem diag_fin (n : ℕ) : ofRaw (Raw.diag K S (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact ofRaw_eq (Raw.relabel (Equiv.equivOfIsEmpty (Fin 0) Empty)
      (fun _ => Equiv.equivOfIsEmpty (Fin 0) Empty) (fun i => Fin.elim0 i))
  | succ n ih =>
    have h : ofRaw (Raw.diag K S (Fin 1)) = (1 : Tensor K S) := by
      apply ofRaw_eq
      refine Raw.relabel (Equiv.ofUnique (Fin 1) Unit)
        (fun _ => Equiv.ofUnique (Fin 1) Unit) fun i s x => ?_
      change Fin 1 at x i
      change (if x = i then (1 : K) else 0) = 1
      rw [ite_eq_left (Subsingleton.elim _ _)]
    rw [ofRaw_eq (Raw.diag_equiv finSumFinEquiv.symm), ofRaw_eq (Raw.diag_sum _ _),
      ofRaw_add, ih, h, Nat.cast_succ]

theorem diag_eq_natCast (X : Type) [Fintype X] [DecidableEq X] :
    ofRaw (Raw.diag K S X) = Fintype.card X := by
  rw [ofRaw_eq (Raw.diag_equiv (Fintype.equivFin X)), diag_fin]

theorem le_term_count (A : Raw K S) : ofRaw A ≤ Fintype.card A.term := by
  classical
  rw [← diag_eq_natCast, ofRaw_le]
  exact Raw.term_bound A

theorem exists_bound (A : Tensor K S) : ∃ n : ℕ, A ≤ n :=
  Quotient.inductionOn A fun a => ⟨_, le_term_count a⟩

variable [Nonempty S]

theorem zero_le (A : Tensor K S) : 0 ≤ A :=
  Quotient.inductionOn A fun a => Raw.Restricts.zero a

theorem ofRaw_eq_zero (A : Raw K S) : ofRaw A = 0 ↔ ∀ x, A.coeff x = 0 := by
  rw [← Raw.zero_restricts_iff, ← ofRaw_le]
  exact ⟨le_of_eq, fun h => le_antisymm h (zero_le _)⟩

theorem one_le (A : Tensor K S) : A ≠ 0 → 1 ≤ A := by
  refine Quotient.inductionOn A fun a ha => Raw.restricts_one a ?_
  exact not_forall.mp (fun h => ha ((ofRaw_eq_zero _).mpr h))

instance : Nontrivial (Tensor K S) := by
  refine ⟨1, 0, fun h => ?_⟩
  have he := (ofRaw_eq_zero (1 : Raw K S)).mp h (fun _ => ())
  change (∑ _ : Unit, ∏ _ : S, (1 : K)) = 0 at he
  simp at he

theorem natCast_le {m n : ℕ} (h : m ≤ n) : (m : Tensor K S) ≤ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Nat.cast_add, add_comm] using add_le_add_right 0 (d : Tensor K S) m (zero_le _)

theorem natCast_le_iff [Nontrivial S] (m n : ℕ) : (m : Tensor K S) ≤ n ↔ m ≤ n := by
  refine ⟨?_, natCast_le⟩
  rw [← diag_fin, ← diag_fin, ofRaw_le]
  exact Raw.diag_restricts_le

theorem le_dimension (A : Raw K S) : ofRaw A ≤ (∏ s, Fintype.card (A.leg s) : ℕ) := by
  classical
  let B := Raw.ofTable A.leg A.coeff
  have he : A ≈ B := Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
    (Raw.coeff_ofTable _ _ x).symm
  rw [ofRaw_eq he, ← Fintype.card_pi]
  exact le_term_count B

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] (U : Type) [Fintype U]

def pad : Tensor K S → Tensor K (S ⊕ U) :=
  Quotient.map (Raw.pad U) fun _ _ h =>
    ⟨(Raw.pad_restricts_iff _ _).mpr h.1, (Raw.pad_restricts_iff _ _).mpr h.2⟩

theorem pad_ofRaw (A : Raw K S) : pad U (ofRaw A) = ofRaw (Raw.pad U A) := rfl

theorem pad_le_ofRaw_iff {U : Type} [Fintype U] (s : Tensor K S) (A : Raw K (S ⊕ U)) :
    pad U s ≤ ofRaw A ↔ ∃ v : A.Covectors, s ≤ ofRaw (A.close v) :=
  Quotient.inductionOn s fun a => Raw.restricts_pad_iff A a

theorem pad_close_le (A : Raw K (S ⊕ U)) (v : A.Covectors) :
    pad U (ofRaw (A.close v)) ≤ ofRaw A :=
  (pad_le_ofRaw_iff _ A).mpr ⟨v, le_rfl⟩

theorem padding : Prices.Padding (pad (K := K) (S := S) U) where
  zero := ofRaw_eq (Raw.pad_zero U)
  one := ofRaw_eq (Raw.pad_one U)
  le_iff s t := Quotient.inductionOn₂ s t fun a b => Raw.pad_restricts_iff b a
  mul s t := Quotient.inductionOn₂ s t fun a b => ofRaw_eq (Raw.pad_mul U a b)
  pad_add_le s t := Quotient.inductionOn₂ s t fun a b => Raw.pad_add U a b
  split {s x y} := by
    refine Quotient.inductionOn₂ x y fun A B h => ?_
    obtain ⟨v, hv⟩ := (pad_le_ofRaw_iff s (A + B)).mp h
    rw [ofRaw_eq (Raw.close_add _ _ v), ofRaw_add] at hv
    exact ⟨_, _, pad_close_le U A _, pad_close_le U B _, hv⟩
  factor {s a x} := by
    refine Quotient.inductionOn₂ a x fun A B h => ?_
    obtain ⟨v, hv⟩ := (pad_le_ofRaw_iff s (Raw.pad U A * B)).mp h
    rw [ofRaw_eq (Raw.close_mul _ _ v), ofRaw_mul] at hv
    exact ⟨_, pad_close_le U B _, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

namespace Raw

def port {n : ℕ} (U : Finset S) (s : S) (i : Fin n) : Fin n :=
  if s ∈ U then i else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def shared (U : Finset S) (n : ℕ) : Raw K S :=
  ⟨fun _ => Fin n, Fin n, fun i s x => if x = port U s i then 1 else 0⟩

abbrev wire (a b : S) (n : ℕ) : Raw K S := shared K {a, b} n

end Raw

namespace Tensor

def shared (U : Finset S) (n : ℕ) : Tensor K S := ofRaw (Raw.shared K U n)

abbrev wire (a b : S) (n : ℕ) : Tensor K S := shared K {a, b} n

theorem shared_all (n : ℕ) : shared K (Finset.univ : Finset S) n = n := by
  rw [← diag_fin]
  apply ofRaw_eq
  exact Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => by
    change Fin n at x i
    change (if x = Raw.port Finset.univ s i then (1 : K) else 0) = if x = i then 1 else 0
    simp [Raw.port]

theorem shared_one (U : Finset S) : shared K U 1 = 1 := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.ofUnique (Fin 1) Unit)
    (fun _ => Equiv.ofUnique (Fin 1) Unit) fun i s x => ?_
  change Fin 1 at i x
  change (if x = Raw.port U s i then (1 : K) else 0) = 1
  rw [ite_eq_left (Subsingleton.elim _ _)]

theorem shared_mul (U : Finset S) (n m : ℕ) :
    shared K U (n * m) = shared K U n * shared K U m := by
  symm
  apply ofRaw_eq
  refine Raw.relabel finProdFinEquiv (fun _ => finProdFinEquiv) fun i s x => ?_
  change Fin n × Fin m at i x
  have he : Raw.port U s (finProdFinEquiv i) =
      finProdFinEquiv (Raw.port U s i.1, Raw.port U s i.2) := by
    unfold Raw.port
    split
    · rfl
    · exact Fin.ext (by simp [finProdFinEquiv])
  change (if x.1 = Raw.port U s i.1 then (1 : K) else 0) *
      (if x.2 = Raw.port U s i.2 then 1 else 0) =
      if finProdFinEquiv x = Raw.port U s (finProdFinEquiv i) then 1 else 0
  simp only [he, Equiv.apply_eq_iff_eq, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]

theorem shared_mono (U : Finset S) (hU : U.Nonempty) {n m : ℕ} (h : n ≤ m) :
    shared K U n ≤ shared K U m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := hU
  apply Raw.Restricts.pullback (fun _ (x : Fin n) => Fin.castAdd d x)
  intro x
  change S → Fin n at x
  change (∑ i : Fin n, ∏ t, if x t = Raw.port U t i then (1 : K) else 0) =
    ∑ i : Fin (n + d), ∏ t, if Fin.castAdd d (x t) = Raw.port U t i then 1 else 0
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin d))), add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro t _
    simp only [Raw.port, Fin.ext_iff]
    split <;> rfl
  · intro i _
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Raw.port, hs, ↓reduceIte, Fin.ext_iff]
    exact ite_eq_right (by simp; omega)

theorem wire_comm (a b : S) (n : ℕ) : wire K a b n = wire K b a n := by
  unfold wire
  rw [Finset.pair_comm]

theorem wire_mono (a b : S) : Monotone (wire K a b) :=
  fun _ _ h => shared_mono K _ (by simp) h

theorem one_le_wire (a b : S) {n : ℕ} (hn : 0 < n) : 1 ≤ wire K a b n := by
  rw [← shared_one K {a, b}]
  exact wire_mono K a b hn

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end
end

section
section

open Finset

namespace OAI.LinearAlgebra.MatrixExponent.Spectral

private def level (q l : ℕ) : Finset (Finset (Fin q)) :=
  univ.filter (fun x => x.card + 1 = l)

private theorem optimal_level (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ l : ℕ, 0 < (level q l).card ∧
      ((level q (l + 1)).card : ℝ) ≤ (level q l).card * r ∧
      ((level q (l - 1)).card : ℝ) * r ≤ (level q l).card := by
  let score (l : ℕ) := ((level q l).card : ℝ) / r ^ l
  obtain ⟨l, _, hmax⟩ := (range (q + 3)).exists_max_image score (by simp)
  have hl : 0 < (level q l).card := by
    have h1 : 0 < (level q 1).card := card_pos.mpr ⟨∅, by simp [level]⟩
    have hs : 0 < score 1 := div_pos (Nat.cast_pos.mpr h1) (pow_pos hr _)
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (pow_pos hr l)).mp
      (hs.trans_le (hmax 1 (by simp))))
  obtain ⟨x, hx⟩ := card_pos.mp hl
  have hx' := (mem_filter.mp hx).2
  have hq : x.card ≤ q := by simpa using card_le_univ x
  refine ⟨l, hl, ?_, ?_⟩
  · have h := (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mp
      (hmax (l + 1) (mem_range.mpr (by omega)))
    apply (mul_le_mul_iff_left₀ (pow_pos hr l)).mp
    simpa only [pow_succ', ← mul_assoc] using h
  · have h := (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mp
      (hmax (l - 1) (mem_range.mpr (by omega)))
    have heq : r ^ l = r * r ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    apply (mul_le_mul_iff_left₀ (pow_pos hr (l - 1))).mp
    simpa only [heq, ← mul_assoc] using h

variable {q : ℕ} (K : Type) [Field K]

private def sign (i : Fin q) (x : Finset (Fin q)) : K :=
  (-1) ^ (x.filter (· < i)).card

private theorem sign_sq (i : Fin q) (x : Finset (Fin q)) :
    sign K i x * sign K i x = 1 := by
  simp [sign, ← mul_pow]

private theorem sign_insert {i j : Fin q} {x : Finset (Fin q)} (hj : j ∉ x) :
    sign K i (insert j x) = if j < i then -sign K i x else sign K i x := by
  have h : j ∉ x.filter (· < i) := fun hj' => hj (mem_filter.mp hj').1
  by_cases e : j < i <;> simp [sign, filter_insert, e, h, pow_succ]

private theorem sign_erase {i j : Fin q} {x : Finset (Fin q)} (hj : j ∈ x) :
    sign K i (x.erase j) = if j < i then -sign K i x else sign K i x := by
  have h := sign_insert K (i := i) (j := j) (x := x.erase j) (by simp)
  rw [insert_erase hj] at h
  by_cases e : j < i <;> simp [e, h]

private def create (i : Fin q) (x y : Finset (Fin q)) : K :=
  if i ∈ x then 0 else if insert i x = y then sign K i x else 0

private def contract (i : Fin q) (x y : Finset (Fin q)) : K :=
  if i ∈ x then if x.erase i = y then sign K i x else 0 else 0

private theorem anticommutator {l : ℕ} (i j : Fin q) (x y : Finset (Fin q)) (hx : x ∈ level q l) :
    (∑ z ∈ level q (l + 1), create K i x z * contract K j z y) +
    (∑ z ∈ level q (l - 1), contract K j x z * create K i z y) =
    if i = j ∧ x = y then 1 else 0 := by
  have hx' := (mem_filter.mp hx).2
  have hu : (∑ z ∈ level q (l + 1), create K i x z * contract K j z y) =
      if i ∈ x then 0 else sign K i x * contract K j (insert i x) y := by
    by_cases hi : i ∈ x
    · simp [create, hi]
    · have ht : insert i x ∈ level q (l + 1) := by simp [level, hi, hx']
      simp [create, hi, ite_mul, ht]
  have hd : (∑ z ∈ level q (l - 1), contract K j x z * create K i z y) =
      if j ∈ x then sign K j x * create K i (x.erase j) y else 0 := by
    by_cases hj : j ∈ x
    · have ht : x.erase j ∈ level q (l - 1) := by
        have := card_erase_add_one hj
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      simp [contract, hj, ite_mul, ht]
    · simp [contract, hj]
  rw [hu, hd]
  by_cases he : i = j
  · subst j
    by_cases hi : i ∈ x
    · simp [hi, create, insert_erase hi, sign_erase K hi, mul_ite, sign_sq]
    · simp [hi, contract, sign_insert K hi, mul_ite, sign_sq]
  · by_cases hi : i ∈ x
    · simp [hi, he, create]
    by_cases hj : j ∈ x
    · rw [ite_eq_right hi, ite_eq_left hj]
      simp only [contract, create, mem_erase, mem_insert, hj, hi, or_true, and_false,
        ite_false, ite_true, erase_insert_of_ne he, sign_insert K hi, sign_erase K hj,
        he, false_and]
      by_cases ht : insert i (x.erase j) = y
      · rcases lt_or_gt_of_ne he with h | h <;> simp [ht, h, h.not_gt, mul_comm]
      · simp [ht]
    · simp [hi, hj, he, Ne.symm he, contract]

private noncomputable def entry (s : Finset (Finset (Fin q))) (i : Fin s.card) : Finset (Fin q) :=
  (s.equivFin.symm i).val

private theorem sum_entry (s : Finset (Finset (Fin q))) (f : Finset (Fin q) → K) :
    (∑ i, f (entry s i)) = ∑ x ∈ s, f x :=
  (s.equivFin.symm.sum_comp (fun x => f x.val)).trans (sum_coe_sort s f)

theorem exterior (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ H P M : ℕ, 0 < H ∧ (P : ℝ) ≤ H * r ∧ (M : ℝ) * r ≤ H ∧
    ∃ (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K)
      (A : Fin q → Fin H → Fin M → K) (B : Fin q → Fin M → Fin H → K),
      ∀ i j x y, (∑ z, L i x z * D j z y) + (∑ z, A j x z * B i z y) =
        if i = j ∧ x = y then 1 else 0 := by
  obtain ⟨l, hH, hP, hM⟩ := optimal_level q r hr
  let H := level q l
  let P := level q (l + 1)
  let M := level q (l - 1)
  refine ⟨H.card, P.card, M.card, hH, hP, hM,
    fun i x z => create K i (entry H x) (entry P z),
    fun j z y => contract K j (entry P z) (entry H y),
    fun j x z => contract K j (entry H x) (entry M z),
    fun i z y => create K i (entry M z) (entry H y), ?_⟩
  intro i j x y
  have he : Function.Injective (entry H) := Subtype.val_injective.comp H.equivFin.symm.injective
  rw [sum_entry K P (fun z => create K i (entry H x) z * contract K j z (entry H y)),
      sum_entry K M (fun z => contract K j (entry H x) z * create K i z (entry H y))]
  simpa only [he.eq_iff] using
    anticommutator K i j (entry H x) (entry H y) (H.equivFin.symm x).property

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

open Raw (port)
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

theorem shared_subset {U V : Finset S} (h : U ⊆ V) (n : ℕ) :
    shared K U n ≤ shared K V n := by
  let L (s : S) (x y : Fin n) := if x = port U s y then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) =
    ∑ i : Fin n, ∏ s, ∑ y, L s (x s) y * if y = port V s i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, L]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : s ∈ U
  · simp [port, hs, h hs]
  · simp [port, hs]

theorem shared_join {U V : Finset S} {c : S} (hu : c ∈ U) (hv : c ∈ V) (n : ℕ) :
    shared K (U ∪ V) n ≤ shared K U n * shared K V n := by
  let L (s : S) (x : Fin n) (y : Fin n × Fin n) :=
    if (s = c → y.1 = y.2) ∧ x = (if s ∈ U then y.1 else y.2) then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port (U ∪ V) s i then (1 : K) else 0) =
    ∑ ij : Fin n × Fin n, ∏ s, ∑ y, L s (x s) y *
      ((if y.1 = port U s ij.1 then 1 else 0) * (if y.2 = port V s ij.2 then 1 else 0))
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · apply Finset.prod_congr rfl
    intro s _
    by_cases e : s = c
    · subst s
      simp [L, port, hu, hv]
    · by_cases hs : s ∈ U <;> simp [L, port, hs, e]
  · intro j hj
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp [L, port, hu, hv, hj.symm]

theorem wire_triangle (a b c : S) (n : ℕ) :
    wire K a c n ≤ wire K a b n * wire K b c n :=
  (shared_subset K (by simp [Finset.insert_subset_iff]) n).trans
    (shared_join K (c := b) (U := {a, b}) (V := {b, c}) (by simp) (by simp) n)

theorem wire_self (a : S) {n : ℕ} (hn : 0 < n) : wire K a a n = 1 := by
  apply le_antisymm _ (one_le_wire K a a hn)
  let L (s : S) (x : Fin n) (_ : Unit) :=
    if s = a ∨ x.val = 0 then (1 : K) else 0
  refine ⟨L, fun x => ?_⟩
  change S → Fin n at x
  change (∑ i : Fin n, ∏ s, if x s = port {a, a} s i then (1 : K) else 0) =
    ∑ _ : Unit, ∏ s, ∑ j : Unit, L s (x s) j * 1
  rw [Fintype.sum_eq_single (x a)]
  · simp only [Fintype.sum_unique, mul_one]
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s = a <;> simp [L, port, hs, Fin.ext_iff]
  · intro i hi
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [port, hi.symm]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open Classical

variable {K S X Y I J L M : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

def array (f : (S → X) → K) : Tensor K S := ofRaw (Raw.ofTable (fun _ => X) f)

def signals (K : Type) [Field K] (e : S → I → L) : Tensor K S :=
  ofRaw ⟨fun _ => L, I, fun i s x => if x = e s i then 1 else 0⟩

omit [Nonempty S] in
theorem signals_wire [DecidableEq S] (a b : S) (n : ℕ) :
    signals K (Raw.port (n := n) {a, b}) = wire K a b n := rfl

omit [Nonempty S] in
theorem signals_mul (e : S → I → L) (f : S → J → M) :
    signals K (fun s (i : I × J) => (e s i.1, f s i.2)) = signals K e * signals K f := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
  change I × J at i
  change L × M at x
  change (if x = (e s i.1, f s i.2) then (1 : K) else 0) =
    (if x.1 = e s i.1 then 1 else 0) * (if x.2 = f s i.2 then 1 else 0)
  simp only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]

theorem use_signals (A : (S → X) → K) (B : (S → Y) → K) (e : S → I → L)
    (v : S → Y → L → K) (g : S → Y → L → X)
    (h : ∀ y, B y = ∑ i, (∏ s, v s (y s) (e s i)) * A (fun s => g s (y s) (e s i))) :
    array B ≤ array A * signals K e := by
  let P := Raw.ofTable (fun _ => X) A
  let Q := Raw.ofTable (fun _ => Y) B
  let f (s : S) (y : Y) (p : X × L) := if p.1 = g s y p.2 then v s y p.2 else 0
  refine ⟨f, fun y => ?_⟩
  change S → Y at y
  change Q.coeff y = ∑ t : P.term × I, ∏ s, ∑ p : X × L, f s (y s) p *
    (P.factor t.1 s p.1 * if p.2 = e s t.2 then 1 else 0)
  rw [show Q.coeff y = B y from Raw.coeff_ofTable _ _ _, h]
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, f, ite_mul, zero_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  exact (Raw.coeff_ofTable _ A _).symm

theorem array_pullback (A : (S → X) → K) (B : (S → Y) → K) (g : S → Y → X)
    (h : ∀ y, B y = A (fun s => g s (y s))) : array B ≤ array A := by
  apply Raw.Restricts.pullback g
  intro y
  exact (Raw.coeff_ofTable _ B _).trans ((h y).trans (Raw.coeff_ofTable _ A _).symm)

theorem array_mul (A : (S → X) → K) (B : (S → Y) → K) :
    array (fun y : S → X × Y => A (fun s => (y s).1) * B (fun s => (y s).2)) =
      array A * array B := by
  apply ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  rw [Raw.coeff_mul]
  change S → X × Y at x
  exact (Raw.coeff_ofTable _ _ x).trans
    (congrArg₂ (· * ·) (Raw.coeff_ofTable _ A _).symm (Raw.coeff_ofTable _ B _).symm)

theorem array_sum (A B : (S → X) → K) : array (fun y => A y + B y) ≤ array A + array B := by
  let P := Raw.ofTable (fun _ => X) A
  let Q := Raw.ofTable (fun _ => X) B
  let f (_ : S) (x : X) (y : X ⊕ X) := if Sum.elim id id y = x then (1 : K) else 0
  refine ⟨f, fun x => ?_⟩
  change S → X at x
  change (Raw.ofTable _ _).coeff x = ∑ t : P.term ⊕ Q.term, ∏ s,
    ∑ y : X ⊕ X, f s (x s) y * (P + Q).factor t s y
  simp only [Raw.coeff_ofTable, Fintype.sum_sum_type]
  change _ = (∑ t : P.term, ∏ s, ((∑ y, f s (x s) (.inl y) * P.factor t s y) +
      ∑ y, f s (x s) (.inr y) * 0)) +
    ∑ t : Q.term, ∏ s, ((∑ y, f s (x s) (.inl y) * 0) +
      ∑ y, f s (x s) (.inr y) * Q.factor t s y)
  have hf (z : X) (q : X → K) : (∑ y, (if y = z then (1 : K) else 0) * q y) = q z :=
    by simp [ite_mul]
  simp only [f, Sum.elim_inl, Sum.elim_inr, id_eq, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  change _ = (∑ t : P.term, ∏ s, ∑ y : X, (if y = x s then 1 else 0) * P.factor t s y) +
    ∑ t : Q.term, ∏ s, ∑ y : X, (if y = x s then 1 else 0) * Q.factor t s y
  refine (congrArg₂ (· + ·) (Raw.coeff_ofTable _ A x).symm (Raw.coeff_ofTable _ B x).symm).trans ?_
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.prod_congr rfl <;> intro s _ <;> exact (hf (x s) _).symm

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

omit [DecidableEq S] [Nonempty S] in
private theorem weighted_pullback (P Q : Raw K S) (g : ∀ s, Q.leg s → P.leg s)
    (v : ∀ s, Q.leg s → K)
    (h : ∀ x, Q.coeff x = (∏ s, v s (x s)) * P.coeff (fun s => g s (x s))) :
    ofRaw Q ≤ ofRaw P := by
  classical
  refine ⟨fun s x y => if y = g s x then v s x else 0, fun x => ?_⟩
  rw [h, Raw.coeff, Finset.mul_sum]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_mul_distrib]

abbrev Slot (X : Type) (q : ℕ) := X × Fin q × Fin q

def link (K : Type) [Field K] (a b : S) (q : ℕ) (x : S → Slot Unit q) : K :=
  if (x a).2.1 = (x b).2.2 then 1 else 0

theorem array_link (a b : S) (q : ℕ) : array (link K a b q) = wire K a b q := by
  classical
  apply le_antisymm
  · let L (s : S) (x : Slot Unit q) (y : Fin q) : K :=
      (if s = a then if x.2.1 = y then 1 else 0 else 1) *
      (if s = b then if x.2.2 = y then 1 else 0 else 1)
    refine ⟨L, fun x => ?_⟩
    change S → Slot Unit q at x
    rw [Raw.coeff_ofTable]
    change link K a b q x = ∑ i : Fin q, ∏ s, ∑ j, L s (x s) j *
      if j = Raw.port {a, b} s i then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [L, Finset.prod_mul_distrib]
    simp [Raw.port, link, mul_ite]
  · let v (s : S) (x : Fin q) := if s = a ∨ s = b ∨ x.val = 0 then (1 : K) else 0
    apply weighted_pullback _ _ (fun _ (x : Fin q) => ((), x, x)) v
    intro x
    change S → Fin q at x
    rw [Raw.coeff_ofTable]
    change (∑ i : Fin q, ∏ s, if x s = Raw.port {a, b} s i then (1 : K) else 0) =
      (∏ s, v s (x s)) * if x a = x b then 1 else 0
    rw [Fintype.sum_eq_single (x a)]
    · by_cases e : x a = x b
      · rw [ite_eq_left e, mul_one]
        apply Finset.prod_congr rfl
        intro s _
        by_cases ha : s = a
        · simp [Raw.port, v, ha]
        by_cases hb : s = b
        · simp [Raw.port, v, hb, e]
        simp [Raw.port, v, ha, hb, Fin.ext_iff]
      · rw [ite_eq_right e, mul_zero]
        apply Finset.prod_eq_zero (Finset.mem_univ b)
        simp [Raw.port, Ne.symm e]
    · intro i hi
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [Raw.port, hi.symm]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

abbrev Marked (K S X : Type) (q : ℕ) := (S → X) → Fin q → Fin q → K
abbrev Kernel (K : Type) (q H : ℕ) := Fin q → Fin q → Fin H → Fin H → K

variable {K S X : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype X]
variable {q H P : ℕ}

def placePair (T : Marked K S X q) (c j : S) (y : S → Slot X q) : K :=
  T (fun s => (y s).1) (y c).2.1 (y j).2.2

def child (T : Marked K S X q) (U : Kernel K q H) (a b : S) :
    Marked K S (Slot X H) q :=
  fun y i j => ∑ k, U i k (y a).2.1 (y b).2.2 * T (fun s => (y s).1) k j

def productKernel (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K) :
    Kernel K q H := fun i k x y => ∑ z, L i x z * D k z y

variable (T : Marked K S X q) (a b c j : S)

omit [DecidableEq S] in
theorem placePair_swap :
    array (placePair (fun y x z => T y z x) c j) = array (placePair T j c) := by
  let g (_ : S) (u : Slot X q) := (u.1, u.2.2, u.2.1)
  exact le_antisymm (array_pullback _ _ g fun _ => rfl) (array_pullback _ _ g fun _ => rfl)

omit [DecidableEq S] in
theorem child_flip (U : Kernel K q H) :
    array (placePair (child T (fun i k x y => U i k y x) a b) c j) =
      array (placePair (child T U b a) c j) := by
  let g (_ : S) (u : Slot (Slot X H) q) := ((u.1.1, u.1.2.2, u.1.2.1), u.2)
  exact le_antisymm (array_pullback _ _ g fun _ => rfl) (array_pullback _ _ g fun _ => rfl)

theorem child_sum (U V : Kernel K q H)
    (h : ∀ i k x y, U i k x y + V i k y x = if i = k ∧ x = y then 1 else 0) :
    array (placePair T c j) * wire K a b H ≤
      array (placePair (child T U a b) c j) + array (placePair (child T V b a) c j) := by
  rw [← child_flip T a b c j V, ← array_link a b H, ← array_mul]
  refine le_trans ?_ (array_sum _ _)
  let g (_ : S) (x : Slot X q × Slot Unit H) := ((x.1.1, x.2.2), x.1.2)
  apply array_pullback _ _ g
  intro x
  simp only [placePair, child, g, ← Finset.sum_add_distrib, ← add_mul, h, link]
  simp [ite_and, ite_mul, mul_ite]

theorem child_here (hq : 0 < q) (U : Kernel K q H) :
    array (placePair (child T U a b) a j) ≤ array (placePair T a j) * wire K a b H := by
  let e (s : S) (i : Fin q × Fin H) :=
    (Raw.port {a, a} s i.1, Raw.port {a, b} s i.2)
  have he : signals K e = wire K a b H := by
    rw [show signals K e = _ from signals_mul (Raw.port {a, a}) (Raw.port {a, b}),
      signals_wire, signals_wire, wire_self K a hq, one_mul]
  rw [← he]
  let v (s : S) (y : Slot (Slot X H) q) (i : Fin q × Fin H) :=
    (if s = a then U y.2.1 i.1 y.1.2.1 i.2 else 1) *
    (if s = b then if i.2 = y.1.2.2 then 1 else 0 else 1)
  apply use_signals _ _ e v (fun _ y i => (y.1.1, i.1, y.2.2))
  intro y
  simp only [Fintype.sum_prod_type, v, Finset.prod_mul_distrib]
  simp [e, Raw.port, placePair, child, mul_ite, ite_mul]

theorem child_cross (hq : 0 < q) (L : Fin q → Fin H → Fin P → K)
    (D : Fin q → Fin P → Fin H → K) :
    array (placePair (child T (productKernel L D) a b) c j) ≤
      array (placePair T b j) * (wire K a c H * wire K c b P) := by
  let e' (s : S) (i : Fin P × Fin H) := (Raw.port {c, b} s i.1, Raw.port {a, c} s i.2)
  let e (s : S) (i : Fin q × Fin P × Fin H) := (Raw.port {b, b} s i.1, e' s i.2)
  have he : signals K e = wire K a c H * wire K c b P := by
    rw [show signals K e = _ from signals_mul (Raw.port {b, b}) e',
      show signals K e' = _ from signals_mul (Raw.port {c, b}) (Raw.port {a, c}),
      signals_wire, signals_wire, signals_wire, wire_self K b hq, one_mul, mul_comm]
  rw [← he]
  let v (s : S) (y : Slot (Slot X H) q) (i : Fin q × Fin P × Fin H) :=
    (if s = c then L y.2.1 i.2.2 i.2.1 else 1) *
    (if s = b then D i.1 i.2.1 y.1.2.2 else 1) *
    (if s = a then if i.2.2 = y.1.2.1 then 1 else 0 else 1)
  apply use_signals _ _ e v (fun _ y i => (y.1.1, i.1, y.2.2))
  intro y
  simp only [Fintype.sum_prod_type, v, Finset.prod_mul_distrib]
  simp [e, e', Raw.port, placePair, child, productKernel, Finset.sum_mul, mul_ite, ite_mul]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

def dist (f : Tensor K S →+* ℝ) (a b : S) : ℝ :=
  Real.log (f (wire K a b 2)) / Real.log 2

variable (f : Tensor K S →+* ℝ)

theorem dist_self (a : S) : dist f a a = 0 := by
  simp [dist, wire_self K a (n := 2) (by decide)]

theorem dist_comm (a b : S) : dist f a b = dist f b a := by
  unfold dist
  rw [wire_comm K a b]

variable (hf : Monotone f)
include hf

private theorem price_bounds (a b : S) {n : ℕ} (hn : 0 < n) :
    1 ≤ f (wire K a b n) ∧ f (wire K a b n) ≤ (n : ℝ) := by
  refine ⟨by simpa using hf (one_le_wire K a b hn), ?_⟩
  have h : wire K a b n ≤ (n : Tensor K S) := by
    rw [← shared_all K n]
    exact shared_subset K (Finset.subset_univ _) n
  simpa using hf h

theorem dist_nonneg (a b : S) : 0 ≤ dist f a b :=
  div_nonneg (Real.log_nonneg (price_bounds f hf a b (by decide)).1)
    (Real.log_nonneg (by norm_num))

theorem dist_le_one (a b : S) : dist f a b ≤ 1 := by
  have h := price_bounds f hf a b (n := 2) (by decide)
  exact (div_le_one (Real.log_pos (by norm_num))).mpr
    (Real.log_le_log (zero_lt_one.trans_le h.1) (by simpa using h.2))

theorem price_wire (a b : S) {n : ℕ} (hn : 0 < n) :
    f (wire K a b n) = (n : ℝ) ^ dist f a b := by
  obtain ⟨p, _, _, hp⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative
    (fun k => f (wire K a b k))
    (fun m n _ _ => (congrArg f (shared_mul K {a, b} m n)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (wire_mono K a b h)) (fun _ h => price_bounds f hf a b h)
  have hp2 := hp 2 (by decide)
  have hd : dist f a b = p := by
    unfold dist
    rw [hp2, Nat.cast_ofNat, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hd]
  exact hp n hn

theorem dist_triangle (a b c : S) : dist f a c ≤ dist f a b + dist f b c := by
  have h := hf (wire_triangle K a b c 2)
  rw [f.map_mul] at h
  simp only [price_wire f hf _ _ (n := 2) (by decide), Nat.cast_ofNat,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectral

structure Splitting {S : Type} (d : S → S → ℝ) (V : (S → S → ℝ) → Prop) : Prop where
  self : ∀ a, d a a = 0
  comm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  nonneg : ∀ a b, 0 ≤ d a b
  wire : ∀ n : ℕ, 0 < n → V (fun a b => (n : ℝ) ^ d a b)
  swap : ∀ f, V f → V (fun a b => f b a)
  split : ∀ f, V f → ∀ a b, 0 < d a b → ∀ r : ℝ, 0 < r →
    ∃ u v, V u ∧ V v ∧
      (∀ c j, f c j ≤ u c j + v c j) ∧
      (∀ j, u a j ≤ f a j ∧ v b j ≤ f b j) ∧
      (∀ c j, d a c + d c b = d a b →
        u c j ≤ f b j * r ^ d c b ∧ v c j ≤ f a j * r ^ (-d a c))

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Splitting

private noncomputable def E (a : ℝ) := (2 : ℝ) ^ a

private theorem shift {x a : ℝ} (hx : x ≤ E a) (b : ℝ) : x * E b ≤ E (a + b) := by
  unfold E at *
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

private theorem combine {x y z a : ℝ} (h : x ≤ y + z) (hy : y ≤ E a) (hz : z ≤ E a) :
    x ≤ E (a + 1) := by
  unfold E at *
  rw [Real.rpow_add_one (by norm_num), mul_two]
  exact h.trans (add_le_add hy hz)

variable {S : Type} {d : S → S → ℝ} {V : (S → S → ℝ) → Prop}
variable (H : Splitting d V) {a b c s t x : S} {f : S → S → ℝ} {p : ℝ}

include H

private theorem split_shift (hf : V f) (hab : 0 < d a b) (g : ℝ) :
    ∃ u v, V u ∧ V v ∧
      (∀ c j, f c j ≤ u c j + v c j) ∧
      (∀ j, u a j ≤ f a j ∧ v b j ≤ f b j) ∧
      (∀ c j p, d a c = p * d a b → d c b = (1 - p) * d a b →
        u c j ≤ f b j * E ((1 - p) * g) ∧ v c j ≤ f a j * E (-p * g)) := by
  let r := E (g / d a b)
  obtain ⟨u, v, hu, hv, hsum, hend, hcross⟩ := H.split f hf a b hab r (by unfold r E; positivity)
  have pow_eq (z : ℝ) : r ^ (z * d a b) = E (z * g) := by
    unfold r E
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  refine ⟨u, v, hu, hv, hsum, hend, fun c j p hc hc' => ?_⟩
  have h := hcross c j (by rw [hc, hc']; ring)
  simpa only [hc, hc', ← neg_mul, pow_eq] using h

private theorem interpolate (hf : V f) (hab : 0 < d a b)
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    {A B : ℝ} (ha : f a x ≤ E A) (hb : f b x ≤ E B) :
    f c x ≤ E ((1 - p) * A + p * B + 1) := by
  obtain ⟨u, v, _, _, hsum, _, hcross⟩ := H.split_shift hf hab (A - B)
  obtain ⟨hu, hv⟩ := hcross c x p hc hc'
  apply combine (hsum c x)
  · rw [show (1 - p) * A + p * B = B + (1 - p) * (A - B) by ring]
    exact hu.trans (shift hb _)
  · rw [show (1 - p) * A + p * B = A + -p * (A - B) by ring]
    exact hv.trans (shift ha _)

private theorem halve (hab : 0 < d a b) (hst : 0 < d s t)
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    (hx : d s x = p * d s t) (hx' : d x t = (1 - p) * d s t)
    (k : ℕ) (hf : V f) {A B C D : ℝ}
    (hA : f a s ≤ E A) (hB : f a t ≤ E B) (hC : f b s ≤ E C) (hD : f b t ≤ E D) :
    f c x ≤ E ((1 - p) * A + p * D + p * (1 - p) * (B + C - A - D) / 2 ^ k + 2 + k) := by
  induction k generalizing f B C with
  | zero =>
    have ha := H.interpolate (H.swap f hf) hst hx hx' hA hB
    have hb := H.interpolate (H.swap f hf) hst hx hx' hC hD
    convert H.interpolate hf hab hc hc' ha hb using 2
    ring
  | succ k ih =>
    let g := (A - C + B - D) / 2
    obtain ⟨u, v, hu, hv, hsum, hend, hcross⟩ := H.split_shift hf hab g
    have left (j : S) : u a j ≤ f b j * E g ∧ v a j ≤ f a j := by
      simpa [E] using hcross a j 0 (by simp [H.self]) (by simp)
    have right (j : S) : u b j ≤ f b j ∧ v b j ≤ f a j * E (-g) := by
      simpa [E] using hcross b j 1 (by simp) (by simp [H.self])
    rw [Nat.cast_succ, ← add_assoc]
    apply combine (hsum c x)
    · have h := ih hu ((hend s).1.trans hA) ((left t).1.trans (shift hD g))
        ((right s).1.trans hC) ((right t).1.trans hD)
      convert h using 2
      unfold g
      rw [pow_succ]
      ring
    · have h := ih hv ((left s).2.trans hA) ((left t).2.trans hB)
        ((right s).2.trans (shift hA (-g))) ((hend t).2.trans hD)
      convert h using 2
      unfold g
      rw [pow_succ]
      ring

private theorem scaled (n : ℕ) : V (fun a b => E (n * d a b)) := by
  simpa only [E, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow, Nat.cast_ofNat]
    using H.wire (2 ^ n) (by positivity)

omit H in
private theorem slope {A B C : ℝ} (h : ∀ n : ℕ, E (n * A) ≤ E (n * B + C)) : A ≤ B := by
  by_contra! hAB
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (A - B))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hAB)).mp hn
  have he := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (h n)
  linarith

private theorem same (h : d a b = 0) (z : S) : d a z = d b z := by
  linarith [H.triangle a b z, H.triangle b a z, H.comm b a]

private theorem one_segment
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b) (y : S) :
    d c y ≤ (1 - p) * d a y + p * d b y := by
  rcases (H.nonneg a b).eq_or_lt with hab | hab
  · rw [← hab, mul_zero] at hc hc'
    rw [H.same hc y, ← H.same hc' y]
    exact le_of_eq (by ring)
  apply slope (C := 1)
  intro n
  convert H.interpolate (x := y) (H.scaled n) hab hc hc' le_rfl le_rfl using 2
  ring

theorem busemann
    (hc : d a c = p * d a b) (hc' : d c b = (1 - p) * d a b)
    (hx : d s x = p * d s t) (hx' : d x t = (1 - p) * d s t) :
    d c x ≤ (1 - p) * d a s + p * d b t := by
  rcases (H.nonneg a b).eq_or_lt with hab | hab
  · rw [← hab, mul_zero] at hc hc'
    rw [H.same hc s, ← H.same hc' t, H.comm c x, H.comm c s, H.comm c t]
    exact H.one_segment hx hx' c
  rcases (H.nonneg s t).eq_or_lt with hst | hst
  · rw [← hst, mul_zero] at hx hx'
    rw [H.comm a s, H.same hx a, H.comm x a, H.comm b t, ← H.same hx' b, H.comm x b]
    exact H.one_segment hc hc' x
  let A := (1 - p) * d a s + p * d b t
  let R := p * (1 - p) * (d a t + d b s - d a s - d b t)
  have bound (k : ℕ) : d c x ≤ A + R / 2 ^ k := by
    apply slope (C := 2 + k)
    intro n
    convert H.halve hab hst hc hc' hx hx' k (H.scaled n) le_rfl le_rfl le_rfl le_rfl using 2
    unfold A R
    ring
  change d c x ≤ A
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (d c x - A))
  have hp : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hz := (div_lt_iff₀ (sub_pos.mpr h)).mp (hk.trans hp)
  have hu := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp
    (show d c x - A ≤ R / 2 ^ k by linarith [bound k])
  linarith

theorem unique_midpoint
    (hc : d a c = d a b / 2) (hc' : d c b = d a b / 2)
    (hx : d a x = d a b / 2) (hx' : d x b = d a b / 2) :
    d c x = 0 := by
  have h := H.busemann (a := a) (b := b) (c := c) (s := a) (t := b) (x := x)
    (p := 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [H.self, H.self] at h
  linarith [H.nonneg c x]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Splitting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S X : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype X]
variable (f : Tensor K S →+* ℝ) (hf : Monotone f)

private def family (p : S → S → ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (q : ℕ) (_ : 0 < q) (T : Marked K S X q) (w : ℝ),
    0 ≤ w ∧ p = fun a b => w * f (array (placePair T a b))

include hf

omit [Nonempty S] in
private theorem price_at_most (a b : S) {n : ℕ} {v : ℝ} (hn : (n : ℝ) ≤ v) :
    f (wire K a b n) ≤ v ^ dist f a b := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have h := hf (shared_subset K (Finset.subset_univ {a, b}) 0)
    rw [shared_all, Nat.cast_zero, map_zero] at h
    exact h.trans (Real.rpow_nonneg (by simpa using hn) _)
  · rw [price_wire f hf a b h]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hn (dist_nonneg f hf a b)

private theorem price_cross {q H P : ℕ} (hq : 0 < q) (hH : 0 < H) {r : ℝ} (hr : 0 < r)
    (hP : (P : ℝ) ≤ H * r) (T : Marked K S X q)
    (L : Fin q → Fin H → Fin P → K) (D : Fin q → Fin P → Fin H → K)
    (a b c j : S) (hc : dist f a c + dist f c b = dist f a b) :
    f (array (placePair (child T (productKernel L D) a b) c j)) ≤
      (H : ℝ) ^ dist f a b * (f (array (placePair T b j)) * r ^ dist f c b) := by
  have ht : 0 ≤ f (array (placePair T b j)) := by
    simpa only [map_zero] using hf (zero_le (array (placePair T b j)))
  have h := hf (child_cross T a b c j hq L D)
  rw [f.map_mul, f.map_mul, price_wire f hf a c hH] at h
  refine h.trans ?_
  calc
    _ ≤ f (array (placePair T b j)) * ((H : ℝ) ^ dist f a c * ((H : ℝ) * r) ^ dist f c b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (price_at_most f hf c b hP) (by positivity)) ht
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg H) hr.le, ← hc,
        Real.rpow_add (by exact_mod_cast hH : (0 : ℝ) < H)]
      ring

private theorem splits : Splitting (dist f) (family f) where
  self := dist_self f
  comm := dist_comm f
  triangle := dist_triangle f hf
  nonneg := dist_nonneg f hf
  wire n hn := by
    refine ⟨Unit, inferInstance, n, hn, fun _ i k => if i = k then 1 else 0, 1,
      zero_le_one, ?_⟩
    funext a b
    change _ = 1 * f (array (link K a b n))
    rw [one_mul, array_link, price_wire f hf a b hn]
  swap _ h := by
    obtain ⟨X, _, q, hq, T, w, hw, rfl⟩ := h
    refine ⟨X, inferInstance, q, hq, fun y i j => T y j i, w, hw, ?_⟩
    funext a b
    rw [placePair_swap]
  split _ h a b _ r hr := by
    obtain ⟨X, _, q, hq, T, w, hw, rfl⟩ := h
    obtain ⟨H, P, M, hH, hP, hM, L, D, A, B, he⟩ := exterior K q r hr
    let U := productKernel L D
    let V := productKernel (fun i y z => B i z y) (fun k z x => A k x z)
    have huv : ∀ i k x y, U i k x y + V i k y x = if i = k ∧ x = y then 1 else 0 := by
      intro i k x y
      simpa only [U, V, productKernel, mul_comm (B _ _ _)] using he i k x y
    let u := child T U a b
    let v := child T V b a
    let t := (H : ℝ) ^ dist f a b
    have ht : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast hH) _
    let W := w / t
    have hW : 0 ≤ W := div_nonneg hw ht.le
    have hWt : W * t = w := div_mul_cancel₀ _ ht.ne'
    have scale {x y : ℝ} (h : x ≤ t * y) : W * x ≤ w * y := by
      simpa only [← mul_assoc, hWt] using mul_le_mul_of_nonneg_left h hW
    refine ⟨_, _, ⟨_, inferInstance, q, hq, u, W, hW, rfl⟩,
      ⟨_, inferInstance, q, hq, v, W, hW, rfl⟩, ?_, ?_, ?_⟩
    · intro c j
      have h := hf (child_sum T a b c j U V huv)
      rw [f.map_mul, f.map_add, price_wire f hf a b hH] at h
      dsimp only
      rw [← hWt, ← mul_add, mul_assoc, mul_comm t]
      exact mul_le_mul_of_nonneg_left h hW
    · intro j
      have here (a b : S) (k : Kernel K q H) := hf (child_here T a b j hq k)
      constructor
      · apply scale
        simpa only [f.map_mul, price_wire f hf a b hH, mul_comm, t, u] using here a b U
      · apply scale
        simpa only [f.map_mul, price_wire f hf b a hH, dist_comm f b a, mul_comm, t, v]
          using here b a V
    · intro c j hc
      constructor
      · rw [mul_assoc]
        exact scale (price_cross f hf hq hH hr hP T L D a b c j hc)
      · have hc' : dist f b c + dist f c a = dist f b a := by
          rw [dist_comm f b c, dist_comm f c a, add_comm, hc, dist_comm]
        have hm : (M : ℝ) ≤ (H : ℝ) * r⁻¹ := (le_div_iff₀ hr).mpr hM
        have h := price_cross f hf hq hH (inv_pos.mpr hr) hm T (fun i y z => B i z y)
          (fun k z x => A k x z) b a c j hc'
        rw [dist_comm f b a, dist_comm f c a, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
        rw [mul_assoc]
        exact scale h

theorem busemann {a b c s t x : S} {u : ℝ}
    (hc : dist f a c = u * dist f a b) (hc' : dist f c b = (1 - u) * dist f a b)
    (hx : dist f s x = u * dist f s t) (hx' : dist f x t = (1 - u) * dist f s t) :
    dist f c x ≤ (1 - u) * dist f a s + u * dist f b t :=
  (splits f hf).busemann hc hc' hx hx'

theorem unique_midpoint {a b c x : S}
    (hc : dist f a c = dist f a b / 2) (hc' : dist f c b = dist f a b / 2)
    (hx : dist f a x = dist f a b / 2) (hx' : dist f x b = dist f a b / 2) :
    dist f c x = 0 :=
  (splits f hf).unique_midpoint hc hc' hx hx'

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

abbrev Fiber (f : T → S) (s : S) := {t // f t = s}

def group (f : T → S) (A : Raw K T) : Raw K S where
  term := A.term
  leg s := ∀ t : Fiber f s, A.leg t
  factor i s x := ∏ t : Fiber f s, A.factor i t (x t)

omit [DecidableEq T] in
private theorem fiber_prod (f : T → S) (v : ∀ s, Fiber f s → K) :
    (∏ s, ∏ t, v s t) = ∏ t, v (f t) ⟨t, rfl⟩ := by
  rw [← Fintype.prod_fiberwise f (fun t => v (f t) ⟨t, rfl⟩)]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t _ => ?_
  rcases t with ⟨t, rfl⟩
  rfl

theorem coeff_group (f : T → S) (A : Raw K T) (x : ∀ s, (A.group f).leg s) :
    (A.group f).coeff x = A.coeff (fun t => x (f t) ⟨t, rfl⟩) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fiber_prod f (fun s t => A.factor i t (x s t))

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
namespace OAI.LinearAlgebra.MatrixExponent
open Spectral Spectral.Raw
variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem Valued.Restricts.group {O : Subring K} {A B : Raw K T}
    (h : Valued.Restricts O A B) (f : T → S) :
    Valued.Restricts O (A.group f) (B.group f) := by
  obtain ⟨L, hL, h⟩ := h
  let M (s : S) (x : (B.group f).leg s) (y : (A.group f).leg s) :=
    ∏ t : Fiber f s, L t (x t) (y t)
  refine ⟨M, fun _ _ _ => O.prod_mem fun t _ => hL t _ _, fun x => ?_⟩
  have hw (i : A.term) (s : S) :
      (∑ y, M s (x s) y * (A.group f).factor i s y) =
        ∏ t : Fiber f s, ∑ y, L t (x s t) y * A.factor i t y := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Finset.prod_mul_distrib.symm
  rw [coeff_group, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (fiber_prod f (fun s t => ∑ y, L t (x s t) y * A.factor i t y)).symm.trans
    (Finset.prod_congr rfl fun s _ => (hw i s).symm)
end OAI.LinearAlgebra.MatrixExponent
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem Restricts.group {A B : Raw K T} (h : A.Restricts B) (f : T → S) :
    (A.group f).Restricts (B.group f) :=
  ((Valued.top_restricts h).group f).forget

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
namespace OAI.LinearAlgebra.MatrixExponent
open Spectral Spectral.Raw
variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq S] in

theorem Valued.Restricts.rows {O : Subring K} {A B : Raw K S} (e : B.term ≃ A.term)
    (h : ∀ s x, (∃ y, ∀ i, B.factor i s x = A.factor (e i) s y) ∨
      (∀ i, B.factor i s x = 0)) : Valued.Restricts O A B := by
  classical
  have each s x : ∃ v : A.leg s → K, (∀ y, v y ∈ O) ∧
      ∀ i, B.factor i s x = ∑ y, v y * A.factor (e i) s y := by
    rcases h s x with ⟨y, hy⟩ | hz
    · exact ⟨fun z => if z = y then 1 else 0, fun z => by by_cases e : z = y <;> simp [e],
        fun i => by simp [hy, ite_mul]⟩
    · exact ⟨fun _ => 0, fun _ => O.zero_mem, fun i => by simp [hz]⟩
  choose v hi hv using each
  refine ⟨v, hi, fun x => ?_⟩
  rw [← e.sum_comp]
  simp only [coeff, hv]
end OAI.LinearAlgebra.MatrixExponent
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq S] in
theorem Restricts.rows {A B : Raw K S} (e : B.term ≃ A.term)
    (h : ∀ s x, (∃ y, ∀ i, B.factor i s x = A.factor (e i) s y) ∨
      (∀ i, B.factor i s x = 0)) : A.Restricts B :=
  (Valued.Restricts.rows (O := ⊤) e h).forget

theorem integral_group_zero {O : Subring K} (f : T → S) :
    (Valued.equiv O).r ((0 : Raw K T).group f) 0 :=
  ⟨.rows (Equiv.refl _) fun _ _ => Or.inr (fun i => Empty.elim i),
    .rows (Equiv.refl _) fun _ _ => Or.inr (fun i => Empty.elim i)⟩

theorem group_zero (f : T → S) : (0 : Raw K T).group f ≈ 0 :=
  Valued.forget_equiv (integral_group_zero (O := ⊤) f)

theorem integral_group_one {O : Subring K} (f : T → S) :
    (Valued.equiv O).r ((1 : Raw K T).group f) 1 := by
  refine Valued.relabel (Equiv.refl _) (fun s => Equiv.ofUnique (Fiber f s → Unit) Unit) ?_
  exact fun i s x => Finset.prod_const_one

theorem group_one (f : T → S) : (1 : Raw K T).group f ≈ 1 :=
  Valued.forget_equiv (integral_group_one (O := ⊤) f)

theorem integral_group_mul {O : Subring K} (f : T → S) (A B : Raw K T) :
    (Valued.equiv O).r ((A * B).group f) (A.group f * B.group f) := by
  let g (s : S) : ((A * B).group f).leg s ≃ (A.group f * B.group f).leg s :=
    { toFun := fun x => (fun t => (x t).1, fun t => (x t).2)
      invFun := fun x t => (x.1 t, x.2 t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Valued.relabel (Equiv.refl _) g fun _ _ _ => Finset.prod_mul_distrib

theorem group_mul (f : T → S) (A B : Raw K T) :
    (A * B).group f ≈ A.group f * B.group f :=
  Valued.forget_equiv (integral_group_mul (O := ⊤) f A B)

theorem integral_group_add {O : Subring K} (f : T → S) (hf : Function.Surjective f) (A B : Raw K T) :
    (Valued.equiv O).r ((A + B).group f) (A.group f + B.group f) := by
  classical
  let X := (A + B).group f
  let Y := A.group f + B.group f
  let inc (s : S) : Y.leg s → X.leg s :=
    Sum.elim (fun x t => .inl (x t)) (fun x t => .inr (x t))
  have matchRows (s : S) (x : Y.leg s) (i : Y.term) :
      Y.factor i s x = X.factor i s (inc s x) := by
    obtain ⟨t, ht⟩ := hf s
    rcases i with i | i <;> rcases x with x | x
    · rfl
    · exact (Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht⟩ : Fiber f s)) rfl).symm
    · exact (Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht⟩ : Fiber f s)) rfl).symm
    · rfl
  change (Valued.equiv O).r X Y
  refine ⟨.rows (Equiv.refl _) (fun s x => .inl ⟨inc s x, matchRows s x⟩),
    .rows (Equiv.refl _) fun s x => ?_⟩
  by_cases hz : ∀ i, X.factor i s x = 0
  · exact Or.inr hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  suffices ∃ y, inc s y = x by
    obtain ⟨y, rfl⟩ := this
    exact Or.inl ⟨y, fun j => (matchRows s y j).symm⟩
  have each (t : Fiber f s) : (A + B).factor i t (x t) ≠ 0 :=
    fun h => hi (Finset.prod_eq_zero (Finset.mem_univ t) h)
  rcases i with i | i
  · have h (t : Fiber f s) : ∃ y, Sum.inl y = x t := by
      have hh := each t
      cases hx : x t with
      | inl y => exact ⟨y, rfl⟩
      | inr y => exact False.elim (hh (by rw [hx]; rfl))
    choose y hy using h
    exact ⟨.inl y, funext hy⟩
  · have h (t : Fiber f s) : ∃ y, Sum.inr y = x t := by
      have hh := each t
      cases hx : x t with
      | inl y => exact False.elim (hh (by rw [hx]; rfl))
      | inr y => exact ⟨y, rfl⟩
    choose y hy using h
    exact ⟨.inr y, funext hy⟩

theorem group_add (f : T → S) (hf : Function.Surjective f) (A B : Raw K T) :
    (A + B).group f ≈ A.group f + B.group f :=
  Valued.forget_equiv (integral_group_add (O := ⊤) f hf A B)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def group (f : T → S) (hf : Function.Surjective f) : Tensor K T →+* Tensor K S where
  toFun := Quotient.map (Raw.group f) fun _ _ h => ⟨h.1.group f, h.2.group f⟩
  map_zero' := ofRaw_eq (Raw.group_zero f)
  map_one' := ofRaw_eq (Raw.group_one f)
  map_mul' A B := Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_mul f a b)
  map_add' A B := Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_add f hf a b)

theorem group_ofRaw (f : T → S) (hf : Function.Surjective f) (A : Raw K T) :
    group f hf (ofRaw A) = ofRaw (A.group f) := rfl

theorem group_mono (f : T → S) (hf : Function.Surjective f) :
    Monotone (group (K := K) f hf) :=
  fun A B => Quotient.inductionOn₂ A B fun _ _ h => Raw.Restricts.group h f

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

abbrev Cube (n : ℕ) := Fin n → Bool

namespace Cube

variable {n : ℕ}

def flip (J : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ J then !(x i) else x i

@[simp] theorem flip_flip (J : Finset (Fin n)) (x : Cube n) : flip J (flip J x) = x := by
  funext i
  by_cases h : i ∈ J <;> simp [flip, h]

theorem flip_union {I J : Finset (Fin n)} (h : Disjoint I J) (x : Cube n) :
    flip (I ∪ J) x = flip I (flip J x) := by
  funext i
  by_cases hi : i ∈ I
  · simp [flip, hi, Finset.disjoint_left.mp h hi]
  · simp [flip, hi]

private theorem sum_flip (J : Finset (Fin n)) (f : Cube n → ℝ) :
    ∑ x, f (flip J x) = ∑ x, f x :=
  Equiv.sum_comp (⟨flip J, flip J, flip_flip J, flip_flip J⟩ : Equiv.Perm (Cube n)) f

variable (d : Cube n → Cube n → ℝ) {κ : ℝ}
variable (hs : ∀ a b c e, (d a c) ^ 2 + (d b e) ^ 2 ≤
  κ * ((d a b) ^ 2 + (d b c) ^ 2 + (d c e) ^ 2 + (d e a) ^ 2))

def energy (J : Finset (Fin n)) : ℝ := ∑ x, (d x (flip J x)) ^ 2

include hs in
private theorem energy_split {I J : Finset (Fin n)} (h : Disjoint I J) :
    energy d (I ∪ J) ≤ κ * (energy d I + energy d J) := by
  let f (I : Finset (Fin n)) (x : Cube n) := (d x (flip I x)) ^ 2
  have bound (x : Cube n) :
      f (I ∪ J) x + f (I ∪ J) (flip I x) ≤
        κ * (f I x + f J (flip I x) + f I (flip (I ∪ J) x) + f J (flip J x)) := by
    have hj : flip (I ∪ J) (flip I x) = flip J x := by
      rw [Finset.union_comm, flip_union h.symm, flip_flip]
    have hi : flip I (flip (I ∪ J) x) = flip J x := by rw [flip_union h, flip_flip]
    have hu : flip J (flip I x) = flip (I ∪ J) x := by rw [← flip_union h.symm, Finset.union_comm]
    simp only [f, hj, hi, hu, flip_flip]
    exact hs _ _ _ _
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flip] at H
  change energy d (I ∪ J) + energy d (I ∪ J) ≤
    κ * (energy d I + energy d J + energy d I + energy d J) at H
  linarith

include hs in
theorem energy_bound (hk : 0 ≤ κ) {m : ℝ}
    (he : ∀ x i, (d x (flip {i} x)) ^ 2 ≤ m) (k : ℕ)
    (J : Finset (Fin n)) (hJ : J.card = 2 ^ k) :
    energy d J ≤ (2 * κ) ^ k * Fintype.card (Cube n) * m := by
  induction k generalizing J with
  | zero =>
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ
    simpa [energy] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x i)
  | succ k ih =>
    rw [pow_succ] at hJ
    obtain ⟨I, hi, hI⟩ := Finset.exists_subset_card_eq (show 2 ^ k ≤ J.card by omega)
    have hr : (J \ I).card = 2 ^ k := by rw [Finset.card_sdiff_of_subset hi]; omega
    calc
      energy d J = energy d (I ∪ (J \ I)) := by rw [Finset.union_sdiff_of_subset hi]
      _ ≤ κ * (energy d I + energy d (J \ I)) := energy_split d hs Finset.disjoint_sdiff
      _ ≤ κ * ((2 * κ) ^ k * Fintype.card (Cube n) * m + (2 * κ) ^ k * Fintype.card (Cube n) * m) :=
        mul_le_mul_of_nonneg_left (add_le_add (ih I hI) (ih _ hr)) hk
      _ = _ := by ring

end Cube
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K] {S I : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I]

theorem connected (A B : I → S)
    (h : ∀ U : Finset S, U.Nonempty → U ≠ Finset.univ → ∃ i, A i ∈ U ∧ B i ∉ U) :
    (2 : Tensor K S) ≤ ∏ i, wire K (A i) (B i) 2 := by
  classical
  let P (U : Finset S) := U.Nonempty ∧ ∃ E : Finset I,
    (∀ i ∈ E, B i ∈ U) ∧ shared K U 2 ≤ ∏ i ∈ E, wire K (A i) (B i) 2
  have hi : ∃ U, P U := by
    let a := Classical.arbitrary S
    refine ⟨{a}, by simp, ∅, by simp, ?_⟩
    rw [show shared K {a} 2 = 1 by simpa [wire] using wire_self K a (n := 2) (by decide), Finset.prod_empty]
    exact le_rfl
  obtain ⟨U, ⟨hne, E, hE, hU⟩, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite {U | P U}) hi
  have hu : U = Finset.univ := by
    by_contra hu
    obtain ⟨i, ha, hb⟩ := h U hne hu
    have fresh : i ∉ E := fun hk => hb (hE i hk)
    have ext : P (insert (B i) U) := by
      refine ⟨by simp, insert i E, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · exact Finset.mem_insert_of_mem (hE _ hj)
      · rw [Finset.prod_insert fresh]
        have step := shared_join K (U := {A i, B i}) (by simp) ha 2
        rw [show ({A i, B i} : Finset S) ∪ U = insert (B i) U by simp [ha]] at step
        exact step.trans (mul_le_mul_left _ _ _ hU)
    exact hb (hmax ext (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  rw [hu, shared_all, Nat.cast_ofNat] at hU
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact hU.trans (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

theorem cube_connected (n : ℕ) :
    (2 : Tensor K (Cube n)) ≤ ∏ i : Cube n × Fin n, wire K i.1 (Cube.flip {i.2} i.1) 2 := by
  apply connected
  intro U ⟨x, hx⟩ hU
  by_contra! bad
  have closed (J : Finset (Fin n)) : Cube.flip J x ∈ U := by
    induction J using Finset.induction_on with
    | empty => rw [show Cube.flip ∅ x = x by funext i; simp [Cube.flip]]; exact hx
    | insert i J hi ih =>
      rw [← Finset.singleton_union, Cube.flip_union (by simp [hi])]
      exact bad (Cube.flip J x, i) ih
  apply hU
  apply Finset.eq_univ_of_forall
  intro y
  let J := Finset.univ.filter (fun i => x i ≠ y i)
  have he : Cube.flip J x = y := by
    funext i
    cases h₁ : x i <;> cases h₂ : y i <;> simp [J, Cube.flip, h₁, h₂]
  exact he ▸ closed J

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

namespace Raw

theorem group_pad (f : S ⊕ T → S) (h : ∀ s, f (.inl s) = s) (A : Raw K S) :
    (pad T A).group f ≈ A := by
  let src (s : S) : Fiber f s := ⟨.inl s, h s⟩
  let B := (pad T A).group f
  let get (s : S) (x : B.leg s) : A.leg s := x (src s)
  have hg (s : S) : Function.Surjective (get s) := by
    intro x
    let y : B.leg s := fun t => match t with
      | ⟨.inl u, hu⟩ => ((h u).symm.trans hu).symm ▸ x
      | ⟨.inr _, _⟩ => ()
    exact ⟨y, rfl⟩
  have he (s : S) (x : B.leg s) (i : A.term) : B.factor i s x = A.factor i s (get s x) := by
    change (∏ t : Fiber f s, (pad T A).factor i t (x t)) = _
    rw [Fintype.prod_eq_single (src s)]
    · rfl
    · rintro ⟨u | u, hu⟩ hn
      · exact False.elim (hn (Subtype.ext (congrArg Sum.inl ((h u).symm.trans hu))))
      · rfl
  change B ≈ A
  refine ⟨.rows (Equiv.refl _) (fun s x => ?_), .rows (Equiv.refl _) fun s x => .inl ⟨_, he s x⟩⟩
  obtain ⟨y, rfl⟩ := hg s x
  exact .inl ⟨y, fun i => (he s y i).symm⟩

omit [DecidableEq S] in
private theorem label_rows {A B : Raw K S} [∀ s, DecidableEq (A.leg s)]
    [∀ s, DecidableEq (B.leg s)] (e : B.term ≃ A.term)
    (a : ∀ s, A.term → A.leg s) (b : ∀ s, B.term → B.leg s)
    (ha : ∀ i s x, A.factor i s x = if x = a s i then 1 else 0)
    (hb : ∀ i s x, B.factor i s x = if x = b s i then 1 else 0)
    (h : ∀ s i j, b s i = b s j ↔ a s (e i) = a s (e j)) : A.Restricts B := by
  refine Restricts.rows e fun s x => ?_
  by_cases hx : ∃ i, x = b s i
  · obtain ⟨i, rfl⟩ := hx
    exact .inl ⟨a s (e i), fun j => by simp only [ha, hb, h]⟩
  · exact .inr (fun i => by rw [hb, ite_eq_right (fun hi => hx ⟨i, hi⟩)])

theorem group_shared (f : T → S) (U : Finset T) (n : ℕ) :
    (shared K U n).group f ≈ shared K (U.image f) n := by
  classical
  let A := (shared K U n).group f
  let B := shared K (U.image f) n
  let a (s : S) (i : Fin n) (t : Fiber f s) := port U t.val i
  let b (s : S) (i : Fin n) := port (U.image f) s i
  have ha (i : Fin n) (s : S) (x : Fiber f s → Fin n) :
      A.factor i s x = if x = a s i then 1 else 0 := by
    change (∏ t, if x t = a s i t then (1 : K) else 0) = _
    by_cases e : x = a s i
    · simp [e]
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp e
      rw [ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  have hb (i : Fin n) (s : S) (x : Fin n) :
      B.factor i s x = if x = b s i then 1 else 0 := rfl
  have hl (s : S) (i j : Fin n) : b s i = b s j ↔ a s i = a s j := by
    by_cases hs : s ∈ U.image f
    · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
      simp only [b, port, ite_eq_left hs]
      refine ⟨fun h => congrArg _ h, fun h => ?_⟩
      simpa [a, port, ht] using congrFun h ⟨t, he⟩
    · have hz (t : Fiber f s) : t.val ∉ U :=
        fun h => hs (Finset.mem_image.mpr ⟨t, h, t.property⟩)
      exact iff_of_true (by simp only [b, port, ite_eq_right hs]) (by funext t; simp [a, port, hz])
  let _ : ∀ s, DecidableEq (A.leg s) := fun s => (inferInstance : DecidableEq (Fiber f s → Fin n))
  let _ : ∀ s, DecidableEq (B.leg s) := fun _ => (inferInstance : DecidableEq (Fin n))
  change A ≈ B
  exact ⟨label_rows (Equiv.refl _) a b ha hb hl,
    label_rows (Equiv.refl _) b a hb ha (fun s i j => (hl s i j).symm)⟩

end Raw

namespace Tensor

theorem group_pad [Nonempty S] (f : S ⊕ T → S) (hf : Function.Surjective f)
    (h : ∀ s, f (.inl s) = s) (A : Tensor K S) :
    group f hf (pad T A) = A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_pad f h a)

theorem group_shared (f : T → S) (hf : Function.Surjective f) (U : Finset T) (n : ℕ) :
    group f hf (shared K U n) = shared K (U.image f) n :=
  ofRaw_eq (Raw.group_shared f U n)

theorem group_wire (f : T → S) (hf : Function.Surjective f) (a b : T) (n : ℕ) :
    group f hf (wire K a b n) = wire K (f a) (f b) n := by
  simpa [wire] using group_shared (K := K) f hf {a, b} n

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S T R : Type} [Field K] [Fintype S] [Fintype T] [Fintype R]
  [DecidableEq S] [DecidableEq T] [DecidableEq R]

namespace Raw

theorem integral_group_id {O : Subring K} (A : Raw K S) :
    (Valued.equiv O).r (A.group id) A := by
  constructor
  · refine .pullback (fun s x t => cast (congrArg A.leg t.property.symm) x) fun x => ?_
    erw [coeff_group]
    rfl
  · exact .pullback (fun s x => x ⟨s, rfl⟩) (coeff_group id A)

theorem group_id (A : Raw K S) : A.group id ≈ A :=
  Valued.forget_equiv (integral_group_id (O := ⊤) A)

theorem integral_group_comp {O : Subring K} (f : T → S) (g : R → T) (A : Raw K R) :
    (Valued.equiv O).r (A.group (f ∘ g)) ((A.group g).group f) := by
  constructor
  · refine .pullback (fun s x t => x ⟨g t, t.property⟩ ⟨t, rfl⟩) fun x => ?_
    erw [coeff_group, coeff_group, coeff_group]
    rfl
  · refine .pullback (fun s x t r => x ⟨r, (congrArg f r.property).trans t.property⟩)
      fun x => ?_
    erw [coeff_group, coeff_group, coeff_group]
    rfl

theorem group_comp (f : T → S) (g : R → T) (A : Raw K R) :
    A.group (f ∘ g) ≈ (A.group g).group f :=
  Valued.forget_equiv (integral_group_comp (O := ⊤) f g A)

theorem integral_group_inl {O : Subring K} (A : Raw K S) :
    (Valued.equiv O).r (A.group (Sum.inl : S → S ⊕ T)) (A.pad T) := by
  let f : S → S ⊕ T := Sum.inl
  let F (s : S ⊕ T) (x : (A.pad T).leg s) : (A.group f).leg s :=
    fun t => cast (congrArg (pad T A).leg t.property.symm) x
  let G (s : S ⊕ T) : (A.group f).leg s → (A.pad T).leg s :=
    match s with
    | .inl a => fun x => x ⟨a, rfl⟩
    | .inr _ => fun _ => ()
  constructor
  · refine .pullback F fun x => ?_
    rw [pad_coeff, coeff_group]
    rfl
  · refine .pullback G fun x => ?_
    rw [coeff_group, pad_coeff]

theorem group_inl (A : Raw K S) : A.group (Sum.inl : S → S ⊕ T) ≈ A.pad T :=
  Valued.forget_equiv (integral_group_inl (O := ⊤) A)

end Raw

namespace Tensor

def place (f : T → S) : Tensor K T → Tensor K S :=
  Quotient.map (Raw.group f) fun _ _ h => ⟨h.1.group f, h.2.group f⟩

theorem place_ofRaw (f : T → S) (A : Raw K T) :
    place f (ofRaw A) = ofRaw (A.group f) := rfl

theorem place_eq_group (f : T → S) (hf : Function.Surjective f) (A : Tensor K T) :
    place f A = group f hf A := rfl

theorem place_mono (f : T → S) : Monotone (place (K := K) f) :=
  fun A B => Quotient.inductionOn₂ A B fun _ _ h => Raw.Restricts.group h f

theorem place_zero (f : T → S) : place f (0 : Tensor K T) = 0 := ofRaw_eq (Raw.group_zero f)
theorem place_one (f : T → S) : place f (1 : Tensor K T) = 1 := ofRaw_eq (Raw.group_one f)

theorem place_mul (f : T → S) (A B : Tensor K T) :
    place f (A * B) = place f A * place f B :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.group_mul f a b)

theorem place_id (A : Tensor K S) : place id A = A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_id a)

theorem place_comp (f : T → S) (g : R → T) (A : Tensor K R) :
    place (f ∘ g) A = place f (place g A) :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_comp f g a)

theorem place_inl [Nonempty S] (A : Tensor K S) :
    place (Sum.inl : S → S ⊕ T) A = pad T A :=
  Quotient.inductionOn A fun a => ofRaw_eq (Raw.group_inl a)

theorem place_add_le [Nonempty T] (f : T → S) (A B : Tensor K T) :
    place f (A + B) ≤ place f A + place f B := by
  let g : T ⊕ S → S := Sum.elim f id
  have hg : Function.Surjective g := fun s => ⟨.inr s, rfl⟩
  have he (X : Tensor K T) : place f X = group g hg (pad S X) := by
    rw [← place_eq_group, ← place_inl, ← place_comp]
    rfl
  rw [he, he, he, ← (group g hg).map_add]
  exact group_mono g hg ((padding S).pad_add_le A B)

theorem place_shared (f : T → S) (U : Finset T) (n : ℕ) :
    place f (shared K U n) = shared K (U.image f) n :=
  ofRaw_eq (Raw.group_shared f U n)

theorem place_wire (f : T → S) (a b : T) (n : ℕ) :
    place f (wire K a b n) = wire K (f a) (f b) n := by
  simpa [wire] using place_shared (K := K) f {a, b} n

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral
open Classical

def Packet (K : Type) [Field K] {S E I : Type} {J : I → Type}
    [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    (D : E → S × S) (W : (i : I) → J i → S × S) : Prop :=
  ∃ f : (i : I) → S → (E → Bool) → (E → Bool) → (J i → Bool) → K,
    (∀ i v x y u x' y' u',
      (∀ e, (D e).1 = v → x e = x' e) →
      (∀ e, (D e).2 = v → y e = y' e) →
      (∀ e, (W i e).1 = v ∨ (W i e).2 = v → u e = u' e) →
      f i v x y u = f i v x' y' u') ∧
    ∀ x y, (if x = y then (1 : K) else 0) = ∑ i, ∑ u, ∏ v, f i v x y u

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open Classical

variable {S E I : Type} {J : I → Type} [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]

structure Rule (K : Type) [Field K] (D : E → S × S) (W : (i : I) → J i → S × S) where
  entry : (i : I) → S → (E → Bool) → (E → Bool) → (J i → Bool) → K
  local' : ∀ i v x y u x' y' u',
    (∀ e, (D e).1 = v → x e = x' e) →
    (∀ e, (D e).2 = v → y e = y' e) →
    (∀ e, (W i e).1 = v ∨ (W i e).2 = v → u e = u' e) →
    entry i v x y u = entry i v x' y' u'
  eval : ∀ x y, (if x = y then (1 : K) else 0) = ∑ i, ∑ u, ∏ v, entry i v x y u

variable {K : Type} [Field K] {D : E → S × S} {W : (i : I) → J i → S × S}

def rule (p : Packet K D W) : Rule K D W := ⟨p.choose, p.choose_spec.1, p.choose_spec.2⟩

theorem Rule.packet (p : Rule K D W) : Packet K D W := ⟨p.entry, p.local', p.eval⟩

def Rule.congr {W' : (i : I) → J i → S × S} {D' : E → S × S}
    (p : Rule K D W) (hd : D = D') (hw : W = W') : Rule K D' W' :=
  ⟨p.entry, by rw [← hd, ← hw]; exact p.local', p.eval⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K S U V : Type} [Field K] [Fintype S] [Fintype U] [Fintype V]

namespace Raw

def extra (V : Type) (A : Raw K (S ⊕ U)) : Raw K ((S ⊕ V) ⊕ U) where
  leg := Sum.elim (Sum.elim (fun s => A.leg (.inl s)) (fun _ => Unit)) (fun u => A.leg (.inr u))
  fleg := Sum.rec (Sum.rec (fun s => A.fleg (.inl s)) (fun _ => inferInstanceAs (Fintype Unit)))
    (fun u => A.fleg (.inr u))
  term := A.term
  factor i := Sum.rec (Sum.rec (fun s => A.factor i (.inl s)) (fun _ _ => 1))
    (fun u => A.factor i (.inr u))

private theorem coeff_extra (A : Raw K (S ⊕ U)) (x : ∀ s, (extra V A).leg s) :
    (extra V A).coeff x =
      A.coeff (Sum.rec (fun s => x (.inl (.inl s))) (fun u => x (.inr u))) := by
  simp only [coeff, Fintype.prod_sum_type]
  change (∑ i : A.term, ((∏ s, A.factor i (.inl s) (x (.inl (.inl s)))) * ∏ _ : V, (1 : K)) *
    ∏ u, A.factor i (.inr u) (x (.inr u))) = _
  simp only [Finset.prod_const_one, mul_one]

theorem group_extra {O : Subring K} [DecidableEq S] [DecidableEq U] [DecidableEq V] (A : Raw K (S ⊕ U)) :
    (Valued.equiv O).r (A.group (Sum.map (Sum.inl : S → S ⊕ V) id)) (extra V A) := by
  let f : S ⊕ U → (S ⊕ V) ⊕ U := Sum.map Sum.inl id
  let E := extra V A
  let F (s : (S ⊕ V) ⊕ U) (x : E.leg s) : (A.group f).leg s :=
    fun t => match t with
      | ⟨.inl _, h⟩ => cast (congrArg E.leg h.symm) x
      | ⟨.inr _, h⟩ => cast (congrArg E.leg h.symm) x
  let G (s : (S ⊕ V) ⊕ U) : (A.group f).leg s → E.leg s :=
    match s with
    | .inl (.inl a) => fun x => x ⟨.inl a, rfl⟩
    | .inl (.inr _) => fun _ => ()
    | .inr u => fun x => x ⟨.inr u, rfl⟩
  constructor
  · refine .pullback F fun x => ?_
    erw [coeff_extra, coeff_group]
    exact congrArg A.coeff (funext fun t => by cases t <;> rfl)
  · refine .pullback G fun x => ?_
    erw [coeff_group, coeff_extra]
    exact congrArg A.coeff (funext fun t => by cases t <;> rfl)

variable [Nonempty S]

private theorem coeff_close (A : Raw K (S ⊕ U)) (v : A.Covectors) (x : ∀ s, (A.close v).leg s) :
    (A.close v).coeff x = ∑ i : A.term, (∏ s, A.factor i (.inl s) (x s)) * A.scalar v i := by
  classical
  change (∑ i : A.term, ∏ s, A.factor i (.inl s) (x s) * weight (A.scalar v i) s) = _
  simp only [Finset.prod_mul_distrib]
  simp [weight]

theorem close_extra {O : Subring K} (A : Raw K (S ⊕ U)) (v : (extra V A).Covectors) :
    (Valued.equiv O).r ((extra V A).close v) (pad V (A.close v)) := by
  refine Valued.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [coeff_close, pad_coeff, coeff_close]
  simp only [Fintype.prod_sum_type]
  change (∑ i : A.term, ((∏ s, A.factor i (.inl s) (x (.inl s))) * ∏ _ : V, (1 : K)) *
    A.scalar v i) = _
  simp only [Finset.prod_const_one, mul_one]
  rfl

end Raw

namespace Tensor

theorem close_extra [Nonempty S] [DecidableEq S] [DecidableEq V] [DecidableEq U]
    {A : Tensor K (S ⊕ U)} {B : Tensor K (S ⊕ V)}
    (h : pad U B ≤ place (Sum.map Sum.inl id) A) :
    ∃ C : Tensor K S, B ≤ pad V C ∧ pad U C ≤ A := by
  revert h
  refine Quotient.inductionOn A fun a h => ?_
  change pad U B ≤ ofRaw (a.group _) at h
  rw [ofRaw_eq (Valued.forget_equiv (Raw.group_extra (O := ⊤) a)), pad_le_ofRaw_iff] at h
  obtain ⟨v, hv⟩ := h
  rw [ofRaw_eq (Valued.forget_equiv (Raw.close_extra (O := ⊤) a v))] at hv
  exact ⟨ofRaw (a.close v), hv, pad_close_le U a v⟩

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

theorem sum_arity : ∑ v, G.arity v = wd a + wd b + 2 * Fintype.card G.E := by
  have hi := Fintype.card_congr G.src
  have ho := Fintype.card_congr G.dst
  simp only [Fintype.card_sigma, Fintype.card_sum, card_slots] at hi ho
  simp only [arity, Finset.sum_add_distrib]
  omega

theorem cost_eq : G.cost = Fintype.card G.V + wd a + wd b + 2 * Fintype.card G.E := by
  simp [cost, Finset.sum_add_distrib, G.sum_arity, add_assoc]

theorem cost_trivalent (h : G.Trivalent) : G.cost ≤ 4 * Fintype.card G.V := by
  calc
    _ ≤ ∑ _ : G.V, 4 := Finset.sum_le_sum (fun v _ => Nat.add_le_add_left (h v) 1)
    _ = _ := by simp [mul_comm]

theorem volume_trivalent (h : G.Trivalent) :
    Fintype.card G.V + Fintype.card G.E + wd a + wd b ≤
      3 * (Fintype.card G.V + wd a + wd b) := by
  have := G.cost_trivalent h
  rw [cost_eq] at this
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev Joint := slots a ⊕ slots b ⊕ G.E
abbrev End := (slots a ⊕ G.E) ⊕ slots b ⊕ G.E

def junction : G.End → G.Joint
  | .inl (.inl i) => .inl i
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr e) => .inr (.inr e)

def station : G.End → G.V :=
  Sum.elim (fun i => (G.src.symm i).1) (fun j => (G.dst.symm j).1)

private def srcNorm : (slots a ⊕ G.E) ⊕ G.Joint ≃ slots a ⊕ G.End where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro (i | i | j) <;> rfl
  right_inv := by rintro (i | i | j) <;> rfl

private def dstNorm : (slots b ⊕ G.E) ⊕ G.Joint ≃ slots b ⊕ G.End where
  toFun
    | .inl j => .inr (.inr j)
    | .inr (.inl i) => .inr (.inl (.inl i))
    | .inr (.inr (.inl j)) => .inl j
    | .inr (.inr (.inr e)) => .inr (.inl (.inr e))
  invFun
    | .inl j => .inr (.inr (.inl j))
    | .inr (.inl (.inl i)) => .inr (.inl i)
    | .inr (.inl (.inr e)) => .inr (.inr (.inr e))
    | .inr (.inr j) => .inl j
  left_inv := by rintro (j | i | j | e) <;> rfl
  right_inv := by rintro (j | (i | e) | j) <;> rfl

abbrev normalized [Field F] : Diagram F a b where
  V := G.V ⊕ G.Joint
  E := G.End
  table := Sum.elim G.table (fun _ => ⟨.bit, .bit, fun i j => if i = j then 1 else 0⟩)
  src := (Equiv.sumSigmaDistrib _).trans
    ((G.src.sumCongr (Equiv.sigmaUnique G.Joint (fun _ => Unit))).trans G.srcNorm)
  dst := (Equiv.sumSigmaDistrib _).trans
    ((G.dst.sumCongr (Equiv.sigmaUnique G.Joint (fun _ => Unit))).trans G.dstNorm)

theorem card_end : Fintype.card G.End = wd a + wd b + 2 * Fintype.card G.E := by
  simp only [End, Fintype.card_sum, card_slots]
  omega

theorem card_joint : Fintype.card G.Joint = wd a + wd b + Fintype.card G.E := by
  simp only [Joint, Fintype.card_sum, card_slots, add_assoc]

variable [Field F]

theorem cost_normalized : G.normalized.cost ≤ 4 * G.cost := by
  rw [cost_eq, cost_eq, Fintype.card_sum, card_joint, card_end]
  omega

theorem admits_normalized {u : ℕ} {L : Set (Table F)} (hu : 2 ≤ u) (h : G.Admits u L) :
    G.normalized.Admits u L := by
  rintro (v|v)
  · exact h v
  · exact ⟨hu, Or.inl (by change 2 ≤ 3; decide)⟩

theorem trivalent_normalized (h : G.Trivalent) : G.normalized.Trivalent := by
  rintro (v|v)
  · exact h v
  · change 2 ≤ 3
    decide

theorem bipartite (e : G.End) :
    G.normalized.source e = Sum.inl (G.station e) ∧
      G.normalized.target e = Sum.inr (G.junction e) ∨
    G.normalized.target e = Sum.inl (G.station e) ∧
      G.normalized.source e = Sum.inr (G.junction e) := by
  rcases e with (i | e) | (j | e)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem normalized_loopless (e : G.End) : G.normalized.source e ≠ G.normalized.target e := by
  rcases G.bipartite e with ⟨h, g⟩ | ⟨g, h⟩ <;> rw [h, g] <;> simp

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev Port (v : G.V) := slots (G.table v).1 ⊕ slots (G.table v).2.1

def portEquiv : (Σ v, G.Port v) ≃ G.End :=
  (Equiv.sigmaSumDistrib _ _).trans (G.src.sumCongr G.dst)

theorem station_port (p : Σ v, G.Port v) : G.station (G.portEquiv p) = p.1 := by
  rcases p with ⟨v, i|j⟩
  · exact congrArg Sigma.fst (G.src.symm_apply_apply ⟨v, i⟩)
  · exact congrArg Sigma.fst (G.dst.symm_apply_apply ⟨v, j⟩)

private def atStation (v : G.V) : G.Port v ≃ {p : Σ x, G.Port x // p.1 = v} where
  toFun i := ⟨⟨v, i⟩, rfl⟩
  invFun p := p.2 ▸ p.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨x, i⟩, rfl⟩; rfl

def incident (v : G.V) : G.Port v ≃ {e : G.End // G.station e = v} :=
  (G.atStation v).trans (G.portEquiv.subtypeEquiv (fun p => by rw [station_port]))

theorem degree [DecidableEq G.V] (v : G.V) :
    Fintype.card {e : G.End // G.station e = v} = G.arity v := by
  rw [← Fintype.card_congr (G.incident v)]
  simp only [Port, Fintype.card_sum, card_slots, arity]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical

variable {V E I F : Type} [Fintype V] [Fintype E] {a b : Wire}

private abbrev bundle [Fintype I] (f : I → V) (v : V) :=
  word (Fintype.card {i // f i = v})

private def port [Fintype I] (f : I → V) (v : V) :
    slots (bundle f v) ≃ {i // f i = v} :=
  Fintype.equivOfCardEq (by rw [card_slots, wd_word])

private def connect [Fintype I] (f : I → V) : (Σ v, slots (bundle f v)) ≃ I :=
  (Equiv.sigmaCongrRight (port f)).trans (Equiv.sigmaFiberEquiv f)

private def fill [Fintype I] (f : I → V) (v : V) (x : Val (bundle f v)) (i : I) :=
  if h : f i = v then bits (bundle f v) x ((port f v).symm ⟨i, h⟩) else false

omit [Fintype V] in
private theorem fill_read [Fintype I] (f : I → V) (v : V) (x : I → Bool)
    (i : I) (hi : f i = v) :
    fill f v ((bits (bundle f v)).symm (fun j => x (connect f ⟨v, j⟩))) i = x i := by
  rw [fill, dite_eq_left hi, Equiv.apply_symm_apply]
  change x ((port f v) ((port f v).symm ⟨i, hi⟩)).val = _
  rw [Equiv.apply_symm_apply]

variable (src : slots a ⊕ E → V) (dst : slots b ⊕ E → V)
variable (k : V → (slots a ⊕ E → Bool) → (slots b ⊕ E → Bool) → F)

def Local : Prop :=
  ∀ v x y x' y', (∀ i, src i = v → x i = x' i) → (∀ i, dst i = v → y i = y' i) →
    k v x y = k v x' y'

abbrev ofLocal : Diagram F a b where
  V := V
  E := E
  table v := ⟨bundle src v, bundle dst v, fun x y => k v (fill src v x) (fill dst v y)⟩
  src := connect src
  dst := connect dst

theorem arity_ofLocal (v : V) :
    (ofLocal src dst k).arity v =
      Fintype.card {i // src i = v} + Fintype.card {i // dst i = v} := by
  simp only [arity, wd_word]

theorem source_ofLocal (e : E) : (ofLocal src dst k).source e = src (.inr e) := rfl

theorem target_ofLocal (e : E) : (ofLocal src dst k).target e = dst (.inr e) := rfl

theorem vertex_ofLocal (hk : Local src dst k)
    (x : Val a) (y : Val b) (z : E → Bool) (v : V) :
    (ofLocal src dst k).vertex x y z v =
      k v (Sum.elim (bits a x) z) (Sum.elim (bits b y) z) :=
  hk _ _ _ _ _ (fill_read src _ _) (fill_read dst _ _)

variable (G : Diagram F a b)

def weight (v : G.V) (x : slots a ⊕ G.E → Bool) (y : slots b ⊕ G.E → Bool) : F :=
  (G.table v).2.2
    ((bits (G.table v).1).symm (fun i => x (G.src ⟨v, i⟩)))
    ((bits (G.table v).2.1).symm (fun j => y (G.dst ⟨v, j⟩)))

theorem local_weight :
    Local (fun i => (G.src.symm i).1) (fun j => (G.dst.symm j).1) G.weight := by
  intro v x y x' y' hx hy
  unfold weight
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg
  · funext i; exact hx _ (by simp)
  · funext i; exact hy _ (by simp)

theorem weight_ofLocal (hk : Local src dst k) (v : V) (x : slots a ⊕ E → Bool)
    (y : slots b ⊕ E → Bool) : (ofLocal src dst k).weight v x y = k v x y :=
  hk _ _ _ _ _ (fill_read src _ _) (fill_read dst _ _)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) (V E : Type)

structure Clustering where
  owner : G.V → V
  hidden : V → Type
  [finite : ∀ v, Fintype (hidden v)]
  edges : E ⊕ (Σ v, hidden v) ≃ G.E
  src_hidden : ∀ v e, owner (G.source (edges (.inr ⟨v, e⟩))) = v
  dst_hidden : ∀ v e, owner (G.target (edges (.inr ⟨v, e⟩))) = v

instance proofInstance003_1 : ProjectionType (@Clustering.finite) := @Clustering.finite

namespace Clustering

variable {G V E} (C : Clustering G V E)

def src (i : slots a ⊕ E) : V :=
  C.owner (G.src.symm (i.map id (fun e => C.edges (.inl e)))).1

def dst (i : slots b ⊕ E) : V :=
  C.owner (G.dst.symm (i.map id (fun e => C.edges (.inl e)))).1

abbrev Inside := ∀ v, C.hidden v → Bool

private def assignments : (E → Bool) × C.Inside ≃ (G.E → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun v (_ : C.hidden v) => Bool)).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (C.edges.arrowCongr (Equiv.refl _)))

def lift {X : Type} (x : X ⊕ E → Bool) (w : C.Inside) : X ⊕ G.E → Bool :=
  Sum.elim (x ∘ Sum.inl) (C.assignments (x ∘ Sum.inr, w))

private theorem lift_local {X : Type} (o : X ⊕ G.E → V)
    (ho : ∀ v e, o (.inr (C.edges (.inr ⟨v, e⟩))) = v)
    {v : V} {x x' : X ⊕ E → Bool} {w w' : C.Inside}
    (hx : ∀ i, o (i.map id (fun e => C.edges (.inl e))) = v → x i = x' i)
    (hw : w v = w' v) (i : X ⊕ G.E) (hi : o i = v) : C.lift x w i = C.lift x' w' i := by
  rcases i with i|e
  · exact hx (.inl i) hi
  obtain ⟨j, rfl⟩ := C.edges.surjective e
  change Sum.elim (x ∘ Sum.inr) _ (C.edges.symm (C.edges j)) =
    Sum.elim (x' ∘ Sum.inr) _ (C.edges.symm (C.edges j))
  rw [Equiv.symm_apply_apply]
  rcases j with j|⟨u, t⟩
  · exact hx (.inr j) hi
  · rw [ho] at hi
    subst u
    exact congrFun hw t

variable [Field F]

private def term (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool)
    (w : C.Inside) : F :=
  ∏ t : {t // C.owner t = v}, G.weight t (C.lift x w) (C.lift y w)

private theorem term_local {v : V} {x x' y y'} {w w' : C.Inside}
    (hx : ∀ i, C.src i = v → x i = x' i) (hy : ∀ i, C.dst i = v → y i = y' i)
    (hw : w v = w' v) : C.term v x y w = C.term v x' y' w' := by
  apply Finset.prod_congr rfl
  intro t _
  apply G.local_weight
  · intro i hi
    exact C.lift_local (fun i => C.owner (G.src.symm i).1) C.src_hidden hx hw i
      ((congrArg C.owner hi).trans t.property)
  · intro i hi
    exact C.lift_local (fun i => C.owner (G.dst.symm i).1) C.dst_hidden hy hw i
      ((congrArg C.owner hi).trans t.property)

private def total (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool) : F :=
  ∑ w : C.hidden v → Bool, C.term v x y (Function.update (fun _ _ => false) v w)

private theorem total_local : Local C.src C.dst C.total := by
  intro v x y x' y' hx hy
  exact Finset.sum_congr rfl fun _ _ => C.term_local hx hy rfl

variable [Fintype V] [Fintype E]

abbrev collapse : Diagram F a b := ofLocal C.src C.dst C.total

theorem weight_collapse (v : V) (x : slots a ⊕ E → Bool) (y : slots b ⊕ E → Bool) :
    C.collapse.weight v x y =
      ∑ z : C.hidden v → Bool, ∏ t : {t // C.owner t = v},
        G.weight t (C.lift x (Function.update (fun _ _ => false) v z))
          (C.lift y (Function.update (fun _ _ => false) v z)) :=
  weight_ofLocal _ _ _ C.total_local _ _ _

theorem eval_collapse : C.collapse.eval = G.eval := by
  funext x y
  have prod_eq (z : E → Bool) :
      (∏ v, C.collapse.vertex x y z v) =
        ∑ w : C.Inside, ∏ v, G.vertex x y (C.assignments (z, w)) v := by
    simp only [collapse, vertex_ofLocal _ _ _ C.total_local, total, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Fintype.prod_fiberwise C.owner]
    apply Finset.prod_congr rfl
    intro v _
    change C.term v _ _ _ = C.term v (Sum.elim (bits a x) z) (Sum.elim (bits b y) z) w
    exact C.term_local (fun _ _ => rfl) (fun _ _ => rfl) (Function.update_self _ _ _)
  unfold eval
  simp_rw [prod_eq]
  rw [← Equiv.sum_comp C.assignments, Fintype.sum_prod_type]

end Clustering

variable {V} (o : G.V → V)

abbrev Between := {e : G.E // o (G.source e) ≠ o (G.target e)}

def partition : Clustering G V (G.Between o) where
  owner := o
  hidden v := {e : {e : G.E // o (G.source e) = o (G.target e)} // o (G.source e) = v}
  edges :=
    ((Equiv.refl _).sumCongr (Equiv.sigmaFiberEquiv _)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun e => o (G.source e) = o (G.target e))))
  src_hidden _ e := e.property
  dst_hidden _ e := e.val.property.symm.trans e.property

variable [Field F] [Fintype V]

abbrev coarsen := (G.partition o).collapse

theorem eval_coarsen : (G.coarsen o).eval = G.eval := (G.partition o).eval_collapse

theorem source_coarsen (e : G.Between o) : (G.coarsen o).source e = o (G.source e) := rfl

theorem target_coarsen (e : G.Between o) : (G.coarsen o).target e = o (G.target e) := rfl

theorem cost_coarsen : (G.coarsen o).cost =
    Fintype.card V + wd a + wd b + 2 * Fintype.card (G.Between o) :=
  (G.coarsen o).cost_eq

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
variable {S I : Type} {J : I → Type} [Fintype S] [Fintype I] [∀ i, Fintype (J i)]
variable {D : G.E → S × S} {W : (i : I) → J i → S × S}

namespace Expansion

abbrev Edge (T : Type) := G.E ⊕ G.E ⊕ T

def src {T : Type} (D : G.E → S × S) (w : T → S × S) : slots a ⊕ Edge G T → G.V ⊕ S
  | .inl i => .inl (G.src.symm (.inl i)).1
  | .inr (.inl e) => .inl (G.source e)
  | .inr (.inr (.inl e)) => .inr (D e).2
  | .inr (.inr (.inr j)) => .inr (w j).1

def dst {T : Type} (D : G.E → S × S) (w : T → S × S) : slots b ⊕ Edge G T → G.V ⊕ S
  | .inl i => .inl (G.dst.symm (.inl i)).1
  | .inr (.inl e) => .inr (D e).1
  | .inr (.inr (.inl e)) => .inl (G.target e)
  | .inr (.inr (.inr j)) => .inr (w j).2

def entry (P : Spectral.Packet.Rule F D W) (i : I) (v : G.V ⊕ S)
    (x : slots a ⊕ Edge G (J i) → Bool) (y : slots b ⊕ Edge G (J i) → Bool) : F :=
  match v with
  | .inl t => G.weight t (Sum.elim (x ∘ Sum.inl) (fun e => x (.inr (.inl e))))
      (Sum.elim (y ∘ Sum.inl) (fun e => y (.inr (.inr (.inl e)))))
  | .inr s => P.entry i s (fun e => y (.inr (.inl e))) (fun e => x (.inr (.inr (.inl e))))
      (fun j => if (W i j).1 = s then x (.inr (.inr (.inr j))) else y (.inr (.inr (.inr j))))

theorem entry_local (P : Spectral.Packet.Rule F D W) (i : I) :
    Local (src G D (W i)) (dst G D (W i)) (entry G P i) := by
  rintro (v|s) x y x' y' hx hy
  · apply G.local_weight
    · rintro (t|e) he
      · exact hx (.inl t) (congrArg Sum.inl he)
      · exact hx (.inr (.inl e)) (congrArg Sum.inl he)
    · rintro (t|e) he
      · exact hy (.inl t) (congrArg Sum.inl he)
      · exact hy (.inr (.inr (.inl e))) (congrArg Sum.inl he)
  · apply P.local'
    · exact fun e he => hy (.inr (.inl e)) (congrArg Sum.inr he)
    · exact fun e he => hx (.inr (.inr (.inl e))) (congrArg Sum.inr he)
    · intro j hj
      by_cases h : (W i j).1 = s
      · simpa only [ite_eq_left h] using hx (.inr (.inr (.inr j))) (congrArg Sum.inr h)
      · simpa only [ite_eq_right h] using hy (.inr (.inr (.inr j))) (congrArg Sum.inr (hj.resolve_left h))

end Expansion

abbrev expanded (P : Spectral.Packet.Rule F D W) (i : I) :=
  ofLocal (Expansion.src G D (W i)) (Expansion.dst G D (W i)) (Expansion.entry G P i)

theorem weight_expanded (P : Spectral.Packet.Rule F D W) (i : I) (v : G.V ⊕ S)
    (x : slots a ⊕ Expansion.Edge G (J i) → Bool)
    (y : slots b ⊕ Expansion.Edge G (J i) → Bool) :
    (G.expanded P i).weight v x y = Expansion.entry G P i v x y :=
  weight_ofLocal _ _ _ (Expansion.entry_local G P i) v x y

private theorem eval_split {U V T : Type} [Fintype U] [Fintype V] [Fintype T]
    (g : G.E ≃ U ⊕ V ⊕ T) (x : Val a) (y : Val b) :
    G.eval x y = ∑ l : U → Bool, ∑ r : V → Bool, ∑ z : T → Bool,
      ∏ v, G.vertex x y (Sum.elim l (Sum.elim r z) ∘ g) v := by
  let e : (G.E → Bool) ≃ (U → Bool) × (V → Bool) × (T → Bool) :=
    ((g.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))
  unfold eval
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  rfl

theorem eval_expanded (P : Spectral.Packet.Rule F D W) (x : Val a) (y : Val b) :
    ∑ i, (G.expanded P i).eval x y = G.eval x y := by
  let H (l r : G.E → Bool) := ∏ v, G.weight v (Sum.elim (bits a x) l) (Sum.elim (bits b y) r)
  have each (i : I) : (G.expanded P i).eval x y =
      ∑ l, ∑ r, H l r * ∑ z, ∏ s, P.entry i s l r z := by
    rw [eval_split (G.expanded P i) (U := G.E) (V := G.E) (T := J i) (Equiv.refl _)]
    simp_rw [expanded, vertex_ofLocal _ _ _ (Expansion.entry_local G P i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Expansion.entry, Function.comp_apply, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, ite_self]
    rfl
  simp_rw [each]
  rw [Finset.sum_comm]
  unfold eval
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← P.eval]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
variable {S I : Type} {J : I → Type} [Fintype S] [Fintype I] [∀ i, Fintype (J i)]
variable {D : G.E → S × S} {W : (i : I) → J i → S × S} (P : Spectral.Packet.Rule F D W)
variable {V : Type} [Fintype V] (o : I → G.V → V) (q : I → S → V)

abbrev replaced (i : I) := (G.expanded P i).coarsen (Sum.elim (o i) (q i))

theorem eval_replaced (x : Val a) (y : Val b) :
    ∑ i, (G.replaced P o q i).eval x y = G.eval x y := by
  simp only [replaced, eval_coarsen, eval_expanded]

def Aligned (D : G.E → S × S) : Prop :=
  ∀ i e, o i (G.source e) = q i (D e).1 ∧ o i (G.target e) = q i (D e).2

abbrev Cut (i : I) := {e : J i // q i (W i e).1 ≠ q i (W i e).2}

def cutEdges (h : G.Aligned o q D) (i : I) :
    Cut (W := W) q i ≃ (G.replaced P o q i).E := by
  let f : Cut (W := W) q i → (G.replaced P o q i).E :=
    fun e => ⟨.inr (.inr e.val), e.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e t he
    exact Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val he)))
  · rintro ⟨e | e | j, he⟩
    · exact (he (h i e).1).elim
    · exact (he (h i e).2.symm).elim
    · exact ⟨⟨j, he⟩, rfl⟩

theorem source_cut (h : G.Aligned o q D) (i : I) (e : Cut (W := W) q i) :
    (G.replaced P o q i).source (G.cutEdges P o q h i e) = q i (W i e).1 := rfl

theorem target_cut (h : G.Aligned o q D) (i : I) (e : Cut (W := W) q i) :
    (G.replaced P o q i).target (G.cutEdges P o q h i e) = q i (W i e).2 := rfl

theorem cost_replaced (h : G.Aligned o q D) (i : I) :
    (G.replaced P o q i).cost =
      Fintype.card V + wd a + wd b + 2 * Fintype.card (Cut (W := W) q i) := by
  rw [cost_eq, Fintype.card_congr (G.cutEdges P o q h i)]

theorem source_exterior (i : I) (t : slots a) :
    ((G.replaced P o q i).src.symm (.inl t)).1 = o i (G.src.symm (.inl t)).1 := rfl

theorem target_exterior (i : I) (t : slots b) :
    ((G.replaced P o q i).dst.symm (.inl t)).1 = o i (G.dst.symm (.inl t)).1 := rfl

omit [Fintype V] in
private theorem ends_le {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ⊕ Y → V) (f : X → V) (g : Z → V) (m : Y ↪ Z)
    (he : ∀ x, u (.inl x) = f x) (hi : ∀ y, u (.inr y) = g (m y)) (v : V) :
    Fintype.card {t // u t = v} ≤ Fintype.card {t // f t = v} + Fintype.card {t // g t = v} := by
  let p : {t // u t = v} → {t // f t = v} ⊕ {t // g t = v}
    | ⟨.inl x, h⟩ => .inl ⟨x, (he x).symm.trans h⟩
    | ⟨.inr y, h⟩ => .inr ⟨m y, (hi y).symm.trans h⟩
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective p
  rintro ⟨x|y, h⟩ ⟨x'|y', h'⟩ eq
  · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj eq)))
  · cases eq
  · cases eq
  · exact Subtype.ext (congrArg Sum.inr (m.injective (congrArg Subtype.val (Sum.inr.inj eq))))

theorem arity_replaced (h : G.Aligned o q D) (i : I) (v : V) :
    (G.replaced P o q i).arity v ≤
      (Fintype.card {t : slots a // o i (G.src.symm (.inl t)).1 = v} +
       Fintype.card {t : slots b // o i (G.dst.symm (.inl t)).1 = v}) +
      (Fintype.card {e : J i // q i (W i e).1 = v} +
       Fintype.card {e : J i // q i (W i e).2 = v}) := by
  let c := (G.expanded P i).partition (Sum.elim (o i) (q i))
  let inj := (G.cutEdges P o q h i).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun j : J i => q i (W i j).1 ≠ q i (W i j).2))
  have h₁ := ends_le c.src (fun t => o i (G.src.symm (.inl t)).1) (fun e => q i (W i e).1) inj
    (fun _ => rfl) (fun e => by
      obtain ⟨t, rfl⟩ := (G.cutEdges P o q h i).surjective e
      simp only [inj, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply]
      rfl) v
  have h₂ := ends_le c.dst (fun t => o i (G.dst.symm (.inl t)).1) (fun e => q i (W i e).2) inj
    (fun _ => rfl) (fun e => by
      obtain ⟨t, rfl⟩ := (G.cutEdges P o q h i).surjective e
      simp only [inj, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply]
      rfl) v
  change (ofLocal c.src c.dst _).arity v ≤ _
  rw [arity_ofLocal]
  exact (Nat.add_le_add h₁ h₂).trans_eq (add_add_add_comm _ _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

def Protocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ l v M L : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ τ * h ∧ Y * (h : ℝ) ^ A ≤ v ∧
        (L : ℝ) * (2 : ℝ) ^ l * v ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (M : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧
        ∀ s, Tag F l v s → ∃ m ≤ M + L * s, Tag F h (h ^ A) m

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

variable {F : Type} [Field F] {i j k : ℕ}

def tripleLeg {α : Fin 3 → Sort*} (a : α 0) (b : α 1) (c : α 2) : ∀ t, α t :=
  Fin.cases a (Fin.cases b (Fin.cases c fun t => Fin.elim0 t))

abbrev legs (i j k : ℕ) : Fin 3 → Type := ![Pos i j, Pos i k, Pos k j]

instance legFintype (i j k : ℕ) : ∀ s, Fintype (legs i j k s) :=
  tripleLeg (inferInstanceAs (Fintype (Pos i j))) (inferInstanceAs (Fintype (Pos i k)))
    (inferInstanceAs (Fintype (Pos k j)))

def ungroup (x : ∀ s, legs i j k s) : Coordinates i j k := (x 1, x 2, x 0)

def wtensor (T : Coordinates i j k → F) : Tensor F (Fin 3) :=
  Tensor.ofRaw (Raw.ofTable (legs i j k) (T ∘ ungroup))

def weightedTensor (w : Fin i → Fin j → Fin k → F) := wtensor (coefficients w)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
