import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book027
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral

structure Binary (K S : Type) where
  port : S → Type
  [finitePort : ∀ s, Fintype (port s)]
  value : (∀ s, port s → Bool) → K

instance proofInstance031_1 : ProjectionType (@Binary.finitePort) := @Binary.finitePort

namespace Binary

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]
open Classical

abbrev Assign (D : Binary K S) := ∀ s, D.port s → Bool

def raw (D : Binary K S) : Raw K S := Raw.ofTable _ D.value

def tensor (D : Binary K S) : Tensor K S := Tensor.ofRaw D.raw

def batch (n : ℕ) (D : Binary K S) : Binary K S where
  port s := Fin n × D.port s
  value x := ∏ i, D.value (fun s j => x s (i, j))

def product {I : Type} [Fintype I] (D : I → Binary K S) : Binary K S where
  port s := Σ i, (D i).port s
  value x := ∏ i, (D i).value (fun s j => x s ⟨i, j⟩)

abbrev Action (D V : Binary K S) := ∀ s, (D.port s → Bool) → (V.port s → Bool) → K

def act (D V : Binary K S) (k : Action D V) (x : D.Assign) : K :=
  ∑ y : V.Assign, (∏ s, k s (x s) (y s)) * V.value y

theorem applyLocal (D V : Binary K S) (k : Action D V) (x : D.Assign) :
    Raw.applyLocal (B := D.raw) V.raw k x = act D V k x := by
  refine (Raw.expand V.raw (fun s => k s (x s))).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg _ (Raw.coeff_ofTable _ V.value y)

theorem sum_action {I : Type} [Fintype I] (D : Binary K S) (V : I → Binary K S) :
    D.tensor ≤ ∑ i, (V i).tensor ↔
      ∃ k : ∀ i, Action D (V i), ∀ x, D.value x = ∑ i, act D (V i) (k i) x := by
  unfold tensor
  rw [Raw.restriction_sum_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x => (Raw.coeff_ofTable _ D.value x).symm.trans ((hk x).trans ?_)⟩
    exact Finset.sum_congr rfl fun i _ => applyLocal D (V i) (k i) x
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x => (Raw.coeff_ofTable _ D.value x).trans ((hk x).trans ?_)⟩
    exact Finset.sum_congr rfl fun i _ => (applyLocal D (V i) (k i) x).symm

theorem single_action (D V : Binary K S) :
    D.tensor ≤ V.tensor ↔ ∃ k : Action D V, ∀ x, D.value x = act D V k x := by
  have h := sum_action D (fun _ : Unit => V)
  simp only [Fintype.sum_unique] at h
  exact h.trans ⟨fun ⟨k, hk⟩ => ⟨k (), hk⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, hk⟩⟩

end Binary
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Install Classical

variable {K S A : Type} [Field K] [Fintype S] [Nonempty S] [Fintype A]
  (D V : Binary K S)

def rows (n : ℕ) : (batch n D).Assign ≃ (Fin n → D.Assign) where
  toFun x i s j := x s (i, j)
  invFun x s p := x p.1 s p.2
  left_inv _ := rfl
  right_inv _ := rfl

def diagonalAction (k : Action D V) (n : ℕ) : Action (batch n D) (batch n V) :=
  fun s x y => ∏ i, k s (fun j => x (i, j)) (fun j => y (i, j))

omit [Nonempty S] in
theorem diagonal_act (k : Action D V) (n : ℕ) (x : (batch n D).Assign) :
    act _ _ (diagonalAction D V k n) x = ∏ i, act D V k (rows D n x i) := by
  unfold act
  rw [Fintype.prod_sum, ← (rows V n).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·) _ rfl
  unfold diagonalAction
  exact Finset.prod_comm

def Cheap (k : Action D V) (c : ℕ) : Prop :=
  ∀ s, Weight K (fun x : D.port s ⊕ V.port s → Bool => k s (x ∘ Sum.inl) (x ∘ Sum.inr)) c

def scale (h : ℕ) : ℕ := 2 ^ h * (h + 1) ^ 3

def Scalable (D : Binary K S) (V : A → Binary K S) : Prop :=
  ∃ c : ℕ, ∀ h : ℕ, ∃ k : ∀ i, Action (batch (2 ^ h) D) (batch (2 ^ h) (V i)),
    (∀ i, Cheap _ _ (k i) (c * scale h)) ∧
      ∀ x, (batch (2 ^ h) D).value x = ∑ i, act _ _ (k i) x

omit [Fintype S] [Nonempty S] in
theorem Cheap.mono {D V : Binary K S} {k : Action D V} {b c : ℕ} (hk : Cheap D V k b) (hc : b ≤ c) :
    Cheap D V k c := fun s => (hk s).mono hc

def size (D : Binary K S) : ℕ := ∑ s, Fintype.card (D.port s)

omit [Field K] [Nonempty S] in
theorem card_le (s : S) : Fintype.card (D.port s) ≤ size D :=
  Finset.single_le_sum (f := fun s => Fintype.card (D.port s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

omit [Nonempty S] in
theorem diagonal_cheap (k : Action D V) (h : ℕ) :
    Cheap _ _ (diagonalAction D V k (2 ^ h)) ((8 * 2 ^ (D.size + V.size)) * scale h) := by
  intro s
  let f := fun x : D.port s ⊕ V.port s → Bool => k s (x ∘ Sum.inl) (x ∘ Sum.inr)
  have H := ((Weight.dense K _ f).prod h).rename
    (Equiv.prodSumDistrib (Fin (2 ^ h)) (D.port s) (V.port s))
  refine H.mono ?_
  rw [Fintype.card_sum, mul_comm (2 ^ h)]
  unfold scale
  gcongr
  · exact D.card_le s
  · exact V.card_le s
  · exact Nat.le_mul_of_pos_right _ (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Classical

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

def of {X : Type} [Fintype X] (f : (S → X → Bool) → K) : Binary K S :=
  ⟨fun _ => X, f⟩

def join (D V : Binary K S) : Binary K S where
  port s := D.port s ⊕ V.port s
  value x := D.value (fun s j => x s (.inl j)) * V.value (fun s j => x s (.inr j))

theorem raw_coeff (D : Binary K S) (x : ∀ s, D.raw.leg s) : D.raw.coeff x = D.value x :=
  Raw.coeff_ofTable _ D.value x

theorem tensor_of_join (D V : Binary K S) : (D.join V).tensor = D.tensor * V.tensor := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun s => Equiv.sumArrowEquivProdArrow _ _ Bool) fun x => ?_
  rw [Raw.coeff_mul]
  simp only [raw_coeff]
  rfl

theorem tensor_relabel {D V : Binary K S} (e : ∀ s, V.port s ≃ D.port s)
    (h : ∀ x, D.value x = V.value (fun s j => x s (e s j))) : D.tensor = V.tensor := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun s => (e s).symm.arrowCongr (Equiv.refl Bool)) fun x => ?_
  simp only [raw_coeff]
  exact h x

private def splitPorts {I : Type} (P : Option I → Type) :
    P none ⊕ (Σ i, P (some i)) ≃ Σ i, P i where
  toFun := Sum.elim (fun j => ⟨none, j⟩) (fun z => ⟨some z.1, z.2⟩)
  invFun
    | ⟨none, j⟩ => .inl j
    | ⟨some i, j⟩ => .inr ⟨i, j⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem tensor_of_product {I : Type} [Fintype I] (D : I → Binary K S) :
    (product D).tensor = ∏ i, (D i).tensor := by
  refine Fintype.induction_empty_option
    (P := fun T => ∀ (D : T → Binary K S), (product D).tensor = ∏ i, (D i).tensor)
    ?_ ?_ ?_ I D
  · intro A B _ e ih V
    let := Fintype.ofEquiv B e.symm
    rw [← e.prod_comp (fun i => (V i).tensor), ← ih (fun i => V (e i))]
    refine tensor_relabel (fun s => Equiv.sigmaCongrLeft (β := fun i => (V i).port s) e) ?_
    exact fun x => (e.prod_comp (fun i => (V i).value (fun s j => x s ⟨i, j⟩))).symm
  · intro V
    rw [Finset.prod_of_isEmpty]
    apply Tensor.ofRaw_eq
    refine Raw.equiv_coeff (fun s =>
      Equiv.ofUnique ((Σ i, (V i).port s) → Bool) Unit) fun x => ?_
    rw [raw_coeff]
    change (∏ i, (V i).value (fun s j => x s ⟨i, j⟩)) = ∑ _ : Unit, ∏ _ : S, (1 : K)
    simp
  · intro A _ ih V
    rw [Fintype.prod_option, ← ih (fun i => V (some i)), ← tensor_of_join]
    refine tensor_relabel (fun s => splitPorts (fun i => (V i).port s)) ?_
    exact fun x => Fintype.prod_option (fun i => (V i).value (fun s j => x s ⟨i, j⟩))

theorem tensor_of_batch (D : Binary K S) (n : ℕ) : (D.batch n).tensor = D.tensor ^ n := by
  calc
    _ = (product (fun _ : Fin n => D)).tensor :=
      tensor_relabel (fun s => Equiv.sigmaEquivProd _ _) (fun _ => rfl)
    _ = _ := by rw [tensor_of_product]; simp

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

abbrev Lines (h : ℕ) (X : Type) := X → Fin (2 ^ h) → Bool

abbrev Frame (K X Y : Type) := ∀ h, Lines h X → Lines h Y → K

namespace Frame

variable {K X Y Z U V I : Type} [Field K]

def weight (f : Frame K X Y) (h : ℕ) (x : (X ⊕ Y) × Fin (2 ^ h) → Bool) : K :=
  f h (fun i k => x (.inl i, k)) (fun j k => x (.inr j, k))

def Fast (f : Frame K X Y) : Prop :=
  ∃ c : ℕ, ∀ h : ℕ, Install.Weight K (weight f h) (c * Binary.scale h)

def pull (f : Frame K X Y) (i : X → U) (j : Y → V) : Frame K U V :=
  fun h x y => f h (x ∘ i) (y ∘ j)

def product [Fintype I] (f : I → Frame K X Y) : Frame K X Y :=
  fun h x y => ∏ i, f i h x y

def compose [Fintype Y] (f : Frame K X Y) (g : Frame K Y Z) : Frame K X Z :=
  fun h x z => ∑ y, f h x y * g h y z

def diagonal (k : (X → Bool) → (Y → Bool) → K) : Frame K X Y :=
  fun _h x y => ∏ i, k (fun j => x j i) (fun j => y j i)

def keep (K X : Type) [Field K] : Frame K X X :=
  fun _ x y => if x = y then 1 else 0

end Frame
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing

variable {I E : Type} [DecidableEq I] (L : Finset I) (Q : (I → ℕ) → Intervention I E)

abbrev Branch : ℕ → (I → ℕ) → Type
  | 0, _ => Unit
  | k + 1, z => Σ j : (Q z).choice, Branch k ((Q z).next z j + Stock.copies L 1)

instance finiteBranch : (k : ℕ) → (z : I → ℕ) → Fintype (Branch L Q k z)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | k + 1, z =>
    letI : ∀ j, Fintype (Branch L Q k ((Q z).next z j + Stock.copies L 1)) := fun _ => finiteBranch k _
    inferInstanceAs (Fintype (Σ j : (Q z).choice, Branch L Q k ((Q z).next z j + Stock.copies L 1)))

variable [Fintype I] (Y : I → E → ℕ)

def edges : (k : ℕ) → (z : I → ℕ) → Branch L Q k z → E → ℕ
  | 0, z, _ => fun e => ∑ i, Y i e * z i
  | k + 1, z, p => (Q z).core p.1 + edges k ((Q z).next z p.1 + Stock.copies L 1) p.2

theorem edges_cost [Fintype E] {a : I → ℝ} (hc : ∀ i, (∑ e, Y i e : ℕ) ≤ a i)
    {B v : ℝ} {k : ℕ} {z : I → ℕ} (h : Runs L a Q B k z v) (p : Branch L Q k z) :
    v + (∑ e, edges L Q Y k z p e : ℕ) ≤ B := by
  induction k generalizing v z with
  | zero =>
    change v + Stock.total a z ≤ B at h
    refine le_trans ?_ h
    simp only [edges, Finset.sum_comm (s := (Finset.univ : Finset E)), ← Finset.sum_mul,
      Nat.cast_sum, Nat.cast_mul, Stock.total]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
  | succ k ih =>
    have hs := ih (h.2 p.1) p.2
    simpa only [edges, Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add, Intervention.cost, add_assoc] using hs

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Layout

open Routing.WordSum

variable {S A X Y : Type} {m z n : ℕ}

def row (hn : n = m * z) : Fin z × Fin m ≃ Fin n :=
  finProdFinEquiv.trans (finCongr (by rw [hn, Nat.mul_comm]))

def addresses (t : A → ℕ) (z : ℕ) : Fin z × Address 1 t ≃ Address z t where
  toFun p := ⟨p.2.1, row (by simp) (p.1, p.2.2)⟩
  invFun p :=
    let yz := (row (m := t p.1 * 1) (z := z) (by simp)).symm p.2
    (yz.1, ⟨p.1, yz.2⟩)
  left_inv p := by obtain ⟨k, a, i⟩ := p; simp
  right_inv p := by obtain ⟨a, i⟩ := p; simp

variable (hn : n = m * z) (t : A → ℕ)

abbrev InPorts (X : Type) (m z : ℕ) := Fin z × (Fin m × X)
abbrev OutPorts (Y : Type) (t : A → ℕ) (m z : ℕ) :=
  Fin z × ((Fin m × A) ⊕ (Σ _ : Address 1 t, Y))

def input (x : InPorts X m z → Bool) (i : Fin n) (j : X) :=
  x (((row hn).symm i).1, ((row hn).symm i).2, j)

def code (x : OutPorts Y t m z → Bool) (i : Fin n) (j : A) :=
  x (((row hn).symm i).1, .inl (((row hn).symm i).2, j))

def supply (x : OutPorts Y t m z → Bool) (i : Address z t) (j : Y) :=
  x (((addresses t z).symm i).1, .inr ⟨((addresses t z).symm i).2, j⟩)

def assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool)
    (s : S) (p : OutPorts Y t m z) : Bool :=
  Sum.elim (fun k => u (row hn (p.1, k.1)) s k.2)
    (fun k => v (addresses t z (p.1, k.1)) s k.2) p.2

theorem code_assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) (s : S) :
    code hn t (assemble hn t u v s) = fun i => u i s := by
  funext i j
  simp [code, assemble]

theorem supply_assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) (s : S) :
    supply t (assemble hn t u v s) = fun i => v i s := by
  funext i j
  simp [supply, assemble]

def joined :
    (Fin n → S → A → Bool) × (Address z t → S → Y → Bool) ≃ (S → OutPorts Y t m z → Bool) where
  toFun p := assemble hn t p.1 p.2
  invFun f := (fun i s => code hn t (f s) i, fun j s => supply t (f s) j)
  left_inv p := by simp only [code_assemble, supply_assemble]
  right_inv f := by
    funext s ⟨k, p⟩
    rcases p with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assemble, code, supply]

end OAI.LinearAlgebra.MatrixExponent.Protocol.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing.WordSum Classical Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]

def encode (a b : A) : Bool := decide (a = b)

def decode (a₀ : A) (x : A → Bool) : A :=
  if h : ∃ a, x a = true then h.choose else a₀

@[simp] theorem decode_encode (a₀ a : A) : decode a₀ (encode a) = a := by
  have h : ∃ b, encode a b = true := ⟨a, by simp [encode]⟩
  rw [decode, dite_eq_left h]
  exact (of_decide_eq_true h.choose_spec).symm

private theorem prod_delta {I Z : Type} [Fintype I] [DecidableEq Z] (x y : I → Z) :
    (∏ i, if x i = y i then (1 : K) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def selector (K S A : Type) [Field K] [Fintype S] [Fintype A] [DecidableEq A] : Binary K S :=
  Binary.of (fun x : S → A → Bool => ∑ a, if x = fun _ => encode a then 1 else 0)

theorem selector_bound : (selector K S A).tensor ≤ (Fintype.card A : Tensor K S) := by
  rw [← Tensor.diag_eq_natCast A]
  change (Raw.diag K S A).Restricts (selector K S A).raw
  refine ⟨fun _ (x : A → Bool) (a : A) => if x = encode a then 1 else 0, fun x => ?_⟩
  change S → A → Bool at x
  refine (Binary.raw_coeff (selector K S A) x).trans ?_
  change (∑ a, if x = fun _ => encode a then (1 : K) else 0) =
    ∑ a : A, ∏ s, ∑ j : A, (if x s = encode j then 1 else 0) * if j = a then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact sum_congr rfl fun a _ => (prod_delta x (fun _ => encode a)).symm

def offer (P : A → (S → Y → Bool) → K) (m : ℕ) (t : A → ℕ) : Binary K S :=
  ((selector K S A).batch m).join (Binary.product fun j : Address 1 t => Binary.of (P j.1))

theorem offer_bound (P : A → (S → Y → Bool) → K) (m : ℕ) (t : A → ℕ) :
    (offer P m t).tensor ≤ (Fintype.card A : Tensor K S) ^ m * ∏ a, (Binary.of (P a)).tensor ^ t a := by
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  rw [offer, Binary.tensor_of_join, Binary.tensor_of_batch, Binary.tensor_of_product,
    Fintype.prod_sigma]
  simp only [prod_const, card_univ, Fintype.card_fin, mul_one]
  exact mul_le_mul_left (pow_le_pow_left' selector_bound m) _

variable {m z n : ℕ} (hn : n = m * z)

omit [Nonempty S] [Fintype S] in
theorem demand_value (T : (S → X → Bool) → K) (x : S → Layout.InPorts X m z → Bool) :
    (((Binary.of T).batch m).batch z).value x =
      ∏ i, T (fun s => Layout.input hn (x s) i) := by
  rw [← (Layout.row hn).prod_comp, Fintype.prod_prod_type]
  change (∏ i : Fin z, ∏ j : Fin m, T (fun s k => x s (i, j, k))) = _
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  congr 1
  funext s k
  simp [Layout.input]

omit [Nonempty S] in
theorem offer_value (P : A → (S → Y → Bool) → K) (t : A → ℕ)
    (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) :
    ((offer P m t).batch z).value (Layout.assemble hn t u v) =
      (∑ w : Fin n → A, if u = fun i _ => encode (w i) then (1 : K) else 0) *
      ∏ j, P j.1 (v j) := by
  have h : (∏ i : Fin n, (selector K S A).value (u i)) =
      ∑ w : Fin n → A, if u = fun i _ => encode (w i) then (1 : K) else 0 := by
    change (∏ i : Fin n, ∑ a, if u i = fun _ => encode a then (1 : K) else 0) = _
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun w _ => prod_delta u (fun i _ => encode (w i))
  rw [← h, ← (Layout.row hn).prod_comp, ← (Layout.addresses t z).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Routing Routing.WordSum

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y] {n m z : ℕ}

variable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K)
  (a₀ : A) (hn : n = m * z) (t : A → ℕ)

def wordAction : Binary.Action (((Binary.of T).batch m).batch z) ((offer P m t).batch z) :=
  fun s x y =>
    let w := fun i => decode a₀ (Layout.code hn t y i)
    (if profile a₀ m z w = t then 1 else 0) *
      factor L U z w t s (Layout.input hn x) (Layout.supply t y)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Routing Routing.WordSum Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y] {n m z : ℕ}

private theorem sum_codes {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq I]
    (u : W → I) (f : I → J → K) (g : J → K) :
    (∑ i, ∑ j, f i j * ((∑ w, if i = u w then 1 else 0) * g j)) =
        ∑ w, ∑ j, f (u w) j * g j := by
  rw [sum_comm, sum_comm (s := (univ : Finset W))]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul, mul_sum, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  rw [sum_comm]
  simp

variable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K)
  (a₀ : A) (hn : n = m * z) (t : A → ℕ)

private theorem word_act (x : S → Layout.InPorts X m z → Bool) :
    Binary.act _ _ (wordAction T P L U a₀ hn t) x =
      ∑ w : Fin n → A, if profile a₀ m z w = t then
        ∑ y : Address z t → S → Y → Bool,
          (∏ s, factor L U z w t s (Layout.input hn (x s)) (fun i => y i s)) *
            ∏ i, P i.1 (y i) else 0 := by
  let f (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) :=
    ∏ s, wordAction T P L U a₀ hn t s (x s) (Layout.assemble hn t u v s)
  let g (v : Address z t → S → Y → Bool) := ∏ i, P i.1 (v i)
  let code (w : Fin n → A) : Fin n → S → A → Bool := fun i _ => encode (w i)
  have he : Binary.act _ _ (wordAction T P L U a₀ hn t) x =
      ∑ u, ∑ v, f u v * ((∑ w, if u = code w then 1 else 0) * g v) := by
    let e : _ ≃ ((offer P m t).batch z).Assign := Layout.joined hn t
    unfold Binary.act
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    exact congrArg (f u v * ·) (offer_value hn P t u v)
  rw [he, sum_codes]
  apply sum_congr rfl
  intro w _
  have key (v : Address z t → S → Y → Bool) (s : S) :
      wordAction T P L U a₀ hn t s (x s) (Layout.assemble hn t (code w) v s) =
        (if profile a₀ m z w = t then 1 else 0) *
          factor L U z w t s (Layout.input hn (x s)) (fun i => v i s) := by
    simp only [wordAction, Layout.code_assemble, Layout.supply_assemble, code, decode_encode]
  by_cases hh : profile a₀ m z w = t
  · rw [ite_eq_left hh]
    apply sum_congr rfl
    intro v _
    unfold f
    simp only [key, ite_eq_left hh, one_mul, g]
  · rw [ite_eq_right hh]
    apply sum_eq_zero
    intro v _
    have hv : f (code w) v = 0 := by
      apply prod_eq_zero (mem_univ (Classical.arbitrary S))
      rw [key, ite_eq_right hh, zero_mul]
    rw [hv, zero_mul]

theorem word_exact (hz : 0 < z)
    (hT : ∀ x, T x = ∑ a, ∑ y, (∏ s, L a s (x s) (y s)) * P a y)
    (hU : ∀ a, ∑ y, (∏ s, U a s (y s)) * P a y = 1)
    (x : (((Binary.of T).batch m).batch z).Assign) :
    (((Binary.of T).batch m).batch z).value x =
      ∑ t : ↥(histograms A (m + Fintype.card A)),
        Binary.act _ _ (wordAction T P L U a₀ hn t.val) x := by
  change S → Layout.InPorts X m z → Bool at x
  refine (demand_value hn T x).trans ((expand P L U hU T hT a₀ hn hz _).trans ?_)
  exact sum_congr rfl fun t _ => (word_act T P L U a₀ hn t.val x).symm

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical Install Routing Routing.WordSum

variable {K S A X Y : Type}

private def ports {k m z : ℕ} (hn : 2 ^ k = m * z) (t : A → ℕ) :
    Input A X Y k z t ≃ Layout.InPorts X m z ⊕ Layout.OutPorts Y t m z where
  toFun
    | .inl (i, .inl a) =>
      let j := (Layout.row hn).symm i
      .inr (j.1, .inl (j.2, a))
    | .inl (i, .inr x) =>
      let j := (Layout.row hn).symm i
      .inl (j.1, j.2, x)
    | .inr (i, y) =>
      let j := (Layout.addresses t z).symm i
      .inr (j.1, .inr ⟨j.2, y⟩)
  invFun
    | .inl (j, i, x) => .inl (Layout.row hn (j, i), .inr x)
    | .inr (j, .inl (i, a)) => .inl (Layout.row hn (j, i), .inl a)
    | .inr (j, .inr ⟨i, y⟩) => .inr (Layout.addresses t z (j, i), y)
  left_inv
    | .inl (i, .inl a) => by simp
    | .inl (i, .inr x) => by simp
    | .inr (i, y) => by simp
  right_inv
    | .inl (j, i, x) => by simp
    | .inr (j, .inl (i, a)) => by simp
    | .inr (j, .inr ⟨i, y⟩) => by simp

private theorem shift_scale (b h : ℕ) : scale (b + h) ≤ scale b * Binary.scale h := by
  unfold scale Binary.scale
  rw [pow_add, mul_mul_mul_comm, ← mul_pow]
  gcongr
  nlinarith

variable [Field K] [Fintype S] [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]
  (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K) (a₀ : A)

theorem word_cheap (b : ℕ) (hb : Fintype.card A ≤ 2 ^ b) :
    ∃ c : ℕ, ∀ h : ℕ, ∀ t : ↥(histograms A (2 ^ b + Fintype.card A)),
      Binary.Cheap _ _ (wordAction T P L U a₀ (pow_add 2 b h) t.val) (c * Binary.scale h) := by
  obtain ⟨M, hM⟩ := work_size (A := A) (R := A) (B := X) (C := Y)
  obtain ⟨N, hN⟩ := factor_net L U (decode a₀)
  obtain ⟨Q, hQ⟩ := check_net (K := K) a₀ (decode a₀)
  let c := 6 * M + 2 * Fintype.card A + Q + N
  refine ⟨c * scale b, fun h t s => ?_⟩
  let k := b + h
  let z := 2 ^ h
  have hn : 2 ^ k = 2 ^ b * z := pow_add 2 b h
  have ht (a) : t.val a * z ≤ 2 ^ (k + 1) := by
    have hta : t.val a ≤ 2 ^ b + Fintype.card A :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq
        (mem_histograms.mp t.property)
    rw [pow_succ, hn]
    calc
      _ ≤ (2 ^ b + 2 ^ b) * z := Nat.mul_le_mul_right z (hta.trans (Nat.add_le_add_left hb _))
      _ = _ := by ring
  let I := Input A X Y k z t.val
  let e (j : Row k × A) : I := .inl (j.1, .inl j.2)
  have test := (hQ k (2 ^ b) z hn (by positivity) t).pull e
  have net := (test.mul (hN k z t.val ht s)).rename (ports hn t.val)
  refine net.mono (le_trans (b := c * scale k) ?_ ?_)
  · have hi : Fintype.card I ≤ M * scale k :=
      (Fintype.card_le_of_injective Sum.inl Sum.inl_injective).trans (hM k z t.val ht)
    change 5 * Fintype.card I + (Fintype.card I + 2 * Fintype.card (Row k × A) +
      Q * 2 ^ k * (k + 1)) + N * 2 ^ k * (k + 1) ^ 3 ≤ c * scale k
    rw [Fintype.card_prod, Fintype.card_fin]
    unfold c
    unfold scale at hi ⊢
    ring_nf at hi ⊢
    omega
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shift_scale b h)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Classical Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]

private theorem scalar (P : (S → Y → Bool) → K) (hP : 1 ≤ (Binary.of P).tensor) :
    ∃ U : S → (Y → Bool) → K, ∑ y, (∏ s, U s (y s)) * P y = 1 := by
  change (Binary.of P).raw.Restricts 1 at hP
  obtain ⟨U, h⟩ := (Raw.restricts_iff _ _).mp hP
  refine ⟨fun s => U s (), ?_⟩
  have he := h (fun _ => ())
  have h1 : (1 : Raw K S).coeff (fun _ => ()) = 1 := by
    change (∑ _ : Unit, ∏ _ : S, (1 : K)) = 1
    simp
  rw [h1] at he
  refine (sum_congr rfl fun y _ => ?_).trans he.symm
  exact congrArg _ (Binary.raw_coeff (Binary.of P) y).symm

theorem word_scalable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K) (a₀ : A)
    (hT : (Binary.of T).tensor ≤ ∑ a, (Binary.of (P a)).tensor)
    (hP : ∀ a, 1 ≤ (Binary.of (P a)).tensor) (b : ℕ) (hb : Fintype.card A ≤ 2 ^ b) :
    Binary.Scalable ((Binary.of T).batch (2 ^ b))
      (fun t : ↥(histograms A (2 ^ b + Fintype.card A)) => offer P (2 ^ b) t.val) := by
  obtain ⟨L, hL⟩ := (Binary.sum_action (Binary.of T) (fun a => Binary.of (P a))).mp hT
  choose U hU using fun a => scalar (P a) (hP a)
  obtain ⟨c, hc⟩ := word_cheap T P L U a₀ b hb
  exact ⟨c, fun h => ⟨fun t => wordAction T P L U a₀ (pow_add 2 b h) t.val,
    hc h, word_exact T P L U a₀ (pow_add 2 b h) (by positivity) hL hU⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

structure Board (K S : Type) where
  slot : Type
  [finiteSlot : Fintype slot]
  owner : slot → S
  value : (slot → Bool) → K

instance proofInstance031_2 : ProjectionType (@Board.finiteSlot) := @Board.finiteSlot

namespace Board

variable {K S T I : Type} (D : Board K S)

abbrev localPort (s : S) := {i : D.slot // D.owner i = s}

def binary : Binary K S where
  port s := D.localPort s
  value x := D.value (fun i => x (D.owner i) ⟨i, rfl⟩)

def move (f : S → T) : Board K T where
  slot := D.slot
  owner := f ∘ D.owner
  value := D.value

def ofBinary [Fintype S] (A : Binary K S) : Board K S where
  slot := Σ s, A.port s
  owner := Sigma.fst
  value x := A.value (fun s i => x ⟨s, i⟩)

variable [Field K]

def tensor [Fintype S] [Nonempty S] : Spectral.Tensor K S := D.binary.tensor

def link (K : Type) [Field K] (a b : S) : Board K S where
  slot := Bool
  owner i := if i then b else a
  value x := if x false = x true then 1 else 0

def union [Fintype I] (A : I → Board K S) : Board K S where
  slot := Σ i, (A i).slot
  owner x := (A x.1).owner x.2
  value x := ∏ i, (A i).value (fun j => x ⟨i, j⟩)

def orders [Fintype I] (A : I → Board K S) (z : I → ℕ) : Board K S :=
  union (fun i : Σ i, Fin (z i) => A i.1)

end Board
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

variable {K S S' I I' : Type}

abbrev Pin (T : I → Board K S) (s : S) := Σ i, (T i).localPort s

namespace Pin

variable {T : I → Board K S} {T' : I' → Board K S'} {s : S} {s' : S'}

def Same (e : Pin T s ≃ Pin T' s') (z : I → ℕ) (z' : I' → ℕ) : Prop :=
  ∀ i, z i.1 = z' (e i).1

variable [Field K] [Fintype I] [Fintype I'] {z : I → ℕ} {z' : I' → ℕ}

def atCopy (i : Pin T s) (j : Fin (z i.1)) : (Board.orders T z).localPort s :=
  ⟨⟨⟨i.1, j⟩, i.2.1⟩, i.2.2⟩

def slots (T : I → Board K S) (s : S) (z : I → ℕ) :
    (Σ i : Pin T s, Fin (z i.1)) ≃ (Board.orders T z).localPort s where
  toFun x := atCopy x.1 x.2
  invFun p := ⟨⟨p.1.1.1, ⟨p.1.2, p.2⟩⟩, p.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_atCopy (p : (Board.orders T z).localPort s) :
    ∃ (i : Pin T s) (j : Fin (z i.1)), atCopy i j = p := by
  obtain ⟨⟨i, j⟩, h⟩ := (slots T s z).surjective p
  exact ⟨i, j, h⟩

def lift (e : Pin T s ≃ Pin T' s') (hz : Same e z z') :
    (Board.orders T z).localPort s ≃ (Board.orders T' z').localPort s' :=
  (slots T s z).symm.trans ((Equiv.sigmaCongr e fun i => finCongr (hz i)).trans (slots T' s' z'))

theorem lift_atCopy (e : Pin T s ≃ Pin T' s') (hz : Same e z z')
    (i : Pin T s) (j : Fin (z i.1)) :
    lift e hz (atCopy i j) = atCopy (e i) (Fin.cast (hz i) j) := rfl

end Pin
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Frame

open Classical Install Binary

variable {K X Y Z U V I : Type} [Field K] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype U] [Fintype V] [Fintype I]

private theorem scale_ge (h : ℕ) : 2 ^ h ≤ scale h :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem Fast.pull {f : Frame K X Y} (hf : Fast f) (i : X → U) (j : Y → V) :
    Fast (f.pull i j) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨Fintype.card (U ⊕ V) + 2 * Fintype.card (X ⊕ Y) + c, fun h => ?_⟩
  apply ((hc h).pull (Prod.map (Sum.map i j) id)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.product {f : I → Frame K X Y} (hf : ∀ i, Fast (f i)) :
    Fast (product f) := by
  choose c hc using hf
  let m := Finset.univ.sup c
  refine ⟨Fintype.card (X ⊕ Y) + Fintype.card I * (5 * Fintype.card (X ⊕ Y) + m), fun h => ?_⟩
  have k (i) : Weight K (weight (f i) h) (m * scale h) :=
    (hc i h).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  apply (Weight.finite_product _ k).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.mul {f g : Frame K X Y} (hf : Fast f) (hg : Fast g) :
    Fast (fun h x y => f h x y * g h x y) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨5 * Fintype.card (X ⊕ Y) + c + d, fun h => ?_⟩
  apply ((hc h).mul (hd h)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr
  exact scale_ge h

theorem Fast.compose {f : Frame K X Y} {g : Frame K Y Z} (hf : Fast f) (hg : Fast g) :
    Fast (f.compose g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z + c + d, fun h => ?_⟩
  let N := Fin (2 ^ h)
  let i : (X ⊕ Y) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl x, k) => .inl (.inl x, k)
    | (.inr y, k) => .inr (y, k)
  let j : (Y ⊕ Z) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl y, k) => .inr (y, k)
    | (.inr z, k) => .inl (.inr z, k)
  have H := (((hc h).pull i).mul ((hd h).pull j)).sum_out
  let : DecidableEq (Y × N) := Classical.decEq _
  have e (x : (X ⊕ Z) × N → Bool) :
      (∑ y : Y × N → Bool, weight f h (Sum.elim x y ∘ i) * weight g h (Sum.elim x y ∘ j)) =
        weight (f.compose g) h x :=
    (Equiv.curry Y N Bool).sum_comp (fun y =>
      f h (fun j k => x (.inl j, k)) y * g h y (fun j k => x (.inr j, k)))
  rw [← funext e]
  apply H.mono
  simp only [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [Nat.mul_le_mul_left (10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z)
    (scale_ge h)]

theorem fast_diagonal (k : (X → Bool) → (Y → Bool) → K) : Fast (diagonal k) := by
  let f (x : X ⊕ Y → Bool) := k (x ∘ Sum.inl) (x ∘ Sum.inr)
  refine ⟨8 * 2 ^ Fintype.card (X ⊕ Y), fun h => ?_⟩
  apply (((Weight.dense K _ f).prod h).rename (Equiv.prodComm _ _)).mono
  rw [mul_comm (2 ^ h)]
  exact Nat.mul_le_mul_left _ (scale_ge h)

theorem fast_keep (K X : Type) [Field K] [Fintype X] : Fast (keep K X) := by
  let k (x y : X → Bool) := if x = y then (1 : K) else 0
  suffices keep K X = diagonal k by rw [this]; exact fast_diagonal k
  funext h x y
  by_cases e : x = y
  · simp [keep, diagonal, k, e]
  rw [keep, ite_eq_right e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact ite_eq_right (fun he => hj (congrFun he i))

end OAI.LinearAlgebra.MatrixExponent.Protocol.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical

variable {K S I : Type} [Field K] [Fintype S]
  (D V : Board K S)

def eval (h : ℕ) (x : Lines h D.slot) : K :=
  ∏ i : Fin (2 ^ h), D.value (fun j => x j i)

def view {h : ℕ} (s : S) (x : Lines h D.slot) : Lines h (D.localPort s) :=
  x ∘ Subtype.val

def fibers (h : ℕ) : Lines h D.slot ≃ ((s : S) → Lines h (D.localPort s)) where
  toFun x s := D.view s x
  invFun x j := x (D.owner j) ⟨j, rfl⟩
  left_inv _ := rfl
  right_inv x := by funext s ⟨j, hj⟩; subst s; rfl

abbrev Kernel := ∀ s, Frame K (D.localPort s) (V.localPort s)

def Kernel.prod (k : Kernel D V) (h : ℕ) (x : Lines h D.slot) (y : Lines h V.slot) :=
  ∏ s, k s h (D.view s x) (V.view s y)

structure Expansion [Fintype I] (V : I → Board K S) where
  kernel : ∀ i, Kernel D (V i)
  fast : ∀ i s, Frame.Fast (kernel i s)
  identity : ∀ h x, D.eval h x = ∑ i, ∑ y, Kernel.prod D (V i) (kernel i) h x y * (V i).eval h y

def binaryLines (h : ℕ) : Lines h D.slot ≃ (D.binary.batch (2 ^ h)).Assign where
  toFun x _ p := x p.2.val p.1
  invFun y j i := y (D.owner j) (i, ⟨j, rfl⟩)
  left_inv _ := rfl
  right_inv y := by funext s ⟨i, j, hj⟩; subst s; rfl

def realize [Fintype I] (V : I → Board K S)
    (h : Binary.Scalable D.binary (fun i => (V i).binary)) : Expansion D V := by
  let c := h.choose
  let k (d : ℕ) := (h.choose_spec d).choose
  have hk (d : ℕ) := (h.choose_spec d).choose_spec
  let f (i : I) : Kernel D (V i) := fun s d x y =>
    k d i s (fun j => x j.2 j.1) (fun j => y j.2 j.1)
  refine ⟨f, ?_, ?_⟩
  · intro i s
    refine ⟨c, fun d => ?_⟩
    let e := (Equiv.prodSumDistrib (Fin (2 ^ d)) (D.localPort s) ((V i).localPort s)).symm.trans
      (Equiv.prodComm _ _)
    exact ((hk d).1 i s).rename e
  · intro d x
    have he := (hk d).2 (D.binaryLines d x)
    refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
    unfold Binary.act
    rw [← ((V i).binaryLines d).sum_comp]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical Finset

variable {K S I : Type} [Field K] [Fintype S] [Fintype I]

section Sequential

variable {D V W : Board K S}

theorem compose_prod (f : Kernel D V) (g : Kernel V W) (h : ℕ)
    (x : Lines h D.slot) (y : Lines h W.slot) :
    Kernel.prod D W (fun s => Frame.compose (f s) (g s)) h x y =
      ∑ z : Lines h V.slot, Kernel.prod D V f h x z * Kernel.prod V W g h z y := by
  let L (s : S) (v : Lines h (V.localPort s)) := f s h (D.view s x) v * g s h v (W.view s y)
  have eq : Kernel.prod D W (fun s => Frame.compose (f s) (g s)) h x y = ∏ s, ∑ v, L s v := by
    apply prod_congr rfl
    intro s _
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [eq, Fintype.prod_sum, ← (V.fibers h).sum_comp]
  unfold Kernel.prod L
  exact sum_congr rfl fun _ _ => prod_mul_distrib

variable {J : I → Type} [∀ i, Fintype (J i)]
  {P : I → Board K S} {Q : ∀ i, J i → Board K S}

def Expansion.comp (a : Expansion D P) (b : ∀ i, Expansion (P i) (Q i)) :
    Expansion D (fun j : Σ i, J i => Q j.1 j.2) where
  kernel j s := Frame.compose (a.kernel j.1 s) ((b j.1).kernel j.2 s)
  fast j s := (a.fast j.1 s).compose ((b j.1).fast j.2 s)
  identity h x := by
    rw [a.identity, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    simp only [compose_prod, sum_mul, (b i).identity, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm

end Sequential

section Parallel

variable {A : I → Type} [∀ i, Fintype (A i)]
  (D : I → Board K S)

def component (s : S) (i : I) (j : (D i).localPort s) : (union D).localPort s :=
  ⟨⟨i, j.1⟩, j.2⟩

def parts (h : ℕ) : Lines h (union D).slot ≃ (∀ i, Lines h (D i).slot) where
  toFun x i j := x ⟨i, j⟩
  invFun x j := x j.1 j.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] in
theorem eval_union (h : ℕ) (x : Lines h (union D).slot) :
    (union D).eval h x = ∏ i, (D i).eval h (parts D h x i) :=
  prod_comm

variable {D} {V : ∀ i, A i → Board K S} (a : ∀ i, Expansion (D i) (V i))

def Expansion.parallel [DecidableEq I] :
    Expansion (union D) (fun c : ∀ i, A i => union fun i => V i (c i)) where
  kernel c s := Frame.product fun i => Frame.pull ((a i).kernel (c i) s)
    (component D s i) (component (fun i => V i (c i)) s i)
  fast c s := Frame.Fast.product (fun i => ((a i).fast (c i) s).pull _ _)
  identity h x := by
    rw [eval_union]
    simp_rw [(a _).identity]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro c _
    rw [Fintype.prod_sum, ← (parts (fun i => V i (c i)) h).sum_comp]
    apply sum_congr rfl
    intro y _
    rw [prod_mul_distrib, eval_union]
    apply congrArg₂ (· * ·) _ rfl
    unfold Kernel.prod Frame.product
    exact prod_comm

end Parallel
end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Routing

variable {K S I J : Type}

structure Rename (D V : Board K S) where
  eqv : D.slot ≃ V.slot
  owner_eq : ∀ i, V.owner (eqv i) = D.owner i
  value_eq : ∀ x, D.value (x ∘ eqv) = V.value x

def join [Field K] (D V : Board K S) : Board K S where
  slot := D.slot ⊕ V.slot
  owner := Sum.elim D.owner V.owner
  value x := D.value (x ∘ Sum.inl) * V.value (x ∘ Sum.inr)

namespace Rename

variable {D V W X : Board K S}

def refl (D : Board K S) : Rename D D := ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

def trans (h : Rename D V) (k : Rename V W) : Rename D W where
  eqv := h.eqv.trans k.eqv
  owner_eq i := (k.owner_eq _).trans (h.owner_eq i)
  value_eq x := (h.value_eq (x ∘ k.eqv)).trans (k.value_eq x)

def symm (h : Rename D V) : Rename V D where
  eqv := h.eqv.symm
  owner_eq i := by rw [← h.owner_eq, Equiv.apply_symm_apply]
  value_eq x := by rw [← h.value_eq]; simp [Function.comp_def]

variable [Field K]

def join (h : Rename D V) (k : Rename W X) : Rename (D.join W) (V.join X) where
  eqv := h.eqv.sumCongr k.eqv
  owner_eq := by rintro (i | j); exact h.owner_eq i; exact k.owner_eq j
  value_eq x := congrArg₂ (· * ·) (h.value_eq (x ∘ Sum.inl)) (k.value_eq (x ∘ Sum.inr))

def union [Fintype I] {D V : I → Board K S} (h : ∀ i, Rename (D i) (V i)) :
    Rename (Board.union D) (Board.union V) where
  eqv := Equiv.sigmaCongrRight (fun i => (h i).eqv)
  owner_eq i := (h i.1).owner_eq i.2
  value_eq x := Finset.prod_congr rfl (fun i _ => (h i).value_eq (fun j => x ⟨i, j⟩))

end Rename

variable [Field K] [Fintype I] [Fintype J]

def union_equiv (D : J → Board K S) (e : I ≃ J) : Rename (union (D ∘ e)) (union D) where
  eqv := Equiv.sigmaCongrLeft (β := fun i => (D i).slot) e
  owner_eq _ := rfl
  value_eq x := e.prod_comp (fun i => (D i).value (fun j => x ⟨i, j⟩))

def union_sigma {P : I → Type} [∀ i, Fintype (P i)] (D : (i : I) → P i → Board K S) :
    Rename (union (fun j : Σ i, P i => D j.1 j.2)) (union (fun i => union (D i))) where
  eqv := Equiv.sigmaAssoc (fun i j => (D i j).slot)
  owner_eq _ := rfl
  value_eq x := Fintype.prod_sigma (fun j : Σ i, P i =>
    (D j.1 j.2).value (fun k => x ⟨j.1, ⟨j.2, k⟩⟩))

def union_split (D : I ⊕ J → Board K S) :
    Rename (union D) ((union (D ∘ Sum.inl)).join (union (D ∘ Sum.inr))) where
  eqv := Equiv.sumSigmaDistrib (fun i => (D i).slot)
  owner_eq := by rintro ⟨i | j, k⟩ <;> rfl
  value_eq x := Fintype.prod_sum_type _

def union_join (D V : I → Board K S) :
    Rename (union (fun i => (D i).join (V i))) ((union D).join (union V)) where
  eqv := Equiv.sigmaSumDistrib (fun i => (D i).slot) (fun i => (V i).slot)
  owner_eq := by rintro ⟨i, j | k⟩ <;> rfl
  value_eq _ := Finset.prod_mul_distrib

def union_swap (D : I → J → Board K S) :
    Rename (union (fun i => union (D i))) (union (fun j => union (fun i => D i j))) where
  eqv := {
    toFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
    invFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  owner_eq _ := rfl
  value_eq _ := Finset.prod_comm

def orders_union (T : I → Board K S) (z : I → ℕ) :
    Rename (orders T z) (union (fun i => union (fun _ : Fin (z i) => T i))) :=
  union_sigma (fun i (_ : Fin (z i)) => T i)

def orders_add (T : I → Board K S) (x y : I → ℕ) :
    Rename (orders T (fun i => x i + y i)) ((orders T x).join (orders T y)) := by
  let D (i : I) (_ : Fin (x i) ⊕ Fin (y i)) := T i
  let e i := (union_equiv (D i) finSumFinEquiv.symm).trans (union_split (D i))
  exact (orders_union T _).trans <| (Rename.union e).trans <|
    (union_join _ _).trans ((orders_union T x).symm.join (orders_union T y).symm)

def orders_sum (T : I → Board K S) (z : J → I → ℕ)
    (e : ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i)) :
    Rename (orders T (fun i => ∑ j, z j i)) (union (fun j => orders T (z j))) := by
  let r (i : I) := (union_equiv (fun _ => T i) (e i)).trans
    (union_sigma (fun j (_ : Fin (z j i)) => T i))
  exact (orders_union T _).trans <| (Rename.union r).trans <|
    (union_swap _).trans (Rename.union fun j => (orders_union T (z j)).symm)

def orders_split (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ) :
    Rename (orders T z)
      ((orders (T ∘ Sum.inl) (z ∘ Sum.inl)).join (orders (T ∘ Sum.inr) (z ∘ Sum.inr))) :=
  (orders_union T z).trans <| (union_split _).trans
    ((orders_union _ _).symm.join (orders_union _ _).symm)

private def collectEquiv [DecidableEq I] (g : J → I) (hg : Function.Injective g) (z : J → ℕ) :
    (Σ j, Fin (z j)) ≃ Σ i, Fin (Stock.collect g z i) := by
  let f (p : Σ j, Fin (z j)) : Σ i, Fin (Stock.collect g z i) :=
    ⟨g p.1, Fin.cast (Stock.collect_inj hg z p.1).symm p.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ h
    have hj : j = k := hg (congrArg Sigma.fst h)
    subst k
    have hab : a = b := Fin.ext (congrArg (fun p => p.2.val) h)
    rw [hab]
  · rintro ⟨i, a⟩
    obtain ⟨j, rfl, _⟩ := Stock.collect_nonzero (Nat.ne_of_gt a.pos)
    exact ⟨⟨j, Fin.cast (Stock.collect_inj hg z j) a⟩, rfl⟩

def orders_collect [DecidableEq I] (T : I → Board K S) (g : J → I)
    (hg : Function.Injective g) (z : J → ℕ) :
    Rename (orders T (Stock.collect g z)) (orders (T ∘ g) z) :=
  (union_equiv (fun p : Σ i, Fin (Stock.collect g z i) => T p.1) (collectEquiv g hg z)).symm

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical

variable {K S T I : Type} {D D' : Board K S} {V V' : I → Board K S}

def Rename.local (e : Rename D D') (s : S) : D.localPort s → D'.localPort s :=
  fun i => ⟨e.eqv i, (e.owner_eq i).trans i.property⟩

variable [Field K]

theorem Rename.eval_eq (e : Rename D D') (n : ℕ) (x : Lines n D'.slot) :
    D.eval n (x ∘ e.eqv) = D'.eval n x :=
  Finset.prod_congr rfl fun i _ => e.value_eq (fun j => x j i)

variable [Fintype S] [Fintype I]

def Expansion.rename (h : Expansion D V) (e : Rename D D') (g : ∀ i, Rename (V i) (V' i)) :
    Expansion D' V' where
  kernel i s := (h.kernel i s).pull (e.local s) ((g i).local s)
  fast i s := (h.fast i s).pull _ _
  identity n x := by
    rw [← e.eval_eq, h.identity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((g i).eqv.symm.arrowCongr (Equiv.refl (Fin (2 ^ n) → Bool))).sum_comp]
    exact Finset.sum_congr rfl fun y _ => congrArg _ ((g i).eval_eq n y)

def movePort (D : Board K S) (f : S → T) {t : T} (s : {s // f s = t}) :
    D.localPort s → (D.move f).localPort t :=
  fun i => ⟨i.val, (congrArg f i.property).trans s.property⟩

def Expansion.place [Fintype T] (h : Expansion D V) (f : S → T) :
    Expansion (D.move f) (fun i => (V i).move f) where
  kernel i t := Frame.product fun s : {s // f s = t} =>
    (h.kernel i s).pull (D.movePort f s) ((V i).movePort f s)
  fast i t := Frame.Fast.product fun s => (h.fast i s).pull _ _
  identity n x := by
    refine (h.identity n x).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    exact congrArg (· * (V i).eval n y)
      (Fintype.prod_fiberwise f (fun s => h.kernel i s n (D.view s x) ((V i).view s y))).symm

def joinLeft (D X : Board K S) (s : S) : D.localPort s → (D.join X).localPort s :=
  fun i => ⟨.inl i.val, i.property⟩

def joinRight (D X : Board K S) (s : S) : X.localPort s → (D.join X).localPort s :=
  fun i => ⟨.inr i.val, i.property⟩

omit [Fintype S] in
theorem eval_join (D X : Board K S) (n : ℕ) (x : Lines n (D.join X).slot) :
    (D.join X).eval n x = D.eval n (x ∘ Sum.inl) * X.eval n (x ∘ Sum.inr) :=
  Finset.prod_mul_distrib

private theorem delta (X : Board K S) (n : ℕ) (x y : Lines n X.slot) :
    (∏ s, Frame.keep K (X.localPort s) n (X.view s x) (X.view s y)) =
      if x = y then 1 else 0 := by
  by_cases e : x = y
  · simp [Frame.keep, e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  rw [ite_eq_right e]
  apply Finset.prod_eq_zero (Finset.mem_univ (X.owner i))
  exact ite_eq_right (fun h => hi (congrFun h ⟨i, rfl⟩))

def Kernel.keep (k : Kernel D D') (X : Board K S) : Kernel (D.join X) (D'.join X) :=
  fun s n x y => k s n (x ∘ D.joinLeft X s) (y ∘ D'.joinLeft X s) *
    Frame.keep K (X.localPort s) n (x ∘ D.joinRight X s) (y ∘ D'.joinRight X s)

private theorem Kernel.keep_prod (k : Kernel D D') (X : Board K S)
    (n : ℕ) (x : Lines n (D.join X).slot) (y : Lines n D'.slot) (z : Lines n X.slot) :
    Kernel.prod _ _ (k.keep X) n x (Sum.elim y z) =
      Kernel.prod D D' k n (x ∘ Sum.inl) y * (if x ∘ Sum.inr = z then 1 else 0) := by
  rw [← delta X]
  exact Finset.prod_mul_distrib

def Expansion.keep (h : Expansion D V) (X : Board K S) :
    Expansion (D.join X) (fun i => (V i).join X) where
  kernel i := (h.kernel i).keep X
  fast i s := ((h.fast i s).pull (D.joinLeft X s) ((V i).joinLeft X s)).mul
    ((Frame.fast_keep K (X.localPort s)).pull (D.joinRight X s) ((V i).joinRight X s))
  identity n x := by
    rw [eval_join, h.identity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e : Lines n (V i).slot × Lines n X.slot ≃ Lines n ((V i).join X).slot :=
      (Equiv.sumArrowEquivProdArrow _ _ _).symm
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    symm
    calc
      _ = ∑ z : Lines n X.slot,
          (Kernel.prod D (V i) (h.kernel i) n (x ∘ Sum.inl) y *
            (if x ∘ Sum.inr = z then 1 else 0)) * ((V i).eval n y * X.eval n z) :=
        Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·)
          ((h.kernel i).keep_prod X n x y z) (eval_join (V i) X n (Sum.elim y z))
      _ = _ := by simp [mul_ite, ite_mul, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

namespace Frame

variable {K X X' Y Y' Z Z' U U' V V' : Type}

def Rel (e : X ≃ X') (g : Y ≃ Y') (f : Frame K X Y) (f' : Frame K X' Y') : Prop :=
  ∀ h x y, f h (x ∘ e) (y ∘ g) = f' h x y

variable {e : X ≃ X'} {g : Y ≃ Y'} {f : Frame K X Y} {f' : Frame K X' Y'}

theorem Rel.refl (f : Frame K X Y) : Rel (.refl X) (.refl Y) f f := fun _ _ _ => rfl

theorem Rel.symm (hf : Rel e g f f') : Rel e.symm g.symm f' f := by
  intro h x y
  rw [← hf]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

theorem Rel.trans {a : X' ≃ U} {b : Y' ≃ V} {l : Frame K U V}
    (hf : Rel e g f f') (hl : Rel a b f' l) : Rel (e.trans a) (g.trans b) f l :=
  fun h x y => (hf h (x ∘ a) (y ∘ b)).trans (hl h x y)

theorem Rel.pull (hf : Rel e g f f') {i : X → U} {j : Y → V} {i' : X' → U'} {j' : Y' → V'}
    {a : U ≃ U'} {b : V ≃ V'} (hi : ∀ x, a (i x) = i' (e x)) (hj : ∀ y, b (j y) = j' (g y)) :
    Rel a b (f.pull i j) (f'.pull i' j') := by
  intro h x y
  unfold Frame.pull
  rw [← hf]
  simp only [Function.comp_def, hi, hj]

variable [Field K]

theorem Rel.mul {k : Frame K X Y} {k' : Frame K X' Y'}
    (hf : Rel e g f f') (hk : Rel e g k k') :
    Rel e g (fun h x y => f h x y * k h x y) (fun h x y => f' h x y * k' h x y) :=
  fun h x y => congrArg₂ (· * ·) (hf h x y) (hk h x y)

theorem Rel.product {I J : Type} [Fintype I] [Fintype J] (i : I ≃ J)
    {k : I → Frame K X Y} {l : J → Frame K X' Y'} (hk : ∀ j, Rel e g (k j) (l (i j))) :
    Rel e g (product k) (product l) := by
  intro h x y
  unfold Frame.product
  rw [← i.prod_comp (fun j => l j h x y)]
  exact Finset.prod_congr rfl fun j _ => hk j h x y

theorem Rel.compose [Fintype Y] [Fintype Y'] {a : Z ≃ Z'} {k : Frame K Y Z} {k' : Frame K Y' Z'}
    (hf : Rel e g f f') (hk : Rel g a k k') : Rel e a (f.compose k) (f'.compose k') := by
  intro h x z
  unfold Frame.compose
  rw [← (g.symm.arrowCongr (Equiv.refl (Fin (2 ^ h) → Bool))).sum_comp]
  exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hf h x y) (hk h y z)

theorem keep_rel (e : X ≃ X') : Rel e e (keep K X) (keep K X') := by
  intro h x y
  have he : x ∘ e = y ∘ e ↔ x = y := (e.symm.arrowCongr (Equiv.refl (Fin (2 ^ h) → Bool))).injective.eq_iff
  simp only [keep, he]

end Frame

namespace Board

variable {K S S' : Type} [Field K] {D V W : Board K S} {D' V' W' : Board K S'} {s : S} {s' : S'}

private def splitJoin (D V : Board K S) (s : S) :
    (D.join V).localPort s ≃ D.localPort s ⊕ V.localPort s where
  toFun
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr i, h⟩ => .inr ⟨i, h⟩
  invFun := Sum.elim (D.joinLeft V s) (D.joinRight V s)
  left_inv := by rintro ⟨i|i, h⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def joinPorts (e : D.localPort s ≃ D'.localPort s') (g : V.localPort s ≃ V'.localPort s') :
    (D.join V).localPort s ≃ (D'.join V').localPort s' :=
  (splitJoin D V s).trans ((e.sumCongr g).trans (splitJoin D' V' s').symm)

@[simp] theorem joinPorts_left (e : D.localPort s ≃ D'.localPort s')
    (g : V.localPort s ≃ V'.localPort s') (i : D.localPort s) :
    joinPorts e g (D.joinLeft V s i) = D'.joinLeft V' s' (e i) := rfl

@[simp] theorem joinPorts_right (e : D.localPort s ≃ D'.localPort s')
    (g : V.localPort s ≃ V'.localPort s') (i : V.localPort s) :
    joinPorts e g (D.joinRight V s i) = D'.joinRight V' s' (g i) := rfl

theorem Kernel.keep_rel {k : Kernel D V} {k' : Kernel D' V'}
    {e : D.localPort s ≃ D'.localPort s'} {g : V.localPort s ≃ V'.localPort s'}
    (hk : Frame.Rel e g (k s) (k' s')) (w : W.localPort s ≃ W'.localPort s') :
    Frame.Rel (joinPorts e w) (joinPorts g w) (k.keep W s) (k'.keep W' s') :=
  (hk.pull (joinPorts_left e w) (joinPorts_left g w)).mul
    ((Frame.keep_rel w).pull (joinPorts_right e w) (joinPorts_right g w))

end Board
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing

structure Allocation {I E J : Type} [Fintype J] [DecidableEq J] (q : J → Intervention I E) where
  take : ∀ i, Fin ((Intervention.parallel q).take i) ≃ Σ j, Fin ((q j).take i)
  put : ∀ (h : (j : J) → (q j).choice) i,
    Fin ((Intervention.parallel q).put h i) ≃ Σ j, Fin ((q j).put (h j) i)
  core : ∀ (h : (j : J) → (q j).choice) e,
    Fin ((Intervention.parallel q).core h e) ≃ Σ j, Fin ((q j).core (h j) e)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing Board

variable {K S I E J : Type} [Field K]

def Board.rotate (D V W : Board K S) : Rename ((D.join V).join W) ((W.join D).join V) where
  eqv := (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm
  owner_eq := by rintro ((x|x)|x) <;> rfl
  value_eq x := by
    change (D.value (fun j => x (.inl (.inr j))) * V.value (fun j => x (.inr j))) *
      W.value (fun j => x (.inl (.inl j))) =
      (W.value (fun j => x (.inl (.inl j))) * D.value (fun j => x (.inl (.inr j)))) *
        V.value (fun j => x (.inr j))
    ac_rfl

def Board.swap (D V : Board K S) : Rename (D.join V) (V.join D) where
  eqv := Equiv.sumComm _ _
  owner_eq := by rintro (x|x) <;> rfl
  value_eq _ := mul_comm _ _

variable [Fintype S] [Fintype I] [Fintype E] (T : I → Board K S) (V : E → Board K S)

abbrev Executes (q : Intervention I E) :=
  Expansion (orders T q.take) (fun u => (orders T (q.put u)).join (orders V (q.core u)))

def Board.orders_eq {x y : I → ℕ} (h : x = y) : Rename (orders T x) (orders T y) :=
  union_equiv (fun j : Σ i, Fin (y i) => T j.1) (Equiv.sigmaCongrRight fun i => finCongr (congrFun h i))

variable {T V}

def Executes.parallel [Fintype J] [DecidableEq J] {q : J → Intervention I E}
    (e : Allocation q) (r : ∀ j, Executes T V (q j)) : Executes T V (Intervention.parallel q) :=
  (Expansion.parallel r).rename (orders_sum T _ e.take).symm fun u =>
    (union_join _ _).trans ((orders_sum T _ (e.put u)).symm.join (orders_sum V _ (e.core u)).symm)

def Executes.takeStep {q : Intervention I E} (r : Executes T V q) (z : I → ℕ) (hz : q.take ≤ z) :
    Expansion (orders T z) (fun j => (orders T (q.next z j)).join (orders V (q.core j))) := by
  let w := fun i => z i - q.take i
  have he : (fun i => q.take i + w i) = z := by
    funext i
    exact Nat.add_sub_of_le (hz i)
  exact (r.keep (orders T w)).rename
    ((orders_add T q.take w).symm.trans (orders_eq T he)) fun j =>
      (rotate _ _ _).trans ((orders_add T w (q.put j)).symm.join (.refl _))

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

variable {K S I J : Type} [Field K] [Fintype I] [Fintype J]

private theorem inverse_slot {X Y Z : Type} (e : X ≃ Y) (j : Y) (s : Z) :
    (Equiv.sigmaCongrLeft (β := fun _ => Z) e).symm ⟨j, s⟩ = ⟨e.symm j, s⟩ := by
  apply (Equiv.sigmaCongrLeft (β := fun _ => Z) e).injective
  rw [Equiv.apply_symm_apply]
  change (⟨j, s⟩ : Σ _ : Y, Z) = ⟨e (e.symm j), s⟩
  rw [Equiv.apply_symm_apply]

private def embedOrdinal (T : I → Board K S) (a : I → ℕ) (i : I)
    (p : Σ _ : Fin (a i), (T i).slot) : (orders T a).slot :=
  ⟨⟨i, p.1⟩, p.2⟩

theorem orders_add_left (T : I → Board K S) (a b : I → ℕ)
    (i : I) (r : Fin (a i)) (s : (T i).slot) :
    (orders_add T a b).symm.eqv (.inl ⟨⟨i, r⟩, s⟩) = ⟨⟨i, Fin.castAdd (b i) r⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => a i + b i) i)
    (inverse_slot (finSumFinEquiv (m := a i) (n := b i)).symm (.inl r) s)

theorem orders_add_right (T : I → Board K S) (a b : I → ℕ)
    (i : I) (r : Fin (b i)) (s : (T i).slot) :
    (orders_add T a b).symm.eqv (.inr ⟨⟨i, r⟩, s⟩) = ⟨⟨i, Fin.natAdd (a i) r⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => a i + b i) i)
    (inverse_slot (finSumFinEquiv (m := a i) (n := b i)).symm (.inr r) s)

theorem orders_sum_slot (T : I → Board K S) (z : J → I → ℕ)
    (e : ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i))
    (j : J) (i : I) (r : Fin (z j i)) (s : (T i).slot) :
    (orders_sum T z e).symm.eqv ⟨j, ⟨⟨i, r⟩, s⟩⟩ = ⟨⟨i, (e i).symm ⟨j, r⟩⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => ∑ j, z j i) i) (inverse_slot (e i) ⟨j, r⟩ s)

theorem orders_split_left (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ)
    (i : I) (r : Fin (z (.inl i))) (s : (T (.inl i)).slot) :
    (orders_split T z).symm.eqv (.inl ⟨⟨i, r⟩, s⟩) = ⟨⟨.inl i, r⟩, s⟩ := rfl

theorem orders_split_right (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ)
    (j : J) (r : Fin (z (.inr j))) (s : (T (.inr j)).slot) :
    (orders_split T z).symm.eqv (.inr ⟨⟨j, r⟩, s⟩) = ⟨⟨.inr j, r⟩, s⟩ := rfl

theorem orders_collect_slot [DecidableEq I] (T : I → Board K S) (g : J → I)
    (hg : Function.Injective g) (z : J → ℕ) (j : J) (r : Fin (z j)) (s : (T (g j)).slot) :
    (orders_collect T g hg z).symm.eqv ⟨⟨j, r⟩, s⟩ =
      ⟨⟨g j, Fin.cast (Routing.Stock.collect_inj hg z j).symm r⟩, s⟩ := rfl

theorem orders_eq_slot (T : I → Board K S) {a b : I → ℕ} (h : a = b)
    (i : I) (r : Fin (a i)) (s : (T i).slot) :
    (orders_eq T h).eqv ⟨⟨i, r⟩, s⟩ = ⟨⟨i, Fin.cast (congrFun h i) r⟩, s⟩ := rfl

theorem union_join_left (T V : I → Board K S) (i : I) (s : (T i).slot) :
    (union_join T V).eqv ⟨i, .inl s⟩ = .inl ⟨i, s⟩ := rfl

theorem union_join_right (T V : I → Board K S) (i : I) (s : (V i).slot) :
    (union_join T V).eqv ⟨i, .inr s⟩ = .inr ⟨i, s⟩ := rfl

variable (D V W : Board K S)

theorem swap_left (s : D.slot) : (swap D V).eqv (.inl s) = .inr s := rfl
theorem swap_right (s : V.slot) : (swap D V).eqv (.inr s) = .inl s := rfl

theorem rotate_left (s : D.slot) : (rotate D V W).eqv (.inl (.inl s)) = .inl (.inr s) := rfl
theorem rotate_middle (s : V.slot) : (rotate D V W).eqv (.inl (.inr s)) = .inr s := rfl
theorem rotate_right (s : W.slot) : (rotate D V W).eqv (.inr s) = .inl (.inl s) := rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing Board Finset

variable {K S S' I I' E J J' : Type} [Field K] [Fintype I] [Fintype I'] [Fintype E]
  [Fintype J] [Fintype J'] {T : I → Board K S} {T' : I' → Board K S'}
  {V : E → Board K S} {s : S} {s' : S'} {u : Finset J} {u' : Finset J'}

structure Silent [Fintype S] (s : S) {q : Intervention I E} (r : Executes T V q)
    (t : q.choice) : Prop where
  take : ∀ i : Pin T s, q.take i.1 = 0
  put : ∀ i : Pin T s, q.put t i.1 = 0
  core : ∀ i : Pin V s, q.core t i.1 = 0
  one : ∀ h x y, r.kernel t s h x y = 1

namespace Pin

abbrev Assignment (z : J → I → ℕ) := ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i)

variable {z : J → I → ℕ} {z' : J' → I' → ℕ}

def Align (e : Pin T s ≃ Pin T' s') (g : ↥u ≃ ↥u') (a : Assignment z) (b : Assignment z') :
    Prop :=
  ∀ (j : ↥u) (i : Pin T s) (r : Fin (z j i.1)) (r' : Fin (z' (g j) (e i).1)),
    r.val = r'.val → ((a i.1).symm ⟨j, r⟩).val = ((b (e i).1).symm ⟨g j, r'⟩).val

def assign (T : I → Board K S) (a : Assignment z) (j : J) (s : S) :
    (orders T (z j)).localPort s → (orders T (fun i => ∑ j, z j i)).localPort s :=
  (orders_sum T z a).symm.local s ∘ component (fun j => orders T (z j)) s j

theorem assign_atCopy (a : Assignment z) (j : J) (i : Pin T s) (r : Fin (z j i.1)) :
    assign T a j s (atCopy i r) = atCopy i ((a i.1).symm ⟨j, r⟩) :=
  Subtype.ext (orders_sum_slot T z a j i.1 r i.2.val)

theorem Align.assign {e : Pin T s ≃ Pin T' s'} {g : ↥u ≃ ↥u'}
    {a : Assignment z} {b : Assignment z'} (h : Align e g a b)
    (ht : Same e (fun i => ∑ j, z j i) (fun i => ∑ j, z' j i))
    (j : ↥u) (hj : Same e (z j) (z' (g j))) (x : (orders T (z j)).localPort s) :
    lift e ht (Pin.assign T a j s x) = Pin.assign T' b (g j) s' (lift e hj x) := by
  obtain ⟨i, r, rfl⟩ := exists_atCopy x
  rw [assign_atCopy, lift_atCopy, lift_atCopy, assign_atCopy]
  exact congrArg (atCopy (e i)) (Fin.ext (h j i r _ rfl))

end Pin

end OAI.LinearAlgebra.MatrixExponent.Protocol
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Finset
variable {J : Type} [Fintype J] (v key : J → ℕ)

def offset (j : J) := ∑ i ∈ univ.filter (fun i => key i < key j), v i

private theorem offset_le (j : J) (A : Finset J) (hA : ∀ i, key i ≤ key j → i ∈ A) :
    offset v key j + v j ≤ ∑ i ∈ A, v i := by
  classical
  let S := univ.filter fun i => key i < key j
  have he : j ∉ S := by simp [S]
  have hs : insert j S ⊆ A := insert_subset (hA j le_rfl)
    (fun i hi => hA i (mem_filter.mp hi).2.le)
  have h := sum_le_sum_of_subset (f := v) hs
  rw [sum_insert he, add_comm] at h
  exact h

def offsetIndex (u : Σ j, Fin (v j)) : Fin (∑ i, v i) :=
  ⟨offset v key u.1 + u.2.val,
    (Nat.add_lt_add_left u.2.isLt _).trans_le (offset_le v key u.1 univ (fun i _ => mem_univ i))⟩

theorem offset_lt {u z : Σ j, Fin (v j)} (h : key u.1 < key z.1) :
    offsetIndex v key u < offsetIndex v key z := by
  have e : offset v key u.1 + v u.1 ≤ offset v key z.1 :=
    offset_le v key _ _ fun i hi => mem_filter.mpr ⟨mem_univ _, hi.trans_lt h⟩
  exact ((Nat.add_lt_add_left u.2.isLt _).trans_le e).trans_le (Nat.le_add_right _ _)

def Ordered : Prop := ∀ i j, v i ≠ 0 → v j ≠ 0 → key i = key j → i = j

def pack (h : Ordered v key) : (Σ j, Fin (v j)) ≃ Fin (∑ i, v i) :=
  Equiv.ofBijective (offsetIndex v key) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hk : key i = key j := by
      rcases lt_trichotomy (key i) (key j) with h | h | h
      · exact ((offset_lt v key (u := ⟨i, x⟩) (z := ⟨j, y⟩) h).ne he).elim
      · exact h
      · exact ((offset_lt v key (u := ⟨j, y⟩) (z := ⟨i, x⟩) h).ne he.symm).elim
    have hij := h i j (Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt))
      (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt)) hk
    subst j
    exact congrArg (fun t : Fin (v i) => (⟨i, t⟩ : Σ j, Fin (v j)))
      (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))))

theorem pack_val (h : Ordered v key) (j : J) (i : Fin (v j)) :
    (pack v key h ⟨j, i⟩).val = offset v key j + i := rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open scoped Classical

variable {G : Type} [Group G] {q : ℕ} {X : Type*}

def shift (a : G) (r : Decor G q) : Decor G q := ⟨r.toRoot.shift a, r.mark⟩

theorem Local.shift {f : Decor G q → X} (h : Local f) (a : G) : Local (f ∘ Decor.shift a) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E.image (· * a), fun r s he hm => hE _ _ ?_ ?_⟩
  · intro x hx y hy
    have hh := he _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
    simp only [Root.see, Root.label, Decor.shift, Root.shift, mul_smul] at hh ⊢
    exact hh
  · intro x hx
    have hh := hm _ (Finset.mem_image_of_mem _ hx)
    simp only [Root.label, Decor.shift, Root.shift, mul_smul] at hh ⊢
    exact hh

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] (H : Finset G) (r : ℕ)

namespace Root

variable {t : ℕ} (w : Fin (2 ^ t) → G)

def first (x : Root G) := Finset.univ.filter fun j : Fin (2 ^ t) =>
  ∀ l, x.see (w l) (w j) = true → j ≤ l

theorem local_first : Local (first w) := by
  have h : Local (fun x : Root G => fun j l => x.see (w l) (w j)) :=
    local_pi fun j => local_pi fun l => local_see _ _
  exact h.map (fun f => Finset.univ.filter fun j => ∀ l, f j l = true → j ≤ l)

theorem first_char (x : Root G) (j : Fin (2 ^ t)) :
    j ∈ x.first w ↔ ∀ l, x.label (w l) = x.label (w j) → j ≤ l := by
  simp only [first, Finset.mem_filter, Finset.mem_univ, true_and, see, decide_eq_true_eq]

theorem first_distinct (x : Root G) : Set.InjOn (fun j => x.label (w j)) (x.first w) :=
  fun _ hi _ hj he => le_antisymm ((first_char _ _ _).mp hi _ he.symm)
    ((first_char _ _ _).mp hj _ he)

theorem first_rep (x : Root G) (j : Fin (2 ^ t)) :
    ∃ i ∈ x.first w, x.label (w i) = x.label (w j) := by
  let u := Finset.univ.filter fun l => x.label (w l) = x.label (w j)
  have hu : u.Nonempty := ⟨j, by simp [u]⟩
  have hj := (Finset.mem_filter.mp (u.min'_mem hu)).2
  exact ⟨u.min' hu, (first_char _ _ _).mpr fun l hl =>
    u.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans hj⟩), hj⟩

end Root

def offsets := H ^ r * (H ^ r)⁻¹

theorem exists_offsets (hH : 1 ∈ H) :
    ∃ t : ℕ, ∃ w : Fin (2 ^ t) → G, Set.range w = offsets H r := by
  let D := offsets H r
  have hD : D.Nonempty := by
    have h := Finset.one_mem_pow (n := r) hH
    exact ⟨_, Finset.mul_mem_mul h (Finset.inv_mem_inv h)⟩
  let _ : Nonempty D := hD.to_subtype
  let f := D.equivFin.toEmbedding.trans (Fin.castLEEmb Nat.lt_two_pow_self.le)
  refine ⟨D.card, fun j => (Function.invFun f j).val, Set.ext fun x => ?_⟩
  exact ⟨fun ⟨_, he⟩ => he ▸ (Function.invFun f _).property,
    fun h => ⟨f ⟨x, h⟩, congrArg Subtype.val (Function.leftInverse_invFun f.injective _)⟩⟩

variable [Fintype I] (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)

omit [Fintype I] in
theorem market_support (i : I) : (market H hH r g hg).support i = ball H r i := by
  ext j
  rw [Market.support, Finset.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact (labels H hH r g hg i t).property
  · intro h
    obtain ⟨t, ht⟩ := (labels H hH r g hg i).surjective ⟨j, h⟩
    exact ⟨t, Finset.mem_univ _, congrArg Subtype.val ht⟩

variable [DecidableEq I]

theorem market_neighbors (i j : I) :
    j ∈ (market H hH r g hg).neighbors i ↔ ∃ a ∈ offsets H r, a • i = j := by
  simp only [Market.neighbors, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    market_support, ball, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, b, hb, he⟩
    exact ⟨b * a⁻¹, Finset.mul_mem_mul hb (Finset.inv_mem_inv ha),
      by rw [mul_smul, ← he, smul_inv_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp ha
    exact ⟨c • i, ⟨c⁻¹, by simpa using hc, by rw [inv_inv]⟩,
      b, hb, by rw [mul_smul, inv_smul_smul]⟩

def marketPorts {t : ℕ} (w : Fin (2 ^ t) → G) (hw : Set.range w = offsets H r) :
    (market (I := I) H hH r g hg).Ports t where
  addr j i := w j • i
  use i := Root.first w ⟨I, i⟩
  distinct i := Root.first_distinct w ⟨I, i⟩
  image i := by
    ext j
    rw [market_neighbors, Finset.mem_image]
    constructor
    · rintro ⟨l, _, he⟩
      exact ⟨w l, Set.ext_iff.mp hw _ |>.mp ⟨l, rfl⟩, he⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := (Set.ext_iff.mp hw _).mpr ha
      exact Root.first_rep w ⟨I, i⟩ l

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G K S : Type} [Group G] [Field K] [Fintype S] [DecidableEq S]
  (A : Finset (Tensor K S)) (H : Finset G) (r : ℕ) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  {t : ℕ} (w : Fin (2 ^ t) → G)

abbrev Mask (N t : ℕ) (A : Finset (Tensor K S)) := Fin (2 ^ t) → Key N A → Key N A → Bool

private def agreeSlots (a b : Board H r) (same : Bool) (names : ↥(H ^ r) → ↥(H ^ r) → Bool) :
    a.1.Req A → b.1.Req A → Prop
  | none, none => same = true
  | some (x, i), some (y, j) => i = j ∧ ∀ s, names (a.2 (x s)) (b.2 (y s)) = true
  | _, _ => False

private def linksAt (a b : Board H r) (use : Prop) (same : Bool)
    (names : ↥(H ^ r) → ↥(H ^ r) → Bool) (x y : Key (H ^ r).card A) : Bool :=
  decide (use ∧ ∃ u v, x = ⟨a.1, u⟩ ∧ y = ⟨b.1, v⟩ ∧ agreeSlots A H r a b same names u v)

def observations (x : Root G) : Mask (H ^ r).card t A := fun j =>
  linksAt A H r (Board.choose H r hH g hg x) (Board.choose H r hH g hg (x.shift (w j)))
    (j ∈ x.first w) (x.see 1 (w j)) (fun u v => x.see u.val⁻¹ (v.val⁻¹ * w j))

theorem local_observations : Root.Local (observations A H r hH g hg w) := by
  apply Root.local_pi
  intro j
  have he : Root.Local (fun x : Root G => fun u v : ↥(H ^ r) => x.see u.val⁻¹ (v.val⁻¹ * w j)) :=
    Root.local_pi fun _ => Root.local_pi fun _ => Root.local_see _ _
  have h := Board.local_choose H r hH g hg
  exact ((h.pair (h.shift (w j))).pair
    ((Root.local_first w).pair ((Root.local_see 1 (w j)).pair he))).map
      fun y => linksAt A H r y.1.1 y.1.2 (j ∈ y.2.1) y.2.2.1 y.2.2.2

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I] (hw : Set.range w = offsets H r)

theorem observations_eq (i : I) :
    observations A H r hH g hg w ⟨I, i⟩ =
      (market H hH r g hg).mask A (marketPorts H r hH g hg w hw) i := by
  let b := market (I := I) H hH r g hg
  let x : Root G := ⟨I, i⟩
  let p := board H hH r g hg i
  funext j l n
  let y := w j • i
  let q := board H hH r g hg y
  let names := fun u v : ↥(H ^ r) => x.see u.val⁻¹ (v.val⁻¹ * w j)
  have he (u : p.1.Req A) (v : q.1.Req A) :
      agreeSlots A H r p q (x.see 1 (w j)) names u v ↔ b.request A i u = b.request A y v := by
    erw [b.request_eq]
    rcases u with _ | ⟨u, k⟩ <;> rcases v with _ | ⟨v, k'⟩
    · simp only [agreeSlots, Root.see, decide_eq_true_eq]
      change 1 • i = y ↔ i = y
      rw [one_smul]
    · rfl
    · rfl
    · simp only [agreeSlots, names, Root.see, decide_eq_true_eq]
      change (k = k' ∧ ∀ s, p.word (u s) • i = (q.word (v s) * w j) • i) ↔
        (k = k' ∧ ∀ s, p.word (u s) • i = q.word (v s) • (w j • i))
      simp only [mul_smul]
  apply Bool.eq_iff_iff.mpr
  simp only [observations, linksAt, Market.mask, decide_eq_true_eq]
  change (j ∈ x.first w ∧ ∃ u v, l = ⟨p.1, u⟩ ∧ n = ⟨q.1, v⟩ ∧
    agreeSlots A H r p q (x.see 1 (w j)) names u v) ↔ _
  simp only [he]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

namespace Atlas
variable (a : Atlas N A M ρ) (m R : ℕ) (s : Shape N)

abbrev Timeline : ℕ → Type 1
  | 0 => ULift (s.Req A → Fin (R + 1))
  | k + 1 => (s.Req A → Fin (R + 1)) × a.Record s m × Timeline k

instance finiteTimeline (k : ℕ) : Finite (a.Timeline m R s k) := by
  have _ : Finite (a.Record s m) := inferInstance
  induction k with
  | zero => unfold Timeline; infer_instance
  | succ k ih => unfold Timeline; infer_instance

def start : (k : ℕ) → a.Timeline m R s k → s.Req A → Fin (R + 1)
  | 0, t => t.down
  | _ + 1, t => t.1

end Atlas

namespace Market

variable (b : Market I N) (a : Atlas N A M ρ) (μ d m R : ℕ)

abbrev Path := Protocol.Branch (b.payload A) (b.decision a μ d m)
abbrev Logset (k : ℕ) := ∀ i, a.Timeline m R (b.code i) k

def initialLog {k : ℕ} (x : b.Logset a m R k) (i : I) (j : (b.code i).Req A) :=
  (a.start m R _ k (x i) j).val

def checkedLog : (k : ℕ) → b.Logset a m R k → Prop
  | 0, _ => True
  | k + 1, x =>
    let y := fun i => (x i).2.2
    b.Checks a μ d m (b.initialLog a m R x) (fun i => (x i).2.1) (b.initialLog a m R y) ∧
      checkedLog k y

def project (z : b.Request A → ℕ) (i : I) (j : (b.code i).Req A) : Fin (R + 1) :=
  ⟨min (b.localStock A z i j) R, Nat.lt_succ_of_le (min_le_right _ _)⟩

def encodeLog : (k : ℕ) → (z : b.Request A → ℕ) → b.Path a μ d m k z → b.Logset a m R k
  | 0, z, _ => fun i => ⟨b.project R z i⟩
  | k + 1, z, u => fun i =>
    (b.project R z i, b.record a (b.stockPrice (M := M) μ d z) m u.1 i,
      encodeLog k (b.after a μ d m z u.1) u.2 i)

theorem encodeLog_injective (k : ℕ) (z : b.Request A → ℕ) :
    Function.Injective (b.encodeLog a μ d m R k z) := by
  induction k generalizing z with
  | zero => exact fun u v _ => Subsingleton.elim (α := Unit) u v
  | succ k ih =>
    rintro ⟨u, v⟩ ⟨u', v'⟩ he
    have hu : u = u' := b.record_injective a (b.stockPrice (M := M) μ d z) m
      (funext fun i => congrArg (fun x => x.2.1) (congrFun he i))
    subst u'
    have hv : v = v' := ih _ (funext fun i => congrArg (fun x => x.2.2) (congrFun he i))
    rw [hv]

variable [Nonempty S]

def rateBound := N * (2 * a.capacity * m) + 1

theorem encodeLog_spec (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
    (x : b.Logset a m R k) :
    (b.initialLog a m R x = b.localStock A z ∧ b.checkedLog a μ d m R k x) ↔
      ∃ u, b.encodeLog a μ d m R k z u = x := by
  have init (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
      (u : b.Path a μ d m k z) :
      b.initialLog a m R (b.encodeLog a μ d m R k z u) = b.localStock A z := by
    funext i j
    have h : b.localStock A z i j ≤ R := (Nat.le_add_right _ _).trans (hz _)
    cases k <;> exact min_eq_left h
  induction k generalizing z with
  | zero =>
    constructor
    · rintro ⟨hx, _⟩
      refine ⟨(), funext fun i => ULift.ext (funext fun j => Fin.ext ?_)⟩
      exact congrFun (congrFun ((init _ z hz ()).trans hx.symm) i) j
    · rintro ⟨u, rfl⟩
      exact ⟨init _ _ hz u, trivial⟩
  | succ k ih =>
    have hb (u : (b.decision a μ d m z).choice) (i) :
        b.after a μ d m z u i + k * rateBound a m ≤ R := by
      have ht := b.after_bound a μ d m room hm hd z u i
      have hh := hz i
      rw [Nat.succ_mul] at hh
      unfold rateBound at hh ⊢
      omega
    constructor
    · rintro ⟨hx, hs, ht⟩
      rw [hx, b.checks_iff] at hs
      obtain ⟨u, ⟨hu, hu'⟩, _⟩ := hs
      obtain ⟨v, hv⟩ := (ih _ (hb u) _).mp ⟨hu', ht⟩
      let j : b.Path a μ d m (k + 1) z := ⟨u, v⟩
      refine ⟨j, funext fun i => Prod.ext ?_ (Prod.ext (congrFun hu i) (congrFun hv i))⟩
      exact funext fun y => Fin.ext (congrFun (congrFun ((init _ z hz j).trans hx.symm) i) y)
    · rintro ⟨u, rfl⟩
      have ht := (ih _ (hb u.1) _).mpr ⟨u.2, rfl⟩
      refine ⟨init _ _ hz u, ?_, ht.2⟩
      rw [init _ _ hz u, b.checks_iff]
      exact ⟨u.1, ⟨rfl, ht.1⟩, fun _ h => b.record_injective a _ m h.1⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral Finset
open scoped Classical

variable {I S K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype S] [DecidableEq S]
  {N t M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N}

namespace Ports

variable (g : b.Ports t)

def key (x i : I) : ℕ := ∑ j ∈ g.use x, if g.addr j x = i then j.val else 0

theorem key_addr (x : I) (j : Fin (2 ^ t)) (hj : j ∈ g.use x) :
    g.key x (g.addr j x) = j.val := by
  unfold key
  rw [sum_eq_single j]
  · simp
  · intro k hk hne
    exact ite_eq_right (fun he => hne (g.distinct x hk hj he))
  · exact fun h => (h hj).elim

theorem key_inj (x : I) : Set.InjOn (g.key x) (b.neighbors x) := by
  rw [← g.image]
  intro i hi j hj hk
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  rw [key_addr _ _ _ hu, key_addr _ _ _ hv] at hk
  rw [Fin.ext hk]

end Ports

variable (b) (a : Atlas N A M ρ) (p : b.Request A → ℝ) (m : ℕ)

theorem core_owner (j : b.active a p) (h : (b.localMove a p m j).choice) (e : b.Edge)
    (he : (b.localMove a p m j).core h e ≠ 0) : j.val = e.1 := by
  obtain ⟨i, hi⟩ := (b.moveAt a p j).trade_edge _ _ _ _ _ he
  rcases i with x | y
  · contradiction
  · exact congrArg Sigma.fst (Sum.inr.inj hi)

variable [Nonempty S] (g : b.Ports t)

def position (x : b.Request A) (j : b.active a p) : ℕ := g.key (b.home A x) j

theorem ordered (x : b.Request A) (v : b.active a p → ℕ)
    (hv : ∀ j, v j ≠ 0 → (b.localMove a p m j).affects x) :
    Ordered v (b.position a p g x) := by
  have hn (j : b.active a p) (hj : v j ≠ 0) : j.val ∈ b.neighbors (b.home A x) := by
    obtain ⟨k, hk⟩ := (b.moveAt a p j).flex_support _ _ _ (hv j hj)
    refine mem_biUnion.mpr ⟨b.home A x, mem_map.mpr ⟨_, mem_univ _, b.origin _⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, b.home_mem A _ _ _ hk⟩
  exact fun i j hi hj he => Subtype.ext (g.key_inj _ (hn i hi) (hn j hj) he)

def allocation : Protocol.Allocation (b.localMove a p m) where
  take x := (pack (fun j => (b.localMove a p m j).take x) (b.position a p g x)
    (b.ordered a p m g x _ (fun _ h => .inl h))).symm
  put h x := (pack (fun j => (b.localMove a p m j).put (h j) x) (b.position a p g x)
    (b.ordered a p m g x _ (fun _ e => .inr ⟨_, e⟩))).symm
  core h e := (pack (fun j => (b.localMove a p m j).core (h j) e) (fun _ => 0)
    (fun i j hi hj _ => Subtype.ext
      ((b.core_owner a p m i _ _ hi).trans (b.core_owner a p m j _ _ hj).symm))).symm

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical
variable {K S I : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {N t : ℕ} (A : Finset (Tensor K S)) (d M : ℕ)

namespace Shape
variable (s : Shape N) (x : s.Req A)

def priceCap := if x = none then d else M

def route : s.2.edges → ℕ :=
  if h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x) then h.choose else 0

theorem route_spec (h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x)) :
    (∑ e, s.route A d M x e) ≤ s.priceCap A d M x ∧
    s.2.tensor A (.inl x) ≤ Stock.bundle (s.2.wire K) (s.route A d M x) := by
  rw [route, dite_eq_left h]
  exact h.choose_spec

end Shape

namespace Market
variable (b : Market I N)

omit [Fintype I] [DecidableEq I] in
theorem local_route (h : b.ready A d) (hc : UniformCap N A M)
    (i : I) (x : (b.code i).Req A) :
    (b.shape i).Direct K ((b.shape i).tensor A (.inl x)) ((b.code i).priceCap A d M x) := by
  cases x with
  | none => exact h i
  | some u => exact hc (b.code i) (.inl (some u))

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem priceCap_eq (i : I) (x : (b.code i).Req A) :
    ((b.code i).priceCap A d M x : ℝ) = b.cap A d M (b.request A i x) := by
  rcases x with _ | ⟨z, j⟩ <;> rfl

variable [Nonempty S] (g : b.Ports t)

abbrev Source := Σ i, (b.code i).Req A

def requestOf (u : b.Source A) := b.request A u.1 u.2

def earliest (x : b.Request A) (u : b.Source A) : Prop :=
  b.requestOf A u = x ∧ ∀ v : b.Source A, b.requestOf A v = x →
    g.key (b.home A x) u.1 ≤ g.key (b.home A x) v.1

theorem depot_exists (x : b.Request A) : ∃! u, b.earliest A g x u := by
  let key (u : b.Source A) := g.key (b.home A x) u.1
  let P (n : ℕ) := ∃ u : b.Source A, b.requestOf A u = x ∧ key u = n
  have h : ∃ n, P n := by
    obtain ⟨i, j, h⟩ := b.request_surj A x
    exact ⟨_, ⟨i, j⟩, h, rfl⟩
  obtain ⟨u, hu, hk⟩ := Nat.find_spec h
  have min' (v : b.Source A) (hv : b.requestOf A v = x) : key u ≤ key v :=
    hk.le.trans (Nat.find_min' h ⟨v, hv, rfl⟩)
  refine ⟨u, ⟨hu, min'⟩, fun v hv => ?_⟩
  have hn (w : b.Source A) (hw : b.requestOf A w = x) : w.1 ∈ b.neighbors (b.home A x) := by
    refine mem_biUnion.mpr ⟨b.home A x, mem_map.mpr ⟨_, mem_univ _, b.origin _⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, b.home_mem A _ (.inl w.2) _ (congrArg Sum.inl hw)⟩
  have he := g.key_inj _ (hn v hv.1) (hn u hu) (le_antisymm (hv.2 u hu) (min' v hv.1))
  rcases u with ⟨i, u⟩
  rcases v with ⟨j, v⟩
  change j = i at he
  subst j
  have e : b.assign A i (.inl v) = b.assign A i (.inl u) := congrArg Sum.inl (hv.1.trans hu.symm)
  rw [Sum.inl.inj (b.assign_injective A i e)]

def depot (x : b.Request A) := (b.depot_exists A g x).exists.choose

theorem depot_spec (x : b.Request A) : b.earliest A g x (b.depot A g x) :=
  (b.depot_exists A g x).exists.choose_spec

theorem depot_iff (u : b.Source A) :
    b.depot A g (b.requestOf A u) = u ↔
      ∀ j ∈ b.neighbors u.1, ∀ v, b.request A j v = b.requestOf A u →
        g.key (b.home A (b.requestOf A u)) u.1 ≤ g.key (b.home A (b.requestOf A u)) j := by
  constructor
  · intro h j _ v hv
    have he := (b.depot_spec A g (b.requestOf A u)).2 ⟨j, v⟩ hv
    rwa [h] at he
  · intro h
    refine (b.depot_exists A g _).unique (b.depot_spec A g _) ⟨rfl, fun v hv => ?_⟩
    exact h _ (b.overlap_neighbor A _ _ _ _ hv.symm) _ hv

def tally (x : b.Request A) : b.Edge → ℕ :=
  let u := b.depot A g x
  Stock.collect (fun e => ⟨u.1, e⟩) ((b.code u.1).route A d M u.2)

theorem tally_cost (h : b.ready A d) (hc : UniformCap N A M) (x : b.Request A) :
    (∑ e, b.tally A d M g x e : ℕ) ≤ b.cap A d M x := by
  let u := b.depot A g x
  have he := ((b.code u.1).route_spec A d M u.2 (b.local_route A d M h hc u.1 u.2)).1
  change (↑(∑ e, Stock.collect (fun t => (⟨u.1, t⟩ : b.Edge)) ((b.code u.1).route A d M u.2) e) : ℝ) ≤ _
  rw [show (∑ e, Stock.collect _ _ e) = ∑ e, (b.code u.1).route A d M u.2 e
    from sum_fiberwise _ _ _]
  exact (Nat.cast_le.mpr he).trans_eq ((b.priceCap_eq A d M u.1 u.2).trans
    (congrArg _ (b.depot_spec A g x).1))

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise
variable {G K S : Type} [Group G] [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {H : Finset G} {r t : ℕ} (w : Fin (2 ^ t) → G)

namespace Root

def index (a b : G) (x : Root G) : ℕ :=
  ∑ i ∈ first w (x.shift a), if x.see (w i * a) b then i.val else 0

theorem index_local (a b : G) : Local (index w a b) := by
  have h : Local (fun x : Root G => fun j => x.see (w j * a) b) :=
    local_pi (fun j => local_see _ _)
  exact (((local_first w).shift a).pair h).map
    (fun y => ∑ i ∈ y.1, if y.2 i then i.val else 0)

end Root

variable (A : Finset (Tensor K S))

def Board.home (b : Board H r) : b.1.Req A → G
  | none => 1
  | some (z, _) => b.word (z (Classical.arbitrary S))

variable (H) (hH : 1 ∈ H) (r) (g : G) (hg : g ∈ H ^ r)

def keys (x : Root G) (j : Fin (2 ^ t)) (u : Key (H ^ r).card A) : ℕ :=
  let b := Board.choose H r hH g hg x
  if h : u.1 = b.1 then x.index w (b.home A (h ▸ u.2)) (w j) else 0

omit [DecidableEq S] in
theorem local_keys : Root.Local (keys H r w A hH g hg) := by
  have h : Root.Local (fun x : Root G => fun (b : Board H r) (v : b.1.Req A) (j : Fin (2 ^ t)) =>
      x.index w (b.home A v) (w j)) :=
    Root.local_pi fun _ => Root.local_pi fun _ => Root.local_pi fun _ => Root.index_local _ _ _
  exact ((Board.local_choose H r hH g hg).pair h).map
    (fun y j (u : Key (H ^ r).card A) => if h : u.1 = y.1.1 then y.2 y.1 (h ▸ u.2) j else 0)

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I] (hw : Set.range w = offsets H r)

theorem index_eq (i : I) (a b : G) :
    Root.index w a b ⟨I, i⟩ = (marketPorts H r hH g hg w hw).key (a • i) (b • i) := by
  unfold Root.index Market.Ports.key
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Root.see, decide_eq_true_eq]
  change (if (w j * a) • i = b • i then j.val else 0) = _
  simp only [mul_smul, marketPorts]
  congr

omit [DecidableEq S] in
theorem keys_eq (i : I) (j : Fin (2 ^ t)) (u : ((market H hH r g hg).code i).Req A) :
    let b := market H hH r g hg
    keys H r w A hH g hg ⟨I, i⟩ j ⟨b.code i, u⟩ =
      (marketPorts H r hH g hg w hw).key (b.home A (b.request A i u)) (w j • i) := by
  let b := market (I := I) H hH r g hg
  let x := board H hH r g hg i
  have he : x.home A u • i = b.home A (b.request A i u) := by
    rcases u with _ | ⟨z, k⟩
    · exact one_smul _ _
    · rfl
  dsimp only [keys]
  rw [dite_eq_left (show b.code i = x.1 from rfl)]
  exact (index_eq H r w hH g hg hw i (x.home A u) (w j)).trans
    (congrArg (fun y => (marketPorts H r hH g hg w hw).key y (w j • i)) he)

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Transport Classical

variable {F E : Type} [Field F] {h p W z : ℕ}

abbrev End (m : E → ℕ) := Σ _ : (Σ e, Fin (m e)), Bool

abbrev Links (F : Type) [Field F] [Fintype E] (src dst : E → Site h) (m : E → ℕ) :=
  Board.orders (fun e => Board.link F (src e) (dst e)) m

abbrev Demand (F : Type) [Field F] (σ : Coloring.B h → Coloring.B h) (W : ℕ) :=
  Links F id (Routing.inflate h σ) (fun _ => W)

def opposite {m : E → ℕ} (i : End m) : End m := ⟨i.1, !i.2⟩

structure Placement (src dst : E → Site h) (m : E → ℕ)
    (g : Port h p → ℕ) (a : Orders h p) where
  embed : End m ↪ Port h p
  owner : ∀ i, (embed i).1 = if i.2 then dst i.1.1 else src i.1.1
  cmd : ∀ i, a (embed i) = (true, i.2, embed (opposite i))
  cover : ∀ i ∈ Enabled a, ∃ j, embed j = i
  group : ∀ i, g (embed (opposite i)) = g (embed i)

def Padded (a : Orders h p) (c : Site h → Channels p (2 ^ z)) : Prop :=
  ∀ i ∉ Enabled a, ∀ t, c i.1 (i.2, t) = false

def outside (σ : Coloring.B h → Coloring.B h) (W : ℕ) (x y : Site h → Data W (2 ^ z)) :
    Lines z (End (fun _ : Site h => W)) :=
  fun i t => if i.2 then y (Routing.inflate h σ i.1.1) (i.1.2, t) else x i.1.1 (i.1.2, t)

def Placement.inside {src dst : E → Site h} {m : E → ℕ} {g : Port h p → ℕ} {a : Orders h p}
    (P : Placement src dst m g a) (c : Site h → Channels p (2 ^ z)) : Lines z (End m) :=
  fun i t => c (P.embed i).1 ((P.embed i).2, t)

structure Wiring (S : NetworkModel F h p W (2 ^ z)) (C : ℕ) (σ : Equiv.Perm (Coloring.B h)) where
  E : Type
  I : Type
  [finiteE : Fintype E]
  [finiteI : Fintype I]
  src : E → Site h
  dst : E → Site h
  m : I → E → ℕ
  proc : (Demand F σ W).Expansion (fun j => Links F src dst (m j))
  choose : I ↪ S.selector.obj
  place : ∀ j, Placement src dst (m j) S.group (commands (S.dispatch (σ, choose j)))
  cost : ∀ j, 2 * (∑ e, m j e) ≤ C * W * 2 ^ h
  agrees : ∀ j x y c, Padded (commands (S.dispatch (σ, choose j))) c → ∀ i,
    S.kernel ((S.dispatch (σ, choose j)) i).1 (x i) (y i) (c i) =
      proc.kernel j i z ((Demand F σ W).view i (outside σ W x y))
        ((Links F src dst (m j)).view i ((place j).inside c))
  invalid : ∀ t x y c, S.value (S.dispatch (σ, t)) x y c ≠ 0 →
    (∃ j, choose j = t) ∧ Padded (commands (S.dispatch (σ, t))) c

instance proofInstance031_3 : ProjectionType (@Wiring.finiteE) := @Wiring.finiteE
instance proofInstance031_4 : ProjectionType (@Wiring.finiteI) := @Wiring.finiteI

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Transport

variable {F E : Type} [Field F] {h p z W C : ℕ} {src dst : E → Site h} {m : E → ℕ}
variable {g : Port h p → ℕ} {a : Orders h p}

private theorem sum_embed {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J) (f : J → F)
    (he : ∀ j, f j ≠ 0 → ∃ i, e i = j) : ∑ j, f j = ∑ i, f (e i) := by
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
  by_contra h
  obtain ⟨i, rfl⟩ := he j h
  exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ _))

private theorem links_eval [Fintype E] (x : Lines z (End m)) :
    (Links F src dst m).eval z x =
      if ∀ j, x ⟨j, false⟩ = x ⟨j, true⟩ then 1 else 0 := by
  change (∏ t, ∏ j : Σ e, Fin (m e), if x ⟨j, false⟩ t = x ⟨j, true⟩ t then 1 else 0) = _
  simp only [Finset.prod_boole, Finset.mem_univ, forall_const]
  congr 1
  exact propext ⟨fun e j => funext (fun t => e t j), fun e t j => congrFun (e j) t⟩

private theorem demand_eval (σ : Coloring.B h → Coloring.B h) (x y : Site h → Data W (2 ^ z)) :
    (Demand F σ W).eval z (outside σ W x y) =
      if ∀ i, x i = y (Routing.inflate h σ i) then 1 else 0 := by
  rw [links_eval]
  congr 1
  apply propext
  constructor
  · intro he i
    funext ⟨j, t⟩
    exact congrFun (he ⟨i, j⟩) t
  · intro he j
    funext t
    exact congrFun (he j.1) (j.2, t)

namespace Placement

variable (P : Placement src dst m g a)

private theorem enabled (i : End m) : P.embed i ∈ Enabled a := by simp [Enabled, P.cmd]

theorem valid (P : Placement src dst m g a) : Valid g a := by
  intro j hj
  obtain ⟨i, rfl⟩ := P.cover j hj
  have he : opposite (opposite i) = i := by rcases i with ⟨k, b⟩; simp [opposite]
  simp only [P.cmd, he]
  exact ⟨P.enabled _, trivial, rfl, P.group i⟩

theorem count [Fintype E] (P : Placement src dst m g a) :
    (Enabled a).card = 2 * (∑ e, m e) := by
  have he : Enabled a = Finset.univ.map P.embed := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨P.cover i, by rintro ⟨k, rfl⟩; exact P.enabled k⟩
  rw [he, Finset.card_map, Finset.card_univ]
  simp [End, Fintype.card_sigma, mul_comm]

private theorem agrees [Fintype E] (c : Site h → Channels p (2 ^ z)) :
    (Links F src dst m).eval z (P.inside c) = if Joins a c then 1 else 0 := by
  rw [links_eval]
  congr 1
  apply propext
  constructor
  · intro he j hj
    obtain ⟨⟨k, b⟩, rfl⟩ := P.cover j hj
    rw [P.cmd]
    cases b
    · exact congrFun (he k)
    · exact congrFun (he k).symm
  · intro he j
    have h := he _ (P.enabled ⟨j, false⟩)
    rw [P.cmd] at h
    exact funext h

private def fill (u : Lines z (End m)) : Site h → Channels p (2 ^ z) :=
  fun i ⟨k, t⟩ => if hi : (i, k) ∈ Enabled a then u (P.cover _ hi).choose t else false

private theorem fill_padded (u : Lines z (End m)) : Padded a (P.fill u) := by
  rintro ⟨i, k⟩ hi t
  simp [fill, hi]

private theorem inside_fill : Function.LeftInverse (P.inside (z := z)) P.fill := by
  intro u
  funext i t
  have hi := P.enabled i
  simp only [inside, fill, Prod.mk.eta, dite_eq_left hi]
  rw [P.embed.injective (P.cover _ hi).choose_spec]

private theorem fill_inside (c : Site h → Channels p (2 ^ z)) (hc : Padded a c) :
    P.fill (P.inside c) = c := by
  funext i ⟨k, t⟩
  unfold fill
  dsimp only
  split
  · rename_i hi
    unfold inside
    rw [(P.cover _ hi).choose_spec]
  · rename_i hi
    exact (hc (i, k) hi t).symm

end Placement

variable {S : NetworkModel F h p W (2 ^ z)} {σ : Equiv.Perm (Coloring.B h)}

private theorem Wiring.term (q : Wiring S C σ) (j : q.I) (x y : Site h → Data W (2 ^ z)) :
    let v := S.dispatch (σ, q.choose j)
    let V := Links F q.src q.dst (q.m j)
    (∑ c : Site h → Channels p (2 ^ z), S.value v x y c * (if Joins (commands v) c then 1 else 0)) =
      ∑ u, Board.Kernel.prod (Demand F σ W) V (q.proc.kernel j) z (outside σ W x y) u * V.eval z u := by
  let P := q.place j
  let e : Lines z (Links F q.src q.dst (q.m j)).slot ↪ (Site h → Channels p (2 ^ z)) :=
    ⟨P.fill, P.inside_fill.injective⟩
  dsimp only
  rw [sum_embed e]
  · apply Finset.sum_congr rfl
    intro u _
    have hp := P.fill_padded (z := z) u
    change S.value _ x y (P.fill u) * (if Joins _ (P.fill u) then 1 else 0) = _
    rw [← P.agrees (F := F), P.inside_fill u]
    congr 1
    unfold NetworkModel.value Board.Kernel.prod
    apply Finset.prod_congr rfl
    intro i _
    rw [q.agrees j x y _ hp, P.inside_fill u]
  · intro c hc
    have hp := (q.invalid (q.choose j) x y c (left_ne_zero_of_mul hc)).2
    exact ⟨P.inside c, P.fill_inside c hp⟩

theorem system_correct (hw : ∀ σ, Nonempty (Wiring S C σ)) : S.Correct C := by
  intro σ x y
  obtain ⟨q⟩ := hw σ
  constructor
  · intro t c _ hn
    obtain ⟨⟨j, rfl⟩, _⟩ := q.invalid t x y c hn
    exact ⟨(q.place j).valid, (q.place j).count.le.trans (q.cost j)⟩
  let e := q.choose.trans S.selector.code.toEmbedding
  rw [← demand_eval (F := F) σ x y, q.proc.identity z (outside σ W x y)]
  symm
  rw [sum_embed e]
  · apply Finset.sum_congr rfl
    intro j _
    change (∑ c : Site h → Channels p (2 ^ z),
      let v := S.dispatch (σ, S.selector.code.symm (S.selector.code (q.choose j)))
      S.value v x y c * (if Joins (commands v) c then 1 else 0)) = _
    rw [Equiv.symm_apply_apply]
    exact q.term j x y
  · intro t ht
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨⟨j, hj⟩, _⟩ := q.invalid _ x y c (left_ne_zero_of_mul hc)
    exact ⟨j, S.selector.code.eq_symm_apply.mp hj⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Coloring Protocol Install Classical

abbrev Profile (F : Type) (p W : ℕ) := Protocol.Frame F (Fin W ⊕ Fin W) (B p)

variable {F : Type} {p W : ℕ}

def Profile.apply (f : Profile F p W) (z : ℕ) (x y : Data W (2 ^ z)) (c : Channels p (2 ^ z)) : F :=
  f z (Sum.elim (Function.curry x) (Function.curry y)) (Function.curry c)

variable [Field F]

def Profile.mask (f : Profile F p W) (valid : Bool) (active : B p → Bool) : Profile F p W :=
  fun z x c => if valid = true ∧ ∀ j, active j ≠ true → ∀ i, c j i = false then f z x c else 0

theorem Profile.mask_fast {f : Profile F p W} (hf : Frame.Fast f) (valid : Bool) (active : B p → Bool) :
    Frame.Fast (f.mask valid active) := by
  let k (_ : Fin W ⊕ Fin W → Bool) (c : B p → Bool) : F :=
    if valid = true ∧ ∀ j, active j ≠ true → c j = false then 1 else 0
  have eq : f.mask valid active = fun z x c => Frame.diagonal k z x c * f z x c := by
    funext z x c
    simp only [Profile.mask, Frame.diagonal, k, Finset.prod_boole, Finset.mem_univ, forall_const,
      ite_mul, one_mul, zero_mul]
    congr 1
    exact propext ⟨fun h i => ⟨h.1, fun j hj => h.2 j hj i⟩,
      fun h => ⟨(h 0).1, fun j hj i => (h i).2 j hj⟩⟩
  rw [eq]
  exact (Frame.fast_diagonal k).mul hf

private abbrev dataPins (p W z : ℕ) :=
  (Fin W × Fin (2 ^ z)) ⊕ (Fin W × Fin (2 ^ z)) ⊕ (B p × Fin (2 ^ z))

private theorem apply_weight (f : Profile F p W) (z m : ℕ) (hf : Weight F (Frame.weight f z) m) :
    Weight F (fun x : dataPins p W z → Bool => f.apply z (x ∘ Sum.inl)
      (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))) m := by
  let e : ((Fin W ⊕ Fin W) ⊕ B p) × Fin (2 ^ z) ≃ dataPins p W z :=
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumProdDistrib _ _ _).sumCongr (.refl _))).trans (Equiv.sumAssoc _ _ _)
  convert hf.rename e using 1
  funext x
  unfold Profile.apply Frame.weight
  congr 1
  funext i j
  cases i <;> rfl

private theorem absorb (C z : ℕ) : C * Binary.scale z ≤ 2 ^ z * (100 + z) ^ (C + 3) := by
  rw [Binary.scale, mul_left_comm, pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

theorem profile_weight {l : ℕ} (f : B l → Profile F p W) (hf : ∀ i, Frame.Fast (f i)) :
    ∃ D : ℕ, ∀ z, Weight F (fun x : KernelPins (.addr l) p W (2 ^ z) → Bool =>
      (f ((Format.addr l).code.symm (x ∘ Sum.inl))).apply z (fun i => x (.inr (.inl i)))
        (fun i => x (.inr (.inr (.inl i)))) (fun i => x (.inr (.inr (.inr i)))))
      (2 ^ z * (100 + z) ^ D) := by
  choose c hc using hf
  let M := Finset.univ.sup c
  let C := Weight.switchCost l * (W + W + 2 ^ p + M + 1)
  refine ⟨C + 3, fun z => ?_⟩
  let g (y : (Format.addr l).pins → Bool) := f ((Format.addr l).code.symm y)
  have hw (y) : Weight F (Frame.weight (g y) z) (M * Binary.scale z) :=
    (hc _ z).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ _)))
  have net := Weight.switch _ (fun y => apply_weight (g y) z _ (hw y))
  apply net.mono
  refine le_trans ?_ (absorb C z)
  have hz : 2 ^ z ≤ Binary.scale z := Nat.le_mul_of_pos_right _ (by positivity)
  have pos := Nat.two_pow_pos z
  have hd : Fintype.card (dataPins p W z) ≤ (W + W + 2 ^ p) * Binary.scale z := by
    simp only [dataPins, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← add_mul, add_assoc]
    exact Nat.mul_le_mul_left _ hz
  unfold C
  rw [show Fintype.card (Format.addr l).pins = l from Format.width_addr l, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul, add_mul, one_mul]
  omega

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Coloring

abbrev raw (I : Type) [Fintype I] : Format := ⟨I → Bool, I, .refl _⟩
abbrev Packet (h W z : ℕ) := Format.vec (h + 1) (raw (Fin W × Fin z))
abbrev Buffer (h p z : ℕ) := Format.vec (h + 1) (raw (B p × Fin z))
abbrev input (h n : ℕ) := Tagged.inputs h (word n)
abbrev Exterior (h W z : ℕ) :=
  Format.pair .bit (.pair (Perm h) (.pair (Packet h W z) (Packet h W z)))

variable {F : Type} [Field F] {h n p W z : ℕ}

open Classical in
def Prepared (F : Type) [Field F] (f : Val (input h n) → (Exterior h W z).obj) : Prop :=
  ∀ x, let y := f x
    (y.1 = true → Function.Bijective y.2.1) ∧
    Tagged.tag F h (word n) x () =
      if y.1 = true ∧ ∀ i, y.2.2.1 i = y.2.2.2 (Routing.inflate h y.2.1 i) then 1 else 0

abbrev NetworkModel.latent (S : NetworkModel F h p W z) :=
  Format.pair (raw S.selector.pins) (Buffer h p z)

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

open Coloring

theorem table (F I K J : Type) [Field F] [Fintype I] [Fintype J] [Fintype K] (n : ℕ)
    (hi : Fintype.card I = 2 ^ n) (hk : Fintype.card K = n)
    (f : (K → Bool) → J → Bool) :
    BNet F (fun (x : I × K → Bool) (z : I × J) => f (fun k => x (z.1, k)) z.2)
      (100000 * 2 ^ n * (1 + n) ^ 3 * (1 + Fintype.card J)) := by
  classical
  let i : B n ≃ I := Fintype.equivOfCardEq (by simp [hi])
  let k : slots (word n) ≃ K := Fintype.equivOfCardEq (by simp [hk])
  let fill (x : I × K → Bool) (z : J × (B n ⊕ (B n × slots (word n)))) :=
    Sum.elim (fun l => f ((Control.decode n).symm l ∘ k.symm) z.1)
      (fun p => x (i p.1, k p.2)) z.2
  have dep : Depends fill 1 := by
    rintro ⟨j, l | ⟨l, b⟩⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨{(i l, k b)}, by simp, fun _ _ e => e _ (by simp)⟩
  let e := (Equiv.prodComm J (B n)).trans (i.prodCongr (.refl J))
  have net := ((dep.bnet F).comp ((Control.read_net F n).copies J)).rename (.refl _) e
  convert net.mono (n := 100000 * 2 ^ n * (1 + n) ^ 3 * (1 + Fintype.card J)) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_slots, wd_word,
      hi, hk, localCost]
    ring_nf
    omega) using 1
  funext x ⟨l, j⟩
  change f (fun t => x (l, t)) j =
    f ((Control.decode n).symm (Control.decode n (fun r => x (i (i.symm l), k r))) ∘ k.symm) j
  simp [Function.comp_def]

end OAI.LinearAlgebra.MatrixExponent.Install.BNet
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport

open Coloring Install

variable {F : Type} [Field F] {m n : ℕ}

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact .empty
  | pair a b ih hj =>
    change Net F .unit (.pair a b) _ (wd a + wd b)
    simpa only [one_mul] using (ih.par hj).pre (Rewire.unit' .unit)

private theorem project {a b c : Wire}
    {f : Val (.pair a b) → F} {g : Val (.pair a b) → Val c}
    (hf : Net F (.pair a b) .unit (fun x _ => f x) m) (hg : DNet F (.pair a b) c g n) :
    ∃ v ≤ wd a + 2 * wd b + m + n,
      Net F a c (fun x y => ∑ z : Val b, if g (x, z) = y then f (x, z) else 0) v := by
  obtain ⟨u, hu, H⟩ := DNet.dup F (.pair a b)
  obtain ⟨w, hw, G⟩ := hg
  have h := (H.comp (G.par hf)).post (.unit' c)
  have ht := ((h.par (free (F := F) b)).pre (.unit' _)).trace
  refine ⟨u + (w + m) + wd b, by simp only [wd] at hu; omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_one] using ht

def Weighted (F : Type) [Field F] (A : Format) (f : A.obj → F) (m : ℕ) : Prop :=
  Weight F (f ∘ A.code.symm) m

theorem Weighted.pre {A D : Format} {f : A.obj → D.obj} {g : D.obj → F}
    (hg : Weighted F D g n) (hf : Circuit F A D f m) : Weighted F A (g ∘ f) (m + n) := by
  simpa only [Weighted, Function.comp_def, Equiv.symm_apply_apply] using BNet.weight hf hg

private noncomputable def names (I : Type) [Fintype I] : I ≃ slots (word (Fintype.card I)) :=
  Fintype.equivOfCardEq (by simp)

open Classical in
theorem emit (G : Grid) {h t s : ℕ} (L : Format) [Fintype L.obj]
    {f : Val (input h t) × L.obj → F} {g : Val (input h t) × L.obj → G.Ports → Bool}
    (hf : Weighted F (.pair (.wire (input h t)) L) f m)
    (hg : Circuit F (.pair (.wire (input h t)) L) (raw G.Ports) g n)
    (hv : ∀ x z, f (x, z) ≠ 0 → G.Valid s (g (x, z)))
    (he : ∀ x, Tagged.tag F h (word t) x () = ∑ z, f (x, z) * G.close F (g (x, z))) :
    ∃ v ≤ wd (input h t) + 2 * L.width + m + n, G.Open F h t v s := by
  let a := input h t
  let b := word L.width
  let c := word (Fintype.card G.Ports)
  let i : L.pins ≃ slots b := names L.pins
  let j : G.Ports ≃ slots c := names G.Ports
  let e : Val b ≃ L.obj :=
    ((bits b).trans (Equiv.arrowCongr i.symm (.refl _))).trans L.code.symm
  let out (x : Val (.pair a b)) := (bits c).symm (g (x.1, e x.2) ∘ j.symm)
  have ho (x : Val (.pair a b)) : bits c (out x) ∘ j = g (x.1, e x.2) := by
    simp [out, Function.comp_def]
  let d := (Equiv.refl (slots a)).sumCongr i
  have eqn (x : Val (.pair a b)) :
      (Format.pair (.wire a) L).code.symm (bits (.pair a b) x ∘ d) = (x.1, e x.2) := by
    apply Prod.ext
    · exact (bits a).symm_apply_apply x.1
    · rfl
  obtain ⟨u, hu, H⟩ := hf (.pair a b) d
  have H' : Net F (.pair a b) .unit (fun x _ => f (x.1, e x.2)) u := by
    convert H using 1
    funext x _
    exact congrArg f (eqn x).symm
  have V : DNet F (.pair a b) c out n := by
    convert hg (.pair a b) c d j using 1
    funext x
    change _ = (bits c).symm (g ((Format.pair (.wire a) L).code.symm _) ∘ j.symm)
    rw [eqn]
  obtain ⟨v, hle, hnet⟩ := project H' V
  refine ⟨v, ?_, c, j, _, hnet, ?_, ?_⟩
  · simp only [a, b, wd_word] at hle
    omega
  · intro x y hy
    by_contra ha
    apply hy
    apply Finset.sum_eq_zero
    intro z _
    split
    · rename_i hz
      by_contra! hn
      rw [← hz, ho] at ha
      exact ha (hv x _ hn)
    · rfl
  · intro x
    rw [he, ← e.sum_comp]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ho]

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport.NetworkModel
open Coloring Install

variable {F : Type} [Field F] {h p W z n m v : ℕ} (S : NetworkModel F h p W z)

abbrev terminals := (Controls h p S.config).pair (Buffer h p z)
abbrev frame := (Exterior h W z).pair S.terminals
abbrev args (n : ℕ) := (Format.wire (input h n)).pair S.latent

def configure (prep : Val (input h n) → (Exterior h W z).obj) (a : (S.args n).obj) :
    S.frame.obj :=
  (prep a.1, S.dispatch ((prep a.1).2.1, S.selector.code.symm a.2.1), a.2.2)

def coeff (x : S.frame.obj) : F :=
  if x.1.1 then S.value x.2.1 x.1.2.2.1 x.1.2.2.2 x.2.2 else 0

private abbrev before := (Exterior h W z).pair S.latent
private abbrev call := (Perm h).pair S.selector

theorem configure_net {prep : Val (input h n) → (Exterior h W z).obj}
    (hf : Circuit F (.wire (input h n)) (Exterior h W z) prep m)
    (hd : Circuit F S.call (Controls h p S.config) S.dispatch v) :
    Circuit F (S.args n) S.frame (S.configure prep)
      (m + v + 20 * (S.frame.width + S.latent.width + S.call.width)) := by
  have init := hf.par (Circuit.id F S.latent)
  have get := Circuit.project (F := F) (A := S.before) (D := S.call)
    (f := fun x => (x.1.2.1, S.selector.code.symm x.2.1))
    (Sum.elim (fun i => .inl (.inr (.inl i))) (fun j => .inr (.inl j))) (by
      rintro x (i | j)
      · rfl
      · exact congrFun (S.selector.code.apply_symm_apply x.2.1) j)
  have left := Circuit.project (F := F) (A := S.before) (D := Exterior h W z)
    (f := Prod.fst) Sum.inl (fun _ _ => rfl)
  have right := Circuit.project (F := F) (A := S.before) (D := Buffer h p z)
    (f := fun x => x.2.2) (fun i => .inr (.inr i)) (fun _ _ => rfl)
  apply (init.comp (left.pair ((get.comp hd).pair right))).mono
  simp only [Format.width_pair]
  omega

private abbrev Queries := Unit ⊕ (Site h × KernelPins S.config p W z)

private def source : S.Queries → S.frame.pins
  | .inl _ => .inl (.inl ())
  | .inr (i, .inl j) => .inr (.inl (i, .inl j))
  | .inr (i, .inr (.inl j)) => .inl (.inr (.inr (.inl (i, j))))
  | .inr (i, .inr (.inr (.inl j))) => .inl (.inr (.inr (.inr (i, j))))
  | .inr (i, .inr (.inr (.inr j))) => .inr (.inr (i, j))

omit [Field F] in
private theorem queries_le : Fintype.card S.Queries ≤ S.frame.width := by
  simp only [Queries, KernelPins, Format.width, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_fin]
  ring_nf
  omega

theorem coeff_net (hS : Weight F S.localWeight m) :
    Weighted F S.frame S.coeff (3 * S.frame.width + 16 + 2 ^ (h + 1) * m) := by
  have flag := Weight.dense F Unit (fun x => if x () then 1 else 0)
  have net := (flag.parallel (hS.prod (h + 1))).pull S.source
  have hw : S.frame.width + 2 * Fintype.card S.Queries + (8 * 2 ^ 1 + 2 ^ (h + 1) * m) ≤
      3 * S.frame.width + 16 + 2 ^ (h + 1) * m := by
    have := S.queries_le
    omega
  unfold Weighted
  convert net.mono hw using 1
  funext x
  simp only [ite_mul, one_mul, zero_mul, Function.comp_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Transport.NetworkModel
end
end
