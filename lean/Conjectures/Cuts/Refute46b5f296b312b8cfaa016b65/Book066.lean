import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book047
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h)

abbrev Tape := Label n r ⊕ (Position n r L.d h × Bool) ⊕ slots a ⊕ slots b
abbrev Gate := G.normalized.V ⊕ Position n r L.d h

def which : L.Tape → Label n r
  | .inl z => z
  | .inr (.inl (p, s)) => Expansion.endpoint p s
  | .inr (.inr (.inl i)) => L.color (.inr (.inl i))
  | .inr (.inr (.inr j)) => L.color (.inr (.inr (.inl j)))

def whereAt : L.Gate → Label n r
  | .inl v => L.color v
  | .inr p => Expansion.endpoint p false

def op : L.Gate → Table F
  | .inl v => G.normalized.table v
  | .inr p => ⟨.bit, .unit, fun x _ => if x = false ∨ ∃ e, L.assign e = p then 1 else 0⟩

private def fromPort (s : Bool) (e : G.End) : L.Tape := .inr (.inl (L.assign e, s))

def arg : (g : L.Gate) → PortsOf (L.op g) → L.Tape
  | .inl (.inl v), i => L.fromPort false (G.portEquiv ⟨v, i⟩)
  | .inl (.inr (.inl i)), .inl _ => .inr (.inr (.inl i))
  | .inl (.inr (.inl i)), .inr _ => L.fromPort true (.inl (.inl i))
  | .inl (.inr (.inr (.inl j))), .inl _ => L.fromPort true (.inr (.inl j))
  | .inl (.inr (.inr (.inl j))), .inr _ => .inr (.inr (.inr j))
  | .inl (.inr (.inr (.inr e))), .inl _ => L.fromPort true (.inr (.inr e))
  | .inl (.inr (.inr (.inr e))), .inr _ => L.fromPort true (.inl (.inr e))
  | .inr p, _ => .inr (.inl (p, false))

private theorem which_station (e : G.End) :
    L.which (L.fromPort false e) = L.color (.inl (G.station e)) :=
  congrArg Prod.fst (L.follows e)

private theorem which_joint (e : G.End) :
    L.which (L.fromPort true e) = L.color (.inr (G.junction e)) :=
  congrArg Prod.snd (L.follows e)

theorem arg_local (v : L.Gate) (i : PortsOf (L.op v)) : L.which (L.arg v i) = L.whereAt v := by
  rcases v with (v | p | q | e) | p
  · exact (L.which_station _).trans (congrArg (fun j => L.color (.inl j)) (G.station_port _))
  · cases i
    · rfl
    · exact L.which_joint _
  · cases i
    · exact L.which_joint _
    · rfl
  · cases i <;> exact L.which_joint _
  · rfl

abbrev LocalTape (i : Fin n) (g : Fin r) := {p : L.Tape // L.which p i = g}
abbrev LocalGate (i : Fin n) (g : Fin r) := {p : L.Gate // L.whereAt p i = g}

def route (i : Fin n) (g : Fin r) (v : L.LocalGate i g) :
    Unit ⊕ PortsOf (L.op v.1) → L.LocalTape i g
  | .inl _ => ⟨.inl (L.whereAt v.1), v.2⟩
  | .inr p => ⟨L.arg v.1 p, by rw [L.arg_local]; exact v.2⟩

def enabled (T : Table F) (x : Unit ⊕ PortsOf T → Bool) :=
  if x (.inl ()) then weight T (x ∘ Sum.inr) else 1

def kernel (i : Fin n) (g : Fin r) (x : L.LocalTape i g → Bool) : F :=
  ∏ v : L.LocalGate i g, enabled (L.op v.1) (x ∘ L.route i g v)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
open Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r d h M : ℕ} (L : Layout G n r h)

private theorem sum_at {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : X → ℕ) :
    (∑ p : {v // f v = g}, k p.val) = ∑ v, if f v = g then k v else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

private theorem sum_count {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : ℕ) :
    (∑ v, if f v = g then k else 0) = multiplicity f g * k := by
  rw [← sum_at f g (fun _ => k)]
  simp [multiplicity]

private theorem both_endpoints (i : Fin n) (g : Fin r) :
    multiplicity (fun x : Position n r d h × Bool => Expansion.endpoint x.1 x.2 i) g * r =
      2 * Fintype.card (Position n r d h) := by
  let f (x : Position n r d h × Bool) := Expansion.endpoint x.1 x.2 i
  have he := sum_count f g 1
  rw [mul_one, Fintype.sum_prod_type, sum_comm] at he
  change multiplicity f g * r = _
  rw [← he, sum_mul]
  have e (s : Bool) : (∑ p, if f (p, s) = g then 1 else 0) * r =
      Fintype.card (Position n r d h) := by
    rw [sum_count (fun p => f (p, s)), mul_one]
    exact endpoint_uniform s i g
  simp only [e, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]

variable (hv : ∀ z, multiplicity L.color z * r ^ n ≤ 16 * M)
  (hp : Fintype.card (Position n r L.d h) ≤ 13 * M)

include hv hp in
theorem tape_bound (hl : r ^ n ≤ M) (i : Fin n) (g : Fin r) :
    Fintype.card (L.LocalTape i g) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let ext : slots a ⊕ slots b → G.normalized.V := Sum.elim
    (fun p => .inr (.inl p)) (fun p => .inr (.inr (.inl p)))
  have hi : Function.Injective ext := by rintro (x|x) (y|y) <;> simp [ext]
  have hE : multiplicity (f ∘ ext) g ≤ multiplicity f g := by
    let lift : {v // (f ∘ ext) v = g} → {v // f v = g} := fun v => ⟨ext v.1, v.2⟩
    exact Fintype.card_le_of_injective lift (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
  have hE' := (Nat.mul_le_mul_right r hE).trans (L.vertex_bound hv i g)
  have he : (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) = f ∘ ext := by
    funext p; cases p <;> rfl
  change multiplicity (fun v => L.which v i) g * r ≤ _
  rw [multiplicity_sum, multiplicity_sum]
  change (multiplicity (fun z : Label n r => z i) g +
    (multiplicity (fun x : Position n r L.d h × Bool => Expansion.endpoint x.1 x.2 i) g +
     multiplicity (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) g)) * r ≤ _
  rw [add_mul, add_mul, he, label_uniform, both_endpoints]
  omega

omit [Field F] in
private theorem station_cost (f : G.V → Fin r) (g : Fin r) :
    (∑ v, if f v = g then 1 + G.arity v else 0) =
      multiplicity f g + multiplicity (f ∘ G.station) g := by
  have count {X : Type} [Fintype X] (k : X → Fin r) :
      multiplicity k g = ∑ v, if k v = g then 1 else 0 := by
    rw [sum_count, mul_one]
  rw [count f, count (f ∘ G.station), ← G.portEquiv.sum_comp, Fintype.sum_sigma,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [Function.comp_apply, G.station_port]
  by_cases he : f v = g <;> simp [he, Diagram.Port, Diagram.arity]

include hv hp in
theorem gate_bound (i : Fin n) (g : Fin r) :
    (∑ v : L.LocalGate i g, (1 + Processor.arity (L.op v.val))) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let fs := f ∘ Sum.inl
  let fj := f ∘ Sum.inr
  let fp := fun p : Position n r L.d h => Expansion.endpoint p false i
  have h₁ : (multiplicity fs g + multiplicity fj g) * r ≤ 16 * M := by
    rw [← multiplicity_sum f]
    exact L.vertex_bound hv i g
  have h₂ : multiplicity (fs ∘ G.station) g * r ≤ 26 * M :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (L.end_bound hp i g)
  have h₃ : multiplicity fp g * r ≤ 13 * M := (endpoint_uniform false i g).le.trans hp
  rw [sum_at (fun v => L.whereAt v i) g (fun v => 1 + Processor.arity (L.op v)),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  change ((∑ v, if fs v = g then 1 + G.arity v else 0) +
    (∑ v, if fj v = g then 3 else 0) + (∑ v, if fp v = g then 2 else 0)) * r ≤ 100 * M
  rw [station_cost fs g, sum_count fj, sum_count fp]
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (multiplicity fs g * r)]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

def batches (B : ℕ) : Fin B × Position n r L.d h ≃ Position n r (B * L.d) h where
  toFun t := ((t.2.1.1, finProdFinEquiv (t.1, t.2.1.2)), t.2.2)
  invFun t := ((finProdFinEquiv.symm t.1.2).1, (t.1.1, (finProdFinEquiv.symm t.1.2).2), t.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem pos_batches (t : Fin B) (e : G.End) : L.pos t e = L.batches B (t, L.assign e) := rfl

def values (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B) : L.Tape → Bool
  | .inl z => mask z
  | .inr (.inl (p, u)) => (s u) (L.batches B (j, p)).1 (L.batches B (j, p)).2
  | .inr (.inr (.inl i)) => bits a (x j) i
  | .inr (.inr (.inr i)) => bits b (y j) i

variable (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B)

theorem weight_vertex (v : G.normalized.V) :
    weight (L.op (.inl v)) (L.values mask x y s j ∘ L.arg (.inl v)) =
      G.normalized.vertex (x j) (y j) (L.read (s v.isRight) j) v := by
  rcases v with v | i | p | e <;> rfl

theorem weight_pin (p : Position n r L.d h) :
    weight (L.op (.inr p)) (L.values mask x y s j ∘ L.arg (.inr p)) =
      L.pin (s false) (L.batches B (j, p)) := by
  have he : (∃ (k : Fin B) (e : G.End), L.pos k e = L.batches B (j, p)) ↔ ∃ e, L.assign e = p := by
    simp only [pos_batches, (L.batches B).injective.eq_iff, Prod.mk.injEq]
    simp
  unfold pin
  simp only [he]
  rfl

theorem kernel_values (i : Fin n) (g : Fin r) (hm : ∀ z, mask z = true → z i = g) :
    L.kernel i g (fun t => L.values mask x y s j t.1) =
      ∏ v : L.Gate, if mask (L.whereAt v) then
        weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1 := by
  let f (v : L.Gate) := if mask (L.whereAt v) then
    weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1
  change (∏ v : L.LocalGate i g, f v.1) = ∏ v, f v
  rw [← Finset.prod_subtype (Finset.univ.filter (fun v => L.whereAt v i = g))
    (p := fun v => L.whereAt v i = g) (by simp) f]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro v _ hv
  exact ite_eq_right (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm _ h⟩))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor Install
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h) {K q D : ℕ}

omit [Field F] in
private theorem card_ports (T : Table F) : Fintype.card (PortsOf T) = arity T := by
  simp [PortsOf, arity]

private theorem enabled_net (hG : G.Admits D (Cheap F K q)) (v : L.Gate) :
    Weight F (enabled (L.op v))
      ((1 + arity (L.op v)) * (1000 * (rate K q (D + 2) + 1))) := by
  have hd : arity (L.op v) ≤ D + 2 ∧ (arity (L.op v) ≤ 3 ∨ L.op v ∈ Cheap F K q) := by
    rcases v with (v|v)|v
    · exact ⟨(hG v).1.trans (Nat.le_add_right _ _), (hG v).2⟩
    · change 2 ≤ D + 2 ∧ (2 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
    · change 1 ≤ D + 2 ∧ (1 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
  apply (weight_cheap hd.1 hd.2).branch.mono
  rw [card_ports]
  exact le_of_eq (by ring)

def instructions (i : Fin n) (g : Fin r) :=
  ∑ v : L.LocalGate i g, (1 + arity (L.op v.val))

def bill (i : Fin n) (g : Fin r) (K q D : ℕ) :=
  Fintype.card (L.LocalTape i g) + L.instructions i g * (1002 + 1000 * rate K q (D + 2))

theorem kernel_net (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r) :
    Weight F (L.kernel i g) (L.bill i g K q D) := by
  let I (v : L.LocalGate i g) := Unit ⊕ PortsOf (L.op v.val)
  have hp := Weight.sigma_prod (I := I) (fun v => enabled (L.op v.val))
    (fun v => L.enabled_net hG v.val)
  have hp' := hp.pull (fun p : Σ v, I v => L.route i g p.1 p.2)
  refine hp'.mono ?_
  have hsize : Fintype.card (Σ v, I v) = L.instructions i g := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    change Fintype.card (Unit ⊕ PortsOf (L.op v.val)) = _
    rw [Fintype.card_sum, Fintype.card_unit, card_ports]
  rw [hsize, ← Finset.sum_mul]
  change Fintype.card (L.LocalTape i g) + 2 * L.instructions i g +
    L.instructions i g * (1000 * (rate K q (D + 2) + 1)) ≤ L.bill i g K q D
  unfold bill
  exact le_of_eq (by ring)

theorem kernel_script [Fintype F] (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r)
    {w : ℕ} (hw : 2 * L.bill i g K q D ≤ 2 ^ w) (idx : L.LocalTape i g → Fin (2 ^ w)) :
    ∃ code, ∀ x, template F w (Sum.elim x code) = L.kernel i g (x ∘ idx) :=
  weight_program (L.kernel_net hG i g) hw idx

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Install Classical

structure Bank (I : Type) where
  width : I → ℕ
  repetitions : I → ℕ

namespace Bank
variable {I : Type} [Fintype I] (b : Bank I) (F : Type) [Field F] [Fintype F]

abbrev Data := Σ i, Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i)
abbrev Bits := Σ i, Script F (b.width i + 1)

def result (s : b.Data ⊕ b.Bits F → Bool) : F :=
  ∏ i, repeated F (b.width i) (b.repetitions i)
    (Sum.elim (fun p => s (.inl ⟨i, p⟩)) (fun j => s (.inr ⟨i, j⟩)))

def budget : ℕ := ∑ i, templateCost F * 2 ^ (b.repetitions i) * 2 ^ (b.width i) * (b.width i + 2) ^ 3

theorem net : Weight F (b.result F) (b.budget F) := by
  have t := Weight.sigma_prod (fun i => repeated F (b.width i) (b.repetitions i))
    (fun i => repeated_net F (b.width i) (b.repetitions i))
  let e := Equiv.sigmaSumDistrib (fun i => Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i))
    (fun i => Script F (b.width i + 1))
  unfold budget
  convert t.rename e using 1
  funext s
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (repeated F _ _)
  funext j
  cases j <;> rfl

theorem programs {X : I → Type} [∀ i, Fintype (X i)] (f : (i : I) → (X i → Bool) → F)
    (m : I → ℕ) (hf : ∀ i, Weight F (f i) (m i)) (hm : ∀ i, 2 * m i ≤ 2 ^ b.width i)
    (src : ∀ i, X i → Fin (2 ^ b.width i)) :
    ∃ c : b.Bits F → Bool, ∀ s : b.Data → Bool, b.result F (Sum.elim s c) =
      ∏ i, ∏ j : Fin (2 ^ b.repetitions i), f i (fun k => s ⟨i, j, src i k⟩) := by
  choose code hcode using fun i => weight_program (hf i) (hm i) (src i)
  refine ⟨fun z => code z.1 z.2, fun s => ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  exact hcode i (fun k => s ⟨i, j, k⟩)

end Bank
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Bank

variable {n : ℕ} (b : Bank (Fin n)) (F : Type) [Fintype F] (l r : ℕ)
  (hl : 1 + 3 * r + Fintype.card (b.Bits F) ≤ l)

abbrev LiteralSlot := Unit ⊕ Fin (3 * r) ⊕ b.Bits F

def literalPort : b.LiteralSlot F r ↪ Fin l := by
  let row := ((Equiv.refl (Fin (3 * r))).sumCongr (Fintype.equivFin (b.Bits F))).trans finSumFinEquiv
  let head := ((Equiv.ofUnique Unit (Fin 1)).sumCongr row).trans finSumFinEquiv
  exact head.toEmbedding.trans (Fin.castLEEmb (by omega))

@[simp] theorem literalPort_zero : (b.literalPort F l r hl (.inl ())).val = 0 := rfl

abbrev Literal := Option (Fin (3 * r) × (b.Bits F → Bool))

private def fields : b.Literal F r → b.LiteralSlot F r → Bool
  | none, _ => false
  | some _, .inl _ => true
  | some p, .inr (.inl j) => decide (p.1 = j)
  | some p, .inr (.inr j) => p.2 j

omit [Fintype F] in
private theorem fields_inj : Function.Injective (b.fields F r) := by
  rintro (_|p) (_|q) he
  · rfl
  · exact (Bool.false_ne_true (congrFun he (.inl ()))).elim
  · exact (Bool.false_ne_true (congrFun he (.inl ())).symm).elim
  · apply congrArg some
    apply Prod.ext
    · simpa [fields] using congrFun he (.inr (.inl q.1))
    · exact funext fun j => congrFun he (.inr (.inr j))

def literalCode : b.Literal F r ↪ (Fin l → Bool) := by
  let e := b.literalPort F l r hl
  refine ⟨fun p => Function.extend e (b.fields F r p) (fun _ => false), ?_⟩
  intro p q he
  apply b.fields_inj F r
  funext i
  exact ((e.injective.extend_apply _ _ i).symm.trans (congrFun he (e i))).trans
    (e.injective.extend_apply _ _ i)

private theorem literalCode_at (p : b.Literal F r) (i : b.LiteralSlot F r) :
    b.literalCode F l r hl p (b.literalPort F l r hl i) = b.fields F r p i :=
  (b.literalPort F l r hl).injective.extend_apply (b.fields F r p) (fun _ => false) i

theorem literalCode_pad (p : b.Literal F r) (i : Fin l)
    (hi : i ∉ Set.range (b.literalPort F l r hl)) :
    b.literalCode F l r hl p i = false :=
  Function.extend_apply' (b.fields F r p) (fun _ => false) i hi

@[simp] theorem literalCode_none (i : Fin l) : b.literalCode F l r hl none i = false := by
  by_cases hi : i ∈ Set.range (b.literalPort F l r hl)
  · obtain ⟨j, rfl⟩ := hi
    exact b.literalCode_at F l r hl none j
  · exact b.literalCode_pad F l r hl none i hi

variable (p : Fin (3 * r) × (b.Bits F → Bool))

@[simp] theorem literalCode_flag :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inl ())) = true :=
  b.literalCode_at F l r hl (some p) (.inl ())

@[simp] theorem literalCode_worker (j : Fin (3 * r)) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inl j))) = decide (p.1 = j) :=
  b.literalCode_at F l r hl (some p) (.inr (.inl j))

@[simp] theorem literalCode_script (j : b.Bits F) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inr j))) = p.2 j :=
  b.literalCode_at F l r hl (some p) (.inr (.inr j))

end OAI.LinearAlgebra.MatrixExponent.Processor.Bank
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h) (A : Expansion F n h)
  {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def siteMask (u : Worker r) (z : Label n r) : Bool := decide (A.owner hn N R z = u)

theorem base_kernel (u : Worker r) (i : Fin n) (g : Fin r)
    (ho : ∀ z, A.owner hn N R z = u → z i = g)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) :
    L.base A x y s u = ∏ j, L.kernel i g
      (fun t => L.values (siteMask L A (hn := hn) (N := N) (R := R) u) x y (A.rows s) j t.1) := by
  let f := siteMask L A (hn := hn) (N := N) (R := R) u
  have hf : ∀ z, f z = true → z i = g := fun z h => ho _ (of_decide_eq_true h)
  let v (j : Fin B) (q : G.normalized.V) :=
    if A.owner hn N R (L.color q) = u then
      G.normalized.vertex (x j) (y j) (L.read (A.rows s q.isRight) j) q else 1
  let p (t : Position n r (B * L.d) h) :=
    if A.owner hn N R (Expansion.endpoint t false) = u then L.pin (A.rows s false) t else 1
  have hw (j : Fin B) : L.kernel i g (fun t => L.values f x y (A.rows s) j t.1) =
      (∏ q, v j q) * (∏ t, p (L.batches B (j, t))) := by
    rw [kernel_values _ _ _ _ _ _ _ _ hf, Fintype.prod_sum_type]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro q _
      rw [L.weight_vertex f x y (A.rows s) j q]
      simp only [f, siteMask, decide_eq_true_eq, whereAt, v]
    · apply Finset.prod_congr rfl
      intro t _
      rw [L.weight_pin f x y (A.rows s) j t]
      simp only [f, siteMask, decide_eq_true_eq, whereAt]
      rfl
  change L.base A x y s u = ∏ j, L.kernel i g (fun t => L.values f x y (A.rows s) j t.1)
  simp_rw [hw]
  rw [Finset.prod_mul_distrib, base, Fintype.prod_sum_type, Fintype.prod_prod_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    rintro (q|q) _ <;> rfl
  · change (∏ t, p t) = _
    rw [← (L.batches B).prod_comp p, Fintype.prod_prod_type]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

def active (mask : Label n r → Bool) (y : L.Tape → Bool) (t : L.Tape) : Bool :=
  if mask (L.which t) then y t else false

theorem kernel_zero (i : Fin n) (g : Fin r) : L.kernel i g (fun _ => false) = 1 := by
  unfold kernel
  apply prod_eq_one
  intro v _
  rfl

private theorem kernel_active (i : Fin n) (g : Fin r) (mask : Label n r → Bool)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : Bool → L.Slots B) (j : Fin B) :
    L.kernel i g (fun t => L.active mask (L.values mask x y s j) t.val) =
      L.kernel i g (fun t => L.values mask x y s j t.val) := by
  unfold kernel
  apply prod_congr rfl
  intro v _
  by_cases hv : mask (L.whereAt v.val) = true
  · apply congrArg (enabled (L.op v.val))
    funext q
    cases q with
    | inl k => exact ite_eq_left hv
    | inr k => exact ite_eq_left ((congrArg mask (L.arg_local v.val k)).trans hv)
  · have he : mask (L.whereAt v.val) = false := Bool.eq_false_of_not_eq_true hv
    simp [enabled, route, active, which, values, he]

variable (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def symbol : Worker r → Fin r
  | .home g | .station g | .packet g => g

def axis (hn : 2 ≤ n) (i : Fin n) : Worker r → Fin n
  | .home _ | .packet _ => i
  | .station _ => other hn i

private theorem owner_here (u : Worker r) (z : Label n r)
    (he : A.owner hn N R z = u) : z (axis hn R.1 u) = symbol u := by
  subst u
  unfold Expansion.owner
  split <;> rfl

def entry (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (i : Fin n) (j : ℕ) (t : L.LocalTape i (symbol u)) : Bool :=
  if hj : j < B ∧ i = axis hn R.1 u then
    let mask := L.siteMask A (hn := hn) (N := N) (R := R) u
    L.active mask (L.values mask x y (A.rows s) ⟨j, hj.1⟩) t.1
  else false

theorem base_entries (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (len : Fin n → ℕ) (hl : ∀ i, B ≤ len i) :
    L.base A x y s u =
      ∏ i, ∏ j : Fin (len i), L.kernel i (symbol u) (L.entry A u x y s i j.val) := by
  let i := axis hn R.1 u
  rw [Fintype.prod_eq_single i]
  · rw [L.base_kernel A u i (symbol u) (L.owner_here A u) x y s]
    symm
    rw [prod_padded (Fin.castLEEmb (hl i))]
    · refine prod_congr rfl (fun t _ => ?_)
      have he : (Fin.castLEEmb (hl i) t).val < B ∧ i = axis hn R.1 u := ⟨t.2, rfl⟩
      unfold entry
      simp only [dite_eq_left he]
      exact L.kernel_active _ _ _ _ _ _ _
    · intro j hj
      have he : ¬ (j.val < B ∧ i = axis hn R.1 u) := fun h => hj ⟨⟨j, h.1⟩, rfl⟩
      unfold entry
      simp only [dite_eq_right he, kernel_zero]
  · intro k hk
    apply prod_eq_one
    intro j _
    have he : ¬ (j.val < B ∧ k = axis hn R.1 u) := fun h => hk h.2
    unfold entry
    simp only [dite_eq_right he, kernel_zero]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] [Fintype F] {a b : Wire} {G : Diagram F a b}
  {n r h B K q D : ℕ} (L : Layout G n r h)
  (M : Bank (Fin n)) (u : Worker r)

abbrev Index := (i : Fin n) → L.LocalTape i (symbol u) → Fin (2 ^ M.width i)

theorem station_scripts (hG : G.Admits D (Cheap F K q))
    (hw : ∀ i, 2 * L.bill i (symbol u) K q D ≤ 2 ^ M.width i)
    (hl : ∀ i, B ≤ 2 ^ M.repetitions i) (idx : L.Index M u) :
    ∃ c : M.Bits F → Bool, ∀ (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ)
      (R : A.Report r (B * L.d)) (x : Fin B → Val a) (y : Fin B → Val b)
      (s : A.Assignment hn N R) (z : M.Data → Bool),
      (∀ i j v, z ⟨i, j, idx i v⟩ = L.entry A u x y s i j.val v) →
      M.result F (Sum.elim z c) = L.base A x y s u := by
  obtain ⟨c, hc⟩ := M.programs F (fun i => L.kernel i (symbol u)) _
    (fun i => L.kernel_net hG i (symbol u)) hw idx
  refine ⟨c, fun A hn N R x y s z hz => ?_⟩
  rw [hc, L.base_entries A u x y s _ hl]
  simp only [hz]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Classical
variable {F : Type} [Field F] {N l d B n r h : ℕ}

abbrev Tape (N l d n r h t : ℕ) :=
  Label n r ⊕ (Position n r t h × Bool) ⊕ slots (copies (Machine.tape N l l) d) ⊕ slots (copies .unit d)

structure Format (N l d n r h : ℕ) where
  count : ℕ
  colors : Machine.Ports N l l → Label n r
  which : Tape N l d n r h count → Label n r

namespace Format

def ofScheme {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) : Format N l d n r h :=
  ⟨S.layout.d, S.colors, S.layout.which⟩

def prescribed (d h t : ℕ) (fa : Machine.Ports N l l → Label n r) : Format N l d n r h where
  count := t
  colors := fa
  which
    | .inl z => z
    | .inr (.inl (p, s)) => Expansion.endpoint p s
    | .inr (.inr (.inl i)) => fa (Machine.address N l l (port (Machine.tape N l l) d i).2)
    | .inr (.inr (.inr i)) => (port .unit d i).2.elim

theorem ofScheme_eq {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) {fa : Machine.Ports N l l → Label n r} {t : ℕ}
    (hf : S.colors = fa) (ht : S.layout.d = t) : ofScheme S = prescribed d h t fa := by
  subst fa t
  unfold ofScheme prescribed
  congr 1
  funext u
  rcases u with z | ⟨p, s⟩ | i | i
  · rfl
  · rfl
  · exact S.exterior i
  · exact (port .unit d i).2.elim

variable (P : Format N l d n r h) (M : Bank (Fin n))

abbrev LocalTape (i : Fin n) (g : Fin r) := {u : Tape N l d n r h P.count // P.which u i = g}
abbrev Index := (i : Fin n) → (g : Fin r) → P.LocalTape i g ↪ Fin (2 ^ M.width i)

variable (A : Expansion F n h) (hn : 2 ≤ n) (B : ℕ)

abbrev Reports := A.Accepted (r := r) (d := B * P.count) hn (A.budget hn N)

def route (R : P.Reports A hn B) := A.owner hn N R.val ∘ P.colors

abbrev Serial (R : P.Reports A hn B) := A.ExtraSerial hn N R.val (Worker.index r)
  (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R))

variable (R : P.Reports A hn B) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

def raw (j : Fin B) : Tape N l d n r h P.count → Bool
  | .inl z => decide (A.owner hn N R.val z = u)
  | .inr (.inl (p, v)) => A.rows s v (p.1.1, finProdFinEquiv (j, p.1.2)) p.2
  | .inr (.inr (.inl i)) => bits (copies (Machine.tape N l l) d) (x j) i
  | .inr (.inr (.inr i)) => bits (copies .unit d) (unitCopies d) i

def fill (idx : P.Index M) (z : M.Data) : Bool :=
  if hv : z.2.1.val < B ∧ z.1 = Layout.axis hn R.val.1 u then
    Function.extend (idx z.1 (Layout.symbol u)) (fun t =>
      if A.owner hn N R.val (P.which t.1) = u then P.raw A hn B R s x u ⟨z.2.1.val, hv.1⟩ t.1
      else false) (fun _ => false) z.2.2
  else false

end Format
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Format

open Classical Diagonal
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n)) (idx : (ofScheme S).Index M)
  (R : S.Report) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

private theorem raw_eq (j : Fin B) (p : S.layout.Tape) :
    (ofScheme S).raw A hn B R s x u j p = S.layout.values
      (S.layout.siteMask A (hn := hn) (N := N) (R := R.val) u) x (fun _ => unitCopies d) (A.rows s) j p := by
  rcases p with z|⟨p, b⟩|i|j <;> rfl

theorem fill_entry (i : Fin n) (j : Fin (2 ^ M.repetitions i))
    (p : S.layout.LocalTape i (Layout.symbol u)) :
    (ofScheme S).fill M A hn B R s x u idx ⟨i, j, idx i (Layout.symbol u) p⟩ =
      S.layout.entry A u x (fun _ => unitCopies d) s i j.val p := by
  unfold fill Layout.entry
  by_cases hv : j.val < B ∧ i = Layout.axis hn R.val.1 u
  · simp only [dite_eq_left hv]
    let g (t : (ofScheme S).LocalTape i (Layout.symbol u)) :=
      if A.owner hn N R.val ((ofScheme S).which t.1) = u then (ofScheme S).raw A hn B R s x u ⟨j.val, hv.1⟩ t.1 else false
    refine ((idx i (Layout.symbol u)).injective.extend_apply g (fun _ => false) p).trans ?_
    unfold Layout.active Layout.siteMask
    simp only [decide_eq_true_eq]
    exact congrArg (fun t => if A.owner hn N R.val (S.layout.which p.1) = u then t else false)
      (raw_eq S R s x u _ p.1)
  · simp only [dite_eq_right hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Format
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Classical Machine
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}

structure Controller (P : Format N l d n r h) (A : Expansion F n h)
    (hn : 2 ≤ n) (M : Bank (Fin n)) (B : ℕ) where
  index : P.Index M
  number : (R : P.Reports A hn B) → P.Serial A hn B R
  links : 64 * (3 * r) ^ 2 ≤ N
  packets : ∀ s : Packet n r (B * P.count) → A.I, A.budget hn N (A.report hn s)
  pins : ∀ (R : A.Report r (B * P.count)) (u : Worker r),
    let f := A.owner hn N R ∘ P.colors
    128 * Fintype.card {e : Pin N l l r // Pin.src f e ≠ Pin.dst f e ∧
      (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N
  fits : Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r (B * P.count)) + 1)
    + 1 ≤ l
  literal : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l

namespace Controller

variable {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

abbrev code := M.literalCode F l r C.literal

def pad : Val (tape N l l) := feed (C.code none) (fun _ => false) (fun _ => false)

def joint (R : P.Reports A hn B) (c : M.Bits F → Bool) (ξ : Fin l → Bool) (u : Worker r)
    (y : Pin N l l r → Bool) (s : A.Assignment hn N R.1) : F :=
  let x := P.fill M A hn B R s (Pin.input C.pad y) u C.index
  Pin.mask F u ξ y * (M.result F (Sum.elim x c) * A.factor s u)

def site (i : Fin (3 * r)) (c : M.Bits F → Bool) (R : P.Reports A hn B) (y : Fin (N / 4) → Bool) :=
  A.extraProcessor hn N R.1 (Worker.index r) R.2.2 C.links
    (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R)) (C.pins R.1)
    (C.joint R c (C.code (some (i, c)))) (C.number R) i y

def run (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :=
  branch (A.encodeReport hn N r (B * P.count) l C.fits) (C.site i c) z y

def Agrees (U : Val (tape N l l) → Val .unit → F) : Prop :=
  U C.pad () = 1 ∧ ∀ i c z y, U (feed (C.code (some (i, c))) z y) () = C.run i c z y

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal Machine

variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  {P : Format N l d n r h} {M : Bank (Fin n)} (C : Controller P A hn M B)
  (S : Scheme A hn G r B) (hP : Format.ofScheme S = P)
  (hG : G.Admits D (Cheap F K q))
  (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i)
  (hl : ∀ i, B ≤ 2 ^ M.repetitions i)

include hP hG hw hl in

theorem programs (hf : S.fits) (U : Val (tape N l l) → Val .unit → F) (hu : C.Agrees U) :
    S.Programs C.pad U (S.encodeReport hf) := by
  subst P
  refine ⟨C.number, fun u => ?_⟩
  let v := (Worker.index r).symm u
  obtain ⟨c, hc⟩ := S.layout.station_scripts M v hG (fun i => hw i _) hl
    (fun i => C.index i (Layout.symbol v))
  let ξ := C.code (some (u, c))
  refine ⟨ξ, fun z y => ?_⟩
  have he (R : S.Report) : C.joint R c ξ v = S.joint C.pad R ξ v := by
    funext p a
    unfold joint Scheme.joint Layout.localWeight
    refine congrArg (fun x => Pin.mask F v ξ p * (x * A.factor a v)) ?_
    apply hc A hn N R.1 (Pin.input C.pad p) (fun _ => unitCopies d) a
    exact Format.fill_entry S M C.index R a _ v
  have ht : C.site u c = fun R => S.simulate C.pad R (C.number R) u ξ := by
    funext R
    exact A.extraProcessor_congr hn N R.1 (Worker.index r) R.2.2 C.links _ _ (C.pins R.1)
      (C.number R) u (he R)
  rw [hu.2 u c z y, run, ht]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D C : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n))

omit [Fintype F] in
theorem bill_bound (hc : S.compact C) (hd : D ^ 2 ≤ N) (hr : 0 < r) (hm : r ^ n ≤ C * N * d)
    (hw : ∀ i, 1000000 * C * N * d * rate K q (N + 2) ≤ 2 ^ (M.width i) * r) (i : Fin n) (g : Fin r) :
    2 * S.layout.bill i g K q D ≤ 2 ^ (M.width i) := by
  let t := C * N * d
  have hp : Fintype.card (Position n r S.layout.d h) ≤ 13 * t := by simpa [t, mul_assoc] using hc.1
  have hv : ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * t := by simpa [t, mul_assoc] using hc.2
  have hT := S.layout.tape_bound hv hp hm i g
  have hG : S.layout.instructions i g * r ≤ 100 * t := S.layout.gate_bound hv hp i g
  have hD : D ≤ N := (Nat.le_pow (by decide : 0 < 2)).trans hd
  let R := rate K q (N + 2)
  have hr' : 2 ≤ R := Nat.le_add_right _ _
  have hh : rate K q (D + 2) ≤ R := by unfold R rate; gcongr
  apply (Nat.mul_le_mul_right_iff hr).1
  refine le_trans ?_ (hw i)
  calc
    _ = 2 * (Fintype.card (S.layout.LocalTape i g) * r +
          (S.layout.instructions i g * r) * (1002 + 1000 * rate K q (D + 2))) := by unfold Layout.bill; ring
    _ ≤ 2 * (100 * t + 100 * t * (1002 + 1000 * R)) := by gcongr
    _ = t * (200 + 200 * (1002 + 1000 * R)) := by ring
    _ ≤ t * (1000000 * R) := by gcongr; omega
    _ = _ := by unfold t R; ring

theorem controller_exists (hf : S.fits) (hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l)
    (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i) :
    Nonempty (Controller (Format.ofScheme S) A hn M B) := by
  have h (i : Fin n) (g : Fin r) :
      Nonempty (S.layout.LocalTape i g ↪ Fin (2 ^ M.width i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    have := hw i g
    unfold Layout.bill at this
    omega
  exact ⟨⟨fun i g => (h i g).some, fun _ _ _ => (Fintype.equivFin _).symm,
    S.links, S.packets, S.pins, hf, hl⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Processor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (serial : Numbering src dst)

def token (e : M) (he : src e ≠ dst e) : Virtual (count src dst) :=
  if h : src e < dst e then
    ⟨⟨(src e, dst e), h⟩, (serial _ _).symm ⟨e, .inl ⟨rfl, rfl⟩⟩⟩
  else
    ⟨⟨(dst e, src e), lt_of_le_of_ne (le_of_not_gt h) he.symm⟩,
      (serial _ _).symm ⟨e, .inr ⟨rfl, rfl⟩⟩⟩

private theorem port_token (e : M) (he : src e ≠ dst e) :
    ports src dst serial (.inl (token src dst serial e he)) = e := by
  change edge src dst serial (.inl (token src dst serial e he)) = _
  unfold token
  split <;> simp [edge]

theorem sees_token (e : M) (he : src e ≠ dst e) (u : Fin R) (hu : src e = u ∨ dst e = u) :
    sees u (token src dst serial e he).1 := by
  unfold token
  split <;> simp only [sees] <;> grind

variable {q : Fin R → Fin R → ℕ}

def endpointLeg (b : Virtual q) (u : Fin R) (h : sees u b.1) : Leg q :=
  if hv : u ≠ via b then ⟨b, u, h, hv⟩
  else if hu : u = b.1.val.1 then ⟨b, b.1.val.2, .inr rfl, by grind [sees]⟩
  else ⟨b, b.1.val.1, .inl rfl, by grind⟩

private theorem at_endpoint_eq (b : Virtual q) (u : Fin R) (h : sees u b.1) :
    (at_endpoint b u h).choose = endpointLeg b u h := by
  have aux (l : Leg q) (hl : l.1 = b) (hi : sees u (link l)) :
      l = endpointLeg b u h := by
    have hi' := (incident l u).mp hi
    rcases l with ⟨c, v, hv, hne⟩
    change c = b at hl
    subst c
    change u = v ∨ u = via b at hi'
    unfold endpointLeg
    split_ifs <;> congr 2 <;> grind [sees]
  exact aux _ (at_endpoint b u h).choose_spec.1 (at_endpoint b u h).choose_spec.2

variable (hq : ∀ u, ∑ v, count src dst u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def location (u : Fin R) (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) : Fin (n / 4) :=
  address (slot (count_symm src dst) hq hn
    (endpointLeg (token src dst serial e he) u (sees_token src dst serial e he u hu)))

theorem read_location (u : Fin R) (t : Fin (n / 4) → Bool) (x : ∀ v, Private src dst v → Bool)
    (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) :
    assignments src dst serial (receive (count_symm src dst) hq hn u t, x) e =
      t (location src dst serial hq hn u e he hu) := by
  have hp := (ports src dst serial).symm_apply_eq.mpr (port_token src dst serial e he).symm
  unfold assignments
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, hp]
  change receive (count_symm src dst) hq hn u t (token src dst serial e he) = _
  rw [receive, dite_eq_left (sees_token src dst serial e he u hu), at_endpoint_eq]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
open Classical
variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (alph : M → Type) (w : M → ℕ) (code : ∀ e, alph e ↪ (Fin (w e) → Bool))

theorem private_empty (u : Fin R) : IsEmpty (Links.Private (left src dst w) (right src dst w) u) := by
  have : IsEmpty (Links.Between (left src dst w) (right src dst w) u u) := by
    refine ⟨fun ⟨b, h⟩ => b.1.2 ?_⟩
    rcases h with h | h <;> exact h.1.trans h.2.symm
  rw [Links.Private, Links.count, Fintype.card_eq_zero]
  infer_instance

variable (hd : ∀ u, ∑ e ∈ Finset.univ.filter
  (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
  (serial : Links.Numbering (left src dst w) (right src dst w))

include hd in
theorem count_bound (u : Fin R) : ∑ v, Links.count (left src dst w) (right src dst w) u v ≤ n / 64 :=
  (Links.count_le (left src dst w) (right src dst w) u).trans ((load src dst w u).le.trans (hd u))

def location (u : Fin R) (b : Bits src dst w) (hu : (left src dst w) b = u ∨ (right src dst w) b = u) : Fin (n / 4) := by
  have he : (left src dst w) b ≠ (right src dst w) b := b.1.property
  exact Links.location (left src dst w) (right src dst w) serial (count_bound src dst w hd) hn u b he hu

def receives (u : Fin R) (t : Fin (n / 4) → Bool) (z : Local src dst alph u) : Prop :=
  ∀ (e : Shared src dst) (he : src e.val = u ∨ dst e.val = u) (j : Fin (w e.val)),
    code e.val (z ⟨e.val, he⟩) j =
      t (location src dst w hd hn serial u ⟨e, j⟩ he)

variable [DecidableEq M] [∀ e, Fintype (alph e)] {F : Type} [Field F]

theorem worker_eq (g : Fin R → (∀ e, alph e) → F) (u : Fin R) (t : Fin (n / 4) → Bool) :
    worker src dst alph w code hd hn g serial u t =
      if Links.valid (Links.count_symm (left src dst w) (right src dst w)) (count_bound src dst w hd) hn u t then
        ∑ z : Local src dst alph u,
          if receives src dst alph w code hd hn serial u t z then localize src dst alph g u z else 0
      else 0 := by
  have := private_empty src dst w u
  have he (x : ∀ v, Links.Private (left src dst w) (right src dst w) v → Bool) (z : Local src dst alph u) :
      agrees src dst alph w code u
        (Links.assignments (left src dst w) (right src dst w) serial
          (Links.receive (Links.count_symm (left src dst w) (right src dst w)) (count_bound src dst w hd) hn u t, x)) z ↔
        receives src dst alph w code hd hn serial u t z := by
    unfold agrees receives location
    apply forall_congr'
    intro e
    apply forall_congr'
    intro h
    apply forall_congr'
    intro j
    rw [Links.read_location (left src dst w) (right src dst w) serial _ hn u t x (⟨e, j⟩ : Bits src dst w) e.property h]
  unfold worker Links.worker Links.site Links.tally
  rw [Fintype.sum_unique]
  simp only [bitSite, he]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical Processor Finset
variable {F : Type} [Field F] {n h r d v : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)

private theorem first_iff (s : Fin n → ℕ) (i : Fin n) :
    i = first hn s ↔ ∀ j, s i < s j + if i ≤ j then 1 else 0 := by
  constructor
  · rintro rfl j
    have := first_spec hn s j
    split_ifs <;> omega
  · intro h
    have h₁ := h (first hn s)
    have h₂ := first_spec hn s i
    split_ifs at h₁ <;> omega

abbrev Tests (n r : ℕ) := Fin n ⊕ Class r × Bool

private def limit (d : ℕ) (i : Fin n) (c : Class r) :=
  Fintype.card {p : Packet n r d // packetClass hn i p = c}

private def sides (d : ℕ) (i : Fin n) (side : Bool) :
    Tests n r → Form (Class r × A.I)
  | .inl j =>
    if side then ⟨fun z => A.cross z.2 j, if i ≤ j then 1 else 0⟩
    else ⟨fun z => A.cross z.2 i, 0⟩
  | .inr (c, t) =>
    if t = side then ⟨fun z => if z.1 = c then 1 else 0, side.toNat⟩
    else ⟨fun _ => 0, limit hn d i c + side.toNat⟩

private theorem class_total (x : A.CountBit r d → Bool) (c : Class r) :
    linear (fun z => if z.1 = c then 1 else 0) x = ∑ j, A.cnt x (c, j) := by
  unfold linear
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, cnt]

private theorem guard_tests (i : Fin n) (x : A.CountBit r d → Bool) :
    A.guard hn i x ↔ ∀ u : Tests n r,
      (A.sides hn d i false u).value x < (A.sides hn d i true u).value x := by
  let s (i : Fin n) := ∑ z, A.cnt x z * A.cross z.2 i
  let t (c : Class r) := ∑ z, A.cnt x (c, z)
  let test (u : Tests n r) := (A.sides hn d i false u).value x < (A.sides hn d i true u).value x
  have h₀ : linear (fun _ => 0) x = 0 := by simp [linear]
  have h₁ (j : Fin n) : test (.inl j) ↔ s i < s j + if i ≤ j then 1 else 0 := Iff.rfl
  have h₂ (c : Class r) : test (.inr (c, false)) ↔ t c ≤ limit hn d i c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  have h₃ (c : Class r) : test (.inr (c, true)) ↔ limit hn d i c ≤ t c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  change (∀ c, t c = limit hn d i c) ∧ i = first hn s ↔ ∀ u, test u
  rw [first_iff]
  constructor
  · rintro ⟨ht, hs⟩ (j|⟨c, _|_⟩)
    · exact (h₁ j).2 (hs j)
    · exact (h₂ c).2 (ht c).le
    · exact (h₃ c).2 (ht c).ge
  · intro h
    exact ⟨fun c => le_antisymm ((h₂ c).mp (h _)) ((h₃ c).mp (h _)), fun j => (h₁ j).mp (h _)⟩

abbrev registerWidth (n r d : ℕ) := Nat.clog 2 (Fintype.card (Packet n r d) + 1)

private theorem sides_lt {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v)
    (i : Fin n) (b : Bool) (u : Tests n r) (x : A.CountBit r d → Bool) :
    (A.sides hn d i b u).value x < 2 ^ v := by
  have hh : ∀ j, (A.sides hn d i b u).factors j ≤ M := by
    intro j
    rcases u with k|⟨t, y⟩
    · cases b <;> exact hc _ _
    · by_cases hy : y = b <;> by_cases ht : j.1 = t <;> simp [sides, hy, ht, hM]
  have ho : (A.sides hn d i b u).offset ≤ Fintype.card (Packet n r d) + 1 := by
    rcases u with k|⟨t, y⟩
    · cases b <;> by_cases hi : i ≤ k <;> simp [sides, hi]
    · have : limit hn d i t ≤ Fintype.card (Packet n r d) := Fintype.card_subtype_le _
      have : b.toNat ≤ 1 := by cases b <;> decide
      by_cases hy : y = b <;> simp only [sides, hy, ite_true, ite_false] <;> omega
  exact lt_of_le_of_lt (Nat.add_le_add (linear_le hh x) ho) (by rw [add_assoc] at hv; exact hv)

def guardCost (r d v : ℕ) :=
  100000 * (1 + Fintype.card (Tests n r)) *
    (1 + Fintype.card (Class r × A.I) * registerWidth n r d) * (1 + v)

theorem guard_net {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (A.guardCost r d v) := by
  simp only [guard_tests]
  exact checks_net F (A.sides hn d i false) (A.sides hn d i true) v _
    (A.sides_lt hn hM hc hv i false) (A.sides_lt hn hM hc hv i true)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Classical
variable {F : Type} [Field F] {n r d h : ℕ} (A : Expansion F n h)

private theorem class_card (r : ℕ) : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring

theorem guard_size (hn : 2 ≤ n) (w : ℕ)
    (hw : 100000000 ≤ w) (hnw : n ≤ w) (hI : Fintype.card A.I ≤ w)
    (hc : ∀ s i, A.cross s i ≤ w) (hr : 0 < r) (hrw : r ^ 6 ≤ 2 ^ w)
    (hpc : Fintype.card (Packet n r d) < (2 ^ w) ^ 8) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (2 ^ w * w ^ 5) := by
  let N := 2 ^ w
  have hwN : w < N := Nat.lt_two_pow_self
  have hN : 2 ≤ N := by omega
  have hw' : 1 ≤ w := by omega
  have hword : registerWidth n r d ≤ w * 8 := by
    apply Nat.clog_le_of_le_pow
    rwa [pow_mul]
  have hr' : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have hrN : r ^ 3 ≤ N := (Nat.pow_le_pow_right hr (by decide : 3 ≤ 6)).trans hrw
  have hrows : Fintype.card (Class r × A.I) ≤ r ^ 3 * w := by
    rw [Fintype.card_prod, class_card]
    gcongr
  have htests : Fintype.card (Tests n r) ≤ n + 2 * r ^ 3 := by
    simp only [Tests, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    exact le_of_eq (by ring)
  have hupper : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * w) +
      Fintype.card (Packet n r d) + 1 < 2 ^ (w * 13) := by
    calc
      _ ≤ (r ^ 3 * w) * (2 ^ (w * 8) * w) + N ^ 8 := by
        rw [add_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul hrows (by gcongr)) hpc
      _ ≤ (N * N) * (N ^ 8 * N) + N ^ 8 := by rw [pow_mul]; gcongr
      _ = N ^ 11 + N ^ 8 := by ring
      _ ≤ 2 * N ^ 11 := by rw [two_mul]; gcongr; omega
      _ < N ^ 2 * N ^ 11 := by gcongr; nlinarith
      _ = 2 ^ (w * 13) := by unfold N; rw [← pow_add, pow_mul]
  apply (A.guard_net hn hw' hc hupper i).mono
  unfold guardCost
  have h₁ : 1 + Fintype.card (Tests n r) ≤ 4 * r ^ 3 * w := by
    nlinarith only [htests, hnw, hr', hw', Nat.le_mul_of_pos_left w hr',
      Nat.le_mul_of_pos_right (r ^ 3) hw']
  have h₂ : 1 + Fintype.card (Class r × A.I) * registerWidth n r d ≤ 9 * r ^ 3 * w ^ 2 := by
    have ht := Nat.mul_le_mul hrows hword
    have : 0 < r ^ 3 * w ^ 2 := by positivity
    nlinarith only [ht, this]
  calc
    _ ≤ 100000 * (4 * r ^ 3 * w) * (9 * r ^ 3 * w ^ 2) * (14 * w) := by gcongr; omega
    _ = r ^ 6 * 50400000 * w ^ 4 := by ring
    _ ≤ 2 ^ w * w * w ^ 4 := by gcongr; omega
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Filter

theorem poly_bound (q k : ℕ) (hk : 0 < k) :
    ∀ᶠ w : ℕ in atTop, w ^ q ≤ 2 ^ (w / k) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := isLittleO_pow_exp_pos_mul_atTop q (by positivity : 0 < Real.log 2 / (2 * k))
  filter_upwards [eventually_ge_atTop k, ht.eventually hp.eventuallyLE] with w hw he
  have hw' : w ≤ (2 * k) * (w / k) := by
    have := Nat.mod_add_div w k
    have := Nat.mod_lt w hk
    have := Nat.le_mul_of_pos_right k (Nat.div_pos hw hk)
    rw [mul_assoc]
    omega
  have hj : (w : ℝ) / (2 * k) ≤ (w / k : ℕ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hw'
  have h : (w : ℝ) ^ q ≤ (2 : ℝ) ^ (w / k) := by
    calc
      _ ≤ Real.exp (Real.log 2 / (2 * k) * w) := by
        simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ q),
          Real.norm_of_nonneg (Real.exp_nonneg _)] using he
      _ = (2 : ℝ) ^ ((w : ℝ) / (2 * k)) := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
  exact_mod_cast h

private theorem log_rate (C K q w : ℕ) (hw : 2 ≤ w) (hc : C * (2 + K * 2 ^ q) ≤ w) :
    C * (2 + K * (1 + Nat.clog 2 (2 ^ w + 3)) ^ q) ≤ w ^ (q + 1) := by
  have hg : Nat.clog 2 (2 ^ w + 3) ≤ w + 1 := by
    apply Nat.clog_le_of_le_pow
    have h : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    rw [pow_succ]
    omega
  calc
    _ ≤ C * (2 * w ^ q + K * (2 * w) ^ q) := by
      gcongr
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · omega
    _ = C * (2 + K * 2 ^ q) * w ^ q := by rw [mul_pow]; ring
    _ ≤ w * w ^ q := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_succ' _ _).symm

private theorem card_bits (F : Type) [Fintype F] {n : ℕ} (b : Bank (Fin n)) :
    Fintype.card (b.Bits F) =
      ∑ i, 2 ^ (b.width i + 1) * (4 * (b.width i + 1) + 16 * Fintype.card F) := by
  simp only [Bank.Bits, Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => card_script F (b.width i + 1))

theorem scales (F : Type) [Field F] [Fintype F] (n C K q : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      ∃ b : Bank (Fin n), b.budget F ≤ N * w ^ (q + 8) ∧
        Fintype.card (b.Bits F) ≤ N / 2048 / 2 ∧
        ∀ i : Fin n, C * N * d * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q) ≤ 2 ^ (b.width i) * r ∧
          4 * r ≤ d * 2 ^ (b.repetitions i) := by
  let T := 2 + C * (2 + K * 2 ^ q) + 64 * n * templateCost F + 8192 * n * (8 + 16 * Fintype.card F)
  filter_upwards [eventually_ge_atTop T, poly_bound (q + 4) (32 * n) (by omega)] with w hT he
  intro N r d
  have hw : 2 ≤ w := by omega
  let j := w / (32 * n)
  have hj : j ≤ w := Nat.div_le_self _ _
  have hr : w / (16 * n) / 2 = j := by
    rw [Nat.div_div_eq_div_mul, show 16 * n * 2 = 32 * n by ring]
  have hr₀ : d * d ≤ r := by
    change 2 ^ j * 2 ^ j ≤ 2 ^ (w / (16 * n))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr₁ : r ≤ d * d * 2 := by
    change 2 ^ (w / (16 * n)) ≤ 2 ^ j * 2 ^ j * 2
    rw [← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let L := Nat.log 2 (w ^ (q + 1)) + 1
  have hlo : w ^ (q + 1) ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hhi : 2 ^ L ≤ w ^ (q + 2) := by
    dsimp only [L]
    rw [pow_succ, show q + 2 = (q + 1) + 1 by omega, pow_succ w (q + 1)]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) hw
  have hL : L ≤ j := by
    have h := hhi.trans ((Nat.pow_le_pow_right (by omega : 0 < w) (by omega : q + 2 ≤ q + 4)).trans he)
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h
  let u := w - j + L
  have hu : u ≤ w := by omega
  have hd : 2 ^ (w - j) * d = N := by change 2 ^ (w - j) * 2 ^ j = 2 ^ w; rw [← pow_add, Nat.sub_add_cancel hj]
  have hu' : 2 ^ u = 2 ^ (w - j) * 2 ^ L := pow_add _ _ _
  have hd' : 2 ^ (j + 3) = 8 * d := by rw [pow_add, mul_comm]; rfl
  let b : Bank (Fin n) := ⟨fun _ => u, fun _ => j + 3⟩
  refine ⟨b, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [Bank.budget, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, hd', hu']
    calc
      _ = n * templateCost F * 8 * N * 2 ^ L * (u + 2) ^ 3 := by rw [← hd]; ring
      _ ≤ n * templateCost F * 8 * N * w ^ (q + 2) * (2 * w) ^ 3 := by gcongr; omega
      _ = N * (64 * n * templateCost F) * w ^ (q + 5) := by rw [show q + 5 = (q + 2) + 3 by omega, pow_add w (q + 2)]; ring
      _ ≤ N * w * w ^ (q + 5) := by gcongr; omega
      _ ≤ _ := by
        rw [mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [card_bits]
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have ht : 4 * (u + 1) + 16 * Fintype.card F ≤ (8 + 16 * Fintype.card F) * w := by
      have := Nat.le_mul_of_pos_right (Fintype.card F) (by omega : 0 < w)
      nlinarith
    calc
      _ ≤ n * (2 ^ (u + 1) * ((8 + 16 * Fintype.card F) * w)) * 2 * 2048 := by gcongr
      _ = 2 ^ (w - j) * (8192 * n * (8 + 16 * Fintype.card F) * 2 ^ L * w) := by rw [pow_succ, hu']; ring
      _ ≤ 2 ^ (w - j) * (w * w ^ (q + 2) * w) := by gcongr; omega
      _ = 2 ^ (w - j) * w ^ (q + 4) := by rw [← pow_succ', ← pow_succ]
      _ ≤ N := by rw [← hd]; exact Nat.mul_le_mul_left _ he
  · have h := (log_rate C K q w hw (by omega)).trans hlo
    calc
      _ = N * d * (C * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q)) := by ring
      _ ≤ N * d * 2 ^ L := Nat.mul_le_mul_left _ h
      _ = 2 ^ u * (d * d) := by rw [hu', ← hd]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr₀
  · change 4 * r ≤ d * 2 ^ (j + 3)
    rw [hd']
    nlinarith only [hr₁]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)
  (N r d b : ℕ) (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
    Nat.clog 2 (Fintype.card (Packet n r d) + 1) + 1 ≤ b)

def stamp (i : Fin n) (z : Fin b → Bool) : Prop :=
  z (A.reportPort r d b hb (.inl ())) = true ∧
    (∀ j, z (A.reportPort r d b hb (.inr (.inl j))) = i.val.testBit j.val) ∧
    ∀ k ∉ Set.range (A.reportPort r d b hb), z k = false

def readCounts (z : Fin b → Bool) (p : A.CountBit r d) : Bool :=
  z (A.reportPort r d b hb (.inr (.inr p)))

@[simp] theorem readCounts_encodeReport (R : A.Accepted (r := r) (d := d) hn (A.budget hn N)) :
    A.readCounts r d b hb (A.encodeReport hn N r d b hb (some R)) = A.countBits R.val :=
  funext (A.encodeReport_count hn N r d b hb R)

theorem guard_broadcast (hbudget : ∀ s : Packet n r d → A.I, A.budget hn N (A.report hn s))
    (i : Fin n) (z : Fin b → Bool) :
    A.stamp r d b hb i z ∧ A.guard hn i (A.readCounts r d b hb z) ↔
      ∃ R : A.Accepted (r := r) (d := d) hn (A.budget hn N),
        A.feasible hn R.val ∧ R.val.1 = i ∧ A.encodeReport hn N r d b hb (some R) = z := by
  rw [A.guard_iff hn N hbudget]
  constructor
  · rintro ⟨⟨hflag, hcut, hpad⟩, R, hf, hi, hcount⟩
    refine ⟨R, hf, hi, funext fun j => ?_⟩
    by_cases hj : j ∈ Set.range (A.reportPort r d b hb)
    · obtain ⟨_|k|p, rfl⟩ := hj
      · exact (A.encodeReport_flag hn N r d b hb R).trans hflag.symm
      · rw [encodeReport_cut, hi, hcut]
      · rw [encodeReport_count, hcount]
        rfl
    · exact (A.encodeReport_pad hn N r d b hb (some R) j hj).trans (hpad j hj).symm
  · rintro ⟨R, hf, rfl, rfl⟩
    exact ⟨⟨A.encodeReport_flag hn N r d b hb R, A.encodeReport_cut hn N r d b hb R,
      A.encodeReport_pad hn N r d b hb (some R)⟩, R, hf, rfl,
      (A.readCounts_encodeReport hn N r d b hb R).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B) (i : Fin (3 * r)) (c : M.Bits F → Bool)

theorem site_infeasible (R : P.Reports A hn B) (y : Fin (N / 4) → Bool)
    (hf : ¬ A.feasible hn R.val) : C.site i c R y = 0 := by
  classical
  have he := mt (A.feasible_symbols hn R.val N (T := Pin N l l r)).mpr hf
  unfold site Expansion.extraProcessor
  rw [Encoded.worker_eq]
  simp only [Encoded.localize, he, dite_false, ite_self, Finset.sum_const_zero]

theorem run_invalid (z : Fin l → Bool) (y : Fin (N / 4) → Bool) (hz : z ≠ fun _ => false)
    (hr : ∀ R : P.Reports A hn B, A.feasible hn R.val →
      A.encodeReport hn N r (B * P.count) l C.fits (some R) ≠ z) :
    C.run i c z y = 0 := by
  classical
  let e := A.encodeReport hn N r (B * P.count) l C.fits
  by_cases h : z ∈ Set.range e
  · obtain ⟨_|R, rfl⟩ := h
    · exact (hz (funext (A.encodeReport_none hn N r (B * P.count) l C.fits))).elim
    · unfold run Machine.branch
      rw [e.injective.extend_apply]
      exact C.site_infeasible i c R y (fun hf => hr R hf rfl)
  · unfold run Machine.branch
    exact Function.extend_apply' _ _ _ h

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install
variable {F : Type} [Field F]

private theorem pin_net {I J : Type} [Fintype I] [Fintype J] (a : J → I) :
    Weight F (fun x => if ∀ j, x (a j) = false then 1 else 0)
      (Fintype.card I + 4 * Fintype.card J + 17) := by
  have h := ((BNet.any F J).pull a).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert h using 1
  · funext x
    simp only [Function.comp_apply, decide_eq_true_eq, ← Bool.not_eq_true, ← not_exists, ite_not]
  · simp; omega

variable [Fintype F] {N l d B n r h g m : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

private abbrev Input (N l : ℕ) := Machine.Ports N l l → Bool
private abbrev Header (n : ℕ) := Unit ⊕ Fin (Nat.clog 2 n)
private abbrev port := A.reportPort r (B * P.count) l C.fits
private abbrev reportCode := A.encodeReport hn N r (B * P.count) l C.fits

def Handles (k : Fin n) (f : (Machine.Ports N l l → Bool) → F) : Prop :=
  ∀ i c (R : P.Reports A hn B) y, R.val.1 = k → A.feasible hn R.val →
    f (Sum.elim (C.code (some (i, c))) (Sum.elim (C.reportCode (some R)) y)) = C.site i c R y

private def head : Header n → Fin l
  | .inl _ => C.port (.inl ())
  | .inr j => C.port (.inr (.inl j))

private def parse (x : Header n → Bool) : Option (Fin n) :=
  if h : x (.inl ()) = true ∧ Processor.number (x ∘ Sum.inr) < n then
    some ⟨Processor.number (x ∘ Sum.inr), h.2⟩ else none

private theorem parse_report (R : P.Reports A hn B) :
    parse (C.reportCode (some R) ∘ C.head) = some R.val.1 := by
  have ht : Processor.number ((C.reportCode (some R) ∘ C.head) ∘ Sum.inr) = R.val.1.val := by
    simp only [Function.comp_def, head, reportCode, port, Expansion.encodeReport_cut]
    exact number_test _ (R.val.1.isLt.trans_le (Nat.le_pow_clog (by decide) _))
  unfold parse
  simp only [ht, Function.comp_apply, head, port, reportCode, Expansion.encodeReport_flag,
    R.val.1.isLt, and_self, dite_eq_left]

private abbrev Pad := {i : Fin l // i ∉ Set.range C.port}

private def good (k : Fin n) (z : Fin l → Bool) : Prop :=
  (∀ j : C.Pad, z j.val = false) ∧ A.guard hn k (A.readCounts r (B * P.count) l C.fits z)

private theorem good_iff (z : Fin l → Bool) (k : Fin n) (hk : parse (z ∘ C.head) = some k) :
    C.good k z ↔ ∃ R : P.Reports A hn B,
      A.feasible hn R.val ∧ R.val.1 = k ∧ C.reportCode (some R) = z := by
  rw [← A.guard_broadcast hn N r (B * P.count) l C.fits C.packets k z]
  unfold good
  apply and_congr_left'
  unfold parse at hk
  split at hk
  · rename_i h
    have he : Processor.number ((z ∘ C.head) ∘ Sum.inr) = k.val := congrArg Fin.val (Option.some.inj hk)
    have ht (j : Fin (Nat.clog 2 n)) : z (C.port (.inr (.inl j))) = k.val.testBit j.val := by
      rw [← he, test_number]
      rfl
    exact ⟨fun hb => ⟨h.1, ht, fun j hj => hb ⟨j, hj⟩⟩, fun hb j => hb.2.2 j.val j.property⟩
  · contradiction

private def broadcast (x : Input N l) : Fin l → Bool := fun j => x (.inr (.inl j))

private def step (f : Fin n → Input N l → F) : Option (Fin n) → Input N l → F
  | none, x => if ∀ j, x (.inr j) = false then 1 else 0
  | some k, x => if C.good k (broadcast x) then f k x else 0

private def runAt (f : Fin n → Input N l → F) (x : Input N l) : F :=
  C.step f (parse (broadcast x ∘ C.head)) x

private theorem runAt_zero (f : Fin n → Input N l → F) (ξ : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim ξ (Sum.elim (fun _ => false) y)) =
      if y = (fun _ => false) then 1 else 0 := by
  simp [runAt, broadcast, parse, step, funext_iff]

private theorem runAt_eq (f : Fin n → Input N l → F) (hf : ∀ k, C.Handles k (f k))
    (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim (C.code (some (i, c))) (Sum.elim z y)) = C.run i c z y := by
  by_cases hz : z = fun _ => false
  · have he : C.reportCode none = z := (funext (A.encodeReport_none hn N r _ l C.fits)).trans hz.symm
    rw [hz, runAt_zero, ← hz, ← he, run, Machine.branch, C.reportCode.injective.extend_apply]
    rfl
  change C.step f (parse (z ∘ C.head)) _ = _
  by_cases hvalid : ∃ R : P.Reports A hn B, A.feasible hn R.val ∧ C.reportCode (some R) = z
  · obtain ⟨R, hR, rfl⟩ := hvalid
    have hp := C.parse_report R
    have hg := (C.good_iff _ _ hp).mpr ⟨R, hR, rfl, rfl⟩
    rw [hp, run, Machine.branch, C.reportCode.injective.extend_apply]
    change (if C.good R.val.1 (C.reportCode (some R)) then _ else _) = C.site i c R y
    rw [ite_eq_left hg]
    exact hf _ i c R y rfl hR
  · rw [C.run_invalid i c z y hz (fun R h he => hvalid ⟨R, h, he⟩)]
    cases hp : parse (z ∘ C.head) with
    | none =>
      unfold step
      exact ite_eq_right (fun h => hz (funext (fun j => h (.inl j))))
    | some k =>
      have hh : ¬ C.good k z := by
        rintro h
        obtain ⟨R, hR, _, he⟩ := (C.good_iff z k hp).mp h
        exact hvalid ⟨R, hR, he⟩
      exact ite_eq_right hh

private theorem step_net (f : Fin n → Input N l → F)
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, Weight F (f k) m) (s : Option (Fin n)) :
    Weight F (C.step f s) (g + m + 50 * (l + l + N / 4 + 1)) := by
  let I := Machine.Ports N l l
  have hI : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
  cases s with
  | none =>
    have h := pin_net (F := F) (Sum.inr : Fin l ⊕ Fin (N / 4) → I)
    apply h.mono
    rw [hI, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | some k =>
    let pads : C.Pad → I := fun j => .inr (.inl j.val)
    let counts : A.CountBit r (B * P.count) → I := fun j => .inr (.inl (C.port (.inr (.inr j))))
    have hp : Fintype.card C.Pad ≤ l := by
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin l)
    have hc : Fintype.card (A.CountBit r (B * P.count)) ≤ Fintype.card I := by
      apply Fintype.card_le_of_injective counts
      intro i j he
      exact Sum.inr.inj (Sum.inr.inj (C.port.injective (Sum.inl.inj (Sum.inr.inj he))))
    have hw := (pin_net (F := F) pads).mul (((hg k).pull counts).mul (hf k))
    convert hw.mono (n := g + m + 50 * (l + l + N / 4 + 1)) (by rw [hI] at hc ⊢; omega) using 1
    funext x
    simp only [step, good, ite_mul, one_mul, zero_mul, broadcast, pads]
    by_cases hpad : ∀ j : C.Pad, x (.inr (.inl j.val)) = false
    · simp only [hpad, implies_true, true_and, ite_true]; rfl
    · simp only [hpad, false_and, ite_false]

def dispatchCost (n : ℕ) := 100 * (1 + Weight.switchCost (1 + Nat.clog 2 n))

theorem dispatch
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, ∃ f, Weight F f m ∧ C.Handles k f) :
    ∃ U v, C.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧
      v ≤ dispatchCost n * (g + m + (l + l + N / 4) + 1) := by
  choose f hm hsite using hf
  let I := Machine.Ports N l l
  let addr : Header n ⊕ I → I := Sum.elim (fun i => .inr (.inl (C.head i))) id
  have hs := Weight.switch (fun s => C.step f (parse s)) (fun s => C.step_net f hg hm (parse s))
  have hrun : Weight F (C.runAt f) (dispatchCost n * (g + m + (l + l + N / 4) + 1)) := by
    apply (hs.pull addr).mono
    have hi : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
    have hh : 1 + Nat.clog 2 n ≤ l := by have := C.fits; omega
    simp only [Header, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold dispatchCost
    ring_nf
    omega
  obtain ⟨v, hv, net⟩ := hrun (Machine.tape N l l) (Machine.address N l l).symm
  refine ⟨_, v, ?_, net, hv⟩
  have he (ξ z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
      bits (Machine.tape N l l) (Machine.feed ξ z y) ∘ (Machine.address N l l).symm =
        Sum.elim ξ (Sum.elim z y) := by
    funext j
    rw [Function.comp_apply, Machine.bits_feed, Equiv.apply_symm_apply]
  constructor
  · simp only [pad, he, runAt_zero, ite_true]
  · intro i c z y
    simpa only [he] using C.runAt_eq f hsite i c z y

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Machine Filter

variable {F : Type} [Field F] [Fintype F]

def ControlBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ n h C Q : ℕ, ∀ hn : 2 ≤ n, 0 < h → 4 ≤ C → ∀ A : Expansion F n h,
    ∃ k : ℕ, ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ fa : Machine.Ports N l l → Label n r,
        (∀ z, multiplicity fa z * r ^ n ≤ 4 * N) →
        (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) →
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ M : Bank (Fin n), M.budget F ≤ N * w ^ Q → r ^ n ≤ C * N * d →
          (∀ i, 100 * C * N * d ≤ 2 ^ M.width i * r) →
          Nonempty (Controller P A hn M B) →
          ∃ (S : Controller P A hn M B) (U : Val (tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (tape N l l) .unit U v ∧ v ≤ N * w ^ k

theorem programmable_of_control (hctrl : ControlBound F) (K q : ℕ) :
    Programmable F (Cheap F K q) := by
  intro C hC n h hn hh A
  obtain ⟨k, hk⟩ := hctrl n h C (q + 8) hn hh hC A
  obtain ⟨δ, _, hs⟩ := Diagonal.scales C n h (Fintype.card A.I) hC hn
  refine ⟨k, ?_⟩
  filter_upwards [hk, hs, scales F n (1000000 * C) K q hn, eventually_ge_atTop (64 * n)] with w ctrl sc hb hw
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let d := 2 ^ (w / (32 * n))
  let l := N / 2048
  let B := (3 * r + d - 1) / d
  have ⟨hd, hd', _⟩ := batch_floor w n
  have s : Diagonal.Scales C n h (Fintype.card A.I) N r l l d 0 B :=
    sc.2 d 0 hd hd' (by simp)
  have hr : 16 ≤ r := by
    have ht : 4 ≤ w / (16 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.pow_le_pow_right (n := 2) (by decide) ht
  obtain ⟨M, hm, hbit, hspec⟩ := hb
  have hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l := by
    have hsq : r ^ 2 ≤ l := (Nat.pow_le_pow_right (by omega) hn).trans s.labels
    have hlin : 2 * (1 + 3 * r) ≤ l := by nlinarith
    change Fintype.card (M.Bits F) ≤ l / 2 at hbit
    omega
  have hsize : r ^ n ≤ C * N * d :=
    s.labels.trans ((by omega : l ≤ N).trans
      ((Nat.le_mul_of_pos_left N (by omega : 0 < C)).trans (Nat.le_mul_of_pos_right _ hd)))
  have hwidth : ∀ i, 1000000 * C * N * d * rate K q (N + 2) ≤ 2 ^ M.width i * r := by
    intro i
    rw [rate, show 1 + (N + 2) = N + 3 by omega]
    exact (hspec i).1
  have hrepeat (i : Fin n) : B ≤ 2 ^ M.repetitions i :=
    (Nat.mul_le_mul_right_iff hd).mp (s.copies.trans (by rw [mul_comm _ d]; exact (hspec i).2))
  intro fa hf hf'
  let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
  by_cases hex : Nonempty (Controller P A hn M B)
  · have hroom (i : Fin n) : 100 * C * N * d ≤ 2 ^ M.width i * r := by
      calc
        _ ≤ 1000000 * C * N * d := by gcongr; decide
        _ ≤ 1000000 * C * N * d * rate K q (N + 2) := Nat.le_mul_of_pos_right _ (by unfold rate; omega)
        _ ≤ _ := hwidth i
    obtain ⟨S, U, v, hu, hnet, hv⟩ := ctrl fa hf hf' M hm hsize hroom hex
    refine ⟨U, S.pad, v, hu.1, hnet, hv, ?_⟩
    intro _ D hD G _ had T hcol ht hc hcode
    exact S.programs T (Format.ofScheme_eq T hcol ht) had
      (bill_bound T M hc hD s.pos hsize hwidth) hrepeat hcode U hu
  · obtain ⟨v, hv, hnet⟩ := DNet.discard F (tape N l l)
    let pad := (bits (tape N l l)).symm (fun _ => false)
    refine ⟨fun _ _ => 1, pad, v, rfl, hnet, ?_, ?_⟩
    · rw [wd_word] at hv
      exact (hv.trans s.tape).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < w) _))
    · intro _ D hD G _ _ T hcol ht hc hcode
      have he := controller_exists T M hcode hl (bill_bound T M hc hD s.pos hsize hwidth)
      rw [Format.ofScheme_eq T hcol ht] at he
      exact (hex he).elim

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Filter
variable {F : Type} [Field F] [Fintype F] {n h : ℕ}

private theorem packet_count (w n C h : ℕ) (hn : 2 ≤ n) (hw : 12 * C + 8 ≤ w) :
    let N := 2 ^ w
    let r := 2 ^ (w / (16 * n))
    let d := 2 ^ (w / (32 * n))
    let B := (3 * r + d - 1) / d
    r ^ 6 ≤ N ∧ Fintype.card (Packet n r (B * rounds n r h (12 * (C * N * d)))) < N ^ 8 := by
  intro N r d B
  have hw' : w < N := Nat.lt_two_pow_self
  have hr : 0 < r := by unfold r; positivity
  have ht (j : ℕ) (hj : j ≤ 16 * n) : r ^ j ≤ N := by
    unfold r N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self w _))
  have hrN : r ≤ N := by simpa using ht 1 (by omega)
  have hdN : d ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self w _)
  have hb : B ≤ N ^ 2 := by
    have hb' : B ≤ 3 * r + d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    nlinarith
  have hg : rounds n r h (12 * (C * N * d)) ≤ N ^ 3 := by
    unfold rounds
    calc
      _ ≤ (12 * C) * N * d + 1 := by rw [← mul_assoc, ← mul_assoc]; exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
      _ ≤ (12 * C) * N * N + N * N := by gcongr; nlinarith
      _ = (12 * C + 1) * N * N := by ring
      _ ≤ N ^ 3 := by rw [pow_succ, pow_two]; gcongr; omega
  refine ⟨ht 6 (by omega), ?_⟩
  simp only [Packet, Template, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ N * N * (N ^ 2 * N ^ 3) := by have := ht n (by omega); gcongr
    _ = N ^ 7 := by ring
    _ < N ^ 8 := Nat.pow_lt_pow_right (by omega) (by decide)

theorem dispatch_scale (A : Expansion F n h) (hn : 2 ≤ n) (C k : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ (fa : Machine.Ports N l l → Label n r) (M : Bank (Fin n)),
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ S : Controller P A hn M B,
          (∀ i, ∃ f, Install.Weight F f (N * w ^ k) ∧ S.Handles i f) →
          ∃ (U : Val (Machine.tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧ v ≤ N * w ^ (max k 5 + 1) := by
  classical
  let c := Controller.dispatchCost n
  let t := ∑ s, ∑ i, A.cross s i
  filter_upwards [eventually_ge_atTop (100000000 + n + 12 * C + 8 + Fintype.card A.I + t + 6 * c)] with w hw
  intro N r d l B fa M P S hsite
  have hc (s) (i) : A.cross s i ≤ w := by
    have he : A.cross s i ≤ t := le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun s => ∑ i, A.cross s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    omega
  have ⟨hr, hcount⟩ := packet_count w n C h hn (by omega)
  obtain ⟨U, v, hu, hnet, hv⟩ := S.dispatch
    (A.guard_size hn w (by omega) (by omega) (by omega) hc (by positivity) hr hcount) hsite
  refine ⟨U, v, hu, hnet, hv.trans ?_⟩
  have hw' : 0 < w := by omega
  let m := N * w ^ (max k 5)
  have hb (i : ℕ) (hi : i ≤ max k 5) : N * w ^ i ≤ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw' hi)
  have h₁ := hb 5 (le_max_right k 5)
  have h₂ := hb k (le_max_left k 5)
  have h₃ : N ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have : 0 < N := by unfold N; positivity
  calc
    _ ≤ c * (6 * m) := by apply Nat.mul_le_mul_left; change N * w ^ 5 + _ + _ + _ ≤ _; omega
    _ = (6 * c) * m := by ring
    _ ≤ w * m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold m; rw [pow_succ]; ring

end OAI.LinearAlgebra.MatrixExponent.Processor
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack

structure Device {F : Type} [Field F] (T : Table F) (t : ℕ) where
  diagram : Diagram F (copies T.1 (2 ^ t)) (copies T.2.1 (2 ^ t))
  eval : diagram.eval = (BatchDescent.Stack.tensor T (2 ^ t)).2.2
  name : Transcript.Ports T ↪ diagram.V
  exposed : ∀ p : Transcript.Ports (BatchDescent.Stack.tensor T (2 ^ t)),
    Packing.portEnd diagram p = name ((BatchDescent.Stack.pin T (2 ^ t)) p).2
  adj : diagram.V → Finset diagram.V
  sym : ∀ v w, w ∈ adj v → v ∈ adj w
  degree : ∀ v, (adj v).card ≤ 4
  linked : ∀ e, diagram.target e ∈ adj (diagram.source e)
  loopless : ∀ e, diagram.source e ≠ diagram.target e
  arity : ∀ v, diagram.arity v ≤ 4 * 2 ^ t
  size : Fintype.card diagram.V ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ}
  (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

abbrev built := (BatchDescent.Stack.gathered G c).plug (fun v => (f v.2).diagram)

abbrev Location := Σ v, (f v).diagram.V

namespace Device

def endpoint : G.End ↪ Location G f :=
  G.portEquiv.symm.toEmbedding.trans ((Function.Embedding.refl G.V).sigmaMap fun v => (f v).name)

theorem exact_value : (built G f c).eval = power G.eval n :=
  ((BatchDescent.Stack.gathered G c).eval_plug _ (fun v => (f v.2).eval)).trans
    ((BatchDescent.Stack.eval_gathered G c).trans (G.eval_replicate c))

def place : (built G f c).V ≃ Location G f × Cell h where
  toFun z := (⟨z.1.2, z.2⟩, z.1.1)
  invFun z := ⟨(z.2, z.1.1), z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def partner (z : Location G f) :=
  if h : ∃ e, endpoint G f e = z then endpoint G f (other G h.choose) else z

theorem partner_end (e : G.End) :
    partner G f (endpoint G f e) = endpoint G f (other G e) := by
  have he : ∃ d, endpoint G f d = endpoint G f e := ⟨e, rfl⟩
  simp only [partner, dite_eq_left he, (endpoint G f).injective he.choose_spec]

theorem partner_involution : Function.Involutive (partner G f) := by
  intro z
  by_cases he : ∃ e, endpoint G f e = z
  · obtain ⟨e, rfl⟩ := he
    rw [partner_end, partner_end]
    rcases e with (i|e)|(j|e) <;> rfl
  · have eq : partner G f z = z := dite_eq_right he
    rw [eq, eq]

def neighbors (z : Location G f) : Finset (Location G f) :=
  insert (partner G f z) (((f z.1).adj z.2).image (Sigma.mk z.1))

theorem sym_neighbors (v w : Location G f) (h : w ∈ neighbors G f v) :
    v ∈ neighbors G f w := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert.mpr (.inl (partner_involution G f v).symm)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem (Sigma.mk v.1) ((f v.1).sym _ _ hx))

theorem neighbors_bound (v : Location G f) : (neighbors G f v).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ((f v.1).degree _)) 1)

theorem outer_source (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).source (.inl ((i, j), e))) = (endpoint G f (.inl (.inr e)), i) := by
  let p := G.src.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inl k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inl p.2)⟩, i)
  rw [(f p.1).exposed]
  simp [BatchDescent.Stack.pin, k]

theorem outer_target (i : Cell h) (j : Fin (2 ^ t)) (e : G.E) :
    place G f c ((built G f c).target (.inl ((i, j), e))) = (endpoint G f (.inr (.inr e)), i) := by
  let p := G.dst.symm (.inr e)
  let k := (Diagonal.port (G.table p.1).2.1 (2 ^ t)).symm (j, p.2)
  change ((⟨p.1, portEnd (f p.1).diagram (.inr k)⟩ : Location G f), i) =
    (⟨p.1, (f p.1).name (.inr p.2)⟩, i)
  rw [(f p.1).exposed]
  simp [BatchDescent.Stack.pin, k]

theorem wires (e : (built G f c).E) :
    let p := place G f c ((built G f c).source e)
    let q := place G f c ((built G f c).target e)
    q.2 = p.2 ∧ q.1 ∈ neighbors G f p.1 := by
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · rw [outer_source, outer_target]
    exact ⟨rfl, mem_insert.mpr (.inl (partner_end G f (.inl (.inr e))).symm)⟩
  · exact ⟨rfl, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).linked e))⟩

theorem built_loopless (e : (built G f c).E) :
    (built G f c).source e ≠ (built G f c).target e := by
  intro he
  rcases e with ⟨⟨i, j⟩, e⟩ | ⟨⟨i, v⟩, e⟩
  · have eq := congrArg (place G f c) he
    rw [outer_source, outer_target] at eq
    cases (endpoint G f).injective (congrArg Prod.fst eq)
  · exact (f v).loopless e (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem location_bound : Fintype.card (Location G f) ≤ 4 * G.cost * (t + 1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ v, 4 * (1 + G.arity v) * (t + 1) :=
      sum_le_sum fun v _ => by simpa [Diagram.arity, add_assoc] using (f v).size
    _ = _ := by rw [Diagram.cost, mul_sum, sum_mul]

abbrev board : Board F (copies a n) (copies b n) h where
  V := Location G f
  diagram := built G f c
  place := place G f c
  one := (place G f c).injective
  adj := neighbors G f
  sym := sym_neighbors G f
  edge := wires G f c
  charge _ := 4 * (2 : ℝ) ^ t
  cover z := by
    change ((f z.1.2).diagram.arity z.2 : ℝ) ≤ _
    exact_mod_cast (f z.1.2).arity z.2

theorem seats_bound : (board G f c).seats ≤ 4 * G.cost * (t + 1) * 2 ^ h :=
  Nat.mul_le_mul_right _ (location_bound G f)

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    (board G f c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (board G f c).seats) θ := by
  have size : Fintype.card (built G f c).V = (board G f c).seats := by
    rw [Fintype.card_congr (place G f c), Fintype.card_prod, card_cell]
    rfl
  refine ⟨neighbors_bound G f, ?_, ?_, ?_⟩
  · change (∑ _ : (built G f c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (built G f c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨?_, .inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩
    have hD' : (8 : ℝ) ≤ D := by exact_mod_cast hD
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]

end Device
end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Finset Packing Transcript BatchDescent.Stack
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ}

namespace Butterfly

private abbrev dim (T : Table F) (_ : Unit) := Nat.clog 2 (wd T.1 + wd T.2.1)
private abbrev Site (T : Table F) (t : ℕ) := Node (t := t) (dim T)
private abbrev Pin (T : Table F) (t : ℕ) := Ports (tensor T (2 ^ t))
private abbrev Link (T : Table F) (t : ℕ) := Fin t × Pin T t

private def idx (t : ℕ) : Fin (2 ^ t) ≃ Cell t := Fintype.equivOfCardEq (by simp [Cell])

private def addr (T : Table F) : Ports T ↪ Σ j, Cell (dim T j) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Ports, Fintype.card_sum, card_slots, Fintype.card_sigma, card_cell, dim, sum_const,
      card_univ, Fintype.card_unit, one_smul]
    exact Nat.le_pow_clog (by decide) _))

private def terminal (T : Table F) (t : ℕ) : Ports T ↪ Site T t :=
  ⟨fun p => (addr T p, Fin.last t), fun _ _ h => (addr T).injective (congrArg Prod.fst h)⟩

variable (hd : ∀ j, dim T j ≤ t)

private def loc (k : Fin (t + 1)) (p : Pin T t) : Site T t :=
  Node.atLayer hd k (idx t (pin T _ p).1) (addr T (pin T _ p).2)

private def base (i : Fin (2 ^ t)) : Site T t := Node.start hd () (idx t i)

private theorem first (i : Fin (2 ^ t)) (p : Ports T) :
    loc hd 0 ((pin T _).symm (i, p)) = base hd i := by
  simp only [loc, Equiv.apply_symm_apply, Node.layer_zero, base]

private theorem last (p : Pin T t) : loc hd (Fin.last t) p = terminal T t ((pin T _ p).2) := by
  rw [loc, Node.layer_last]; rfl

private def code (k : Fin (t + 1)) (p : Pin T t) : Cell t :=
  Node.residue k.val (addr T (pin T _ p).2).1 (idx t (pin T _ p).1) (addr T (pin T _ p).2).2

private theorem unique {i j : Fin (t + 1)} {p q : Pin T t}
    (hl : loc hd i p = loc hd j q) (hc : code i p = code j q) : i = j ∧ p = q := by
  obtain ⟨hk, hx, hp⟩ := Node.layer_inj hd hl hc
  exact ⟨hk, (pin T _).injective (Prod.ext ((idx t).injective hx) ((addr T).injective hp))⟩

private theorem capacity {X : Type} [Fintype X]
    (f : X → Pin T t) (hf : Function.Injective f)
    (k : Fin t → Fin (t + 1)) (hk : Function.Injective k) (v : Site T t) :
    Fintype.card {q : X ⊕ Link T t // Sum.elim (fun x => loc hd (Fin.last t) (f x))
      (fun e => loc hd (k e.1) e.2) q = v} ≤ 2 * 2 ^ t := by
  let key : X ⊕ Link T t → Cell t ⊕ Cell t := Sum.elim
    (fun x => .inl (code (Fin.last t) (f x))) (fun e => .inr (code (k e.1) e.2))
  refine le_trans ?_ (show Fintype.card (Cell t ⊕ Cell t) ≤ 2 * 2 ^ t by simp [two_mul, Cell])
  refine Fintype.card_le_of_injective (fun q => key q.val) ?_
  rintro ⟨x | e, hx⟩ ⟨y | j, hy⟩ h
  · exact Subtype.ext (congrArg Sum.inl (hf (unique hd (hx.trans hy.symm) (Sum.inl.inj h)).2))
  · cases h
  · cases h
  · obtain ⟨ha, hp⟩ := unique hd (hx.trans hy.symm) (Sum.inr.inj h)
    exact Subtype.ext (congrArg Sum.inr (Prod.ext (hk ha) hp))

private def src : slots (copies T.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inl i)) (fun e => loc hd e.1.castSucc e.2)

private def dst : slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Site T t :=
  Sum.elim (fun i => loc hd (Fin.last t) (.inr i)) (fun e => loc hd e.1.succ e.2)

private abbrev X (T : Table F) (t : ℕ) := slots (copies T.1 (2 ^ t)) ⊕ Link T t → Bool
private abbrev Y (T : Table F) (t : ℕ) := slots (copies T.2.1 (2 ^ t)) ⊕ Link T t → Bool

private def read (x : X T t) (y : Y T t) (k : Fin (t + 1)) (p : Pin T t) : Bool :=
  Fin.lastCases (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl) p) (fun k => x (.inr (k, p))) k

private def weight (v : Site T t) (x : X T t) (y : Y T t) : F :=
  if ∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2 then
    ∏ i ∈ univ.filter (fun i => base hd i = v),
      sample T (fun p => read x y 0 ((pin T _).symm (i, p)))
  else 0

private theorem local_weight : Diagram.Local (src hd) (dst hd) (weight hd) := by
  intro v x y x' y' hx hy
  have hr (k : Fin (t + 1)) (p : Pin T t) (h : loc hd k p = v) :
      read x y k p = read x' y' k p := by
    induction k using Fin.lastCases with
    | last =>
      simp only [read, Fin.lastCases_last]
      cases p with
      | inl i => exact hx (.inl i) h
      | inr i => exact hy (.inl i) h
    | cast k =>
      simp only [read, Fin.lastCases_castSucc]
      exact hx (.inr (k, p)) h
  have hc : (∀ e : Link T t, dst hd (.inr e) = v → y (.inr e) = read x y e.1.succ e.2) ↔
      (∀ e : Link T t, dst hd (.inr e) = v → y' (.inr e) = read x' y' e.1.succ e.2) := by
    refine forall_congr' fun e => imp_congr_right fun he => ?_
    rw [hy _ he, hr _ _ he]
  simp only [weight, hc]
  split
  · refine prod_congr rfl fun i hi => congrArg (sample T) (funext fun p => ?_)
    exact hr _ _ ((first hd i p).trans (mem_filter.mp hi).2)
  · rfl

private abbrev network := Diagram.ofLocal (src hd) (dst hd) (weight hd)

private theorem evaluate : (network hd).eval = (tensor T (2 ^ t)).2.2 := by
  funext x y
  let f : Pin T t → Bool := Sum.elim (bits (copies T.1 (2 ^ t)) x) (bits (copies T.2.1 (2 ^ t)) y)
  let z₀ : Link T t → Bool := fun e => f e.2
  let val (z : Link T t → Bool) := read (Sum.elim (bits (copies T.1 (2 ^ t)) x) z) (Sum.elim (bits (copies T.2.1 (2 ^ t)) y) z)
  have end_val (z) (p) : val z (Fin.last t) p = f p := by
    simp only [val, read, Fin.lastCases_last]
    cases p <;> rfl
  have before (z) (i : Fin t) (p) : val z i.castSucc p = z (i, p) := by
    simp [val, read]
  have good (k : Fin (t + 1)) (p) : val z₀ k p = f p := by
    induction k using Fin.lastCases with
    | last => exact end_val _ _
    | cast k => exact before z₀ k p
  have forced (z : Link T t → Bool) (h : ∀ e, z e = val z e.1.succ e.2) : z = z₀ := by
    funext ⟨k, p⟩
    have eq (i : Fin (t + 1)) : val z i p = f p := by
      induction i using Fin.reverseInduction with
      | last => exact end_val _ _
      | cast i ih => exact (before z i p).trans ((h (i, p)).trans ih)
    exact (h (k, p)).trans (eq k.succ)
  have hw (v) (z : Link T t → Bool) : (network hd).vertex x y z v =
      if ∀ e, dst hd (.inr e) = v → z e = val z e.1.succ e.2 then
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => val z 0 ((pin T _).symm (i, p))) else 0 :=
    Diagram.vertex_ofLocal _ _ _ (local_weight hd) x y z v
  unfold Diagram.eval
  rw [sum_eq_single z₀]
  · have ht (v) : (network hd).vertex x y z₀ v =
        ∏ i ∈ univ.filter (fun i => base hd i = v),
          sample T (fun p => f ((pin T _).symm (i, p))) := by
      rw [hw, ite_eq_left (fun e _ => (good _ _).symm)]
      simp only [good]
    simp_rw [ht]
    rw [prod_fiberwise, ←sample_tensor]
    simp only [sample, f, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
  · intro z _ hne
    have h : ¬∀ e, z e = val z e.1.succ e.2 := fun h => hne (forced z h)
    push Not at h
    obtain ⟨e, he⟩ := h
    refine prod_eq_zero (mem_univ (dst hd (.inr e))) ?_
    rw [hw, ite_eq_right (fun h => he (h e rfl))]
  · simp

private theorem arity (v : Site T t) : (network hd).arity v ≤ 4 * 2 ^ t := by
  rw [Diagram.arity_ofLocal]
  have h₁ := capacity hd Sum.inl Sum.inl_injective Fin.castSucc (Fin.castSucc_injective _) v
  have h₂ := capacity hd Sum.inr Sum.inr_injective Fin.succ (Fin.succ_injective _) v
  convert! Nat.add_le_add h₁ h₂ using 1 <;> first | omega | congr! 3

omit [Field F] in
private theorem size (T : Table F) (t : ℕ) :
    Fintype.card (Site T t) ≤ 4 * (1 + wd T.1 + wd T.2.1) * (t + 1) := by
  simp only [Site, Node, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, card_cell, dim,
    sum_const, card_univ, Fintype.card_unit, one_smul]
  apply Nat.mul_le_mul_right
  by_cases h : wd T.1 + wd T.2.1 = 0
  · simp only [h, Nat.clog_zero_right, pow_zero]; omega
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def make : Device T t where
  diagram := network hd
  eval := evaluate hd
  name := terminal T t
  exposed p := by cases p <;> exact last hd _
  adj v := (Node.links v).filter (fun w => v ∈ Node.links w)
  sym _ _ hw := mem_filter.mpr ⟨(mem_filter.mp hw).2, (mem_filter.mp hw).1⟩
  degree v := (card_filter_le ..).trans (Node.links_card v)
  linked e := mem_filter.mpr
    ⟨Node.layer_link hd _ _ (.inl rfl) _ _, Node.layer_link hd _ _ (.inr rfl) _ _⟩
  loopless e he := by
    have := congrArg (fun v : Site T t => v.2.val) he
    change e.1.val = e.1.val + 1 at this
    omega
  arity := arity hd
  size := size T t

end Butterfly

theorem device (T : Table F) (t : ℕ) (_ht : 0 < t) (bound : wd T.1 + wd T.2.1 ≤ 2 ^ t) :
    Nonempty (Device T t) :=
  ⟨Butterfly.make (fun _ => Nat.clog_le_of_le_pow bound)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)

def pair (e : ((D.diagram)).E) := (((D.diagram)).source e, ((D.diagram)).target e)
abbrev Link := Set.range D.pair
def link (e : ((D.diagram)).E) : D.Link := ⟨D.pair e, e, rfl⟩

abbrev Line := (D.Link × Bool) ⊕ Ports T

def site : D.Line → ((D.diagram)).V
  | .inl (e, b) => cond b e.val.2 e.val.1
  | .inr p => D.name p

def side : D.Line → Bool
  | .inl (_, b) => b
  | .inr p => p.isRight

def width : D.Line → ℕ
  | .inl (e, _) => Fintype.card {i // D.link i = e}
  | .inr _ => 2 ^ t

theorem width_pos (l : D.Line) : 0 < D.width l := by
  rcases l with ⟨e, b⟩|p
  · obtain ⟨i, hi⟩ := e.property
    exact Fintype.card_pos_iff.mpr ⟨⟨i, Subtype.ext hi⟩⟩
  · exact Nat.two_pow_pos _

def bundle : ((D.diagram)).E ≃ Σ e : D.Link, Fin (Fintype.card {i // D.link i = e}) :=
  (Equiv.sigmaFiberEquiv D.link).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

abbrev Bit := Σ l, Fin (D.width l)

def inside (e : ((D.diagram)).E) (b : Bool) : ((D.diagram)).End := cond b (.inr (.inr e)) (.inl (.inr e))

def decode : D.Bit → ((D.diagram)).End
  | ⟨.inl (e, b), i⟩ => D.inside (D.bundle.symm ⟨e, i⟩) b
  | ⟨.inr p, i⟩ => boundaryEnd ((D.diagram)) ((BatchDescent.Stack.pin T _).symm (i, p))

def internal (e : ((D.diagram)).E) (b : Bool) : D.Bit := ⟨.inl (D.link e, b), (D.bundle e).2⟩

def exposedPin (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) : D.Bit :=
  let q := BatchDescent.Stack.pin T (2 ^ t) p
  ⟨.inr q.2, q.1⟩

def encode : ((D.diagram)).End → D.Bit
  | .inl (.inl p) => D.exposedPin (.inl p)
  | .inr (.inl p) => D.exposedPin (.inr p)
  | .inl (.inr e) => D.internal e false
  | .inr (.inr e) => D.internal e true

@[simp] theorem encode_inside (e : ((D.diagram)).E) (b : Bool) : D.encode (D.inside e b) = D.internal e b := by
  cases b <;> rfl

@[simp] theorem encode_boundary (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.encode (boundaryEnd ((D.diagram)) p) = D.exposedPin p := by cases p <;> rfl

private theorem decode_internal (e : ((D.diagram)).E) (b : Bool) : D.decode (D.internal e b) = D.inside e b :=
  congrArg (fun k => D.inside k b) (D.bundle.symm_apply_apply e)

private theorem decode_outer (p : Ports (BatchDescent.Stack.tensor T (2 ^ t))) :
    D.decode (D.exposedPin p) = boundaryEnd ((D.diagram)) p :=
  congrArg (boundaryEnd ((D.diagram))) ((BatchDescent.Stack.pin T _).symm_apply_apply p)

def codec : ((D.diagram)).End ≃ D.Bit where
  toFun := D.encode
  invFun := D.decode
  left_inv
    | .inl (.inl p) => D.decode_outer (.inl p)
    | .inr (.inl p) => D.decode_outer (.inr p)
    | .inl (.inr e) => D.decode_internal e false
    | .inr (.inr e) => D.decode_internal e true
  right_inv q := by
    rcases q with ⟨⟨e, b⟩|p, i⟩
    · rw [decode, encode_inside]
      exact congrArg (fun p => (⟨.inl (p.1, b), p.2⟩ : D.Bit)) (D.bundle.apply_symm_apply ⟨e, i⟩)
    · rw [decode, encode_boundary]
      exact congrArg (fun q => (⟨.inr q.2, q.1⟩ : D.Bit))
        ((BatchDescent.Stack.pin T _).apply_symm_apply (i, p))

theorem site_codec (e : ((D.diagram)).End) : D.site (D.codec e).1 = ((D.diagram)).station e := by
  rcases e with (i|e)|(i|e)
  · exact (D.exposed (.inl i)).symm
  · rfl
  · exact (D.exposed (.inr i)).symm
  · rfl

theorem side_codec (e : ((D.diagram)).End) : D.side (D.codec e).1 = e.isRight := by
  rcases e with (i|e)|(i|e) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
open Assembly Coloring Transcript Packing Finset
open scoped Classical

variable {F : Type} [Field F] {T : Table F} {t : ℕ} (D : Device T t)

private def neighbor (v : ((D.diagram)).V) : ↥(D.adj v) ↪ Fin 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using D.degree v))

private def number (v w : ((D.diagram)).V) := if h : w ∈ D.adj v then D.neighbor v ⟨w, h⟩ else 0

private theorem number_inj {v w x y : ((D.diagram)).V} (hw : w ∈ D.adj v) (hy : y ∈ D.adj x)
    (he : v = x) (hn : D.number v w = D.number x y) : w = y := by
  subst x
  simp only [number, dite_eq_left hw, dite_eq_left hy] at hn
  exact congrArg Subtype.val ((D.neighbor _).injective hn)

theorem linked_at (c : D.Link) : c.val.2 ∈ D.adj c.val.1 := by
  obtain ⟨e, he⟩ := c.property
  rw [← he]; exact D.linked e

private def code : Option (Bool × Fin 4) ↪ B 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simp))

def slot : D.Line → B 4
  | .inl (c, b) => code (some (b, D.number (D.site (.inl (c, b))) (D.site (.inl (c, !b)))))
  | .inr _ => code none

theorem slot_inj {x y : D.Line} (hv : D.site x = D.site y) (hs : D.slot x = D.slot y) : x = y := by
  rcases x with ⟨c, b⟩|p <;> rcases y with ⟨d, a⟩|q
  · obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj (code.injective hs))
    have hc := D.linked_at c
    have hd := D.linked_at d
    have eq : c = d := by
      apply Subtype.ext
      cases b
      · exact Prod.ext hv (D.number_inj hc hd hv he)
      · exact Prod.ext (D.number_inj (D.sym _ _ hc) (D.sym _ _ hd) hv he) hv
    rw [eq]
  · cases code.injective hs
  · cases code.injective hs
  · exact congrArg Sum.inr (D.name.injective hv)

def line (v : ((D.diagram)).V) (s : B 4) : Option D.Line :=
  if h : ∃ p, D.site p = v ∧ D.slot p = s then some h.choose else none

theorem line_eq (v : ((D.diagram)).V) (s : B 4) (p : D.Line) :
    D.line v s = some p ↔ D.site p = v ∧ D.slot p = s := by
  unfold line
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he =>
      D.slot_inj (h.choose_spec.1.trans he.1.symm) (h.choose_spec.2.trans he.2.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨p, e⟩)

def sizeAt (v : ((D.diagram)).V) (s : B 4) := (D.line v s).elim 0 D.width

theorem sizeAt_slot (v : ((D.diagram)).V) (l : D.Line) (h : D.site l = v) :
    D.sizeAt v (D.slot l) = D.width l := by
  rw [sizeAt, (D.line_eq ..).mpr ⟨h, rfl⟩]; rfl

def localBit (v : ((D.diagram)).V) (p : ((D.diagram)).Port v) := D.codec (((D.diagram)).portEquiv ⟨v, p⟩)

theorem local_site (v : ((D.diagram)).V) (p : ((D.diagram)).Port v) : D.site (D.localBit v p).1 = v := by
  rw [localBit, site_codec, Diagram.station_port]

def address (v : ((D.diagram)).V) (p : ((D.diagram)).Port v) : Σ s, Fin (D.sizeAt v s) :=
  ⟨D.slot (D.localBit v p).1, (D.localBit v p).2.cast (D.sizeAt_slot _ _ (D.local_site v p)).symm⟩

theorem bijective (v : ((D.diagram)).V) : Function.Bijective (D.address v) := by
  constructor
  · intro a b he
    have h := D.slot_inj ((D.local_site _ a).trans (D.local_site _ b).symm) (congrArg Sigma.fst he)
    have e : D.localBit v a = D.localBit v b := Sigma.ext h
      ((Fin.heq_ext_iff (congrArg D.width h)).mpr (congrArg (fun i => i.2.val) he))
    exact eq_of_heq (Sigma.mk.inj (((D.diagram)).portEquiv.injective (D.codec.injective e))).2
  · rintro ⟨s, i⟩
    cases h : D.line v s with
    | none => have := i.isLt; simp [sizeAt, h] at this
    | some l =>
      obtain ⟨hv, hs⟩ := (D.line_eq ..).mp h
      have hw : D.sizeAt v s = D.width l := by rw [sizeAt, h]; rfl
      obtain ⟨⟨u, p⟩, he⟩ := (((D.diagram)).portEquiv.trans D.codec).surjective ⟨l, i.cast hw⟩
      change D.localBit u p = _ at he
      have hu : u = v := (D.local_site u p).symm.trans (he ▸ hv)
      subst u
      refine ⟨p, ?_⟩
      have h₁ : (D.address v p).1 = s := (congrArg (fun k : D.Bit => D.slot k.1) he).trans hs
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (D.sizeAt v) h₁)).mpr
        (congrArg (fun k : D.Bit => k.2.val) he))

abbrev Guide := B 4 → Option (B 3 × B 0 × B 4)

def pattern (v : ((D.diagram)).V) (g : Guide) : Assembly.Pattern F 3 0 4 where
  width _ := D.sizeAt v
  direction _ s := (D.line v s).elim false D.side
  peer _ := g
  value _ x := sample (((D.diagram)).table v) (fun p => x (D.address v p).1 (D.address v p).2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Device
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Assembly Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ}

def emptyPattern (F : Type) [Field F] : Assembly.Pattern F 3 0 4 where
  width _ _ := 0
  direction _ _ := false
  peer _ _ := none
  value _ _ := 1

structure Codec (G : Diagram F a b) (f : ∀ v, Device (G.table v) t) (ℓ : ℕ) where
  decode : B ℓ → Assembly.Pattern F 3 0 4
  label : ∀ v, (f v).diagram.V → Device.Guide → B ℓ
  read : ∀ v z a, decode (label v z a) = (f v).pattern z a
  blank : B ℓ
  empty : decode blank = emptyPattern F

theorem codec (G : Diagram F a b) (ht : 0 < t) (bound : ∀ v, G.arity v ≤ 2 ^ t)
    {M : ℕ} (hc : (univ.image G.table).card ≤ M) :
    ∃ f : ∀ v, Device (G.table v) t,
      Nonempty (Codec G f (Nat.clog 2 (1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide))) := by
  let L := univ.image G.table
  have hwidth (T : L) : wd T.val.1 + wd T.val.2.1 ≤ 2 ^ t := by
    obtain ⟨v, _, hv⟩ := mem_image.mp T.property
    rw [← hv]
    exact bound v
  let D (T : L) := Classical.choice (device T.val t ht (hwidth T))
  let ofV (v : G.V) : L := ⟨G.table v, mem_image_of_mem _ (mem_univ v)⟩
  let f := fun v => D (ofV v)
  let K := Option (Σ T : L, (D T).diagram.V × Device.Guide)
  let N := 1 + M * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide
  have hcard : Fintype.card K ≤ N := by
    have hs (T : L) : Fintype.card (D T).diagram.V ≤ 4 * (1 + 2 ^ t) * (t + 1) := by
      refine (D T).size.trans ?_
      have := hwidth T
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simp only [K, Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, ←Nat.card_eq_fintype_card (α := Device.Guide)]
    calc
      _ ≤ (∑ _ : L, 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide) + 1 :=
        Nat.add_le_add_right (sum_le_sum fun T _ => Nat.mul_le_mul_right _ (hs T)) _
      _ ≤ N := by
        rw [sum_const, card_univ, Fintype.card_coe, Nat.nsmul_eq_mul]
        unfold N
        conv_rhs => rw [add_comm]
        simp only [mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := K) (β := B (Nat.clog 2 N))
    (by rw [Fintype.card_fin]; exact hcard.trans (Nat.le_pow_clog (by decide) _))
  let pattern : K → Assembly.Pattern F 3 0 4
    | none => emptyPattern F
    | some z => (D z.1).pattern z.2.1 z.2.2
  let decode := pattern ∘ Function.invFun e
  have read (k : K) : decode (e k) = pattern k :=
    congrArg pattern (Function.leftInverse_invFun e.injective k)
  exact ⟨f, ⟨⟨decode, fun v z g => e (some ⟨ofV v, z, g⟩),
    fun v z g => read (some ⟨ofV v, z, g⟩), e none, read none⟩⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

def wireEnd (e : G.E) (b : Bool) : G.End := cond b (.inr (.inr e)) (.inl (.inr e))

abbrev Stub := Σ v, (f v).Line

def site (s : Stub G f) : Location G f := ⟨s.1, (f s.1).site s.2⟩
def slot (s : Stub G f) := (f s.1).slot s.2
def side (s : Stub G f) := (f s.1).side s.2
def width (s : Stub G f) := (f s.1).width s.2

def outer (e : G.End) : Stub G f :=
  let q := G.portEquiv.symm e
  ⟨q.1, .inr q.2⟩

def inner (v : G.V) (e : (f v).diagram.E) (s : Bool) : Stub G f :=
  ⟨v, .inl ((f v).link e, s)⟩

def lift := (BatchDescent.Stack.gathered G c).plugEnd (fun v => (f v.2).diagram)

def read (e : (built G f c).End) : Cell h × Stub G f × ℕ :=
  let i := (lift G f c).symm e
  let b := (f i.1.2).codec i.2
  (i.1.1, ⟨i.1.2, b.1⟩, b.2.val)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {t : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t)

private def across : G.End → Option (Stub G f)
  | .inl (.inr e) => some (outer G f (.inr (.inr e)))
  | .inr (.inr e) => some (outer G f (.inl (.inr e)))
  | _ => none

def mate : Stub G f → Option (Stub G f)
  | ⟨v, .inl (e, b)⟩ => some ⟨v, .inl (e, !b)⟩
  | ⟨v, .inr p⟩ => across G f (G.portEquiv ⟨v, p⟩)

private theorem mate_outer (e : G.End) : mate G f (outer G f e) = across G f e :=
  congrArg (across G f) (G.portEquiv.apply_symm_apply e)

theorem mate_edge (e : G.E) (b : Bool) :
    mate G f (outer G f (wireEnd G e b)) = some (outer G f (wireEnd G e (!b))) := by
  rw [mate_outer]; cases b <;> rfl

theorem mate_inner (v : G.V) (e : (f v).diagram.E) (b : Bool) :
    mate G f (inner G f v e b) = some (inner G f v e (!b)) := rfl

theorem mate_boundary (i : slots a ⊕ slots b) :
    mate G f (outer G f (boundaryEnd G i)) = none := by
  rw [mate_outer]; cases i <;> rfl

theorem side_outer (e : G.End) : side G f (outer G f e) = e.isRight := by
  cases e <;> rfl

private theorem adjacent_outer (e : G.End) :
    site G f (outer G f (other G e)) ∈ Device.neighbors G f (site G f (outer G f e)) :=
  mem_insert.mpr (.inl (Device.partner_end G f e).symm)

theorem mate_props {i j : Stub G f} (h : mate G f i = some j) :
    mate G f j = some i ∧ width G f i = width G f j ∧ side G f i ≠ side G f j ∧
    site G f j ∈ Device.neighbors G f (site G f i) := by
  rcases i with ⟨v, ⟨e, z⟩|p⟩
  · have : j = ⟨v, .inl (e, !z)⟩ := (Option.some.inj h).symm
    subst j
    have w := (f v).linked_at e
    cases z
    · exact ⟨rfl, rfl, Bool.false_ne_true, mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) w)⟩
    · exact ⟨rfl, rfl, Ne.symm Bool.false_ne_true,
        mem_insert_of_mem (mem_image_of_mem (Sigma.mk v) ((f v).sym _ _ w))⟩
  · have e : (⟨v, .inr p⟩ : Stub G f) = outer G f (G.portEquiv ⟨v, p⟩) :=
      congrArg (fun k : Σ v, G.Port v => (⟨k.1, .inr k.2⟩ : Stub G f))
        (G.portEquiv.symm_apply_apply ⟨v, p⟩).symm
    rw [e] at h ⊢
    rw [mate_outer] at h
    generalize G.portEquiv ⟨v, p⟩ = k at h ⊢
    rcases k with (i|d)|(i|d)
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d true, rfl, Bool.false_ne_true, adjacent_outer G f (.inl (.inr d))⟩
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨mate_edge G f d false, rfl, Ne.symm Bool.false_ne_true, adjacent_outer G f (.inr (.inr d))⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
open Assembly Packing

variable {F : Type} [Field F] {a b : Wire} {h t n : ℕ} (G : Diagram F a b)
  (f : ∀ v, Device (G.table v) t) (c : Cell h × Fin (2 ^ t) ≃ Fin n)

private theorem read_outer (z : Cell h × Fin (2 ^ t)) (i : G.End) (e : (built G f c).End)
    (he : let p := G.portEquiv.symm i
      (lift G f c).symm e = ⟨(z.1, p.1), boundaryEnd (f p.1).diagram
        ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2))⟩) :
    read G f c e = (z.1, outer G f i, z.2.val) := by
  unfold read
  rw [he]
  let p := G.portEquiv.symm i
  let D := f p.1
  let q := (BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).symm (z.2, p.2)
  have hc : D.codec (boundaryEnd D.diagram q) = ⟨.inr p.2, z.2⟩ := by
    change D.encode _ = _
    rw [D.encode_boundary, Device.exposedPin]
    exact congrArg (fun r => (⟨.inr r.2, r.1⟩ : D.Bit))
      ((BatchDescent.Stack.pin (G.table p.1) (2 ^ t)).apply_symm_apply (z.2, p.2))
  exact congrArg (fun r : D.Bit => (z.1, (⟨p.1, r.1⟩ : Stub G f), r.2.val)) hc

theorem read_edge (z : Cell h × Fin (2 ^ t)) (e : G.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inl (z, e)) s) = (z.1, outer G f (wireEnd G e s), z.2.val) := by
  apply read_outer
  cases s <;> rfl

theorem read_inner (z : Cell h) (v : G.V) (e : (f v).diagram.E) (s : Bool) :
    read G f c (wireEnd (built G f c) (.inr ⟨(z, v), e⟩) s) =
      (z, inner G f v e s, ((f v).bundle e).2.val) := by
  cases s <;> rfl

def copiedPort (a b : Wire) (n : ℕ) :
    slots (copies a n) ⊕ slots (copies b n) ≃ Fin n × (slots a ⊕ slots b) :=
  ((Diagonal.port a n).sumCongr (Diagonal.port b n)).trans (Equiv.prodSumDistrib _ _ _).symm

theorem read_boundary (i : slots (copies a n) ⊕ slots (copies b n)) :
    let p := copiedPort a b n i
    let z := c.symm p.1
    read G f c (boundaryEnd (built G f c) i) = (z.1, outer G f (boundaryEnd G p.2), z.2.val) := by
  apply read_outer
  cases i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Label
end
end
