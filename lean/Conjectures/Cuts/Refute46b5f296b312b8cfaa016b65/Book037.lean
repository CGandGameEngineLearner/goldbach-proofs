import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book029
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book036
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N K : ℕ} {s s' : Stage F r t T V E X}

def localDepth (s : Stage F r t T V E X) (M : ℕ) (v : V) :=
  1 + (M + s.visits v - (s.scene.cell v).stations.length)

def priority (U : ℕ) (a : Role) := if a = .collector then U + 1 else min U a.clock

def labelDepth (s : Stage F r t T V E X) (U M K : ℕ) (v : V) (a : Role) :=
  priority U a * (M + K + 2) + s.localDepth M v

def depthLimit (U M K : ℕ) := (U + 2) * (M + K + 2)

theorem depth_pos (v : V) (a : Role) : 1 ≤ s.labelDepth U M K v a := by
  unfold labelDepth localDepth
  omega

theorem depth_le (v : V) (a : Role) (h : s.visits v ≤ K) :
    s.labelDepth U M K v a ≤ depthLimit U M K := by
  have hc : priority U a ≤ U + 1 := by unfold priority; split_ifs <;> omega
  have := Nat.mul_le_mul_right (M + K + 2) hc
  unfold labelDepth localDepth depthLimit
  rw [show (U + 2) * (M + K + 2) = (U + 1) * (M + K + 2) + (M + K + 2) by ring]
  omega

theorem Room.length (h : s.Room M N) (v : V) : (s.scene.cell v).stations.length ≤ M := by
  have h₁ := (h v).1
  simp only [Cell.positions, List.length_append, List.length_map] at h₁
  omega

theorem Room.energies (h : s.Room M N) (v : V) (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    u.a ≤ N ∧ u.b ≤ N := by
  have h₁ := (h v).2
  have e (f : s.St → ℕ) : f u ≤ ((s.scene.cell v).stations.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu)
  have := e Station.a
  have := e Station.b
  unfold Cell.bigA sumA sumB at h₁
  omega

variable [Field F]

theorem Step.depth_mono (h : Step P g H U s s') (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s'.labelDepth U M K v a := by
  have hh := h.stations_le v
  unfold labelDepth localDepth visits
  rw [h.edges_eq]
  omega

omit [Field F] in
theorem depth_freeze (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s.labelDepth U M K v .collector := by
  unfold labelDepth priority
  simp only [↓reduceIte]
  gcongr
  split_ifs <;> omega

omit [Field F] in
theorem depth_join (v : V) (a b : Tag V T) (ha : a.role.clock = 0)
    (h : s.localDepth M v < s'.localDepth M v) :
    max (s.labelDepth U M K v a.role) (s.labelDepth U M K v b.role) + 1 ≤
      s'.labelDepth U M K v (a.join b).role := by
  by_cases he : a.role = .collector
  · have e := depth_freeze (s := s) (U := U) (M := M) (K := K) v b.role
    simp only [Tag.join, he, ↓reduceIte, labelDepth] at *
    omega
  · simp only [Tag.join, ite_eq_right he, labelDepth]
    rw [show priority U a.role = 0 by simp [priority, he, ha]]
    omega

omit [Field F] in
theorem depth_hop (v w : V) {n : ℕ} (hn : n < U) (hv : s.visits v ≤ K) :
    s.labelDepth U M K v (.active n) + 1 ≤ s'.labelDepth U M K w (.active (n + 1)) := by
  simp only [labelDepth, priority, reduceCtorEq, ↓reduceIte, Role.clock,
    min_eq_right hn.le, min_eq_right (show n + 1 ≤ U by omega), add_mul, one_mul, localDepth]
  omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open scoped Classical

abbrev Symbol (t : ℕ) := ℕ ⊕ Wedge t

abbrev Label (F : Type) (r t : ℕ) :=
  List Bool → List Bool → List (Symbol t) → Wedge r → Wedge t → F

variable {F T V X : Type} {r t : ℕ} (key : V → X → ℕ)

def lookup : (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Symbol t
  | [], .inl v, x => .inl (key v x)
  | [], .inr _, _ => .inl 0
  | _ :: ns, j, x =>
      if j = .inr ns.length then .inr x.2.val else lookup ns j x.1

theorem lookup_previous {ns : List ℕ} {m : ℕ} (j : V ⊕ ℕ) (h : available ns.length j)
    (x : Stack X t (m :: ns)) : lookup key (m :: ns) j x = lookup key ns j x.1 := by
  have hj : j ≠ .inr ns.length := by rintro rfl; exact Nat.lt_irrefl _ h
  simp only [lookup, ite_eq_right hj]

theorem lookup_fresh {ns : List ℕ} {m : ℕ} (x : Stack X t (m :: ns)) :
    lookup key (m :: ns) (.inr ns.length) x = .inr x.2.val := by simp [lookup]

def Describes (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (S : Station F r t (Tag V T) (Stack X t ns)) (L : Label F r t) (reads : List (V ⊕ ℕ)) : Prop :=
  reads.toFinset = S.label.reads ∧ ∀ x a b,
    S.table x a b = L (ext S.label.name (base ns x)).1 (ext S.label.name (base ns x)).2
      (reads.map fun j => lookup key ns j x) a.val b.val

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F : Type} [Field F] {r t N k : ℕ}

abbrev Energies (N : ℕ) := Fin (N + 1) × Fin (N + 1)

def leaveLabel : Label F r t :=
  fun _ _ rs _ b => if rs = [.inr b] then 1 else 0

def moveLabel (u : Label F r t) (a : ℕ) : Label F r t :=
  fun x y rs c _ => match rs with
  | .inr b :: l => ∑ v : Level r a, u x y l v.val b * Motion.lowering F r (Finsupp.single v.val 1) c
  | _ => 0

def mergeLabel (u v : Label F r t) (a b : Energies N) (n : ℕ) : Label F r t :=
  fun x y rs c d =>
    ∑ i : (Level r a.1 × Level t a.2) × (Level r b.1 × Level t b.2),
      u x y (rs.take n) i.1.1.val i.1.2.val * v [] [] (rs.drop n) i.2.1.val i.2.2.val *
      fusion F i.1.1.val.val i.2.1.val.val c.val * fusion F i.1.2.val.val i.2.2.val.val d.val

private abbrev Op (A : Finset (Label F r t)) (N k : ℕ) :=
  ↥A ⊕ Unit ⊕ (↥A × Fin (N + 1)) ⊕ (↥A × ↥A × Energies N × Energies N × Fin (2 ^ k + 1))

private def interpret {A : Finset (Label F r t)} : Op A N k → Label F r t
  | .inl a => a.val
  | .inr (.inl _) => leaveLabel
  | .inr (.inr (.inl (L, n))) => moveLabel L.val n.val
  | .inr (.inr (.inr (L, W, a, b, j))) => mergeLabel L.val W.val a b j.val

def menu (A : Finset (Label F r t)) (N : ℕ) : ℕ → Finset (Label F r t)
  | 0 => A
  | k + 1 => (univ : Finset (Op (menu A N k) N k)).image interpret

variable {A : Finset (Label F r t)} {L W : Label F r t}

theorem menu_mono : Monotone (menu A N) := by
  refine monotone_nat_of_le_succ fun k a ha => ?_
  exact mem_image_of_mem interpret (mem_univ (.inl ⟨a, ha⟩ : Op (menu A N k) N k))

theorem menu_leave : leaveLabel ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret (mem_univ (.inr (.inl ()) : Op (menu A N k) N k))

theorem menu_move (h : L ∈ menu A N k) {a : ℕ} (ha : a ≤ N) : moveLabel L a ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inl (⟨L, h⟩, ⟨a, by omega⟩))) : Op (menu A N k) N k))

theorem menu_merge (h : L ∈ menu A N k) (g : W ∈ menu A N k) (a b : Energies N)
    {n : ℕ} (hn : n ≤ 2 ^ k) : mergeLabel L W a b n ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inr (⟨L, h⟩, ⟨W, g⟩, a, b, ⟨n, by omega⟩))) : Op (menu A N k) N k))

def menuPower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * menuPower k + k + 7

theorem card_menu (A : Finset (Label F r t)) (N k : ℕ) :
    (menu A N k).card ≤ (A.card + N + 2) ^ (menuPower k) := by
  let a := A.card + N + 2
  have ha : 2 ≤ a := by unfold a; omega
  have hn : N + 1 ≤ a := by unfold a; omega
  have hap : 0 < a := by omega
  change _ ≤ a ^ _
  induction k with
  | zero => simp [menu, menuPower, a]; omega
  | succ k ih =>
    let b := a ^ menuPower k
    let u := b * b * a ^ 4 * a ^ (k + 1)
    have hb : 1 ≤ b := pow_pos hap _
    have hj : 2 ^ k + 1 ≤ a ^ (k + 1) := by
      have h := Nat.pow_le_pow_left ha k
      have := pow_pos hap k
      rw [pow_succ]
      have := Nat.mul_le_mul_left (a ^ k) ha
      omega
    have hba : b * a ≤ u := by
      have hh : b * a ≤ (b * b) * a ^ 4 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hb)
        (by simpa using Nat.pow_le_pow_right hap (show 1 ≤ 4 by decide))
      exact hh.trans (Nat.le_mul_of_pos_right _ (pow_pos hap _))
    have hb' : b ≤ b * a := Nat.le_mul_of_pos_right _ hap
    have h2 : 4 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
    calc
      _ ≤ Fintype.card (Op (menu A N k) N k) := card_image_le
      _ ≤ b + (1 + (b * a + u)) := by
        simp only [Op, Energies, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_unit, Fintype.card_coe]
        rw [show u = b * (b * ((a * a) * ((a * a) * a ^ (k + 1)))) by unfold u; ring]
        gcongr
      _ ≤ u * 4 := by omega
      _ ≤ u * a ^ 2 := Nat.mul_le_mul_left _ h2
      _ = _ := by unfold u b; rw [menuPower]; ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V X : Type} {r t N k : ℕ}

def Tabulated (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (A : Finset (Label F r t)) (n : ℕ) : Prop :=
  ∃ L ∈ A, ∃ q : List (V ⊕ ℕ), q.length ≤ n ∧ Describes key ext ns u L q

variable [Field F] {key : V → X → ℕ} {ext : Option T → X → List Bool × List Bool}
  {A : Finset (Label F r t)} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)}

structure Recorded (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (A : Finset (Label F r t)) (N : ℕ) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (k : ℕ) : Prop where
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  table : Tabulated key ext ns u (menu A N k) (2 ^ k)

namespace Recorded

theorem mono (h : Recorded key ext A N ns u k) {l : ℕ} (hle : k ≤ l) :
    Recorded key ext A N ns u l := by
  obtain ⟨a, ha, r, hr, he⟩ := h.table
  exact ⟨h.named, h.known, a, menu_mono hle ha, r, hr.trans (Nat.pow_le_pow_right (by decide) hle), he⟩

theorem freeze (h : Recorded key ext A N ns u k) :
    Recorded key ext A N ns {u with label := {u.label with role := .collector}} k :=
  ⟨fun he => (he rfl).elim, h.known, h.table⟩

private theorem extend {j : V ⊕ ℕ} (h : available ns.length j) (n : ℕ) : available (n::ns).length j := by
  cases j <;> simp only [available, List.length_cons] at *; omega

private theorem read_old (h : Recorded key ext A N ns u k) {q : List (V ⊕ ℕ)}
    (hq : q.toFinset = u.label.reads) (n : ℕ) (x : Stack X t (n :: ns)) :
    q.map (fun j => lookup key (n :: ns) j x) = q.map (fun j => lookup key ns j x.1) := by
  refine List.map_congr_left fun j hj => lookup_previous key j (h.known j ?_) x
  simpa [← hq] using hj

theorem pull (h : Recorded key ext A N ns u k) (n : ℕ) :
    Recorded key ext A N (n::ns) (u.pull Prod.fst id) k := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  refine ⟨h.named, fun j hj => extend (h.known j hj) n, a, ha, q, hq, hr, fun x i j => ?_⟩
  rw [read_old h hr]
  exact he _ _ _

theorem leave (z : F) (u : Station F r t (Tag V T) (Stack X t ns)) :
    Recorded key ext A N (u.b::ns) (residue u (Tag.leave ns.length) z) 1 := by
  refine ⟨fun _ => rfl, ?_, leaveLabel, menu_leave (k := 0), [.inr ns.length], by simp, by simp [residue, Tag.leave], ?_⟩
  · simp [residue, Tag.leave, available]
  · intro x i j
    simp only [residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem take (h : Recorded key ext A N ns u k) (ha : u.a ≤ N) (hn : u.label.role ≠ .collector)
    (z : F) (m : ℕ) :
    Recorded key ext A N (u.b::ns) (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (k + 1) := by
  obtain ⟨a, ha', q, hq, hr, he⟩ := h.table
  have pos := pow_pos (by decide : 0 < 2) k
  refine ⟨fun _ => h.named hn, ?_, moveLabel a u.a, menu_move ha' ha, .inr ns.length :: q,
    by rw [List.length_cons, pow_succ]; omega, by simp [transfer, Tag.take, hr], ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · exact extend (h.known j hj) _
  · intro x i j
    simp only [transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, read_old h hr, he]

theorem join (h : Recorded key ext A N ns u k) (hv : Recorded key ext A N ns v k)
    (hu : u.a ≤ N ∧ u.b ≤ N) (hb : v.a ≤ N ∧ v.b ≤ N)
    (hn : v.label.role ≠ .collector) (hext : ∀ x, ext none x = ([], [])) (j : ℤ × ℤ) :
    Recorded key ext A N ns (mergeAt u v (u.label.join v.label) j) (k + 1) := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  obtain ⟨b, hb', s, hs, hp, hf⟩ := hv.table
  let e : Energies N := (⟨u.a, by omega⟩, ⟨u.b, by omega⟩)
  let f : Energies N := (⟨v.a, by omega⟩, ⟨v.b, by omega⟩)
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (hv.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, mergeLabel a b e f q.length, menu_merge ha hb' e f hq, q++s,
    by rw [List.length_append, pow_succ]; omega, ?_, ?_⟩
  · change (u.label.join v.label).role ≠ .collector → _
    by_cases hc : u.label.role = .collector
    · simp [Tag.join, hc]
    · exact fun _ => name.trans (h.named hc)
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (hv.known i)
  · simp [mergeAt, Surface.merge, reads, hr, hp]
  · intro x i j
    simp only [mergeAt, Surface.merge, jointWeight, name, he, hf, hv.named hn, hext, mergeLabel,
      List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil, e, f]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]

end Recorded
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

structure Entry (F : Type) (r t : ℕ) (K N : Type) where
  pos : F
  a : ℕ
  b : ℕ
  role : Role
  name : Option N
  reads : List K
  label : Stage.Label F r t

structure Record (F : Type) (r t : ℕ) (J L K N : Type) where
  rows : J → List (Entry F r t K N)
  ports : J → List (L × F)
  level : L → ℕ
  footprint : J → Finset K

structure Reference (J L N V E T X : Type) where
  vertex : J ↪ V
  edge : L ↪ E
  name : T → N
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  empty : ∀ x, ext none x = ([], [])

structure Represents (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (ns : List ℕ) (u : Station F r t (Tag V T) (Stack X t ns)) (a : Entry F r t K N) : Prop where
  pos : u.pos = a.pos
  left : u.a = a.a
  right : u.b = a.b
  role : u.label.role = a.role
  name : u.label.name.map R.name = a.name
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  label : ∃ q : List (V ⊕ ℕ), q.map β = a.reads ∧ Stage.Describes R.key R.ext ns u a.label q

structure Matches (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (s : Stage F r t T V E X) (a : Record F r t J L K N) : Prop where
  rows : ∀ i, List.Forall₂ (Represents R β s.hidden) (s.scene.cell (R.vertex i)).stations (a.rows i)
  ports : ∀ i, (s.scene.cell (R.vertex i)).ports = (a.ports i).map (Prod.map R.edge id)
  level : ∀ j, s.scene.level (R.edge j) = a.level j
  footprint : ∀ i, (s.footprint (R.vertex i)).image β = a.footprint i
  known : ∀ i j, j ∈ s.footprint (R.vertex i) → available s.hidden.length j

structure Outside (B : Set V) (A : Set E) (key : V → X → ℕ)
    (s q : Stage F r t T V E X) (β β' : V ⊕ ℕ → K) (fresh : List (K × ℕ)) : Prop where
  history : q.hidden = (fresh.map Prod.snd).reverse ++ s.hidden
  old : ∀ j, available s.hidden.length j → β' j = β j
  new : ∀ i : Fin fresh.length, β' (.inr (s.hidden.length + i.val)) = (fresh.get i).1
  level : ∀ j, j ∉ A → q.scene.level j = s.scene.level j
  footprint : ∀ i, i ∉ B → q.footprint i = s.footprint i
  project : ∃ π : Stack X t q.hidden → Stack X t s.hidden,
    (∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x) ∧
    (∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup key s.hidden j (π x) = Stage.lookup key q.hidden j x) ∧
    ∀ i, i ∉ B → q.scene.cell i = (s.scene.cell i).pull π id

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
variable {A : Set E} {B : Set V} {key : V → X → ℕ}
  {β : V ⊕ ℕ → K} {s : Stage F r t T V E X}

theorem Outside.refl : Outside B A key s s β β [] :=
  ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => (Cell.pull_id _).symm⟩

theorem Outside.edit (v : V) (hv : v ∈ B) (c : s.Ct) (n : ℕ) :
    Outside B A key s {s.put v c with expired := n} β β [] := by
  refine ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun i hi => ?_⟩
  change update s.scene.cell v c i = (s.scene.cell i).pull id id
  rw [update_of_ne (show i ≠ v from fun e => hi (e ▸ hv)), Cell.pull_id]

theorem Outside.put (v : V) (hv : v ∈ B) (c : s.Ct) :
    Outside B A key s (s.put v c) β β [] := Outside.edit v hv c s.expired

def allocate (β : V ⊕ ℕ → K) (n : ℕ) (k : K) := update β (.inr n) k

theorem old_allocate (n : ℕ) (k : K) (j : V ⊕ ℕ) (h : available n j) :
    allocate β n k j = β j :=
  update_of_ne (show j ≠ .inr n from fun e => by subst j; exact Nat.lt_irrefl _ h) _ _

theorem Outside.advance [Field F] {u : s.St} (a : Passage P u) {v w : V} {j : E}
    (hv : v ∈ B) (hw : w ∈ B) (hj : j ∈ A) (L R : s.Sock) (S : Lower F r)
    (b : a.Branch) (k : K) :
    Outside B A key s (s.advance a v w j L R S b) β (allocate β s.hidden.length k) [(k, u.b)] := by
  refine ⟨rfl, old_allocate _ _, ?_, ?_, ?_, Prod.fst, fun _ => rfl,
    fun j h x => (Stage.lookup_previous key j h x).symm, ?_⟩
  · intro i
    simp [allocate]
  · intro e he
    exact update_of_ne (show e ≠ j from fun h => he (h ▸ hj)) _ _
  · intro i hi
    have e : ¬(i = v ∨ i = w) := by grind
    exact ite_eq_right e
  · intro i hi
    have e : i ≠ v ∧ i ≠ w := by grind
    simp only [Stage.advance, Scene.crossed, update_of_ne e.1, update_of_ne e.2]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ} {B B' : Set V} {A A' : Set E}
  {s p q : Stage F r t T V E X} {key : V → X → ℕ}
  {β β' β'' : V ⊕ ℕ → K} {f g : List (K × ℕ)}

theorem Outside.mono (h : Outside B A key s p β β' f) (hb : B ⊆ B') (ha : A ⊆ A') :
    Outside B' A' key s p β β' f := by
  obtain ⟨π, h₁, h₂, h₃⟩ := h.project
  exact ⟨h.history, h.old, h.new, fun i hi => h.level i (fun hh => hi (ha hh)),
    fun i hi => h.footprint i (fun hh => hi (hb hh)),
    π, h₁, h₂, fun i hi => h₃ i (fun hh => hi (hb hh))⟩

theorem Outside.length (h : Outside B A key s p β β' f) :
    p.hidden.length = s.hidden.length + f.length := by simp [h.history, add_comm]

theorem Outside.known (h : Outside B A key s p β β' f) (i : V ⊕ ℕ)
    (hi : available s.hidden.length i) : available p.hidden.length i := by
  cases i <;> simp only [available, h.length] at *; omega

private theorem pull_trans {Y Z : Type} (c : Cell F r t T E X) (π : Y → X) (ρ : Z → Y) :
    (c.pull π id).pull ρ id = c.pull (π ∘ ρ) id := by
  simp only [Cell.pull, List.map_map]
  rfl

theorem Outside.trans (h : Outside B A key s p β β' f) (h' : Outside B A key p q β' β'' g) :
    Outside B A key s q β β'' (f ++ g) := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  obtain ⟨ρ, hb', hk', hv'⟩ := h'.project
  refine ⟨by simp [h.history, h'.history], ?_, ?_, ?_, ?_, π ∘ ρ, ?_, ?_, ?_⟩
  · intro j hj
    exact (h'.old j (h.known j hj)).trans (h.old j hj)
  · intro i
    have hi := i.isLt
    simp only [List.length_append] at hi
    by_cases hi' : i.val < f.length
    · have hv : available p.hidden.length (.inr (s.hidden.length + i.val) : V ⊕ ℕ) := by
        simp only [available, h.length]; omega
      rw [h'.old _ hv, h.new ⟨i.val, hi'⟩]
      simp only [List.get_eq_getElem, List.getElem_append_left hi']
    · have hi'' : i.val - f.length < g.length := by omega
      rw [show s.hidden.length + i.val = p.hidden.length + (i.val - f.length) by rw [h.length]; omega,
        h'.new ⟨_, hi''⟩]
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt hi')]
  · exact fun i hi => (h'.level i hi).trans (h.level i hi)
  · exact fun i hi => (h'.footprint i hi).trans (h.footprint i hi)
  · exact fun x => (hb _).trans (hb' x)
  · exact fun j hj x => (hk j hj _).trans (hk' j (h.known j hj) x)
  · intro i hi
    rw [hv' i hi, hv i hi, pull_trans]

variable {R : Reference J L N V E T X} {a : Record F r t J L K N}

theorem Represents.project (h : Outside B A R.key s q β β' f)
    (π : Stack X t q.hidden → Stack X t s.hidden)
    (hb : ∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x)
    (hk : ∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup R.key s.hidden j (π x) = Stage.lookup R.key q.hidden j x)
    {u : s.St} {v : Entry F r t K N} (e : Represents R β s.hidden u v) :
    Represents R β' q.hidden (u.pull π id) v := by
  obtain ⟨l, hl, hr, he⟩ := e.label
  have valid j (hj : j ∈ l) := e.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨e.pos, e.left, e.right, e.role, e.name, e.named, fun j hj => h.known j (e.known j hj),
    l, ?_, hr, fun x a b => ?_⟩
  · rw [← hl]
    exact List.map_congr_left fun j hj => h.old j (valid j hj)
  · have hmap : l.map (fun j => Stage.lookup R.key s.hidden j (π x)) =
        l.map (fun j => Stage.lookup R.key q.hidden j x) :=
      List.map_congr_left fun j hj => hk j (valid j hj) x
    have ht := he (π x) a b
    rw [hb, hmap] at ht
    exact ht

theorem Matches.outside (e : Matches R β s a) (h : Outside B A R.key s q β β' f)
    (hl : ∀ i, R.vertex i ∉ B) (he : ∀ i, R.edge i ∉ A) :
    Matches R β' q a := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [hv _ (hl i)]
    change List.Forall₂ _ (List.map _ _) _
    rw [List.forall₂_map_left_iff]
    exact (e.rows i).imp (fun u v h' => h'.project h π hb hk)
  · rw [hv _ (hl i)]; exact e.ports i
  · rw [h.level _ (he i), e.level]
  · rw [h.footprint _ (hl i), ← e.footprint]
    exact image_congr fun j hj => h.old j (e.known i j hj)
  · rw [h.footprint _ (hl i)] at hj
    exact h.known j (e.known i j hj)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

def Entry.freeze (a : Entry F r t K N) := {a with role := Role.collector}

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)} {x y : Entry F r t K N}

theorem Represents.freeze (h : Represents R β ns u x) :
    Represents R β ns {u with label := {u.label with role := .collector}} x.freeze :=
  ⟨h.pos, h.left, h.right, rfl, h.name, fun hn => (hn rfl).elim, h.known, h.label⟩

variable [Field F]

def Entry.merge (x y : Entry F r t K N) (j : ℤ × ℤ) : Entry F r t K N where
  pos := x.pos
  a := (Motion.fusedEnergy x.a y.a j.1).toNat
  b := (Motion.fusedEnergy x.b y.b j.2).toNat
  role := if x.role = .collector then .collector else y.role
  name := x.name
  reads := x.reads ++ y.reads
  label := mergeLabel (N := x.a + x.b + y.a + y.b) x.label y.label
    (⟨x.a, by omega⟩, ⟨x.b, by omega⟩) (⟨y.a, by omega⟩, ⟨y.b, by omega⟩) x.reads.length

def Entry.leaf (x : Entry F r t K N) (k : K) (z : F) : Entry F r t K N :=
  ⟨z, 0, x.b, .residue, none, [k], leaveLabel⟩

def Entry.taken (x : Entry F r t K N) (k : K) (z : F) (m : ℕ) : Entry F r t K N :=
  ⟨z, m, 0, .active (x.role.clock + 1), x.name, k :: x.reads, moveLabel x.label x.a⟩

theorem Represents.merge (h : Represents R β ns u x) (g : Represents R β ns v y)
    (hn : v.label.role ≠ .collector) (j : ℤ × ℤ) :
    Represents R β ns (mergeAt u v (u.label.join v.label) j) (x.merge y j) := by
  obtain ⟨q, hq, hr, hf⟩ := h.label
  obtain ⟨s, hs, ht, he⟩ := g.label
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (g.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_, q++s, by simp [Entry.merge, hq, hs], ?_, ?_⟩
  · simp [mergeAt, Surface.merge, Entry.merge, h.left, g.left]
  · simp [mergeAt, Surface.merge, Entry.merge, h.right, g.right]
  · by_cases hc : u.label.role = .collector <;> simp [mergeAt, Surface.merge, Entry.merge, Tag.join,
      ← h.role, ← g.role, hc]
  · exact (congrArg (Option.map R.name) name).trans h.name
  · intro hc
    exact name.trans (h.named fun hu => hc (by simp [mergeAt, Surface.merge, Tag.join, hu]))
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (g.known i)
  · simp [mergeAt, Surface.merge, reads, hr, ht]
  · intro z a b
    have hlen : x.reads.length = q.length := by rw [← hq, List.length_map]
    simp only [Entry.merge, mergeAt, Surface.merge, jointWeight, name, hf, he, g.named hn, R.empty,
      mergeLabel, hlen, List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]
    obtain ⟨hx, hy, hx', hy'⟩ := And.intro h.left (And.intro h.right (And.intro g.left g.right))
    cases x; cases y; dsimp only at hx hy hx' hy'; subst_vars; rfl

theorem Represents.leaf (h : Represents R β ns u x) (k : K) (z : F) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (residue u (Tag.leave ns.length) z) (x.leaf k z) := by
  refine ⟨rfl, rfl, h.right, rfl, rfl, fun _ => rfl, ?_, [.inr ns.length], ?_, ?_, ?_⟩
  · simp [residue, Tag.leave, available]
  · simp [allocate, Entry.leaf]
  · simp [residue, Tag.leave]
  · intro x i j
    simp only [Entry.leaf, residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem Represents.taken (h : Represents R β ns u x) (hn : u.label.role ≠ .collector)
    (k : K) (z : F) (m : ℕ) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (x.taken k z m) := by
  obtain ⟨q, hq, hr, he⟩ := h.label
  have avail j (hj : j ∈ q) := h.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨rfl, rfl, rfl, ?_, h.name, fun _ => h.named hn, ?_, .inr ns.length :: q, ?_, ?_, ?_⟩
  · simp [transfer, Tag.take, h.role, Entry.taken]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · have := h.known j hj
      cases j <;> simp only [available, List.length_cons] at *; omega
  · have ee : q.map (allocate β ns.length k) = q.map β :=
      List.map_congr_left fun j hj => old_allocate _ k j (avail j hj)
    simp only [Entry.taken, List.map_cons, ee, hq]
    rw [allocate, update_self]
  · simp [transfer, Tag.take, hr]
  · intro w i j
    have ee : q.map (fun j => lookup R.key (u.b::ns) j w) =
        q.map (fun j => lookup R.key ns j w.1) :=
      List.map_congr_left fun j hj => lookup_previous _ _ (avail j hj) _
    simp only [Entry.taken, transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, ee, he]
    rw [← h.left]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X} {a : Record F r t J L K N}

def Record.edit (a : Record F r t J L K N) (i : J) (rows : List (Entry F r t K N)) :=
  {a with rows := update a.rows i rows}

theorem Matches.edit (h : Matches R β s a) (i : J) (c : s.Ct) (rows : List (Entry F r t K N))
    (hc : c.ports = (s.scene.cell (R.vertex i)).ports)
    (hr : List.Forall₂ (Represents R β s.hidden) c.stations rows) (m : ℕ) :
    Matches R β {s.put (R.vertex i) c with expired := m} (a.edit i rows) := by
  refine ⟨fun j => ?_, fun j => ?_, h.level, h.footprint, h.known⟩
  · change List.Forall₂ (Represents R β s.hidden)
      (update s.scene.cell (R.vertex i) c (R.vertex j)).stations (update a.rows i rows j)
    by_cases he : j = i
    · subst j; rw [update_self, update_self]; exact hr
    · rw [update_of_ne he, update_of_ne (R.vertex.injective.ne he)]; exact h.rows j
  · change (update s.scene.cell (R.vertex i) c (R.vertex j)).ports = _
    by_cases he : j = i
    · subst j; rw [update_self, hc]; exact h.ports i
    · rw [update_of_ne (R.vertex.injective.ne he)]; exact h.ports j

variable [Field F]

def Record.cross (a : Record F r t J L K N) (i j : J) (e : L) (x : Entry F r t K N)
    (k : K) (z y : F) (h m : ℕ) : Record F r t J L K N where
  rows := update (update a.rows i (x.leaf k z :: (a.rows i).tail)) j (x.taken k y m :: a.rows j)
  ports := a.ports
  level := update a.level e h
  footprint b :=
    if b = i ∨ b = j then insert k (a.footprint b ∪ x.reads.toFinset) else a.footprint b

theorem Matches.advance (h : Matches R β s a) {u : s.St} (p : Passage P u)
    (i j : J) (e : L) (l d : s.Sock) (v : p.Branch) (x : Entry F r t K N) (k : K)
    (hi : s.scene.cell (R.vertex i) = (l.plug (R.edge e) p.z).insert u)
    (hj : s.scene.cell (R.vertex j) = d.plug (R.edge e) p.y)
    (hn : i ≠ j) (hx : a.rows i = x :: (a.rows i).tail) (hc : u.label.role ≠ .collector) :
    Matches R (allocate β s.hidden.length k)
      (s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v)
      (a.cross i j e x k v.2.1.val (p.root v.2.2.2) v.height v.2.2.1.val) := by
  let q := s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v
  let γ := allocate β s.hidden.length k
  have ext : Outside Set.univ Set.univ R.key s q β γ [(k, u.b)] :=
    Outside.advance p (by simp) (by simp) (by simp) l d _ v k
  have hu := h.rows i
  rw [hi, hx] at hu
  obtain ⟨hu, ht⟩ := List.forall₂_cons.mp hu
  have transport (m : List s.St) (n : List (Entry F r t K N))
      (hm : List.Forall₂ (Represents R β s.hidden) m n) :
      List.Forall₂ (Represents R γ (u.b::s.hidden)) (m.map (Station.pull · Prod.fst id)) n := by
    rw [List.forall₂_map_left_iff]
    exact hm.imp fun _ _ e => e.project ext Prod.fst (fun _ => rfl)
      (fun j hh x => (Stage.lookup_previous _ _ hh x).symm)
  have near := R.vertex.injective.ne hn
  refine ⟨fun b => ?_, fun b => ?_, fun j => ?_, fun b => ?_, fun b y hy => ?_⟩
  · simp only [Stage.advance, Scene.crossed, Record.cross]
    by_cases he : b = i
    · subst b
      rw [update_of_ne hn, update_of_ne near, update_self, update_self]
      exact .cons (hu.leaf k _) (transport _ _ ht)
    by_cases he' : b = j
    · subst b
      rw [update_self, update_self]
      exact .cons (hu.taken hc k _ _) (transport _ _ (hj ▸ h.rows j))
    rw [update_of_ne he', update_of_ne he, update_of_ne (R.vertex.injective.ne he'),
      update_of_ne (R.vertex.injective.ne he)]
    exact transport _ _ (h.rows b)
  · by_cases he : b = j
    · subst b
      simp only [Stage.advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull, Record.cross, ← hj]
      exact h.ports j
    by_cases he' : b = i
    · subst b
      have := h.ports i
      rw [hi] at this
      simp only [Stage.advance, Scene.crossed, update_of_ne near, update_self, Passage.left, Cell.insert, Cell.pull,
        Record.cross]
      exact this
    simp only [Stage.advance, Scene.crossed, update_of_ne (R.vertex.injective.ne he),
      update_of_ne (R.vertex.injective.ne he'), Cell.pull, Record.cross]
    exact h.ports b
  · change update s.scene.level (R.edge e) v.height (R.edge j) = update a.level e v.height j
    by_cases ha : j = e
    · subst j; rw [update_self, update_self]
    · rw [update_of_ne ha, update_of_ne (R.edge.injective.ne ha), h.level]
  · have old : (s.footprint (R.vertex b)).image γ = a.footprint b := by
      rw [← h.footprint]; exact image_congr fun i hi => ext.old i (h.known b i hi)
    have reads : u.label.reads.image γ = x.reads.toFinset := by
      obtain ⟨l, hl, hr, _⟩ := hu.label
      rw [show u.label.reads.image γ = u.label.reads.image β from
        image_congr fun i hi => ext.old i (hu.known i hi), ← hr, ← hl]
      ext z
      simp
    change (q.footprint (R.vertex b)).image γ = _
    simp only [q, Stage.advance, Record.cross, R.vertex.injective.eq_iff]
    split_ifs
    · rw [image_insert, image_union, old, reads, show γ (.inr s.hidden.length) = k from update_self ..]
    · exact old
  · simp only [Stage.advance] at hy
    split_ifs at hy
    · rcases mem_insert.mp hy with rfl|hy
      · exact Nat.lt_succ_self _
      · exact ext.known _ ((mem_union.mp hy).elim (h.known b _) (hu.known _))
    · exact ext.known _ (h.known b y hy)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Stage
open scoped Classical

variable {F T V E X K : Type} [Field F] {r t P g H U : ℕ}
  {s q : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

namespace Stage

theorem Step.footprint_le (h : Step P g H U s q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  cases h with
  | perm | expire | merge => exact Subset.rfl
  | cross => exact carry_mono v

theorem Reach.footprint_le (h : s.Reach P g H U q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ h ih => exact ih.trans (h.footprint_le v)

theorem Reach.length_le (h : s.Reach P g H U q) : s.hidden.length ≤ q.hidden.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => cases h <;> first | exact ih | exact ih.trans (Nat.le_succ _)

private theorem Step.from_region (h : Step P g H U s q) (ctrl : s.Controls keys ext)
    (B : Set V) (n : ℕ) (hn : n ≤ s.hidden.length)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available n j)
    (j : V ⊕ ℕ) (old : available n j) (v : V) (hv : v ∈ B) (hj : j ∈ q.footprint v) :
    ∃ w ∈ B, j ∈ s.footprint w := by
  cases h with
  | perm | expire | merge => exact ⟨v, hv, hj⟩
  | cross x y k l u a b c i m hx =>
    have fresh : ¬ available n (Sum.inr s.hidden.length : V ⊕ ℕ) := Nat.not_lt.mpr hn
    have region : x ∈ B := by
      by_contra hh
      exact fresh (safe x hh _ (by simp [advance]))
    simp only [advance] at hj
    split_ifs at hj
    · rcases mem_insert.mp hj with rfl | hj
      · exact (fresh old).elim
      rcases mem_union.mp hj with hj | hj
      · exact ⟨v, hv, hj⟩
      · exact ⟨x, region, (ctrl x a (by rw [hx]; exact List.mem_cons_self)).within hj⟩
    · exact ⟨v, hv, hj⟩

theorem Reach.from_region (h : s.Reach P g H U q) (ctrl : s.Controls keys ext) (B : Set V)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available s.hidden.length j)
    (j : V ⊕ ℕ) (old : available s.hidden.length j) (v : V) (hv : v ∈ B)
    (hj : j ∈ q.footprint v) : ∃ w ∈ B, j ∈ s.footprint w := by
  induction h generalizing v with
  | refl => exact ⟨v, hv, hj⟩
  | tail h step ih =>
    obtain ⟨w, hw, hj⟩ :=
      step.from_region (Reach.controls h ctrl) B _ (Reach.length_le h) safe j old v hv hj
    exact ih (fun v hv j hj => safe v hv j (step.footprint_le _ hj)) w hw hj

end Stage

namespace Local
variable {B : Set V} {A : Set E} {key : V → X → ℕ} {β γ : V ⊕ ℕ → K} {f : List (K × ℕ)}

theorem Outside.origin (h : Outside B A key s q β γ f) (reach : s.Reach P g H U q)
    (ctrl : s.Controls keys ext) (valid : ∀ v j, j ∈ s.footprint v → available s.hidden.length j)
    {v : V} {j : V ⊕ ℕ} (hj : j ∈ q.footprint v) :
    (∃ w, (v = w ∨ (v ∈ B ∧ w ∈ B)) ∧ j ∈ s.footprint w) ∨
      (v ∈ B ∧ ¬ available s.hidden.length j) := by
  by_cases hv : v ∈ B
  · by_cases hj' : available s.hidden.length j
    · obtain ⟨w, hw, hi⟩ := reach.from_region ctrl B
        (fun v hv j hj => valid v j (by rwa [h.footprint v hv] at hj)) j hj' v hv hj
      exact .inl ⟨w, .inr ⟨hv, hw⟩, hi⟩
    · exact .inr ⟨hv, hj'⟩
  · exact .inl ⟨v, .inl rfl, by rwa [h.footprint v hv] at hj⟩

end Local
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Coloring Control

private def step (a : ℕ) (x : Val (.pair (word a) (word a))) :=
  (index a).symm (index a x.1 + index a x.2)

private theorem step_net (F : Type) [Field F] (a : ℕ) :
    DNet F (.pair (word a) (word a)) (word a) (step a) (10000 * (1 + a)) := by
  have k := numeric_add F a (.pair (word a) (word a)) (word a) (.refl _) (.refl _)
  convert k using 1
  funext x
  change step a x = (bits (word a)).symm ((Format.addr a).code
    (let p := (Format.pair (.addr a) (.addr a)).code.symm (bits (.pair (word a) (word a)) x); p.1 + p.2))
  rw [decode_pair]
  apply (bits _).injective
  rw [Equiv.apply_symm_apply, ← code_addr]
  simp [step]

private def scan (a : ℕ) :
    (n : ℕ) → Val (.pair (word a) (copies (word a) n)) → Val (copies (word a) n)
  | 0, _ => ()
  | n + 1, x => (x.1, scan a n (step a (x.1, x.2.1), x.2.2))

private theorem scan_net (F : Type) [Field F] (a n : ℕ) :
    DNet F (.pair (word a) (copies (word a) n)) (copies (word a) n)
      (scan a n) (a + 20000 * n * (1 + a)) := by
  induction n with
  | zero =>
    exact (DNet.discard F _).mono (by simp [wd])
  | succ n ih =>
    have k := (DNet.fst F (word a) (word a)).pair (step_net F a)
    refine ((k.plug ih).pre (.assoc' _ _ _)).mono ?_
    simp only [wd, wd_word]
    ring_nf
    omega

private theorem layout_scan (a n : ℕ) :
    ∃ L : Layout (word a) (copies (word a) n) (Fin n), ∀ u x j,
      index a (L.read (scan a n (u, x)) j) =
        index a u + ∑ i ∈ Finset.univ.filter (· < j), index a (L.read x i) := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let M : Layout (word a) (copies (word a) (n + 1)) (Fin (n + 1)) :=
      ⟨((finSuccEquiv n).prodCongr (.refl _)).trans
        (optionProdEquiv.trans ((Equiv.refl _).sumCongr L.positions))⟩
    have h0 (x : Val (copies (word a) (n + 1))) : M.read x 0 = x.1 := by
      unfold Layout.read
      simp [M, bits]
    have hs (x : Val (copies (word a) (n + 1))) (i : Fin n) :
        M.read x i.succ = L.read x.2 i := by
      unfold Layout.read
      simp [M, bits]
    refine ⟨M, fun u x j => ?_⟩
    induction j using Fin.cases with
    | zero => simp [scan, h0]
    | succ i =>
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp [scan, h0, hs, hL, step, Finset.sum_filter, add_assoc]

theorem prefix_sum (F : Type) [Field F] (h a : ℕ) :
    Circuit F (.vec h (.addr a)) (.vec h (.addr a))
      (fun x j => ∑ i ∈ Finset.univ.filter (· < j), x i) (100000 * 2 ^ h * (1 + a)) := by
  let n := 2 ^ h
  let z := (index a).symm 0
  obtain ⟨L, hL⟩ := layout_scan a n
  have init := ((Lookup.const_net F (word a) z).par (DNet.id F (copies (word a) n))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have net := init.comp (scan_net F a n)
  refine Circuit.of_dnet L.positions L.positions (net.mono ?_) ?_
  · simp only [wd_word, wd_copies]
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 100000 * n * (1 + a)
    nlinarith only [Nat.mul_le_mul_right a hn]
  · intro x
    funext ⟨i, k⟩
    have he := hL z x i
    rw [show index a z = 0 from (index a).apply_symm_apply _, zero_add] at he
    let y := scan a n (z, x)
    have hb := congrFun (code_addr a (L.read y i)) k
    rw [he] at hb
    unfold Layout.read at hb
    rw [Equiv.apply_symm_apply] at hb
    exact hb.symm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}

def Strips (e : A × Fin z ≃ S.exposed r) : Prop :=
  ∀ i, ∃ (a : S.Span) (k : ℕ), ∀ t,
    (e (i, t)).val.1 = a ∧ (e (i, t)).val.2.val = t.val + z * k

theorem Strips.uniform {e : A × Fin z ≃ S.exposed r} (h : Strips e) (hz : 0 < z)
    (a : S.Span) (ha : S.peer r a = none) : z ∣ S.width r a := by
  by_cases hzero : S.width r a = 0
  · simp [hzero]
  let j : S.exposed r := ⟨⟨a, ⟨S.width r a - 1, by omega⟩⟩, ha⟩
  obtain ⟨⟨i, t⟩, he⟩ := e.surjective j
  obtain ⟨b, k, hk⟩ := h i
  have hb : a = b := by simpa only [he] using (hk t).1
  subst b
  have hl : S.width r a - 1 = t.val + z * k :=
    (congrArg (fun q : S.exposed r => q.val.2.val) he).symm.trans (hk t).2
  let u : Fin z := ⟨z - 1, by omega⟩
  have hr := (e (i, u)).val.2.isLt
  rw [(hk u).2, (hk u).1] at hr
  change z - 1 + z * k < S.width r a at hr
  exact ⟨k + 1, by rw [Nat.mul_succ]; have := t.isLt; omega⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Coloring Control Transcript Install

private def extend (a : ℕ) : (b : ℕ) → Val (word b) → Val (word (a + b))
  | 0, _ => Lookup.bits a 0
  | b + 1, x => (x.1, extend a b x.2)

private theorem value_extend (a b : ℕ) (x : Val (word b)) :
    Lookup.value (a + b) (extend a b x) = Lookup.value b x := by
  induction b with
  | zero => exact Lookup.value_bits (by positivity)
  | succ b ih =>
    change x.1.toNat + 2 * Lookup.value (a + b) (extend a b x.2) = _
    rw [ih]
    rfl

variable (F : Type) [Field F]

private theorem extend_net (a b : ℕ) : DNet F (word b) (word (a + b)) (extend a b) (a + b) := by
  induction b with
  | zero => exact (Lookup.const_net F (word a) _).mono (by simp)
  | succ b ih => exact ((DNet.id F .bit).par ih).mono (by simp [wd]; omega)

theorem widen {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr r) (.addr j) (Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr)) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (extend_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (value_extend a r x)

def offsets {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h) : B j :=
  ∑ k ∈ Finset.univ.filter (· < i), Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)

theorem offsets_net {r j : ℕ} (hr : r ≤ j) (h : ℕ) :
    Circuit F (.vec h (.addr r)) (.vec h (.addr j)) (offsets hr h) (100001 * 2 ^ h * (1 + j)) := by
  have H := (Circuit.map (h := h) _ (fun _ => widen F hr)).comp (prefix_sum F h j)
  exact H.mono (by ring_nf; omega)

private theorem val_sum {I : Type} {j : ℕ} (s : Finset I) (f : I → B j)
    (h : ∑ i ∈ s, (f i).val < 2 ^ j) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h ⊢
    rw [Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem offsets_val {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h)
    (hi : ∑ k ∈ Finset.univ.filter (· < i), (x k).val < 2 ^ j) :
    (offsets hr h x i).val = ∑ k ∈ Finset.univ.filter (· < i), (x k).val :=
  val_sum _ (fun k => Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)) hi

variable {F} {X Y : Type} [Fintype Y] {u m n : ℕ} {L : Set (Table F)}

theorem precompute (hu : 3 ≤ u) {f : (X → Bool) → Y → Bool} {k : (Y → Bool) → F}
    (hf : BNet F f m) (hk : WideWeight F u L k n) : WideWeight F u L (k ∘ f) (4 * m + n) := by
  intro a ix
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, net⟩ := DWide.of_dnet (L := L) hu (hf a _ ix iy)
  obtain ⟨t, ht, h⟩ := hk _ iy
  refine ⟨v + t, Nat.add_le_add hv ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using net.comp h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Transcript Classical

variable {F G R L D X T P : Type} [Field F] [Fintype G] [Fintype R] [Fintype L]
    [Fintype D] [Fintype X] [Fintype T] [Fintype P]

def relay (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src : G → R → L → X ⊕ Bool) (x : X → Bool) (g : G) (i : R) (k : L) : Bool :=
  (read (Sum.elim x id ∘ ctrl g) i).elim false (fun t => Sum.elim x id (src g t k))

theorem relay_net {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src dst : G → R → L → X ⊕ Bool) (layout : L ↪ T × P)
    (hk : Fintype.card D + 2 * (Fintype.card R * Fintype.card P) < j)
    (hn : Fintype.card G * Fintype.card T ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x => if ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let tape (tap : G → R → L → X ⊕ Bool) (a : G × T) (z : R × P) :=
    Function.extend layout (tap a.1 z.1) (fun _ => Sum.inr false) (a.2, z.2)
  let calls (a : G × T) := Sum.elim (ctrl a.1) (Sum.elim (tape src a) (tape dst a))
  let eqn (x : D ⊕ (R × P) ⊕ (R × P) → Bool) :=
    ∀ i k, x (.inr (.inr (i, k))) =
      (read (x ∘ Sum.inl) i).elim false (fun t => x (.inr (.inl (t, k))))
  let test x : F := if eqn x then 1 else 0
  have H := dictionary hj hj' hu ha
    (by simp only [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simpa using hn) test calls
  convert H using 1
  funext x
  have arg (a : G × T) : eqn (Sum.elim x id ∘ calls a) ↔ ∀ i k,
      Sum.elim x id (tape dst a (i, k)) =
        (read (Sum.elim x id ∘ ctrl a.1) i).elim false (fun t => Sum.elim x id (tape src a (t, k))) :=
    Iff.rfl
  have valid : (∀ a, eqn (Sum.elim x id ∘ calls a)) ↔
      ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k := by
    simp only [arg, relay]
    constructor
    · intro h g i k
      simpa only [tape, Prod.mk.eta, layout.injective.extend_apply] using
        h (g, (layout k).1) i (layout k).2
    · rintro h ⟨g, t⟩ i k
      by_cases he : (t, k) ∈ Set.range layout
      · obtain ⟨l, hl⟩ := he
        simpa only [tape, ← hl, layout.injective.extend_apply] using h g i l
      · have ht (f) (r) : tape f (g, t) (r, k) = .inr false :=
          Function.extend_apply' _ _ _ he
        simp only [ht, Sum.elim_inr, id_eq]
        cases read _ i <;> rfl
  simp only [← valid, test]
  by_cases h : ∀ a, eqn (Sum.elim x id ∘ calls a)
  · simp [h]
  · rw [ite_eq_right h, eq_comm]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}
    (hu : ∀ i j, Parts.Uniform (pattern S r i j) z)

def toOuter (x : outer S r z) (t : Fin z) : S.exposed r :=
  ⟨join S r z hu (x.val, t), x.property⟩

namespace Strips
variable {e : A × Fin z ≃ S.exposed r}

private theorem one (h : Strips e) (hz : 0 < z) (i : A) :
    ∃ a : outer S r z, ∀ t, e (i, t) = toOuter hu a t := by
  obtain ⟨s, k, hk⟩ := h i
  let last : Fin z := ⟨z - 1, by omega⟩
  have hl := (e (i, last)).val.2.isLt
  rw [(hk last).2, (hk last).1] at hl
  change z - 1 + z * k < S.width r s at hl
  have hd : k + 1 ≤ S.width r s / z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    rw [mul_comm, Nat.mul_add, Nat.mul_one]
    omega
  let w : units S r z := ⟨s.1.1, s.1.2.1, (s.1.2.2, s.2), ⟨k, hd⟩⟩
  have hv : S.peer r (unitSpan w) = none := by
    change S.peer r s = none
    rw [← (hk last).1]
    exact (e (i, last)).property
  refine ⟨⟨w, hv⟩, fun t => Subtype.ext ?_⟩
  refine Sigma.ext (hk t).1 ((Fin.heq_ext_iff (congrArg (S.width r) (hk t).1)).mpr ?_)
  exact (hk t).2

theorem segments (h : Strips e) (hz : 0 < z) :
    ∃ f : A ≃ outer S r z, ∀ i t, e (i, t) = toOuter hu (f i) t := by
  choose f hf using one hu h hz
  let t : Fin z := ⟨0, hz⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : e (i, t) = e (j, t) := by rw [hf, he, hf]
    exact congrArg Prod.fst (e.injective hh)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨⟨i, j⟩, he⟩ := e.surjective (toOuter hu b t)
    rw [hf] at he
    have hh := (join S r z hu).injective (congrArg Subtype.val he)
    exact ⟨i, Subtype.ext (congrArg Prod.fst hh)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

end Strips
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Coloring Control Transcript Install Classical

variable {F X D T : Type} [Field F] [Fintype X] [Fintype D] [Fintype T] {w j h u r : ℕ}

abbrev Addresses (I : Type) [Fintype I] (j : ℕ) : Format :=
  ⟨I → B j, I × slots (word j),
    (Equiv.piCongrRight (fun _ => (Format.addr j).code)).trans (Equiv.curry _ _ _).symm⟩

private theorem cost_bound {M H I J w j r : ℕ} (hh : H ≤ J) (hi : I ≤ J)
    (hr : r ≤ j) (hj : j ≤ 2 * w) :
    8 * (M + H * r) + 9 * (4 * (M + H * r) + 11000 * J * (1 + j) +
      (4 * (M + (100001 * H * (1 + j) + 100000 * J * (1 + j))) + 10000 * (M + I * j + J * w))) ≤ 10 ^ 9 * (M + J * (1 + w)) := by
  have h₁ := Nat.mul_le_mul hh (hr.trans hj)
  have h₂ := Nat.mul_le_mul hh hj
  have h₃ := Nat.mul_le_mul_left J hj
  have h₄ := Nat.mul_le_mul hi hj
  ring_nf at *
  omega

theorem scatter_with {I L : Type} [Fintype I] [Fintype L]
    (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool) (data : I → L → X ⊕ Bool)
    (dst : T → L → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (post : (B h → B j) → I → B j)
    (net : Circuit F (.vec h (.addr j)) (Addresses I j) post (100000 * 2 ^ j * (1 + j)))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hH : 2 ^ h ≤ 2 ^ j)
    (hL : j + Fintype.card L + 2 ≤ 4 * w) (hsize : Fintype.card I + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : I ↪ T) (p : B h → B j),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (p i).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        (∀ i, post p i = name (e i)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (data i k)) (fun _ => false) v
          then 1 else 0 := by
  have hr : r ≤ j := by omega
  let A := Format.vec h (.addr r)
  let Z := Addresses I j
  let ask (y : D → Bool) := bits (word r) (Lookup.bits r (len y))
  let lengths := applyRows ask src (Equiv.refl A.pins)
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have grab := transform (F := F) ask src (Equiv.refl A.pins) hj hj' hu hu'
    (by simpa using hd) (by simp; omega)
  let expand : X ⊕ Bool → (X ⊕ Z.pins) ⊕ Bool := Sum.map Sum.inl id
  let adr (i : I) (k : slots (word j)) : (X ⊕ Z.pins) ⊕ Bool := .inl (.inr (i, k))
  have hu'' : 2 * 2 ^ j * (4 * w) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨f, hf, he⟩ := scatter F (name.trans (index j).symm.toEmbedding) adr
    (fun i => expand ∘ data i) (fun i => expand ∘ dst i) (expand ∘ used) hj (by omega) hu hu''
    hL hsize
  let next := Z.code ∘ (post ∘ offsets hr h) ∘ A.code.symm
  let join (y : X ⊕ A.pins → Bool) := Sum.elim (y ∘ Sum.inl) (next (y ∘ Sum.inr))
  have step : BNet F join (Fintype.card X + (100001 * 2 ^ h * (1 + j) + 100000 * 2 ^ j * (1 + j))) :=
    (BNet.id F X).parallel ((offsets_net F hr h).comp net)
  have check := bind hu grab (precompute hu step hf)
  let run (x : X → Bool) := Sum.elim x (next (lengths x))
  refine ⟨f ∘ run, ?_, fun x e p hl hn hp => ?_⟩
  · intro a ix
    obtain ⟨q, hq, hnet⟩ := check a ix
    refine ⟨q, hq.trans ?_, hnet⟩
    simp only [Fintype.card_sum, A, Z, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    exact cost_bound hH (by omega) hr (by omega)
  · have hv (i) : (A.code.symm (lengths x) i).val = len (Sum.elim x id ∘ src i) := by
      change (index r ((bits (word r)).symm (ask (Sum.elim x id ∘ src i)))).val = _
      unfold ask
      rw [Equiv.symm_apply_apply]
      exact Lookup.value_bits (hl i)
    have hpos : offsets hr h (A.code.symm (lengths x)) = p := by
      funext i
      apply Fin.ext
      rw [offsets_val, hn]
      · simp only [hv]
      · simp only [hv, ← hn i]
        exact (p i).isLt
    have hok (i) : bits (word j) ((name.trans (index j).symm.toEmbedding) (e i)) =
        Sum.elim (run x) id ∘ adr i := by
      change bits (word j) ((index j).symm (name (e i))) =
        (Format.addr j).code (post (offsets hr h (A.code.symm (lengths x))) i)
      rw [hpos, hp]
      rfl
    have tap (i : X ⊕ Bool) : Sum.elim (run x) id (expand i) = Sum.elim x id i := by cases i <;> rfl
    simpa only [Function.comp_apply, tap] using he (run x) e hok

theorem short_scatter (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool)
    (dst : T → D → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hsize : 2 ^ h + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : Fin (2 ^ h) ↪ T),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (name (e i)).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hH : 2 ^ h ≤ 2 ^ j := by omega
  have net : Circuit F (.vec h (.addr j)) (Addresses (B h) j) id (100000 * 2 ^ j * (1 + j)) := by
    refine (Circuit.id F (.vec h (.addr j))).mono ?_
    rw [Format.width_vec, Format.width_addr]
    have := Nat.mul_le_mul_right j hH
    ring_nf at this ⊢
    omega
  obtain ⟨f, hf, he⟩ := scatter_with len src src dst used name id net hj hj' hu ha hd hH
    (by omega) (by simpa using hsize)
  exact ⟨f, hf, fun x e hl hp => he x e (name ∘ e) hl hp (fun _ => rfl)⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Coloring Install Control

private def clearLow (a : ℕ) : (r : ℕ) → Val (word (a + r)) → Val (word (a + r))
  | 0, x => x
  | r + 1, x => (false, clearLow a r x.2)

private theorem clear_val (a r : ℕ) (x : Val (word (a + r))) :
    Lookup.value (a + r) (clearLow a r x) = Lookup.value (a + r) x / 2 ^ r * 2 ^ r := by
  induction r with
  | zero => simp [clearLow]
  | succ r ih =>
    have hx : Lookup.value (a + (r + 1)) x / 2 = Lookup.value (a + r) x.2 := by
      change (x.1.toNat + 2 * Lookup.value (a + r) x.2) / 2 = _
      cases x.1 <;> simp
      omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hx]
    change 0 + 2 * Lookup.value (a + r) (clearLow a r x.2) = _
    rw [ih]
    ring

variable (F : Type) [Field F]

private theorem clear_net (a r : ℕ) :
    DNet F (word (a + r)) (word (a + r)) (clearLow a r) (a + r) := by
  induction r with
  | zero => exact (DNet.id F (word a)).mono (by simp)
  | succ r ih =>
    exact ((DNet.table F .bit .bit (fun _ => false) (by decide)).par ih).mono (by omega)

private def high (r j : ℕ) (i : B j) : B j :=
  ⟨i.val / 2 ^ r * 2 ^ r, (Nat.div_mul_le_self ..).trans_lt i.isLt⟩

private theorem high_net {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr j) (.addr j) (high r j) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (clear_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (clear_val a r x)

def portOffset {j : ℕ} (r k : ℕ) (i : B j) : B j :=
  i + high r j i + Fin.ofNat _ k

theorem portOffset_val {j : ℕ} (r k : ℕ) (i : B j) :
    (portOffset r k i).val = (i.val / 2 ^ r * (2 * 2 ^ r) + i.val % 2 ^ r + k) % 2 ^ j := by
  unfold portOffset
  simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, high]
  have := Nat.div_add_mod i.val (2 ^ r)
  congr 1
  nlinarith

private theorem port_net {r j : ℕ} (hr : r ≤ j) (k : ℕ) :
    Circuit F (.addr j) (.addr j) (portOffset r k) (30000 * (1 + j)) := by
  have fixed : Circuit F (.addr j) (.addr j) (fun _ => Fin.ofNat _ k) (2 * j) := by
    let c := (index j).symm (Fin.ofNat (2 ^ j) k)
    have h := (DNet.discard F (word j)).comp (Lookup.const_net F (word j) c)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 2 * j) (by simp; omega))
    intro x
    rfl
  have h := ((Circuit.id F (.addr j)).pair (high_net F hr)).comp (numeric_add F j)
  exact ((h.pair fixed).comp (numeric_add F j)).mono (by simp; omega)

theorem portOffsets {r j h d : ℕ} (hr : r ≤ j) (hh : 2 ^ h ≤ 2 ^ j) (hd : 2 ^ h * d ≤ 2 ^ j) :
    Circuit F (.vec h (.addr j)) (Addresses (B h × Fin d) j)
      (fun x p => portOffset r p.2.val (x p.1)) (100000 * 2 ^ j * (1 + j)) := by
  let A := Format.vec h (.addr j)
  have one (i : Fin d) :
      Circuit F A A (fun x k => portOffset r i.val (x k)) (2 ^ h * (30000 * (1 + j))) :=
    Circuit.map _ (fun _ => port_net F hr i.val)
  let e : Fin d × A.pins ≃ (B h × Fin d) × slots (word j) :=
    (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (.refl _))
  have net := (BNet.finite_share _ one).rename (.refl _) e
  refine net.mono ?_
  change A.width + Fintype.card (Fin d) * (5 * A.width + 2 ^ h * (30000 * (1 + j))) ≤ _
  rw [Fintype.card_fin, Format.width_vec, Format.width_addr]
  have h₁ := Nat.mul_le_mul_right j hh
  have h₂ := Nat.mul_le_mul_right j hd
  ring_nf at h₁ h₂ hd ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open Coloring Transcript Classical

variable {X D L : Type} {h j w u r K m d cap : ℕ}

private def addressName {v : ℕ} (hk : K * v ≤ 2 ^ j) : Fin K × Fin v ↪ B j :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hk)

private theorem name_anchor (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (hk : bins l u (2 ^ r) ≤ K) (hab : K * 2 ^ r ≤ 2 ^ j) (i : B h) :
    (addressName hab (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)).val = start (counts l u) i :=
  Nat.mod_add_div _ _

private theorem length_bounds (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (v : B h → ℕ) (he : ∀ i, v i = counts l u i) :
    (∀ i, v i < 2 ^ (r + 1)) ∧ ∀ i, start (counts l u) i = ∑ k ∈ Finset.univ.filter (· < i), v k := by
  constructor
  · intro i
    rw [he]
    exact (hs i).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  · intro i
    simp only [he]
    rfl

variable (F : Type) [Field F] [Fintype X] [Fintype D]

theorem anchor_scatter (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (dst : Anchor (2 ^ r) K → D → X ⊕ Bool) (used : Anchor (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hab : K * 2 ^ r ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  obtain ⟨f, hf, he⟩ := short_scatter (F := F) len src dst used (addressName hab) hj hj' hc ha hd
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  have out := he x e small (fun i => (name_anchor l hs hk hab i).trans (offset i))
  refine out.trans ?_
  split <;> rfl

theorem port_scatter [Fintype L] (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (srcLong : B h × Fin d → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → L → X ⊕ Bool) (used : Address (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card L + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) v
          then 1 else 0 := by
  have hrow : 2 ^ h * d ≤ 2 ^ j := (Nat.le_add_right _ _).trans hsize
  have hH : 2 ^ h ≤ 2 ^ j := (Nat.le_mul_of_pos_right _ hdpos).trans hrow
  have hab : K * (2 * 2 ^ r) ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  have hab' : K * 2 ^ r ≤ 2 ^ j := (Nat.mul_le_mul_left K (by omega)).trans hab
  have hp := portOffsets F (show r ≤ j by omega) hH hrow
  obtain ⟨f, hf, he⟩ := scatter_with len src srcLong dst used (addressName hab) _ hp hj hj' hc ha hd hH hL
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let pos (i : B h) := addressName hab' (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  suffices ha : ∀ i, portOffset r i.2.val (pos i.1) = addressName hab (e i) by
    have out := he x e pos small (fun i => (name_anchor l hs hk hab' i).trans (offset i)) ha
    refine out.trans ?_
    split <;> rfl
  intro i
  apply Fin.ext
  rw [portOffset_val, show (pos i.1).val = _ from name_anchor l hs hk hab' i.1]
  have hv : (addressName hab (e i)).val =
      start (counts l u) i.1 / 2 ^ r * (2 * 2 ^ r) + start (counts l u) i.1 % 2 ^ r + i.2.val := by
    change (e i).2.val + (2 * 2 ^ r) * (e i).1.val = _
    obtain ⟨h₁, h₂⟩ := portAnchor_val l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i
    rw [h₁, h₂]
    ring
  rw [← hv, Nat.mod_eq_of_lt (addressName hab (e i)).isLt]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical Transcript Coloring

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {m n cap : ℕ}

theorem hide_unique {G : Set (Table F)} (hu : 3 ≤ cap) {f k : (X ⊕ Y → Bool) → F}
    (hf : WideWeight F cap G f m) (hk : WideWeight F cap G k n) :
    ∃ h, WideWeight F cap G h (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) ∧
      ∀ x y, (∀ z, f (Sum.elim x z) = if y = z then 1 else 0) → h x = k (Sum.elim x y) := by
  let jobs (b : Bool) := if b then f else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F cap G (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  refine ⟨weightedSum jobs (fun _ => id), by simpa [costs] using H, ?_⟩
  intro x y h
  simp [weightedSum, jobs, h, ite_mul]

variable {Z D L T P : Type} {h r K d u j w : ℕ}
abbrev RelayRead (L : Type) (r : ℕ) := (L → Bool) → Fin (2 * 2 ^ r) → Option (Fin (2 * 2 ^ r))

def delivered (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (a : Address (2 ^ r) K) (k : Z) : Bool :=
  (read (Sum.elim x id ∘ ctrl a.1) a.2).elim false fun t =>
    Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) (a.1, t)

def liftTap (t : X ⊕ Bool) : (X ⊕ Y) ⊕ Bool := Sum.map Sum.inl id t

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift (x : X → Bool) (y : Y → Bool) (t : X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id (liftTap t) = Sum.elim x id t := by cases t <;> rfl

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift_fun (x : X → Bool) (y : Y → Bool) (f : T → X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id ∘ liftTap ∘ f = Sum.elim x id ∘ f :=
  funext (fun _ => read_lift _ _ _)

private theorem bound {X Y w j : ℕ} (hj : j ≤ 2 * w) (hy : Y ≤ 2 ^ j * (4 * w + 1)) :
    8 * (X + Y) + 9 * (10 ^ 9 * (X + Y + 2 ^ j * (1 + w)) + (4 * (X + Y) + 11000 * 2 ^ j * (1 + j))) ≤
      10 ^ 12 * (X + 2 ^ j * (1 + w)) := by
  have := Nat.mul_le_mul_left (2 ^ j) hj
  ring_nf at *
  omega

theorem port_relay (F : Type) [Field F] [Fintype D] [Fintype Z] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Z → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → Z → X ⊕ Bool) (layout : Z ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card Z + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ dst v =
          delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v
          then 1 else 0 := by
  let Y := Address (2 ^ r) K × Option Z
  let get (v : Address (2 ^ r) K) (k : Z) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, some k))
  let used (v : Address (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, none))
  obtain ⟨t, ht₁, ht₂⟩ := port_scatter (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) get used hj hj' hc ha hd hL hsize hdpos
  have ha' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  have hnet := relay_net (F := F) hj hj' hc ha' read (fun i => liftTap ∘ ctrl i)
    (Function.curry get) (fun i j => liftTap ∘ dst (i, j)) layout (by simpa using hz) (by simpa using ht)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ hnet
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hY : Fintype.card Y ≤ 2 ^ j * (4 * w + 1) := by
      simp only [Y, Address, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    intro a i
    obtain ⟨v, hv, he⟩ := hf a i
    refine ⟨v, hv.trans ?_, he⟩
    rw [Fintype.card_sum]
    exact bound (by omega) hY
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let data (i : Address (2 ^ r) K) (k : Z) :=
    Function.extend e (fun j => Sum.elim x id (srcLong j k)) (fun _ => false) i
  let values : Y → Bool := fun p => p.2.elim (decide (p.1 ∈ Set.range e)) (data p.1)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [used, get, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨h₁, h₂⟩
      funext ⟨i, q⟩
      rcases q with _|k
      · exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h₁ i).symm)
      · exact (h₂ i k).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [he x values unique]
  simp only [relay, read_lift_fun, Function.comp_apply, read_lift, Function.curry_apply, get,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact propext ⟨fun h i => funext (h i.1 i.2), fun h i j => congrFun (h (i, j))⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {S I : Type} [Fintype S] [DecidableEq I]

structure Grouping (holder : S → I) (C Q : Type) [Fintype Q] where
  order : S ⊕ S ≃ C × Q
  same : ∀ s t, (order (.inl s)).1 = (order (.inl t)).1 → holder s = holder t
  rows : ∀ i, ((univ.filter fun s => holder s = i).image fun s => (order (.inl s)).1).card ≤
    1 + Fintype.card {s // holder s = i} / Fintype.card Q

private theorem padded {B : Type} [Fintype B] (e : S ↪ B)
    (hc : Fintype.card B = 2 * Fintype.card S) :
    ∃ f : S ⊕ S ≃ B, ∀ s, f (.inl s) = e s := by
  let u := Equiv.ofInjective e e.injective
  let v := Equiv.Set.sumCompl (Set.range e)
  have hb := Fintype.card_congr v
  rw [Fintype.card_sum, ← Fintype.card_congr u, hc] at hb
  let w : S ≃ ↥(Set.range e)ᶜ := Fintype.equivOfCardEq (by omega)
  exact ⟨(u.sumCongr w).trans v, fun _ => rfl⟩

abbrev Fiber (holder : S → I) (i : I) := {t // holder t = i}

def needed (holder : S → I) (q : ℕ) (i : I) :=
  if i ∈ univ.image holder then (Fintype.card (Fiber holder i) - 1) / q + 1 else 0

private theorem needed_le (holder : S → I) (q : ℕ) (i : I) :
    needed holder q i ≤ (if i ∈ univ.image holder then 1 else 0) +
      Fintype.card (Fiber holder i) / q := by
  unfold needed
  have ht := Nat.div_le_div_right (c := q) (Nat.sub_le (Fintype.card (Fiber holder i)) 1)
  split_ifs
  · omega
  · exact Nat.zero_le _

def orderedSlot (holder : S → I) (q : ℕ) (hq : 0 < q) (i : I)
    (rank : Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    Fiber holder i ↪ Fin (needed holder q i) × Fin q where
  toFun t := (⟨(rank t).val / q, by
    rw [needed, ite_eq_left (mem_image.mpr ⟨t.val, mem_univ _, t.property⟩)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt (rank t).isLt))⟩,
    ⟨(rank t).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro t t' h
    apply rank.injective
    apply Fin.ext
    simpa only [Nat.div_add_mod] using congrArg (fun z => q * z.1.val + z.2.val) h

private theorem assigned [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (q : ℕ) (hQ : Fintype.card Q = q) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (slot : ∀ i, Fiber holder i ↪ Fin (needed holder q i) × Q) :
    ∃ (e : Grouping holder C Q) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) = (r ⟨i, (slot i s).1⟩, (slot i s).2) := by
  let used := univ.image holder
  let n := needed holder q
  have hsum : (∑ i, Fintype.card (Fiber holder i)) = Fintype.card S := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv holder)
  have total : (∑ i, n i) * q ≤ Fintype.card C * q := calc
    _ ≤ (∑ i, ((if i ∈ used then 1 else 0) + Fintype.card (Fiber holder i) / q)) * q :=
      Nat.mul_le_mul_right _ (sum_le_sum fun i _ => needed_le holder q i)
    _ = used.card * q + ∑ i, Fintype.card (Fiber holder i) / q * q := by
      simp [sum_add_distrib, add_mul, sum_mul]
    _ ≤ used.card * q + Fintype.card S := by
      rw [← hsum]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => Nat.div_mul_le_self _ _) _
    _ ≤ _ := by unfold used; omega
  obtain ⟨rows⟩ : Nonempty ((Σ i, Fin (n i)) ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa using Nat.le_of_mul_le_mul_right total hq)
  let e : S ↪ C × Q := (Equiv.sigmaFiberEquiv holder).symm.toEmbedding.trans <|
    ((Function.Embedding.refl I).sigmaMap slot).trans <|
    (Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans (rows.prodMap (.refl Q))
  obtain ⟨f, hf⟩ := padded e (by simpa [hQ] using hsize)
  have position (i : I) (s : Fiber holder i) :
      f (.inl s.val) = (rows ⟨i, (slot i s).1⟩, (slot i s).2) := by
    rcases s with ⟨s, rfl⟩
    rw [hf]
    rfl
  refine ⟨⟨f, ?_, ?_⟩, rows, position⟩
  · intro s t h
    rw [position _ ⟨s, rfl⟩, position _ ⟨t, rfl⟩] at h
    exact congrArg Sigma.fst (rows.injective h)
  · intro i
    calc
      _ ≤ (univ.image fun j : Fin (n i) => rows ⟨i, j⟩).card := by
        apply card_le_card
        intro c hc
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
        rw [position _ ⟨s, (mem_filter.mp hs).2⟩]
        exact mem_image_of_mem _ (mem_univ _)
      _ ≤ n i := by simpa using (card_image_le (s := univ) (f := fun j : Fin (n i) => rows ⟨i, j⟩))
      _ ≤ _ := by
        rw [hQ]
        exact (needed_le holder q i).trans (Nat.add_le_add_right (by split_ifs <;> omega) _)

theorem group_order [Fintype I] (holder : S → I) (C : Type) [Fintype C] (q : ℕ) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    ∃ (e : Grouping holder C (Fin q)) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) =
        (r ⟨i, (orderedSlot holder q hq i (rank i) s).1⟩, (orderedSlot holder q hq i (rank i) s).2) :=
  assigned holder C (Fin q) q (Fintype.card_fin _) hq hp hsize
    (fun i => orderedSlot holder q hq i (rank i))

theorem group [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (hq : 0 < Fintype.card Q) (hp : (univ.image holder).card * Fintype.card Q ≤ Fintype.card S)
    (hsize : Fintype.card C * Fintype.card Q = 2 * Fintype.card S) :
    Nonempty (Grouping holder C Q) := by
  obtain ⟨e, _⟩ := assigned holder C Q _ rfl hq hp hsize fun i =>
    (orderedSlot holder _ hq i (Fintype.equivFin _)).trans <|
      (Function.Embedding.refl _).prodMap (Fintype.equivFin Q).symm.toEmbedding
  exact ⟨e⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

private def position (x : J × S) := (loc x.1 x.2, χ (loc x.1 x.2).1 x.1)

def counts : PackRows.Inventory H m d :=
  fun i t c => Fintype.card {x // position loc χ x = ((i, t), c)}

def lengths (b : ℕ) : PackRows.Inventory H m d := fun i t c => counts loc χ i t c * b

theorem lengths_eq (b : ℕ) (i : Fin H) (t : Fin m) (c : Fin d) :
    lengths loc χ b i t c =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t) ∧ χ (loc x.1 x.2).1 x.1 = c).card * b := by
  simp only [lengths, counts, Fintype.card_subtype, position, Prod.mk.injEq]

private def flattenFromPoints (l : PackRows.Inventory H m d) :
    (Σ z : (Fin H × Fin m) × Fin d, Fin (l z.1.1 z.1.2 z.2)) ≃ PackRows.Endpoints l where
  toFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  invFun p := ⟨((p.1, p.2.1), p.2.2.1), p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sortedIndex {A : Type} [Fintype A] (key : A → ℕ) (hk : Function.Injective key) :
    A ≃ Fin (Fintype.card A) :=
  let e : A ≃ Σ _ : A, Fin 1 :=
    ⟨fun x => ⟨x, 0⟩, Sigma.fst, fun _ => rfl, fun x => by
      rcases x with ⟨x, i⟩; rw [Fin.eq_zero i]⟩
  (e.trans (Routing.pack (fun _ => 1) key (fun _ _ _ _ he => hk he))).trans (finCongr (by simp))

private def index : J × S ≃ Fin (Fintype.card J * Fintype.card S) :=
  ((Fintype.equivFin J).prodCongr (Fintype.equivFin S)).trans finProdFinEquiv

private def orderedAt (z : (Fin H × Fin m) × Fin d) :
    Fiber (position loc χ) z ≃ Fin (Fintype.card (Fiber (position loc χ) z)) :=
  sortedIndex (fun t => (index t.val).val)
    (Fin.val_injective.comp (index.injective.comp Subtype.val_injective))

def stack : J × S ≃ PackRows.Endpoints (counts loc χ) :=
  (Equiv.sigmaFiberEquiv (position loc χ)).symm.trans <|
    (Equiv.sigmaCongrRight (orderedAt loc χ)).trans
      (flattenFromPoints (counts loc χ))

theorem stack_slot
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (i : J) (s : S) :
    (stack loc χ (i, s)).2.2.2.val =
      (univ.filter fun t => loc i t = loc i s ∧ Fintype.equivFin S t < Fintype.equivFin S s).card := by
  let pos := position loc χ
  let key : J × S → ℕ := fun t => (index t).val
  change (∑ _t ∈ (univ.filter fun t : Fiber pos (pos (i, s)) => key t.val < key (i, s)), 1) = _
  rw [sum_filter, ← sum_subtype (univ.filter fun z => pos z = pos (i, s))
    (fun _ => mem_filter_univ _) (fun z => if key z < key (i, s) then 1 else 0), sum_filter,
    Fintype.sum_prod_type, sum_eq_single i]
  · rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    have he : key (i, t) < key (i, s) ↔ Fintype.equivFin S t < Fintype.equivFin S s := by
      change _ + Fintype.card S * (Fintype.equivFin J i).val <
        _ + Fintype.card S * (Fintype.equivFin J i).val ↔ _
      exact Nat.add_lt_add_iff_right
    by_cases h : loc i t = loc i s <;> simp [pos, position, h, he]
  · intro j _ hj
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    intro he
    exact hj (sep j i t s (congrArg (fun z => z.1.1) he) (congrArg Prod.snd he))
  · simp

private def scale (l : PackRows.Inventory H m d) (b : ℕ) :
    PackRows.Endpoints l × Fin b ≃ PackRows.Endpoints (fun i t c => l i t c * b) where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, finProdFinEquiv (p.1.2.2.2, p.2)⟩
  invFun p := (⟨p.1, p.2.1, p.2.2.1, (finProdFinEquiv.symm p.2.2.2).1⟩,
    (finProdFinEquiv.symm p.2.2.2).2)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨i, t, c, j⟩ := p
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

def point (b : ℕ) : (J × S) × Fin b ≃ PackRows.Endpoints (lengths loc χ b) :=
  ((stack loc χ).prodCongr (.refl _)).trans (scale _ b)

@[simp] theorem point_host {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).1 = (loc i s).1 := rfl

@[simp] theorem point_block {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.1 = (loc i s).2 := rfl

@[simp] theorem point_channel {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.2.1 = χ (loc i s).1 i := rfl

theorem point_slot {b : ℕ} (x : J × S) (k : Fin b) :
    (point loc χ b (x, k)).2.2.2.val = (stack loc χ x).2.2.2.val * b + k.val := by
  change k.val + b * (stack loc χ x).2.2.2.val = _
  ac_rfl

theorem point_rank {b : ℕ} (x : J × S) (k : Fin b) :
    PackRows.rank _ (point loc χ b (x, k)) = PackRows.rank _ (stack loc χ x) * b + k.val := by
  let z := stack loc χ x
  change PackRows.start (fun i => counts loc χ z.1 i z.2.2.1 * b) z.2.1 +
    (finProdFinEquiv (z.2.2.2, k)).val = PackRows.rank _ z * b + k.val
  simp only [PackRows.rank, PackRows.start, PackRows.port, Routing.offset, ← sum_mul,
    show (finProdFinEquiv (z.2.2.2, k)).val = k.val + b * z.2.2.2.val from rfl, Nat.add_mul]
  ac_rfl

private def listPorts (l : PackRows.Inventory H m d) :
    PackRows.Endpoints l ≃ (Σ z : Fin H × Fin d, PackRows.Blocks (PackRows.port (l z.1) z.2)) where
  toFun p := ⟨(p.1, p.2.2.1), p.2.1, p.2.2.2⟩
  invFun p := ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem port_ordinals
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j) (i : J) (v : Fin H) :
    let A := Fiber (fun s => (loc i s).1) v
    ∃ rank : A ≃ Fin (Fintype.card A), ∀ s : A,
      (rank s).val = PackRows.rank _ (stack loc χ (i, s.val)) := by
  intro A
  by_cases hn : Nonempty A
  swap
  · exact ⟨Fintype.equivFin _, fun s => (hn ⟨s⟩).elim⟩
  let n (z : Fin H × Fin d) := ∑ t, counts loc χ z.1 t z.2
  let e : J × S ≃ Σ z, Fin (n z) := ((stack loc χ).trans (listPorts _)).trans
    (Equiv.sigmaCongrRight fun _ => PackRows.order _)
  have key (s : A) : (e (i, s.val)).1 = (v, χ v i) :=
    Prod.ext s.property (congrArg (fun a => χ a i) s.property)
  let pos (s : A) : Fin (n (v, χ v i)) := (e (i, s.val)).2.cast (congrArg n (key s))
  have hi : Function.Injective pos := by
    intro s t h
    have he := (key s).trans (key t).symm
    have eq : e (i, s.val) = e (i, t.val) :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg n he)).mpr (congrArg Fin.val h))
    exact Subtype.ext (congrArg Prod.snd (e.injective eq))
  have hr : Function.Surjective pos := by
    intro k
    obtain ⟨⟨j, t⟩, he⟩ := e.surjective ⟨(v, χ v i), k⟩
    have hv : (loc j t).1 = v := congrArg (fun a => a.1.1) he
    have hc : χ (loc j t).1 j = χ v i := congrArg (fun a => a.1.2) he
    have := sep j i t hn.some.val (hv.trans hn.some.property.symm)
      (hc.trans (congrArg (fun a => χ a i) hn.some.property.symm))
    subst j
    exact ⟨⟨t, hv⟩, Fin.ext (congrArg (fun z => z.2.val) he)⟩
  let f := Equiv.ofBijective pos ⟨hi, hr⟩
  have hc : n (v, χ v i) = Fintype.card A := by simpa using Fintype.card_congr f.symm
  exact ⟨f.trans (finCongr hc), fun _ => rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset PackRows
open scoped Classical

variable {J S C : Type} [Fintype J] [Fintype S] [Fintype C] {H m d b q u v K : ℕ}

private theorem split (n q b : ℕ) (hq : 0 < q) (k : Fin b) :
    (n * b + k.val) / (q * b) = n / q ∧ (n * b + k.val) % (q * b) = n % q * b + k.val := by
  have hb : 0 < b := by have := k.isLt; omega
  have lo : n % q * b + k.val < q * b := calc
    _ < n % q * b + b := Nat.add_lt_add_left k.isLt _
    _ = (n % q + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt n hq)
  have he : n * b + k.val = (q * b) * (n / q) + (n % q * b + k.val) := by
    rw [← Nat.add_assoc, Nat.mul_right_comm q b, ← Nat.add_mul, Nat.div_add_mod]
  rw [he, Nat.mul_add_div (Nat.mul_pos hq hb), Nat.div_eq_of_lt lo, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lo]
  exact ⟨rfl, rfl⟩

private theorem aligned (holder : S → Fin H) (ordinal : S → ℕ)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i)))
    (hr : ∀ i s, (rank i s).val = ordinal s.val)
    (hq : 0 < q) (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) :
    ∃ e : S ⊕ S ≃ C × Fin q,
      (∀ s, (e (.inl s)).2.val = ordinal s % q) ∧
      (∀ s t, (e (.inl s)).1 = (e (.inl t)).1 ↔
        holder s = holder t ∧ ordinal s / q = ordinal t / q) := by
  obtain ⟨e, r, he⟩ := group_order holder C q hq hp hsize rank
  have pos (s : S) := he (holder s) ⟨s, rfl⟩
  refine ⟨e.order, fun s => ?_, fun s t => ?_⟩
  · rw [pos s]
    change (rank _ _).val % q = _
    rw [hr]
  · constructor
    · intro h
      refine ⟨e.same _ _ h, ?_⟩
      rw [pos s, pos t] at h
      have h' := congrArg (fun z => z.2.val) (r.injective h)
      change (rank _ _).val / q = (rank _ _).val / q at h'
      simpa only [hr] using h'
    · rintro ⟨hh, ho⟩
      rw [he (holder t) ⟨s, hh⟩, pos t]
      apply congrArg (fun j => r ⟨holder t, j⟩)
      apply Fin.ext
      change (rank _ _).val / q = (rank _ _).val / q
      simpa only [hr] using ho

variable (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) {d' : ℕ}

theorem pack_ports (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hq : 0 < q) (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : Inventory H m d') (L : PackRows.Layout (append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (extendR l _ (point loc χ b ((i, s), k)))
    ∃ e : J → S ⊕ S ≃ C × Fin q,
      (∀ i s k, (slot i s k).2.val = (e i (.inl s)).2.val * b + k.val) ∧
      (∀ i j s t k a, (slot i s k).1 = (slot j t a).1 ↔
        i = j ∧ (e i (.inl s)).1 = (e j (.inl t)).1) := by
  intro slot
  let ord i s := rank _ (stack loc χ (i, s))
  choose f hf using port_ordinals loc χ sep
  choose e epos erow using fun i => aligned (fun s => (loc i s).1) (ord i)
    (f i) (hf i) hq (cap i) hsize
  refine ⟨e, ?_, ?_⟩
  · intro i s k
    rw [epos]
    unfold slot
    rw [L.ordinal, rank_extendR, point_rank, ← width]
    exact (split (ord i s) q b hq k).2
  · intro i j s t k a
    unfold slot
    rw [L.row_eq, and_assoc, rank_extendR, rank_extendR, point_rank, point_rank, ← width,
      (split _ q b hq k).1, (split _ q b hq a).1]
    change ((loc i s).1 = (loc j t).1 ∧ Fin.natAdd d' (χ (loc i s).1 i) = Fin.natAdd d' (χ (loc j t).1 j) ∧
      ord i s / q = ord j t / q) ↔ _
    constructor
    · rintro ⟨hm, hh, ho⟩
      have := sep i j s t hm ((Fin.natAddEmb d').injective hh)
      subst j
      exact ⟨rfl, (erow i s t).mpr ⟨hm, ho⟩⟩
    · rintro ⟨rfl, hh⟩
      obtain ⟨hm, ho⟩ := (erow i s t).mp hh
      exact ⟨hm, by rw [hm], ho⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Filter

theorem limits (v B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ h p w : ℕ, h ≤ v * j ^ 2 → 2 ^ j ≤ p → p ≤ w → w ≤ 2 ^ (2 * B * j) →
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  let k := v + 4 + 2 * B
  filter_upwards [eventually_ge_atTop (2 * k), replication (by norm_num : (0 : ℝ) < 1) (2 * k)]
    with j hj hr h p w hh hp hw he
  have hj' : 1 ≤ j := by unfold k at hj; omega
  have hq : h + 4 + 2 * B * j ≤ k * j ^ 2 := by
    unfold k
    nlinarith only [hh, Nat.mul_le_mul_left (2 * B) (show j ≤ j ^ 2 by nlinarith),
      show 1 ≤ j ^ 2 by nlinarith]
  have hf : 2 * (k * j ^ 2) ≤ 2 ^ j := by
    have hm := hr (2 ^ j) le_rfl
    rw [Real.rpow_one] at hm
    have hn : (2 : ℕ) ^ (2 * k * j ^ 2) ≤ 2 ^ (2 ^ j) := by exact_mod_cast hm
    simpa [mul_assoc] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn
  have hl : h + 4 ≤ p := by omega
  have hn : j ≤ Nat.clog 2 w :=
    (Nat.clog_pow 2 j (by decide)).symm.le.trans (Nat.clog_mono_right 2 (hp.trans hw))
  have htop : k * j ^ 2 ≤ (Nat.clog 2 w) ^ 3 := calc
    _ ≤ j * j ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = j ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hn _
  refine ⟨hl, le_trans ?_ (le_min (Nat.pow_le_pow_right (by decide) (hq.trans htop))
    (Nat.pow_le_pow_right (by decide) (show h + 4 + 2 * B * j ≤ w / 2 by omega)))⟩
  calc
    _ ≤ 2 * 2 ^ (h + 2) * (2 * 2 ^ (2 * B * j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by simp only [pow_add]; ring

theorem recipe_limits {F : Type} [Field F] (P : Recipe F) (R Q B : ℕ) (hB : 6 + Q ≤ B) :
    ∀ᶠ j : ℕ in atTop, ∀ z w : ℕ, 2 ^ (B * j) ≤ w → w ≤ 2 ^ (2 * B * j) →
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w → w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z →
      let h := P.blocks R j
      let p := P.b ^ j * z
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  filter_upwards [eventually_ge_atTop 1, limits (R + P.n * (P.H + 5)) B]
    with j hj ht z w hl hu hlo hup
  apply ht _ _ w _ _ _ hu
  · unfold Recipe.blocks Recipe.group
    nlinarith only [Nat.mul_le_mul_left R (show j ≤ j ^ 2 by nlinarith)]
  · have hd : 32 * 2 ^ (Q * j) * 2 ^ j ≤ 32 * 2 ^ (Q * j) * (P.b ^ j * z) := calc
      _ = 2 ^ (5 + Q * j + j) := by simp [pow_add]
      _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ w := hl
      _ ≤ _ := by simpa [mul_assoc] using hup
    exact Nat.le_of_mul_le_mul_left hd (by positivity)
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16 * 2 ^ (Q * j))).trans
      (by simpa [mul_assoc] using hlo)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Finset Packing PackRows
open scoped Classical

namespace Exterior

theorem arity {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
    (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) (b : ℕ) (i : Fin H) (t : Fin m) :
    PackRows.arity (lengths loc χ b i) t =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t)).card * b := by
  simp only [PackRows.arity, lengths_eq, ← sum_mul]
  congr 1
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : loc x.1 x.2 = (i, t) <;> simp [h]

end Exterior
namespace Stack.Holders

variable {F : Type} {x y : Wire} {h u a z K H m : ℕ} {G : Diagram F x y}
  {Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z}
  (p : Holders G Q K) (f : Q.V ↪ Fin H) (g : Cell a ↪ Fin m)

def loc (i : Outer x y) (t : Cell h) := (f (p.core i t), g (p.block t))

theorem channels (d : ℕ) (hd : 0 < d)
    (names : ∀ v, (univ.filter fun i : Outer x y => ∃ t, p.core i t = v).card ≤ d) :
    ∃ χ : Fin H → Outer x y → Fin d, ∀ i j s t,
      (p.loc f g i s).1 = (p.loc f g j t).1 →
      χ (p.loc f g i s).1 i = χ (p.loc f g j t).1 j → i = j := by
  let A (v : Fin H) := univ.filter fun i => ∃ t, (p.loc f g i t).1 = v
  have lim (v : Fin H) : (A v).card ≤ d := by
    by_cases hv : ∃ z, f z = v
    · obtain ⟨z, rfl⟩ := hv
      simpa [A, loc, f.injective.eq_iff] using names z
    · have no i t : (p.loc f g i t).1 ≠ v := fun he => hv ⟨_, he⟩
      simp [A, no]
  let code (v : Fin H) : ↥(A v) ↪ Fin d :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using lim v))
  let χ (v : Fin H) (i : Outer x y) := if hi : i ∈ A v then code v ⟨i, hi⟩ else ⟨0, hd⟩
  refine ⟨χ, fun i j s t eq he => ?_⟩
  have hi : i ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, s, eq⟩
  have hj : j ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, t, rfl⟩
  rw [eq] at he
  simp only [χ, dite_eq_left hi, dite_eq_left hj] at he
  exact congrArg Subtype.val ((code _).injective he)

theorem capacity (k q : ℕ) (ha : a ≤ h) (hK : k * q ≤ 2 ^ a)
    (reach : ∀ i, (univ.image (p.core i)).card ≤ k * 2 ^ (h - a)) (i : Outer x y) :
    (univ.image fun t => (p.loc f g i t).1).card * q ≤ Fintype.card (Cell h) := by
  have hc : (univ.image fun t => (p.loc f g i t).1).card ≤ (univ.image (p.core i)).card := by
    change (univ.image (f ∘ p.core i)).card ≤ _
    rw [← image_image]
    exact card_image_le
  calc
    _ ≤ (k * 2 ^ (h - a)) * q := Nat.mul_le_mul_right _ (hc.trans (reach i))
    _ = k * q * 2 ^ (h - a) := by ring
    _ ≤ 2 ^ a * 2 ^ (h - a) := Nat.mul_le_mul_right _ hK
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha, card_cell]

theorem load_eq {d b : ℕ} (χ : Fin H → Outer x y → Fin d) (hu : u = b * z) (v : Q.V) (t : Cell a) :
    (PackRows.arity (Exterior.lengths (p.loc f g) χ b (f v)) (g t) : ℝ) * z =
      (Q.tetherLoad (v, t) : ℝ) := by
  rw [HostNet.tetherLoad, port_load]
  rw [Exterior.arity, Nat.cast_mul, mul_assoc, ← Nat.cast_mul, ← hu, push,
    ← (bit h u x y).sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [Fintype.sum_prod_type, Function.comp_apply, p.tip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_boole, sum_mul, Fintype.sum_prod_type]
  simp only [loc, Prod.mk.injEq, f.injective.eq_iff, g.injective.eq_iff, mul_comm]

end Stack.Holders
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {h z c a K : ℕ}

namespace Stack

abbrev strips (h c z : ℕ) (x y : Wire) :
    ((Outer x y × Cell h) × Fin c) × Fin z ≃
    Outer (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z))) :=
  (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr finProdFinEquiv).trans <|
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodComm _ _).trans (bit h (c * z) x y)

end Stack

namespace Exterior

variable {S : Scheme F} {r : S.format.obj} {D : Diagram F x y}

theorem boundary_owner (p : S.Presentation r D) (i : Stack.Outer x y) :
    (p.boundary i).val.1.1 = p.vertex (portEnd D i) := by
  have H (j : D.End) : (p.toSeating.ends j).1.1 = p.vertex (D.station j) := by
    obtain ⟨⟨k, t⟩, rfl⟩ := D.portEquiv.surjective j
    rw [p.toSeating.ends_at, D.station_port]
    rfl
  cases i with
  | inl i => exact H (.inl (.inl i))
  | inr i => exact H (.inr (.inl i))

variable {Q : HostNet F (Stack.fringe (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z)))) a z}
  (p : S.Posting r Q) (L : Stack.Holders D Q K)

abbrev ports := (Stack.strips h c z x y).trans p.toPresentation.boundary

theorem ports_at (i : Stack.Outer x y) (b : Cell h) (j : Fin c) (t : Fin z) :
    (ports p (((i, b), j), t)).val.1.1 = (p.host (L.core i b), p.block (L.block b), 0) := by
  change (p.toPresentation.boundary (Stack.bit _ _ _ _ ((b, finProdFinEquiv (j, t)), i))).val.1.1 = _
  rw [boundary_owner, p.vertex_eq, L.tip]

theorem addresses {d : ℕ} (χ : Fin (2 ^ S.m) → Stack.Outer x y → Fin d)
    (hz : 0 < z) (he : Strips (ports p)) :
    let loc := L.loc p.host p.block
    ∃ e : outer S r z ≃ PackRows.Endpoints (lengths loc χ c),
      (∀ j, (e j).1 = j.val.1 ∧ (e j).2.1 = j.val.2.1) ∧
      ∀ i t, ports p (i, t) =
        toOuter (p.all_uniform (he.uniform hz)) (e.symm (point loc χ c i)) t := by
  intro loc
  obtain ⟨f, hf⟩ := Strips.segments (p.all_uniform (he.uniform hz)) he hz
  let e := f.symm.trans (point loc χ c)
  refine ⟨e, ?_, ?_⟩
  · intro j
    obtain ⟨⟨⟨i, b⟩, u⟩, rfl⟩ := f.surjective j
    rw [show e (f ((i, b), u)) = point loc χ c ((i, b), u) from
      congrArg (point loc χ c) (f.symm_apply_apply _)]
    have hv := ports_at p L i b u ⟨0, hz⟩
    rw [hf] at hv
    exact ⟨(congrArg Prod.fst hv).symm, (congrArg (fun a => a.2.1) hv).symm⟩
  · intro i t
    simp only [e, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact hf i t

end Exterior
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

structure Descriptor (J S I Q : Type) [Fintype I] (n : ℕ) where
  place : J × S ↪ I × Q
  owner : I → Option J
  addr : I → Q → Option S
  owner_eq : ∀ i j, owner i = some j ↔ ∃ s, (place (j, s)).1 = i
  addr_eq : ∀ i q j s, owner i = some j ∧ addr i q = some s ↔ place (j, s) = (i, q)
  bound : ∀ j, count owner j ≤ n

variable {J S I Q : Type} [Fintype I] {n : ℕ}

namespace Descriptor
variable (D : Descriptor J S I Q n)

theorem cover (j : J) (s : S) : ∃! a : I × Q, D.owner a.1 = some j ∧ D.addr a.1 a.2 = some s :=
  ⟨D.place (j, s), (D.addr_eq _ _ _ _).mpr rfl, fun _ h => ((D.addr_eq _ _ _ _).mp h).symm⟩

variable {X N K P : Type} (B : Input X I J S Q N K P) (x : X → Bool)

theorem valid (name : ∀ i, (B.header i).read x = (D.owner i).map B.names)
    (addr : ∀ i j, D.owner i = some j → ∀ q, decode (fun k => B.payload x i (q, .inl k)) =
      (D.addr i q).map B.keys) : B.Valid n x D.owner D.addr := by
  refine ⟨name, ?_, D.cover, D.bound⟩
  intro i j hi q
  have := addr i j hi q
  have h := congrArg (Option.map (fun f : K → Bool => Sum.elim f (fun p => B.payload x i (q, .inr p)))) this
  unfold stackRead
  unfold decode at h
  cases hb : B.payload x i (q, .inl none) <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true,
    Option.map_none, Option.map_some, Option.map_map] at h ⊢ <;> exact h

theorem supplied : B.Supplied x D.owner D.addr ↔ ∀ j s t,
    B.payload x (D.place (j, s)).1 ((D.place (j, s)).2, .inr t) = x (B.source j s t) := by
  constructor
  · intro h j s t
    obtain ⟨hv, hs⟩ := (D.addr_eq _ _ j s).mpr (Prod.mk.eta (p := D.place (j, s))).symm
    exact congrFun (h _ _ _ _ hv hs) t
  · intro h i j k s hv hs
    have he := (D.addr_eq i k j s).mp ⟨hv, hs⟩
    funext t
    simpa only [he, Function.comp_apply] using h j s t

end Descriptor

private theorem descriptor [Fintype S] (loc : J × S ↪ I × Q)
    (same : ∀ a b, (loc a).1 = (loc b).1 → a.1 = b.1)
    (cap : ∀ j, (univ.image fun s => (loc (j, s)).1).card ≤ n) :
    ∃ D : Descriptor J S I Q n, D.place = loc := by
  let owner i := if h : ∃ x, (loc x).1 = i then some h.choose.1 else none
  let addr i q := if h : ∃ x, loc x = (i, q) then some h.choose.2 else none
  have ho i j : owner i = some j ↔ ∃ s, (loc (j, s)).1 = i := by
    unfold owner
    split
    · rename_i h
      refine ⟨fun he => ?_, fun ⟨s, hs⟩ => congrArg some (same _ _ (h.choose_spec.trans hs.symm))⟩
      rw [← Option.some.inj he]
      exact ⟨h.choose.2, h.choose_spec⟩
    · rename_i h
      exact iff_of_false (by simp) (fun ⟨s, hs⟩ => h ⟨(j, s), hs⟩)
  refine ⟨⟨loc, owner, addr, ho, ?_, ?_⟩, rfl⟩
  · intro i q j s
    constructor
    · rintro ⟨ho', ha⟩
      unfold addr at ha
      split at ha
      · rename_i h
        obtain ⟨t, ht⟩ := (ho i j).mp ho'
        have hj := same h.choose (j, t) ((congrArg Prod.fst h.choose_spec).trans ht.symm)
        have eq : h.choose = (j, s) := Prod.ext hj (Option.some.inj ha)
        exact eq ▸ h.choose_spec
      · cases ha
    · intro he
      have h : ∃ x, loc x = (i, q) := ⟨_, he⟩
      exact ⟨(ho i j).mpr ⟨s, congrArg Prod.fst he⟩,
        by simp only [addr, dite_eq_left h, loc.injective (h.choose_spec.trans he.symm)]⟩
  · intro j
    rw [count, sum_boole, Nat.cast_id]
    refine le_trans (card_le_card ?_) (cap j)
    intro i hi
    obtain ⟨s, hs⟩ := (ho i j).mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨s, mem_univ _, hs⟩

variable [Fintype J] [Fintype S] {H m d b q u v K d' : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

theorem make_descriptor (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 →
      χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hb : 0 < b) (hq : 0 < q)
    (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (size : n * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : PackRows.Inventory H m d') (L : PackRows.Layout (PackRows.append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (PackRows.extendR l _ (point loc χ b ((i, s), k)))
    ∃ D : Descriptor J S (PackRows.Address v K) (Fin q) n,
      ∀ i s k, (slot i s k).1 = (D.place (i, s)).1 ∧
        (slot i s k).2.val = (D.place (i, s)).2.val * b + k.val := by
  intro slot
  obtain ⟨e, he, hr⟩ := pack_ports (C := Fin n) loc χ sep hq cap (by simpa using size) width l L
  let k : Fin b := ⟨0, hb⟩
  let f (z : J × S) := ((slot z.1 z.2 k).1, (e z.1 (.inl z.2)).2)
  have same (x y : J × S) (h : (f x).1 = (f y).1) : x.1 = y.1 := ((hr _ _ _ _ _ _).mp h).1
  have inj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    obtain ⟨rfl, r⟩ := (hr i j s t k k).mp h
    exact Prod.ext rfl (Sum.inl.inj ((e i).injective (Prod.ext r h')))
  let pos := Function.Embedding.mk f inj
  have capacity (i : J) : (univ.image fun s => (pos (i, s)).1).card ≤ n := by
    let A := univ.image fun s => (pos (i, s)).1
    have rep (a : A) : ∃ s, (slot i s k).1 = a.val := by
      obtain ⟨s, _, hs⟩ := mem_image.mp a.property
      exact ⟨s, hs⟩
    choose witness hw using rep
    let g (a : A) := (e i (.inl (witness a))).1
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext ((hw a).symm.trans (((hr _ _ _ _ k k).mpr ⟨rfl, hab⟩).trans (hw b)))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg
  obtain ⟨D, hD⟩ := descriptor pos same (by convert! capacity using 1; congr! 3)
  refine ⟨D, fun i s z => ?_⟩
  rw [hD]
  exact ⟨(hr i i s s z k).mpr ⟨rfl, rfl⟩, he i s z⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end
end
