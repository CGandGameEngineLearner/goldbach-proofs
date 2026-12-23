import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book034
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book041
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

abbrev Checks (q d : ℕ) := Format.pair (.vec q (.vec d (.vec q .bit))) (.vec q (Flags d))
abbrev Adjacency (q : ℕ) := Format.vec q (Flags q)

variable {q d t : ℕ}

def adjacency (x : (Checks q d).obj) (i k : B q) : Bool × Bool :=
  (decide (∃ j, x.1 i j k = true ∧ (x.2 i j).1 = true),
   decide (∃ j, x.1 i j k = true ∧ (x.2 i j).2 = true))

variable (F : Type) [Field F]

private theorem any_flags (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true)) 3 := by
  let f (z : Bool × Bool) := z.1 && z.2
  have both := Circuit.map (A := .pair .bit .bit) (D := .bit) (fun _ : B d => f)
    (fun _ => Coloring.small (F := F) (A := .pair .bit .bit) (by simp) f)
  have one : Circuit F (.vec d .bit) .bit (fun x => decide (∃ j, x j = true)) (5 * 2 ^ d + 1) := by
    have net := (Install.BNet.any F (B d)).pull (fun i => (i, ()))
    unfold Circuit
    convert net using 1
    · funext a i
      change decide (∃ j, a (j, ()) = true) = _
      simp [Function.comp_apply]
    · simp
      omega
  have net : Circuit F (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true))
      (2 ^ d * 200 + (5 * 2 ^ d + 1)) := by
    convert both.comp one using 1
    funext x
    simp [f]
  refine ⟨_, net, ?_⟩
  simp only [Flags, Format.width_vec, Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_adjacency (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Checks q d) (Adjacency q) adjacency 16 := by
  have ha : (Checks q d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Checks, Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    calc
      _ ≤ t * (t * (t * 1)) + t * (t * (1 + 1)) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Flags d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    ring_nf
    omega
  have edge (i k : B q) : Cheap F 0 t (Checks q d) (.pair .bit .bit) (fun x => adjacency x i k) 6 := by
    have l : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).1)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inl z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    have r : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).2)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inr z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    exact (l.comp (any_flags F hd)).pair (r.comp (any_flags F hd))
  exact (Cheap.share _ (fun i => Cheap.share _ (edge i) hq) hq).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring Install Packing
open scoped Classical

variable {m d a h b q t : ℕ} {V : Type}

def fromGroup (X : (Group.Input m d a h b).obj) (core : Bool) : (Input m d).obj :=
  fun i j => ((X i).2.1 && (if core then ((X i).2.2.1 j).2 else ((X i).2.2.1 j).1), (X i).1 j)

theorem presents {X : (Group.Input m d a h b).obj} {g : V ↪ B m}
    {E C : V → Finset V} {l : V × Cell a → Cell h → ℝ} {f : B b → ℝ}
    (H : Group.Presents X g E C l f) (core : Bool) :
    Presents (if core then C else E) g (fromGroup X core) := by
  constructor
  · intro v u
    have live := (H.live (g v)).mpr ⟨v, rfl⟩
    have mask (y : V) : y ∈ (if core then C else E) v ↔
        ∃ j, (X (g v)).1 j = g y ∧ (fromGroup X core (g v) j).1 = true := by
      cases core
      · simpa [fromGroup, live] using H.edge v y
      · simpa [fromGroup, live] using H.core v y
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy⟩ := H.closed v j
      exact ⟨y, (mask y).mpr ⟨j, hy.symm, congrArg Prod.fst hj⟩, hy.trans (congrArg Prod.snd hj)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, he, hj⟩ := (mask y).mp hy
      exact ⟨j, Prod.ext hj he⟩
  · intro v hv j
    have he : (X v).2.1 = false := Bool.eq_false_iff.mpr (fun h => hv ((H.live v).mp h))
    simp [fromGroup, he]

private theorem mask_depends (core : Bool) :
    Depends ((Input m d).code ∘ (fun x => fromGroup x core) ∘ (Group.Input m d a h b).code.symm) 2 := by
  let T := Group.Input m d a h b
  rintro ⟨i, j, k | k⟩
  · let live : T.pins := (i, .inr (.inl ()))
    let bit : T.pins := (i, .inr (.inr (.inl (j, if core then .inr () else .inl ()))))
    refine ⟨{live, bit}, Finset.card_le_two, fun x y he => ?_⟩
    have hl := he live (by simp)
    have hb := he bit (by simp)
    cases core <;> exact congrArg₂ (· && ·) hl hb
  · let pin : T.pins := (i, .inl (j, k))
    refine ⟨{pin}, by simp, fun x y he => ?_⟩
    exact (congrFun (T.code.apply_symm_apply x) pin).trans
      ((he pin (by simp)).trans (congrFun (T.code.apply_symm_apply y) pin).symm)

variable (F : Type) [Field F]

theorem fromGroup_circuit (core : Bool) :
    Circuit F (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core)
      ((Group.Input m d a h b).width + 68 * (Input m d).width) :=
  (mask_depends core).bnet F

theorem cheap_fromGroup (core : Bool) (hm : m ≤ t) (hd : 2 ^ d ≤ t)
    (ha : 2 ^ a ≤ t) (hh : 2 ^ h ≤ t) (hb : b ≤ t) :
    Cheap F m t (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core) 5 := by
  refine ⟨_, fromGroup_circuit F core, ?_⟩
  let A := Group.Input m d a h b
  let E := Input m d
  change A.width + E.width + (A.width + 68 * E.width) ≤ _
  have hi : A.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [A, Group.Input, Fmt.bank, Group.Parcel, Group.Flags,
      Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * t + (1 + (t * (1 + 1) + t * (t * t))) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have ho : E.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [E, Input, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (1 + t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  calc
    _ ≤ 100 * (2 ^ m * (100 + t) ^ 4) := by omega
    _ ≤ _ := by
      rw [mul_comm 100, pow_succ (100 + t) 4, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)

def coreFlags (g : B m → B d → B m) (c : B m → B q → B m) (x : B m) (i : B d) :=
  decide (∃ k, c x k = g x i)

private theorem any_net (hq : 2 ^ q ≤ t) :
    Cheap F 0 t (.vec q .bit) .bit (fun x => decide (∃ i, x i = true)) 2 := by
  have net := (BNet.any F (B q)).rename (Equiv.prodUnique (B q) Unit).symm (.refl _)
  refine ⟨2 * Fintype.card (B q) + 1, ?_, ?_⟩
  · unfold Circuit
    convert net using 1
    funext x u
    change decide (∃ i, x (i, ()) = true) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    rfl
  · rw [Format.width_vec, Format.width_bit, Fintype.card_fin]
    ring_nf
    omega

theorem cheap_coreFlags (hm : m ≤ t) (hd : 2 ^ d ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q))
      (.vec m (.vec d .bit)) (fun x => coreFlags x.1 x.2) 16 := by
  let A := Format.pair (.vec d (.addr m)) (.vec q (.addr m))
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_addr]
    calc
      _ ≤ t * t + t * t := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  have cmp (i : B d) (j : B q) :
      Cheap F 0 t A .bit (fun x => decide (x.2 j = x.1 i)) 5 := by
    have h : Cheap F 0 t A (.pair (.addr m) (.addr m)) (fun x => (x.2 j, x.1 i)) 4 :=
      Cheap.project F ha hb (Sum.elim (fun k => .inr (j, k)) (fun k => .inl (i, k)))
        (by rintro x (k | k) <;> rfl)
    exact h.comp (cheap_eq F hm)
  have one (i : B d) : Cheap F 0 t A .bit (fun x => decide (∃ j, x.2 j = x.1 i)) 8 := by
    have h := (Cheap.share _ (cmp i) hq).comp (any_net F hq)
    convert h using 1 <;> try rfl
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
  have pairWidth : (Format.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q)).width ≤
      2 ^ m * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec m, Format.width_vec m, ← mul_add, ← Format.width_pair]
    exact Nat.mul_le_mul_left _ (by simpa only [pow_zero, one_mul] using ha)
  have net := (Cheap.id F pairWidth).zip.comp
    (Cheap.map (h := m) _ (fun _ => Cheap.share _ one hd))
  exact net.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring hiding Rows
open Install Neighborhood
open scoped Classical
variable {m e q k t : ℕ}

def extend (e : ℕ) (u : (Rows m q).obj) : (Rows (m + e) (q + e)).obj :=
  fun x i => (Match.rowIndex m e).symm
    (u (Match.rowIndex m e x).1 (Match.rowIndex q e i).1, (Match.rowIndex q e i).2)

def mask (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) : (Mask m (q + e) k).obj :=
  fun x => maskRows (extend e u) g ((Match.rowIndex m e).symm (x, 0))

theorem index_eq (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) (x : B m) (i j : B q) (v w : B e) :
    index g ((Match.rowIndex m e).symm (u x i, v)) ((Match.rowIndex m e).symm (u x j, w)) =
      select (fun s => mask u g x ((Match.rowIndex q e).symm (i, v)) s ((Match.rowIndex q e).symm (j, w))) := by
  simp only [index, mask, maskRows, extend, Equiv.apply_symm_apply]

private theorem extend_depends :
    Depends ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) 1 := by
  rintro ⟨x, i, b⟩
  obtain ⟨z, hz⟩ := Match.append_pin m e b
  let p := (Match.rowIndex m e x).1
  let j := Match.rowIndex q e i
  have key (a : (Rows m q).pins → Bool) :
      ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) a (x, i, b) =
        Sum.elim (fun l => a (p, j.1, l)) ((Format.addr e).code j.2) z := by
    refine (hz _ _).trans ?_
    cases z with
    | inl l => exact congrFun ((Rows m q).code.apply_symm_apply a) (p, j.1, l)
    | inr _ => rfl
  cases z with
  | inl l =>
    refine ⟨{(p, j.1, l)}, by simp, fun a b h => ?_⟩
    rw [key, key]
    exact h _ (by simp)
  | inr l => exact ⟨∅, by simp, fun a b _ => (key a).trans (key b).symm⟩

private theorem mask_width (hq : 2 ^ q ≤ t) (hk : 2 ^ k ≤ t) :
    (Mask m q k).width ≤ 2 ^ m * (100 + t) ^ 3 := by
  simp only [Mask, Format.width_vec]
  rw [Format.width_bit, mul_one]
  rw [pow_succ, pow_two, mul_assoc]
  gcongr <;> omega

theorem cheap_mask (F : Type) [Field F] (hm : m + e ≤ t) (hq : 2 ^ (q + e) ≤ t) (hk : 2 ^ k ≤ t) :
    Cheap F (m + e) t (.pair (Rows m q) (Rows (m + e) k)) (Mask m (q + e) k)
      (fun x => mask x.1 x.2) 40 := by
  let M := m + e
  let Q := q + e
  have hQ : 2 ^ Q ≤ t := hq
  have hp : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hq' : 2 ^ q ≤ t := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hq
  have h₁ : (Rows m q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₂ : (Rows M Q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₃ : (Rows M k).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have ha : Cheap F M t (Rows m q) (Rows M Q) (extend e) 3 := by
    refine ⟨_, extend_depends.bnet F, ?_⟩
    change (Rows m q).width + (Rows M Q).width +
      ((Rows m q).width + 34 * (Rows M Q).width) ≤ _
    have hb : 100 * (2 ^ M * (100 + t) ^ 2) ≤ 2 ^ M * (100 + t) ^ 3 := by
      rw [pow_succ' (100 + t) 2, mul_left_comm 100]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    omega
  let A := Mask M Q k
  let D := Mask m Q k
  have hd : D.width ≤ 2 ^ M * (100 + t) ^ 3 := (mask_width hq hk).trans (Nat.mul_le_mul_right _ hp)
  have pr : Cheap F M t A D (fun a x => a ((Match.rowIndex m e).symm (x, 0))) 4 :=
    Cheap.project F (mask_width hq hk) hd (fun j => ((Match.rowIndex m e).symm (j.1, 0), j.2))
      (fun _ _ => rfl)
  have mid := cheap_maskRows F hm hq hk
  have hi : (Format.pair (Rows m q) (Rows M k)).width ≤ 2 ^ M * (100 + t) ^ 3 := by
    rw [Format.width_pair, pow_succ (100 + t) 2, ← mul_assoc]
    have hle := Nat.mul_le_mul_left (2 ^ M * (100 + t) ^ 2) (show 2 ≤ 100 + t by omega)
    omega
  let base := Cheap.id F hi
  exact ((((base.fst.comp ha).pair base.snd).comp mid).comp pr).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Coloring hiding Rows
open Neighborhood Window

variable {d r : ℕ}

private theorem walkOfList (p : List (B d)) (hp : p.length ≤ r) :
    ∃ u : Walk d r, ∀ m (g : (Rows m d).obj) x, run g r u x = visit g x p := by
  induction r generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨(), fun _ _ _ => rfl⟩
  | succ r ih =>
    induction p using List.reverseRecOn with
    | nil =>
      obtain ⟨u, hu⟩ := ih [] (by simp)
      exact ⟨(none, u), fun m g x => hu m g x⟩
    | append_singleton p i _ =>
      obtain ⟨u, hu⟩ := ih p (by simpa using hp)
      refine ⟨(some i, u), fun m g x => ?_⟩
      simpa [Neighborhood.run, visit] using hu m g (g x i)

theorem visit_slot (p : List (B d)) (hp : p.length ≤ r) :
    ∃ j : B ((d + 1) * r), ∀ m (g : (Rows m d).obj) x, walks r g x j = visit g x p := by
  obtain ⟨u, hu⟩ := walkOfList p hp
  obtain ⟨j, hj⟩ := path_surjective d r u
  exact ⟨j, fun m g x => by rw [walks, hj, hu]⟩

variable {m m' e k : ℕ} {g : (Rows m d).obj} {g' : (Rows m' d).obj}
  {a : (Rows (m + e) k).obj} {a' : (Rows (m' + e) k).obj} {x : B m} {x' : B m'}
  (he : mask (walks r g) a x = mask (walks r g') a' x')
  {p q : List (B d)} (hp : p.length ≤ r) (hq : q.length ≤ r)
include he hp hq

theorem index_agree (v w : B e) :
    index a ((Match.rowIndex m e).symm (visit g x p, v)) ((Match.rowIndex m e).symm (visit g x q, w)) =
      index a' ((Match.rowIndex m' e).symm (visit g' x' p, v)) ((Match.rowIndex m' e).symm (visit g' x' q, w)) := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  rw [← hi, ← hj, ← hi, ← hj, index_eq, index_eq, he]

theorem visit_agree (ha : ∀ i, a i 0 = i) (ha' : ∀ i, a' i 0 = i) :
    visit g x p = visit g x q ↔ visit g' x' p = visit g' x' q := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  let u := (Match.rowIndex ((d + 1) * r) e).symm (i, 0)
  let v := (Match.rowIndex ((d + 1) * r) e).symm (j, 0)
  have hv := congrFun (congrFun (congrFun he u) 0) v
  simpa only [mask, maskRows, ha, ha', extend, u, v, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, and_true, decide_eq_decide, hi, hj] using hv

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

variable {F : Type} [Field F] {m d a h b : ℕ}

private def preview (x : ((Input m d a h b)).obj) := Neighborhood.mask h (fun i => (x i).1)
private def rebank (x : ((Input m d a h b)).obj) : ((Fmt.bank m (((d + 1) * h)) (Parcel d a h b))).obj := fun i => (hosts x i, (x i).2)

private theorem prepare (hh : 0 < h) :
    ((Neighborhood.Mask m (((d + 1) * h)) d)).width ≤ ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)) ∧ Circuit F (Input m d a h b) (.pair (Neighborhood.Mask m (((d + 1) * h)) d) (Fmt.bank m (((d + 1) * h)) (Parcel d a h b)))
      (fun x => (preview x, rebank x)) (40 * (((Input m d a h b)).width + ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)))) := by
  let U := Neighborhood.Rows m d
  let V := Neighborhood.Rows m (((d + 1) * h))
  let L := Format.vec m (Parcel d a h b)
  have l : Circuit F (Input m d a h b) U (fun x i => (x i).1) (((Input m d a h b)).width + 2 * U.width) :=
    Circuit.project (fun z => (z.1, .inl z.2)) (fun _ _ => rfl)
  have r : Circuit F (Input m d a h b) L (fun x i => (x i).2) (((Input m d a h b)).width + 2 * L.width) :=
    Circuit.project (fun z => (z.1, .inr z.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair V L) (Fmt.bank m (((d + 1) * h)) (Parcel d a h b)) (fun x i => (x.1 i, x.2 i))
      ((V.pair L).width + 2 * ((Fmt.bank m (((d + 1) * h)) (Parcel d a h b))).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, h₁⟩ := (Neighborhood.cheap F m d h hh).mono (d := 220) (by decide)
  obtain ⟨t, ht, h₂⟩ := Neighborhood.cheap_mask F m d h hh
  change U.width + V.width + s ≤ ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)) at h₁
  change U.width + ((Neighborhood.Mask m (((d + 1) * h)) d)).width + t ≤ ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)) at h₂
  have hX : ((Input m d a h b)).width = U.width + L.width := by
    simp only [Input, Fmt.bank, U, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : ((Fmt.bank m (((d + 1) * h)) (Parcel d a h b))).width = V.width + L.width := by
    simp only [Fmt.bank, V, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  refine ⟨by omega, ((l.comp ht).pair (((l.comp hs).pair r).comp zip)).mono ?_⟩
  rw [Format.width_pair]
  omega

private abbrev Source (m d a h b : ℕ) :=
  Format.pair (Neighborhood.Mask m ((d + 1) * h) d) (.vec m (.vec ((d + 1) * h) (Parcel d a h b)))

private def inspect (x : ((Source m d a h b)).obj) (i : B m) : (Checks (((d + 1) * h)) d).obj :=
  (x.1 i, fun j => (x.2 i j).2.1)

private def arrange (x : (Format.pair (.vec m (Adjacency (((d + 1) * h)))) (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).obj) : ((Patches m d a h b)).obj := fun t =>
  let i := Match.rowIndex m a t
  ((x.2 i.1 0).1, x.1 i.1, fun j => (x.2 i.1 j).2.2 i.2)

private def finish (x : ((Source m d a h b)).obj) : ((Patches m d a h b)).obj := arrange (fun i => adjacency (inspect x i), x.2)

private theorem finish_eq (x : ((Input m d a h b)).obj) :
    finish (preview x, Fmt.gather (Parcel d a h b) (rebank x)) = patches x := by
  funext t
  apply Prod.ext
  · change (x (hosts x (Match.rowIndex m a t).1 0)).2.1 = _
    rw [hosts, Neighborhood.origin]
    rfl
  apply Prod.ext
  · funext i k
    apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [finish, arrange, inspect, adjacency, preview, Neighborhood.mask, Neighborhood.maskRows,
        Fmt.gather, rebank, patches, hosts, links, decide_eq_true_eq] <;>
      exact ⟨decide_eq_true, of_decide_eq_true⟩
  · rfl

private theorem post (hh : 0 < h) (hm : ((Neighborhood.Mask m (((d + 1) * h)) d)).width ≤ ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220))) :
    Circuit F (Source m d a h b) (Patches m d a h b) finish (40 * (((Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).width + ((Patches m d a h b)).width + ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)))) := by
  let C := Format.vec m (Checks (((d + 1) * h)) d)
  let D := Format.vec m (Adjacency (((d + 1) * h)))
  have first : Circuit F (Source m d a h b) C inspect (((Source m d a h b)).width + 2 * C.width) :=
    Circuit.project (fun z => z.2.elim (fun p => .inl (z.1, p))
      (fun p => .inr (z.1, p.1, .inr (.inl p.2)))) (by rintro x ⟨i, j|j⟩ <;> rfl)
  have b' : Circuit F (Source m d a h b) (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b))) Prod.snd (((Source m d a h b)).width + 2 * ((Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).width) :=
    Circuit.project Sum.inr fun _ _ => rfl
  have c : Circuit F (.pair D (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))) (Patches m d a h b) arrange ((D.pair (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).width + 2 * ((Patches m d a h b)).width) := by
    let pin (p : ((Patches m d a h b)).pins) : (D.pair (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).pins :=
      let i := Match.rowIndex m a p.1
      p.2.elim (fun z => .inr (i.1, 0, .inl z))
        (Sum.elim (fun z => .inl (i.1, z))
          (fun z => .inr (i.1, z.1, .inr (.inr (i.2, z.2)))))
    exact Circuit.project pin (by rintro x ⟨i, j|(j|j)⟩ <;> rfl)
  have hq : 2 ^ (((d + 1) * h)) ≤ m + 2 ^ (((d + 1) * h)) := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ m + 2 ^ (((d + 1) * h)) := (Nat.pow_le_pow_right (by decide)
    ((Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hh))).trans hq
  obtain ⟨t, ht, he⟩ := (Cheap.map _ (fun _ : B m => cheap_adjacency F hq hd)).mono
    (d := 220) (by decide)
  change C.width + D.width + t ≤ ((2 ^ m * (100 + (m + 2 ^ (((d + 1) * h)))) ^ 220)) at he
  refine (((first.comp ht).pair b').comp c).mono ?_
  rw [Format.width_pair D (Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b))), show ((Source m d a h b)).width = ((Neighborhood.Mask m (((d + 1) * h)) d)).width + ((Format.vec m (Format.vec (((d + 1) * h)) (Parcel d a h b)))).width from Format.width_pair _ _]
  omega

def patchCost (m d a h b v n : ℕ) :=
  1000 * ((Input m d a h b).width + (Patches m d a h b).width +
    (Format.vec m (.vec ((d + 1) * h) (Parcel d a h b))).width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * h))) ^ 220) +
      gatherCost m ((d + 1) * h) v n

theorem compute_patches {u v n : ℕ} {L : Set (Table F)} {I : Type*} (hu : 3 ≤ u)
    (hh : 0 < h) (ht : Access F u L (m + (((d + 1) * h))) v n) (hv : ((Parcel d a h b)).width ≤ v)
    (X : I → ((Input m d a h b)).obj) (hx : ∀ i, Fmt.Reciprocal (Parcel d a h b) (X i)) :
    Assembly.Computes F u L (Input m d a h b) (Patches m d a h b) X (fun i => patches (X i)) (fun _ => 1) (patchCost m d a h b v n) := by
  obtain ⟨hm, hp⟩ := prepare (F := F) (m := m) (d := d) (a := a) (b := b) hh
  have h₁ := Computes.of_map (L := L) (x := X) (y := fun i => (preview (X i), rebank (X i))) (Map.circuit hu hp) (fun _ => rfl)
  have hg := gather_neighbors (L := L) (Parcel d a h b) hu ht hv (fun i => rebank (X i))
    (fun i => Neighborhood.reciprocal (hx i) h (fun j => (X i j).2))
  have hi := Computes.of_map (L := L) (y := fun i => preview (X i)) (x := fun i => preview (X i))
    (Map.circuit hu (Circuit.id F (Neighborhood.Mask m (((d + 1) * h)) d))) (fun _ => rfl)
  have h₂ := h₁.comp (hi.par hg)
  have k := h₂.comp (Computes.of_map (Map.circuit hu (post hh hm)) (fun i => finish_eq (X i)))
  simp only [one_mul] at k
  refine k.mono ?_
  unfold patchCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing
variable {m d a h b : ℕ}

def labels (Δ D : ℕ) (f : B b → ℝ) (x : (Input m d a h b).obj) :=
  decideAll Δ D f (patches x)

theorem labels_net {F : Type} [Field F] {I : Type*} {Δ D v n u : ℕ}
    {L : Set (Table F)} {f : B b → ℝ} (hu : 3 ≤ u) (hh : 0 < h)
    (ht : Access F u L (m + (d + 1) * h) v n) (hv : (Parcel d a h b).width ≤ v)
    (X : I → (Input m d a h b).obj) (hx : ∀ i, Fmt.Reciprocal (Parcel d a h b) (X i))
    (hb : arity ((d + 1) * h) h b ≤ u) (hL : (keys F ((d + 1) * h) h b Δ D f : Set _) ⊆ L) :
    Assembly.Computes F u L (Input m d a h b) (.vec (m + a) (Labels h)) X
      (fun i => labels Δ D f (X i)) (fun _ => 1)
      (patchCost m d a h b v n + cost (m + a) ((d + 1) * h) h b) := by
  have H := (compute_patches (L := L) hu hh ht hv X hx).comp
    (Computes.of_map (compute F (m + a) hu hb hL) (fun _ => rfl))
  simpa only [one_mul, labels] using H

theorem Presents.grouping {V : Type} [Fintype V] {E C : V → Finset V} {Δ D k : ℕ}
    {x : (Input m d a h b).obj} {host : V ↪ B m}
    {l : V × Cell a → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ}
    (H : Presents x host E C (relative k B' l) f)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping (inGroup a E) (inGroup a C) Δ D k B' l, ∀ v i,
      labels Δ D f x (embed host a v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have sym (N : V → Finset V) (hs : ∀ v u, u ∈ N v → v ∈ N u)
      (v u : V × Cell a) (hu : u ∈ inGroup a N v) : v ∈ inGroup a N u := by
    simp only [mem_inGroup] at hu ⊢
    exact ⟨hs _ _ hu.1, hu.2.symm⟩
  apply (H.represents hΔ hD).grouping hΔ hD hk hkh hB (sym E eSym) (sym C cSym) _ _ _ hl
  · intro v u hu
    simp only [mem_inGroup] at hu ⊢
    exact ⟨sub _ hu.1, hu.2⟩
  · intro v
    simpa [inGroup] using eDeg v.1
  · intro v
    simpa [inGroup] using cDeg v.1

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

structure Template (F : Type) where
  scheme : Scheme F
  count : ℕ
  load : B count → ℝ
  park : B count → ℝ
  past : B count → ℕ
  order : B scheme.ℓ ≃ B scheme.ℓ
  full : Bool := true

namespace Template
variable {F T : Type} (D : Template F)

abbrev header := Format.pair (.pair .bit .bit)
  (.pair (Group.Flags D.scheme.d) (.vec D.scheme.h (.addr D.count)))

abbrev format := D.scheme.format.pair (.vec D.scheme.m D.header)

theorem width : D.format.width = 2 ^ D.scheme.m *
    (2 ^ D.scheme.d * (D.scheme.m + 2) + 2 + 2 ^ D.scheme.h * (D.scheme.ℓ + D.count)) := by
  simp only [format, header, Scheme.format, Fmt.rows, Group.Flags, Format.width_pair, Format.width_vec,
    Format.width_addr]
  rw [Format.width_bit]
  ring

variable (r : D.format.obj)

abbrev nav (i : B D.scheme.m) := (r.1 i).1
abbrev live (i : B D.scheme.m) := (r.2 i).1.1
abbrev frozen (i : B D.scheme.m) := (r.2 i).1.2
abbrev flags (i : B D.scheme.m) := (r.2 i).2.1
abbrev counter (i : B D.scheme.m) := (r.2 i).2.2

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  (G : HostNet F L D.scheme.h u)

abbrev adj := if D.full then G.N else G.C

structure Encodes where
  post : D.scheme.Posting r.1 G
  block : ∀ i, post.block i = cellIndex _ i
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range post.host
  frozen : ∀ v, D.frozen r (post.host v) = true ↔ G.frozen v
  closed : ∀ v j, D.nav r (post.host v) j ∈ Set.range post.host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ D.adj G v ↔ ∃ j, D.nav r (post.host v) j = post.host w ∧
    (D.flags r (post.host v) j).1 = true
  core : ∀ v w, w ∈ G.C v ↔ ∃ j, D.nav r (post.host v) j = post.host w ∧
    (D.flags r (post.host v) j).2 = true
  load : ∀ v i, D.load (D.counter r (post.host v) (post.block i)) = G.load v i
  park : ∀ v i, D.park (D.counter r (post.host v) (post.block i)) = push G.park L.charge (v, i)
  past : ∀ v i, D.past (D.counter r (post.host v) (post.block i)) = G.past (v, i)

def tagLength (i : B D.scheme.m) (t : B D.scheme.h) :=
  History.Dense.used (D.order ((r.1 i).2 t)).val

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds

variable {F : Type} [Field F] {x y : Wire} (D : Template F)
  (r : D.format.obj) (P : Rounds.Board F x y D.scheme.h)

structure Presents where
  pres : D.scheme.Presentation r.1 P.diagram
  host : P.V ↪ B D.scheme.m
  vertex : ∀ v, pres.vertex v = (host (P.place v).1, cellIndex _ (P.place v).2, 0)
  directed : pres.Directed
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range host
  closed : ∀ v j, D.nav r (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ P.adj v ↔ ∃ j, D.nav r (host v) j = host w ∧
    (D.flags r (host v) j).1 = true
  core : ∀ v w, w ∈ P.adj v ↔ ∃ j, D.nav r (host v) j = host w ∧
    (D.flags r (host v) j).2 = true
  load : ∀ v i, D.load (D.counter r (host v) (cellIndex _ i)) = push P.place P.charge (v, i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}

structure Shows (D : Template F) (r : D.format.obj) (Q : LocalTerm F x y D.scheme.h u) where
  pres : D.scheme.Presentation r.1 Q.diagram
  host : Q.V ↪ B D.scheme.m
  vertex : ∀ v, pres.vertex v = (host (Q.frame.place v).1, cellIndex _ (Q.frame.place v).2, 0)
  directed : pres.Directed
  uniform : pres.Uniform u
  index : Q.V → Q.V → B D.scheme.d
  neighbor : ∀ v w i j, D.scheme.peer r.1 (pres.vertex v, i) = some (pres.vertex w, j) →
    (D.scheme.pattern r.1 (pres.vertex v)).peer 0 i =
      some (index (Q.frame.place v).1 (Q.frame.place w).1, 0, j)
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range host
  frozen : ∀ v, D.frozen r (host v) = true ↔ Q.frame.frozen v
  closed : ∀ v j, D.nav r (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ Q.frame.N v ↔ ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).1 = true
  core : ∀ v w, w ∈ Q.frame.C v ↔ ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).2 = true
  charge : ∀ v, Q.charge v = Q.diagram.arity v + (u : ℝ)
  amount : ∀ i j, D.load (D.counter r i j) =
    ∑ v, if (pres.vertex v).1 = i ∧ (pres.vertex v).2.1 = j then Q.charge v else 0

variable (D : Template F)

abbrev cutCounter := Format.pair .bit (.addr D.count)

abbrev cut (u : ℕ) (scale : ℝ) : Template F where
  scheme := D.scheme.cut
  count := D.cutCounter.width
  load j :=
    let x := D.cutCounter.serial.symm j
    if x.1 then scale * D.load x.2 else max 0 (D.load x.2 - u)
  park j :=
    let x := D.cutCounter.serial.symm j
    if x.1 then D.load x.2 else 0
  past _ := 0
  order := Equiv.refl _
  full := true

def mobile (r : D.format.obj) (i : B D.scheme.m) := !(D.frozen r i)

def remove (u : ℕ) (scale : ℝ) (r : D.format.obj) : (D.cut u scale).format.obj :=
  (D.scheme.remove r.1 (D.mobile r), fun i =>
    ((r.2 i).1, (D.flags r i, fun j => D.cutCounter.serial (D.frozen r i, D.counter r i j))))

namespace Shows
variable {D} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (s : D.Shows r Q)

theorem kept (v : Q.diagram.V) : D.mobile r (s.pres.vertex v).1 = true ↔ ¬ Q.freeze.frozen v := by
  rw [s.vertex]
  have h := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
  simp only [mobile, Bool.not_eq_true', ← h, Bool.eq_false_iff]

abbrev presentation := s.pres.freeze Q.freeze (D.mobile r) s.kept
abbrev oriented := s.pres.freeze_directed Q.freeze (D.mobile r) s.kept s.directed
abbrev sizes := s.pres.freeze_uniform Q.freeze (D.mobile r) s.kept (fun e => s.uniform e.val)
abbrev packets := s.presentation.packets s.oriented s.sizes

abbrev posting (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) :
    D.scheme.cut.Posting (D.scheme.remove r.1 (D.mobile r)) (Q.frame.hostOf hu L hL s.packets) :=
  s.pres.freezePosting Q.freeze (D.mobile r) s.kept s.directed (fun e => s.uniform e.val)
    Q.frame hu L hL s.host (cellIndex _).toEmbedding s.index s.vertex s.neighbor

end Shows
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h)

def position (u : B a) (v : B ((D.scheme.h - a))) : B D.scheme.h :=
  cellIndex _ ((splitCell a ha).symm ((cellIndex a).symm u, (cellIndex _).symm v))

abbrev groupInput := Group.Input (D.scheme.m) (D.scheme.d) a ((D.scheme.h - a)) D.count

def groups (r : D.format.obj) : (D.groupInput a).obj :=
  fun i => (D.nav r i, D.live r i, D.flags r i, fun x y => D.counter r i (D.position a ha x y))

def relative (k : ℕ) (b : ℝ) (v : B D.count) := D.load v / ((2 : ℝ) ^ k * b)

variable [Field F]

theorem groups_circuit : Circuit F D.format (D.groupInput a) (D.groups a ha)
    (D.format.width + 2 * (D.groupInput a).width) := by
  let f : (D.groupInput a).pins → D.format.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (.inl j)) => .inr (i, .inl (.inl j))
    | (i, .inr (.inr (.inl j))) => .inr (i, .inr (.inl j))
    | (i, .inr (.inr (.inr (x, y, j)))) => .inr (i, .inr (.inr (D.position a ha x y, j)))
  exact Circuit.project f (by rintro _ ⟨_, _ | (_ | (_ | ⟨_, _, _⟩))⟩ <;> rfl)

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (k : ℕ) (b : ℝ)

theorem presents :
    Group.Presents (D.groups a ha r) p.post.host (D.adj G) G.C
      (Packing.relative k b (G.regroup a ha).load) (D.relative k b) := by
  refine ⟨p.live, p.closed, p.edge, p.core, ?_⟩
  intro v i j
  let q := (splitCell a ha).symm (i, j)
  have he : splitAddr G.V a ha (v, q) = ((v, i), j) := by
    unfold splitAddr
    simp [q]
  have hl := G.regroup_load a ha (v, q)
  rw [he] at hl
  have ht := p.load v q
  rw [p.block] at ht
  have hh : D.position a ha (cellIndex a i) (cellIndex ((D.scheme.h - a)) j) = cellIndex _ q := by
    simp [position, q]
  change D.load (D.counter r (p.post.host v) (D.position a ha _ _)) / _ = _
  rw [hh, ht]
  exact congrArg (fun a => a / ((2 : ℝ) ^ k * b)) hl.symm

variable (Δ C : ℕ)
def intervals (r : D.format.obj) := Group.labels Δ C (D.relative k b) (D.groups a ha r)

theorem grouping (hΔ : 0 < Δ) (hC : 0 < C) (hk : 1 ≤ k) (hn : k ≤ ((D.scheme.h - a))) (hb : 0 < b)
    (hG : G.Bounded Δ C b) (delayed : D.full = false → ((D.scheme.h - a)) ≤ 32 * Nat.clog 2 (2 * C)) :
    ∃ g : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k b (G.regroup a ha).load,
      ∀ v i, D.intervals a ha k b Δ C r (Group.embed p.post.host a v) (cellIndex ((D.scheme.h - a)) i) =
        intervalCode ((D.scheme.h - a)) (g.here v i).2 := by
  have hg := G.regroup_bounded a ha hG
  have hs : ∀ v w, w ∈ D.adj G v → v ∈ D.adj G w := by
    unfold adj
    split
    · exact G.ns
    · exact G.cs
  have hc : ∀ v, G.C v ⊆ D.adj G v := by
    unfold adj
    split
    · exact G.sub
    · exact fun _ => Finset.Subset.rfl
  have hsize : ∀ v, (D.adj G v).card ≤ C := by
    unfold adj
    split
    · exact hG.2.1
    · exact fun v => (Finset.card_le_card (G.sub v)).trans (hG.2.1 v)
  obtain ⟨q, hq⟩ := (D.presents a ha p k b).grouping hΔ hC hk hn hb hs G.cs hc hsize hG.1
    (fun v i => ⟨(G.regroup a ha).load_nonneg _ _, hg.2.2 _ _⟩)
  refine ⟨{ q with edge := ?_ }, hq⟩
  intro v w hw i
  by_cases e : w ∈ inGroup a (D.adj G) v
  · exact q.edge v w e i
  have hf : D.full = false := Bool.eq_false_iff.mpr (by
    intro h
    exact e (by simpa only [adj, ite_eq_left h] using hw))
  have e' : w ∉ inGroup a G.C v := by simpa [adj, hf] using e
  rw [ite_eq_right e']
  have h := (q.part w _ (q.mem w i)).1
  have hd := delayed hf
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

abbrev bound := if D.full then C else Δ
abbrev size := (D.scheme.m) + (((D.scheme.h - a)) + 1)
abbrev degree := Child.nextWidth ((D.scheme.h - a)) (D.bound Δ C) (D.scheme.d)
abbrev Graph := Neighborhood.Rows (D.size a) (D.degree a Δ C)
abbrev Status := Format.vec (D.size a) .bit

def childNav (r : D.format.obj) : (D.Graph a Δ C).obj :=
  Child.neighbors ((D.scheme.h - a)) (D.bound Δ C) (Child.fromGroup (D.groups a ha r) false)

def childCore (r : D.format.obj) :=
  Child.neighbors ((D.scheme.h - a)) Δ (Child.fromGroup (D.groups a ha r) true)

def childLive (r : D.format.obj) (j : B (D.size a)) :=
  let t := Match.rowIndex (D.scheme.m) (((D.scheme.h - a)) + 1) j
  D.live r t.1 && decide (t.2 ∈ Set.range (intervalCode ((D.scheme.h - a))))

def childFrozen (r : D.format.obj) (j : B (D.size a)) :=
  D.frozen r (Match.rowIndex (D.scheme.m) (((D.scheme.h - a)) + 1) j).1

theorem childSelf (r : D.format.obj) (j : B (D.size a)) : D.childNav a ha Δ C r j 0 = j :=
  Neighborhood.origin

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G)

theorem child_live (j : B (D.size a)) :
    D.childLive a r j = true ↔ j ∈ Set.range (Child.host p.post.host ((D.scheme.h - a))) := by
  simp only [childLive, Bool.and_eq_true, decide_eq_true_eq, p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨t, ht⟩⟩
    refine ⟨(v, t), (Match.rowIndex (D.scheme.m) (((D.scheme.h - a)) + 1)).injective ?_⟩
    rw [Child.host_parts]
    exact Prod.ext hv ht
  · rintro ⟨v, rfl⟩
    rw [Child.host_parts]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem child_presents :
    Child.Presents (D.adj G) p.post.host (Child.fromGroup (D.groups a ha r) false) :=
  Child.presents (D.presents a ha p 0 1) false

theorem core_presents :
    Child.Presents G.C p.post.host (Child.fromGroup (D.groups a ha r) true) :=
  Child.presents (D.presents a ha p 0 1) true

omit [Field F] in
theorem bound_pos (hd : 0 < Δ) (hc : Δ ≤ C) : 0 < D.bound Δ C := by
  unfold bound
  split <;> omega

include p in
theorem child_reciprocal (hd : 0 < Δ) (hc : Δ ≤ C) (A : Format) (f : B (D.size a) → A.obj) :
    Fmt.Reciprocal A (fun i => (D.childNav a ha Δ C r i, f i)) := by
  refine (D.child_presents a ha p).reciprocal (D.bound_pos Δ C hd hc) ?_ A f
  unfold adj
  split
  · exact G.ns
  · exact G.cs

theorem child_hop (hd : 0 < Δ) (hc : Δ ≤ C) (v w : Site G.V ((D.scheme.h - a)))
    (hw : w ∈ (G.project a ha Δ C hc).C v) :
    let nav := D.childNav a ha Δ C r
    let H := Child.host p.post.host ((D.scheme.h - a))
    nav (H v) (Child.index nav (H v) (H w)) = H w := by
  apply (D.child_presents a ha p).nav (D.bound_pos Δ C hd hc)
  by_cases h : D.full = true
  · rw [adj, bound, ite_eq_left h, ite_eq_left h]
    exact (G.project a ha Δ C hc).sub v hw
  · rw [adj, bound, ite_eq_right h, ite_eq_right h]
    exact hw

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h)
  (Δ C : ℕ)

def navCost (degree : ℕ) :=
  D.format.width + 3 * (D.groupInput a).width + 68 * (Child.Input (D.scheme.m) (D.scheme.d)).width +
    2 ^ (D.size a) * (100 + ((D.size a) + 2 ^ degree)) ^ 201

theorem nav_net (core : Bool) (deg : ℕ) :
    Circuit F D.format (Neighborhood.Rows (D.size a) (Child.nextWidth ((D.scheme.h - a)) deg (D.scheme.d)))
      (fun r => Child.neighbors ((D.scheme.h - a)) deg (Child.fromGroup (D.groups a ha r) core))
      (D.navCost a (Child.nextWidth ((D.scheme.h - a)) deg (D.scheme.d))) := by
  let prep := (D.groups_circuit a ha).comp (Child.fromGroup_circuit F core)
  obtain ⟨k, hk, h⟩ := Child.cheap F (D.scheme.m) (D.scheme.d) ((D.scheme.h - a)) deg
  refine (prep.comp hk).mono ?_
  change _ + _ + k ≤ 2 ^ (D.size a) * (100 + ((D.size a) + 2 ^ Child.nextWidth ((D.scheme.h - a)) deg (D.scheme.d))) ^ 201 at h
  unfold navCost
  change D.format.width + 2 * (D.groupInput a).width +
    ((D.groupInput a).width + 68 * (Child.Input (D.scheme.m) (D.scheme.d)).width) + k ≤ _
  omega

def statusCost := D.format.width + 34 * (D.Status a).width

theorem status_net :
    Circuit F D.format (D.Status a) (D.childLive a) (D.statusCost a) := by
  have h : Install.Depends ((D.Status a).code ∘ D.childLive a ∘ D.format.code.symm) 1 := by
    rintro ⟨i, ⟨⟩⟩
    let p := (Match.rowIndex (D.scheme.m) (((D.scheme.h - a)) + 1) i).1
    let pin : D.format.pins := .inr (p, .inl (.inl ()))
    refine ⟨{pin}, by simp, fun x y he => ?_⟩
    change (x pin && _) = (y pin && _)
    rw [he pin (by simp)]
  exact h.bnet F

def childCost := 4 * (5 * D.format.width + D.statusCost a + D.navCost a (D.degree a Δ C))

theorem child_map {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L D.format ((D.Status a).pair (D.Graph a Δ C))
      (fun r => (D.childLive a r, D.childNav a ha Δ C r)) (D.childCost a Δ C) :=
  Map.circuit hu ((D.status_net a).pair (D.nav_net a ha false (D.bound Δ C)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Finset Coloring Packing
open scoped Classical

def Pattern.uses {F : Type} {d k e : ℕ} (P : Assembly.Pattern F d k e) (j : B d) :
    Finset (B e) := univ.filter fun s => (P.outgoing s).1 = true ∧ (P.outgoing s).2.1 = j

namespace Template.Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u)

def contactCol (c : CoreContact G.C) : B D.scheme.d :=
  let j := p.post.index c.val.1 c.val.2
  if D.nav r (p.post.host c.val.1) j = p.post.host c.val.2 then j
  else ((p.core _ _).mp c.property).choose

theorem nav_contact (c : CoreContact G.C) :
    D.nav r (p.post.host c.val.1) (p.contactCol c) = p.post.host c.val.2 := by
  unfold contactCol
  dsimp only
  split_ifs with he
  · exact he
  · exact ((p.core _ _).mp c.property).choose_spec.1

def contactLoc (c : CoreContact G.C) := (p.post.host c.val.1, p.contactCol c)

theorem contact_inj : Function.Injective p.contactLoc := by
  intro c z he
  obtain ⟨hs, ht⟩ := Prod.mk.inj he
  have hp := p.nav_contact c
  rw [hs, ht, p.nav_contact] at hp
  exact Subtype.ext (Prod.ext (p.post.host.injective hs) (p.post.host.injective hp.symm))

include hu in
theorem col_unit (i : G.E) : p.contactCol ((coreDemands G.ix G.edge).contact i) =
    p.post.index (G.src i) (G.dst i) := ite_eq_left (p.post.target hu i)

def usedCol (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) :=
  (D.scheme.decode ((r.1 (p.post.host v)).2 (cellIndex _ b))).uses j

include hu in
theorem used_iff (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) (s : B D.scheme.e) :
    s ∈ p.usedCol v b j ↔ ∃ i, G.src i = v ∧ G.ix i = b ∧ p.post.stub i false = s ∧
      p.contactCol ((coreDemands G.ix G.edge).contact i) = j := by
  unfold usedCol Pattern.uses
  rw [mem_filter, ← p.block]
  simp only [mem_univ, true_and]
  change (p.post.localStub v b s).1 = true ∧ (p.post.localStub v b s).2.1 = j ↔ _
  rw [p.post.active hu]
  constructor
  · rintro ⟨⟨i, rfl, rfl, rfl⟩, hh⟩
    rw [p.post.local_slot] at hh
    exact ⟨i, rfl, rfl, rfl, (p.col_unit hu i).trans hh⟩
  · rintro ⟨i, rfl, rfl, rfl, hc⟩
    exact ⟨⟨i, rfl, rfl, rfl⟩, (congrArg Prod.fst (p.post.local_slot i)).trans
      ((p.col_unit hu i).symm.trans hc)⟩

include hu in
theorem unused (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d)
    (idle : (p.post.host v, j) ∉ Set.range p.contactLoc) : p.usedCol v b j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨i, hv, _, _, hj⟩ := (p.used_iff hu _ _ _ _).mp hs
  exact idle ⟨(coreDemands G.ix G.edge).contact i, Prod.ext (congrArg p.post.host hv) hj⟩

include hu in
theorem contact_load (c : CoreContact G.C) (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b = (p.usedCol c.val.1 b (p.contactCol c)).card * w := by
  let J := coreDemands G.ix G.edge
  let A := univ.filter fun i => J.edge i = (c, b)
  have hi (i : G.E) (he : i ∈ A) : G.src i = c.val.1 ∧ G.ix i = b := by
    obtain ⟨hc, hb⟩ := Prod.mk.inj (mem_filter.mp he).2
    exact ⟨congrArg (fun t => t.val.1) hc, hb⟩
  have hs : A.card = (p.usedCol c.val.1 b (p.contactCol c)).card := by
    apply card_bij (fun i _ => p.post.stub i false)
    · intro i he
      apply (p.used_iff hu _ _ _ _).mpr
      exact ⟨i, (hi i he).1, (hi i he).2, rfl, congrArg p.contactCol (Prod.mk.inj (mem_filter.mp he).2).1⟩
    · intro i h₁ j h₂ he
      apply p.post.distinct hu
      simp only [Scheme.Posting.span, Scheme.spanAt, Scheme.side, Bool.cond_false,
        (hi i h₁).1, (hi i h₁).2, (hi j h₂).1, (hi j h₂).2, he]
    · intro s hs
      obtain ⟨i, hv, hb, he, hc⟩ := (p.used_iff hu _ _ _ _).mp hs
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ hb⟩, he⟩
      exact p.contact_inj (Prod.ext (congrArg p.post.host hv) hc)
  unfold Demands.amounts push
  rw [← hs, ← nsmul_eq_mul, ← sum_const]
  unfold A J
  rw [sum_filter]
  exact sum_congr rfl (fun i _ => by split_ifs <;> rfl)

end Template.Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Finset
open scoped Classical

variable {F : Type} (D : Template F)

abbrev widthCols := D.scheme.d + 1
abbrev profileBits := D.scheme.ℓ + D.count
abbrev profileShape (k : ℕ) := Mixing.Records D.scheme.m D.widthCols D.scheme.h k D.profileBits

def heads {k : ℕ} (on : Bool) (a : B k) (near : B D.scheme.d → B k)
    (i : B D.widthCols) : (Mixing.Header k).obj :=
  ((halves D.scheme.d).symm i).elim (fun j => (on && decide (j = 0), false, a))
    (fun j => (on, true, max a (near j)))

def profile {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) : (D.profileShape k).obj :=
  fun v => (D.heads (D.live r v) (base v) (base ∘ D.nav r v),
    fun i => (Match.rowIndex D.scheme.ℓ D.count).symm ((r.1 v).2 i, D.counter r v i))

def getLoad (u Z d : ℕ) (x : B D.profileBits) (i : B D.widthCols) : B d :=
  let p := Match.rowIndex D.scheme.ℓ D.count x
  Fin.ofNat _ <| ((halves D.scheme.d).symm i).elim
    (fun _ => ⌊D.load p.2 * Z⌋₊)
    (fun j => ((D.scheme.decode p.1).uses j).card * u * Z)

def col (v : B D.scheme.m) (j : B D.scheme.d ⊕ B D.scheme.d) :=
  (Match.rowIndex D.scheme.m D.widthCols).symm (v, halves D.scheme.d j)

theorem header_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) v j :
    Mixing.header (D.profile r base) (D.col v j) =
      j.elim (fun i => (D.live r v && decide (i = 0), false, base v))
        (fun i => (D.live r v, true, max (base v) (base (D.nav r v i)))) := by
  simp [Mixing.header, profile, col, heads]

theorem digit_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) u Z d v j b :
    (Mixing.digit (D.getLoad u Z d) (D.profile r base) (D.col v j) b).val =
      (j.elim (fun _ => ⌊D.load (D.counter r v b) * Z⌋₊)
        (fun i => ((D.scheme.decode ((r.1 v).2 b)).uses i).card * u * Z)) % 2 ^ d := by
  simp [Mixing.digit, profile, col, getLoad]

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

def rowId : G.V ⊕ CoreContact G.C ↪ B (D.scheme.m + D.widthCols) where
  toFun := Sum.elim (fun v => D.col (p.post.host v) (.inl 0))
    (fun c => D.col (p.contactLoc c).1 (.inr (p.contactLoc c).2))
  inj' := by
    rintro (v|c) (w|e) he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, col, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
        Prod.mk.injEq, (halves D.scheme.d).injective.eq_iff, reduceCtorEq, and_false] at he
    · exact congrArg Sum.inl (p.post.host.injective he.1)
    · exact congrArg Sum.inr (p.contact_inj (Prod.ext he.1 (Sum.inr.inj he.2)))

def depth (b : B D.scheme.m → B k) (v : G.V) := (b (p.post.host v)).val

theorem header_node (b : B D.scheme.m → B k) (v : G.V) :
    Mixing.header (D.profile r b) (p.rowId (.inl v)) = (true, false, b (p.post.host v)) := by
  change Mixing.header _ (D.col (p.post.host v) (.inl 0)) = _
  simp [D.header_col, (p.live _).mpr ⟨v, rfl⟩]

theorem header_link (b : B D.scheme.m → B k) (c : CoreContact G.C) :
    Mixing.header (D.profile r b) (p.rowId (.inr c)) =
      (true, true, max (b (p.post.host c.val.1)) (b (p.post.host c.val.2))) := by
  change Mixing.header _ (D.col (p.post.host c.val.1) (.inr (p.contactCol c))) = _
  simp [D.header_col, (p.live _).mpr ⟨c.val.1, rfl⟩, p.nav_contact]

theorem idle_col (hu : 0 < u) (b : B D.scheme.m → B k) (Z d : ℕ) (i : B (D.scheme.m + D.widthCols))
    (hi : i ∉ Set.range p.rowId) :
    (Mixing.header (D.profile r b) i).1 = false ∨
      ∀ z, (Mixing.digit (D.getLoad u Z d) (D.profile r b) i (cellIndex _ z)).val = 0 := by
  obtain ⟨⟨v, j⟩, rfl⟩ := (Match.rowIndex _ _).symm.surjective i
  obtain ⟨q, rfl⟩ := (halves _).surjective j
  change D.col v q ∉ Set.range p.rowId at hi
  change (Mixing.header _ (D.col v q)).1 = false ∨ _
  rw [D.header_col]
  by_cases hl : D.live r v = true
  swap
  · left
    cases q <;> simp [Bool.eq_false_iff.mpr hl]
  obtain ⟨w, rfl⟩ := (p.live _).mp hl
  cases q with
  | inl j =>
    have hn : j ≠ 0 := by rintro rfl; exact hi ⟨.inl w, rfl⟩
    left; simp [hn]
  | inr j =>
    right
    intro z
    have hn : (p.post.host w, j) ∉ Set.range p.contactLoc := by
      rintro ⟨c, hc⟩
      exact hi ⟨.inr c, congrArg (fun t : B D.scheme.m × B D.scheme.d => D.col t.1 (.inr t.2)) hc⟩
    change (Mixing.digit _ _ (D.col _ (.inr j)) _).val = _
    rw [D.digit_col]
    change ((p.usedCol w z j).card * u * Z) % 2 ^ d = 0
    simp [p.unused hu _ _ _ hn]

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (b : B D.scheme.m → B k)

omit [Field F] in
include hu in
theorem amounts_le (c : CoreContact G.C) (z : Cell D.scheme.h) :
    (coreDemands G.ix G.edge).amounts u c z ≤ G.load c.val.1 z := by
  refine ((coreDemands G.ix G.edge).amount_le u (by positivity) c false z).trans ?_
  unfold Demands.incident
  rw [← degree_push]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)

theorem digit_self (v : G.V) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load v z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inl v)) (cellIndex _ z)).val =
      G.load v z * Z := by
  obtain ⟨n, hn⟩ := bound
  change ((Mixing.digit _ _ (D.col _ (.inl 0)) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inl, ← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]

include hu in
theorem digit_link (c : CoreContact G.C) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load c.val.1 z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inr c)) (cellIndex _ z)).val =
      (coreDemands G.ix G.edge).amounts u c z * Z := by
  obtain ⟨n, hn⟩ := bound
  let j := (p.usedCol c.val.1 z (p.contactCol c)).card
  have hc : (coreDemands G.ix G.edge).amounts u c z = j * (u : ℝ) := p.contact_load hu c z u
  have hj : j * u * Z < 2 ^ d := by
    have h' := mul_le_mul_of_nonneg_right (amounts_le hu c z) (Nat.cast_nonneg (α := ℝ) Z)
    rw [hc, hn] at h'
    have : j * u * Z ≤ n.val := by exact_mod_cast h'
    exact this.trans_lt n.isLt
  change ((Mixing.digit _ _ (D.col _ (.inr (p.contactCol c))) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inr, hc]
  change ((j * u * Z % 2 ^ d : ℕ) : ℝ) = _
  simp only [Nat.mod_eq_of_lt hj, Nat.cast_mul]

include hu in
theorem profiled (hk : D.scheme.h < 2 ^ k) (depths : ∀ v, p.depth b v ≤ D.scheme.h)
    (g : ℕ) (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ D.scheme.h < 2 ^ d) (hZ : 0 < Z)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val) (W : ℝ) (hW : 0 < W) :
    let E := coreDemands G.ix G.edge
    Mixing.Encodes (p.depth b) (contactDepth (p.depth b) E.ends) (fun v z => G.load v z / W)
      (E.amounts (u / W)) g hk (Mixing.rows g (D.getLoad u Z d) (D.profile r b)) p.rowId (1 / (Z * W)) := by
  intro E
  have hq c : contactDepth (p.depth b) E.ends c ≤ D.scheme.h := max_le (depths _) (depths _)
  apply Mixing.encodes _ _ _ _ _ _ _ _ _ _ depths hq hg hw
  · intro v
    exact p.header_node b v
  · intro c
    exact p.header_link b c
  · exact p.idle_col hu b Z d
  · intro i z
    have ht : (Z : ℝ) ≠ 0 := by positivity
    cases i with
    | inl v =>
      rw [p.digit_self b v z (bound v z)]
      change G.load v z / W = _
      field_simp
    | inr c =>
      rw [p.digit_link hu b c z (bound c.val.1 z)]
      change E.amounts (u / W) c z = _
      unfold Demands.amounts
      rw [push_div]
      dsimp only [E]
      field_simp

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {m d k : ℕ}

def update (Δ D : ℕ) (marks : (Group.Flags d).obj) (start : ℕ) (neighbor : B d → ℕ) :=
  max start (univ.sup fun j => if (marks j).2 then neighbor j - 32 * Nat.clog 2 (2 * Δ)
    else if (marks j).1 then neighbor j - 32 * Nat.clog 2 (2 * D) else 0)

def wave (Δ D : ℕ) (nav : B m → B d → B m) (flags : B m → (Group.Flags d).obj)
    (start : B m → B k) : ℕ → B m → B k
  | 0 => start
  | n + 1 => fun v => Fin.ofNat _ (update Δ D (flags v) (start v).val
      (fun j => (wave Δ D nav flags start n (nav v j)).val))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)
  {a Δ D : ℕ}

private theorem update_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (v : G.V) (l : ℕ) (lo : a ≤ l) (f : B A.scheme.m → ℕ) (high : ∀ w, f (p.post.host w) ≤ A.scheme.h) :
    Mixing.update Δ D (A.flags r (p.post.host v)) l (f ∘ A.nav r (p.post.host v)) =
      max l ((G.N v).sup fun z => f (p.post.host z) - 8 * resetDelay G.C Δ D v z) := by
  let M := A.flags r (p.post.host v)
  let N := A.nav r (p.post.host v)
  let cost j := if (M j).2 then f (N j) - 32 * Nat.clog 2 (2 * Δ)
    else if (M j).1 then f (N j) - 32 * Nat.clog 2 (2 * D) else 0
  let due z := f (p.post.host z) - 8 * resetDelay G.C Δ D v z
  change max l (univ.sup cost) = max l ((G.N v).sup due)
  have edge i z (hz : N i = p.post.host z) (hi : (M i).1 = true) : z ∈ G.N v := by
    have he := (p.edge v z).mpr ⟨i, hz, hi⟩
    unfold Template.adj at he
    split_ifs at he
    · exact he
    · exact G.sub _ he
  have core i z (hz : N i = p.post.host z) (hi : (M i).2 = true) : z ∈ G.C v :=
    (p.core v z).mpr ⟨i, hz, hi⟩
  have low := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
  apply le_antisymm
  · refine max_le_max_left l (Finset.sup_le fun i _ => ?_)
    obtain ⟨z, hz⟩ := p.closed v i
    have eq : N i = p.post.host z := hz.symm
    unfold cost
    rw [eq]
    split_ifs with hc he
    · have hh := core i z eq hc
      apply le_trans _ (le_sup (f := due) (G.sub _ hh))
      simp only [due, resetDelay, ite_eq_left hh]
      omega
    · apply le_trans _ (le_sup (f := due) (edge i z eq he))
      unfold due resetDelay
      split_ifs <;> omega
    · exact Nat.zero_le _
  refine max_le (le_max_left _ _) (Finset.sup_le fun z hz => ?_)
  by_cases hc : z ∈ G.C v
  · obtain ⟨i, hi, hm⟩ := (p.core v z).mp hc
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).2 = true at hm
    simp only [due, resetDelay, ite_eq_left hc, cost, hm, ite_true, hi]
    omega
  by_cases full : A.full = true
  · obtain ⟨i, hi, hm⟩ := (p.edge v z).mp (by simpa [Template.adj, full] using hz)
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).1 = true at hm
    simp only [due, resetDelay, ite_eq_right hc, cost, hm, ite_true, hi]
    split_ifs <;> omega
  · apply le_max_of_le_left
    have ht := late (Bool.eq_false_iff.mpr full)
    have := high z
    simp only [due, resetDelay, ite_eq_right hc]
    omega

theorem wave_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (l : G.V → ℕ) (s : B A.scheme.m → B k)
    (bounds : ∀ v, a ≤ l v ∧ l v ≤ A.scheme.h) (init : ∀ v, (s (p.post.host v)).val = l v)
    (n : ℕ) (v : G.V) :
    (Mixing.wave Δ D (A.nav r) (A.flags r) s n (p.post.host v)).val =
      iterateDepth G.N (resetDelay G.C Δ D) l n v := by
  let iter := iterateDepth G.N (resetDelay G.C Δ D) l
  have bound n v : iter n v ≤ A.scheme.h :=
    depth_bounded _ _ _ (fun _ => A.scheme.h) (fun v => (bounds v).2)
      (fun _ _ _ => Nat.le_add_right _ _) n v
  induction n generalizing v with
  | zero => exact init v
  | succ n ih =>
    let f j := (Mixing.wave Δ D (A.nav r) (A.flags r) s n j).val
    have hm := p.update_eq hle late v (l v) (bounds v).1 f (fun w => (ih w).trans_le (bound n w))
    change Mixing.update Δ D _ _ (f ∘ _) % 2 ^ k = _
    rw [init, hm]
    simp only [f, ih]
    exact Nat.mod_eq_of_lt ((bound (n + 1) v).trans_lt hk)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template

open Coloring Packing Finset
open scoped Classical

variable {F : Type} (A : Template F)

abbrev CounterBits := A.scheme.e + 1
abbrev CountBits := A.CounterBits + A.scheme.h
abbrev MixSource := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev Summand (d : ℕ) := Format.pair (.addr d) (Mixing.Num A.scheme.d A.CounterBits)
abbrev Statistics (k : ℕ) := Format.pair (.addr k) (Mixing.Num A.scheme.d A.CountBits)

def source (r : A.format.obj) (v : B A.scheme.m) (i : B A.scheme.h) : A.MixSource.obj :=
  ((r.1 v).2 i, A.counter r v i)

def summand (Z d : ℕ) (t : A.MixSource.obj) : (A.Summand d).obj :=
  (Fin.ofNat _ ⌊A.load t.2 * Z⌋₊, fun j => ⟨((A.scheme.decode t.1).uses j).card, by
    refine (card_le_univ _).trans_lt ?_
    rw [Fintype.card_fin, CounterBits, pow_succ]
    have : 0 < (2 : ℕ) ^ A.scheme.e := by positivity
    omega⟩)

def request (a Z k : ℕ) (W : ℝ) {d : ℕ} (t : B d) : B k :=
  Fin.ofNat _ (requested a (t.val / ((Z : ℝ) * W)))

def summary (a Z k d : ℕ) (W : ℝ) (x : B A.scheme.h → A.MixSource.obj) : (A.Statistics k).obj :=
  (request a Z k W (total A.scheme.h d (fun i => (A.summand Z d (x i)).1)),
   Mixing.collect fun i => (A.summand Z d (x i)).2)

def unitCount (r : A.format.obj) (v : B A.scheme.m) (j : B A.scheme.d) : B A.CountBits :=
  (A.summary 0 0 0 0 0 (A.source r v)).2 j

def startDepth (a Z k d : ℕ) (W : ℝ) (r : A.format.obj) (v : B A.scheme.m) :=
  (A.summary a Z k d W (A.source r v)).1

def baseDepth (a t Δ D Z k d : ℕ) (W : ℝ) (r : A.format.obj) :=
  Mixing.wave Δ D (A.nav r) (A.flags r) (A.startDepth a Z k d W r) (A.scheme.h - t - a)

namespace Encodes
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

theorem unit_count (v : G.V) (j : B A.scheme.d) :
    (A.unitCount r (p.post.host v) j).val = ∑ b, (p.usedCol v b j).card := by
  change (∑ b, ((A.scheme.decode ((r.1 (p.post.host v)).2 b)).uses j).card) = _
  rw [← (cellIndex _).sum_comp]
  rfl

theorem amount_total (hu : 0 < u) (c : CoreContact G.C) (w : ℝ) :
    (∑ z, (coreDemands G.ix G.edge).amounts w c z) =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * w := by
  rw [p.unit_count, Nat.cast_sum, sum_mul]
  exact sum_congr rfl (fun z _ => p.contact_load hu c z w)

theorem requested_eq (a : ℕ) (hk : A.scheme.h < 2 ^ k) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (req : ∀ v, requested a (∑ z, G.load v z / W) ≤ A.scheme.h) (v : G.V) :
    (A.startDepth a Z k d W r (p.post.host v)).val = requested a (∑ z, G.load v z / W) := by
  let s b := (A.summand Z d (A.source r (p.post.host v) b)).1
  have eq z : ((s (cellIndex _ z)).val : ℝ) = G.load v z * Z := by
    obtain ⟨n, hn⟩ := bound v z
    change ((⌊A.load (A.counter r _ (cellIndex _ z)) * Z⌋₊ % 2 ^ d : ℕ) : ℝ) = _
    rw [← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]
  have he : (total _ d s).val / ((Z : ℝ) * W) = ∑ z, G.load v z / W := by
    change (↑(∑ i, (s i).val) : ℝ) / _ = _
    rw [Nat.cast_sum, ← (cellIndex _).sum_comp, sum_div]
    apply sum_congr rfl
    intro z _
    rw [eq]
    field_simp
  change requested a ((total _ d s).val / ((Z : ℝ) * W)) % 2 ^ k = _
  rw [he, Nat.mod_eq_of_lt ((req _).trans_lt hk)]

theorem depths_eq {a t Δ D : ℕ} (hΔ : 0 < Δ) (hle : Δ ≤ D)
    (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (gap : a + t ≤ A.scheme.h) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (caps : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t)
    (hc : ∀ v, (G.C v).card ≤ Δ) (hd : ∀ v, (G.N v).card ≤ D) :
    p.depth (A.baseDepth a t Δ D Z k d W r) =
      Mixing.depths G.N (resetDelay G.C Δ D) a t (fun v z => G.load v z / W) := by
  let l := fun v z => G.load v z / W
  have hb := (Mixing.depths_spec (delay := resetDelay G.C Δ D)
    (edge_weight_sum G.N G.C Δ D 4 hΔ (hΔ.trans_le hle) G.ns G.cs hd hc (by decide))
    gap l (fun v z => ⟨div_nonneg (G.load_nonneg v z) hW.le, caps v z⟩)).1
  have up v : requested a (∑ z, l v z) ≤ A.scheme.h :=
    ((requested_le _ _ _).mpr ⟨(hb v).1, (hb v).2.2⟩).trans ((hb v).2.1.trans (Nat.sub_le _ _))
  funext v
  exact p.wave_eq hle late hk _ _ (fun v => ⟨le_max_left _ _, up v⟩)
    (p.requested_eq a hk hZ W hW bound up) _ _

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template

open Packing Coloring Finset
open scoped Classical

variable {F : Type} (A : Template F)

def mixerChoice (a t Δ D u g Z k d : ℕ) (hk : A.scheme.h < 2 ^ k) (W : ℝ) (r : A.format.obj) :=
  Mixing.choose hk (Mixing.rows g (A.getLoad u Z d) (A.profile r (A.baseDepth a t Δ D Z k d W r)))

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

structure Fits (a t Δ D g Z k d : ℕ) (W ε : ℝ) : Prop where
  corePos : 0 < Δ
  full : Δ ≤ D
  late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D)
  gap : a + t ≤ A.scheme.h
  depth : A.scheme.h < 2 ^ k
  integer : ∀ v z, ∃ n : B d, G.load v z * Z = n.val
  denominator : 0 < Z
  width : 0 < u
  margin : 0 < g
  widthLimit : 4 * g ^ 2 < 2 ^ d
  weightLimit : 6 * 2 ^ A.scheme.h < 2 ^ d
  capacity : 0 < W
  bound : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t
  cdeg : ∀ v, (G.C v).card ≤ Δ
  ndeg : ∀ v, (G.N v).card ≤ D
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (g : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε

variable {a t Δ D g Z k d : ℕ} {W ε : ℝ}
  (ok : Fits (G := G) a t Δ D g Z k d W ε)

def resetSchedule : Schedule (coreDemands G.ix G.edge) G.N (resetDelay G.C Δ D) a t
    (fun v z => G.load v z / W) ((u : ℝ) / W) g ε := by
  let b := A.baseDepth a t Δ D Z k d W r
  let l := fun v z => G.load v z / W
  let delay := resetDelay G.C Δ D
  have budget := edge_weight_sum G.N G.C Δ D 4 ok.corePos (ok.corePos.trans_le ok.full)
    G.ns G.cs ok.ndeg ok.cdeg (by decide)
  have hl v z : 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨div_nonneg (G.load_nonneg v z) ok.capacity.le, ok.bound v z⟩
  have hb := (Mixing.depths_spec (delay := delay) budget ok.gap l hl).1
  have eq := p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg
  have depth v : p.depth b v ≤ A.scheme.h :=
    (congrFun eq v).trans_le ((hb v).2.1.trans (Nat.sub_le _ _))
  have enc := p.profiled ok.width b ok.depth depth g ok.widthLimit ok.weightLimit
    ok.denominator ok.integer W ok.capacity
  rw [show p.depth b = _ from eq] at enc
  refine Mixing.schedule _ G.N delay a t l _ _ ε ok.depth _ enc budget ok.gap hl
    ?_ (div_pos (Nat.cast_pos.mpr ok.width) ok.capacity) (Nat.cast_pos.mpr ok.margin) ok.small
  intro v z
  unfold Demands.incident
  rw [push_div, ← degree_push]
  exact div_le_div_of_nonneg_right
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v z)) ok.capacity.le

theorem reset_mixer : (p.resetSchedule ok).π = menu _ (A.mixerChoice a t Δ D u g Z k d ok.depth W r) :=
  rfl

theorem reset_depth (v : G.V) :
    (p.resetSchedule ok).base v = (A.baseDepth a t Δ D Z k d W r (p.post.host v)).val :=
  congrFun (p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg).symm v

theorem reset_capacity (c : CoreContact G.C) :
    (p.resetSchedule ok).capacity c =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * (u / W) /
        (2 : ℝ) ^ (contactDepth (p.resetSchedule ok).base unitEnds c) + 1 / g := by
  unfold Schedule.capacity mean
  rw [p.amount_total ok.width]
  rfl

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Packing Classical Spectral.Tensor

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev Role := (Fin P.copies × ↥P.shapes) × Fin 6
abbrev Kind (c : ℕ) := (B S.ℓ × B S.k) ⊕ Role P ⊕ B c

def original (p : B S.ℓ × B S.k) : Atom F where
  Span := B S.e
  width := (S.decode p.1).width p.2
  weight := (S.decode p.1).value p.2

namespace Role
variable {P} (r : Role P)

abbrev Demand := {q : Fin 2 × Bool //
  (if q.2 then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2}

abbrev Supply := {q : Σ j : Fin 8, Fin (r.1.2.val j) //
  (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2}

abbrev Port := r.Demand ⊕ r.Supply
def width : r.Port → ℕ := Sum.elim (fun _ => P.b * z) (fun _ => z)

variable {z}

private def demands (x : ∀ j : r.Port, Fin (width z r j) → Bool) (s : Bool)
    (q : Fin 2 × Fin (P.b * z)) : Bool :=
  if h : (if s then (sixDemandPair q.1).2 else (sixDemandPair q.1).1) = r.2
    then x (.inl ⟨(q.1, s), h⟩) q.2 else false

private def supplies (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (q : Σ j : Fin 8, Fin (r.1.2.val j * z)) : Bool :=
  if h : (sixPair q.1).1 = r.2 ∨ (sixPair q.1).2 = r.2
    then x (.inr ⟨⟨q.1, (finProdFinEquiv.symm q.2).1⟩, h⟩) (finProdFinEquiv.symm q.2).2
    else false

def atom (hz : 0 < z) : Atom F where
  Span := r.Port
  width := width z r
  weight x := (P.packet z hz).rule.entry r.1 r.2 (r.demands x false) (r.demands x true) (r.supplies x)

theorem eval (hz : 0 < z) (x : ∀ j : r.Port, Fin (width z r j) → Bool)
    (L R : Fin 2 × Fin (P.b * z) → Bool) (U : (Σ j : Fin 8, Fin (r.1.2.val j * z)) → Bool)
    (hd : ∀ (p : r.Demand) t, x (.inl p) t = (if p.1.2 then R else L) (p.1.1, t))
    (hs : ∀ (p : r.Supply) t, x (.inr p) t = U ⟨p.1.1, finProdFinEquiv (p.1.2, t)⟩) :
    (r.atom hz).weight x = (P.packet z hz).rule.entry r.1 r.2 L R U := by
  apply (P.packet z hz).rule.local'
  · rintro ⟨j, t⟩ h
    simp only [demands, Bool.false_eq_true, ite_false, dite_eq_left h]
    exact hd ⟨(j, false), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [demands, ite_true, dite_eq_left h]
    exact hd ⟨(j, true), h⟩ t
  · rintro ⟨j, t⟩ h
    simp only [supplies, dite_eq_left h]
    refine (hs ⟨⟨j, (finProdFinEquiv.symm t).1⟩, h⟩ (finProdFinEquiv.symm t).2).trans ?_
    exact congrArg (fun t => U ⟨j, t⟩) (finProdFinEquiv.apply_symm_apply t)

end Role

def checks (n : ℕ) : Atom F where
  Span := Fin n × Option (Fin P.b)
  width j := j.2.elim (P.b * z) (fun _ => z)
  weight x := if ∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
    x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t then 1 else 0

def kind {c : ℕ} : Kind S P c → Atom F
  | .inl p => original S p
  | .inr (.inl r) => r.atom hz
  | .inr (.inr q) => checks P z q.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing
open scoped Classical
variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {H : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Presentation r H.diagram)

theorem contacts {n : ℕ} (h : ∀ j, n ≤ p.borderWidth j) (i : slots x ⊕ slots y) :
    n ≤ H.tetherLoad (H.far i) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := p.exteriorBits.surjective i
  have eqn (t) : H.far (p.exteriorBits ⟨j, t⟩) = H.units.place j.val.1 :=
    congrArg H.units.place (p.border_station _)
  rw [eqn]
  let w := H.units.place j.val.1
  let e (t : Fin (p.borderWidth j)) : {q // H.far q = w} := ⟨p.exteriorBits ⟨j, t⟩, eqn t⟩
  have he : Function.Injective e := by
    intro l k hh
    exact eq_of_heq (Sigma.mk.inj (p.exteriorBits.injective (congrArg Subtype.val hh))).2
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin] at hc
  refine ((h j).trans hc).trans_eq ?_
  apply Nat.cast_injective (R := ℝ)
  rw [HostNet.tetherLoad, port_load]
  change _ = push H.far (fun _ => 1) w
  simp only [push, Finset.sum_boole, Fintype.card_subtype]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
  (q : G.Projection Δ D a) (U : Scheme F)

structure Allocation where
  host : q.W ↪ B U.m
  block : Cell a ↪ B U.h
  index : q.W → q.W → B U.d
  seat : ∀ v, Visible g m P G.units i p v ↪ B U.e

namespace Allocation
variable {P G g m i p q U} (A : Allocation P G g m i p q U)

def vertex : Site G.V h ↪ U.Vtx where
  toFun v := (A.host (q.place v).1, A.block (q.place v).2, 0)
  inj' _ _ he := q.place.injective (Prod.ext (A.host.injective (Prod.mk.inj he).1)
    (A.block.injective (Prod.mk.inj (Prod.mk.inj he).2).1))

def slot (j : Face g m P i p) := A.seat ((whereAt g m P G.units i p) j) ⟨j, rfl⟩

theorem slot_eq (v : Site G.V h) (j : Visible g m P G.units i p v) :
    A.slot j.val = A.seat v j := by
  obtain ⟨j, rfl⟩ := j
  rfl

def span (j : Face g m P i p) : U.Span := (A.vertex ((whereAt g m P G.units i p) j), A.slot j)

theorem span_injective : Function.Injective A.span := by
  intro j k he
  have hk := A.vertex.injective (Prod.mk.inj he).1
  let t : Visible g m P G.units i p ((whereAt g m P G.units i p) k) := ⟨j, hk⟩
  have h : A.seat _ t = A.seat _ ⟨k, rfl⟩ := (A.slot_eq _ t).symm.trans (Prod.mk.inj he).2
  exact congrArg Subtype.val ((A.seat _).injective h)

structure Lengths (out : U.format.obj) : Prop where
  used : ∀ j, U.width out (A.span j) = visibleWidth g m P i p z j
  idle : ∀ t ∉ Set.range A.span, U.width out t = 0

variable {out : U.format.obj} (l : A.Lengths out)

include l in
theorem length_at (v : Site G.V h) (j : Visible g m P G.units i p v) :
    U.width out (A.vertex v, A.seat v j) = visibleWidth g m P i p z j.val := by
  obtain ⟨j, rfl⟩ := j
  exact l.used j

def orderPins (v : Site G.V h) :
    (Σ j : Visible g m P G.units i p v, Fin (visibleWidth g m P i p z j.val)) ≃
      U.LocalPin out (A.vertex v) :=
  Equiv.ofBijective (fun t => ⟨A.seat v t.1, t.2.cast (A.length_at l v t.1).symm⟩) ⟨by
    rintro ⟨j, b⟩ ⟨k, c⟩ he
    have hj : j = k := (A.seat v).injective (congrArg Sigma.fst he)
    subst k
    have hi : b.val = c.val := congrArg (fun p => p.2.val) he
    rw [Fin.ext hi], by
    rintro ⟨j, b⟩
    have hs : (A.vertex v, j) ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := b.isLt
      omega
    obtain ⟨k, hk⟩ := hs
    let t : Visible g m P G.units i p v := ⟨k, A.vertex.injective (Prod.mk.inj hk).1⟩
    have he : A.seat v t = j := (A.slot_eq v t).symm.trans (Prod.mk.inj hk).2
    have hl : b.val < visibleWidth g m P i p z t.val := by rw [← A.length_at l, he]; exact b.isLt
    refine ⟨⟨t, ⟨b.val, hl⟩⟩, Sigma.ext he ?_⟩
    exact (Fin.heq_ext_iff (congrArg (fun j => U.width out (A.vertex v, j)) he)).mpr rfl⟩

def pin (hz : 0 < z) (v : Site G.V h) :
    (g.contract m P G.units hz i).Port v ≃ U.LocalPin out (A.vertex v) :=
  (visibleBits g m P G.units hz i p v).symm.trans (A.orderPins l v)

theorem pin_at (hz : 0 < z) (v : Site G.V h) (j : Visible g m P G.units i p v)
    (k : Fin (visibleWidth g m P i p z j.val)) :
    A.pin l hz v (visibleBits g m P G.units hz i p v ⟨j, k⟩) =
      ⟨A.seat v j, k.cast (A.length_at l v j).symm⟩ := by
  rw [pin, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Allocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.PortMap

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

abbrev Port := Visible g m P s i p v ⊕ Hidden g m P i v

def width : Port g m P s i p v → ℕ :=
  Sum.elim (fun j => visibleWidth g m P i p z j.val) (fun j => segmentWidth g m P i z j.val)

def bit (hz : 0 < z) : (j : Port g m P s i p v) → Fin (width g m P s i p v j) →
    Bit (cluster g m P s hz i)
  | .inl q, b => .inl (faceBits g m P s hz i p ⟨q.val, b⟩)
  | .inr q, b => .inr ⟨v, hiddenBits g m P s hz i v ⟨q, b⟩⟩

def exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) : Port g m P s i p v :=
  .inl ⟨.inl x, he⟩

theorem width_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v) :
    width g m P s i p v (exterior g m P s i p v x he) = p.borderWidth x := rfl

def demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) : Port g m P s i p v :=
  .inr ⟨cond t (.inr (.inl e)) (.inl e), by cases t <;> exact Prod.ext he he⟩

theorem width_demand (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) :
    width g m P s i p v (demand g m P s i p v e t he) = P.b * z := by cases t <;> rfl

abbrev supplySite (e : g.Supply m P i) (t : Bool) :=
  cond t (g.contact m (g.layout m P i) e).2 (g.contact m (g.layout m P i) e).1

def supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    Port g m P s i p v :=
  if h : (g.contact m (g.layout m P i) e).1 = (g.contact m (g.layout m P i) e).2
  then .inr ⟨.inr (.inr e), by
    cases t
    · exact Prod.ext he (h.symm.trans he)
    · exact Prod.ext (h.trans he) he⟩
  else .inl ⟨.inr (⟨e, h⟩, t), he⟩

theorem width_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) :
    width g m P s i p v (supply g m P s i p v e t he) = z := by
  unfold supply
  split <;> rfl

variable (hz : 0 < z)

theorem address_exterior (x : p.BorderSpan) (he : g.assign m P s i x.val.1 = v)
    (j : Fin (p.borderWidth x)) :
    address (cluster g m P s hz i) (old g m P s hz i (boundaryEnd G (p.exteriorBits ⟨x, j⟩))) =
      bit g m P s i p v hz (exterior g m P s i p v x he) (j.cast (width_exterior g m P s i p v x he).symm) := by
  change _ = (Sum.inl (boundaryEnd (g.contract m P s hz i) (p.exteriorBits ⟨x, j⟩)) : Bit (cluster g m P s hz i))
  cases p.exteriorBits ⟨x, j⟩ <;> rfl

private theorem address_internal (q : Hidden g m P i v) (j : Fin (segmentWidth g m P i z q.val))
    (t : Bool) :
    let b := segmentBits g m P s hz i ⟨q.val, j⟩
    address (cluster g m P s hz i) (cond t (.inr (.inr b)) (.inl (.inr b))) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ := by
  have e : ((cluster g m P s hz i)).edges.symm (segmentBits g m P s hz i ⟨q.val, j⟩) =
      .inr ⟨v, hiddenBits g m P s hz i v ⟨q, j⟩⟩ :=
    ((cluster g m P s hz i)).edges.symm_apply_eq.mpr rfl
  cases t <;> simp only [cond, address, e, Sum.map_inr, id_eq]

theorem address_demand_old (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address (cluster g m P s hz i) (old g m P s hz i (cond t (.inr (.inr b)) (.inl (.inr b)))) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j false
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j true

theorem address_demand_new (e : E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (dst e) (src e)) (ix e) = v) (j : Fin (P.b * z)) :
    let b := s.bits.symm (e, j)
    address (cluster g m P s hz i) (cond t (right g m P s hz i b) (left g m P s hz i b)) =
      bit g m P s i p v hz (demand g m P s i p v e t he) (j.cast (width_demand g m P s i p v e t he).symm) := by
  cases t
  · exact address_internal g m P s i v hz ⟨.inl e, Prod.ext he he⟩ j true
  · exact address_internal g m P s i v hz ⟨.inr (.inl e), Prod.ext he he⟩ j false

theorem bit_congr {x y : Port g m P s i p v} (h : x = y)
    {u : Fin (width g m P s i p v x)} {w : Fin (width g m P s i p v y)} (e : u.val = w.val) :
    bit g m P s i p v hz x u = bit g m P s i p v hz y w := by
  subst y
  rw [Fin.ext e]

theorem address_supply (e : g.Supply m P i) (t : Bool) (he : supplySite g m P i e t = v) (j : Fin z) :
    address (cluster g m P s hz i) (Subround.supply g m P s hz i (cond t (g.supplies m e).2 (g.supplies m e).1) (e, j)) =
      bit g m P s i p v hz (supply g m P s i p v e t he) (j.cast (width_supply g m P s i p v e t he).symm) := by
  let c := g.layout m P i
  by_cases h : (g.contact m c e).1 = (g.contact m c e).2
  · have hh : g.contact m c e = (v, v) := by
      cases t
      · exact Prod.ext he (h.symm.trans he)
      · exact Prod.ext (h.trans he) he
    let q : Hidden g m P i v := ⟨.inr (.inr e), hh⟩
    have eq : supply g m P s i p v e t he = .inr q := dite_eq_left h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    unfold Subround.supply
    split
    · exact address_internal g m P s i v hz q j false
    · exact address_internal g m P s i v hz q j true
  · let r : g.Survivors m P i := ⟨e, h⟩
    let q : Visible g m P s i p v := ⟨.inr (r, t), he⟩
    have eq : supply g m P s i p v e t he = .inl q := dite_eq_right h
    refine Eq.trans ?_ (bit_congr g m P s i p v hz eq.symm (u := j) rfl)
    have hn : (g.supplies m e).1 ≠ (g.supplies m e).2 := by
      rw [← g.locate_supply m c e] at h
      exact fun hh => h (congrArg (g.locate m c) hh)
    have hx : ((cluster g m P s hz i)).edges.symm (.inr (.inr (e, j))) = .inl (g.remaining m P s hz i (r, j)) :=
      ((cluster g m P s hz i)).edges.symm_apply_eq.mpr rfl
    cases t <;> simp only [cond, Subround.supply, hn, ↓reduceIte, address, hx] <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.PortMap
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F x y} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

structure AtomMap (a : History.Atom F) (u : (before g m P s hz i).V) where
  slot (j : a.Span) (h : 0 < a.width j) : PortMap.Port g m P s i p v
  size (j) (h) : PortMap.width g m P s i p v (slot j h) = a.width j
  value (w : Bit (cluster g m P s hz i) → Bool) :
    a.weight (fun j t => w (PortMap.bit g m P s i p v hz
      (slot j (Nat.zero_lt_of_lt t.isLt)) (t.cast (size _ _).symm))) =
      factor (cluster g m P s hz i) u w

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Packing Spectral.Tensor Classical

variable {F : Type} [Field F] {P : Gadget F}

def Role.side (r : Role P) (p : r.Supply) : Bool :=
  decide ((sixPair p.val.1).2 = r.2)

theorem Role.end_eq (r : Role P) (p : r.Supply) :
    cond (r.side p) (sixPair p.val.1).2 (sixPair p.val.1).1 = r.2 := by
  by_cases h : (sixPair p.val.1).2 = r.2
  · simp [side, h]
  · simpa [side, h] using p.property.resolve_right h

namespace Subround

variable {V E : Type} [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)

theorem supply_at (e : g.Supply m P i) (t : Bool) :
    PortMap.supplySite g m P i e t =
      g.locate m (g.layout m P i) (cond t (g.supplies m e).2 (g.supplies m e).1) := by
  have he := g.locate_supply m (g.layout m P i) e
  cases t
  · exact congrArg Prod.fst he.symm
  · exact congrArg Prod.snd he.symm

variable (e : m.items) (j : Fin 6) (hv : g.party m (g.layout m P i) e j = v)

abbrev role : Role P := (i e, j)

def roleEdge (u : ((role g m P i e j)).Supply) : g.Supply m P i := .inl ⟨e, u.val⟩

theorem match_demand (q : ((role g m P i e j)).Demand) :
    let f := m.pairEdge (e, q.val.1)
    g.route m (g.layout m P i) (cond q.val.2 (dst f) (src f)) (ix f) = g.party m (g.layout m P i) e j := by
  rcases q with ⟨⟨q, d⟩, hq⟩
  have he := g.rep_demand m (g.layout m P i) e q
  cases d
  · change (sixDemandPair q).1 = j at hq
    subst j
    exact congrArg (fun p => g.route m (g.layout m P i) p.1 p.2) (congrArg Prod.fst he.symm)
  · change (sixDemandPair q).2 = j at hq
    subst j
    exact congrArg (fun p => g.route m (g.layout m P i) p.1 p.2) (congrArg Prod.snd he.symm)

omit [Fintype E] in
theorem match_supply (u : ((role g m P i e j)).Supply) :
    let f := g.supplies m (roleEdge g m P i e j u)
    cond (((role g m P i e j)).side u) f.2 f.1 = .inl ⟨e, j⟩ := by
  have he := ((role g m P i e j)).end_eq u
  cases h : ((role g m P i e j)).side u <;> rw [h] at he <;>
    exact congrArg (fun j : Fin 6 => (.inl ⟨e, j⟩ : g.Parties m)) he

include hv in
theorem match_site (u : ((role g m P i e j)).Supply) :
    PortMap.supplySite g m P i (roleEdge g m P i e j u) (((role g m P i e j)).side u) = v := by
  rw [supply_at, match_supply]
  exact hv

def matchLinks : ((role g m P i e j)).Port → PortMap.Port g m P s i p v
  | .inl q => PortMap.demand g m P s i p v (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv)
  | .inr u => PortMap.supply g m P s i p v (roleEdge g m P i e j u) (((role g m P i e j)).side u)
      (match_site g m P i v e j hv u)

theorem match_width (q : ((role g m P i e j)).Port) :
    PortMap.width g m P s i p v (matchLinks g m P s i p v e j hv q) = Role.width z ((role g m P i e j)) q := by
  rcases q with q | u
  · exact PortMap.width_demand g m P s i p v _ _ ((match_demand g m P i e j q).trans hv)
  · exact PortMap.width_supply g m P s i p v _ _ (match_site g m P i v e j hv u)

theorem match_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    (((role g m P i e j)).atom hz).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (matchLinks g m P s i p v e j hv q) (t.cast (match_width g m P s i p v e j hv q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w := by
  rw [paired_factor]
  refine Role.eval ((role g m P i e j)) hz _ _ _ _ ?_ ?_
  · intro q t
    have he := PortMap.address_demand_new g m P s i p v hz (m.pairEdge (e, q.val.1)) q.val.2
      ((match_demand g m P i e j q).trans hv) t
    rcases q with ⟨⟨q, d⟩, hq⟩
    cases d <;> exact congrArg w he.symm
  · intro u t
    let f := roleEdge g m P i e j u
    have he := PortMap.address_supply g m P s i p v hz f (((role g m P i e j)).side u) (match_site g m P i v e j hv u) t
    rw [match_supply] at he
    have eb : inserted g m P i e ⟨u.val.1, finProdFinEquiv (u.val.2, t)⟩ = (f, t) := by
      simp only [inserted, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩)) eb.symm)

def matchMap (hz : 0 < z) :
    AtomMap g m P s hz i p v (((role g m P i e j)).atom hz) (.inr (.inl ⟨e, j⟩)) where
  slot q _ := matchLinks g m P s i p v e j hv q
  size q _ := match_width g m P s i p v e j hv q
  value := match_weight g m P s i p v e j hv hz

end Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (i : g.Choice m P)

abbrev CheckRow (v : V × Cell h) :=
  {q : m.unpaired × Bool // (cond q.2 (dst q.1.val) (src q.1.val), ix q.1.val) = v}

theorem checks_eval {v : V × Cell h} {n : ℕ} (e : Fin n ≃ CheckRow g m v)
    (x : ∀ j : Fin n × Option (Fin P.b), Fin ((checks P z n).width j) → Bool)
    (L R U : m.unpaired × Fin (P.b * z) → Bool)
    (hd : ∀ j (t : Fin (P.b * z)), x (j, none) t = cond (e j).val.2 (R ((e j).val.1, t)) (L ((e j).val.1, t)))
    (hs : ∀ j b (t : Fin z), x (j, some b) t = U ((e j).val.1, finProdFinEquiv (b, t))) :
    (checks P z n).weight x =
      Spectral.Packet.checkAt F (fun r => (src r.1, ix r.1)) v L U *
      Spectral.Packet.checkAt F (fun r => (dst r.1, ix r.1)) v R U := by
  have he : (∀ (j : Fin n) (b : Fin P.b) (t : Fin z),
      x (j, none) (finProdFinEquiv (b, t)) = x (j, some b) t) ↔
      (∀ q : m.unpaired × Fin (P.b * z), (src q.1, ix q.1) = v → L q = U q) ∧
      (∀ q : m.unpaired × Fin (P.b * z), (dst q.1, ix q.1) = v → R q = U q) := by
    simp only [hd, hs]
    constructor
    · intro H
      have hall (j : CheckRow g m v) (t : Fin (P.b * z)) :
          cond j.val.2 (R (j.val.1, t)) (L (j.val.1, t)) = U (j.val.1, t) := by
        obtain ⟨j, rfl⟩ := e.surjective j
        obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective t
        exact H j b t
      exact ⟨fun q h => hall ⟨(q.1, false), h⟩ q.2, fun q h => hall ⟨(q.1, true), h⟩ q.2⟩
    · rintro ⟨hl, hr⟩ j b t
      obtain ⟨⟨q, s⟩, hq⟩ := e j
      cases s
      · exact hl _ hq
      · exact hr _ hq
  simp only [checks, Spectral.Packet.checkAt, he, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G) (v : Site V h)
  (o : V × Cell h) (hv : g.route m (g.layout m P i) o.1 o.2 = v)
  {n : ℕ} (e : Fin n ≃ CheckRow g m o)

def checkEdge (q : CheckRow g m o) (b : Fin P.b) : g.Supply m P i := .inr (q.val.1, b)

omit [Fintype E] in
theorem check_supply (q : CheckRow g m o) (b : Fin P.b) :
    let f := g.supplies m (checkEdge g m P i o q b)
    cond q.val.2 f.2 f.1 = .inr o := by
  rcases q with ⟨⟨q, _|_⟩, h⟩ <;> exact congrArg Sum.inr h

include hv in
theorem check_site (q : CheckRow g m o) (b : Fin P.b) :
    PortMap.supplySite g m P i (checkEdge g m P i o q b) q.val.2 = v := by
  rw [supply_at, check_supply]
  exact hv

include hv in
theorem check_demand (q : CheckRow g m o) :
    g.route m (g.layout m P i) (cond q.val.2 (dst q.val.1) (src q.val.1)) (ix q.val.1) = v :=
  (congrArg (fun t => g.route m (g.layout m P i) t.1 t.2) q.property).trans hv

def checkLinks : Fin n × Option (Fin P.b) → PortMap.Port g m P s i p v
  | (j, none) => PortMap.demand g m P s i p v (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j))
  | (j, some b) => PortMap.supply g m P s i p v (checkEdge g m P i o (e j) b) (e j).val.2
      (check_site g m P i v o hv (e j) b)

theorem check_width (q : Fin n × Option (Fin P.b)) :
    PortMap.width g m P s i p v (checkLinks g m P s i p v o hv e q) = (checks P z n).width q := by
  rcases q with ⟨j, _|b⟩
  · exact PortMap.width_demand g m P s i p v _ _ (check_demand g m P i v o hv (e j))
  · exact PortMap.width_supply g m P s i p v _ _ (check_site g m P i v o hv (e j) b)

theorem check_weight (hz : 0 < z) (w : Bit (cluster g m P s hz i) → Bool) :
    (checks P z n).weight (fun q t => w (PortMap.bit g m P s i p v hz
      (checkLinks g m P s i p v o hv e q) (t.cast (check_width g m P s i p v o hv e q).symm))) =
      factor (cluster g m P s hz i) (.inr (.inr o)) w := by
  rw [unpaired_factor]
  refine checks_eval g m P e _ _ _ _ ?_ ?_
  · intro j t
    have he := PortMap.address_demand_new g m P s i p v hz (e j).val.1 (e j).val.2
      (check_demand g m P i v o hv (e j)) t
    refine (congrArg w he.symm).trans ?_
    cases (e j).val.2 <;> rfl
  · intro j b t
    let f := checkEdge g m P i o (e j) b
    have he := PortMap.address_supply g m P s i p v hz f (e j).val.2
      (check_site g m P i v o hv (e j) b) t
    rw [check_supply] at he
    have eb : carry g m P i ((e j).val.1, finProdFinEquiv (b, t)) = (f, t) := by
      simp only [carry, Equiv.symm_apply_apply]
      rfl
    exact (congrArg w he.symm).trans
      (congrArg (read g m P s hz i w ∘ supply g m P s hz i (.inr o)) eb.symm)

def checkMap (hz : 0 < z) :
    AtomMap g m P s hz i p v (checks P z n) (.inr (.inr o)) where
  slot q _ := checkLinks g m P s i p v o hv e q
  size q _ := check_width g m P s i p v o hv e q
  value := check_weight g m P s i p v o hv e hz

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a} {U : Scheme F}
  (A : Allocation P G g m i p q U) {out : U.format.obj} (l : A.Lengths out) (hz : 0 < z)

abbrev unitSeat (e : g.Survivors m P i) (t : Bool) := A.slot (.inr (e, t))

abbrev endHost (e : g.Survivors m P i) (t : Bool) :=
  (q.place (whereAt g m P G.units i p (.inr (e, t)))).1

private theorem site_end (e : g.Survivors m P i) (t : Bool) :
    (A.span (.inr (e, t))).1 =
      (A.host (endHost (p := p) (q := q) e t), A.block (q.place (g.ends' m P i e).1).2, 0) := by
  cases t
  · rfl
  · have eq := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).1
    change (q.place (g.ends' m P i e).1).2 = (q.place (g.ends' m P i e).2).2 at eq
    rw [eq]
    rfl

structure Agrees : Prop where
  sample : ∀ v t, U.table out (A.vertex v) t =
    Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin l hz v)
  vacant : ∀ v ∉ Set.range A.vertex, ∀ t, U.table out v t = 1
  outside : ∀ j, U.peer out (A.span (.inl j)) = none
  idle : ∀ t ∉ Set.range A.span, U.peer out t = none
  dir : ∀ e t, U.direction out (A.span (.inr (e, t))) = t
  link : ∀ e t, let v := A.span (.inr (e, t))
    (U.pattern out v.1).peer v.1.2.2 v.2 =
      some (A.index (endHost (p := p) (q := q) e t) (endHost (p := p) (q := q) e (!t)),
        0, A.unitSeat e (!t))
  nav : ∀ (e : g.Survivors m P i) t, let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    (out (A.host v)).1 (A.index v w) = A.host w

variable (H : A.Agrees l hz)

def seating : U.Seating out (g.contract m P G.units hz i) where
  vertex := A.vertex
  pin := A.pin l hz
  cover v := by
    obtain ⟨j, he⟩ : v.1 ∈ Set.range A.span := by
      by_contra h
      have := l.idle _ h
      have := v.2.isLt
      omega
    exact ⟨_, congrArg Prod.fst he⟩
  sample := H.sample
  vacant := H.vacant

theorem end_pin (j : Face g m P i p) (b : Fin (visibleWidth g m P i p z j)) :
    let y := faceBits g m P G.units hz i p ⟨j, b⟩
    (A.seating l hz H).ends y = ⟨A.span j, b.cast (l.used j).symm⟩ := by
  let v := whereAt g m P G.units i p j
  let r : Visible g m P G.units i p v := ⟨j, rfl⟩
  let o := visibleBits g m P G.units hz i p v ⟨r, b⟩
  have he := visible_pin g m P G.units hz i p v ⟨r, b⟩
  change (g.contract m P G.units hz i).portEquiv ⟨v, o⟩ = faceBits g m P G.units hz i p ⟨j, b⟩ at he
  dsimp only
  rw [← he, Scheme.Seating.ends_at]
  change U.port out (A.vertex v) (A.pin l hz v o) = _
  rw [show A.pin l hz v o = _ from A.pin_at l hz v r b]
  rfl

include H in
theorem peer_end (e : g.Survivors m P i) (t : Bool) :
    U.peer out (A.span (.inr (e, t))) = some (A.span (.inr (e, !t))) := by
  rw [Scheme.peer, H.link, Option.map_some, A.site_end]
  dsimp only
  rw [H.nav]
  apply congrArg some
  exact Prod.ext (A.site_end e (!t)).symm rfl

include H in
theorem proper : U.Proper out := by
  intro a b h
  by_cases he : a ∈ Set.range A.span
  swap
  · rw [H.idle _ he] at h
    cases h
  obtain ⟨j|⟨e, t⟩, rfl⟩ := he
  · rw [H.outside] at h
    cases h
  rw [A.peer_end l hz H, Option.some.injEq] at h
  subst b
  rw [A.peer_end l hz H, Bool.not_not, l.used, l.used, H.dir, H.dir]
  exact ⟨rfl, rfl, by cases t <;> decide⟩

theorem exposed_pin (j : p.BorderBit) :
    let G' := g.contract m P G.units hz i
    (A.seating l hz H).ends (boundaryEnd G' (p.exteriorBits j)) =
      ⟨A.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ :=
  A.end_pin l hz H (.inl j.1) j.2

theorem unit_pin (e : g.Survivors m P i) (b : Bool) (j : Fin z) :
    let e' := g.remaining m P G.units hz i (e, j)
    (A.seating l hz H).ends (cond b (.inr (.inr e')) (.inl (.inr e'))) =
      ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ :=
  A.end_pin l hz H (.inr (e, b)) j

private theorem exposed_none (j : slots x ⊕ slots y) :
    U.peer out ((A.seating l hz H).ends (boundaryEnd _ j)).1 = none := by
  obtain ⟨t, rfl⟩ := p.exteriorBits.surjective j
  rw [A.exposed_pin]
  exact H.outside t.1

def presentation : U.Presentation out (g.contract m P G.units hz i) where
  toSeating := A.seating l hz H
  proper := A.proper l hz H
  input t := A.exposed_none l hz H (.inl t)
  output t := A.exposed_none l hz H (.inr t)
  internal e := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (g.remaining m P G.units hz i).surjective e
    have hs := A.unit_pin l hz H a false j
    have ht := A.unit_pin l hz H a true j
    dsimp only [cond] at hs ht
    rw [hs, ht]
    exact ⟨A.peer_end l hz H a false, rfl⟩

variable (hle : Δ ≤ D)

private theorem unit_span (e : g.Survivors m P i) (b : Bool) :
    U.spanAt (HostNet.contracted q g m hz hle i) A.host A.block A.unitSeat e b = A.span (.inr (e, b)) := by
  refine Prod.ext ?_ rfl
  cases b
  · exact (A.site_end e false).symm
  · exact (A.site_end e true).symm

def posting : U.Posting out (HostNet.contracted q g m hz hle i) where
  toPresentation := A.presentation l hz H
  host := A.host
  block := A.block
  stub := A.unitSeat
  index := A.index
  vertex_eq _ := rfl
  ordered e b j := by
    change g.Survivors m P i at e
    let s := (A.seating l hz H).ends (Scheme.endBit (HostNet.contracted q g m hz hle i) e b j)
    have he : s = ⟨A.span (.inr (e, b)), j.cast (l.used (.inr (e, b))).symm⟩ := A.unit_pin l hz H e b j
    change s.1 = _ ∧ s.2.val = j.val
    rw [he]
    exact ⟨(A.unit_span hz hle e b).symm, rfl⟩
  length e t := (congrArg (U.width out) (A.unit_span hz hle e t)).trans (l.used _)
  dir e t := (congrArg (U.direction out) (A.unit_span hz hle e t)).trans (H.dir e t)
  link e t := by
    change g.Survivors m P i at e
    rw [unit_span]
    cases t
    · exact H.link e false
    · exact H.link e true

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}
  {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {q : G.Projection Δ D a}

theorem end_contact (e : g.Survivors m P i) (t : Bool) :
    endHost (p := p) (q := q) e (!t) ∈ q.C (endHost (p := p) (q := q) e t) := by
  have h := (q.core _ _ (g.contact_mem m G.cs G.sub G.edge (g.layout m P i) e.val)).2
  cases t
  · exact h
  · exact q.cs _ _ h

theorem end_nav {U : Scheme F} (A : Allocation P G g m i p q U) (nav : B U.m → B U.d → B U.m)
    (cover : ∀ v w, w ∈ q.C v → nav (A.host v) (A.index v w) = A.host w)
    (e : g.Survivors m P i) (t : Bool) :
    let v := endHost (p := p) (q := q) e t
    let w := endHost (p := p) (q := q) e (!t)
    nav (A.host v) (A.index v w) = A.host w :=
  cover _ _ (end_contact e t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing

structure Attachment {F : Type} (D : Template F) where
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Assembly.Pattern F D.scheme.d k e
  live : B ℓ → B k → Bool
  charge : B ℓ → B k → ℝ
  coreSpan : B D.scheme.e ↪ B e

namespace Attachment

variable {F T : Type} {D : Template F} (A : Attachment D)

abbrev scheme : Scheme F :=
  ⟨D.scheme.m, D.scheme.d, D.scheme.h, A.k, A.e, A.ℓ, A.decode⟩

abbrev label := Format.vec D.scheme.m (.vec D.scheme.h (.addr A.ℓ))

abbrev format := D.format.pair A.label

def rows (r : A.format.obj) : A.scheme.format.obj :=
  fun v => (D.nav r.1 v, r.2 v)

theorem width : A.format.width = D.format.width + 2 ^ D.scheme.m * (2 ^ D.scheme.h * A.ℓ) := by
  simp only [format, label, Format.width_pair, Format.width_vec, Format.width_addr]

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
variable (r : A.format.obj) (G : HostNet F L D.scheme.h u) (Z : Border F T a b x y)

structure Encloses where
  full : D.full = true
  tether : L.tensor = Z.tensor
  core : D.Encodes r.1 G
  pres : A.scheme.Presentation (A.rows r) (Z.attach G.diagram)
  directed : pres.Directed
  occupied : ∀ v : A.scheme.Vtx, A.live (r.2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range pres.vertex
  slot : T → B A.k
  positive : ∀ t, slot t ≠ 0
  internal : ∀ v, pres.vertex (.inl v) =
    (core.post.host (G.units.place v).1, core.post.block (G.units.place v).2, 0)
  frozen : ∀ t, pres.vertex (.inr t) =
    (core.post.host (G.park t).1, core.post.block (G.park t).2, slot t)
  charge : ∀ t, A.charge (r.2 (core.post.host (G.park t).1) (core.post.block (G.park t).2))
    (slot t) = L.charge t
  ordered : ∀ v (j : G.diagram.Port v),
    (pres.pin (.inl v) j).1 = A.coreSpan (core.post.pin v j).1 ∧
      (pres.pin (.inl v) j).2.val = (core.post.pin v j).2.val

variable {r G Z A}

theorem Encloses.distinct (q : A.Encloses r G Z) {v w : T}
    (h : G.park v = G.park w) (hs : q.slot v = q.slot w) : v = w := by
  apply Sum.inr.inj
  apply q.pres.vertex.injective
  rw [q.frozen, q.frozen, h, hs]

end Attachment
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    (x y : Wire) (u height : ℕ)

structure Data where
  T : Type
  [finite : Fintype T]
  a : Wire
  b : Wire
  L : Fringe a b T
  G : HostNet F L D.scheme.h u
  Z : Border F T x y a b
  raw : A.format.obj
  q : A.Encloses raw G Z

instance proofInstance045_1 : ProjectionType (@Data.finite) := @Data.finite

abbrev volume (m : ℕ) := 2 ^ m + wd x + wd y
abbrev payload (m : ℕ) := Fmt.payload m (volume x y m) height
abbrev port := A.format.pair (payload x y height D.scheme.m)

namespace Data
variable {A x y u height} (X : Data A x y u)

abbrev diagram := X.Z.attach X.G.diagram
abbrev Fits (height : ℕ) := A.scheme.Fits (A.rows X.raw) (volume x y D.scheme.m) height

def data (fit : X.Fits height) (i : Val x) (j : Val y) : (payload x y height D.scheme.m).obj :=
  A.scheme.store _ fit (X.q.pres.exterior i j)

def Neutral := ∀ v, X.G.diagram.arity v = 0 → ∀ t, Transcript.sample (X.G.diagram.table v) t = 1

end Data

def frame (P : Data A x y u → Prop) : Assembly.Snapshot.{1} F x y where
  state := {X : Data A x y u // P X ∧ X.Fits height}
  eval i := i.val.diagram.eval
  port := A.port x y height
  encode i a b := (i.val.raw, i.val.data i.property.2 a b)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end
end
