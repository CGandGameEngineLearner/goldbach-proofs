import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book081
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book083
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Coloring Install
open scoped Classical

private theorem any_all (F I J U V : Type) [Field F] [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] (bad : (I → Bool) → (J × U) × V → Bool)
    (h : Depends bad 1) :
    BNet F (fun x j => decide (∃ u, ∀ v, bad x ((j, u), v) = false))
      (Fintype.card I + Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) := by
  have reject := (h.bnet F).comp ((BNet.any F V).copies (J × U))
  have neg : Depends (fun (x : (J × U) × Unit → Bool) (p : J × U) => !(x (p, ()))) 1 := by
    intro p
    exact ⟨{(p, ())}, by simp, fun _ _ e => congrArg Bool.not (e _ (by simp))⟩
  have accept := (reject.comp (neg.bnet F)).comp ((BNet.any F U).copies J)
  have net := accept.rename (.refl I) (Equiv.prodUnique J Unit)
  convert net.mono (n := Fintype.card I +
    Fintype.card J * (1 + 40 * Fintype.card U * (Fintype.card V + 1))) ?_ using 1
  · funext x j
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def]
    exact decide_eq_true_iff.symm
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit]
    ring_nf
    omega

private def Selects (A : Format) (n : ℕ) (f : A.obj → Bool) : Prop :=
  ∃ (key : A.obj → B n) (kn : slots (word n) → A.pins)
    (val : B n → A.pins ⊕ Bool),
    (∀ x i, (Format.addr n).code (key x) i = A.code x (kn i)) ∧
    ∀ x, f x = Sum.elim (A.code x) id (val (key x))

private theorem select_net (F : Type) [Field F] {A D : Format} {n : ℕ}
    {f : A.obj → D.obj} (H : ∀ j, Selects A n (fun x => D.code (f x) j)) :
    Circuit F A D f (A.width + D.width * (1 + 40 * 2 ^ n * (n + 2))) := by
  choose key kn val hk hv using H
  let bad (x : A.pins → Bool) (p : (D.pins × B n) × Option (slots (word n))) :=
    let j := p.1.1
    let u := p.1.2
    match p.2 with
    | none => !(Sum.elim x id (val j u))
    | some i => decide (x (kn j i) ≠ (Format.addr n).code u i)
  have hd : Depends bad 1 := by
    rintro ⟨⟨j, u⟩, _|i⟩
    · cases he : val j u with
      | inl v => exact ⟨{v}, by simp, fun x y h => by simp [bad, he, h v (by simp)]⟩
      | inr b => exact ⟨∅, by simp, fun _ _ _ => by simp [bad, he]⟩
    · exact ⟨{kn j i}, by simp, fun x y h => by simp [bad, h (kn j i) (by simp)]⟩
  have net := any_all F _ _ _ _ bad hd
  have valid (x : A.obj) (j) (u) :
      (∀ i, bad (A.code x) ((j, u), i) = false) ↔
      key j x = u ∧ Sum.elim (A.code x) id (val j u) = true := by
    constructor
    · intro ht
      refine ⟨(Format.addr n).code.injective (funext fun i => ?_), by simpa [bad] using ht none⟩
      simpa [bad, hk] using ht (some i)
    · rintro ⟨rfl, ht⟩ (_ | i)
      · simp [bad, ht]
      · simp [bad, hk]
  unfold Circuit
  convert net using 1
  · funext x j
    obtain ⟨v, rfl⟩ := A.code.surjective x
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def, valid, hv]
  · simp [Format.width, B, Nat.add_assoc]

private theorem build_selects (m d k l : ℕ) (t : (Graph (m + k) l).pins) :
    Selects (Input m d k l) (d + 1) (fun x => (Graph (m + k) l).code (build m d k l x) t) := by
  let I := Input m d k l
  let hop (i : B (m + k)) (j : B l) (x : I.obj) := ((x.2 i).2 j).2.1
  have useHop {g : I.obj → Bool} (i : B (m + k)) (j : B l)
      (v : B (d + 1) → I.pins ⊕ Bool) (he : ∀ x, g x = Sum.elim (I.code x) id (v (hop i j x))) :
      Selects I (d + 1) g :=
    ⟨hop i j, fun t => .inr (i, .inr (j, .inr (.inl t))), v, fun _ _ => rfl, he⟩
  rcases t with ⟨i, j, z⟩ | ⟨i, z|⟨j, z⟩⟩
  · let parent := (Match.rowIndex m k i).1
    obtain ⟨q, hq⟩ := Match.append_pin m k z
    rcases q with q | q
    · let v (a : B (d + 1)) : I.pins ⊕ Bool :=
        if he : a.val < 2 ^ d then .inl (.inl (parent, ⟨a.val, he⟩, q))
        else .inr ((Format.addr m).code parent q)
      refine useHop i j v fun x => ?_
      refine (hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2).trans ?_
      simp only [Sum.elim_inl, follow, v]
      split <;> rfl
    · refine useHop i j (fun _ => .inl (.inr (i, .inr (j, .inr (.inr q))))) fun x => ?_
      exact hq (follow x.1 parent (hop i j x)) ((x.2 i).2 j).2.2
  · exact useHop i 0 (fun _ => .inl (.inr (i, .inl z))) fun _ => rfl
  · exact useHop i j (fun _ => .inl (.inr (i, .inr (j, .inl z)))) fun _ => rfl

def buildCost (m d k l : ℕ) := 1000 * 2 ^ (m + k + l + d) * (2 + d) * (4 + k + m)

theorem build_net (F : Type) [Field F] (m d k l : ℕ) :
    Circuit F (Input m d k l) (Graph (m + k) l) (build m d k l) (buildCost m d k l) := by
  apply (select_net F (build_selects m d k l)).mono
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + d ≤ m + k + l + d by omega)
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k ≤ m + k + l by omega)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + k + l ≤ m + k + l + d by omega)
  have hi : (Input m d k l).width ≤ 2 ^ (m + k + l + d) * (m + 5 + d + k) := by
    have hu := Nat.mul_le_mul_right m h₀
    have hv := Nat.mul_le_mul_right (5 + d + k) h₂
    simp only [Input, Suffix, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit, Format.width_addr (d + 1)]
    simp only [pow_add] at hu hv h₁ ⊢
    ring_nf at hu hv h₁ ⊢
    omega
  have ho : (Graph (m + k) l).width ≤ 2 ^ (m + k + l) * (4 + m + k) := by
    simp only [Graph, Group.Flags, Neighborhood.Rows, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    simp only [pow_add] at h₁ ⊢
    ring_nf at h₁ ⊢
    omega
  have hcost : 1 + 40 * 2 ^ (d + 1) * (d + 1 + 2) ≤ 200 * 2 ^ d * (2 + d) := by
    have := Nat.two_pow_pos d
    rw [pow_succ]
    ring_nf
    omega
  refine (Nat.add_le_add hi (Nat.mul_le_mul ho hcost)).trans ?_
  unfold buildCost
  rw [pow_add 2 (m + k + l) d]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
    {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    (P : U.Reading full) (Q : V.Reading full) (R : Relation U V) (n : ℕ)

structure Preview : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z

variable {P Q R n}

theorem Look.preview {σ : Cell a} (p : Look P Q σ R n) : Preview P Q R n :=
  ⟨p.widen, p.same, p.next, p.margin, p.flags, p.counts, p.base⟩

namespace Preview

variable (p : Preview P Q R n) {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem symm : Preview Q P (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm, fun r => (p.base r).symm⟩

section
variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end

theorem neighbor (hk : k < n) (hr : R k v z) (he : v' ∈ U.G.C v) :
    ∃ z' ∈ V.G.C z, R (k + 1) v' z' := by
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp he
  have ht := hj ▸ p.next hr j
  exact ⟨_, (p.core hk hr (p.widen hk ht)).mp he, ht⟩

theorem maps (hk : k < n) (hr : R k v z) : U.chart.Maps V.chart v z := by
  intro i hi
  obtain ⟨j, hj, he⟩ := p.neighbor hk hr hi
  exact ⟨j, hj, p.labels hk hr (p.widen hk he)⟩

theorem capacity {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, p.columns hk hr hb, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
    (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
  rw [hc, hd, p.margin]

theorem opposite (hk : k + 1 < n) (hr : R k v z) (c : CoreContact U.G.C)
    (t : Bool) (he : unitEnds c t = v) :
    ∃ c' : CoreContact V.G.C, unitEnds c' t = z ∧
      R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
      Chart.Matches (relBase a U.Z.base) (relBase a V.Z.base) c c' ∧
      U.Z.capacity c = V.Z.capacity c' := by
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨w, hw, ht⟩ := p.neighbor (by omega) hr hm
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  have base {i j} (r : R (k + 1) i j) : relBase a U.Z.base i = relBase a V.Z.base j :=
    congrArg (· - a) (p.base (p.widen hk.le r))
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base hv | exact base ht,
      p.capacity (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hw⟩
    exact ⟨c', rfl, ht, fun b => by cases b <;> first | exact base ht | exact base hv,
      p.capacity (c' := c') hk ht hv⟩

theorem relative (hk : k + 1 < n) (hr : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro c t ht
  obtain ⟨c', ht', he, hd, hc⟩ := p.opposite hk hr c t ht
  exact ⟨c', ht', p.labels (by omega) hr (p.widen hk.le he), hd, hc⟩

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

private abbrev Contact := Link (relBase a U.Z.base) (unitEnds (C := U.G.C))
private abbrev Place (e : U.Contact) := Fin ⌈U.Z.capacity e.1 * Y / 8⌉₊
private abbrev anchor := outLeaf (relBase a U.Z.base) (unitEnds (C := U.G.C)) (relHi a U.Z.depth)

private def reserved (e : U.Contact) (t : Bool) (i : U.Place e) : Site U.G.V (h - a) × Fin Y :=
  (U.anchor e t, U.plugs _ ⟨⟨(e, t), rfl⟩, i⟩)

private theorem reserved_slot (e : U.Contact) (t : Bool) (i : U.Place e)
    (x : Site U.G.V (h - a)) (hx : U.anchor e t = x) :
    (U.reserved e t i).2 = U.plugs x ⟨⟨(e, t), hx⟩, i⟩ := by subst x; rfl

private theorem peer_unused (x : Site U.G.V (h - a) × Fin Y)
    (hn : ¬∃ e t i, U.reserved e t i = x) : Packing.peer U.plugs x = x := by
  unfold Packing.peer
  exact dite_eq_right (by rintro ⟨⟨⟨e, i⟩, t⟩, he⟩; exact hn ⟨e, t, i, he⟩)

private theorem peer_at (e : U.Contact) (t : Bool) (i : U.Place e) :
    Packing.peer U.plugs (U.reserved e t i) = U.reserved e (!t) i := by
  unfold Packing.peer
  split
  · rename_i he
    have hh := he.choose_spec
    generalize he.choose = p at *
    rcases p with ⟨⟨q, j⟩, b⟩
    change U.reserved q b j = U.reserved e t i at hh
    have hz : U.anchor q b = U.anchor e t := congrArg Prod.fst hh
    have hn : U.plugs _ ⟨⟨(q, b), hz⟩, j⟩ = U.plugs (U.anchor e t) ⟨⟨(e, t), rfl⟩, i⟩ :=
      (U.reserved_slot q b j _ hz).symm.trans (congrArg Prod.snd hh)
    obtain ⟨hk, hi⟩ := Sigma.mk.inj ((U.plugs _).injective hn)
    have hp : (q, b) = (e, t) := congrArg Subtype.val hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    cases eq_of_heq hi
    rfl
  · rename_i hn
    exact (hn ⟨(⟨e, i⟩, t), rfl⟩).elim

theorem peer_host (v : U.G.V) (d : Schedule.Address (h - a)) (i : Fin Y) :
    (Packing.peer U.plugs ((v, d), i)).1.1 ∈ insert v (U.G.C v) := by
  by_cases he : ∃ e t k, U.reserved e t k = ((v, d), i)
  · obtain ⟨e, t, k, hk⟩ := he
    rw [← hk, peer_at]
    have hv : unitEnds e.1 t = v := congrArg (·.1.1) hk
    exact Finset.mem_insert_of_mem (hv ▸ Chart.partner_mem U.G.cs e.1 t)
  · rw [peer_unused U _ he]
    exact Finset.mem_insert_self _ _

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
    {R : Relation U V} {n k : ℕ} (p : Preview P Q R n) {v : U.G.V} {z : V.G.V}

include p in
private theorem Preview.slot_eq (hk : k + 1 < n) {e : U.Contact} {f : V.Contact}
    (t : Bool) (hr : R k (unitEnds e.1 t) (unitEnds f.1 t))
    (hs : R n (unitEnds e.1 (!t)) (unitEnds f.1 (!t)))
    (hd : (U.anchor e t).2 = (V.anchor f t).2) (ha : Chart.address e = Chart.address f)
    {i : U.Place e} {j : V.Place f} (hi : i.val = j.val) :
    (U.reserved e t i).2 = (V.reserved f t j).2 := by
  let x := (U.anchor e t).2
  have hu : U.anchor e t = (unitEnds e.1 t, x) := rfl
  have hv : V.anchor f t = (unitEnds f.1 t, x) := Prod.ext rfl hd.symm
  rw [U.reserved_slot _ _ _ _ hu, V.reserved_slot _ _ _ _ hv]
  apply Chart.plugs_eq U.chart U.G.cs _ _ V.chart V.G.cs _ _
    (p.relative hk hr) (p.symm.relative hk hr)
  exact Prod.ext rfl (Prod.ext (p.labels (by omega) hr hs) (Prod.ext ha hi))

include p in
private theorem Preview.peer_on (hk : k + 3 ≤ n) (hr : R k v z) {d : Schedule.Address (h - a)} {i : Fin Y}
    (e : U.Contact) (t : Bool) (j : U.Place e) (he : U.reserved e t j = ((v, d), i)) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  have hv : unitEnds e.1 t = v := congrArg (·.1.1) he
  obtain ⟨c, hz, hp, hm, hc⟩ := p.opposite (by omega) hr e.1 t hv
  obtain ⟨f, rfl, ha⟩ := Chart.link_exists e c hm
  let l : V.Place f := ⟨j.val, hc ▸ j.isLt⟩
  have hs (b) : (U.anchor e b).2 = (V.anchor f b).2 :=
    Chart.Matches.site _ _ hm ha b
  have hr' : R k (unitEnds e.1 t) (unitEnds f.1 t) := by rw [hv, hz]; exact hr
  have hf : V.reserved f t l = ((z, d), i) := by
    have eq := p.slot_eq (by omega) t hr' (p.widen (by omega) hp) (hs t) ha (i := j) (j := l) rfl
    exact Prod.ext (Prod.ext hz ((hs t).symm.trans (congrArg (·.1.2) he)))
      (eq.symm.trans (congrArg Prod.snd he))
  rw [← he, ← hf, U.peer_at, V.peer_at]
  refine ⟨hp, hs (!t), p.slot_eq (by omega) (!t) hp ?_ (hs (!t)) ha rfl⟩
  rw [Bool.not_not]
  exact p.widen (by omega) hr'

include p in

theorem Preview.peer (hk : k + 3 ≤ n) (hr : R k v z) (d : Schedule.Address (h - a)) (i : Fin Y) :
    let x := Packing.peer U.plugs ((v, d), i)
    let y := Packing.peer V.plugs ((z, d), i)
    R (k + 1) x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  by_cases hu : ∃ e t j, U.reserved e t j = ((v, d), i)
  · obtain ⟨e, t, j, he⟩ := hu
    exact p.peer_on hk hr e t j he
  by_cases hv : ∃ f t j, V.reserved f t j = ((z, d), i)
  · obtain ⟨f, t, j, hf⟩ := hv
    obtain ⟨he, hd, hi⟩ := p.symm.peer_on hk hr f t j hf
    exact ⟨he, hd.symm, hi.symm⟩
  rw [U.peer_unused _ hu, V.peer_unused _ hv]
  exact ⟨p.widen (by omega) hr, rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

inductive PartLink (mode : Bool) : U.G.V → (Child.Part R Δ (h - a)) → U.G.V → (Child.Part R Δ (h - a)) → Prop where
  | rotor (v s r t) (he : t ∈ R.support r) : PartLink mode v (.inl (s, r)) v (.inl (s, t))
  | peer (v s i z t j) (he : Packing.peer U.plugs ((v, s), i) = ((z, t), j)) :
      PartLink mode v (.inl (s, R.root true i)) z (.inl (t, R.root true j))
  | enter (v s i) : PartLink mode v (.inl (s, R.root false i)) v (.inr ((s, i), Tree.root (terminalWidth Δ Y)))
  | leave (v s i) : PartLink mode v (.inr ((s, i), Tree.root (terminalWidth Δ Y))) v (.inl (s, R.root false i))
  | tree (v s i p q) (he : q ∈ Tree.adj p) : PartLink mode v (.inr ((s, i), p)) v (.inr ((s, i), q))
  | bridge (v s i z t j) (he : ((z, t), j) ∈ U.switch.near ((v, s), i)) :
      PartLink mode v (.inr ((s, i), Tree.tip (U.pins _ ⟨_, he⟩)))
        z (.inr ((t, j), Tree.tip (U.pins _ ⟨_, U.switch.sym _ _ he⟩)))
  | tether (v s i z t j) (hm : mode = true) (he : ((z, t), j) ∈ terminalNear U.G.N D Y ((v, s), i)) :
      PartLink mode v (.inl (s, R.root false i)) z (.inl (t, R.root false j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

private theorem detour_cases {X : Type} [Fintype X] {l : ℕ} (sw : Detour.Switch X l)
    (x : X) (p : Tree.Node l) {q : Detour.Hub X l} (hq : q ∈ sw.adj (.inr (x, p))) :
    (∃ t ∈ Tree.adj p, q = .inr (x, t)) ∨ (p = Tree.root l ∧ q = .inl x) ∨
    (∃ y, ∃ h : y ∈ sw.near x, p = Tree.tip (sw.pin x ⟨y, h⟩) ∧
      q = .inr (y, Tree.tip (sw.pin y ⟨x, sw.sym _ _ h⟩))) := by
  rcases mem_union.mp hq with hq|hq
  · rcases mem_union.mp hq with hq|hq
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      exact .inl ⟨t, ht, rfl⟩
    · split_ifs at hq with hp
      · exact .inr (.inl ⟨hp, mem_singleton.mp hq⟩)
      · exact (Finset.notMem_empty _ hq).elim
  · obtain ⟨⟨y, t⟩, ht, rfl⟩ := mem_image.mp hq
    obtain ⟨he, hp, ht⟩ := (mem_filter.mp ht).2
    exact .inr (.inr ⟨y, he, hp.symm, congrArg (fun i => Sum.inr (y, i)) ht.symm⟩)

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

variable (fits : U.Fits R c) (mode : Bool)

private theorem core_link {x y : (U.graph R fits).V} (he : y ∈ ((Rotor.links R (switch U) (Packing.peer (plugs U)))) x) :
    PartLink U R mode (((Setup.parts U R fits)) x).1 (((Setup.parts U R fits)) x).2 (((Setup.parts U R fits)) y).1 (((Setup.parts U R fits)) y).2 := by
  rcases x with ⟨⟨v, s⟩, r⟩|⟨⟨⟨v, s⟩, i⟩, p⟩
  · rcases mem_union.mp he with he|he
    · obtain ⟨⟨⟨z, t⟩, q⟩, hq, rfl⟩ := mem_image.mp he
      rcases (R.mem_net ..).mp hq with ⟨hx, hq⟩|⟨i, hi, hq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        exact .rotor _ _ _ _ hq
      · change r = R.root true i at hi
        subst r
        generalize hh : Packing.peer U.plugs ((v, s), i) = j at hq
        obtain ⟨⟨z', t'⟩, j⟩ := j
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
        exact .peer _ _ _ _ _ _ hh
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hr : r = R.root false i := (mem_filter.mp hi).2
      subst r
      exact .enter _ _ _
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    rcases detour_cases U.switch _ _ hq with ⟨t, ht, rfl⟩|⟨rfl, rfl⟩|⟨⟨⟨z, t⟩, j⟩, hn, rfl, rfl⟩
    · exact .tree _ _ _ _ _ ht
    · exact .leave _ _ _
    · exact .bridge _ _ _ _ _ _ hn

theorem part_link {x y : (U.graph R fits).V} (he : y ∈ U.neighbors R fits mode x) :
    PartLink U R mode (((Setup.parts U R fits)) x).1 (((Setup.parts U R fits)) x).2 (((Setup.parts U R fits)) y).1 (((Setup.parts U R fits)) y).2 := by
  cases mode
  · exact core_link U R fits false he
  rcases mem_union.mp he with he|he
  · exact core_link U R fits true he
  · split_ifs at he with hx
    · obtain ⟨⟨⟨z, t⟩, j⟩, hz, rfl⟩ := mem_image.mp he
      have hv := hx.choose_spec
      generalize hx.choose = i at hv hz
      obtain ⟨⟨v, s⟩, i⟩ := i
      rw [← hv]
      exact .tether _ _ _ _ _ _ rfl hz
    · exact (Finset.notMem_empty _ he).elim

private theorem from_core (x y : (U.graph R fits).V) (hy : y ∈ ((Rotor.links R (switch U) (Packing.peer (plugs U)))) x) :
    y ∈ U.neighbors R fits mode x := by
  cases mode
  · exact hy
  · exact (U.graph R fits).sub _ hy

theorem link_part {x y : U.G.V} {s t : (Child.Part R Δ (h - a))} (he : PartLink U R mode x s y t) :
    (((Setup.parts U R fits))).symm (y, t) ∈ U.neighbors R fits mode ((((Setup.parts U R fits))).symm (x, s)) := by
  cases he with
  | rotor j p q he =>
    apply from_core U R fits mode
    exact R.links_net U.switch _ ((R.mem_net ..).mpr (.inl ⟨rfl, he⟩))
  | peer i p z j q he =>
    apply from_core U R fits mode
    apply R.links_net
    apply (R.mem_net ..).mpr
    exact .inr ⟨p, rfl, by rw [he]⟩
  | enter j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (v:=.inl ((x, j), i)) (mem_singleton_self _)
  | leave j i =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_symm (.inl ((x, j), i)) _ (mem_singleton_self _))
  | tree j i p q he =>
    apply from_core U R fits mode
    exact R.links_detour U.switch (Packing.peer U.plugs) (U.switch.adj_inner ((x, j), i) he)
  | bridge j i z q l he =>
    apply from_core U R fits mode
    have ht := U.switch.adj_bridge _ _ he
    have heq : U.switch.pin = U.pins := rfl
    rw [heq] at ht
    have link := R.links_detour U.switch (Packing.peer U.plugs) ht
    exact link
  | tether i p z j q hm he =>
    subst mode
    have hh := R.input_full U.switch (Packing.peer U.plugs) (terminalNear U.G.N D Y) he
    exact hh

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
    {B' : ℝ} {U V : Setup S h u a Δ D Y w B'} {full : Bool}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} {k n : ℕ}

namespace Preview
variable (p : Preview P Q T n) {x x' : U.G.V} {y y' : V.G.V}
    {s t : Schedule.Address (h - a)} {i j : Fin Y}
include p

private theorem move_terminal {C : U.G.V → Finset U.G.V} {C' : V.G.V → Finset V.G.V}
    {L : ℕ} (hr : T k x y) (hc : ∀ v ∈ C x, ∃ z ∈ C' y, T (k + 1) v z)
    (he : ((x', t), j) ∈ terminalNear C L Y ((x, s), i)) :
    ∃ z, ((z, t), j) ∈ terminalNear C' L Y ((y, s), i) ∧ T (k + 1) x' z := by
  rcases (mem_near ..).mp (mem_product.mp he).1 with eq | ⟨hv, ht⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨y, mem_product.mpr ⟨near_self _ _ _, mem_univ _⟩, p.widen (by omega) hr⟩
  obtain ⟨z, hz, r⟩ := hc _ hv
  exact ⟨z, mem_product.mpr ⟨(mem_near ..).mpr (.inr ⟨hz, ht⟩), mem_univ _⟩, r⟩

private theorem pin_eq (hn : k < n) (hr : T k x y) (ht : T n x' y')
    (he : ((x', t), j) ∈ terminalNear U.G.C Δ Y ((x, s), i))
    (hf : ((y', t), j) ∈ terminalNear V.G.C Δ Y ((y, s), i)) :
    U.pins _ ⟨_, he⟩ = V.pins _ ⟨_, hf⟩ :=
  U.chart.treePin_eq V.chart (p.maps hn hr) (p.symm.maps hn hr)
    U.hΔ U.deg V.deg s i _ _ (Prod.ext (p.labels hn hr ht) rfl)

theorem move_link (R : Rotor F Y w) (mode : Bool) (hm : mode = true → full = true)
    {i j : Child.Part R Δ (h - a)} (hn : k + 4 ≤ n) (hr : T k x y)
    (hx : PartLink U R mode x i x' j) :
    ∃ y', PartLink V R mode y i y' j ∧ T (k + 1) x' y' := by
  have hk : k < n := by omega
  have hw : T (k + 1) x y := p.widen (by omega) hr
  cases hx with
  | rotor s r t he => exact ⟨y, .rotor _ _ _ _ he, hw⟩
  | enter s i => exact ⟨y, .enter _ _ _, hw⟩
  | leave s i => exact ⟨y, .leave _ _ _, hw⟩
  | tree s i b c he => exact ⟨y, .tree _ _ _ _ _ he, hw⟩
  | peer s i z t j he =>
    have hp := p.peer (by omega) hr s i
    rw [he] at hp
    exact ⟨_, .peer _ _ _ _ _ _ (Prod.ext (Prod.ext rfl hp.2.1.symm) hp.2.2.symm), hp.1⟩
  | bridge s i z t j he =>
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr (fun _ h => p.neighbor hk hr h) he
    have hf := p.pin_eq hk hr (p.widen hk hz) he hb
    have hg := p.pin_eq (by omega) hz (p.widen hk.le hr)
      (U.switch.sym _ _ he) (V.switch.sym _ _ hb)
    rw [hf, hg]
    exact ⟨b, .bridge _ _ _ _ _ _ hb, hz⟩
  | tether s i z t j ha he =>
    have hh := hm ha
    subst full
    have hc (v) (hv : v ∈ U.G.N x) : ∃ b ∈ V.G.N y, T (k + 1) v b := by
      obtain ⟨q, hq, _⟩ := (P.links _ _).mp hv
      have hb := hq ▸ p.next hr q
      exact ⟨_, (p.links hk hr (p.widen hk hb)).mp hv, hb⟩
    obtain ⟨b, hb, hz⟩ := p.move_terminal hr hc he
    exact ⟨b, .tether _ _ _ _ _ _ ha hb, hz⟩

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ}
  {B' c : ℝ} [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

omit [NeZero Y] [NeZero w] in
private theorem part_parent (full : Bool) {v z : U.G.V} {i j : (Child.Part R Δ (h - a))}
    (e : PartLink U R full v i z j) : z ∈ insert v (U.adj full v) := by
  have sub (v : U.G.V) : insert v (U.G.C v) ⊆ insert v (U.adj full v) := by
    cases full
    · exact subset_rfl
    · exact insert_subset_insert _ (U.G.sub v)
  cases e with
  | rotor | enter | leave | tree => exact mem_insert_self ..
  | peer s i z t j he =>
    have ht := U.peer_host v s i
    rw [he] at ht
    exact sub _ ht
  | bridge s i z t j he =>
    exact sub _ (Chart.near_host (mem_product.mp he).1)
  | tether s i z t j hm he =>
    subst full
    exact Chart.near_host (mem_product.mp he).1

theorem parent_mem (fits : U.Fits R c) (full : Bool) {x y : (U.graph R fits).V}
    (he : y ∈ U.neighbors R fits full x) :
    (U.parts R fits y).1 ∈ insert (U.parts R fits x).1 (U.adj full (U.parts R fits x).1) :=
  part_parent U R full (part_link U R fits full he)

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {k n : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}

theorem Preview.adjacent (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    (mode : Bool) (hm : mode = true → full = true) {x x' : (U.graph R fu).V} {y : (V.graph R fv).V}
    (hn : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2) (hx : x' ∈ U.neighbors R fu mode x) :
    ∃ y' ∈ V.neighbors R fv mode y, T (k + 1) (U.parts R fu x').1 (V.parts R fv y').1 ∧
      (U.parts R fu x').2 = (V.parts R fv y').2 := by
  obtain ⟨z, ha, hz⟩ := p.move_link R mode hm hn hr (part_link U R fu mode hx)
  rw [he] at ha
  have hh := link_part V R fv mode ha
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at hh
  refine ⟨_, hh, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨hz, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

private def coord (x y : (U.graph R fits).V) :=
  (U.chart.label (U.parts R fits x).1 (U.parts R fits y).1, (U.parts R fits y).2)

private def candidates (mode : Bool) (x : (U.graph R fits).V) :=
  ((U.neighbors R fits mode x).image (U.coord R fits x)).erase (U.coord R fits x x)

private theorem card_candidates (mode : Bool) (x : (U.graph R fits).V) :
    (U.candidates R fits mode x).card < 2 ^ (Child.width D Y mode) := by
  refine lt_of_le_of_lt (card_erase_le.trans card_image_le) ?_
  cases mode
  · exact Nat.lt_succ_of_le ((U.result R fits).core_degree x)
  · have hd := (U.result R fits).full_degree x
    have ht := Nat.le_pow_clog (by decide : 1 < 2) (4 + terminalWidth D Y)
    change ((U.result R fits).full x).card < 2 ^ Nat.clog 2 (4 + terminalWidth D Y)
    omega

private def number {A : Type} (s : Finset A) (x : A) : ℕ :=
  if hp : x ∈ s then (s.equivFin ⟨x, hp⟩).val + 1 else 0

private theorem number_le {A : Type} (s : Finset A) (x : A) : number s x ≤ s.card := by
  unfold number
  split
  · exact (s.equivFin _).isLt
  · exact Nat.zero_le _

private theorem number_inj {A : Type} (s : Finset A) (x : A) :
    Set.InjOn (number s) (insert x (s : Set A)) := by
  intro i hi j hj he
  unfold number at he
  split at he <;> split at he
  · exact congrArg Subtype.val (s.equivFin.injective (Fin.ext (Nat.add_right_cancel he)))
  · omega
  · omega
  · rename_i h₁ h₂
    exact (hi.resolve_right h₁).trans (hj.resolve_right h₂).symm

def index (full : Bool) (x y : (U.graph R fits).V) : B (Child.width D Y full) :=
  ⟨number (U.candidates R fits full x) (U.coord R fits x y),
    (number_le ..).trans_lt (U.card_candidates R fits full x)⟩

theorem index_self (full : Bool) (x : (U.graph R fits).V) : U.index R fits full x x = 0 := by
  apply Fin.ext
  simp [index, number, candidates]

theorem index_inj (full : Bool) (P : U.Reading full) (x : (U.graph R fits).V) :
    Set.InjOn (U.index R fits full x) (↑(insert x (U.neighbors R fits full x))) := by
  let f := U.coord R fits x
  let A := U.candidates R fits full x
  let base := (U.parts R fits x).1
  have info (i : (U.graph R fits).V) (hi : i ∈ insert x (U.neighbors R fits full x)) :
      f i ∈ insert (f x) (A : Set _) ∧
        (f i).1.elim base (U.post.nav base) = (U.parts R fits i).1 := by
    have hm : (U.parts R fits i).1 ∈ insert base (U.adj full base) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert_self ..
      · exact U.parent_mem R fits full hi
    refine ⟨?_, ?_⟩
    · by_cases he : f i = f x
      · exact .inl he
      · have hi' := (mem_insert.mp hi).resolve_left (mt (congrArg f) he)
        exact .inr (mem_erase.mpr ⟨he, mem_image_of_mem _ hi'⟩)
    · change (U.chart.label base _).elim base _ = _
      rw [P.chart]
      refine label_spec _ ((mem_insert.mp hm).imp_right (fun h => ?_))
      obtain ⟨j, hj, _⟩ := (P.links _ _).mp h
      exact ⟨j, hj⟩
  intro i hi j hj he
  obtain ⟨hi, di⟩ := info i hi
  obtain ⟨hj, dj⟩ := info j hj
  have hh : f i = f j := number_inj A (f x) hi hj (congrArg Fin.val he)
  apply (U.parts R fits).injective
  exact Prod.ext (di.symm.trans (hh ▸ dj)) (congrArg (fun t => t.2) hh)

namespace Preview

variable {U} {V : Setup S h u a Δ D Y w B'} {full : Bool} {n k : ℕ}
    {P : U.Reading full} {Q : V.Reading full} {T : Relation U V} (p : Preview P Q T n)
    (R : Rotor F Y w) (fu : U.Fits R c) (fv : V.Fits R c)
    {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V}
    (hk : k + 4 ≤ n) (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
    (he : (U.parts R fu x).2 = (V.parts R fv y).2)
    (hr' : T n (U.parts R fu x').1 (V.parts R fv y').1)
    (he' : (U.parts R fu x').2 = (V.parts R fv y').2)

include p hk hr he hr' he'

private theorem neighbor_forward (mode : Bool) (hm : mode = true → full = true)
    (hx : x' ∈ U.neighbors R fu mode x) : y' ∈ V.neighbors R fv mode y := by
  obtain ⟨z, hz, ht, heq⟩ := p.adjacent R fu fv mode hm hk hr he hx
  have same : z = y' := (V.parts R fv).injective (Prod.ext
    ((p.same (p.widen (by omega) ht) hr').mp rfl) (heq.symm.trans he'))
  rwa [same] at hz

theorem neighbors_iff (mode : Bool) (hm : mode = true → full = true) :
    x' ∈ U.neighbors R fu mode x ↔ y' ∈ V.neighbors R fv mode y :=
  ⟨p.neighbor_forward R fu fv hk hr he hr' he' mode hm,
   p.symm.neighbor_forward R fv fu hk hr he.symm hr' he'.symm mode hm⟩

omit he in
private theorem same_coord : U.coord R fu x x' = V.coord R fv y y' :=
  Prod.ext (p.labels (by omega) hr hr') he'

omit hr' he' in
private theorem image_sub :
    (U.neighbors R fu full x).image (U.coord R fu x) ⊆
      (V.neighbors R fv full y).image (V.coord R fv y) := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, ht, heq⟩ := p.adjacent R fu fv full id hk hr he hz
  exact mem_image.mpr ⟨b, hb, (p.same_coord R fu fv hk hr (p.widen (by omega) ht) heq).symm⟩

theorem idx_match : U.index R fu full x x' = V.index R fv full y y' := by
  have hset := subset_antisymm (p.image_sub R fu fv hk hr he)
    (p.symm.image_sub R fv fu hk hr he.symm)
  have self := p.same_coord R fu fv hk hr (p.widen (by omega) hr) he
  have eq := p.same_coord R fu fv hk hr hr' he'
  apply Fin.ext
  change number (U.candidates R fu full x) _ = number (V.candidates R fv full y) _
  unfold candidates
  rw [self, hset, eq]

end Preview
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F)

abbrev graph := Format.pair (Neighborhood.Rows D.scheme.m D.scheme.d)
  (.vec D.scheme.m (.pair (.pair .bit .bit) (Group.Flags D.scheme.d)))

def header (r : D.format.obj) : (graph D).obj :=
  (D.nav r, fun v => ((D.live r v, D.frozen r v), D.flags r v))

abbrev body := Format.vec D.scheme.m (.vec D.scheme.h (output A D))

def assemble (r : (Format.pair (graph D) (body A D)).obj) : (whole A D).obj :=
  ((fun v => (r.1.1 v, fun j => (r.2 v j).1.1),
    fun v => ((r.1.2 v).1, (r.1.2 v).2, fun j => (r.2 v j).1.2)),
    fun v j => (r.2 v j).2)

theorem assemble_part (x : (whole A D).obj) :
    assemble A D (header D x.1, part A D x) = x := rfl

def assembleCost := (Format.pair (graph D) (body A D)).width + 2 * (whole A D).width

theorem assemble_net [Field F] :
    Circuit F (.pair (graph D) (body A D)) (whole A D) (assemble A D) (assembleCost A D) := by
  let idx : (whole A D).pins → (Format.pair (graph D) (body A D)).pins
    | .inl (.inl (v, .inl j)) => .inl (.inl (v, j))
    | .inl (.inl (v, .inr (b, j))) => .inr (v, b, .inl (.inl j))
    | .inl (.inr (v, .inl j)) => .inl (.inr (v, .inl j))
    | .inl (.inr (v, .inr (.inl j))) => .inl (.inr (v, .inr j))
    | .inl (.inr (v, .inr (.inr (b, j)))) => .inr (v, b, .inl (.inr j))
    | .inr (v, b, j) => .inr (v, b, .inr j)
  apply Circuit.project idx
  rintro _ ((⟨v, j|⟨b, j⟩⟩|⟨v, j|j|⟨b, j⟩⟩)|⟨v, b, j⟩) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)

private def split (x : ((pair A k)).obj) : ((Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m))).obj :=
  (x.2.1, fun v i => ((x.1.1 v).2 i, A.counter x.1 v i))

private def join (x : (Format.pair (pair A k) (Mixing.Groups A.scheme.h a (data A) A.scheme.m)).obj) : ((bank A a k)).obj :=
  fun v => (A.nav x.1.1 v, fun i => (x.1.2.2 v, A.flags x.1.1 v, x.2 v i))

def packetCost := 10 * ((pair A k)).width + 2 * ((Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m))).width + ((Mixing.Groups A.scheme.h a (data A) A.scheme.m)).width + 2 * ((bank A a k)).width + Mixing.applyCost A.scheme.h (data A) A.scheme.m

variable [Field F]

private theorem split_net : Circuit F (pair A k) (Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m)) (split A k) (((pair A k)).width + 2 * ((Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m))).width) := by
  let idx : ((Format.pair (Format.addr A.scheme.h) (Mixing.Data A.scheme.h (data A) A.scheme.m))).pins → ((pair A k)).pins
    | .inl j => .inr (.inl j)
    | .inr (v, i, .inl j) => .inl (.inl (v, .inr (i, j)))
    | .inr (v, i, .inr j) => .inl (.inr (v, .inr (.inr (i, j))))
  exact Circuit.project idx (by rintro _ (j|⟨v, i, j|j⟩) <;> rfl)

private theorem join_net : Circuit F (.pair (pair A k) (Mixing.Groups A.scheme.h a (data A) A.scheme.m)) (bank A a k) (join A a k) ((Format.pair (pair A k) (Mixing.Groups A.scheme.h a (data A) A.scheme.m)).width + 2 * ((bank A a k)).width) := by
  let idx : ((bank A a k)).pins → (Format.pair (pair A k) (Mixing.Groups A.scheme.h a (data A) A.scheme.m)).pins
    | (v, .inl j) => .inl (.inl (.inl (v, .inl j)))
    | (v, .inr (_, .inl j)) => .inl (.inr (.inr (v, j)))
    | (v, .inr (_, .inr (.inl j))) => .inl (.inl (.inr (v, .inr (.inl j))))
    | (v, .inr (i, .inr (.inr j))) => .inr (v, i, j)
  exact Circuit.project idx (by rintro _ ⟨v, j|⟨i, j|j|j⟩⟩ <;> rfl)

theorem packet_net : Circuit F (pair A k) (bank A a k) (packet A a k ha) (packetCost A a k) := by
  have mix := (split_net A k).comp (Mixing.apply_mixer A.scheme.h a ha (data A) A.scheme.m)
  have net := ((Circuit.id F (pair A k)).pair mix).comp (join_net A a k)
  exact net.mono (by rw [packetCost, Format.width_pair (pair A k) (Mixing.Groups A.scheme.h a (data A) A.scheme.m)]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)

theorem old_start (e : U.G.E) :
    U.oldPlace R fit e false = (U.Z.group (U.G.ix e), U.stop R e 0) := by
  unfold stop
  rw [Detour.Switch.path_zero]
  rfl

theorem old_end (e : U.G.E) :
    U.oldPlace R fit e true = (U.Z.group (U.G.ix e), U.stop R e (Detour.steps (terminalWidth Δ Y))) := by
  unfold stop
  rw [Detour.Switch.path_last]
  rfl

variable {U V R fit} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y) {e : U.Z.Exceptional} {f : V.Z.Exceptional}

include al in
theorem Alignment.joins (i : Fin ((Detour.steps (terminalWidth Δ Y)) + 1))
    (he : (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc))
    (hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc))
    (hn : ∀ b, endName U.post e.val b = endName V.post f.val b) :
    U.joins R x i e ↔ V.joins R y i f := by
  have wire (j : Fin (Detour.steps (terminalWidth Δ Y))) (b : Bool) (hj : step j.val b = i.val) :
      x (.inr (.inr (j, e))) = y (.inr (.inr (j, f))) := by
    apply al.wire _ _ b
    · rw [detour_place, hj]; exact he
    · rw [detour_place, hj]; exact hf
    · simp only [rawKey, hn]
  unfold Setup.joins Rule.through
  apply Iff.of_eq
  apply congrArg₂ Eq
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact al.old _ _ false ((U.old_start R fit e.val).trans he) ((V.old_start R fit' f.val).trans hf) (hn false)
    | succ j =>
      simp only [Fin.cons_succ]
      exact wire j true rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact al.old _ _ true ((U.old_end R fit e.val).trans he) ((V.old_end R fit' f.val).trans hf) (hn true)
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact wire j false rfl

variable {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include al p hk hr

private theorem pull_detours (hy : V.detours R σ z loc y) : U.detours R σ v loc x := by
  intro i e he
  let t := Detour.Switch.side (terminalWidth Δ Y) i.val
  have hv : Scheme.side U.G e.val t = v := (U.stop_side R e.val i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).1
  obtain ⟨g, hg, r⟩ := p.unit_pair (k := k) (by omega) e.val t z (Prod.mk.inj he).1 (hv ▸ hr)
  let f : V.Z.Exceptional := ⟨g, mt r.good.mpr e.property⟩
  have hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc) :=
    Prod.ext (r.group' p) (Prod.ext ((V.stop_side R g i).trans hg)
      ((r.stop p (by omega) R i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).2))
  exact (al.joins i he hf r.name).mpr (hy i f hf)

theorem Alignment.detours : U.detours R σ v loc x ↔ V.detours R σ z loc y :=
  ⟨pull_detours al.symm p.symm hk hr, pull_detours al p hk hr⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {q : Schedule.Address h} {t : R.Hardware}

theorem old_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root false (U.delivery.inputAt (v, q) e) = t) :
    U.oldPlace R fit e.val.1.val e.val.2 = (σ, v, loc) := by
  rw [old_place, e.property, U.end_root]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl (he ▸ hs.2))

theorem direct_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root true (U.delivery.outputAt (v, q) e) = t) :
    U.rawPlace R fit (.inl (.inr e.val.1)) e.val.2 = (σ, v, loc) := by
  have aux {x : Site U.G.V h} (p : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
      U.delivery.outputAt x p = (U.delivery.plug p.val.1 p.val.2).2 := by
    obtain ⟨⟨j, b⟩, rfl⟩ := p
    rfl
  rw [direct_place, e.property, U.end_root, ← aux e, he]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl hs.2)

theorem inside_selected (e : U.delivery.LocalWires R (v, q)) (b : Bool) (hs : selected R σ loc q t)
    (he : cond b (U.localSupply R (v, q) e).2 (U.localSupply R (v, q) e).1 = t) :
    U.rawPlace R fit (.inl (.inl ⟨(v, q), e⟩)) b = (σ, v, loc) := by
  rw [local_place]
  unfold localSupply at he
  rw [he]
  exact Prod.ext hs.1 (Prod.ext rfl hs.2)

variable {U V R}

structure Program (v : U.G.V) (z : V.G.V) (q : Schedule.Address h)
    (e : U.End v q ≃ V.End z q) : Prop where
  side : ∀ i, i.val.2 = (e i).val.2
  name : ∀ i, endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2
  input : ∀ i, U.delivery.inputAt (v, q) i = V.delivery.inputAt (z, q) (e i)
  output : ∀ i, U.delivery.outputAt (v, q) i = V.delivery.outputAt (z, q) (e i)
  layers : U.delivery.layers (v, q) = V.delivery.layers (z, q)
  lane : ∀ i, ((U.delivery.lane (v, q) i).1.cast layers, (U.delivery.lane (v, q) i).2) =
    V.delivery.lane (z, q) (e i)
  config : ∀ j, U.delivery.config (v, q) j = V.delivery.config (z, q) (j.cast layers)

theorem Agree.program (p : Agree U V σ v z) (hq : Site.group a (v, q) = σ) :
    ∃ e, Program (U := U) (V := V) v z q e := by
  obtain ⟨m, e, hm⟩ := p.matching hq
  have name (i : U.End v q) :
      endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2 := (hm.contact i).symm
  have he (i : U.End v q) : i.val.2 = (e i).val.2 ∧
      Related U V v z i.val.2 i.val.1.val (e i).val.1.val := by
    obtain ⟨j, hj, hr⟩ := p.end_map hq i
    have eq : j = e i := endName_inj V.post V.hu V.Z (z, q) (by
      change endName V.post j.val.1.val j.val.2 = _
      rw [← hj, ← hr.name]
      exact name i)
    subst j
    exact ⟨hj, hr⟩
  refine ⟨e, fun i => (he i).1, name, fun i => p.input hq (he i).2.ix, fun i => (hm.output i).symm, p.layers hq, ?_,
    fun j => p.config hq _ _ rfl⟩
  intro i
  obtain ⟨hl, ht⟩ := Prod.mk.inj (p.lane hq (he i).1 (he i).2)
  exact Prod.ext (Fin.ext hl) ht

theorem Program.wire {e : U.End v q ≃ V.End z q} (p : Program v z q e) (R : Rotor F Y w)
    (i : U.delivery.LocalWires R (v, q)) :
    U.localKey R (v, q) i = V.localKey R (z, q) (R.supplyMap e p.layers i) ∧
    U.localSupply R (v, q) i = V.localSupply R (z, q) (R.supplyMap e p.layers i) := by
  have hl (i : U.End v q) := (Prod.mk.inj (p.lane i)).2
  rcases i with ⟨j, b⟩|⟨j, b⟩|⟨j, b⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inl,
      Rotor.pathEdge, p.input, hl, and_self]
  · exact ⟨rfl, rfl⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inr,
      Rotor.pathEdge, p.output, hl, and_self]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y)

private theorem pair_read {T : Type} (f : T × Bool → Bool) (i : T) (b : Bool) :
    (if b then f (i, true) else f (i, false)) = f (i, b) := by cases b <;> rfl

variable (U R) (q : Schedule.Address h)

private def rotorIn (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  if i.val.2 then x (.inl (i.val.1.val, true)) else x (.inl (i.val.1.val, false))

private def rotorOut (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  x (.inr (.inl (.inr i.val.1)))

private def rotorRead (v : U.G.V) (x : U.Value R) (i : U.delivery.LocalWires R (v, q)) :=
  x (.inr (.inl (.inl ⟨(v, q), i⟩)))

local instance {V : Type} {h : ℕ} : DecidableEq (Site V h) := Classical.decEq _

local instance {A : Type} [Fintype A] {n : ℕ} : Fintype (R.Supply A n) := inferInstance

private theorem rotor_eval (v : U.G.V) (x : U.Value R) (t : R.Hardware) :
    U.rotorWeight R x ((v, q), t) =
    (R.deployRule (U.delivery.inputAt (v, q)) (U.delivery.outputAt (v, q))
      (U.delivery.config (v, q)) (U.delivery.lane (v, q)) (U.delivery.input (v, q)) (U.delivery.routes (v, q))).entry () t
      (U.rotorIn R q v x) (U.rotorOut R q v x) (U.rotorRead R q v x) := by
  unfold rotorWeight rotorIn rotorOut rotorRead
  rw [Delivery.deploy_entry]

variable {U R q} {t : R.Hardware} {e : U.End v q ≃ V.End z q}
  (prog : Program v z q e) (hs : selected R σ loc q t)

include al prog hs in
private theorem input_eq (i : U.End v q) (hi : R.root false (U.delivery.inputAt (v, q) i) = t) :
    U.rotorIn R q v x i = V.rotorIn R q z y (e i) := by
  unfold rotorIn
  have h := U.old_selected R fit i hs hi
  have h' := V.old_selected R fit' (e i) hs ((congrArg (R.root false) (prog.input i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  have eq := al.old _ _ _ h h' hn
  have a := pair_read (x ∘ Sum.inl) i.val.1.val i.val.2
  have b := pair_read (y ∘ Sum.inl) (e i).val.1.val (e i).val.2
  rw [prog.side i] at eq
  rw [prog.side i] at a
  simp only [prog.side i]
  exact a.trans (eq.trans b.symm)

include al prog hs in
private theorem output_eq (i : U.End v q) (hi : R.root true (U.delivery.outputAt (v, q) i) = t) :
    U.rotorOut R q v x i = V.rotorOut R q z y (e i) := by
  have h := U.direct_selected R fit i hs hi
  have h' := V.direct_selected R fit' (e i) hs ((congrArg (R.root true) (prog.output i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  exact al.wire _ _ _ h h' (congrArg RawId.direct hn)

include al prog hs in
private theorem inside_eq (i : U.delivery.LocalWires R (v, q))
    (hi : (U.localSupply R (v, q) i).1 = t ∨ (U.localSupply R (v, q) i).2 = t) :
    U.rotorRead R q v x i = V.rotorRead R q z y (R.supplyMap e prog.layers i) := by
  obtain ⟨hkey, heq⟩ := prog.wire R i
  have hs' : ∃ b : Bool, cond b (U.localSupply R (v, q) i).2 (U.localSupply R (v, q) i).1 = t :=
    hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, hb⟩ := hs'
  exact al.wire _ _ _ (U.inside_selected R fit i b hs hb)
    (V.inside_selected R fit' (R.supplyMap e prog.layers i) b hs (heq ▸ hb)) hkey

include al in
theorem Alignment.rotor (p : Agree U V σ v z) {q : Schedule.Address h} {t : R.Hardware}
    (hs : selected R σ loc q t) :
    U.rotorWeight R x ((v, q), t) = V.rotorWeight R y ((z, q), t) := by
  obtain ⟨e, prog⟩ := p.program (q := q) hs.1
  rw [rotor_eval, rotor_eval]
  exact R.deploy_map _ _ _ _ _ _ _ _ _ _ _ _ e prog.layers prog.input prog.output
    prog.lane prog.config t _ _ _ _ _ _
    (input_eq al prog hs) (output_eq al prog hs) (inside_eq al prog hs)

include al in
theorem Alignment.main (p : Agree U V σ v z) :
    U.mainValue R σ v loc x = V.mainValue R σ z loc y := by
  unfold mainValue
  refine prod_congr rfl fun q _ => prod_congr rfl fun t _ => ?_
  split
  · exact al.rotor p ‹_›
  · rfl

include al in
theorem Alignment.value {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n)
    (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z) :
    U.valueAt R fit σ v loc x = V.valueAt R fit' σ z loc y := by
  simp only [value_eq, al.main (p.toSurvey.agree (by omega) hr), al.detours p hk hr]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c c' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'}
  (R : Rotor F Y w) (fit : U.Fits R c) (fit' : V.Fits R c')
  (Q : Relation U V) (σ : Cell a) (k : ℕ)

inductive RawMode : U.Raw R → V.Raw R → Prop
  | inside (x : Schedule.Address h) (v z)
      (e : U.delivery.LocalWires R (v, x)) (f : V.delivery.LocalWires R (z, x)) :
      RawMode (.inl (.inl ⟨(v, x), e⟩)) (.inl (.inl ⟨(z, x), f⟩))
  | direct (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
      RawMode (.inl (.inr e)) (.inl (.inr f))
  | detour (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
      (r : UnitPair Q σ k e.val f.val) : RawMode (.inr (j, e)) (.inr (j, f))

structure RawPair (e : U.Raw R) (f : V.Raw R) : Prop where
  mode : RawMode R Q σ k e f
  key : ∀ t, U.rawKey R e t = V.rawKey R f t
  group : ∀ t, (U.rawPlace R fit e t).1 = σ
  group' : ∀ t, (V.rawPlace R fit' f t).1 = σ
  host : ∀ t, Q k (U.rawPlace R fit e t).2.1 (V.rawPlace R fit' f t).2.1
  coord : ∀ t, (U.rawPlace R fit e t).2.2 = (V.rawPlace R fit' f t).2.2

variable {Q σ k} {n : ℕ} (p : Region U V σ Q n)

include p in
theorem RawPair.direct (hk : k + (h - a) + 2 ≤ n)
    (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inl (.inr e)) (.inl (.inr f)) := by
  refine ⟨.direct _ _ r, fun t => congrArg RawId.direct (r.name t), ?_, ?_, ?_, ?_⟩
  · intro t; rw [direct_place]; exact r.group
  · intro t; rw [direct_place]; exact r.group' p
  · intro t; rw [direct_place, direct_place]; exact r.hosts t
  · intro t
    rw [direct_place, direct_place]
    exact congrArg Sum.inl (Prod.ext (r.drop p hk t)
      (congrArg (R.root true) (r.plug p hk e.property f.property t)))

include p in
theorem RawPair.detour (hk : k + (h - a) + 2 ≤ n)
    (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
    (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inr (j, e)) (.inr (j, f)) := by
  refine ⟨.detour _ _ _ r, fun t => congrArg (RawId.detour j.val) (r.name _), ?_, ?_, ?_, ?_⟩
  · intro t; rw [detour_place]; exact r.group
  · intro t; rw [detour_place]; exact r.group' p
  · intro t; simp only [detour_place, stop_side]; exact r.hosts _
  · intro t; rw [detour_place, detour_place]; exact r.stop p hk R _

include p in

theorem Region.raw (hk : k + (h - a) + 3 ≤ n) (e : U.Raw R) (t : Bool) (z : V.G.V)
    (hg : (U.rawPlace R fit e t).1 = σ) (hv : Q k (U.rawPlace R fit e t).2.1 z) :
    ∃ f, (V.rawPlace R fit' f t).2.1 = z ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  rcases e with (⟨⟨v, x⟩, b⟩|j)|⟨i, j⟩
  · simp only [local_place] at hg hv
    obtain ⟨d, hd, hl⟩ := (p.toSurvey.agree (by omega) hv).local_wire hg R b
    refine ⟨.inl (.inl ⟨(z, x), d⟩), by rw [local_place], .inside .., fun _ => hd, ?_, ?_, ?_, ?_⟩
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place, local_place]; exact p.widen (by omega) hv
    · intro t
      simp only [local_place]
      unfold localSupply at hl
      rw [hl]
      rfl
  · simp only [direct_place] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val t z hg hv
    let g := Subtype.mk f (hr.good.mp j.2)
    exact ⟨.inl (.inr g), by rw [direct_place]; exact hf,
      RawPair.direct R fit fit' p (by omega) j g hr⟩
  · simp only [detour_place, stop_side] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val _ z hg hv
    let g : V.Z.Exceptional := ⟨f, mt hr.good.mpr j.2⟩
    exact ⟨.inr (i, g), by simp only [detour_place, stop_side]; exact hf,
      RawPair.detour R fit fit' p (by omega) i j g hr⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev At := Cell a × (U.result R fit).vertex
abbrev station (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  (U.place R fit).symm (σ, v, loc)

inductive PortId (R : Rotor F Y w) (h : ℕ) where
  | border (b : Cell h) (j : ℕ)
  | demand (t : Bool) (name : ℕ)
  | line (visible t : Bool) (id : RawId R h)

variable (v : U.At R fit)

def portKey : Reset.Port U.post (U.result R fit) v → PortId R h
  | .inl ⟨.inl q, _⟩ => .border (U.G.units.place q.val.1).2 q.val.2.val
  | .inl ⟨.inr (e, t), _⟩ => .line true t (U.rawKey R e.val t)
  | .inr ⟨.inl e, _⟩ => .demand false (endName U.post e false)
  | .inr ⟨.inr (.inl e), _⟩ => .demand true (endName U.post e true)
  | .inr ⟨.inr (.inr e), _⟩ => .line false false (U.rawKey R e false)

theorem exterior_key (j : U.post.toPresentation.BorderSpan) (hj) :
    U.portKey R fit v (exterior U.post (U.result R fit) v j hj) =
      .border (U.G.units.place j.val.1).2 j.val.2.val := rfl

theorem demand_key (e : U.G.E) (t : Bool) (he) :
    U.portKey R fit v (demand U.post (U.result R fit) v e t he) = .demand t (endName U.post e t) := by
  cases t <;> rfl

theorem supply_key (e : U.Raw R) (t : Bool) (he) :
    U.portKey R fit v (supply U.post (U.result R fit) v e t he) =
      if (((U.result R fit)).supply e).1 = (((U.result R fit)).supply e).2 then .line false false (U.rawKey R e false)
      else .line true t (U.rawKey R e t) := by
  unfold supply
  split <;> rfl

theorem supply_place (e : U.Raw R) (t : Bool) :
    U.place R fit (supplySite (U.result R fit) e t) = U.rawPlace R fit e t := rfl

theorem demand_place (e : U.G.E) (t : Bool) :
    U.place R fit (demandSite (U.result R fit) e t) = U.oldPlace R fit e t := by rw [oldPlace, point_eq]

theorem owner_place (p : U.G.V × Cell h) :
    U.place R fit (((U.result R fit)).owner p) = (U.Z.group p.2, p.1,
      .inl (((U.Z.leaf p).drop a).2, R.root false (U.delivery.terminal p))) := rfl

private theorem unique_border {j k : U.post.toPresentation.BorderSpan}
    (he : ((U.result R fit)).owner (U.G.units.place j.val.1) = ((U.result R fit)).owner (U.G.units.place k.val.1))
    (hb : (U.G.units.place j.val.1).2 = (U.G.units.place k.val.1).2) (hs : j.val.2.val = k.val.2.val) :
    j = k := by
  have hp := congrArg (U.place R fit) he
  rw [owner_place, owner_place] at hp
  have hplace : U.G.units.place j.val.1 = U.G.units.place k.val.1 :=
    Prod.ext (congrArg (fun p => p.2.1) hp) hb
  apply Subtype.ext
  refine Prod.ext ?_ (Fin.ext hs)
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, hplace]

private theorem unique_demand {e f : U.G.E} (t : Bool)
    (he : demandSite (U.result R fit) e t = demandSite (U.result R fit) f t) (hh : endName U.post e t = endName U.post f t) : e = f := by
  apply U.end_inj_at _ hh
  have hp := congrArg (U.place R fit) he
  simp only [demand_place, old_place] at hp
  exact congrArg (fun p => p.2.1) hp

theorem portKey_injective : Function.Injective (U.portKey R fit v) := by
  rintro (⟨j|⟨e, t⟩, he⟩ | ⟨e|e|e, he⟩) (⟨k|⟨f, b⟩, hf⟩ | ⟨f|f|f, hf⟩) hh <;>
    simp [portKey] at hh
  · have : j = k := unique_border U R fit (he.trans hf.symm) hh.1 hh.2
    subst k; rfl
  · obtain ⟨rfl, hk⟩ := hh
    have hp : U.rawPlace R fit e.val t = U.rawPlace R fit f.val t :=
      congrArg (U.place R fit) (he.trans hf.symm)
    have : e = f := Subtype.ext (U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hk)
    subst f; rfl
  · have : e = f := unique_demand U R fit false (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have : e = f := unique_demand U R fit true (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have hp : U.rawPlace R fit e false = U.rawPlace R fit f false :=
      congrArg (fun p => U.place R fit p.1) (he.trans hf.symm)
    have : e = f := U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hh
    subst f; rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n : ℕ} {t : Bool}

theorem RawPair.loop {e : U.Raw R} {f : V.Raw R} (r : RawPair R fit fit' Q σ k e f)
    (p : Region U V σ Q n) (hk : k ≤ n) :
    ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 ↔
      ((V.result R fit').supply f).1 = ((V.result R fit').supply f).2 := by
  have eqn : U.rawPlace R fit e false = U.rawPlace R fit e true ↔
      V.rawPlace R fit' f false = V.rawPlace R fit' f true := by
    have ha := p.same (p.widen hk (r.host false)) (p.widen hk (r.host true))
    simp only [Prod.ext_iff, r.group, r.group', r.coord, ha]
  simpa only [rawPlace, Bool.cond_false, Bool.cond_true, Equiv.apply_eq_iff_eq] using eqn

theorem old_at {e : U.G.E} : demandSite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.oldPlace R fit e t = (σ, v, loc) := by
  rw [station, Equiv.eq_symm_apply, demand_place]

theorem raw_at {e : U.Raw R} : supplySite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.rawPlace R fit e t = (σ, v, loc) := (U.place R fit).eq_symm_apply

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include p hk hr

theorem Region.old_here {e : U.G.E} (he : U.oldPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.oldPlace R fit' f t = (σ, z, loc) ∧ UnitPair Q σ (k + 1) e f := by
  simp only [old_place, Prod.mk.injEq] at he
  obtain ⟨f, hf, r⟩ := p.unit_pair (by omega) e t z he.1 (he.2.1 ▸ hr)
  refine ⟨f, ?_, r⟩
  simp only [old_place, Prod.mk.injEq]
  refine ⟨r.group' p, hf, ?_⟩
  rw [← he.2.2]
  exact congrArg Sum.inl (Prod.ext (r.drop p (by omega) t).symm
    (congrArg (R.root false) (r.terminal p (by omega) t).symm))

theorem Region.raw_here {e : U.Raw R} (he : U.rawPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.rawPlace R fit' f t = (σ, z, loc) ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨f, hf, r⟩ := p.raw R fit fit' hk e t z (by rw [he]) (by rwa [he])
  exact ⟨f, Prod.ext (r.group' t) (Prod.ext hf ((r.coord t).symm.trans (by rw [he]))), r⟩

theorem Region.raw_pair {e : U.Raw R} {f : V.Raw R}
    (he : U.rawPlace R fit e t = (σ, v, loc)) (hf : V.rawPlace R fit' f t = (σ, z, loc))
    (hn : U.rawKey R e t = V.rawKey R f t) : RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨j, hj, r⟩ := p.raw_here (fit' := fit') hk hr he
  have : j = f := V.raw_inj R fit' (by rw [hj, hf]) ((r.key t).symm.trans hn)
  rwa [this] at r

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Spectral.Packet Classical

namespace Delivery
variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_simple : (d.deployRule R).Simple := by
  unfold deployRule
  apply Rule.Simple.join_outputs
  apply Rule.Simple.select
  apply Rule.Simple.place
  apply Rule.Simple.parallel
  intro x
  exact R.deploy_simple _ _ _ _ _ _

end Delivery

namespace Schedule
variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
  {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
  {l : V → Cell h → ℝ} {u g ε : ℝ}
  (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
  (D : Z.Dispatch o w) (R : Rotor F Y w)
  (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
  (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

theorem rule_simple : (Z.rule D R sw ok).Simple := by
  unfold rule
  apply Rule.Simple.partition
  · apply Rule.Simple.congr
    · exact (D.deploy_simple R).place _
    · rfl
  · apply Rule.Simple.place
    unfold Detour.Switch.rule
    apply Rule.Simple.congr
    · exact Rule.path_simple _ _
    · rfl

end Schedule
end OAI.LinearAlgebra.MatrixExponent.Packing

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem result_simple (fits : U.Fits R c) : (U.result R fits).rule.Simple :=
  U.Z.rule_simple U.delivery R _ _

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {m d h' e ℓ cap : ℕ} {len : B ℓ → ℕ} {decode : B cap → (B e → ℕ → Bool) → F}

variable (A : Allocation p q (scheme m d h' e ℓ cap len decode)) (size : Face p q → B ℓ)
  (payload : Cell a × q.vertex → B cap) (nav : B m → B d → B m)

def header : Face p q → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) => (size (.inr (b, t)), t, true, A.index ((endHost (q := q)) b t) ((endHost (q := q)) b (!t)), A.unitSeat b (!t))

def fields (v : Cell a × q.vertex) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Cell a × q.vertex) : ((Post.record d e ℓ (Format.addr cap))).obj :=
  (true, A.fields size v, payload v)

def records (x : B m) (y : B h') : ((Post.record d e ℓ (Format.addr cap))).obj :=
  Function.extend A.vertex (A.localRecord size payload) (fun _ => Post.vacant) (x, y, 0)

def output : ((scheme m d h' e ℓ cap len decode)).format.obj := fun v => (nav v, ((Post.record d e ℓ (Format.addr cap))).serial ∘ A.records size payload v)

theorem read_output (v : ((scheme m d h' e ℓ cap len decode)).Vtx) :
    ((scheme m d h' e ℓ cap len decode)).pattern (A.output size payload nav) v = pattern len decode (A.records size payload v.1 v.2.1) :=
  congrArg (pattern len decode) (((Post.record d e ℓ (Format.addr cap))).serial.symm_apply_apply _)

theorem record_at (v : Cell a × q.vertex) :
    A.records size payload (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size payload v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : ((scheme m d h' e ℓ cap len decode)).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size payload v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e ℓ cap (((A.output size payload nav) (A.host v.2)).2 (A.block v.1))).val ≤
      Dense.used (payload v).val + (Post.headerFmt d e ℓ).width := by
  change Dense.used (Post.order d e ℓ cap
    (((Post.record d e ℓ (Format.addr cap))).serial (A.records size payload (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [record_at]
  exact Post.order_length (A.localRecord size payload v)

theorem used (j : Face p q) :
    (A.records size payload (A.span j).1.1 (A.span j).1.2.1).2.1 (A.span j).2 = A.header size j := by
  let v := whereAt p q j
  change (A.records size payload (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
  rw [record_at]
  let t : Visible p q v := ⟨j, rfl⟩
  change A.fields size v (A.seat v t) = A.header size t.val
  rw [fields, (A.seat v).injective.extend_apply]

theorem idle (t : ((scheme m d h' e ℓ cap len decode)).Span) (ht : t ∉ Set.range A.span) :
    (A.records size payload t.1.1 t.1.2.1).2.1 t.2 = Post.unused := by
  rcases t with ⟨v, j⟩
  by_cases hv : v ∈ Set.range A.vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [record_at]
    have hn : j ∉ Set.range (A.seat w) := by
      rintro ⟨t, rfl⟩
      exact ht ⟨t.val, Prod.ext (congrArg A.vertex t.property) (A.slot_eq w t)⟩
    change A.fields size w j = _
    rw [fields, Function.extend_apply' _ _ _ hn]
  · rw [record_vacant _ _ _ _ hv]
    rfl

theorem exposed_direction (j : p.toPresentation.BorderSpan) :
    ((scheme m d h' e ℓ cap len decode)).direction (A.output size payload nav) (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, read_output]
  simp only [pattern, used, header]

variable (h₀ : len 0 = 0) (hlen : ∀ j, len (size j) = visibleWidth p q j)

include h₀ hlen in
theorem lengths : A.Lengths (A.output size payload nav) where
  used j := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.used]
    rcases j with j|⟨b, t⟩ <;> exact hlen _
  idle t ht := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.idle _ _ _ ht]
    exact h₀

theorem agrees
    (hop : ∀ (b : q.Survivors) t,
      nav (A.host ((endHost (q := q)) b t)) (A.index ((endHost (q := q)) b t) ((endHost (q := q)) b (!t))) = A.host ((endHost (q := q)) b (!t)))
    (H : ∀ v (x : B e → ℕ → Bool), decode (payload v) x =
      Transcript.sample ((q.contract G.units).table v)
        (fun j => let y := (visibleBits p q v).symm j; x (A.seat v y.1) y.2.val)) :
    A.Agrees (A.lengths size payload nav h₀ hlen) where
  sample v t := by
    rw [table_eq len decode (A.output size payload nav) _ _ (A.read_output size payload nav _), record_at]
    change decode (payload v) _ = _
    rw [H]
    apply congrArg
    funext i
    obtain ⟨⟨j, b⟩, rfl⟩ := (visibleBits p q v).surjective i
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, A.pin_at]
    have ht : b.val < ((scheme m d h' e ℓ cap len decode)).width (A.output size payload nav) (A.vertex v, A.seat v j) := by
      rw [A.length_at (A.lengths size payload nav h₀ hlen)]
      exact b.isLt
    exact dite_eq_left ht
  vacant v hv t := by
    rw [table_eq len decode (A.output size payload nav) _ _ (A.read_output size payload nav _), record_vacant _ _ _ _ hv]
    rfl
  outside j := by
    rw [Scheme.peer, read_output]
    simp only [pattern, used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, read_output]
    simp only [pattern, A.idle _ _ t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, read_output]
    simp only [pattern, used, header]
  link b t := by
    dsimp only
    rw [read_output]
    simp only [pattern, used, header, ↓reduceIte]
  nav b t := hop b t

theorem boundary (H : A.Agrees (A.lengths size payload nav h₀ hlen)) (t : slots x ⊕ slots y) :
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := (A.presentation (A.lengths size payload nav h₀ hlen) H).toSeating.ends (boundaryEnd _ t)
    ((scheme m d h' e ℓ cap len decode)).width (A.output size payload nav) b'.1 = S.width r b.1 ∧ ((scheme m d h' e ℓ cap len decode)).direction (A.output size payload nav) b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.toPresentation.border_pin, A.exposed_pin]
  exact ⟨((A.lengths size payload nav h₀ hlen)).used (.inl j.1), A.exposed_direction size payload nav j.1, rfl⟩

theorem floor (H : A.Agrees (A.lengths size payload nav h₀ hlen)) {w : ℕ} (hw : ∀ b, w ≤ p.toPresentation.borderWidth b) :
    ∀ b, w ≤ (A.presentation (A.lengths size payload nav h₀ hlen) H).borderWidth b := by
  let p' := A.presentation (A.lengths size payload nav h₀ hlen) H
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits j)
  have h := (A.boundary size payload nav h₀ hlen H (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at h
  exact (hw _).trans_eq h.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Allocation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} (b : Book S u e cap)
  (A : Allocation p q (b.scheme m d h')) (nav : B m → B d → B m)

abbrev data (v : Cell a × q.vertex) := b.payload p q v (A.seat v)

abbrev output := A.output (b.size p q) (b.data A) nav

structure Ready : Prop where
  sizes : ∀ j, b.len (b.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j
  hop : ∀ (t : q.Survivors) i,
    nav (A.host ((Allocation.endHost (q := q)) t i)) (A.index ((Allocation.endHost (q := q)) t i) ((Allocation.endHost (q := q)) t (!i))) = A.host ((Allocation.endHost (q := q)) t (!i))
  describe : ∀ v, ∃ c : Recipe S e,
    run b.ord u c = localEval p q v (A.seat v) ∧ Dense.cost c.2 = inherited p q v b.ord
  budget : ∀ v, overhead S e + inherited p q v b.ord ≤ cap

namespace Ready

variable {b A nav} (H : b.Ready A nav)

include H in
theorem length (j : Face p q) : b.len (b.size p q j) = visibleWidth p q j := by
  cases j with
  | inl j => exact H.sizes j
  | inr _ => exact b.unit

include H in
theorem lengths : A.Lengths (b.output A nav) := A.lengths (b.size p q) (b.data A) nav b.zero H.length

include H in
theorem data_spec (v : Cell a × q.vertex) :
    decoder b.ord u cap (b.data A v) = localEval p q v (A.seat v) ∧
      Dense.used (b.data A v).val ≤ overhead S e + inherited p q v b.ord := by
  obtain ⟨c, hc, hl⟩ := H.describe v
  rw [← hl]
  exact canonical_spec c hc (by rw [hl]; exact H.budget v)

theorem agrees : A.Agrees H.lengths :=
  A.agrees (b.size p q) (b.data A) nav b.zero H.length H.hop (fun v t => congrFun (H.data_spec v).1 t)

def posting : ((b.scheme m d h')).Posting (b.output A nav) (G.afterReset q) := A.posting H.lengths H.agrees

theorem boundary (t : slots x ⊕ slots y) :
    let i := p.toSeating.ends (boundaryEnd _ t)
    let j := H.posting.toSeating.ends (boundaryEnd _ t)
    ((b.scheme m d h')).width (b.output A nav) j.1 = S.width r i.1 ∧ ((b.scheme m d h')).direction (b.output A nav) j.1 = S.direction r i.1 ∧
      j.2.val = i.2.val :=
  A.boundary (b.size p q) (b.data A) nav b.zero H.length H.agrees t

theorem floor {w : ℕ} (hw : ∀ j, w ≤ p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  A.floor (b.size p q) (b.data A) nav b.zero H.length H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := H.posting.toPresentation
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have hh := (H.boundary (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at hh
  exact Eq.mp (congrArg (· ∈ W) hh.symm) (hw t.1)

include H in
theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e b.d cap (((b.output A nav) (A.host v.2)).2 (A.block v.1))).val ≤
      (Post.headerFmt d e b.d).width + overhead S e + inherited p q v b.ord := by
  refine (A.stored (b.size p q) (b.data A) nav v).trans ?_
  have := (H.data_spec v).2
  omega

end Ready
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

structure Budget where
  load : ℕ
  tag : ℕ
  reach : ℕ
  width : ℝ
  mass : ℝ

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F} {u : ℕ}

def degreeBound (S : Setup F x y) (T : Template F) (Δ : ℕ) := Δ + 2 ^ S.h + 2 ^ T.scheme.m

structure Ready (Δ : ℕ) (P : Budget) (s : Snapshot.Data S T u) : Prop where
  live : Nonempty s.G.V
  neutral : s.Neutral
  tagged : s.Tagged P.tag
  bounded : s.G.Bounded Δ (degreeBound S T Δ) (P.load * S.z)
  tracks : S.first.Tracks s.G P.reach
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (S : Setup F x y) (T : Template F) (u Δ : ℕ) (P : Budget) :=
  Snapshot.restrict (Ready (S := S) (T := T) (u := u) Δ P)

namespace Phase

def base (S : Setup F x y) (r : ℕ) (P : Budget) :=
  100 + 2 ^ r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount + P.load + S.d

def rate (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  base S r P + 2 ^ T.scheme.e + Nat.clog 2 (1 + T.scheme.ℓ)

def short (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  rate S T r P + T.count + T.scheme.ℓ + P.tag

def after (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) (K : ℕ) (ρ C σ : ℝ) : Budget :=
  ⟨K * P.load, P.tag + (rate S T r P) ^ K, K * P.reach,
    ρ * P.width + C * (S.fringe.Z + σ), P.mass + 2 * P.width⟩

structure Input (S : Setup F x y) (T : Template F) (P : Budget) (w r b u v d K : ℕ)
    (σ : ℝ) : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  vpos : 0 < v
  divides : S.z ∣ v
  units : u = b * v
  initial : u ∣ S.U
  ceiling : u ≤ S.U
  load : u ≤ P.load * S.z
  group : r ≤ T.scheme.h
  height : T.scheme.h ≤ S.h
  room : K ≤ 2 ^ r
  positive : 0 < K
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  names : S.e ≤ 3 * w
  lower : w ≤ T.scheme.m
  upper : T.scheme.m + K * (S.h + 1) ≤ 2 * w
  small : (short S T r P) ^ K ≤ w / 4
  origins : 3 * (K * P.reach) ≤ S.d
  reach : 0 < P.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ S.cap
  slack : K * (P.load * S.z : ℕ) * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (S : Setup F x y) (T : Template F) (P : Budget) (w r u v Δ Δ' d' K : ℕ)
    (ρ C σ : ℝ) where
  next : Template F
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ d'
  core : next.full = false
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ (base S r P) ^ K
  counters : next.count ≤ (base S r P) ^ K
  bits : next.scheme.ℓ ≤ (1 + P.tag) * (rate S T r P) ^ K
  labels : Finset (Table F)
  few : labels.card ≤ (short S T r P) ^ K
  small : ∀ k ∈ labels, Processor.arity k ≤ (short S T r P) ^ K
  scale : ℕ
  size : ℕ
  cost : size ≤ 2 ^ T.scheme.m * (100 + w + short S T r P) ^ K +
    2 ^ (T.scheme.m + T.scheme.h) * (short S T r P) ^ K
  transfer : Transforms F scale (Allowed F w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' (after S T r P K ρ C σ)) size

end Phase

def Phase (F : Type) [Field F] (Δ Δ' d d' b K : ℕ) (ρ C : ℝ) : Prop :=
  ∀ {x y : Wire} (S : Setup F x y) (T : Template F) (P : Budget)
    (w r u v : ℕ) (σ : ℝ), Phase.Input S T P w r b u v d K σ →
    Nonempty (Phase.Output S T P w r u v Δ Δ' d' K ρ C σ)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
open Assembly Packing

structure Case (F : Type) [Field F] (b d : ℕ) where
  x : Wire
  y : Wire
  S : Setup F x y
  T : Template F
  R : Budget
  w : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  K : ℕ
  σ : ℝ
  h : Input S T R w r b u v d K σ

namespace Case
variable {F : Type} [Field F] {b d : ℕ} (i : Case F b d)

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Phase.base i.S i.r i.R
abbrev rate := Phase.rate i.S i.T i.r i.R
abbrev short := Phase.short i.S i.T i.r i.R
abbrev long := 100 + i.w + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group

private theorem nonneg (i : Case F b d) : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.S.discount ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Phase.base; have := nonneg i; omega
theorem base_rate : i.base ≤ i.rate := by unfold rate Phase.rate base; have := nonneg i; omega
theorem rate_short : i.rate ≤ i.short := by unfold short Phase.short rate; omega
theorem short_long : i.short ≤ i.long := Nat.le_add_left ..
theorem rate_two : 2 ≤ i.rate := i.base_two.trans i.base_rate
theorem short_two : 2 ≤ i.short := i.rate_two.trans i.rate_short
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long

abbrev Base (f : Case F b d → ℕ) := Poly base f
abbrev Rate (f : Case F b d → ℕ) := Poly rate f
abbrev Short (f : Case F b d → ℕ) := Poly short f
abbrev Long (f : Case F b d → ℕ) := Poly long f

variable {f : Case F b d → ℕ}
theorem Base.rate (h : Base f) : Rate f := h.grow base_rate
theorem Rate.short (h : Rate f) : Short f := h.grow rate_short
theorem Short.long (h : Short f) : Long f := h.grow short_long

theorem base_const (c : ℕ) : Base (fun _ : (Case F b d) => c) := Poly.const base_two c
theorem rate_const (c : ℕ) : Rate (fun _ : (Case F b d) => c) := Poly.const rate_two c
theorem short_const (c : ℕ) : Short (fun _ : (Case F b d) => c) := Poly.const short_two c
theorem long_const (c : ℕ) : Long (fun _ : (Case F b d) => c) := Poly.const long_two c

theorem blocks : Base (fun i : (Case F b d) => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem levels : Base (fun i : (Case F b d) => i.S.h) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem units : Base (fun i : (Case F b d) => Nat.clog 2 (1 + i.S.U)) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem discount : Base (fun i : (Case F b d) => 2 ^ i.S.discount) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem load : Base (fun i : (Case F b d) => i.R.load) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem lanes : Base (fun i : (Case F b d) => i.S.d) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem spans : Rate (fun i : (Case F b d) => 2 ^ i.T.scheme.e) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem lengths : Rate (fun i : (Case F b d) => Nat.clog 2 (1 + i.T.scheme.ℓ)) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem counters : Short (fun i : (Case F b d) => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem bits : Short (fun i : (Case F b d) => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem tags : Short (fun i : (Case F b d) => i.R.tag) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem world : Long (fun i : (Case F b d) => i.w) :=
  Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : (Case F b d) => i.m) :=
  ((long_const 2).mul world).mono (fun i => (Nat.le_add_right ..).trans i.h.upper)
theorem groups : Base (fun i : (Case F b d) => i.a) :=
  levels.mono fun i => (Nat.sub_le ..).trans i.h.height
theorem tiles : Base (fun i : (Case F b d) => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : (Case F b d) => _))
theorem slots : Base (fun i : (Case F b d) => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
variable {F : Type} [Field F] {b d : ℕ}

def Mixed (j f : (Case F b d) → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.short ^ k

abbrev Cost (f : (Case F b d) → ℕ) := Mixed m f
abbrev Row (f : (Case F b d) → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case F b d → ℕ}

namespace Mixed

theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : (Case F b d) → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : (Case F b d) → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
open Coloring Assembly History

variable {F : Type} [Field F] [Fintype F] {b d : ℕ}

theorem reset_overhead {e : (Case F b d) → ℕ} (he : Rate (fun i => 2 ^ (e i))) :
    Rate (fun i => Reset.overhead i.T.scheme (e i)) := by
  have hl : Rate (fun i : (Case F b d) => Dense.used i.T.scheme.ℓ) := by
    simpa only [Dense.used, Nat.add_comm] using (lengths : Rate (fun i : (Case F b d) => _))
  have hk : Rate (fun i : (Case F b d) => 1 + i.T.scheme.k) :=
    (rate_const 1).mono fun i => by rw [i.h.single, Nat.add_zero]
  have hy := he.of_exp.add (rate_const 1)
  have ht := (((he.add he).add (rate_const 1)).pow 3).mul (rate_const 8)
  have hc := ht.mul (rate_const (Nat.clog 2 (Fintype.card F)))
  have hh := (hy.add (he.mul (hk.add (spans.mul hy)))).add hc
  refine (hh.add (he.mul hl)).mono fun i => ?_
  simp only [Reset.overhead, Reset.shapeWidth, Reset.tripleCost, Reset.Addr, B, Fintype.card_sum, Fintype.card_fin]
  rfl

theorem reset_added {n e k : (Case F b d) → ℕ} (hn : Rate n) (he : Rate (fun i => 2 ^ (e i))) (hk : Rate k) :
    Rate (fun i => (Post.headerFmt (n i) (e i) (k i)).width + Reset.overhead i.T.scheme (e i)) := by
  have one := (rate_const 1 : Rate (fun _ : (Case F b d) => _))
  refine ((one.add (he.mul (hk.add (one.add (one.add (hn.add he.of_exp)))))).add
    (reset_overhead he)).mono fun i => ?_
  simp only [Post.headerFmt, Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}

structure Child (N : (Case F b d) → Template F) (δ : (Case F b d) → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : (Case F b d) => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : (Case F b d) => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : (Case F b d) => 2 ^ (N i).scheme.d)
  bits : Short (fun i : (Case F b d) => (N i).scheme.ℓ)
  count : Short (fun i : (Case F b d) => (N i).count)

namespace Child

theorem parent : Child (fun i : (Case F b d) => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : (Case F b d) => i.h.single,
    Case.spans.short, Case.slots.rate.short, Case.bits, counters⟩

theorem names : Long (fun i : (Case F b d) => i.S.e) :=
  ((long_const 3).mul world).mono (fun i : (Case F b d) => i.h.names)

variable {N : Case F b d → Template F} {δ f : Case F b d → ℕ} (H : Child N δ)
include H

theorem layer (h : Short f) : Row (fun i : (Case F b d) => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : (Case F b d) => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : (Case F b d) => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth).mono
    (fun i : (Case F b d) => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : (Case F b d) => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : (Case F b d) => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.add H.count)
  refine (H.cost (top.add body)).mono fun i : (Case F b d) => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : (Case F b d) => (N i).scheme.format.width) := by
  refine H.format.mono fun i : (Case F b d) => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

theorem row : Row (fun i : (Case F b d) => (Trail.rowFormat (N i).scheme i.S.h i.S.d i.S.e).width) := by
  have body := H.layer (H.spans.mul (lanes.rate.short.add levels.rate.short))
  have head : Row (fun i : (Case F b d) => i.S.d * i.S.e) := Long.row ((lanes.rate.short.long.mul names))
  refine (body.add head).mono fun i : (Case F b d) => ?_
  rw [Trail.width_row, H.single, add_zero, pow_add, mul_assoc]

theorem trail : Cost (fun i : (Case F b d) => (Trail.format (N i).scheme i.S.h i.S.d i.S.e).width) := by
  refine (H.cost H.row).mono fun i : (Case F b d) => ?_
  rw [Trail.width_format]

theorem full : Cost (fun i : (Case F b d) => (i.S.format (N i)).width) := by
  refine (H.format.add H.trail).mono fun i : (Case F b d) => ?_
  rw [Format.width_pair]

theorem sweep : Cost (fun i : (Case F b d) => Snapshot.sweepCost i.S (N i)) := by
  have tags := H.layer (((short_const 1).add H.bits).add H.bits)
  have address := Long.row (((long_const 4).mul (H.neighbors.long.mul H.address)))
  have aux : Cost (fun i : (Case F b d) => (Format.vec (N i).scheme.m (N i).header).width) := by
    refine H.format.mono fun i : (Case F b d) => ?_
    rw [Format.width_pair]
    exact Nat.le_add_left ..
  refine (((H.cost (address.add tags)).add (aux.scale 4)).add (H.trail.scale 4)).mono fun i : (Case F b d) => ?_
  rw [Snapshot.sweepCost, updateCost, Format.width_addr]

end Child
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
variable {N : Case F b d → Template F} {δ k : Case F b d → ℕ} (H : Child N δ)
  (hk : Short (fun i => 2 ^ k i))

private theorem old_height : Short (fun i : (Case F b d) => i.height) :=
  levels.rate.short.mono (fun i : (Case F b d) => i.h.height)

include H hk

theorem receipts :
    Cost (fun i : (Case F b d) => (Trail.receipts i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.e).width) := by
  refine (H.cost (parent.row.left hk)).mono fun i : (Case F b d) => ?_
  rw [Format.width_vec, Format.width_vec]

theorem controls : Cost (fun i : (Case F b d) => (Trail.controls i.T.scheme (N i).scheme (k i)).width) := by
  have len := (((short_const 1).add hk.of_exp).add old_height).add parent.spans.of_exp
  refine (H.cost (H.layer (H.spans.mul len))).mono fun i : (Case F b d) => ?_
  rw [Trail.width_controls, H.single, i.h.single, add_zero, add_zero, pow_add, mul_assoc, mul_assoc]

private theorem execution : Cost (fun i : (Case F b d) => Trail.cost i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.d i.S.e) := by
  let w := fun i : (Case F b d) => Trail.addressWidth i.T.scheme (N i).scheme (k i)
  let a := fun i : (Case F b d) => 1 + k i + i.T.scheme.e + (N i).scheme.e
  have wa (i : (Case F b d)) : w i ≤ i.height + a i := by
    unfold w Trail.addressWidth a
    rw [H.single, i.h.single]
    have := H.extent i
    unfold Case.height at *
    omega
  have ha : Short (fun i : (Case F b d) => 2 ^ a i) :=
    (((short_const (2 ^ 1)).exp_add hk).exp_add parent.spans).exp_add H.spans
  have hw : Short w := (old_height.add ha.of_exp).mono wa
  have hw' : Row (fun i : (Case F b d) => 2 ^ w i) := by
    refine ha.blocks.mono fun i : (Case F b d) => ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (wa i)
  have lane := (lanes (F := F) (b := b) (d := d)).rate.short
  have hs := (((((short_const 100).add hw).add (hk.mul (lane.add (short_const 1)))).add
    levels.rate.short).add lane).add lane
  exact H.cost ((hw'.mul (hs.pow 10)).add (Long.row (((Short.long hs).add names).pow 104)))

theorem carry {A : (Case F b d) → Format} (h : Cost (fun i : (Case F b d) => (A i).width)) :
    Cost (fun i : (Case F b d) => Trail.carryCost i.T.scheme (N i).scheme (k i)
      i.S.h i.S.d i.S.d i.S.e (A i) (N i).format) := by
  have feed := (H.receipts hk).add (H.controls hk)
  refine (((h.scale 20).add ((H.format.add feed).scale 16)).add ((execution H hk).scale 4)).mono fun i : (Case F b d) => ?_
  rw [Trail.carryCost, show (Trail.feed _ _ _ _ _ _).width = _ from Format.width_pair ..]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}

theorem current : Cost (fun i : (Case F b d) => (Trail.source i.T.scheme i.S.h i.S.d i.S.e).width) := by
  refine (parent.scheme.add parent.trail).mono fun i : (Case F b d) => ?_
  rw [Format.width_pair]

private theorem bank : Cost (fun i : (Case F b d) => (Trail.bank i.T.scheme i.S.h i.S.d i.S.e).width) := by
  have h : Long (fun i : (Case F b d) => 2 ^ i.T.scheme.d * i.m) := parent.neighbors.long.mul hosts
  refine (Row.hosts (h.row.add parent.row)).mono fun i : (Case F b d) => ?_
  rw [Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem fan : Short (fun i : (Case F b d) => 2 ^ (i.T.scheme.d + 1)) :=
  parent.neighbors.exp_add (short_const (2 ^ 1))

theorem gather {N : (Case F b d) → Template F} {δ c : (Case F b d) → ℕ} (H : Child N δ)
    (h : Cost (fun i : (Case F b d) => gatherCost i.m i.T.scheme.d (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i))) :
    Cost (fun i : (Case F b d) => Trail.gatherBound i.T.scheme (N i).scheme i.S.h i.S.d i.S.e
      (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i)) := by
  have extra := ((current.add bank).add (parent.receipts parent.neighbors)).add (H.receipts fan)
  exact h.add (extra.scale 64)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
open Assembly Contraction

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {A : Attachment D} {s : Plan} {T : ℕ} {L : ℝ} {z k : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M)

include hs hz ht in
theorem feasible (i : (Snapshot.state (final (x := x) (y := y) A s T L z k))) : Restore.Feasible i.val s.full s.slots s.slots :=
  ⟨allocation hs hz ht i, i.property.1.bounded.1, i.property.1.simple le_rfl⟩

abbrev data (i : (Snapshot.state (final (x := x) (y := y) A s T L z k))) := (feasible hs hz ht i).data

theorem board_ready (hL : 0 ≤ L) (i : (Snapshot.state (final (x := x) (y := y) A s T L z k))) :
    (data hs hz ht i).board.Ready 5 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor := by
  have h := i.property.1
  have lo (t : i.val.T) : (z : ℝ) ≤ i.val.L.charge t := by
    obtain ⟨n, hn, he⟩ := h.charge t
    rw [he]; exact Nat.cast_le.mpr hn
  exact Restore.Data.ready (data hs hz ht i) hs hL ht h.test.cover
    (fun j => Nat.cast_le.mpr (h.parallel j)) lo h.bounded h.width h.total h.test.square h.test.maximum

def height (s : Plan) (T : ℕ) := s.d + s.p + Nat.clog 2 T

theorem arity (hL : 0 ≤ L) (i : (Snapshot.state (final (x := x) (y := y) A s T L z k))) (v : (data hs hz ht i).board.diagram.V) :
    (data hs hz ht i).board.diagram.arity v ≤ 2 ^ (height s T) := by
  let P := (data hs hz ht i).board
  have hc := (P.cover v).trans ((board_ready hs hz ht hL i).2.2.2 v).1
  have hu : (P.diagram.arity v : ℝ) ≤ (s.D : ℝ) * (2 ^ s.p * T : ℕ) :=
    hc.trans (div_le_self (by positivity) (by norm_num))
  have hu' : P.diagram.arity v ≤ s.D * (2 ^ s.p * T) := by exact_mod_cast hu
  refine hu'.trans ?_
  rw [height, pow_add, pow_add, mul_assoc, Plan.D]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))

variable (x y A k) (hL : 0 ≤ L)
abbrev raw := Restore.rawLayer (fun i : (Snapshot.state (final (x := x) (y := y) A s T L z k)) => data hs hz ht i) (height s T) (arity hs hz ht hL)
abbrev layer := Restore.layer (fun i : (Snapshot.state (final (x := x) (y := y) A s T L z k)) => data hs hz ht i) (height s T) (arity hs hz ht hL)

theorem ready :
    (layer x y A k hs hz ht hL).Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
    (layer x y A k hs hz ht hL).Loopless :=
  Restore.ready _ _ _ (board_ready hs hz ht hL)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
open Assembly Contraction

section
variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (s : Plan) (T k : ℕ) (W : Prices F)

abbrev measure : Restore.Measure where
  F := F
  D := D
  A := A
  N := s.full
  r := s.slots
  s := s.slots
  c := W
  w := max k (D.scheme.h + height s T) + 1
  fst := k
  snd := height s T

end
variable {F : Type} [Field F] {D : Template F} (x y : Wire) (A : Attachment D) (k : ℕ)
  {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
  (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L)

abbrev restored : Layer F x y :=
  Merge.layer (layer x y A k hs hz ht hL) (ready x y A k hs hz ht hL).2 rfl

theorem stable :
    (restored x y A k hs hz ht hL).Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
    (restored x y A k hs hz ht hL).Loopless :=
  ⟨Merge.ready (layer x y A k hs hz ht hL) _ _ (ready x y A k hs hz ht hL).1, Merge.loopless (layer x y A k hs hz ht hL) _ _⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
open Assembly Contraction BatchDescent.Phase

theorem estimate : ∃ K : ℕ, ∀ {F : Type} [Field F] {D : Template F}
    (x y : Wire) (A : Attachment D) (k : ℕ) {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L) (W : Prices F),
    let i := measure A s T k W
    let P := raw x y A k hs hz ht hL
    let Q := layer x y A k hs hz ht hL
    Restore.gateWidth A i.N i.r i.s + Restore.commandSize A i.N i.r i.s i.w +
        2 * (Restore.script A.scheme).width +
        SpanProgram.size Q.template.scheme 0 (Q.height + 1) (Merge.dim Q.template.scheme) ≤ i.short ^ K ∧
    Restore.stageCost A i.N i.r i.s z i.w x y i.fst i.snd W +
      P.encoding.sweepCost + Merge.layerCost Q W ≤ i.budget x y K := by
  obtain ⟨f, hf⟩ := Restore.Measure.bound
  obtain ⟨g, hg⟩ := Restore.Measure.sweep_bound
  obtain ⟨h, hh⟩ := Merge.price
  refine ⟨max (max f g + 1) h + 1, ?_⟩
  intro F _ D x y A k s T L z hs hz ht hL W i P Q
  obtain ⟨gate, stage⟩ := hf i z x y
  have sweep := (i.sweep_estimate x y z P rfl rfl rfl).trans (hg i x y)
  obtain ⟨merge, hcost⟩ := hh i Q z rfl rfl rfl
  constructor
  · have ht : i.short ^ f ≤ i.short ^ (max f g + 1) :=
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.short_two) (by omega)
    exact (Nat.add_le_add (gate.trans ht) merge).trans (Poly.pow_sum i.short_two ..)
  · have hj := (Nat.add_le_add stage sweep).trans (i.add x y f g)
    exact (Nat.add_le_add hj hcost).trans (i.add x y _ h)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
open Assembly Contraction
open scoped Classical

private theorem more {a b m l : ℕ} :
    (b + 1) * (2 ^ (m + l) + 2 ^ (m + l)) ≤ 2 ^ l * ((max a b + 1) * (2 ^ m + 2 ^ (m + l))) := by
  rw [mul_left_comm (2 ^ l), mul_add (2 ^ l), pow_add]
  apply Nat.mul_le_mul (Nat.succ_le_succ (le_max_right a b))
  exact Nat.add_le_add (mul_comm ..).le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l))

theorem run : ∃ K : ℕ, ∀ {F : Type} [Field F] {D : Template F}
    (x y : Wire) (A : Attachment D) (k : ℕ) {s : Plan} {T : ℕ} {L : ℝ} {z : ℕ}
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hL : 0 ≤ L) (W : Prices F),
    let i := measure A s T k W
    1 ≤ i.m → i.m + i.d ≤ W.w →
    2 ^ i.l * ((max i.fst (i.h + i.snd) + 1) * (2 ^ i.m + 2 ^ (i.m + i.l))) < 2 ^ W.w →
    ∃ gates : Finset (Table F), gates.card ≤ 4 ∧
      ∀ {U : ℕ} {C : Set (Table F)}, 3 ≤ U → ↑gates ⊆ C → i.short ^ K ≤ U →
        Transforms F U C (final (x := x) (y := y) A s T L z k)
          (restored x y A k hs hz ht hL).snapshot (i.budget x y K) := by
  obtain ⟨K, hK⟩ := estimate
  refine ⟨K, ?_⟩
  intro F _ D x y A k s T L z hs hz ht hL W i hm hd hc
  let ok := Ready (u := z) A (fringe (x := x) (y := y) s T L) z 3 s.full (destination s T L)
  let P := raw x y A k hs hz ht hL
  let Q := layer x y A k hs hz ht hL
  have hk : k < i.w := Nat.lt_succ_of_le (le_max_left ..)
  have hw : i.h + i.snd < i.w := Nat.lt_succ_of_le (le_max_right ..)
  obtain ⟨a, ha⟩ := Restore.stage ok (feasible hs hz ht) (arity hs hz ht hL) W hm hd hc hk hw
  let b := (Restore.program A i.N i.r i.s i.w).gate
  let c := P.encoding.sweepTable
  let d := (Merge.script Q).gate
  let menu : Finset (Table F) := {a, b, c, d}
  refine ⟨menu, ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_three _)
  intro U C hu incl fit
  have ga : a ∈ C := incl (by simp [menu])
  have gb : b ∈ C := incl (by simp [menu])
  have gc : c ∈ C := incl (by simp [menu])
  have gd : d ∈ C := incl (by simp [menu])
  obtain ⟨hf, he⟩ := hK x y A k hs hz ht hL W
  have widths := hf.trans fit
  obtain ⟨h₁, h₂, h₃, h₄⟩ :
      Restore.gateWidth A i.N i.r i.s ≤ U ∧ Restore.commandSize A i.N i.r i.s i.w ≤ U ∧
        2 * (Restore.script A.scheme).width ≤ U ∧
        SpanProgram.size Q.template.scheme 0 (Q.height + 1) (Merge.dim Q.template.scheme) ≤ U := by
    refine ⟨?_, ?_, ?_, (Nat.le_add_left ..).trans widths⟩
    · exact ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans widths
    · exact ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans widths
    · exact ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans widths
  have recode := ha hu ga gb h₁ h₂
  have clean := Restore.withdraw (fun j => data hs hz ht j) (height s T) (arity hs hz ht hL) hu h₃ gc
  have join := Merge.transforms Q (ready x y A k hs hz ht hL).2 rfl W hu h₄ gd
    (hm.trans (Nat.le_add_right ..)) (more.trans_lt hc)
  exact ((recode.comp clean).comp join).mono he

end OAI.LinearAlgebra.MatrixExponent.Rounds.Recovery
end
end
