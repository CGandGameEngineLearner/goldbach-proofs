import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartExteriorWords

/- BookOrder -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def upper (J : Finset P) :=
  ((F.after J).filter fun H => holds (F.code J) (F.code H)).reverse

theorem after_mem : H ∈ F.after J ↔ Lower I H ∧ F.ix J < F.ix H := by
  rw [after,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have ht : F.ix J+1+i < F.keys.length := by omega
    refine ⟨F.atKey ht,?_⟩
    rw [show F.ix F.keys[F.ix J+1+i] = _ from F.nd.idxOf_getElem _ ht]
    omega
  rintro ⟨hh,hl⟩
  have hb : F.ix H < F.keys.length := F.goodIx hh
  refine ⟨F.ix H-(F.ix J+1),by omega,?_⟩
  refine Eq.trans ?_ (F.get_ix hh)
  exact F.nd.getElem_inj_iff.mpr (by omega)

theorem upper_mem (hj : Lower I J) : H ∈ F.upper J ↔ Lower I H ∧ J ⊂ H := by
  rw [upper,List.mem_reverse,List.mem_filter,after_mem]
  constructor
  · rintro ⟨⟨hh,hl⟩,he⟩
    exact ⟨hh,ssubset_of_subset_of_ne ((F.inside J hj H hh).mp he)
      (fun e => hl.ne (congrArg _ e))⟩
  rintro ⟨hh,hl⟩
  exact ⟨⟨hh,F.strict_ix hj hh hl⟩,(F.inside J hj H hh).mpr hl.1⟩

theorem upper_desc (J : Finset P) :
    (F.upper J).Pairwise (fun A B => F.code B < F.code A) := by
  rw [upper,List.pairwise_reverse]
  exact F.ordered.sublist ((List.filter_sublist ..).trans (List.drop_sublist ..))

theorem nd_upper (J : Finset P) : (F.upper J).Nodup :=
  (F.upper_desc J).imp (fun {_ _} h e => h.ne (congrArg _ e.symm))

theorem max_first {s : List (Finset P)}
    (hs : s.Pairwise fun A B => F.code B < F.code A)
    (hh : ∀ H ∈ s, Lower I H) (ht : I ∈ s) : s = I::s.tail := by
  cases s with
  | nil => simp at ht
  | cons H s =>
    rcases List.mem_cons.mp ht with he|ht
    · simp [he]
    have hl := (List.pairwise_cons.mp hs).1 I ht
    have hm := hh H List.mem_cons_self
    have hn : H ≠ I := fun e => hl.ne (congrArg _ e.symm)
    exact (hl.not_ge (F.strict H hm I (lower_self I) (ssubset_of_subset_of_ne hm.1 hn)).le).elim

theorem upper_eq (hj : Lower I J) (hn : J ≠ I) :
    F.upper J = I::(F.upper J).tail := by
  apply F.max_first (F.upper_desc J) (fun _ h => ((F.upper_mem hj).mp h).1)
  exact (F.upper_mem hj).mpr ⟨lower_self I,ssubset_of_subset_of_ne hj.1 hn⟩

theorem proper_mem (hj : Lower I J) (hn : J ≠ I) :
    H ∈ (F.upper J).tail ↔ Lower I H ∧ J ⊂ H ∧ H ≠ I := by
  have he := F.upper_eq hj hn
  have hd := F.nd_upper J
  rw [he] at hd
  have hi := (List.nodup_cons.mp hd).1
  have hm : H ∈ F.upper J ↔ H = I ∨ H ∈ (F.upper J).tail := by
    conv_lhs => rw [he]
    exact List.mem_cons
  rw [F.upper_mem hj] at hm
  by_cases ht : H = I
  · subst H; simp [hi]
  simp only [ht,false_or] at hm
  tauto

theorem proper_nd (J : Finset P) : (F.upper J).tail.Nodup :=
  (F.nd_upper J).sublist (List.tail_sublist _)

end Book

end Balance.Packet
end
end

/- BookMake -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def get (u : Layer) (J : Finset P) : Item :=
  item u (F.ix J) (F.code J) (make u ((F.after J).map F.code) (F.ix J+1))

def setup (u : Layer) (J : Finset P) : Recipe :=
  ⟨u,F.ix J,F.code J,(F.upper J).map (F.get u)⟩

theorem make_drop (u : Layer) (i : ℕ) :
    make u ((F.keys.drop i).map F.code) i = (F.keys.drop i).map (F.get u) := by
  rcases le_total i F.keys.length with h|h
  · induction h using Nat.decreasingInduction with
    | self => rw [List.drop_length]; rfl
    | of_succ i hi ih =>
      rw [List.drop_eq_getElem_cons hi,List.map_cons,List.map_cons,make]
      have ht : F.ix F.keys[i] = i := F.nd.idxOf_getElem _ hi
      have he : F.get u F.keys[i] =
          item u i (F.code F.keys[i]) (make u ((F.keys.drop (i+1)).map F.code) (i+1)) := by
        rw [get,after,ht]
      rw [he,← ih]
  rw [List.drop_eq_nil_of_le h]
  rfl

theorem make_all (u : Layer) :
    make u (F.keys.map F.code) 0 = F.keys.map (F.get u) := F.make_drop u 0

theorem get_key (u : Layer) (J : Finset P) : (F.get u J).key = F.code J := rfl
theorem get_off (u : Layer) (J : Finset P) : (F.get u J).off = spot (F.ix J) := rfl

theorem above_list (u : Layer) (j : ℕ) (s : List (Finset P)) (l : List Item) :
    above j (s.map (F.get u)) l =
      (((s.filter fun H => holds j (F.code H)).reverse).map (F.get u)) ++ l := by
  induction s generalizing l with
  | nil => simp [above]
  | cons H s ih =>
    rw [List.map_cons,above,ih,F.get_key,List.filter_cons,Bool.cond_eq_ite]
    split <;> simp

theorem get_eq (u : Layer) (J : Finset P) : F.get u J = (F.setup u J).out := by
  unfold get
  rw [Recipe.item_at,after,F.make_drop,F.above_list,List.append_nil]
  rfl

theorem make_start (u : Layer) :
    make u (F.keys.map F.code) 0 = F.get u ∅ :: (F.keys.drop 1).map (F.get u) := by
  have he := List.drop_eq_getElem_cons (F.goodIx (lower_nil I))
  rw [F.get_ix (lower_nil I),F.first_ix,List.drop_zero] at he
  rw [F.make_all]
  conv_lhs => rw [he,List.map_cons]

theorem inject_get {J H : Finset P} (hj : Lower I J)
    (h : F.get u J = F.get u H) : J = H := by
  have he := congrArg Item.off h
  rw [F.get_off,F.get_off] at he
  change F.ix J * 808 = F.ix H * 808 at he
  exact (F.ix_eq hj).mp (by omega)

end Book

end Balance.Packet
end
end

/- BookEdges -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

theorem pick_list {α β : Type} (f : α → β) (s : List β) (g : α → Prop)
    (h : ∀ b ∈ s, ∃ a, g a ∧ f a = b) :
    ∃ l : List α, l.map f = s ∧ ∀ a ∈ l, g a := by
  induction s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons b s ih =>
    obtain ⟨a,ha,hf⟩ := h b List.mem_cons_self
    obtain ⟨l,hl,hh⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨a::l,by rw [List.map_cons,hl,hf],List.forall_mem_cons.mpr ⟨ha,hh⟩⟩

def adjacent (J : Finset P) :=
  (F.upper J).filter (fun H => single (F.code H - F.code J))

theorem neighbors_eq (u : Layer) (J : Finset P) :
    (F.setup u J).es = (F.adjacent J).map (F.get u) := by
  change neighbors (F.code J) ((F.upper J).map (F.get u)) = _
  unfold adjacent
  induction F.upper J with
  | nil => rfl
  | cons H s ih =>
    rw [List.map_cons,neighbors,List.filter_cons,F.get_key,Bool.cond_eq_ite]
    change (if single (F.code H - F.code J) = true then _ else _) = _
    split <;> simp only [List.map_cons,ih]

theorem choice_lower {x : P} (hj : Lower I J) (hx : x ∈ choices I J) :
    Lower I (insert x J) ∧ J ⊂ insert x J := by
  have hn := (mem_sdiff.mp (choice_iff.mp hx).1).2
  exact ⟨(choice_spec hj hn).mp hx,ssubset_insert hn⟩

theorem adj_iff (hj : Lower I J) :
    H ∈ F.adjacent J ↔ ∃ x ∈ choices I J, insert x J = H := by
  rw [adjacent,List.mem_filter,F.upper_mem hj]
  constructor
  · rintro ⟨⟨hh,hl⟩,he⟩
    exact (F.immediate J hj H hh hl).mp he
  rintro ⟨x,hx,rfl⟩
  obtain ⟨h₁,h₂⟩ := choice_lower hj hx
  exact ⟨⟨h₁,h₂⟩,(F.immediate J hj _ h₁ h₂).mpr ⟨x,hx,rfl⟩⟩

def next (u : Layer) (J : Finset P) (x : P) := F.get u (insert x J)

theorem choices_list (u : Layer) (hj : Lower I J) :
    ∃ es : List P, es.Nodup ∧ es.toFinset = choices I J ∧
      (F.setup u J).es = es.map (F.next u J) := by
  obtain ⟨es,he,hm⟩ := pick_list (fun x => insert x J) (F.adjacent J)
    (fun x => x ∈ choices I J) (fun _ h => (F.adj_iff hj).mp h)
  have hn : (es.map (fun x => insert x J)).Nodup :=
    he.symm ▸ (F.nd_upper J).filter _
  refine ⟨es,List.Nodup.of_map _ hn,?_,?_⟩
  · ext x
    rw [List.mem_toFinset]
    refine ⟨hm x,fun hx => ?_⟩
    have h := (F.adj_iff (H := insert x J) hj).mpr ⟨x,hx,rfl⟩
    rw [← he,List.mem_map] at h
    obtain ⟨y,hy,hxy⟩ := h
    have he' := (mem_insert.mp (hxy.symm ▸ (mem_insert_self x J) : x ∈ insert y J)).resolve_right
      (mem_sdiff.mp (choice_iff.mp hx).1).2
    rwa [he']
  rw [F.neighbors_eq,← he,List.map_map]
  rfl

theorem es_le (u : Layer) (J : Finset P) :
    (F.setup u J).es.length ≤ F.size := by
  rw [F.neighbors_eq,List.length_map]
  exact (List.length_filter_le ..).trans (by
    rw [upper,List.length_reverse]
    exact (List.length_filter_le ..).trans (List.drop_sublist ..).length_le)

end Book

end Balance.Packet
end
end

/- BookPass -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def first (u : Layer) := (F.get u ∅).g - coef (F.get u ∅).b
def root (u : Layer) := finish (make u (F.keys.map F.code) 0) []
def enabled (u : Layer) (J : Finset P) : Prop := (F.get u J).active = true
def all (u : Layer) := F.keys.toFinset.filter (F.enabled u)
def reserve (u : Layer) (J : Finset P) := ((F.get u J).q:ℝ)
def matrix (u : Layer) (J H : Finset P) := read (F.get u J).n (F.ix H)
def shape (u : Layer) (J : Finset P) := (F.get u J).t

structure Passed (u : Layer) : Prop where
  size_le : F.size ≤ 127
  final : u.total = F.code I
  ok : ∀ J, Lower I J → (F.setup u J).Good F.size
  sub : coef (F.get u ∅).b ≤ (F.get u ∅).g
  success : ∃ d v, run (padded F.size (F.root u)) d (F.root u) (F.first u) 1 v ≠ 0

theorem inspect_ok {s : List Item} (h : inspect s = true) :
    ∀ x ∈ s, x.ok = true := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [inspect,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

theorem passed (hp : u.pad = pads F.size) (he : u.total = F.code I)
    (hs : solve u (F.keys.map F.code) d z = true) : F.Passed u := by
  unfold solve at hs
  rw [F.make_start] at hs
  dsimp only at hs
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,List.length_map,hp] at hs
  obtain ⟨⟨⟨⟨hb,hm⟩,hi⟩,hu⟩,hr⟩ := hs
  refine ⟨hm,he,?_,hu,d,z,?_⟩
  · rw [← F.make_start,F.make_all] at hi
    intro J hj
    have h := inspect_ok hi _ (List.mem_map_of_mem ((F.mem J).mpr hj))
    rw [F.get_eq] at h
    exact ⟨hp,hb,h,(F.es_le u J).trans hm⟩
  unfold root
  rw [F.make_start]
  exact ne_zero_of_eq_one hr

theorem in_all : J ∈ F.all u ↔ Lower I J ∧ F.enabled u J := by
  rw [all,mem_filter,List.mem_toFinset,F.mem]

theorem is_active (u : Layer) (J : Finset P) :
    F.enabled u J ↔ (F.setup u J).active = true := by
  rw [enabled,F.get_eq]
  rfl

theorem ends (u : Layer) (h : F.Passed u) (hj : Lower I J) :
    (F.setup u J).key = (F.setup u J).u.total ↔ J = I := by
  change F.code J = u.total ↔ _
  rw [h.final]
  constructor
  · intro e
    by_contra hn
    exact (F.strict J hj I (lower_self I) (ssubset_of_subset_of_ne hj.1 hn)).ne e
  exact fun e => congrArg _ e

end Book

end Balance.Packet
end
end

/- BookMask -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def foot (u : Layer) (s : List (Finset P)) := footprint (s.map (F.get u))

theorem foot_cons (u : Layer) (J : Finset P) (s : List (Finset P)) :
    F.foot u (J::s) = place (spot (F.ix J)) (lo 488) + F.foot u s := by
  rw [foot,List.map_cons,footprint,F.get_off]
  rfl

theorem foot_eq (u : Layer) {s : List (Finset P)} (hn : s.Nodup)
    (hs : ∀ J ∈ s, Lower I J) (hh : Lower I H) :
    digit (F.foot u s) (F.ix H) = if H ∈ s then lo 488 else 0 := by
  have hx : lo 488 < radix := (lo_lt _).trans_le (lt_radix (by decide))
  induction s generalizing H with
  | nil =>
    change digit 0 _ = _
    simp [digit_zero]
  | cons J s ih =>
    obtain ⟨he,hd⟩ := List.nodup_cons.mp hn
    have hj := hs J List.mem_cons_self
    have ht := fun A ha => hs A (List.mem_cons_of_mem _ ha)
    have hm (A : Finset P) (ha : Lower I A) :
        digit (place (spot (F.ix J)) (lo 488)) (F.ix A) + digit (F.foot u s) (F.ix A) =
          (if A ∈ J::s then lo 488 else 0) := by
      rw [digit_place hx,ih hd ht ha]
      by_cases h : J = A
      · subst A; simp [he]
      simp only [F.ix_eq hj,h,ite_false,zero_add,List.mem_cons,Ne.symm h,false_or]
    rw [foot_cons,digit_add (F.goodIx hh) _,hm _ hh]
    intro i hi
    have hi' : F.ix F.keys[i] = i := F.nd.idxOf_getElem _ hi
    have hy := hm _ (F.atKey hi)
    rw [hi'] at hy
    rw [hy]
    split
    · exact hx
    exact radix_pos

theorem marks (u : Layer) (hj : Lower I J) (hh : Lower I H) :
    digit (F.get u J).incl (F.ix H) = if J ⊆ H then lo 488 else 0 := by
  have hn : (J::F.upper J).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => (ssubset_irrefl _ ((F.upper_mem hj).mp h).2),F.nd_upper J⟩
  have hs : ∀ K ∈ J::F.upper J, Lower I K :=
    List.forall_mem_cons.mpr ⟨hj,fun _ h => ((F.upper_mem hj).mp h).1⟩
  have he : (F.get u J).incl = F.foot u (J::F.upper J) := by rw [F.get_eq,foot_cons];rfl
  have hm : H ∈ J::F.upper J ↔ J ⊆ H := by
    rw [List.mem_cons,F.upper_mem hj]
    constructor
    · rintro (rfl|⟨_,h⟩)
      · exact Subset.rfl
      exact h.1
    intro h
    by_cases e : H = J
    · exact .inl e
    exact .inr ⟨hh,ssubset_of_subset_of_ne h (Ne.symm e)⟩
  rw [he,F.foot_eq u hn hs hh]
  simp only [hm]

end Book

end Balance.Packet
end
end

/- BookTariff -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def tariff (u : Layer) : Tariff P where
  start := (u.sc.const:ℝ) + I.card * Tariff.extra
  rate J := (charge (F.code J) u.sc.rate:ℝ)
  move J x := (cost (F.code J) (F.atom x) u.sc.turn:ℝ)
  take J x := if F.atom x = u.last then
      (if dis (F.code J) u.last then (penalty (F.code J) u.sc.late:ℝ) else 0) else 0
  stop J := if dis (F.code J) u.last then (penalty (F.code J) u.sc.late:ℝ) else 0

theorem fee_eq (u : Layer) (J : Finset P) : ((F.setup u J).r:ℝ) = (F.tariff u).rate J := rfl
theorem stop_eq (u : Layer) (J : Finset P) : (F.setup u J).stop = (F.tariff u).stop J := rfl

theorem scale_eq : (scale:ℝ) = Tariff.extra := by norm_num [scale,Tariff.extra]

theorem weight_eq (u : Layer) (hj : Lower I J) {x : P} (hx : x ∈ choices I J) :
    ((F.setup u J).weight (F.next u J x):ℝ) = Tariff.extra + (F.tariff u).named J x := by
  change (((scale:ℤ) + (charge (F.code J) u.sc.rate +
    cost (F.code J) (F.code (insert x J) - F.code J) u.sc.turn) : ℤ) : ℝ) = _
  rw [(F.edge _ hj _ hx).1,Int.cast_add,Int.cast_natCast,scale_eq,Int.cast_add]
  rfl

theorem take_eq (u : Layer) (hj : Lower I J) {x : P} (hx : x ∈ choices I J) :
    (if (F.setup u J).marked (F.next u J x) then ((F.setup u J).pen:ℝ) else 0) =
      (F.tariff u).take J x := by
  have he : (F.setup u J).marked (F.next u J x) = true ↔ F.atom x = u.last := by
    change Nat.beq (F.code (insert x J) - F.code J) u.last = true ↔ _
    rw [Nat.beq_eq,(F.edge _ hj _ hx).1]
  simp only [he,tariff]
  split
  · rename_i hx'
    rw [← hx',ite_eq_left (F.edge _ hj _ hx).2]
    rfl
  rfl

theorem zero_tax (h : u.sc.late = []) (J H : Finset P) : (F.tariff u).debt J H = 0 := by
  have hf : ∀ w, ∀ J, fare (F.tariff u).take J w = 0 := by
    intro w
    induction w with
    | nil => intro; rfl
    | cons x w ih =>
      intro J
      rw [fare,ih]
      simp [tariff,h,penalty]
  rw [Tariff.debt,Tariff.tax]
  simp only [hf]
  simp [tariff,h,penalty]

theorem reserve_eq (u : Layer) (J : Finset P) :
    F.reserve u J = ((F.setup u J).q:ℝ) := by rw [reserve,F.get_eq];rfl

end Book

end Balance.Packet
end
end

/- BookLive -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

namespace Passed
include T

theorem live (hj : J ∈ F.all u) : (F.setup u J).Live F.size := by
  obtain ⟨hl,ha⟩ := F.in_all.mp hj
  exact (T.ok J hl).live ((F.is_active u J).mp ha)

theorem full : I ∈ F.all u := by
  rw [F.in_all,F.is_active]
  have he := (F.ends u T (lower_self I)).mpr rfl
  exact ⟨lower_self I,((T.ok _ (lower_self I)).basic.at_end he).1⟩

theorem full_rate : (F.tariff u).rate I = 0 := by
  have he := (F.ends u T (lower_self I)).mpr rfl
  have hs := valid_signed ((T.ok _ (lower_self I)).basic.at_end he).2
  rw [← F.fee_eq,← hs.1,Nat.eq_zero_of_le_zero hs.2,Nat.cast_zero]

theorem upper (hj : J ∈ F.all u) (hh : Lower I H) (he : J ⊆ H) : H ∈ F.all u := by
  by_cases h : J = H
  · exact h ▸ hj
  have hm := (F.upper_mem (F.in_all.mp hj).1).mpr ⟨hh,ssubset_of_subset_of_ne he h⟩
  exact F.in_all.mpr ⟨hh,Recipe.next_active (T.live hj).next _ (List.mem_map_of_mem hm)⟩

theorem join (hj : J ∈ F.all u) (hh : H ∈ F.all u) : J ⊔ H ∈ F.all u := by
  obtain ⟨h₁,h₂⟩ := (F.in_all.mp hj).1
  obtain ⟨h₃,h₄⟩ := (F.in_all.mp hh).1
  apply T.upper hj _ subset_union_left
  refine ⟨union_subset h₁ h₃,?_⟩
  intro x hx y hy e
  exact mem_union.mpr ((mem_union.mp hy).imp (fun h => h₂ hx h e) (fun h => h₄ hx h e))

theorem top_height : (F.tariff u).height (F.reserve u) I = shift := by
  have he := (F.ends u T (lower_self I)).mpr rfl
  have hh := valid_signed (T.ok _ (lower_self I)).bound
  rw [Tariff.height,F.reserve_eq,Recipe.q,show Nat.beq (F.setup u I).key (F.setup u I).u.total = true
    from Nat.beq_eq.mpr he]
  change ((Int.add (.ofNat offset) (F.setup u I).sc.const).toNat:ℝ) - _ + _ = _
  rw [hh.1]
  change ((↑offset + u.sc.const:ℤ):ℝ) - (↑u.sc.const + ↑I.card * Tariff.extra) +
    ↑I.card * Tariff.extra = shift
  rw [Int.cast_add,Int.cast_natCast,val_shift]
  ring

theorem q_rate (hj : J ∈ F.all u) (hne : J ≠ I) :
    F.reserve u J = ((F.setup u J).mu:ℝ) + (F.tariff u).rate J := by
  have hn := mt (F.ends u T (F.in_all.mp hj).1).mp hne
  have ha := (F.is_active u _).mp (F.in_all.mp hj).2
  rw [F.reserve_eq,Recipe.q,Bool.cond_eq_ite,ite_eq_right (mt Nat.beq_eq.mp hn),ha]
  change (((F.setup u J).mu+(F.setup u J).r.toNat:ℕ):ℝ) = _
  rw [Nat.cast_add,(valid_signed (T.live hj).r_ok).1,F.fee_eq]

end Passed

end Book

end Balance.Packet
end
end

/- BookFlow -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

theorem es_items (u : Layer) (hj : Lower I J) {w : Item}
    (hw : w ∈ (F.setup u J).es) :
    ∃ H, Lower I H ∧ F.get u H = w := by
  rw [F.neighbors_eq,List.mem_map] at hw
  obtain ⟨H,hh,he⟩ := hw
  exact ⟨H,((F.upper_mem hj).mp (List.mem_filter.mp hh).1).1,he⟩

theorem es_sum (u : Layer) (hj : Lower I J) {V : Type} [AddCommMonoid V] (f : Item → V) :
    ((F.setup u J).es.map f).sum = ∑ x ∈ choices I J, f (F.next u J x) := by
  obtain ⟨es,hn,hm,he⟩ := F.choices_list u hj
  rw [he,List.map_map,← hm,List.sum_toFinset _ hn]
  rfl

def Flow (F : Book I) (u : Layer) (J H : Finset P) :=
  read (F.get u J).g (F.ix H) = (F.tariff u).earn (F.reserve u) J H ∧
    (digit (F.get u J).b (F.ix H) : ℝ) = (F.tariff u).debt J H

namespace Passed
include T

theorem children_g (hj : Lower I J) :
    ∀ w ∈ (F.setup u J).es, Bound F.size w.g 30 138 := by
  intro w hw
  obtain ⟨H,hh,rfl⟩ := es_items u hj hw
  rw [F.get_eq]
  exact (T.ok _ hh).basic.g_bound

theorem children_b (hj : Lower I J) :
    ∀ w ∈ (F.setup u J).es, ∀ i < F.size, digit w.b i < 2^110 := by
  intro w hw
  obtain ⟨H,hh,rfl⟩ := es_items u hj hw
  rw [F.get_eq]
  exact (T.ok _ hh).basic.b_bound

theorem bound_g (hj : Lower I J) : Blocks F.size (F.setup u J).g₀ 127 :=
  ((T.ok _ hj).aggregate (T.children_g hj)).1

theorem ahead (hj : Lower I J) (hh : Lower I H)
    (ih : ∀ x ∈ choices I J, F.Flow u (insert x J) H) :
    read (F.setup u J).g₀ (F.ix H) = (F.tariff u).ahead (F.reserve u) J H := by
  rw [((T.ok _ hj).aggregate (T.children_g hj)).2 _ (F.goodIx hh),
    es_sum u hj,Tariff.ahead_sum _ _ hh]
  apply sum_congr rfl
  intro x hx
  rw [F.weight_eq _ hj hx,next,(ih x hx).1]

theorem flow_step (hj : Lower I J) (hh : Lower I H)
    (ih : ∀ x ∈ choices I J, F.Flow u (insert x J) H) :
    F.Flow u J H := by
  have he : (F.setup u J).num = F.ix H ↔ J = H := F.ix_eq hj
  unfold Flow
  rw [F.get_eq]
  change read (F.setup u J).g _ = _ ∧ (digit (F.setup u J).bet _:ℝ) = _
  constructor
  · rw [(T.ok _ hj).read_g (T.bound_g hj) (F.goodIx hh),T.ahead hj hh ih,
      Tariff.earn_sum _ _ J H,Tariff.beginAt,F.reserve_eq]
    simp only [he]
  by_cases h : (F.setup u J).sc.late = []
  · rw [Recipe.empty_bet h,digit_zero,Nat.cast_zero,F.zero_tax (u := u) h]
  rw [(T.ok _ hj).read_bet (T.children_g hj) (T.children_b hj) h (F.goodIx hh),
    es_sum u hj,Tariff.debt_sum _ (F.reserve u) hh]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [Recipe.loss,F.take_eq _ hj hx,next,(ih x hx).2,(ih x hx).1]
  simp only [he,F.stop_eq]

theorem flow (hj : Lower I J) (hh : Lower I H) : F.Flow u J H := by
  suffices ht : ∀ n : ℕ, ∀ J, Lower I J → I.card - J.card ≤ n → F.Flow u J H from
    ht _ _ hj le_rfl
  intro n
  induction n with
  | zero =>
    intro J hj hn
    apply T.flow_step hj hh
    intro x hx
    obtain ⟨he,hf⟩ := choice_lower hj hx
    have := card_le_card he.1
    have := card_lt_card hf
    omega
  | succ n ih =>
    intro J hj hn
    apply T.flow_step hj hh
    intro x hx
    obtain ⟨he,hf⟩ := choice_lower hj hx
    have := card_lt_card hf
    exact ih _ he (by omega)

theorem g₀_eq (hj : Lower I J) (hh : Lower I H) :
    read (F.setup u J).g₀ (F.ix H) = (F.tariff u).ahead (F.reserve u) J H :=
  T.ahead hj hh (fun _ hx => T.flow (choice_lower hj hx).1 hh)

theorem first_read (hh : Lower I H) :
    read (F.first u) (F.ix H) = (F.tariff u).startAt ((F.tariff u).height (F.reserve u)) H := by
  obtain ⟨d,z,he⟩ := T.success
  have hs := T.sub
  have hf := T.flow (lower_nil I) hh
  unfold first at he ⊢
  unfold Flow at hf
  rw [F.get_eq] at he hs hf ⊢
  dsimp only [Recipe.out] at hf
  exact ((T.ok _ (lower_nil I)).first hs he (F.goodIx hh)).trans (by
    rw [hf.1,hf.2,Tariff.earn_start])

end Passed
end Book
end Balance.Packet
end
end
