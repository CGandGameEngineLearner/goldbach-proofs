import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Circuit
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Relabel
import Mathlib.Data.Finset.Basic

/-! Labellings of a derived triple system by walks in two link matchings. -/

namespace Sts19Six

open Finset

def Whole (D : Space) : Prop := ∀ {x y}, x ∈ D.V → y ∈ D.V → D.f x y ∈ D.V

structure Frame (D : Space) where
  lab : Nat → P
  total : Whole D
  mem : ∀ {i}, Pt i → lab i ∈ D.V
  inj : ∀ {i j}, Pt i → Pt j → lab i = lab j → i = j
  onto : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ lab i = p
  abc : D.f (lab 17) (lab 18) = lab 19
  arc : ∀ i, i < 16 →
    D.f (lab (tone 17 18 i)) (lab (i+1)) = lab (around i)

namespace Frame

variable {D : Space} {x y r : P} {i j k l d : Nat}

theorem pt17 : Pt 17 := ⟨by decide, by decide⟩
theorem pt18 : Pt 18 := ⟨by decide, by decide⟩
theorem pt19 : Pt 19 := ⟨by decide, by decide⟩


def index : Finset Nat := (range 20).erase 0

theorem in_index : i ∈ index ↔ Pt i := by
  simp only [index, mem_erase, mem_range, Pt]
  omega

theorem size_index : index.card = 19 := by decide

/-- A surjection of the 19 labels suffices for injectivity and range. -/
def ofOnto (hd : Whole D) (g : Nat → P)
    (h : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ g i = p)
    (habc : D.f (g 17) (g 18) = g 19)
    (he : ∀ i, i < 16 → D.f (g (tone 17 18 i)) (g (i+1)) = g (around i)) :
    Frame D := by
  have himg : D.V = index.image g := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨i,hi,heq⟩ := h hp
      exact mem_image.mpr ⟨i,in_index.mpr hi,heq⟩
    · exact card_image_le.trans (by rw [size_index,D.size])
  refine ⟨g,hd,?_,?_,h,habc,he⟩
  · intro i hi
    rw [himg]
    exact mem_image.mpr ⟨i,in_index.mpr hi,rfl⟩
  · intro i j hi hj hij
    have hn : (index.image g).card = index.card := by rw [← himg,D.size,size_index]
    exact card_image_iff.mp hn (in_index.mpr hi) (in_index.mpr hj) hij

def number (D : Space) {x y : P} (hx : x ∈ D.V) (hy : y ∈ D.V)
    (hxy : x ≠ y) (r s : P) (i : Nat) : P :=
  if i = 17 then x else if i = 18 then y else if i = 19 then D.f x y else
    (D.circuit hx hy hxy).seq (if i ≤ 8 then r else s) ((i-1) % 8)

theorem number_out (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (r s : P)
    (i : Nat) (hi : i < 16) :
    number D hx hy hxy r s (i+1) =
      (D.circuit hx hy hxy).seq (if i < 8 then r else s) (i % 8) := by
  simp [number, show i+1 ≠ 17 by omega, show i+1 ≠ 18 by omega, show i+1 ≠ 19 by omega,
    show i+1 ≤ 8 ↔ i < 8 by omega]

variable {S : Points} {s : P}

theorem number_onto (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Octet S) (hr : r ∈ S) (hs : s ∈ D.part x y \ S) :
    ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ number D hx hy hxy r s i = p := by
  intro p hp
  by_cases e : p = x
  · exact ⟨17,pt17,e.symm⟩
  by_cases e' : p = y
  · exact ⟨18,pt18,e'.symm⟩
  by_cases e'' : p = D.f x y
  · exact ⟨19,pt19,e''.symm⟩
  let L := D.circuit hx hy hxy
  have hv : p ∈ L.X := Space.part_mem.mpr ⟨hp,e,e',e''⟩
  by_cases h : p ∈ S
  · have hseg : p ∈ L.part r 8 := (Circuit.cover hS hr).symm ▸ h
    obtain ⟨i,hi,h⟩ := mem_image.mp hseg
    have hl := mem_range.mp hi
    refine ⟨i+1,by unfold Pt; omega,?_⟩
    rw [number_out hx hy hxy r s i (by omega), ite_eq_left hl, Nat.mod_eq_of_lt hl]
    exact h
  · have hseg : p ∈ L.part s 8 := by rw [Circuit.cover hS.other hs]; exact mem_sdiff.mpr ⟨hv,h⟩
    obtain ⟨i,hi,h⟩ := mem_image.mp hseg
    have hl := mem_range.mp hi
    refine ⟨i+8+1,by unfold Pt; omega,?_⟩
    rw [number_out hx hy hxy r s (i+8) (by omega), ite_eq_right (by omega),
      show (i+8) % 8 = i by omega]
    exact h

theorem number_step (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Octet S) (hr : r ∈ S) (hs : s ∈ D.part x y \ S)
    (i : Nat) (hi : i < 16) :
    D.f (number D hx hy hxy r s (tone 17 18 i)) (number D hx hy hxy r s (i+1)) =
      number D hx hy hxy r s (around i) := by
  let L := D.circuit hx hy hxy
  let p := if i < 8 then r else s
  have ret : L.seq p 8 = p := by
    unfold p
    split
    · exact Circuit.returns hS hr
    · exact Circuit.returns hS.other hs
  let j := 8 * (i / 8) + (i+1) % 8
  have hj : j < 16 := by unfold j; omega
  have hc : (if j < 8 then r else s) = p := by
    unfold p j
    simp only [show (8 * (i / 8) + (i+1) % 8 < 8) ↔ i < 8 by omega]
  have ha : L.seq p (i % 8 + 1) = L.seq p (j % 8) := by
    by_cases h : i % 8 + 1 = 8
    · rw [h,ret,show j % 8 = 0 by unfold j; omega]
      rfl
    · rw [show j % 8 = i % 8 + 1 by unfold j; omega]
  change _ = number D hx hy hxy r s (j+1)
  rw [number_out hx hy hxy r s i hi, number_out hx hy hxy r s j hj,hc]
  refine Eq.trans ?_ ha
  rw [Circuit.advance, tone,show i % 8 % 2 = i % 2 by omega]
  split <;> rfl

theorem exists_frame (ht : Whole D) (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Octet S) : Nonempty (Frame D) := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by rw [hS.2.1]; decide)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((D.circuit hx hy hxy).X \ S).card by
    rw [hS.other.2.1]; decide)
  exact ⟨ofOnto ht _ (number_onto hx hy hxy hS hr hs) rfl (number_step hx hy hxy hS hr hs)⟩

noncomputable def name (L : Frame D) (v : P) : Nat :=
  if h : v ∈ D.V then (L.onto h).choose else 1

theorem name_spec (L : Frame D) {v : P} (h : v ∈ D.V) :
    Pt (L.name v) ∧ L.lab (L.name v) = v := by
  simp only [name, dite_eq_left h]
  exact (L.onto h).choose_spec

theorem separate (L : Frame D) (hi : Pt i) (hj : Pt j) (h : i ≠ j) :
    L.lab i ≠ L.lab j := fun he => h (L.inj hi hj he)

noncomputable def val (L : Frame D) (i j : Nat) : Nat :=
  if j = 0 then 0 else L.name (D.f (L.lab i) (L.lab j))

theorem val_le (L : Frame D) (i j : Nat) : L.val i j ≤ 19 := by
  unfold val name
  split
  · decide
  split
  next h => exact (L.onto h).choose_spec.1.2
  · decide

theorem val_spec (L : Frame D) (hi : Pt i) (hj : Pt j) :
    Pt (L.val i j) ∧ L.lab (L.val i j) = D.f (L.lab i) (L.lab j) := by
  rw [val,ite_eq_right (Nat.ne_of_gt hj.1)]
  exact L.name_spec (L.total (L.mem hi) (L.mem hj))

theorem val_pt (L : Frame D) (hi : Pt i) (hj : Pt j) : Pt (L.val i j) :=
  (L.val_spec hi hj).1

theorem label_val (L : Frame D) (hi : Pt i) (hj : Pt j) :
    L.lab (L.val i j) = D.f (L.lab i) (L.lab j) := (L.val_spec hi hj).2

theorem val_comm (L : Frame D) (hi : Pt i) (hj : Pt j) : L.val i j = L.val j i := by
  by_cases he : i = j
  · rw [he]
  apply L.inj (L.val_pt hi hj) (L.val_pt hj hi)
  rw [L.label_val hi hj,L.label_val hj hi]
  exact D.comm (L.mem hi) (L.mem hj) (L.separate hi hj he)

theorem val_pair (L : Frame D) (hi : Pt i) (hj : Pt j) (hne : i ≠ j) :
    Pt (L.val i j) ∧ L.val i j ≠ i ∧ L.val i j ≠ j ∧ L.val i (L.val i j) = j := by
  obtain ⟨_,h1,h2,h3⟩ := D.pair (L.mem hi) (L.mem hj) (L.separate hi hj hne)
  have hp := L.val_pt hi hj
  refine ⟨hp, fun h => h1 ?_, fun h => h2 ?_, L.inj (L.val_pt hi hp) hj ?_⟩
  · rw [← L.label_val hi hj,h]
  · rw [← L.label_val hi hj,h]
  · rw [L.label_val hi hp,L.label_val hi hj,h3]

theorem val_long (L : Frame D) (hi : Pt i) (hj : Pt j) (hk : Pt k)
    (he : L.val i j = k) (hne : i ≠ j) (hd : Pt d)
    (hdi : d ≠ i) (hdj : d ≠ j) (hdk : d ≠ k) :
    let step := fun u => L.val d (L.val i u)
    let u := step (L.val d j)
    u ≠ k ∧ step u ≠ k := by
  have heq : D.f (L.lab i) (L.lab j) = L.lab k := by rw [← L.label_val hi hj,he]
  have hb : L.lab d ≠ D.f (L.lab i) (L.lab j) := heq.symm ▸ L.separate hd hk hdk
  have hlong := Space.long (L.mem hi) (L.mem hj) (L.separate hi hj hne)
    (L.mem hd) (L.separate hd hi hdi) (L.separate hd hj hdj) hb
  let next := fun v => L.val d (L.val i v)
  have hp : ∀ v, Pt v → Pt (next v) := fun _ h => L.val_pt hd (L.val_pt hi h)
  have hf : ∀ v, Pt v → L.lab (next v) = D.f (L.lab d) (D.f (L.lab i) (L.lab v)) := by
    intro v hv
    exact (L.label_val hd (L.val_pt hi hv)).trans (congrArg _ (L.label_val hi hv))
  have h0 := L.val_pt hd hj
  have he0 := L.label_val hd hj
  have he1 := (hf _ h0).trans (congrArg (fun a => D.f (L.lab d) (D.f (L.lab i) a)) he0)
  have he2 := (hf _ (hp _ h0)).trans (congrArg (fun a => D.f (L.lab d) (D.f (L.lab i) a)) he1)
  exact ⟨fun h => hlong.1 (he1.symm.trans ((congrArg L.lab h).trans heq.symm)),
    fun h => hlong.2 (he2.symm.trans ((congrArg L.lab h).trans heq.symm))⟩

noncomputable def table (L : Frame D) : Table where
  f := L.val
  range := fun i j _ _ => L.val_le i j
  zero := fun _ => rfl
  symm := L.val_comm
  pair := L.val_pair
  long := L.val_long


theorem main_tri (L : Frame D) : Tri L.table 17 18 19 := by
  refine ⟨pt17,pt18,pt19,by decide,L.inj (L.val_pt pt17 pt18) pt19 ?_⟩
  exact (L.label_val pt17 pt18).trans L.abc

theorem arc_tri (L : Frame D) (i : Nat) (hi : i < 16) :
    Tri L.table (tone 17 18 i) (i+1) (around i) := by
  have hp : Pt (tone 17 18 i) := by unfold tone; split <;> first | exact pt17 | exact pt18
  have hq : Pt (i+1) := by unfold Pt; omega
  have hu : Pt (around i) := by unfold Pt around; omega
  refine ⟨hp,hq,hu,by unfold tone; split <;> omega,L.inj (L.val_pt hp hq) hu ?_⟩
  exact (L.label_val hp hq).trans (L.arc i hi)

theorem out_row (L : Frame D) (hi : Out i) : Out (L.table.f 19 i) := by
  have hn : 19 ≠ i := by have := hi.2; omega
  have hp := L.table.pair pt19 hi.pt hn
  have he : L.table.f 19 i ≠ 17 := by
    intro h
    have e := hp.2.2.2
    rw [h,L.main_tri.flip.sw.eq] at e
    have := hi.2
    omega
  have hf : L.table.f 19 i ≠ 18 := by
    intro h
    have e := hp.2.2.2
    rw [h,L.main_tri.sw.flip.sw.eq] at e
    have := hi.2
    omega
  have h1 := hp.1
  have h2 := hp.2.1
  unfold Pt at h1
  unfold Out
  omega

theorem lab_step (L : Frame D) (hi : Pt i) (hj : Pt j) :
    L.lab (L.table.f i j) = D.f (L.lab i) (L.lab j) := L.label_val hi hj

/-- Re-indexing by the two starts, exchanging the link colours if requested. -/
def perm (u i : Nat) : Nat :=
  if i ≤ 16 then slot u (i-1) else if i = 19 then 19 else if u < 128 then i else 35-i

def prevSlot (u i : Nat) : Nat :=
  let b := if (i-1)/8 = ((u/8) % 16) / 8 then 0 else 8
  let v := origin u b
  b + (if v % 2 = u / 128 then i-1 + 16 - v else v+16-(i-1)) % 8 + 1

def undo (u i : Nat) : Nat :=
  if i ≤ 16 then prevSlot u i else perm u i

set_option maxHeartbeats 200000000 in
theorem perm_full : ∀ u : Fin 256, ∀ i : Fin 19,
    let j := undo u.val (i.val+1)
    1 ≤ j ∧ j ≤ 19 ∧ perm u.val j = i.val + 1 := by decide +kernel

set_option maxHeartbeats 200000000 in
theorem perm_arcs : ∀ u : Fin 256, ∀ i : Fin 16,
    let c := perm u.val (tone 17 18 i.val)
    let a := perm u.val (i.val+1)
    let b := perm u.val (around i.val)
    (a-1 < 16 ∧ c = tone 17 18 (a-1) ∧ a-1+1 = a ∧ around (a-1) = b) ∨
    (b-1 < 16 ∧ c = tone 17 18 (b-1) ∧ b-1+1 = b ∧ around (b-1) = a) := by decide +kernel

theorem move_arc (L : Frame D) (u : Nat) (hu : u < 256) (i : Nat) (hi : i < 16) :
    D.f (L.lab (perm u (tone 17 18 i))) (L.lab (perm u (i+1))) = L.lab (perm u (around i)) := by
  have hp := perm_arcs ⟨u,hu⟩ ⟨i,hi⟩
  dsimp only at hp
  rcases hp with ⟨ha,hc,h1,h2⟩ | ⟨hb,hc,h1,h2⟩
  · have hn := L.arc _ ha
    rw [h1,h2] at hn
    rw [hc]
    exact hn
  · have tr := (L.arc_tri _ hb).flip
    have hn := (L.lab_step tr.fst tr.snd).symm.trans (congrArg L.lab tr.eq)
    rw [h1,h2] at hn
    rw [hc]
    exact hn

theorem reframe (L : Frame D) (u : Nat) (hu : u < 256) :
    ∃ K : Frame D, K.lab 19 = L.lab 19 ∧
      ∀ n < 16, K.lab (n+1) = L.lab (slot u n) := by
  let g := fun i => L.lab (perm u i)
  have onto : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ g i = p := by
    intro p hp
    obtain ⟨q,⟨hl,hq⟩,he⟩ := L.onto hp
    have hg := perm_full ⟨u,hu⟩ ⟨q-1,by omega⟩
    dsimp only at hg
    rw [show q-1+1=q by omega] at hg
    exact ⟨_,⟨hg.1,hg.2.1⟩,(congrArg L.lab hg.2.2).trans he⟩
  have habc : D.f (g 17) (g 18) = g 19 := by
    by_cases h : u < 128
    · simpa [g,perm,h] using L.abc
    · have v := D.comm (L.mem pt18) (L.mem pt17) (L.separate pt18 pt17 (by decide))
      simpa [g,perm,h] using v.trans L.abc
  refine ⟨ofOnto L.total g onto habc (L.move_arc u hu), rfl, ?_⟩
  intro n hn
  change L.lab (perm u (n+1)) = _
  rw [perm,ite_eq_left (show n+1 ≤ 16 by omega),Nat.add_sub_cancel]

theorem compare_at (L K : Frame D) {u : Nat} (he : K.lab 19 = L.lab 19)
    (ha : ∀ n < 16, K.lab (n+1) = L.lab (slot u n))
    {n w : Nat} (hn : n < 16) (hw : Out w)
    (heq : L.table.f 19 (slot u n) = slot u (w-1)) :
    K.table.f 19 (n+1) = w := by
  have hp : Pt (n+1) := by unfold Pt; omega
  have hw' := hw
  unfold Out at hw'
  apply K.inj (K.val_pt pt19 hp) hw.pt
  rw [K.label_val pt19 hp,he,ha n hn,← L.lab_step pt19 (slot_out u n).pt,heq,
    ← ha (w-1) (by omega),show w-1+1 = w by omega]

theorem choose_lex {α : Type} (g : α → Nat → Nat) (a : α) (m : Nat) :
    ∃ b : α, ∀ c : α, ∀ i < m, (∀ j < i, g c j = g b j) → g b i ≤ g c i := by
  classical
  induction m with
  | zero => exact ⟨a, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    have h : ∃ n : Nat, ∃ v : α, (∀ j < m, g v j = g b j) ∧ g v m = n :=
      ⟨g b m,b,fun _ _ => rfl,rfl⟩
    obtain ⟨u,hu,he⟩ := Nat.find_spec h
    refine ⟨u, ?_⟩
    intro c i hi hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hu _ hlt]
      exact hb c i hlt (fun j hj => (hp j hj).trans (hu j (by omega)))
    · rw [he]
      by_contra! hlt
      exact Nat.find_min h hlt ⟨c,fun j hj => (hp j hj).trans (hu j hj),rfl⟩

theorem exists_canon (ht : Whole D) (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Octet S) : ∃ G : Table, Canon G := by
  obtain ⟨L₀⟩ := exists_frame ht hx hy hxy hS
  obtain ⟨L,hL⟩ := choose_lex (fun K : Frame D => fun n => K.table.f 19 (n+1)) L₀ 16
  refine ⟨L.table, ?_, L.main_tri, L.arc_tri⟩
  intro u n w hu hn hw hlt hp he
  obtain ⟨K,hk,ha⟩ := L.reframe u hu
  have hcomp := hL K n hn (fun j hj =>
    L.compare_at K hk ha (by omega) (L.out_row (by unfold Out; omega)) (hp j hj))
  exact (Nat.not_le_of_lt hlt) (hcomp.trans (Nat.le_of_eq
    (L.compare_at K hk ha hn hw he)))

end Frame

end Sts19Six
