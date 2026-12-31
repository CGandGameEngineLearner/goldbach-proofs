import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Circuit
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Relabel
import Mathlib.Data.Finset.Basic

/-! Labellings of a derived triple system by walks in two link matchings. -/

namespace Sts19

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
    D.f (lab (tone 17 18 i)) (lab (i+1)) = lab ((i+1) % 16+1)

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

def number (D : Space) {x y : P} (hx : x ∈ D.V) (hy : y ∈ D.V)
    (hxy : x ≠ y) (r : P) (i : Nat) : P :=
  if i = 17 then x else if i = 18 then y else if i = 19 then D.f x y
    else (D.circuit hx hy hxy).seq r (i-1)

theorem number_out (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (r : P)
    (i : Nat) (hi : i < 16) :
    number D hx hy hxy r (i+1) = (D.circuit hx hy hxy).seq r i := by
  simp [number, show i+1 ≠ 17 by omega, show i+1 ≠ 18 by omega, show i+1 ≠ 19 by omega]

theorem number_onto (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (hr : r ∈ D.part x y) :
    ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ number D hx hy hxy r i = p := by
  intro p hp
  by_cases e : p = x
  · exact ⟨17,pt17,e.symm⟩
  by_cases e' : p = y
  · exact ⟨18,pt18,e'.symm⟩
  by_cases e'' : p = D.f x y
  · exact ⟨19,pt19,e''.symm⟩
  let L := D.circuit hx hy hxy
  have h : p ∈ L.part r 16 := by
    rw [Circuit.cover (L := L) hr]
    exact Space.part_mem.mpr ⟨hp,e,e',e''⟩
  obtain ⟨i,hi,h⟩ := mem_image.mp h
  have hl := mem_range.mp hi
  exact ⟨i+1, by unfold Pt; omega, (number_out hx hy hxy r i hl).trans h⟩

theorem number_image (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (hr : r ∈ D.part x y) :
    D.V = index.image (number D hx hy hxy r) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i,hi,h⟩ := number_onto hx hy hxy hr hp
    exact mem_image.mpr ⟨i,in_index.mpr hi,h⟩
  · exact card_image_le.trans (by rw [size_index,D.size])

theorem number_step (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (hr : r ∈ D.part x y)
    (i : Nat) (hi : i < 16) :
    D.f (number D hx hy hxy r (tone 17 18 i)) (number D hx hy hxy r (i+1)) =
      number D hx hy hxy r ((i+1) % 16+1) := by
  let L := D.circuit hx hy hxy
  have hl : L.seq r (i+1) = L.seq r ((i+1) % 16) := by
    by_cases h : i+1 < 16
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i+1 = 16 by omega]
      exact Circuit.returns (L := L) hr
  rw [number_out hx hy hxy r i hi, number_out hx hy hxy r _ (Nat.mod_lt _ (by decide))]
  refine Eq.trans ?_ hl
  rw [Circuit.advance, tone]
  split <;> rfl

def build (hd : Whole D) (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hr : r ∈ D.part x y) : Frame D where
  lab := number D hx hy hxy r
  total := hd
  mem := by
    intro i hi
    rw [number_image hx hy hxy hr]
    exact mem_image.mpr ⟨i,in_index.mpr hi,rfl⟩
  inj := by
    intro i j hi hj h
    have hn : (index.image (number D hx hy hxy r)).card = index.card := by
      rw [← number_image hx hy hxy hr,D.size,size_index]
    exact card_image_iff.mp hn (in_index.mpr hi) (in_index.mpr hj) h
  onto := number_onto hx hy hxy hr
  abc := rfl
  arc := number_step hx hy hxy hr

theorem exists_frame (D : Space) (ht : Whole D) : Nonempty (Frame D) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.V.card by rw [D.size]; decide)
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < D.V.card by rw [D.size]; decide) x
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (D.part x y).card by
    rw [Space.part_card hx hy hyx.symm]; decide)
  exact ⟨build ht hx hy hyx.symm hr⟩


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
    u ≠ k ∧ step u ≠ k ∧ step (step u) ≠ k := by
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
  have he3 := (hf _ (hp _ (hp _ h0))).trans
    (congrArg (fun a => D.f (L.lab d) (D.f (L.lab i) a)) he2)
  exact ⟨fun h => hlong.1 (he1.symm.trans ((congrArg L.lab h).trans heq.symm)),
    fun h => hlong.2.1 (he2.symm.trans ((congrArg L.lab h).trans heq.symm)),
    fun h => hlong.2.2 (he3.symm.trans ((congrArg L.lab h).trans heq.symm))⟩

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

theorem any_tri (L : Frame D) (ho : Order3 i j k) : Tri L.table i j k := by
  have choices : ∀ v, Colour v → v = 17 ∨ v = 18 ∨ v = 19 := by
    intro v hv
    unfold Colour at hv
    omega
  have h := L.main_tri
  have a := ho.ab
  have b := ho.ac
  have c := ho.bc
  rcases choices _ ho.a with rfl | rfl | rfl <;>
    rcases choices _ ho.b with rfl | rfl | rfl <;>
    rcases choices _ ho.c with rfl | rfl | rfl <;>
    first | contradiction | exact h | exact h.sw | exact h.flip | exact h.flip.sw |
      exact h.sw.flip | exact h.sw.flip.sw

theorem arc_tri (L : Frame D) (i : Nat) (hi : i < 16) :
    Tri L.table (tone 17 18 i) (i+1) ((i+1) % 16+1) := by
  have hp : Pt (tone 17 18 i) := by unfold tone; split <;> first | exact pt17 | exact pt18
  have hq : Pt (i+1) := by unfold Pt; omega
  have hu : Pt ((i+1) % 16+1) := by unfold Pt; omega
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

theorem step_point (L : Frame D) (ho : Order3 i j k) (hv : Out l) (n : Nat) :
    Pt (walk L.table.f i j l n) := by
  induction n with
  | zero => exact hv.pt
  | succ n ih => exact L.val_pt (tone_pt ho.a ho.b n) ih

theorem reframe (L : Frame D) (ho : Order3 i j k) (hv : Out l) :
    ∃ K : Frame D, K.lab 19 = L.lab k ∧
      ∀ n < 16, K.lab (n+1) = L.lab (walk L.table.f i j l n) := by
  have hx := L.mem ho.a.pt
  have hy := L.mem ho.b.pt
  have hn := L.separate ho.a.pt ho.b.pt ho.ab
  have he : D.f (L.lab i) (L.lab j) = L.lab k :=
    (L.lab_step ho.a.pt ho.b.pt).symm.trans (congrArg L.lab (L.any_tri ho).eq)
  have hout : ∀ u, Colour u → L.lab l ≠ L.lab u := by
    intro u hu
    apply L.separate hv.pt hu.pt
    have := hv.2
    unfold Colour at hu
    omega
  have hr : L.lab l ∈ D.part (L.lab i) (L.lab j) := by
    rw [Space.part_mem,he]
    exact ⟨L.mem hv.pt,hout i ho.a,hout j ho.b,hout k ho.c⟩
  have eqn : ∀ n, (D.circuit hx hy hn).seq (L.lab l) n = L.lab (walk L.table.f i j l n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Circuit.advance,ih,walk_succ,L.lab_step (tone_pt ho.a ho.b n) (L.step_point ho hv n)]
      unfold tone
      split <;> rfl
  refine ⟨build L.total hx hy hn hr, he, ?_⟩
  intro n h
  exact (number_out hx hy hn (L.lab l) n h).trans (eqn n)


theorem compare_at (L K : Frame D) (ho : Order3 i j k) (hv : Out l)
    (he : K.lab 19 = L.lab k)
    (ha : ∀ n < 16, K.lab (n+1) = L.lab (walk L.table.f i j l n))
    {n w : Nat} (hn : n < 16) (hw : Out w)
    (heq : L.table.f k (walk L.table.f i j l n) = walk L.table.f i j l (w-1)) :
    K.table.f 19 (n+1) = w := by
  have hp : Pt (n+1) := by unfold Pt; omega
  have hw' := hw
  unfold Out at hw'
  apply K.inj (K.val_pt pt19 hp) hw.pt
  rw [K.label_val pt19 hp,he,ha n hn,← L.lab_step ho.c.pt (L.step_point ho hv n),heq,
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

theorem exists_canon (D : Space) (ht : Whole D) : ∃ G : Table, Canon G := by
  obtain ⟨L₀⟩ := exists_frame D ht
  obtain ⟨L,hL⟩ := choose_lex (fun K : Frame D => fun n => K.table.f 19 (n+1)) L₀ 16
  refine ⟨L.table, ?_, L.main_tri, L.arc_tri⟩
  intro x y z v n w ho hv hn hw hlt hp he
  obtain ⟨K,hk,ha⟩ := L.reframe ho hv
  have hcomp := hL K n hn (fun j hj =>
    L.compare_at K ho hv hk ha (by omega) (L.out_row (by unfold Out; omega)) (hp j hj))
  exact (Nat.not_le_of_lt hlt) (hcomp.trans (Nat.le_of_eq
    (L.compare_at K ho hv hk ha hn hw he)))

end Frame

end Sts19
