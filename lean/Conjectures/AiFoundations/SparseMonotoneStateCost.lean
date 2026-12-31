import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset

section
namespace SparseWitness
open Finset

variable {A I Y : Type*} [DecidableEq Y] {r J n : ℕ}

lemma union_bound (s : Finset I) (f : I → Finset Y) (b : ℕ)
    (h : ∀ i ∈ s, (f i).card ≤ b) : (s.biUnion f).card ≤ s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.succ_mul]
    have hi' := h i (mem_insert_self _ _)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact (card_union_le _ _).trans (by omega)

theorem avoid_previous (U : Finset Y) (use : A → Finset Y) (valid : A → Prop)
    (step : ∀ W ⊆ U, W.card ≤ J →
      ∃ a, valid a ∧ use a ⊆ U ∧ (use a).card ≤ r ∧ Disjoint (use a) W)
    (n : ℕ) (W : Finset Y) (sub : W ⊆ U) (room : W.card + n*r ≤ J+r) :
    ∃ f : Fin n → A, (∀ i, valid (f i) ∧ Disjoint (use (f i)) W) ∧
      ∀ i j, i ≠ j → Disjoint (use (f i)) (use (f j)) := by
  induction n generalizing W with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨a,ha,hu,hs,hd⟩ := step W sub (by omega)
    obtain ⟨f,hf,hdis⟩ := ih (W ∪ use a) (union_subset sub hu)
      (by have := card_union_le W (use a); omega)
    refine ⟨Fin.cons (α := fun _ => A) a f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ha,hd⟩
      | succ i => exact ⟨(hf i).1,(disjoint_union_right.mp (hf i).2).1⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j
        exact ((disjoint_union_right.mp (hf j).2).2).symm
      · rename_i i
        exact (disjoint_union_right.mp (hf i).2).2
      · rename_i i j
        exact hdis i j (fun e => hij (congrArg Fin.succ e))

omit [DecidableEq Y] in

theorem charge_bound (bad : Finset I) (pool : Finset Y) (owns : I → Y → Prop)
    (witness : ∀ i ∈ bad, ∃ y ∈ pool, owns i y)
    (unique : ∀ i ∈ bad, ∀ j ∈ bad, ∀ y, owns i y → owns j y → i = j) :
    bad.card ≤ pool.card := by
  classical
  have ex (i : ↥bad) : ∃ y ∈ pool, owns i y := witness i i.property
  choose f hf ho using ex
  have eq : bad.card = bad.attach.card := card_attach.symm
  rw [eq]
  apply card_le_card_of_injOn f
  · exact fun i _ => hf i
  · intro i _ j _ e
    apply Subtype.ext
    exact unique i i.property j j.property (f j) (e ▸ ho i) (ho j)

omit [DecidableEq Y] in

theorem error_tally (use : I → Finset Y) (bad : Finset I) (scope : Finset Y)
    (apart : ∀ i j, i ≠ j → Disjoint (use i) (use j))
    (cause : ∀ i ∈ bad, ∃ y ∈ scope, y ∈ use i) :
    bad.card ≤ scope.card := by
  refine charge_bound bad scope (fun i y => y ∈ use i) cause ?_
  intro i _ j _ y hi hj
  by_contra h
  exact disjoint_left.mp (apart i j h) hi hj

end SparseWitness
end

section
namespace SparseWitness
open Finset
noncomputable section
namespace States

variable {X H Y J : Type*}

def extend [DecidableEq Y] (A : Finset H) (labels : X → H → Bool)
    (mark : H → Finset Y) (see : X → Finset Y) (x : X) (s : Finset Y) : Bool := by
  classical
  exact decide (∃ h ∈ A, labels x h = true ∧ mark h ∩ see x ⊆ s)

lemma extend_true [DecidableEq Y] {A : Finset H} {labels : X → H → Bool}
    {mark : H → Finset Y} {see : X → Finset Y} {x : X} {s : Finset Y} :
    extend A labels mark see x s = true ↔
      ∃ h ∈ A, labels x h = true ∧ mark h ∩ see x ⊆ s := by
  classical
  exact decide_eq_true_iff

theorem extend_mono [DecidableEq Y] (A : Finset H) (labels : X → H → Bool)
    (mark : H → Finset Y) (see : X → Finset Y) (x : X) :
    Monotone (extend A labels mark see x) := by
  intro s t st
  by_cases a : extend A labels mark see x s = true
  · obtain ⟨h,ha,ok,sub⟩ := extend_true.mp a
    exact le_of_eq (a.trans (extend_true.mpr ⟨h,ha,ok,sub.trans st⟩).symm)
  · rw [Bool.eq_false_iff.mpr a]
    exact Bool.false_le _

def separates [DecidableEq Y] (A : Finset H) (labels : X → H → Bool)
    (mark : H → Finset Y) (see : X → Finset Y) : Prop :=
  ∀ x h, h ∈ A → ∀ g, g ∈ A → labels x h = true → labels x g = false →
    ∃ y ∈ mark h ∩ see x, y ∉ mark g

theorem criterion [DecidableEq Y] (A : Finset H) (labels : X → H → Bool)
    (mark : H → Finset Y) (see : X → Finset Y) :
    separates A labels mark see ↔
      ∃ F : X → Finset Y → Bool, (∀ x, Monotone (F x)) ∧
        ∀ x h, h ∈ A → F x (mark h ∩ see x) = labels x h := by
  classical
  constructor
  · intro sep
    refine ⟨extend A labels mark see,extend_mono _ _ _ _,fun x g hg => ?_⟩
    cases he : labels x g with
    | true => exact extend_true.mpr ⟨g,hg,he,Subset.rfl⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      intro a
      obtain ⟨h,hh,pos,sub⟩ := extend_true.mp a
      obtain ⟨y,hy,no⟩ := sep x h hh g hg pos he
      exact no (mem_inter.mp (sub hy)).1
  · rintro ⟨F,inc,eq⟩ x h hh g hg pos neg
    by_contra! no
    have sub : mark h ∩ see x ⊆ mark g ∩ see x :=
      fun _ hy => mem_inter.mpr ⟨no _ hy,(mem_inter.mp hy).2⟩
    have le := inc x (show mark h ∩ see x ≤ mark g ∩ see x from sub)
    rw [eq x h hh,eq x g hg,pos,neg] at le
    exact (by decide : ¬ true ≤ false) le

section Tags
variable [DecidableEq Y] [DecidableEq J]

def tag (c : Y → Finset Y → J) (h : Finset Y) :=
  h.image (fun y => (y,c y h))

def states (A : Finset (Finset Y)) (c : Y → Finset Y → J) (y : Y) :=
  (A.filter (fun h => y ∈ h)).image (c y)

def scope (A : Finset (Finset Y)) (c : Y → Finset Y → J) (s : Finset Y) :=
  s.biUnion (fun y => (states A c y).image fun j => (y,j))

lemma tag_card (c : Y → Finset Y → J) (h : Finset Y) :
    (tag c h).card = h.card := by
  apply card_image_of_injOn
  exact fun _ _ _ _ he => congrArg Prod.fst he

lemma tag_fst (c : Y → Finset Y → J) (h : Finset Y) : (tag c h).image Prod.fst = h := by
  simp [tag,image_image,Function.comp_def]

lemma in_tag {c : Y → Finset Y → J} {y : Y} {j : J} {h : Finset Y} :
    (y,j) ∈ tag c h ↔ y ∈ h ∧ c y h = j := by
  simp [tag]

lemma scope_card {A : Finset (Finset Y)} {c : Y → Finset Y → J}
    {s : Finset Y} {q : ℕ} (bound : ∀ y ∈ s, (states A c y).card ≤ q) :
    (scope A c s).card ≤ s.card*q := by
  apply union_bound
  exact fun y hy => card_image_le.trans (bound y hy)

def detects (A : Finset (Finset Y)) (labels : X → Finset Y → Bool)
    (see : X → Finset Y) (c : Y → Finset Y → J) : Prop :=
  ∀ x h, h ∈ A → ∀ g, g ∈ A → labels x h = true → labels x g = false →
    h ∩ see x ⊆ g ∩ see x → ∃ y ∈ h ∩ see x, c y h ≠ c y g

theorem tags_iff (A : Finset (Finset Y)) (labels : X → Finset Y → Bool)
    (see : X → Finset Y) (c : Y → Finset Y → J) :
    detects A labels see c ↔ separates A labels (tag c) (fun x => scope A c (see x)) := by
  classical
  constructor
  · intro hit x h hh g hg pos neg
    by_contra! all
    have same (y : Y) (hy : y ∈ h ∩ see x) : y ∈ g ∧ c y g = c y h := by
      obtain ⟨a,b⟩ := mem_inter.mp hy
      have sc : (y,c y h) ∈ scope A c (see x) := mem_biUnion.mpr
        ⟨y,b,mem_image.mpr ⟨c y h,mem_image.mpr ⟨h,mem_filter.mpr ⟨hh,a⟩,rfl⟩,rfl⟩⟩
      exact in_tag.mp (all _ (mem_inter.mpr ⟨in_tag.mpr ⟨a,rfl⟩,sc⟩))
    have sub : h ∩ see x ⊆ g ∩ see x :=
      fun y hy => mem_inter.mpr ⟨(same y hy).1,(mem_inter.mp hy).2⟩
    obtain ⟨y,hy,ne⟩ := hit x h hh g hg pos neg sub
    exact ne (same _ hy).2.symm
  · intro sep x h hh g hg pos neg sub
    obtain ⟨⟨y,j⟩,mem,no⟩ := sep x h hh g hg pos neg
    obtain ⟨tagH,sc⟩ := mem_inter.mp mem
    obtain ⟨a,eq⟩ := in_tag.mp tagH
    obtain ⟨z,hz,e⟩ := mem_biUnion.mp sc
    obtain ⟨b,_,e⟩ := mem_image.mp e
    have zy : z = y := congrArg Prod.fst e
    have hy : y ∈ h ∩ see x := mem_inter.mpr ⟨a,zy ▸ hz⟩
    exact ⟨y,hy,fun same => no (in_tag.mpr ⟨(mem_inter.mp (sub hy)).1,same.symm.trans eq⟩)⟩

end Tags
end States
end
end SparseWitness
end

section
namespace SparseWitness.States
open Finset

variable {X Y J : Type*} [DecidableEq Y]

def neighbourhood (watch : Y → Finset Y) (y : Y) (h : Finset Y) := h ∩ watch y

def covers (A : Finset (Finset Y)) (labels : X → Finset Y → Bool)
    (see : X → Finset Y) (watch : Y → Finset Y) : Prop :=
  ∀ x h, h ∈ A → ∀ g, g ∈ A → labels x h = true → labels x g = false →
    h ∩ see x ⊆ g ∩ see x →
      ∃ y ∈ h ∩ see x, ∃ z ∈ watch y, z ∈ g ∧ z ∉ h

lemma covered {A : Finset (Finset Y)} {labels : X → Finset Y → Bool}
    {see : X → Finset Y} {watch : Y → Finset Y} (hit : covers A labels see watch) :
    detects A labels see (neighbourhood watch) := by
  intro x h hh g hg pos neg sub
  obtain ⟨y,hy,z,hz,inG,out⟩ := hit x h hh g hg pos neg sub
  refine ⟨y,hy,fun eq => ?_⟩
  have mem : z ∈ neighbourhood watch y g := mem_inter.mpr ⟨inG,hz⟩
  rw [← eq] at mem
  exact out (mem_inter.mp mem).1

variable {watch : Y → Finset Y} {A : Finset (Finset Y)}

lemma neighbourhood_bound (watch : Y → Finset Y) (A : Finset (Finset Y)) (y : Y) :
    (states A (neighbourhood watch) y).card ≤ 2^(watch y).card := by
  rw [← card_powerset]
  apply card_le_card
  intro u hu
  obtain ⟨h,_,rfl⟩ := mem_image.mp hu
  exact mem_powerset.mpr inter_subset_right

def xorLabel (e : Y × Y) (h : Finset Y) : Bool :=
  decide ((e.1 ∈ h ∧ e.2 ∉ h) ∨ (e.2 ∈ h ∧ e.1 ∉ h))

def pairScope (e : Y × Y) : Finset Y := {e.1,e.2}

def arcs (watch : Y → Finset Y) := {e : Y × Y // e.2 ∈ watch e.1}

theorem xor_cover (A : Finset (Finset Y)) (symm : ∀ y z, z ∈ watch y → y ∈ watch z) :
    covers A (fun e : arcs watch => xorLabel e.val) (fun e => pairScope e.val) watch := by
  rintro ⟨⟨y,z⟩,hyz⟩ h _ g _ pos neg sub
  have ly (a : y ∈ h) : y ∈ g := (mem_inter.mp (sub (mem_inter.mpr
    ⟨a,mem_insert_self _ _⟩))).1
  have lz (a : z ∈ h) : z ∈ g := (mem_inter.mp (sub (mem_inter.mpr
    ⟨a,mem_insert_of_mem (mem_singleton_self _)⟩))).1
  simp only [xorLabel,decide_eq_true_eq,decide_eq_false_iff_not] at pos neg
  rcases pos with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨y,mem_inter.mpr ⟨a,mem_insert_self _ _⟩,z,hyz,
      Classical.byContradiction fun f => neg (.inl ⟨ly a,f⟩),b⟩
  · exact ⟨z,mem_inter.mpr ⟨a,mem_insert_of_mem (mem_singleton_self _)⟩,y,symm _ _ hyz,
      Classical.byContradiction fun f => neg (.inr ⟨lz a,f⟩),b⟩

private lemma no_loss {c : Y → Finset Y → J}
    (good : detects A (fun e : arcs watch => xorLabel e.val) (fun e => pairScope e.val) c)
    {h g : Finset Y} (hh : h ∈ A) (hg : g ∈ A) {y z : Y} (hy : y ∈ h) (gy : y ∈ g)
    (hz : z ∈ watch y) (zg : z ∈ g) (eq : c y h = c y g) : z ∈ h := by
  by_contra out
  let e : arcs watch := ⟨(y,z),hz⟩
  have pos : xorLabel e.val h = true := decide_eq_true (Or.inl ⟨hy,out⟩)
  have neg : xorLabel e.val g = false := by
    simp [xorLabel,e,gy,zg]
  have sub : h ∩ pairScope e.val ⊆ g ∩ pairScope e.val := by
    intro x hx
    have p : x = y ∨ x = z := by simpa [pairScope,e] using (mem_inter.mp hx).2
    exact mem_inter.mpr ⟨p.elim (fun a => a.symm ▸ gy) (fun a => a.symm ▸ zg),
      (mem_inter.mp hx).2⟩
  obtain ⟨x,hx,ne⟩ := good e h hh g hg pos neg sub
  have p : x = y ∨ x = z := by simpa [pairScope,e] using (mem_inter.mp hx).2
  rcases p with rfl|rfl
  · exact ne eq
  exact out (mem_inter.mp hx).1

theorem xor_forces {c : Y → Finset Y → J}
    (good : detects A (fun e : arcs watch => xorLabel e.val) (fun e => pairScope e.val) c)
    {h g : Finset Y} (hh : h ∈ A) (hg : g ∈ A) {y : Y} (hy : y ∈ h) (gy : y ∈ g)
    (eq : c y h = c y g) : neighbourhood watch y h = neighbourhood watch y g := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨no_loss good hg hh gy hy b a eq.symm,b⟩
  · intro hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨no_loss good hh hg hy gy b a eq,b⟩

theorem xor_minimum [DecidableEq J] {c : Y → Finset Y → J}
    (good : detects A (fun e : arcs watch => xorLabel e.val) (fun e => pairScope e.val) c)
    (y : Y) :
    (states A (neighbourhood watch) y).card ≤ (states A c y).card := by
  classical
  let s := A.filter fun h => y ∈ h
  have ex (j : ↥(states A c y)) : ∃ h ∈ s, c y h = j.val :=
    mem_image.mp j.property
  choose f mem eq using ex
  let t := (states A c y).attach
  have sub : states A (neighbourhood watch) y ⊆
      t.image (fun j => neighbourhood watch y (f j)) := by
    intro u hu
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hu
    let j : ↥(states A c y) := ⟨c y h,mem_image_of_mem _ hh⟩
    obtain ⟨gh,gy⟩ := mem_filter.mp (mem j)
    obtain ⟨ha,hy⟩ := mem_filter.mp hh
    exact mem_image.mpr ⟨j,mem_attach _ _,xor_forces good gh ha gy hy (eq j)⟩
  exact (card_le_card sub).trans (card_image_le.trans card_attach.le)

end SparseWitness.States
end

theorem Conjectures.AiFoundations.SparseMonotoneStateCost :
  (by
  classical
  exact ∀ (Y : Type) [DecidableEq Y] (A : Finset (Finset Y)),
    let detect := fun (X J : Type) (f : X → Finset Y → Bool) (S : X → Finset Y)
        (c : Y → Finset Y → J) =>
      ∀ x h, h ∈ A → ∀ g, g ∈ A → f x h = true → f x g = false →
        h ∩ S x ⊆ g ∩ S x → ∃ y ∈ h ∩ S x, c y h ≠ c y g
    let states := fun (J : Type) [DecidableEq J] (c : Y → Finset Y → J) y =>
      (A.filter (fun h => y ∈ h)).image (c y)
    (∀ (X J : Type) [DecidableEq J] (f : X → Finset Y → Bool)
        (S : X → Finset Y) (c : Y → Finset Y → J),
      let tag := fun (h : Finset Y) => h.image (fun y => (y,c y h))
      let scope := fun x => (S x).biUnion (fun y => (states J c y).image (fun j => (y,j)))
      detect X J f S c ↔ ∃ F : X → Finset (Y × J) → Bool, (∀ x, Monotone (F x)) ∧
        ∀ x h, h ∈ A → F x (tag h ∩ scope x) = f x h) ∧
    ∀ (N : Y → Finset Y), (∀ y z, z ∈ N y → y ∈ N z) →
      let E := {e : Y × Y // e.2 ∈ N e.1}
      let f := fun (e : E) (h : Finset Y) =>
        decide ((e.val.1 ∈ h ∧ e.val.2 ∉ h) ∨ (e.val.2 ∈ h ∧ e.val.1 ∉ h))
      let S := fun (e : E) => ({e.val.1,e.val.2} : Finset Y)
      let d := fun y (h : Finset Y) => h ∩ N y
      detect E (Finset Y) f S d ∧
      ∀ (J : Type) [DecidableEq J] (c : Y → Finset Y → J), detect E J f S c →
        ∀ y, (states (Finset Y) d y).card ≤ (states J c y).card) := by
  classical
  intro Y _ A detect states
  constructor
  · intro X J _ f S c tag scope
    exact (SparseWitness.States.tags_iff A f S c).trans
      (SparseWitness.States.criterion A f tag scope)
  · intro N sym E f S d
    refine ⟨SparseWitness.States.covered (SparseWitness.States.xor_cover A sym),?_⟩
    intro J _ c good y
    exact SparseWitness.States.xor_minimum (watch:=N) (A:=A) (c:=c) good y
